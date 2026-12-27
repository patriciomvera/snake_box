import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s34936 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1116987274916986924) (lf 7453277321781414592534) (lf 155653)) (node (lf 1026919682631049378) (lf 1117010363385823272) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 99740291233317385788735498) (lf 112158642372680) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859795) (lf 1130525563669954602) (lf 1859795) (lf 1859795))) (node (node (lf 1155085) (lf 963886874261880843) (lf 8191237164420267802660) (lf 1155085)) (node (lf 1062946280693858444) (lf 8412670155297269645356) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134467) (lf 1026937269984641108) (lf 14430134467) (lf 14430134467)) (node (lf 3162383) (lf 7010429355525432049672) (lf 3162383) (lf 3162383))) (node (node (lf 14161191059) (lf 774704906270769180) (lf 8781650092559614853200) (lf 14161191059)) (node (lf 1098977826827436180) (lf 954862084163272756) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1558297154224275482) (lf 1103458883646619656) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3342661) (lf 7674755336560062316552) (lf 3342661) (lf 3342661))) (node (node (lf 6862900449933387776138) (lf 94564040146984) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325111) (lf 963870382929657910) (lf 12819325111) (lf 12819325111)) (node (lf 1958119) (lf 1130493676490096662) (lf 1958119) (lf 1958119)) (node (lf 3424633) (lf 6124994653782087483412) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1335435) (lf 98965375500340) (lf 7969903249436533407766) (lf 1335435)) (node (lf 126456052375714) (lf 126452293746728) (lf 126456052375714) (lf 126456052375714)) (node (lf 114912724082885) (lf 7114276936) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986798679) (lf 1103500668310323256) (lf 7986798679) (lf 7986798679))) (node (node (lf 7527046280383705464964) (lf 126450683035659) (lf 7969822193439333613606) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 1008900882987483180) (lf 11745452199) (lf 11745452199)) (node (lf 1098997070629994644) (lf 117656200626262) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3293467) (lf 7969669054559328321544) (lf 3293467) (lf 3293467))) (node (node (lf 117108525670533) (lf 8264961085922410414108) (lf 117108525670533) (lf 117108525670533)) (node (lf 100617327796375) (lf 8412724202890844700724) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025162959) (lf 1103489669972656136) (lf 123710025162959) (lf 123710025162959)) (node (lf 3375445) (lf 7453151215494289850380) (lf 3375445) (lf 3375445))) (node (node (lf 4228112411) (lf 98963160465448) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 9150620988537844842550) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545429098570) (lf 1130496975293464602) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 837755296490422283) (lf 8191093040436098662420) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 10000343173) (lf 1116992771199516683) (lf 7674674281662374150170) (lf 10000343173)) (node (lf 1400875) (lf 819749695013699628) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 954875277229064268) (lf 7449731147) (lf 7449731147)) (node (lf 2056429) (lf 1130534361507938372) (lf 2056429) (lf 2056429))) (node (node (lf 1302667) (lf 1117018061242564708) (lf 8781505956480817807402) (lf 1302667)) (node (lf 1450157) (lf 8412535051706494795828) (lf 1450157) (lf 1450157)) (node (lf 9076798002144061571222) (lf 123152416637018) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260715) (lf 6272640657369000624136) (lf 3260715) (lf 3260715))) (node (node (lf 117658348609682) (lf 9150503880653881835548) (lf 117658348609682) (lf 117658348609682)) (node (lf 8120639543) (lf 8264979114614571089974) (lf 8120639543) (lf 8120639543)) (node (lf 1859683) (lf 1130496974353940492) (lf 1859683) (lf 1859683)) (node (lf 3277151) (lf 6493947545257412608012) (lf 3277151) (lf 3277151))) (node (node (lf 1843359) (lf 954865381221548072) (lf 1843359) (lf 1843359)) (node (lf 117111747289221) (lf 8265060181606887161914) (lf 117111747289221) (lf 117111747289221)) (node (lf 13503584176538181550126) (lf 1103486373316771876) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 98965375057960) (lf 8781478922788425629716) (lf 98965375057960) (lf 98965375057960)))) (node (node (node (lf 4899282953) (lf 1116994970222805003) (lf 7969759141945038684196) (lf 4899282953)) (node (lf 26941055082509) (lf 954857684640268332) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396576851988690042896) (lf 8412724216084984234060) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3293443) (lf 5534653800828964536328) (lf 3293443) (lf 3293443))) (node (node (lf 11879456909) (lf 85766739132444) (lf 7969876246530466807864) (lf 11879456909)) (node (lf 6863008549520194945170) (lf 1035926877187407924) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8120901717) (lf 1035951066711900256) (lf 8120901717) (lf 8120901717)) (node (lf 3359031) (lf 7231916385199915925512) (lf 3359031) (lf 3359031))) (node (node (lf 10330573028832359645192) (lf 8486511165991677591580) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 105015911276715) (lf 8265060179407863906358) (lf 105015911276715) (lf 105015911276715)) (node (lf 195719848296484) (lf 1130496974890811412) (lf 195719848296484) (lf 195719848296484)) (node (lf 3506539) (lf 7453250294686092181516) (lf 3506539) (lf 3506539))) (node (node (lf 15235113123) (lf 112156226453544) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852101) (lf 1008908578226700346) (lf 48933703852101) (lf 48933703852101)) (node (lf 811091) (lf 1103489671985922086) (lf 811091) (lf 811091)) (node (lf 810742494416699403) (lf 6789140491931134230550) (lf 810742494416699403) (lf 810742494416699403))))) (node (node (node (node (lf 548871) (lf 98960878764043) (lf 7674674279463350894614) (lf 548871)) (node (lf 1026919682631049348) (lf 126450683035688) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 113263389532298) (lf 1035944469373550664) (lf 113263389532298) (lf 113263389532298)) (node (lf 2040053) (lf 1103489672657010736) (lf 2040053) (lf 2040053))) (node (node (lf 81000833945388945089052676) (lf 1035944469373550603) (lf 8781650068370359042084) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 8265105209906579554348) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522516036) (lf 1008922871877861460) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293455) (lf 7969660047360073564168) (lf 3293455) (lf 3293455))) (node (node (lf 12013756563) (lf 7822230220953321111580) (lf 12013756563) (lf 12013756563)) (node (lf 34638441930775) (lf 8265105214304626065460) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332690034775) (lf 1130485978969063432) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162443) (lf 8781587002582412951560) (lf 3162443) (lf 3162443))) (node (node (lf 837756402512576650) (lf 94565113888808) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12819292319) (lf 1026920777310224438) (lf 12819292319) (lf 12819292319)) (node (lf 1892519) (lf 1130504671606538262) (lf 1892519) (lf 1892519)) (node (lf 3539321) (lf 7010438369321756573716) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1597603) (lf 837769590141796359) (lf 6272631660065350516762) (lf 1597603)) (node (lf 31338833174565) (lf 6715425585324827770924) (lf 31338833174565) (lf 31338833174565)) (node (lf 130305886822541) (lf 1035951066443415624) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712130775) (lf 1130534360702631992) (lf 16712130775) (lf 16712130775))) (node (node (lf 647185) (lf 136348770959450) (lf 7674728331454972461094) (lf 647185)) (node (lf 16040452263) (lf 1026915281496997932) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151126) (lf 9150593984532266614870) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3490077) (lf 6272586614173472079880) (lf 3490077) (lf 3490077))) (node (node (lf 954848892909928580) (lf 837755297430192156) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 1008905281033994292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123160269340830) (lf 1130517864806744072) (lf 123160269340830) (lf 123160269340830)) (node (lf 3490133) (lf 8781316788803793485836) (lf 3490133) (lf 3490133))) (node (node (lf 6375858207) (lf 100060390408232) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 1116992771602710582) (lf 14161633475) (lf 14161633475)) (node (lf 13355938164155175485482) (lf 1130514567479771162) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 954848892238331932) (lf 7453232284685629177876) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 11074117765) (lf 102263910105146) (lf 6494001601647080685604) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 8412535047308448284716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 954875279644983372) (lf 14966989007) (lf 14966989007)) (node (lf 8523735103) (lf 1130525565817438282) (lf 8523735103) (lf 8523735103))) (node (node (lf 1695903) (lf 1117019160754192486) (lf 7453313364872084783152) (lf 1695903)) (node (lf 3691421747) (lf 819754096684089396) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882133) (lf 125351439925338) (lf 66526426882133) (lf 66526426882133)) (node (lf 3457325) (lf 7453232278088559411208) (lf 3457325) (lf 3457325))) (node (node (lf 1543675913) (lf 8412670146501176623132) (lf 1543675913) (lf 1543675913)) (node (lf 8120639529) (lf 918834384642572342) (lf 8120639529) (lf 8120639529)) (node (lf 7181492323) (lf 1130514566540247052) (lf 7181492323) (lf 7181492323)) (node (lf 3391845) (lf 6272631652368769122316) (lf 3391845) (lf 3391845))) (node (node (lf 123155906789520) (lf 1116994970222805032) (lf 123155906789520) (lf 123155906789520)) (node (lf 954875284410613892) (lf 954865381624414266) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1958125) (lf 1103496268921569316) (lf 1958125) (lf 1958125)) (node (lf 9328869416) (lf 7969876226739257507860) (lf 9328869416) (lf 9328869416)))) (node (node (node (lf 9664798852) (lf 116553870278667) (lf 7453277329477995986980) (lf 9664798852)) (node (lf 97318390292645) (lf 1035922479140896812) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206735) (lf 9150611993433217990732) (lf 15101206735) (lf 15101206735)) (node (lf 3514795) (lf 6493884492663606050824) (lf 3514795) (lf 3514795))) (node (node (lf 14026940553) (lf 1008892084880736284) (lf 7969930289725995352120) (lf 14026940553)) (node (lf 1387139475112869924) (lf 7822338320538517733428) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 8120901705) (lf 123153758896224) (lf 8120901705) (lf 8120901705)) (node (lf 3440955) (lf 8781442887394336833544) (lf 3440955) (lf 3440955))) (node (node (lf 32437673631771) (lf 1026906485403975708) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004372998078618) (lf 918834387998048310) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906676933) (lf 1103486372243030036) (lf 15906676933) (lf 15906676933)) (node (lf 3309935) (lf 7674638245168773726220) (lf 3309935) (lf 3309935))) (node (node (lf 55528357437477) (lf 112158642372648) (lf 55528357437477) (lf 55528357437477)) (node (lf 1477229061658452036) (lf 1026922978078392378) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 2023669) (lf 1103500667102363686) (lf 2023669) (lf 2023669)) (node (lf 837764098019508268) (lf 6789149499130388987926) (lf 837764098019508268) (lf 837764098019508268))))) (node (node (node (node (lf 548883) (lf 963869282075574283) (lf 7969849206241004863510) (lf 548883)) (node (lf 88858040197222780681601030) (lf 1026943867054456872) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921869) (lf 117653784674376) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023543) (lf 1130522265537675312) (lf 2023543) (lf 2023543))) (node (node (lf 112710479126669) (lf 117653784674315) (lf 6789194543922755797030) (lf 112710479126669)) (node (lf 7449468971) (lf 1008900880974168108) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530437) (lf 1026937271729553492) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293463) (lf 6051207670890045292552) (lf 3293463) (lf 3293463))) (node (node (lf 3557007381) (lf 8486313007608072929308) (lf 3557007381) (lf 3557007381)) (node (lf 93696104730989123407855638) (lf 9150548929844295155764) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 69825364451415) (lf 1103473177297993736) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375437) (lf 5682263784414951669772) (lf 3375437) (lf 3375437))) (node (node (lf 1279038238836817932) (lf 98960878764072) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564849) (lf 8412724203990356328502) (lf 1564849) (lf 1564849)) (node (lf 16577781927) (lf 1130517865746268182) (lf 16577781927) (lf 16577781927)) (node (lf 3359103) (lf 8781325800401094754324) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2483101701) (lf 954863182198259723) (lf 6272640667264605274138) (lf 2483101701)) (node (lf 31338833174537) (lf 7896017206044386557996) (lf 31338833174537) (lf 31338833174537)) (node (lf 1062963875027697804) (lf 125351439925320) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16577650871) (lf 1103500668712976446) (lf 16577650871) (lf 16577650871))) (node (node (lf 385055) (lf 1035951066443415563) (lf 8191291208715307974694) (lf 385055)) (node (lf 26941189365801) (lf 94566456573996) (lf 26941189365801) (lf 26941189365801)) (node (lf 14967054551) (lf 1026938371241181270) (lf 14967054551) (lf 14967054551)) (node (lf 3227943) (lf 6272631650169745866760) (lf 3227943) (lf 3227943))) (node (node (lf 1237015) (lf 918820090991411228) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 1035926877456089140) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 1130534357481406472) (lf 1843297) (lf 1843297)) (node (lf 3424599) (lf 6493929530858903093260) (lf 3424599) (lf 3424599))) (node (node (lf 1826975) (lf 100061598367784) (lf 1826975) (lf 1826975)) (node (lf 55530505183301) (lf 102260621770810) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676941) (lf 1130534358689366042) (lf 15906676941) (lf 15906676941)) (node (lf 85771235967004) (lf 6494019607249497178132) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 13221798021) (lf 963872580610506763) (lf 7453232293481722200100) (lf 13221798021)) (node (lf 783720904639398026) (lf 837764093523214380) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714443) (lf 8486466156383682871372) (lf 16040714443) (lf 16040714443)) (node (lf 1040505) (lf 1130525566220091472) (lf 1040505) (lf 1040505))) (node (node (lf 1140957193) (lf 8456585227) (lf 7674728336952530599984) (lf 1140957193)) (node (lf 12550840499) (lf 9150422829054728552500) (lf 12550840499) (lf 12550840499)) (node (lf 66526426882121) (lf 126452293746778) (lf 66526426882121) (lf 66526426882121)) (node (lf 3309873) (lf 8781397851398063046664) (lf 3309873) (lf 3309873))) (node (node (lf 5972877321) (lf 954848891365916700) (lf 5972877321) (lf 5972877321)) (node (lf 16711622837) (lf 1026920777310076982) (lf 16711622837) (lf 16711622837)) (node (lf 15504007363) (lf 1130534357749841932) (lf 15504007363) (lf 15504007363)) (node (lf 3539301) (lf 7231862344203410636812) (lf 3539301) (lf 3539301))) (node (node (lf 11208532131) (lf 117653516124200) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276964839556) (lf 963872581952913466) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040730801) (lf 1130525563267301412) (lf 16040730801) (lf 16040730801)) (node (lf 126450682626059) (lf 8781623037976501747732) (lf 126450682626059) (lf 126450682626059)))) (node (node (node (lf 106507) (lf 954875276826345483) (lf 7453313358275015016484) (lf 106507)) (node (lf 130303739125901) (lf 7822338316140471222316) (lf 130303739125901) (lf 130303739125901)) (node (lf 1008921229322190992) (lf 112158642618444) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3227913) (lf 7453115184498247565320) (lf 3227913) (lf 3227913))) (node (node (lf 1204243) (lf 85770363011100) (lf 8781650079365475319864) (lf 1204243)) (node (lf 1387139475112755220) (lf 918833287144243252) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 136904298930389) (lf 1035953267077333092) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162431) (lf 7969822176946659196936) (lf 3162431) (lf 3162431))) (node (node (lf 50031738707987) (lf 1116978477951549468) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564735) (lf 8412670160794827784246) (lf 1564735) (lf 1564735)) (node (lf 9003074083391570215076) (lf 1103496267847827476) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391859) (lf 7674674273965792755724) (lf 3391859) (lf 3391859))) (node (node (lf 99517413499043) (lf 1026937269984591912) (lf 99517413499043) (lf 99517413499043)) (node (lf 1663051) (lf 1116994970625966138) (lf 1663051) (lf 1663051)) (node (lf 2007219) (lf 1130500274902138922) (lf 2007219) (lf 2007219)) (node (lf 94567328858156) (lf 8781397859094644441110) (lf 94567328858156) (lf 94567328858156))))) (node (node (node (node (lf 1204357) (lf 1008905281906409524) (lf 7674728322658879438870) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 123153758814248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12248998395249496195084) (lf 117654858416200) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8121147447) (lf 1130507972423172152) (lf 8121147447) (lf 8121147447))) (node (node (lf 112711552835717) (lf 117656200593419) (lf 7010591501604692099110) (lf 112711552835717)) (node (lf 11879702699) (lf 94566456442924) (lf 11879702699) (lf 11879702699)) (node (lf 1098997070630109380) (lf 116556689129556) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3162395) (lf 6789077433839769534472) (lf 3162395) (lf 3162395))) (node (node (lf 99516339626131) (lf 819740898920677404) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091751) (lf 1035926877187555380) (lf 105015777091751) (lf 105015777091751)) (node (lf 105784551419033653416149022) (lf 1130500272620437512) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178833) (lf 6493920523659648335884) (lf 3178833) (lf 3178833))) (node (node (lf 10537312397) (lf 98962086723624) (lf 10537312397) (lf 10537312397)) (node (lf 5033730115) (lf 1008906380545622070) (lf 5033730115) (lf 5033730115)) (node (lf 2040037) (lf 1130525562327777302) (lf 2040037) (lf 2040037)) (node (lf 810733698323546123) (lf 6493992585651732906004) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 4630618117) (lf 1008906378532012043) (lf 6789167515727921758234) (lf 4630618117)) (node (lf 31339370061833) (lf 8486313016404165951532) (lf 31339370061833) (lf 31339370061833)) (node (lf 5436465227) (lf 126452293746760) (lf 5436465227) (lf 5436465227)) (node (lf 16712130745) (lf 1130514570298343492) (lf 16712130745) (lf 16712130745))) (node (node (lf 1187979) (lf 123153758814219) (lf 7231952432688632627242) (lf 1187979)) (node (lf 1369121227842846736) (lf 7822239241346715402292) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14967038163) (lf 1117010363385987158) (lf 14967038163) (lf 14967038163)) (node (lf 3408169) (lf 7231862342004387381256) (lf 3408169) (lf 3408169))) (node (node (lf 84023517546408279781031942) (lf 1116978477548503068) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3825655861) (lf 98964503085108) (lf 3825655861) (lf 3825655861)) (node (lf 15101321433) (lf 1130488178260787212) (lf 15101321433) (lf 15101321433)) (node (lf 3440987) (lf 7969669056758351577100) (lf 3440987) (lf 3440987))) (node (node (lf 12819095703) (lf 100062672109608) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 102261695512634) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826438324327) (lf 1103478676735262756) (lf 69826438324327) (lf 69826438324327)) (node (lf 94560953106439) (lf 7231952420594004721684) (lf 94560953106439) (lf 94560953106439)))) (node (node (node (lf 1122313) (lf 1008908580441292858) (lf 6494019616045590200356) (lf 1122313)) (node (lf 1417261) (lf 8412553061706957799468) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 1026932871938129996) (lf 1712209) (lf 1712209)) (node (lf 3195139) (lf 1103512765085892696) (lf 3195139) (lf 3195139))) (node (node (lf 5435957257) (lf 774704900767809564) (lf 8781650074967428808752) (lf 5435957257)) (node (lf 12282388643) (lf 963869282075738164) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 8486529217773582450784) (lf 66526963769429) (lf 66526963769429)) (node (lf 3424565) (lf 7969759126551875895304) (lf 3424565) (lf 3424565))) (node (node (lf 5973155861) (lf 9150548916650155622428) (lf 5973155861) (lf 5973155861)) (node (lf 1414164371814629418) (lf 100064014434358) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 195719848542276) (lf 1103472078591655956) (lf 195719848542276) (lf 195719848542276)) (node (lf 3359083) (lf 6789149493632830849036) (lf 3359083) (lf 3359083))) (node (node (lf 11476983971) (lf 126450682888232) (lf 11476983971) (lf 11476983971)) (node (lf 15436726466) (lf 1116994970223067194) (lf 15436726466) (lf 15436726466)) (node (lf 130857723101360) (lf 1130500274633703462) (lf 130857723101360) (lf 130857723101360)) (node (lf 136347495235595) (lf 7969687076654419230742) (lf 136347495235595) (lf 136347495235595)))) (node (node (node (lf 1155211) (lf 1035940071326973963) (lf 7231979450987862016036) (lf 1155211)) (node (lf 792728653582860428) (lf 918828889097732140) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107619411) (lf 8486466160781729382484) (lf 6107619411) (lf 6107619411)) (node (lf 3244301) (lf 6051198663690790535176) (lf 3244301) (lf 3244301))) (node (node (lf 5570256915) (lf 7895981168451274506268) (lf 8781623064364780814404) (lf 5570256915)) (node (lf 101716973625493) (lf 954862083089530932) (lf 101716973625493) (lf 101716973625493)) (node (lf 136354476007638) (lf 1117019159479009382) (lf 136354476007638) (lf 136354476007638)) (node (lf 3309887) (lf 8781505937789120135176) (lf 3309887) (lf 3309887))) (node (node (lf 85232590957989897410068490) (lf 94562832187432) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732412989545260630046) (lf 963870381855916086) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1612353544697692198) (lf 1103503964429336596) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3539315) (lf 8781559983183671934988) (lf 3539315) (lf 3539315))) (node (node (lf 125906229502117) (lf 117653784674344) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979607107) (lf 1026932871938015304) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023603) (lf 1130514568553513002) (lf 2023603) (lf 2023603)) (node (lf 1035922479140667403) (lf 7453250300183650320406) (lf 1035922479140667403) (lf 1035922479140667403)))))) (node (node (node (node (node (lf 286725) (lf 94567329153068) (lf 7969786155846221561878) (lf 286725)) (node (lf 1026915284114751620) (lf 117656200593448) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 113813212455107) (lf 963886874261880904) (lf 113813212455107) (lf 113813212455107)) (node (lf 1859763) (lf 1130534359763107882) (lf 1859763) (lf 1859763))) (node (node (lf 24740152582149) (lf 116554273030155) (lf 8191264186018032074788) (lf 24740152582149)) (node (lf 1433647) (lf 954857686116761644) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 116556688998484) (lf 14430134419) (lf 14430134419)) (node (lf 3211535) (lf 7231790284410349322248) (lf 3211535) (lf 3211535))) (node (node (lf 10403111059) (lf 6715425576528734748700) (lf 10403111059) (lf 10403111059)) (node (lf 1098979476296204436) (lf 9150539922645040398388) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1558297154224209946) (lf 1130480481410842632) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3408201) (lf 7969903241739952013320) (lf 3408201) (lf 3408201))) (node (node (lf 711654513434574986) (lf 1008900880973791272) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12819325103) (lf 9150548930943806783542) (lf 12819325103) (lf 12819325103)) (node (lf 16040911015) (lf 1130494776001740822) (lf 16040911015) (lf 16040911015)) (node (lf 3449251) (lf 6272568606372032331796) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 1116991671687872523) (lf 8191264178321450680342) (lf 1597579)) (node (lf 126456052433063) (lf 136347495776296) (lf 126456052433063) (lf 126456052433063)) (node (lf 114912724082829) (lf 136347495645256) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986798647) (lf 1103503966845255736) (lf 7986798647) (lf 7986798647))) (node (node (lf 7527046286980976582794) (lf 7114276875) (lf 8191183122324250886182) (lf 7527046286980976582794)) (node (lf 12819226795) (lf 8486529189186280128556) (lf 12819226795) (lf 12819226795)) (node (lf 1761367) (lf 8412724221582542372950) (lf 1761367) (lf 1761367)) (node (lf 3326235) (lf 8191029983444245594120) (lf 3326235) (lf 3326235))) (node (node (lf 117110136348821) (lf 819740901202378780) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642742935) (lf 8486511179185817124916) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025162911) (lf 1130511267736879112) (lf 123710025162911) (lf 123710025162911)) (node (lf 3391829) (lf 7674512144379207122956) (lf 3391829) (lf 3391829))) (node (node (lf 6375596059) (lf 1116991671687872552) (lf 6375596059) (lf 6375596059)) (node (lf 1663171) (lf 1035927978309894198) (lf 1663171) (lf 1663171)) (node (lf 1630363545429098538) (lf 1130500273828397082) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 837755301926486044) (lf 6494001592850987663380) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 11074084997) (lf 1116992772475125814) (lf 8191183115727181119514) (lf 11074084997)) (node (lf 58827831877675) (lf 7896026213243641315372) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 8265096220299510841420) (lf 7449862223) (lf 7449862223)) (node (lf 2007277) (lf 1130517869235929162) (lf 2007277) (lf 2007277))) (node (node (lf 1433739) (lf 125352782102539) (lf 7453367404769078444074) (lf 1433739)) (node (lf 11879686289) (lf 8486322028001467220020) (lf 11879686289) (lf 11879686289)) (node (lf 1777753) (lf 1117015860944044122) (lf 1777753) (lf 1777753)) (node (lf 3309867) (lf 6494001586253917896712) (lf 3309867) (lf 3309867))) (node (node (lf 117659959222418) (lf 918820094346887196) (lf 117659959222418) (lf 117659959222418)) (node (lf 3825639465) (lf 837769593363054646) (lf 3825639465) (lf 3825639465)) (node (lf 6913040483) (lf 1130500272888872972) (lf 6913040483) (lf 6913040483)) (node (lf 3318163) (lf 6789095450437302304780) (lf 3318163) (lf 3318163))) (node (node (lf 1286289) (lf 102260621656104) (lf 1286289) (lf 1286289)) (node (lf 125907840311429) (lf 9150503897146556252218) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911055) (lf 1130507971080994852) (lf 16040911055) (lf 16040911055)) (node (lf 100059182333963) (lf 7969849205141493235732) (lf 100059182333963) (lf 100059182333963)))) (node (node (node (lf 79791760605864921497911300) (lf 1116994971498381370) (lf 6789194542823244169252) (lf 79791760605864921497911300)) (node (lf 1351106279510458404) (lf 963864884029227052) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12396644407632502292496) (lf 1008918473831350348) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3318163) (lf 6051162634893771505672) (lf 3318163) (lf 3318163))) (node (node (lf 14026940557) (lf 954848888546983964) (lf 8191237175415384080440) (lf 14026940557)) (node (lf 1482805) (lf 98963160629300) (lf 1482805) (lf 1482805)) (node (lf 66526963769417) (lf 9150621011627589025888) (lf 66526963769417) (lf 66526963769417)) (node (lf 3424567) (lf 7453277314084833198088) (lf 3424567) (lf 3424567))) (node (node (lf 1261056277933637640) (lf 9150593952646429409308) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 105015911276699) (lf 8412634131997808754742) (lf 105015911276699) (lf 105015911276699)) (node (lf 15369789637) (lf 1103478675661520916) (lf 15369789637) (lf 15369789637)) (node (lf 3539307) (lf 7969759128750899150860) (lf 3539307) (lf 3539307))) (node (node (lf 8338730055520019054755) (lf 1026932871938015272) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120437257) (lf 9150593969139103825978) (lf 44535120437257) (lf 44535120437257)) (node (lf 811059) (lf 1130514568285077542) (lf 811059) (lf 811059)) (node (lf 810742500255236140) (lf 7231862349700968775702) (lf 810742500255236140) (lf 810742500255236140))))) (node (node (node (node (lf 155659) (lf 98965375221812) (lf 7969822184643240591382) (lf 155659)) (node (lf 1368103) (lf 7114276904) (lf 1368103) (lf 1368103)) (node (lf 113263322349706) (lf 116555346772040) (lf 113263322349706) (lf 113263322349706)) (node (lf 2007269) (lf 1130514568956166192) (lf 2007269) (lf 2007269))) (node (node (lf 81000834017446539126980612) (lf 1117009263874179083) (lf 6494019617145101828134) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 8412679162496524402732) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522515988) (lf 9150593983432754987092) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3326223) (lf 8191020976244990836744) (lf 3326223) (lf 3326223))) (node (node (lf 14161240211) (lf 7896017197248293535772) (lf 14161240211) (lf 14161240211)) (node (lf 31339772698647) (lf 8412679166894570913844) (lf 31339772698647) (lf 31339772698647)) (node (lf 69825498701915) (lf 1130488177992351752) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195211) (lf 8191327221019652587528) (lf 3195211) (lf 3195211))) (node (node (lf 1286173) (lf 1116987273641295912) (lf 1286173) (lf 1286173)) (node (lf 860289795624386718) (lf 100062672404534) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 16040911075) (lf 1130507970141470742) (lf 16040911075) (lf 16040911075)) (node (lf 3187075) (lf 7453160227091591118868) (lf 3187075) (lf 3187075)))) (node (node (node (lf 873787397950750852) (lf 837769590141796363) (lf 6493992588950267789338) (lf 873787397950750852)) (node (lf 22542605918217) (lf 6862999537914772619308) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062963875027697860) (lf 1117015860944044104) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16712130743) (lf 1130511271360757822) (lf 16712130743) (lf 16712130743))) (node (node (lf 253963) (lf 8456454151) (lf 7969876236634862157862) (lf 253963)) (node (lf 16040583343) (lf 1035922479409578028) (lf 16040583343) (lf 16040583343)) (node (lf 12618104419557713788950) (lf 1008923972731666518) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3522845) (lf 6789095448238279049224) (lf 3522845) (lf 3522845))) (node (node (lf 954862087519248530) (lf 837755299711893532) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076653869361651925158) (lf 1026919678201331764) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123160269275294) (lf 1103500665089097736) (lf 123160269275294) (lf 123160269275294)) (node (lf 3539285) (lf 5682272791614206427148) (lf 3539285) (lf 3539285))) (node (node (lf 1302683) (lf 918834384642424872) (lf 1302683) (lf 1302683)) (node (lf 15235375299) (lf 918836583665827898) (lf 15235375299) (lf 15235375299)) (node (lf 1941733) (lf 1130517866014703642) (lf 1941733) (lf 1941733)) (node (lf 963856091493089308) (lf 7674593213570546450452) (lf 963856091493089308) (lf 963856091493089308)))) (node (node (node (lf 13221601413) (lf 918836587893719098) (lf 6789149506826970382372) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 819749697295401004) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040730831) (lf 963882476483821644) (lf 16040730831) (lf 16040730831)) (node (lf 8523604031) (lf 1130534361910591562) (lf 8523604031) (lf 8523604031))) (node (node (lf 1695919) (lf 126452293746699) (lf 7674674293757002055728) (lf 1695919)) (node (lf 3959857203) (lf 7896044232040197341236) (lf 3959857203) (lf 3959857203)) (node (lf 5973401685) (lf 1117018059967332442) (lf 5973401685) (lf 5973401685)) (node (lf 3522861) (lf 7674593206973476683784) (lf 3522861) (lf 3522861))) (node (node (lf 3825393685) (lf 8486457122796149047324) (lf 3825393685) (lf 3825393685)) (node (lf 12416639157) (lf 954863182198407222) (lf 12416639157) (lf 12416639157)) (node (lf 15504023779) (lf 1130517865075179532) (lf 15504023779) (lf 15504023779)) (node (lf 3424613) (lf 6493992581253686394892) (lf 3424613) (lf 3424613))) (node (node (lf 1335331) (lf 102263037575208) (lf 1335331) (lf 1335331)) (node (lf 1026932878448541828) (lf 8265096210403906191418) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040960177) (lf 1130517866685792292) (lf 16040960177) (lf 16040960177)) (node (lf 123154631229480) (lf 7674755343157132083220) (lf 123154631229480) (lf 123154631229480)))) (node (node (node (lf 1122436) (lf 6040387595) (lf 7969786163542802956324) (lf 1122436)) (node (lf 97318390292621) (lf 94565114118188) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206733) (lf 1026932873683042380) (lf 15101206733) (lf 15101206733)) (node (lf 3383707) (lf 6789032397843495747592) (lf 3383707) (lf 3383707))) (node (node (lf 1450129) (lf 1026906483658653724) (lf 8191291218610912624696) (lf 1450129)) (node (lf 1387139475112869908) (lf 7896125296833490157620) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 123709622509781) (lf 1117015861346893920) (lf 123709622509781) (lf 123709622509781)) (node (lf 3473723) (lf 7231952413996934955016) (lf 3473723) (lf 3473723))) (node (node (lf 50029725442067) (lf 9150620974244193681436) (lf 50029725442067) (lf 50029725442067)) (node (lf 1126004372998013082) (lf 7896161326730020814902) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15906676901) (lf 1130507970007253012) (lf 15906676901) (lf 15906676901)) (node (lf 3342703) (lf 7969786150348663422988) (lf 3342703) (lf 3342703))) (node (node (lf 55528894308389) (lf 963886874261880872) (lf 55528894308389) (lf 55528894308389)) (node (lf 1477229061188648968) (lf 9150620990736868098106) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 2056437) (lf 1130522264866586662) (lf 2056437) (lf 2056437)) (node (lf 918828887084204043) (lf 7231871356900223533078) (lf 918828887084204043) (lf 918828887084204043))))) (node (node (node (node (lf 548899) (lf 963869285632622644) (lf 8191210135125922136086) (lf 548899)) (node (lf 88859811084653856798556166) (lf 1035951066443415592) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 1008923970718318664) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523817079) (lf 1130525564072607792) (lf 8523817079) (lf 8523817079))) (node (node (lf 112711552868493) (lf 117657073041494) (lf 7453277330577507614758) (lf 112711552868493)) (node (lf 4228243495) (lf 1026915279752085548) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530389) (lf 9150621005030519259220) (lf 119311307530389) (lf 119311307530389)) (node (lf 3408153) (lf 6124994647185017716744) (lf 3408153) (lf 3408153))) (node (node (lf 5704491029) (lf 810733701947621404) (lf 5704491029) (lf 5704491029)) (node (lf 93696104703966975552176150) (lf 963869284760207412) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 69825364451407) (lf 1130494775062216712) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440973) (lf 6051198665889813790732) (lf 3440973) (lf 3440973))) (node (node (lf 156132597465100) (lf 918833285130780712) (lf 156132597465100) (lf 156132597465100)) (node (lf 1515697) (lf 8486511180285328752694) (lf 1515697) (lf 1515697)) (node (lf 1892581) (lf 1103500666028621846) (lf 1892581) (lf 1892581)) (node (lf 3383707) (lf 6125012668180596998164) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630585349) (lf 963870385144250422) (lf 6789149501329412243482) (lf 4630585349)) (node (lf 31339370061861) (lf 810742496966901804) (lf 31339370061861) (lf 31339370061861)) (node (lf 1062962225558880396) (lf 1117018059967332424) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1117028512710705334) (lf 1130522266477199422) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 647199) (lf 123154631311456) (lf 6789194546121779052586) (lf 647199)) (node (lf 11215841098488869093392) (lf 1116987274044571692) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110881943) (lf 1035945569153761366) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260711) (lf 6493992579054663139336) (lf 3260711) (lf 3260711))) (node (node (lf 3691241495) (lf 954848888547246108) (lf 3691241495) (lf 3691241495)) (node (lf 9076653868811560468630) (lf 9150620987438333214772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690018385) (lf 1103463281961631756) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490135) (lf 7231799293808627335180) (lf 3490135) (lf 3490135))) (node (node (lf 10671579287) (lf 1008906378532012072) (lf 10671579287) (lf 10671579287)) (node (lf 55531042054213) (lf 1008908577555415098) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676909) (lf 1103473179177041956) (lf 15906676909) (lf 15906676909)) (node (lf 1116978477548142599) (lf 7969759133148945661972) (lf 1116978477548142599) (lf 1116978477548142599)))) (node (node (node (lf 73735) (lf 963872584167505978) (lf 7969741127546529169444) (lf 73735)) (node (lf 837765199746654346) (lf 7527109346167288709164) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1827023) (lf 9150548943038434689100) (lf 1827023) (lf 1827023)) (node (lf 1040481) (lf 1130534362313244752) (lf 1040481) (lf 1040481))) (node (node (lf 3288473613) (lf 9329164394) (lf 7969876242132420296752) (lf 3288473613)) (node (lf 12148170915) (lf 837768495193604148) (lf 12148170915) (lf 12148170915)) (node (lf 5973401673) (lf 136347495776346) (lf 5973401673) (lf 5973401673)) (node (lf 3326257) (lf 6494019600652427411464) (lf 3326257) (lf 3326257))) (node (node (lf 5973155863) (lf 963856088204754972) (lf 5973155863) (lf 5973155863)) (node (lf 136351858475188) (lf 1035927976699035702) (lf 136351858475188) (lf 136351858475188)) (node (lf 15504007331) (lf 1130485979774369812) (lf 15504007331) (lf 15504007331)) (node (lf 3359079) (lf 7453223273088327909388) (lf 3359079) (lf 3359079))) (node (node (lf 11476967587) (lf 6040387624) (lf 11476967587) (lf 11476967587)) (node (lf 15503909059) (lf 1026922976333479994) (lf 15503909059) (lf 15503909059)) (node (lf 1941713) (lf 1130534359360454692) (lf 1941713) (lf 1941713)) (node (lf 7113867271) (lf 6272586621870053474326) (lf 7113867271) (lf 7113867271)))) (node (node (node (lf 221195) (lf 112156226453515) (lf 7674674287159932289060) (lf 221195)) (node (lf 97318390243469) (lf 7896125292435443646508) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 1117004866230616140) (lf 1728595) (lf 1728595)) (node (lf 3326217) (lf 7674476113383164837896) (lf 3326217) (lf 3326217))) (node (node (lf 1812111379) (lf 6641602571436743295004) (lf 7969876249829001691198) (lf 1812111379)) (node (lf 101716973740197) (lf 9150503893848021368884) (lf 101716973740197) (lf 101716973740197)) (node (lf 1117015867454570708) (lf 1117018059967381604) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3211583) (lf 8191183105831576469512) (lf 3211583) (lf 3211583))) (node (node (lf 85231410240267290920763402) (lf 810742494416699432) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705591) (lf 8486457137089800208438) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 1130517865612050452) (lf 1892455) (lf 1892455)) (node (lf 3424627) (lf 7453367388276404027404) (lf 3424627) (lf 3424627))) (node (node (lf 125905692565667) (lf 1035944469373550632) (lf 125905692565667) (lf 125905692565667)) (node (lf 50032947060803) (lf 954875276826345544) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056439) (lf 1130504672948715562) (lf 2056439) (lf 2056439)) (node (lf 1008900883859898412) (lf 6494019608349008805910) (lf 1008900883859898412) (lf 1008900883859898412))))) (node (node (node (node (lf 1335429) (lf 1026919677798285323) (lf 7969876227838769135638) (lf 1335429)) (node (lf 127005875298467) (lf 1117018059967332392) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495239061920104460) (lf 1117010363385823304) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8523800679) (lf 1103489673193881656) (lf 8523800679) (lf 8523800679))) (node (node (lf 112711552966797) (lf 123151745499147) (lf 7231952430489609371686) (lf 112711552966797)) (node (lf 11879702695) (lf 8412724198492798189612) (lf 11879702695) (lf 11879702695)) (node (lf 1098997070630109332) (lf 1117009264277127252) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3195163) (lf 7010438362724686807048) (lf 3195163) (lf 3195163))) (node (node (lf 117108525670547) (lf 7527091322972686172188) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091735) (lf 98963160776756) (lf 105015777091735) (lf 105015777091735)) (node (lf 105785658228184424664121374) (lf 1103483072902791176) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211601) (lf 6789068428839538032652) (lf 3211601) (lf 3211601))) (node (node (lf 86321998758028) (lf 1008905279020367912) (lf 86321998758028) (lf 86321998758028)) (node (lf 1614019) (lf 1026920777712959542) (lf 1614019) (lf 1614019)) (node (lf 16644882660) (lf 1130534358420930582) (lf 16644882660) (lf 16644882660)) (node (lf 810733704162213916) (lf 6789140490831622602772) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 4630683653) (lf 1008906381418037302) (lf 7010528444612839030810) (lf 4630683653)) (node (lf 10920724715757726105608) (lf 810742498040643628) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 6376005711) (lf 136347495776328) (lf 6376005711) (lf 6376005711)) (node (lf 16711884985) (lf 1103496271069052996) (lf 16711884985) (lf 16711884985))) (node (node (lf 1302673) (lf 123154631475296) (lf 7453313361573549899818) (lf 1302673)) (node (lf 11879702701) (lf 7896026217641687826484) (lf 11879702701) (lf 11879702701)) (node (lf 14430134423) (lf 117656200757334) (lf 14430134423) (lf 14430134423)) (node (lf 3457321) (lf 7453223270889304653832) (lf 3457321) (lf 3457321))) (node (node (lf 118209782145171) (lf 85770363273244) (lf 118209782145171) (lf 118209782145171)) (node (lf 66524279136309) (lf 1116991672091082804) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101321425) (lf 1103472078054785036) (lf 15101321425) (lf 15101321425)) (node (lf 3473755) (lf 6051225687487578062860) (lf 3473755) (lf 3473755))) (node (node (lf 14966579351) (lf 1116992771199516712) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 1116994970222919738) (lf 125907840311491) (lf 125907840311491)) (node (lf 61030076833871) (lf 1130500274499485732) (lf 61030076833871) (lf 61030076833871)) (node (lf 94560953106443) (lf 7674674278363839266836) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 2751602697) (lf 1026922978950807610) (lf 6789167521225479897124) (lf 2751602697)) (node (lf 26941055131685) (lf 837764095804915756) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523156041) (lf 1035940071327088716) (lf 44535523156041) (lf 44535523156041)) (node (lf 3219847) (lf 1130534362850115672) (lf 3219847) (lf 3219847))) (node (node (lf 5436219409) (lf 810733698323644444) (lf 8781505964177399201848) (lf 5436219409)) (node (lf 12282388627) (lf 98962086887476) (lf 12282388627) (lf 12282388627)) (node (lf 6510288981) (lf 1026943867457142880) (lf 6510288981) (lf 6510288981)) (node (lf 3473717) (lf 8781415865796572561416) (lf 3473717) (lf 3473717))) (node (node (lf 5973155849) (lf 1008892084881145884) (lf 5973155849) (lf 5973155849)) (node (lf 1414164371814629402) (lf 7822338321638029361206) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 195719848542244) (lf 1130493676355878932) (lf 195719848542244) (lf 195719848542244)) (node (lf 3391851) (lf 7453232280287582666764) (lf 3391851) (lf 3391851))) (node (node (lf 12013854883) (lf 136347495497768) (lf 12013854883) (lf 12013854883)) (node (lf 15436792002) (lf 102263037837370) (lf 15436792002) (lf 15436792002)) (node (lf 974947) (lf 1103483074916057126) (lf 974947) (lf 974947)) (node (lf 136348770959400) (lf 8191048005539336503318) (lf 136348770959400) (lf 136348770959400)))) (node (node (node (lf 1269899) (lf 112157300195339) (lf 7969849213937586257956) (lf 1269899)) (node (lf 1062946280693907620) (lf 9150503889449974857772) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430150867) (lf 9150548947436481200212) (lf 14430150867) (lf 14430150867)) (node (lf 3260685) (lf 6124985639985762959368) (lf 3260685) (lf 3260685))) (node (node (lf 10134659219) (lf 774704903854850076) (lf 8191291228506517274698) (lf 10134659219)) (node (lf 1098979476296319140) (lf 8265096207105371308084) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136354476007636) (lf 126452293779558) (lf 136354476007636) (lf 136354476007636)) (node (lf 3350935) (lf 7453367386077380771848) (lf 3350935) (lf 3350935))) (node (node (lf 87421711769747) (lf 918828887084204072) (lf 87421711769747) (lf 87421711769747)) (node (lf 11732696719070832476190) (lf 8265105215404137693238) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 16040911075) (lf 1130525562193559572) (lf 16040911075) (lf 16040911075)) (node (lf 3252619) (lf 8781587004781436207116) (lf 3252619) (lf 3252619))) (node (node (lf 125905692565637) (lf 1008923970718318632) (lf 125905692565637) (lf 125905692565637)) (node (lf 99739700883462732043010058) (lf 1035940071326974024) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056419) (lf 1130517867088445482) (lf 2056419) (lf 2056419)) (node (lf 1035922481624170540) (lf 7674611229068567592982) (lf 1035922481624170540) (lf 1035922481624170540)))))) (node (node (node (node (node (lf 548869) (lf 819754097556504628) (lf 8781442895090918227990) (lf 548869)) (node (lf 1026919682161262724) (lf 123151745499176) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 927853687049044106) (lf 1008922871206674504) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1728691) (lf 1130504673351368752) (lf 1728691) (lf 1728691))) (node (node (lf 42334217805837) (lf 1008922874092453972) (lf 7969930278730879074340) (lf 42334217805837)) (node (lf 3288719403) (lf 9150539918246993887276) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 8412724220483030745172) (lf 1744981) (lf 1744981)) (node (lf 3244303) (lf 7453151213295266594824) (lf 3244303) (lf 3244303))) (node (node (lf 12013723795) (lf 810733699665920028) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 954862085505450036) (lf 1499191) (lf 1499191)) (node (lf 1558295504352788506) (lf 1103463281693196296) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3457353) (lf 8781559980984648679432) (lf 3457353) (lf 3457353))) (node (node (lf 837756402579759242) (lf 1026915279751708712) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819325087) (lf 963870384271835190) (lf 12819325087) (lf 12819325087)) (node (lf 2023655) (lf 1130496975025029142) (lf 2023655) (lf 2023655)) (node (lf 3473785) (lf 6493929535256949604372) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1335443) (lf 1116991672963498036) (lf 7969930271034297679894) (lf 1335443)) (node (lf 1035927981531652258) (lf 8456585256) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 112713566560397) (lf 8456454216) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986667575) (lf 1130525564609478712) (lf 7986667575) (lf 7986667575))) (node (node (lf 7527046286980775231620) (lf 9329000538) (lf 8781478932684030279718) (lf 7527046286980775231620)) (node (lf 16040452267) (lf 1026915280154820652) (lf 16040452267) (lf 16040452267)) (node (lf 52232775720983) (lf 8486511197877514797142) (lf 52232775720983) (lf 52232775720983)) (node (lf 3375389) (lf 8781325793804024987656) (lf 3375389) (lf 3375389))) (node (node (lf 117110136283269) (lf 9150404801462079504412) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505322663) (lf 1008905279691817012) (lf 135802505322663) (lf 135802505322663)) (node (lf 123160269340878) (lf 1130514566271811592) (lf 123160269340878) (lf 123160269340878)) (node (lf 3424597) (lf 7969660049559096819724) (lf 3424597) (lf 3424597))) (node (node (lf 4228112407) (lf 98964502642728) (lf 4228112407) (lf 4228112407)) (node (lf 1728707) (lf 1116992771199942710) (lf 1728707) (lf 1728707)) (node (lf 1630363545428901930) (lf 1130504671874973722) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 85771235688476) (lf 6789149498030877360148) (lf 85771235688476) (lf 85771235688476)))) (node (node (node (lf 13221568645) (lf 100064887291958) (lf 8191210137324945391642) (lf 13221568645)) (node (lf 58827831894059) (lf 819749696221659180) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448523) (lf 954875278302806092) (lf 14027448523) (lf 14027448523)) (node (lf 16779215084) (lf 1103500669518282826) (lf 16779215084) (lf 16779215084))) (node (node (lf 1695883) (lf 126450951569419) (lf 8781650071668893925418) (lf 1695883)) (node (lf 1450129) (lf 819754095341912116) (lf 1450129) (lf 1450129)) (node (lf 53332287348821) (lf 123153758814298) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326251) (lf 6789149491433807593480) (lf 3326251) (lf 3326251))) (node (node (lf 117659959279767) (lf 7896161312436369653788) (lf 117659959279767) (lf 117659959279767)) (node (lf 66524279119913) (lf 9150422830154240180278) (lf 66524279119913) (lf 66524279119913)) (node (lf 7181475939) (lf 1130504670935449612) (lf 7181475939) (lf 7181475939)) (node (lf 3514795) (lf 7010456379322219577356) (lf 3514795) (lf 3514795))) (node (node (lf 1843357) (lf 1008908577555300392) (lf 1843357) (lf 1843357)) (node (lf 125908377182341) (lf 918836587021303866) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911023) (lf 1103489671851704356) (lf 16040911023) (lf 16040911023)) (node (lf 100064886702120) (lf 7453367392674450538516) (lf 100064886702120) (lf 100064886702120)))) (node (node (node (lf 9664798852) (lf 102263910547514) (lf 7010555471708161441828) (lf 9664798852)) (node (lf 1351106279510458380) (lf 1008900880974020652) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12396644407632502259728) (lf 9150593979034708475980) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3350935) (lf 6124949611188743929864) (lf 3350935) (lf 3350935))) (node (node (lf 1187977) (lf 963856087935942684) (lf 7674755362948341383224) (lf 1187977)) (node (lf 31339638579237) (lf 1116991671688036404) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510288969) (lf 1035951068054077536) (lf 6510288969) (lf 6510288969)) (node (lf 3359035) (lf 7674638242969750470664) (lf 3359035) (lf 3359035))) (node (node (lf 1261056277933621256) (lf 1008892086894460956) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 105015911211163) (lf 918834386655871030) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789605) (lf 1130500273425743892) (lf 15369789605) (lf 15369789605)) (node (lf 3260783) (lf 6789194529629104635916) (lf 3260783) (lf 3260783))) (node (node (lf 1351717) (lf 112157300195368) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 1008908579568877626) (lf 48933166948361) (lf 48933166948361)) (node (lf 679987) (lf 1103496269055787046) (lf 679987) (lf 679987)) (node (lf 819749699509993516) (lf 7969732112650693017622) (lf 819749699509993516) (lf 819749699509993516))))) (node (node (node (node (lf 286731) (lf 954862082686615563) (lf 8191183113528157863958) (lf 286731)) (node (lf 56628540153895) (lf 136347495645224) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679437) (lf 1117009263874179144) (lf 1679437) (lf 1679437)) (node (lf 2007253) (lf 1130517867491098672) (lf 2007253) (lf 2007253))) (node (node (lf 95117487743109) (lf 1117009265149542484) (lf 6789167522324991524902) (lf 95117487743109)) (node (lf 3154468903) (lf 9150548925446248644652) (lf 3154468903) (lf 3154468903)) (node (lf 1531270608053633044) (lf 1008922873220038740) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227927) (lf 8781316786604770230280) (lf 3227927) (lf 3227927))) (node (node (lf 7748434236364146507923) (lf 810733700873879580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 8486466143189543338036) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701911) (lf 1103472077786349576) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293515) (lf 8781623031379431981064) (lf 3293515) (lf 3293515))) (node (node (lf 15944730714125) (lf 94566456066088) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819308721) (lf 1116992771199811638) (lf 12819308721) (lf 12819308721)) (node (lf 15504007335) (lf 1103489670912180246) (lf 15504007335) (lf 15504007335)) (node (lf 3219847) (lf 7674521155976508391444) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 837769595577647158) (lf 7453223280784909303834) (lf 1089541)) (node (lf 31339370061863) (lf 810742495758942252) (lf 31339370061863) (lf 31339370061863)) (node (lf 936861435992506508) (lf 123153758814280) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16577781975) (lf 1130514569895690302) (lf 16577781975) (lf 16577781975))) (node (node (lf 253959) (lf 9329164378) (lf 8191237165519779430438) (lf 253959)) (node (lf 8781505959783715651750) (lf 9150620983040286703660) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564384979) (lf 8486529212276024311894) (lf 14564384979) (lf 14564384979)) (node (lf 3178789) (lf 7969687068957837836296) (lf 3178789) (lf 3178789))) (node (node (lf 954862087049461892) (lf 9150422815860589019164) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651925142) (lf 9150611980239078457396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008928926440472734) (lf 1130522262853320712) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3359063) (lf 6051207673089068548108) (lf 3359063) (lf 3359063))) (node (node (lf 1302679) (lf 954863182198259752) (lf 1302679) (lf 1302679)) (node (lf 1613893) (lf 954865381221662778) (lf 1613893) (lf 1613893)) (node (lf 1941709) (lf 1130522264061280282) (lf 1941709) (lf 1941709)) (node (lf 85771235835932) (lf 7969741118750436147220) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 11074183301) (lf 954865381221548043) (lf 7010510435711887654948) (lf 11074183301)) (node (lf 102816082665643) (lf 9150404810258172526636) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695947) (lf 8265105227498765598796) (lf 1695947) (lf 1695947)) (node (lf 69826438225983) (lf 1103500669920936016) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 927837191354318986) (lf 136347495776267) (lf 7969822198936891752496) (lf 927837191354318986)) (node (lf 3959873587) (lf 8264979113515059462196) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348809) (lf 125352782102618) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178801) (lf 7969741112153366380552) (lf 3178801) (lf 3178801))) (node (node (lf 5972877333) (lf 954848890023739420) (lf 5972877333) (lf 5972877333)) (node (lf 136901614297269) (lf 963870381587365942) (lf 136901614297269) (lf 136901614297269)) (node (lf 15369789635) (lf 1103500665357533196) (lf 15369789635) (lf 15369789635)) (node (lf 3457381) (lf 6789140486433576091660) (lf 3457381) (lf 3457381))) (node (node (lf 2617548835) (lf 112155286896680) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276495052932) (lf 954865382698156090) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1958097) (lf 1103500666968145956) (lf 1958097) (lf 1958097)) (node (lf 125351036780555) (lf 7969903248337021779988) (lf 125351036780555) (lf 125351036780555)))) (node (node (node (lf 1179785) (lf 126450682888203) (lf 7010591500505180471332) (lf 1179785)) (node (lf 130304007577771) (lf 1116987273641525292) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027432081) (lf 9150621000632472748108) (lf 14027432081) (lf 14027432081)) (node (lf 3178761) (lf 7010393326728413020168) (lf 3178761) (lf 3178761))) (node (node (lf 1712273) (lf 85769020833820) (lf 8781587028970692018232) (lf 1712273)) (node (lf 11363446580124630417428) (lf 918833286070501428) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 136903762043093) (lf 1035953265735155812) (lf 136903762043093) (lf 136903762043093)) (node (lf 3506491) (lf 7453313342881852227592) (lf 3506491) (lf 3506491))) (node (node (lf 50031738724379) (lf 1116978477548781596) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126002723126591642) (lf 954863182601158710) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15369543845) (lf 1103489670777962516) (lf 15369543845) (lf 15369543845)) (node (lf 3482023) (lf 7231952416195958210572) (lf 3482023) (lf 3482023))) (node (node (lf 55528894341157) (lf 116554273030184) (lf 55528894341157) (lf 55528894341157)) (node (lf 1477229061658451976) (lf 1116994970223198266) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 2007267) (lf 1130525563401519142) (lf 2007267) (lf 2007267)) (node (lf 954857688331354156) (lf 7674593214670058078230) (lf 954857688331354156) (lf 954857688331354156))))) (node (node (node (node (lf 77978150488493595035746308) (lf 98962086723595) (lf 8781505945485701529622) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 123152416636968) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388872717) (lf 1026938369496236104) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147495) (lf 1130534360165761072) (lf 8121147495) (lf 8121147495))) (node (node (lf 95118293049477) (lf 1008923970718318603) (lf 7969786164642314584102) (lf 95118293049477)) (node (lf 7449468967) (lf 1035922479141044268) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 1035944470984310868) (lf 117112149942421) (lf 117112149942421)) (node (lf 3490073) (lf 6272568599774962565128) (lf 3490073) (lf 3490073))) (node (node (lf 5704687637) (lf 9150395794262824747036) (lf 5704687637) (lf 5704687637)) (node (lf 101717107957927) (lf 1008905279020679220) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364451359) (lf 1130496974085505032) (lf 69825364451359) (lf 69825364451359)) (node (lf 3457357) (lf 6124985642184786214924) (lf 3457357) (lf 3457357))) (node (node (lf 10537361557) (lf 954862082686615592) (lf 10537361557) (lf 10537361557)) (node (lf 12752191664) (lf 1008906379203444790) (lf 12752191664) (lf 12752191664)) (node (lf 16711999717) (lf 1130522263792844822) (lf 16711999717) (lf 16711999717)) (node (lf 85771235426332) (lf 6125057704176870785044) (lf 85771235426332) (lf 85771235426332)))) (node (node (node (lf 1409392645) (lf 100061598367755) (lf 8191102050933888303130) (lf 1409392645)) (node (lf 26940786647049) (lf 8264952087519248678956) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062963875027648652) (lf 125352782102600) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2039929) (lf 1130525565012131902) (lf 2039929) (lf 2039929))) (node (node (lf 647215) (lf 1117015860944044043) (lf 7969786166841337839658) (lf 647215)) (node (lf 11215841098488869093392) (lf 819754093060210740) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16577667287) (lf 9150621006130030886998) (lf 16577667287) (lf 16577667287)) (node (lf 3309863) (lf 6789140484234552836104) (lf 3309863) (lf 3309863))) (node (node (lf 5838725143) (lf 1026906483658915868) (lf 5838725143) (lf 5838725143)) (node (lf 1515577) (lf 1035926878798266420) (lf 1515577) (lf 1515577)) (node (lf 6510338129) (lf 1130484879725854732) (lf 6510338129) (lf 6510338129)) (node (lf 3359067) (lf 7453160222693544607756) (lf 3359067) (lf 3359067))) (node (node (lf 12819095707) (lf 1026920777309929512) (lf 12819095707) (lf 12819095707)) (node (lf 55531042086981) (lf 1026922976333332538) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906480301) (lf 1130494776941264932) (lf 15906480301) (lf 15906480301)) (node (lf 1116978478823964700) (lf 6789194534027151147028) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 188423) (lf 102260621656075) (lf 8191102056431446442020) (lf 188423)) (node (lf 837764100167843978) (lf 837764094731173932) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1958095) (lf 963882478899740748) (lf 1958095) (lf 1958095)) (node (lf 991329) (lf 1103503968992739416) (lf 991329) (lf 991329))) (node (node (lf 5435957261) (lf 136347898544139) (lf 7969930285327948841008) (lf 5435957261)) (node (lf 12148170899) (lf 918833285130944564) (lf 12148170899) (lf 12148170899)) (node (lf 8120901719) (lf 8456585306) (lf 8120901719) (lf 8120901719)) (node (lf 3375413) (lf 6789167505832317108232) (lf 3375413) (lf 3375413))) (node (node (lf 3825377289) (lf 8412679153700431380508) (lf 3825377289) (lf 3825377289)) (node (lf 1531963) (lf 100062672257078) (lf 1531963) (lf 1531963)) (node (lf 1035953273856082082) (lf 1103466581033435156) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408231) (lf 7969732107153134878732) (lf 3408231) (lf 3408231))) (node (node (lf 12013838499) (lf 123151745351720) (lf 12013838499) (lf 12013838499)) (node (lf 15503909071) (lf 1035930175722438714) (lf 15503909071) (lf 15503909071)) (node (lf 1941681) (lf 1130496976098770982) (lf 1941681) (lf 1941681)) (node (lf 7113867275) (lf 7010456384819777716246) (lf 7113867275) (lf 7113867275)))) (node (node (node (lf 352267) (lf 1008918476045942860) (lf 7969822192339821985828) (lf 352267)) (node (lf 130304007577765) (lf 918828888023990316) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839167571) (lf 963886874530332756) (lf 5839167571) (lf 5839167571)) (node (lf 3178765) (lf 7969624018563054534664) (lf 3178765) (lf 3178765))) (node (node (lf 1812127763) (lf 7527046286976412385308) (lf 7969930296323065118788) (lf 1812127763)) (node (lf 101716973740181) (lf 918833288486420532) (lf 101716973740181) (lf 101716973740181)) (node (lf 123159866687700) (lf 125352782151780) (lf 123159866687700) (lf 123159866687700)) (node (lf 3244351) (lf 8781478916191355863048) (lf 3244351) (lf 3244351))) (node (node (lf 85232590831888008332066826) (lf 819749693805658152) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216705583) (lf 954863183674900534) (lf 69823216705583) (lf 69823216705583)) (node (lf 1612353545167495266) (lf 1103500665894404116) (lf 1612353545167495266) (lf 1612353545167495266)) (node (lf 3473779) (lf 8781532961585907662860) (lf 3473779) (lf 3473779))) (node (node (lf 125906229436579) (lf 116555346772008) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979623499) (lf 963882476215304264) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023651) (lf 1130507971483648042) (lf 2023651) (lf 2023651)) (node (lf 1026915279751708683) (lf 7010528442413815775254) (lf 1026915279751708683) (lf 1026915279751708683))))) (node (node (node (node (lf 1597573) (lf 1026919680415924276) (lf 8191237156723686408214) (lf 1597573)) (node (lf 100067236438178) (lf 125352782102568) (lf 100067236438178) (lf 100067236438178)) (node (lf 1495237412451287052) (lf 117656200593480) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8523800663) (lf 1130514569493037112) (lf 8523800663) (lf 8523800663))) (node (node (lf 6346382602072256233604) (lf 123154631229530) (lf 7453313359374526644262) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 1008900881645305900) (lf 12819243183) (lf 12819243183)) (node (lf 9002984002601856041108) (lf 1008923970718351446) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244315) (lf 7453160220494521352200) (lf 3244315) (lf 3244315))) (node (node (lf 117110136283283) (lf 7822239228152575868956) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107859607) (lf 1116991671688183860) (lf 101717107859607) (lf 101717107859607)) (node (lf 105785658228184424395685918) (lf 1130504670667014152) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244369) (lf 7010429357724455305228) (lf 3244369) (lf 3244369))) (node (node (lf 1302559) (lf 1026919677798285352) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 9150611981338590085174) (lf 13624713411) (lf 13624713411)) (node (lf 61030076604459) (lf 1130493676758532122) (lf 61030076604459) (lf 61030076604459)) (node (lf 819740897712504843) (lf 7231862348601457147924) (lf 819740897712504843) (lf 819740897712504843)))) (node (node (node (lf 4630814725) (lf 100062672109579) (lf 8191120065332397817882) (lf 4630814725)) (node (lf 10920724719606218145800) (lf 9150395803058917769260) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 7449747535) (lf 8456585288) (lf 7449747535) (lf 7449747535)) (node (lf 1121531563521802424) (lf 1103500669115629636) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1433745) (lf 1035953265466703883) (lf 7674674290458467172394) (lf 1433745)) (node (lf 1450159) (lf 819754094268170292) (lf 1450159) (lf 1450159)) (node (lf 16577716439) (lf 1117010363788755030) (lf 16577716439) (lf 16577716439)) (node (lf 3162411) (lf 7969732104954111623176) (lf 3162411) (lf 3162411))) (node (node (lf 118209782210711) (lf 7822338307344378200092) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655849) (lf 837769591081353270) (lf 3825655849) (lf 3825655849)) (node (lf 15101272273) (lf 1130493675819008012) (lf 15101272273) (lf 15101272273)) (node (lf 3490139) (lf 6125012663782550487052) (lf 3490139) (lf 3490139))) (node (node (lf 14966841503) (lf 100064014286888) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 102263037689914) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826438324303) (lf 1103483074781839396) (lf 69826438324303) (lf 69826438324303)) (node (lf 94567328481320) (lf 7969822183543728963604) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 4899086345) (lf 1035930178205564986) (lf 7010528450110397169700) (lf 4899086345)) (node (lf 26941055131661) (lf 9150422824656682041388) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395977) (lf 1117004865827717196) (lf 53331750395977) (lf 53331750395977)) (node (lf 3252619) (lf 1130534363252768862) (lf 3252619) (lf 3252619))) (node (node (lf 9731940489) (lf 819740897712603164) (lf 7453367412465659838520) (lf 9731940489)) (node (lf 12550824099) (lf 1008905279020531764) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865737) (lf 9150612004428334268512) (lf 66526426865737) (lf 66526426865737)) (node (lf 3506485) (lf 6789194527430081380360) (lf 3506485) (lf 3506485))) (node (node (lf 1261038683465875464) (lf 1116978477548650524) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1414164371814563866) (lf 7896125297933001785398) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1603336999258325028) (lf 1103473178103300116) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3441003) (lf 6789167508031340363788) (lf 3441003) (lf 3441003))) (node (node (lf 15235080355) (lf 8456306728) (lf 15235080355) (lf 15235080355)) (node (lf 15436792014) (lf 8412724206189379584058) (lf 15436792014) (lf 15436792014)) (node (lf 974931) (lf 1130504672680280102) (lf 974931) (lf 974931)) (node (lf 8456044555) (lf 6272631657866327261206) (lf 8456044555) (lf 8456044555)))) (node (node (node (lf 1400971) (lf 1117004867103031372) (lf 7453367401470543560740) (lf 1400971)) (node (lf 1062946280693907596) (lf 918828890439909420) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916739) (lf 963886876946251860) (lf 14295916739) (lf 14295916739)) (node (lf 3293453) (lf 6493920521460625080328) (lf 3293453) (lf 3293453))) (node (node (lf 10403094675) (lf 8412490002516081475612) (lf 8781587038866296668234) (lf 10403094675)) (node (lf 1098979476296319124) (lf 8412670159695316156468) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 52232909840411) (lf 1117019159881777254) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 7674728314962298044424) (lf 3547567) (lf 3547567))) (node (node (lf 102815008792731) (lf 954857684640038952) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732696719070564040734) (lf 8412679167994082541622) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1892579) (lf 1130534358286712852) (lf 1892579) (lf 1892579)) (node (lf 3375481) (lf 5682272796012252938260) (lf 3375481) (lf 3375481))) (node (node (lf 125906229436549) (lf 1026938369496236072) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291179273090748661770) (lf 112157300195400) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056403) (lf 1103500667370799146) (lf 2056403) (lf 2056403)) (node (lf 94567328989228) (lf 7969759134248457289750) (lf 94567328989228) (lf 94567328989228)))))) (node (node (node (node (node (lf 286727) (lf 837768496066019380) (lf 7231952421693516349462) (lf 286727)) (node (lf 8412526040113556504708) (lf 125351037190184) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 927853687049044106) (lf 1026937269984591944) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9224480056518695862450) (lf 1130507971886301232) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 80999653353768227677749252) (lf 1026937269984591883) (lf 8191327236412815376420) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 954857687458938924) (lf 3288719399) (lf 3288719399)) (node (lf 48933972369477) (lf 8486511196778003169364) (lf 48933972369477) (lf 48933972369477)) (node (lf 3260687) (lf 7674512142180183867400) (lf 3260687) (lf 3260687))) (node (node (lf 14161207443) (lf 7527082315773431414812) (lf 14161207443) (lf 14161207443)) (node (lf 34638441930791) (lf 963869282344288308) (lf 34638441930791) (lf 34638441930791)) (node (lf 1826911) (lf 1130484879457419272) (lf 1826911) (lf 1826911)) (node (lf 3490121) (lf 7969930263337716285448) (lf 3490121) (lf 3490121))) (node (node (lf 837755303000948874) (lf 1035922479140667432) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12819292335) (lf 1008906378532306998) (lf 12819292335) (lf 12819292335)) (node (lf 16577781927) (lf 1130500273559961622) (lf 16577781927) (lf 16577781927)) (node (lf 3506553) (lf 6789077440436839301140) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1597587) (lf 98964502642699) (lf 8781623039076013375510) (lf 1597587)) (node (lf 26940786663461) (lf 136347898544168) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724033677) (lf 1026943867054456904) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130791) (lf 1103512762938409016) (lf 16712130791) (lf 16712130791))) (node (node (lf 253969) (lf 136347495645195) (lf 8781505954281794551846) (lf 253969)) (node (lf 12819226791) (lf 9150611975841031946284) (lf 12819226791) (lf 12819226791)) (node (lf 12618104422856315822162) (lf 1008923971389489238) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3440925) (lf 6125012661583527231496) (lf 3440925) (lf 3440925))) (node (node (lf 810733704834072708) (lf 819740902544556060) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135801968320663) (lf 9150593965840568942644) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008928926440472734) (lf 1103496267042521096) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3473749) (lf 8191020978444014092300) (lf 3473749) (lf 3473749))) (node (node (lf 6375596055) (lf 837769590141796392) (lf 6375596055) (lf 6375596055)) (node (lf 1859779) (lf 100064014712886) (lf 1859779) (lf 1859779)) (node (lf 1630361895557480490) (lf 1130507970409906202) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 954848888546885643) (lf 7231871355800711905300) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 10000375941) (lf 102259413696523) (lf 6272640672762163413028) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 8264961094718503436332) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712335) (lf 9150539935839179931724) (lf 1712335) (lf 1712335)) (node (lf 8523735135) (lf 1130522267282505802) (lf 8523735135) (lf 8523735135))) (node (node (lf 1433759) (lf 1117019159478976523) (lf 7231952435987167510576) (lf 1433759)) (node (lf 1466419) (lf 9150404814656219037748) (lf 1466419) (lf 1466419)) (node (lf 48934106603593) (lf 1035953265466703962) (lf 48934106603593) (lf 48934106603593)) (node (lf 3375405) (lf 7231871349203642138632) (lf 3375405) (lf 3375405))) (node (node (lf 963870386419851410) (lf 954848888949997596) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8120639541) (lf 837769594705231926) (lf 8120639541) (lf 8120639541)) (node (lf 6778806339) (lf 1130507969470382092) (lf 6778806339) (lf 6778806339)) (node (lf 3375461) (lf 6125057699778824273932) (lf 3375461) (lf 3375461))) (node (node (lf 1843345) (lf 102261695397928) (lf 1843345) (lf 1843345)) (node (lf 1026937276964839618) (lf 7896161328929044070458) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131407076245678) (lf 1130514568150859812) (lf 131407076245678) (lf 131407076245678)) (node (lf 102263909990440) (lf 7674728321559367811092) (lf 102263909990440) (lf 102263909990440)))) (node (node (node (lf 9664798852) (lf 112159514787912) (lf 7231916400593078714404) (lf 9664798852)) (node (lf 1351104630041640972) (lf 1026915279751938092) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027448525) (lf 1008918475173527628) (lf 14027448525) (lf 14027448525)) (node (lf 3449251) (lf 6272523563778688778248) (lf 3449251) (lf 3449251))) (node (node (lf 11879456905) (lf 85767947091996) (lf 8191264197013148352568) (lf 11879456905)) (node (lf 31339638464533) (lf 98964502806580) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120967257) (lf 1117015860944126048) (lf 8120967257) (lf 8120967257)) (node (lf 3391803) (lf 7969786148149640167432) (lf 3391803) (lf 3391803))) (node (node (lf 1269787) (lf 9150611967044938924060) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078634) (lf 9150503894947532996662) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 125909316706469) (lf 1130504671472320532) (lf 125909316706469) (lf 125909316706469)) (node (lf 3285391) (lf 7010555458514021908492) (lf 3285391) (lf 3285391))) (node (node (lf 29140078370853) (lf 1117004865827602472) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933703852041) (lf 9150611983537613340730) (lf 48933703852041) (lf 48933703852041)) (node (lf 1666396739890462770) (lf 1130517866820010022) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 837764092583575559) (lf 8191093041535610290198) (lf 837764092583575559) (lf 837764092583575559))))) (node (node (node (node (lf 286739) (lf 954862086377865268) (lf 8781478923887937257494) (lf 286739)) (node (lf 56628540137507) (lf 8456454184) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535388921925) (lf 116556688949320) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007221) (lf 1103500667773452336) (lf 2007221) (lf 2007221))) (node (node (lf 95118293082253) (lf 116556688949259) (lf 7010528451209908797478) (lf 95118293082253)) (node (lf 4228243499) (lf 963864886713696300) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522401300) (lf 9150611997831264501844) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3277079) (lf 5682272789415183171592) (lf 3277079) (lf 3277079))) (node (node (lf 1220629) (lf 8412526031313100505116) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 963869283418030132) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232909938767) (lf 1130493675550572552) (lf 52232909938767) (lf 52232909938767)) (node (lf 3342667) (lf 5534689831825006821388) (lf 3342667) (lf 3342667))) (node (node (lf 156132597514260) (lf 819754091852234792) (lf 156132597514260) (lf 156132597514260)) (node (lf 1564857) (lf 100064014581814) (lf 1564857) (lf 1564857)) (node (lf 16577847527) (lf 1130514567211335702) (lf 16577847527) (lf 16577847527)) (node (lf 3416479) (lf 7969669061156398088212) (lf 3416479) (lf 3416479)))) (node (node (node (lf 872488965) (lf 100060390408203) (lf 7969732114849716273178) (lf 872488965)) (node (lf 26940786663433) (lf 7822230229749414133804) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707800064226900869260) (lf 1035953265466703944) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577781943) (lf 1130517868430622782) (lf 16577781943) (lf 16577781943))) (node (node (lf 647175) (lf 1026943869671735392) (lf 7969930279830390702118) (lf 647175)) (node (lf 1450033) (lf 1116987273641803820) (lf 1450033) (lf 1450033)) (node (lf 119311441748119) (lf 9150611998930776129622) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162407) (lf 6125057697579801018376) (lf 3162407) (lf 3162407))) (node (node (lf 954862087519248516) (lf 837755301054070812) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9076626847213796245654) (lf 1026919679543509044) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609909481630) (lf 1130525561388253192) (lf 122609909481630) (lf 122609909481630)) (node (lf 3408215) (lf 6272568601973985820684) (lf 3408215) (lf 3408215))) (node (node (lf 1564831) (lf 963870381587218472) (lf 1564831) (lf 1564831)) (node (lf 46734412161093) (lf 963872580610621498) (lf 46734412161093) (lf 46734412161093)) (node (lf 1941677) (lf 1130525562596212762) (lf 1941677) (lf 1941677)) (node (lf 1008892087766876188) (lf 8191102047635353419796) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 13221666949) (lf 954865384912748602) (lf 7231871364596804927524) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 819749698637578284) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972619) (lf 8412679180088710447180) (lf 14966972619) (lf 14966972619)) (node (lf 14093884494345342271550) (lf 1130522267685158992) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1187857) (lf 136348770959466) (lf 8781478938181588418608) (lf 1187857)) (node (lf 12282405043) (lf 837768493851426868) (lf 12282405043) (lf 12282405043)) (node (lf 6510288983) (lf 1117019159478976602) (lf 6510288983) (lf 6510288983)) (node (lf 3211569) (lf 8191102041038283653128) (lf 3211569) (lf 3211569))) (node (node (lf 3825393673) (lf 9150539909450900865052) (lf 3825393673) (lf 3825393673)) (node (lf 16711622839) (lf 1008906378532159542) (lf 16711622839) (lf 16711622839)) (node (lf 15369789603) (lf 1130525561656688652) (lf 15369789603) (lf 15369789603)) (node (lf 3506533) (lf 7010501415318493364236) (lf 3506533) (lf 3506533))) (node (node (lf 2886000675) (lf 116553870278696) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172895966150788) (lf 954865384040333370) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1958065) (lf 1130522264732368932) (lf 1958065) (lf 1958065)) (node (lf 125353654517800) (lf 7969930269934786052116) (lf 125353654517800) (lf 125353654517800)))) (node (node (node (lf 9664798852) (lf 136348770959432) (lf 7231952429390097743908) (lf 9664798852)) (node (lf 95119232770189) (lf 94566456295468) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206673) (lf 1117004865827848268) (lf 15101206673) (lf 15101206673)) (node (lf 3211529) (lf 7231754255613330292744) (lf 3211529) (lf 3211529))) (node (node (lf 14027202705) (lf 1116978477548240924) (lf 8191327247407931654200) (lf 14027202705)) (node (lf 1387137825643986964) (lf 8265060178308352278580) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136904298930391) (lf 9150621013826612281444) (lf 136904298930391) (lf 136904298930391)) (node (lf 3522875) (lf 7674674271766769500168) (lf 3522875) (lf 3522875))) (node (node (lf 50031738740763) (lf 85770363551772) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227823600260169882) (lf 8265096208204882935862) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 130307497435301) (lf 1130514567077117972) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359091) (lf 7453313345080875483148) (lf 3359091) (lf 3359091))) (node (node (lf 88253503491431971867082756) (lf 1008922871206674472) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12101460473106039078920) (lf 102263037968442) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2007251) (lf 1130534359494672422) (lf 2007251) (lf 2007251)) (node (lf 963864887586111532) (lf 7969741119849947774998) (lf 963864887586111532) (lf 963864887586111532))))) (node (node (node (node (lf 1138821) (lf 98965375369268) (lf 7453367393773962166294) (lf 1138821)) (node (lf 88859811120685952419553286) (lf 1117015860944044072) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1495239061920104516) (lf 1035945568885194824) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 8121147479) (lf 1103486374658949176) (lf 8121147479) (lf 8121147479))) (node (node (lf 112710479093893) (lf 117657073172566) (lf 8781442903887011250214) (lf 112710479093893)) (node (lf 7449600047) (lf 1116987273641672748) (lf 7449600047) (lf 7449600047)) (node (lf 119311307415701) (lf 1117009263874359380) (lf 119311307415701) (lf 119311307415701)) (node (lf 3522841) (lf 6493929528659879837704) (lf 3522841) (lf 3522841))) (node (node (lf 46732801187861) (lf 810733703289798684) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957911) (lf 1026919677798596660) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825364418639) (lf 1103478674856214536) (lf 69825364418639) (lf 69825364418639)) (node (lf 3490125) (lf 6272559594774731063308) (lf 3490125) (lf 3490125))) (node (node (lf 10537361549) (lf 963869282075574312) (lf 10537361549) (lf 10537361549)) (node (lf 1597507) (lf 9150593966940080570422) (lf 1597507) (lf 1597507)) (node (lf 2040039) (lf 1103503964563554326) (lf 2040039) (lf 2040039)) (node (lf 774704907143184412) (lf 6272631656766815633428) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 2483134469) (lf 100064886997046) (lf 6494019610548032061466) (lf 2483134469)) (node (lf 31338833158153) (lf 8412526040109193527340) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695823) (lf 1117019159478976584) (lf 1695823) (lf 1695823)) (node (lf 1693419988264353848) (lf 1130534361105285182) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 81605370723245044590002182) (lf 1117015862219309152) (lf 7010591503803715354666) (lf 81605370723245044590002182)) (node (lf 1369121227842879504) (lf 7527091336166825705524) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14564384919) (lf 1035945570495938646) (lf 14564384919) (lf 14564384919)) (node (lf 3375401) (lf 7010501413119470108680) (lf 3375401) (lf 3375401))) (node (node (lf 5838921751) (lf 1035913683047874588) (lf 5838921751) (lf 5838921751)) (node (lf 31339772813353) (lf 1116991671688314932) (lf 31339772813353) (lf 31339772813353)) (node (lf 123710025179345) (lf 1130485979237498892) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391835) (lf 7674521151578461880332) (lf 3391835) (lf 3391835))) (node (node (lf 14966579355) (lf 1035927976698888232) (lf 14966579355) (lf 14966579355)) (node (lf 97926681079912863791333380) (lf 1035930175722291258) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1957999) (lf 1130496975964553252) (lf 1957999) (lf 1957999)) (node (lf 85771236130844) (lf 7969786154746709934100) (lf 85771236130844) (lf 85771236130844)))) (node (node (node (lf 319495) (lf 102263910252602) (lf 8781397866791225835556) (lf 319495)) (node (lf 837765199679471754) (lf 8264979109117012951084) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040845519) (lf 1008918473160212556) (lf 16040845519) (lf 16040845519)) (node (lf 3187075) (lf 1130525566756962392) (lf 3187075) (lf 3187075))) (node (node (lf 3288473609) (lf 136348771008632) (lf 8191327243009885143088) (lf 3288473609)) (node (lf 12550856883) (lf 954862082686779444) (lf 12550856883) (lf 12550856883)) (node (lf 53332287332425) (lf 136347898544218) (lf 53332287332425) (lf 53332287332425)) (node (lf 3391797) (lf 7674611221371986198536) (lf 3391797) (lf 3391797))) (node (node (lf 5972860937) (lf 8486466129995403804700) (lf 5972860937) (lf 5972860937)) (node (lf 34638576050203) (lf 1116992771199664182) (lf 34638576050203) (lf 34638576050203)) (node (lf 1876069) (lf 1130488178797658132) (lf 1876069) (lf 1876069)) (node (lf 3457383) (lf 8781388846397831544844) (lf 3457383) (lf 3457383))) (node (node (lf 15235063971) (lf 125351037042728) (lf 15235063971) (lf 15235063971)) (node (lf 14362984642) (lf 102261695660090) (lf 14362984642) (lf 14362984642)) (node (lf 1712305) (lf 1103478676869480486) (lf 1712305) (lf 1712305)) (node (lf 9329000488) (lf 7231817313704694988822) (lf 9329000488) (lf 9329000488)))) (node (node (node (lf 614411) (lf 1026932871938015243) (lf 8781478931584518651940) (lf 614411)) (node (lf 130303739076749) (lf 8412634126500250615852) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 8265105231896812109908) (lf 6107603027) (lf 6107603027)) (node (lf 3195149) (lf 5534689829625983565832) (lf 3195149) (lf 3195149))) (node (node (lf 3422773267) (lf 7822194192156302082076) (lf 8191327254005001420868) (lf 3422773267)) (node (lf 99517816152213) (lf 7896161325630509187124) (lf 99517816152213) (lf 99517816152213)) (node (lf 136354006221012) (lf 1117018060370149476) (lf 136354006221012) (lf 136354006221012)) (node (lf 3277119) (lf 7969849198544423469064) (lf 3277119) (lf 3277119))) (node (node (lf 85232590957989897477251082) (lf 837764092583575592) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823216705567) (lf 954863185017077814) (lf 69823216705567) (lf 69823216705567)) (node (lf 13208400242012121219110) (lf 1130522263658627092) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3506547) (lf 7674755338759085572108) (lf 3506547) (lf 3506547))) (node (node (lf 99517413499013) (lf 116556688949288) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829979639883) (lf 1008918473160097864) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023635) (lf 1130511270018580522) (lf 2023635) (lf 2023635)) (node (lf 1026915282369413164) (lf 7231889371298733047830) (lf 1026915282369413164) (lf 1026915282369413164))))) (node (node (node (node (lf 1204363) (lf 98963160465419) (lf 7674755344256643710998) (lf 1204363)) (node (lf 126455515504802) (lf 1117019159478976552) (lf 126455515504802) (lf 126455515504802)) (node (lf 1495239061920055308) (lf 123151745499208) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8523800631) (lf 1130517868027969592) (lf 8523800631) (lf 8523800631))) (node (node (lf 7526974222789667537028) (lf 125351037190155) (lf 7674674288259443916838) (lf 7526974222789667537028)) (node (lf 16040468655) (lf 9150593961442522431532) (lf 16040468655) (lf 16040468655)) (node (lf 1098995421161226388) (lf 1026938369496268886) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3277083) (lf 7674521149379438624776) (lf 3277083) (lf 3277083))) (node (node (lf 99516339626117) (lf 7896026204447548293148) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642841255) (lf 98964502954036) (lf 105015642841255) (lf 105015642841255)) (node (lf 105785658223678075989245982) (lf 1130507969201946632) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3342673) (lf 7231790286609372577804) (lf 3342673) (lf 3342673))) (node (node (lf 2080595991) (lf 1035926877187244072) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 1026920779055136822) (lf 14161584323) (lf 14161584323)) (node (lf 58830516477995) (lf 1130494776270176282) (lf 58830516477995) (lf 58830516477995)) (node (lf 819740903416971292) (lf 7969732111551181389844) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 9463472261) (lf 100064887128118) (lf 7231952423892539605018) (lf 9463472261)) (node (lf 10920724719606218129416) (lf 810742499382820908) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 6375989323) (lf 136347898544200) (lf 6375989323) (lf 6375989323)) (node (lf 2056379) (lf 1103503967650562116) (lf 2056379) (lf 2056379))) (node (node (lf 1695889) (lf 1117018059967332363) (lf 8191183124523274141738) (lf 1695889)) (node (lf 11879686289) (lf 8264961099116549947444) (lf 11879686289) (lf 11879686289)) (node (lf 14967038103) (lf 1026943867054456922) (lf 14967038103) (lf 14967038103)) (node (lf 3195179) (lf 8781388844198808289288) (lf 3195179) (lf 3195179))) (node (node (lf 100066162565266) (lf 8412634117704157593628) (lf 100066162565266) (lf 100066162565266)) (node (lf 66524279136297) (lf 837769592289312822) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709958062288) (lf 1130494775330652172) (lf 123709958062288) (lf 123709958062288)) (node (lf 3539291) (lf 6272586616372495335436) (lf 3539291) (lf 3539291))) (node (node (lf 1302685) (lf 102259413696552) (lf 1302685) (lf 1302685)) (node (lf 125908377247941) (lf 918836584605384762) (lf 125908377247941) (lf 125908377247941)) (node (lf 13503516619794991923246) (lf 1130504672546062372) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 98959536488459) (lf 8191183112428646236180) (lf 98959536488459) (lf 98959536488459)))) (node (node (node (lf 40134926016521) (lf 102263910383674) (lf 7231889378995314442276) (lf 40134926016521)) (node (lf 24741897609229) (lf 837764097147093036) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553310987325458780586000) (lf 112158642487372) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3260675) (lf 5460866824533992112136) (lf 3260675) (lf 3260675))) (node (node (lf 1187981) (lf 837755296490520604) (lf 7674728341350577111096) (lf 1187981)) (node (lf 12550824083) (lf 1026919677798449204) (lf 12550824083) (lf 12550824083)) (node (lf 5973385289) (lf 1026943868799320160) (lf 5973385289) (lf 5973385289)) (node (lf 3522869) (lf 7010555456314998652936) (lf 3522869) (lf 3522869))) (node (node (lf 1261056277933637652) (lf 85770363420700) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1414162721943142426) (lf 918834385582129206) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1603336999258325028) (lf 1130494775867523092) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457387) (lf 7231889365801174908940) (lf 3457387) (lf 3457387))) (node (node (lf 12013887651) (lf 954875276826345512) (lf 12013887651) (lf 12013887651)) (node (lf 126458200178882) (lf 8486511182484352008250) (lf 126458200178882) (lf 126458200178882)) (node (lf 974899) (lf 1130507971215212582) (lf 974899) (lf 974899)) (node (lf 9329164328) (lf 6493992586751244533782) (lf 9329164328) (lf 9329164328)))) (node (node (node (lf 1663115) (lf 112159515197516) (lf 7969876235535350530084) (lf 1663115)) (node (lf 1062944631225090188) (lf 8265096202707324796972) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916691) (lf 1008922871206723668) (lf 14295916691) (lf 14295916691)) (node (lf 3326221) (lf 6789068426640514777096) (lf 3326221) (lf 3326221))) (node (node (lf 12013707411) (lf 9150359765465805717532) (lf 8781650089261079969866) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 8486457135990288580660) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1558297154224275530) (lf 136347898544234) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227973) (lf 7969876220142187741192) (lf 3227973) (lf 3227973))) (node (node (lf 102814874558611) (lf 963864884028997672) (lf 102814874558611) (lf 102814874558611)) (node (lf 96114251522628260181950494) (lf 8486466144289054965814) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504007335) (lf 1130488178931875862) (lf 15504007335) (lf 15504007335)) (node (lf 3408249) (lf 6051207677487115059220) (lf 3408249) (lf 3408249))) (node (node (lf 810742502000967812) (lf 117654858416168) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99740291233317385855918090) (lf 1117004865827602504) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056371) (lf 1130522265135022122) (lf 2056371) (lf 2056371)) (node (lf 1116987273641295883) (lf 7231916392896497319958) (lf 1116987273641295883) (lf 1116987273641295883)))))))
set_option maxRecDepth 524288 in
private def p34936 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac12e8d5100f2096c6e98049071e38a404e81991afa01240aa86b2a3b7195c38c8460a3b31a6c3c68682a3af18fc8eac07b0309474e06e8064a39f06d48d1519b81f604fa359c0651a6102ae34787670d6501ae31f81af239e01ac1a5919b071501ae8e7838d1c2a06bc055806b0c7e08046e982271bde466c18c838aa39f02ac0358e29239e08046e9823323a30e4470a51cf9c5202ac03585ff0bd60bec17e804d040607446f7822d046234c48958e14a33702ac05e82a7053a37bc8cd8e14a39b010c03251cb8f261dba8e4c63f0c9f01f432751c78846102289fc07f227d467e33186b48157260405581bd036a39746d887f789fa46ea3adc03f00c909163c7875a8157467c4c4863f12ee1ef43fb8e03048a02aa8cfc7bd0c7e25dc4c088d9030a467a515c6b5016e198c34448fb8c7e471a3fbc63f0c9f0a8c12940ab8f721eec4c0898d01560e440e28e151306470428582099ca602b68918e5c815718fc05680b1033a47246d8819f1b36082405588fb07161b3418283230cae37bc35782110fee072c70187bd22d508268e48db1033e366c1c78e29033a01ac32791cb041204fc1918def045208c46e98d31009a44c2104c5ff0bd628ac17e82018402006c1044a2b8c7e17fc2f58a2aa397067c6cd863f0bfe17ac00c802501f6080c515cdd3060207ac519816f145547260ce863f00f606140c481950032040c6be8d9b029244c469848fb8162029c1c882b31c291fde05880ad02d3073c10840ab833a030c06582a7053a0a8c8e48def1c2a380c72e81cf0a56067405880ab014e1fdc1598db10d9a195c35e81c5048e05bc0b488fa8fef18fc3fb51c98c7e069c0d18d9b1b62471e0818188a38b0acc8e1c0b70d9a1e2c34051c181b60acc36686570d0202dc21c91baa37f011c04e51bd887e46ee8ac8e4aa373262c328898ca36f46b46e951b58c7e46ce05d91b1817a0e2a8d7c2a7235b074410e406b8b3201aa8d5c2a72353074410f406ba35229b40358d3100c2262a8d4c65114de263403580611a6101ae03591a78c8217ec2f58043008a15c28d2c01d005207fa8d1c63f234301ec0c4519f82da36c28cec5fd0be60f641ed845309812a4e229853e8c9f2aa43278651154d193e8ce919f0c9e2a4c55485fd0be617ac2838511151613bc31e831b098146768ce919f95262aa454d850b0c9f193c72e519d8c7e46740e0838aa33b02f4153829d1c2a37bc4c2919b845e01b46985179a2f21b928ccc60d09da18f28cbc1db03ba181a048c091086946560b6818ea3271dfc36bc78f0dad46463079190894f18842535191859e0bf28c7c62b0c120d3c31e518783ae00aa8bfc60908f613b4091849a8dc31e4c37051798f261b52782c47709152a9609b83108ee71dcc2f34aa388da17623fbc1c503091c9635386958f061c92327caa90ca62a6c0e288fd0c9e06dc3fb8a930306042c07e917f22f22a9c304864f02ce141c29c849b150211dc0898501031e1cd43c986a48c9f193c8bf466b889203b406646698cd21a52327c7f70c9e2aa43288aa70cd62a2c290852322ee165c551898514ce018454987f70a76071c2ec806d0b5a29dc552840907ea16e4782466b8cd62a4a52cc06109a63a82335caa90ca22a9c304850708f2071447e918f14b205b48c38501146e1cd41a8866b0d4a182429c818f0c7a043c2fc82fca31f128c3fb918f232206c429751918196460a8c7c4a3037a114c297518d8a020d6c39e87450dd9462e39091818f261cd2333c73109fe199c39c464fa30229645549179154e115c2db87f70a0e07140d881c711fa0334155829f0b8a0e5455183510c36193c51b51898bce1ce43c187728f231c84396c7930e59193e165834f2312292436a83730cd61e443275187859605b423c85010e6a1cf433586690daa1c84376835b230e462431e862b15520dcc5245189866a46128c3c4c309e22a0408b848aa30b044417551838c7e0da41b582dd04a146068c0863f0fee0da41b582dd054a09428c0c4570fee06f415581c7019945fe54d8653155145f6175917b8d4e1b663c186d8a2f319445545177858a0af4066517588f214028b9c5c90c8945c601280270aa945be31284cf22db04dc254516b8546093a8b4c2a104a1459e2d883bf08554596263916388ea12228b0c019004e0f228afc36906da01f40e982a304a1457625f84b90219456e1d18404a2b301fc22683a30815455e09380250409455615a91538d5e1e2c366436d8c7e0db2378c78b0de1454605f80c90391453e1ec862d07ad4536226914b87b245262be85850c0d451e16882faa28b031401541d783aa075c3035143889a0f5a8a0c07f1a5e44fe227840aa27b18ec27d513b88ae033289cc5f50c02130289bc43908c544d60729133835a0722898c0e500d144be07d8128a25b18fc5f7512b81ce01a2202c07f089a1012894cd2509fa34ba893c4c10c5a449288fc07f073a447a892c4470a530e6c1ec45258a5203242925123836214ec224852aa24303a4033511f88421114202511d888e0f5a88dc481090618142f782fb03fa07d401551198bfa17bc3225117854a094a88ac1d9049d444e1fa85a4a2231dfc3a4c78f0e91443e2fe85ef221b16d4322510b87ea1412085c10b0305442623e847f0055441e0ec82a104494416284847909fd440e266845d07d1) (ReplayFast.packedGroup 6 0x171c2b99155244949d617c81fea4e70064898525585964952930d159246d1af63c586bc9a7b498469e8d40a4e345646fc526f80ae0a2c32bc0b70d02195c936c6cd057149ae03e82a30c7e094c12c91eea4d31dec35852679b0a35840a48d14a4cb035c0698d02a3cb165c8f25263844e08bc687526184c209746db46718ef619c292fd1591a4949762ce8de2a4b7110492cd1591bc5484e02a80b7242604e292bc0db016d4956174917906b5494e3c986e4a4a30e7421a524f81920e2a367c6bf0d9e0ad2905cda52416389269ec25b1a79482e90591d6a49b18fc2ff85f3035e0e3c197838aa4971e3433b5249860a05a2923c65117d9491691c8e50a48748e46a751cb8bce472c3a352418c8e335291fc0490139197603b923f00ae06e491c8e01034619748e2523f819e035c0698d15247b1d6c6a0465d837248e470084fd034601dc02b88fb04b2196c05b80cf01ae034c68a8d4100ce48ba32dc25900ee015c31f86830d0a196c32e869b0e161ac410b8213060a003c00991b5071605d41fd80c30316103404280a31a8148ee3c686bea4234844358523988a6482291bcde31a4a489406b9154a46b02dc04492338d021e2c33a523181a6098415a522f80f200fc04e406780ce48b601f80410335471e22291c68ccb02dc332868aa4571a1405b5229837223ec31f838b060a0ae436686570d021abc05b821702de367a913c1cb04ad48960e78212a38f01e48e3521b8546095a905c1c50a55482625f852ea3fb11048fdd1591c1523ee03d88faa3bf01d412e80d3000d35168ef91e123920a9c31f838f1a8a37cc0d7838b064636140a78d1501ca052c03280411ac147d68ac8da89a8b486c03591df071e47848e482a70c8218fc0d7838b064647d46a28d3723f6096c69e91fd0bb147fe07291cca3fb03b40a791cd1a0547ee02a829100ea47ec8fe8d4b01da482411c91ff1a0548263de8989019a16742228d48a3ff08cc8e68d3ca3fb036c21e86d0a3f719040d392051a9d47d614880750c82097406991f523fa1ef44c0898d23f614546cc866b0bb147f66c49209046603948e68d80a3f726244c687b90b7a47128fac0d304ba0a4403a805523f6059c0cf922723fe08e411991fd01da03948fa843d1a5147f612e80752416033400b807f0ffa16748fe520b833e015421b814b2416111c8fa520b80ca01040218d5aa3ff0154069825d052201d48ff920b019a10dc368520b8c8203b42ec51ff80fe1ff42ce8e1ca3f717fc2f591fb1b4a468c8eb8195003200940c581c305fa01940ff92251b7d47ee06991fb244e08e48ff8d0b1b3a0394021920aa44f19043de8989131a16f400385d90cd6480a8fdc5ff0bd6468c8eb8195003200940c581c305fa01940ff91fb244b034c01b91f72447021c15992218cee1b3e3c686cea4370e3c153863f035e0e2c191921aa43f1904902521b9b0e486c702521d8082019290dc14b029e359468c9219808244c290bc07f088a033290ac77b0d19484e34692118ef61a128efc2a723be483e0e8920d8b12087a8fac28b23ea1b4605b8689056e198e33186d0a41736946d1823900ca342a904cd8904723422902d1230bb1480e9018daf034e35fa901c19f03463662900c59d1415001e14582b3238a1b3400380550cae361435e9159049216746c751f980e601d46d051f581b6035c69451df854e01e48ef806b0c8218fc2ff85eb04f606bc1c5831906460bec06f80cd23e247e48df91f5240625cc90282e71be636247028da505224802902cd651aa6355c1459201833e01cc21b8055238a036c900814b088e387a900c4471ae547d6320827b237e01e490285d908ce02848fa8d81240236fa8fac25b1b0a47d46f952079b42067c6c252059b0e38140a58d64a37f01e40cc91bea407190413d80791b0236fc900809d033247ea900c04723f7052c6ad51f9854e18fc1c5831923f600fc8fc51ff9b4a08cc6d1469f8ece1a7a8fec0651a4947ee153863f07160c6406f806523f347dc6dd8dbf0472343a8fbd1f71a3208dc70251f7846a08cc68e51f5829635828f5c1af019947964c4898d0b72261a8efc63f23bd01ae320863f00d6479403c91eb23a20a9c1c8827b23bf076412b51d1a3d6374c8f291df1bde474411591f4a3a347ac6e98def039a015c03582590c8218fc8e880a7016206741c88e1504f60a8c1c591f3860a47a28e8d1f323a147d63ad8d30a3e747ac6f791e500f201ac12c86410c7e0abc13d82a304ae006c01291cf1b6201cc8f991ef01b6035c72991211a6147ce15191e500f2477c21b91bd019a06f472e51ef850e015c8e251eb835e47aa8e0d1c1238a394c8de80aca3db0a9c19751eba3ca47c46d891ed060a01ac1398e1523d634c406b805304de380c142807500f2477c12c8387071e38a411c91ef019a195c21b86af238a05a40cf8def0646366a8f8c19723ad47be11c80d70d9a0aca8f6d1e500d609cc70a91eb1a62035c029826f1c060a1412c863f07160e3c1538e291bde08e40e782b30d9a195c35782110616366c09f80fb02aa35f28f5d1e50092477c03251e98566454c10851e78f161aba8f2c06b23c70e448f0c6410c7e09f4140807d05461aca8efc06b0c8218fc05c80bd057e037c13e91dd85021ace0e9825680d74724701806b0722385412e8d5101be472470183911c2a)) (q (ReplayFast.packedGroup 6 0x27d60d6813e92571f4c3eb8d7f0bd618fc2fe8d57142a36bc0dd892b17c21494259849b1b5a136c5e6492b8c7e24ac5e689f5028924ae31f81c5125528563eb8d570c7e2f5c89685110a162f445f089f5038a2f34495c113125527d62f585fd25391f5e31f885f0fae06ac0c247d7832a1f4c47d863f225a17ac2fe87d70936491c31f8bd7225a13b42788bd10a4a49ea3ebc63f179a23ec3e98d530bd617fc08a8acf05fa0d445f684e1038a13ec6ca47d5853646b23e9c63f10be44b43e981ab030a07143298be08fa71b8c31f8b43061a0c246d28d9f07264a7c15492b48dcb08d46ce46e38e6a18fc3718b430dca1f5c3e98da71c320e4c31f8acf0c82381c95b81ab23e2370c14081e714b51f4e371863f16861f5c39a87d3036a0e2c153829d071e4afc95d8e05044e36fa3e9c38f1b491b9637187350bd617fc37282fb05fa1f4c95f8da68fa718fc42f8a148dcb18fc371885f255217ac2ff92b28dc71b941c786e50dc61cd42f585ff0fa62b1417d82fd13ea013493c91af2452367c6d182312256342a3e9c6e50dc61cd431f87d5174a0d0c6c48da5026206d43e9838b0196482a3eac651174d1b9637187351b4e1b9494483431c311b9693e86e30dca2b143ea8cec8dcb0cd493e86e3174e0b2c1ad86e50f261b541758651174a18ec0a68e328fab0be43ea46e38dc61cd495792bf0fae386295fc63f072206bc1c582a7257a48a46d152bd835e0e442f585ff24f2473c8f882fd004a00648f081fea5771f5c6ee52af871e4abc37187351b4e4adc95cc3931c0d4ade03d86410c7e0abc0d58189030a47c40128019038607fc032827d1a3e095c11782a11bbd4abe37182f9255d1b8e2f585ff0dc60bec1c78ceca56b160c1114ced8bfe17ac17d83011b4e01ec95446e38dc61f5e19e87348e6f1e3c39b46e38fae187c16687350ca24ad41ad86e50dd21e4c3c186d50dc60ba418781eb041a33b4679859319f133b62cb859919d94ad63eb8651166e187c166873506b61ba43c186e3061e08342cb8b308faf0b3439a87d719fe186419f92b516720d6c37286e90f261e0c36a86e305d20c3c0f5820d19ea164c67d52b591a617ac2ff89f525524ace18092af871e49f43eacd6b0faa05240218d1ea55328541c78da6942b18fc94349f58bd617fc4fa47d7859a1cd419e87d693eb38646d2927905f91f5e39a85eb0bfe18fc1ad86e50f261b543eb8e191b4a06d493c838b05fa0a9c14e8b391bba381411382e88faf17ac2fe835116720bac0878115193218ec24d47d5829244c468f47d397162e9c2f985fd0a0e142c2888b95170213bc26047358faa1f4c6d3838f1b4a1cd40a7814b255d1f5651287d70c7e06ac0c281c5254d1f4e39a81310c7e271c51285ff0be60dc41b989b925520cb23c0c7830f011cd631f89c7141628942f585ff0be61cd44d089f51b120bf417d804d0fa649f41b989b925120cb40d680fb22620504685815b1b5a12cc6d7850b142a0714275912e8fa71cd44d085ff0bd627d417e82fb009a043c6c4863f138e282c51287d50fa61f5c1c881af255649e407d91311b4604fc0a08d0b060a0e1c191815b01ae367c6d68287244e12cc35a8daf250a1d0c28992b18d1202da4fac735134218fc4e38a2513ea0e3c93ecda711f6362a4fac373069626e239ac63f138e282c51285eb0bfa0b2c9588735066a0bac087927d11f6045408889f511da126c0e28a150a1636bc2598524a4fb18fc4e382cb25621cd419a82e903ca19046bf81ab23e234dc1c98d87050209844c447358c7e1f5c6c487351afe06ac0c4801901fa354c0aa91311a111cd61718a0b144a17ac2f988fb068e4acc51187210c7a1e4c93e873513ea045423b8d570a0203ec095850b038a2852958c63f138e0b2c51285ff0be61b7c36a86fd0f261cac37291e506b626e41b892b1065a362447d92b3941617ac2f98347144618f4261927d13ea0454782527d9416289427884ed142a149493e52b1944a18fc4e386d50f261b948f289b925530d3c95452af9aae4ab690c8d0aa55735fc93c8d529b13362447d8da48e471e3c39152a98ca2288a953c65314294a9616582eaa5470b2c1ad521d81ce4872950c2571be94a7e6d88641225a19349028daea53b13ac24d52998c7e4a6452d529b9b6219346d7522780ae18fc0b48211244e368294ccab106e6292a94bc641252b11ac2ec529385960ba2948ce2d088238da945c07b0c7e4a2a947c651166d4a360da838aa51709541298025018e468a944c8fb00f617ac2ff85f30c7e0cb456282fd250f06ac07e8188a5031954674527d8a1636ba47dc1b311f54796166837306b546fe06f91be8f731ee4035927d131a479494052839b4216746d4527d855e1ee46a2927d055e1ee46a2838f250d1ee61c792830f7249f4943cddd044e08bc6df91ff1a3949f61168233047236d48ff8d12a453367c1168da48f7b44a468547b9a39206bc2f985ff055618fc1c5838f25060cbc47d91f924fa26344bb89810f7a1ee494385c7019a15cc06781c3038e48a446c852b0a2605b46d75287886e11442258457250a471406d8e511c8613f46d5528582de14546d752838556160c22a85c6a50319444c5527f8896033293ec285050e375292cc43f24b149ee2888d98a4f303f48e752779202194447f51ef85560a1c02b91ef086e) (q (ReplayFast.packedGroup 6 0x95c129802904b2102c8e284411c9147060298293061a4ae406b92d7244e01cc0d5819d018e03046da91c10c9a110c95d51c18c7e470494f825904a54b5e06480c70b8e15cc8a98216a44f0a4c0d5819d018e030492c92270d5e1ac43c5877b0d9a1bd41be864d1b62173c6d180d705714ae60d58231045e4ae46d283931b454ae6115822f04620c3414981b1255e389671283931c254abe0638db506ae1acc950c3931be648a46df4db58c7e36d459f51df8da24b648ef8231045e4ae470c51df83564b646d386d1026217fc2f98333018e06c496b92db0616477c70c523f8b3a37d28efc1ab1b4e01cc950819d0176031c06080530c7e06fc1c992af01ae0a1c96f8e370886471412c82531bea477c12d8d47247e370a96fc2870192031c2e385730426454e8a982b8a5bb1e3c3b8c7710bcd4b6e95080f500e6067402992db04221ad43a186890d2204e40a88e3322b238b421f84fd016e2e3c06c850d1c5e14f45c352db8192031c06086410c7e0a1c14682951c0e37d471b8257253200a46a385d1081638bc2188e2d082226aa96cc131018e493296bd24d1c6949660d88dae9b6b03d4039819d0c7e2d1c28985112426017459e46d1836237b492c80c7026249346ef81ab1b3e01cc0ce80c100a618fc6da8dd504a609641608dd901ae0a243684db5818e04c49268ddf051e06c46f69259037e36d46ec8393029e37726dac1ab1b3e01cc0ce80bb0182014c06b86d104b2097412d8d3f247e36d2950c0c7018218fc0e581cf25414b5670192291ba54b4e14782851c0d4b4606480c708824b0472e52cf8b3a3922966c2971c054b2e6fa83091be54b2692392c51b6d4b1e8ac8e2ca58b031c8d651b7860a031c8db52c38192031c960c5830b8d4afe22191bca423484410b52bb816e0df434392b78ece1bda95ad2991a6d4ace21f91591b1d4abe703830d1b0d4ab631f829d25194aa634482470d871d0c36146b38c7e36ec6f8807d0d654a7e94f8db0a453074c914529f86ae380a6b2c1491ac91be60d080730df11bfe3bd86fea53b074c13e529b8532375294cc0790c7e09ac12946f986f205cc37c87430d41464e8c99292a51348cc05b5287809209bc0e981fea5031a0c05b51d986ae02dc8ec8172a4f737c41ab8e06a48f01f449552298c7e01f41348254a43b01340e881fea41705246b351a78ce219e28d1c357048d44b632a8c2c99db11e42848500929b142466f473580ea091a0c2c18500861f4c47d807b0bfe17cc32081ab23e2478c196833312560e4c13e41858fa623ec39a8ced1b0201ec31f81ab030a06544a64ced8fa601ec021863f19da44b40ff81ab030a065435d512d91f617fc2f9802503a2473c1994ced80f618fc00c81ab031125360a48d5a8e6b1f4c03d87350bd617fc31f81e5129a06ac0c291a323e2065401283011af62ce40f38ab0929b194439a81e50fa623ec03d804300b217ac2ff863f035606148d191f1032a0094180894d19da079c6bd834f155d35ee320863f050209fc6abc29904ad33b6021834f166d25362ff85f3065a0e448fb492b8c7e2532373c78f0dcd1f4e3e98d57255a33b46d180430e6a08e41178da51b3e0c746bf8d7b0e6a33b46d182391b4a18ec495865100c230ea702cd7f1af705446d64ced8fa6355c90e8d0b0722010c2ff85f319da0e4c1964ced808617fc2f98ced1aa70e4c1954ced8fa6355c07d8043063a36940ad81ad1b5a2f8625b814097a31c7c37d867e8cfb1b0c3a1867c84e701e40708273247d2e6e1c88da28faf194459c46658cca1c7a3e9c7d70fa525360ec82a104ad1f5e02187d70e6a05246bf831d0726367c1178da2907b20f45808113122520f6088811512991f5e6d281550fa7342c371c0e500d91aee2f585ff06960bf2330c7430cc10dde14d821c86eb1db435d404380861f5c371864106ea355c47d81ab234647c46a980251a6a0c241868d671abe0e4c10e82a11aca0ddc6b043758fa61b8c1b988d30e6a18fc1ba88fb0356468c8f88185004a00640e18065067a20f41c98d1d0292362241ec83d1a1224ae0308c3c907b19040a4830d1a063464689821d054234541bbc27d04ba4a621bac7d30dc60dcc3eb85eb0bfa0dd45cd8c99093620f44958377026e06b46bf4b9b8dc61f4c3eb837306ea04540898b3912de0d440e28b75a50233fa41ec7d70e6a17ac2ff85fd093e13b41a98c3d0602018402891311a150dde37187d3028a24ac09b8d7e86eb1cd42f585ff05fa369419b8b388087010c41f8b8b174e1f5c39a863f06ea355c47d81ab2346354c0c28025029e07146b38b950726142c6b28d7b045e14ac6af80cb04390dd63718043174e1cd40a4815502ae36241c983751afe36b46d181ad045e04fc0a28d9f004a12cc110858325350dd641f8b8b174e18fc47d81ab2346361c0c28025045e07146c18b95043a142c065852b1b31010e02186e30fa62e9c1bb8375107e2e2c41e87d70c7e342c68388fb0356468c8f88d09030a03c468181c5172a052c2858d1d1a5e0e4c29585251a3210dc25180d32425010e3eb873501ca17ac2ff85fd00ca010c02291a70602127c5cd8ac516ea07ac08a8d5a8faf18fc3eb8bcd80f64a1a495cb8106e632ea3ebc735142a35fc956814f02a236946d683931b4608d46ce82f90c760d4a3e9c7d30fae35fc4958a1581f6) (ReplayFast.packedGroup 6 0x68c039930125f6477a980c0d701a2382c94c8d489c3b4bdc27e8e4b257e068c03980531c86036470e8283016e1a1c3b386f7260237e49828e2d054e0a74985cde31c164c26117926ea6034afc03981a31c8603640298283016e1a043c586cd018624ac14c8de31c164bc611782b89c3b13f472180d925ee392c95f81a300e6001c0298e1d23be37e414880b70d0a1a1c3bd87670d621bdc97893011c5a4c1e1c88d44a603392c320863f06ae193443280cd01d61762978c291000e18fc6f193011c5a0e2c1828168a3bf014c31f807d1256095c6f180290396074c14a8dc70456477c5154e1d89fa390c06c92f71c964afc0d18073000e014c31f92fb1bf20a4405b86850d0e1dec3b386b10dee4c1496b838b060a05a46f1832306324bc4971416980a605a4118822f1c3a0e34705530589fa4c0e725930186ae068c148864d06f54bee06292f709fa392c95f81a300e6001c029863f1256095c6f180250396074c14a8dc7016e08ac342877b0d620844182813f07164b8c1868e2ca5ef45642e692fb1c9201cc0298e5101b210e497b8283053e0aa41558e131bda38d411781a10cad4bfe117915302d14ae6029863f1256095c6f681d305264ae46e852fb8b9a4bea97ec0d701a2350a97dd2f705520a7c14184fd034601cc8ac92fa8a2f145c05b52fb80a6390c7058de301b210ec1178656a5f30e4470552d18c8218fc03e825304ae03340e992d0a5ef115497ac5810b8d4bce12d87b8a5e3053c70e52ef8722384a976c0df01994b460718280a58701f415282570052114420552b9816e08ac01885178d0a19c403140078356001c06b80d101b2145c6d18d391b56471c2e892c28a2f145c95c80070c7e01745d84517835e145c00380d701b24b441ab8e2f248e175c93d52db8b120f72968c0c70192145c00392c1248e380c0d78df50362380432692b900ba309295cc00701ae03648ac92b91c864b2e2eb8e0aa57313f400380d90362394406b85d71c25001e28b80c9018e001c8ac92c12585001e00381ab0a2e491c8fc819d0192031c02992b9035a06bc0d892db25a202dc34186870f1a1d9c34d86bf0e161bdc960915925964b9c97280f502f20d5c975ce3525d31b4471652e79b364b9c71b52cb9bea36147008e030c9a0df41c992caa5cf03d41ab8178a5cb362c6c786e508014b3e32692ce8d171a2c05b52b98356145c92391f9033a03240638053035e06c496b92db259a4b4405b86870d121d9c3a186f70ed24ae48ac87f706ae36d4724864d06fe0c1411185730b8136d61ab863f1b694b8e6cc84fd1b1d1fde3fb8e5ca5c3366c2208d8ea5bf491c96092d8a5b74b6c1478291258238da96dd2471bea4b048db52d9a4e2110470152c9a36e4b22968c0c9018e4b0495f92d123814b5e71a915909fa38b2966d27109fa3802964cdf5052238da963c49709e94b1624b84faa587145c92381ab24b306148ded2831b6110062ce8400a36f0a3c96640078a2e001c8db8e07258635128dbc517248e001c6f881ab1b460d5c06480c70c7e456470592c11c2a36d62ce864917dd1b9614783570022004c0bc83f90495001e28b92c30356145c9238d45000e06c46d38e371bea38d46da92c6800f145c9238d45256a46dc003844125ad001e0d885171a8a491c95a91b7035647e40ce8053016e1a04343878b0ece1b3437b80070c9a4964700835706f20c1496292d91ba1001e0d58517248e47e46a292b5033a014c05b86870ece1bdc0d6837b000e36141ab8d7e800f06ac28b924723f2351495a819d00a602dc34387670dee0df4182837b0d021e2c36681ad236e190400392c9258a08d413d82b31a7a05248df8d60800f06ac28b924723f206741ab818504864b143728006a36f06ac28b924723f206740298e03253e06c472e91bd016e1a04343878b0ece1b3437b8379236e4b6611a825b05654b5e22181b123814b4e12d8df4a5771a0405b52b9a586145a95ad2d3051237d228bc1ad0a2d4ace21f91f4a483173c6d15227a44e0a5414b8ddea44f37bc1498e36a38345647244e2584b20ad26c0c5d71bf51ace2ce8bd68a2f06c428b81ab033a031c06080530c7e35fc6c18d9900e61acc9598e251b0a095c01481d31b0208ac8e08d9b052a489c51580d701a24ad46c352278192477e2b983d8a383145c0d58d7f0362366406080c90c7e031c7128d8504ae360c0e98d8104564acc3598073033a014c2e3857323be28ac149924d1b1528ae51582129c4b145c0d88d992566360c35981ab1afe01cc0ce80c9018e014c1468e251b36171c2b991c104261ad43a18689016e477e06b80d91b0e17446c851c1845e173c6c34e258a2e06c46cc81ab1afe45646c78db589fa1b462ce92408d67031c060863f0396073c12b8d848a2f17fc2f981310da2477c1b8830d06664ae491391c10a2e03440d886b3029e3892359c0f5061a0a4c06380c100a618fc6da8357255e08440e581cd04ae1acc6db8d41037e09ca957c19d0d6a1ac43a1877b0d221bd409c837d0a1a14440e08b868a2f0c3495c922701ea01cc149819d00a6053c0d88e25255e073410886b50d621d0c3bd86890d221bd405b81390a2e0df28e0c6d123be0c3409885ff0be60dc419992b9244e0a4c02980d725ae47040d88e5d00e60a4c31f92bb1c020d5c4d352bb833a032406380c10c7e)))) (q (q (ReplayFast.packedGroup 6 0x19041cb800500220e6403181751c5608ac0c58dc30ada014413984310795391e21b816900e6014c31f81a108aa489c05b86830d0e1e343b3870b0e82456495c92a11c82391c985835708022f6c989c64d1c914c2e22c86411cae193428d845d07f6317c93883f30861395e7248e0107f60fcc2088d4e9c8f014c0b48455086e01cc0d09227016e390400386830f1a1a6c34387670e824ae495083e70d121d0c3b486850ef61ac41cb8011002605e41ab8e4709460f6c2b9821906e61702723c1a1086e032c062863f02d6147c6cc8e011cae095c25b8e469c831a0c3c686bf0d36068403991bb25321b9472052b9834210dc6f685351bdd4a868ac86870ece1d04341878d0e16068421b816924de390495085358c9a14d428d52a1834210dc06580c502d201cc9504e418d061e34385869b034210dc05f80c502d201cc8dd929907f60d5c206840f082205dc7208d510316012c04f52a1a57239242008e008a3f193428f526f8d061e3434d86810f1619b40d0816900e6014c002801100c605e4118822b06ae4a82723c025028105a60b48e4724de035c06c930d07224c1a937d30b26264c5c0b48507262a4c648918073000e379c7068d91045e45640cf8e43088249ba98ad30b1c8e4c5414e531b8b9a0a72989d28526323514989531987224c4a98bc4590c824c5c98983910bb14c5e9859315a6264bd615592f4a62705a4003930b0a5e391c987d2390962362c0a88e32a61b448c717440b80fe102a985c45302d14c1614582951bb1391e0b480071c8e033c06b80d101b24c1c9828357261601e4229930d22b2448c9875311861a16745a1530f86e2141c2ff85f30c7e390c9228d911bce0ccc18685cf16861674729530d85360332985d1231a954c1e8918e0ca60b448c981cd4b07e637ea723d1591c8d4bbe21e9137a50a46ea727c3e308bd387603f840b073a1024320829b06f638740664e4782d2001c89b84370a5e393c91c84b11c8e363a727c169226e10e400384370a5e141c00384b1224636440a88e4ea26f4bbc0b48007226e36d491c84531b1e14bc2588e4782a2391a89bd2ef051e05a400384530a5e128c98092851bd644dc0b592391b1d4c0600384530a5e4c0425881511cb544de0b4800708a614ac298852f09464bbc14780730342014c05b86830f1a1afc340878b0e320d5c2838deb039e092c1fa816b260244dc2e68d91a48a3642980d2391b3505ae0d0807302d54bee22b9284a5df45640b492ef25f610f422091231c854bee0b4800725f6491c91c84531b0a14bc25881511bfd4bee977816925aa4bec0b481a100e64c046f5c0072472114c6c1852f096205446f5530180fa0a5c02980b70d021e2c36680070c7e4c04065852f247212c4708822f260638967128254a6071a143bd86b100a600a40e582130ae64672708ce1102a2361a980c07d000e190431f825304ae074c140845325d94bee03e8169000e0a6497cc45325ef03ac06652d5852e01cc0d080071baa48e422992d51b094bbe0b48e391c964bbc21c91231ca54bbe701807d125637bc1b89227034201cc003923908a6366c96ac52f01ea0c342519212a5331a143bd86b11c0601f44958def06e2489c00380530c7e4b5414c822b039a095c1088025060a0c3409f8d9aa50b0aa49604e39800e115c29792390962196471bcdff02a236126e8c28905263762357c4570a5e128c0d08073247219646ea816b1b09196615292f482d703d4186921282d345640b4816b01ae384c06c85d71ca10fce14c929882d74bdc0b48e5d1c9211040b58e3507e638042ce8659260e37b232cd2f702d2397403981670c7e0e44709822f144a49bc94289c687e7001c029863f00fa24ac15191c91bda095c1c58259052a072c0e983051ba208ac10886af0f161b3415992ee82d74bdc0b48e5d02d6491c6da8e0082d74bdc0b48e5d088201cc0d08053052e02dc341878d0d7e37b40b58e010b3a0d5c0e7824a82d705a46f692f71cba110403981a100a60a5c05b816b1c2608bc14b865682d701f4341878d0cb21a043c5867502d201cc029863f05324a6412982571a9e09640e5802f02e2021c1f9816b00290dee03f837a9c3b038421a437b888a03bc066429d80d638da107c6410bb105a68ac816882e300bc045416989fa4bdc95f81a300e6392c0b481711c5a0a9c14e91df261505c627e81711bf205a414192f71c964afc0d1807300a60d5c326837b0536382c06b820f016d0dee97b84fd1c9619340b88df906ae05a414192bf034601cc00380531bc6073c1bd80b71c3a0c1418692e3028a04fc25b80fb1c8e055c6b74e1d80a60dfc37a877b0d62016c108437b8c9a0d5c0d1820f8d0e1d9c37b837a82e305a414192f709fa392c95f81a300e6014c15182991c5a382c32680d7016e1a1c3b386f706f64bdc95f8073034605a4141805309fa0a6470580d7016e1a0c3c686590d021e2c33680c31256378c1178e4b054638b432680cb1c3a05c49658573224a38e401983dd07b2018c251839707ca0054723820f096e484c97152cb816e1a243a187690b81477e06b92f882d34bdc27e8e4b23be37e41488e1d257e068c039805302d202dc06b92ca82d34bdc27e8e4b23be37e414880070c7e1a143bd86b125f638b41c5830502d24c1c6f152fb8d0e1d9c37b9302a3bf4bdc27e8e4b257e) (ReplayFast.packedGroup 6 0x1a0c342878b0f1a1dec366870b0d621a246f58e2f1bbe0a748ac822f1c5a48942008573073244947154deb82d2489c31f835717ae4564978925d1bdd1a266e58e1d00e6014c07b9227016e1a1c3b387410d061e3438586810f1619b43b881ef02d2001c3448e2f2532377c6fa915925a208bc71680bd1bd6449471580330732018c1fd83e5081a0f747198471094612c429885191c6937ae03e863f0ae64742344cdcb1c3a01cc02980f7244e02dc34487430ed21a1c3b3874102d244dc6f78deb1bce111c7208deca3f7038c04e51d1945646ee0e5825504b2471289bcdcb01ee38740398053244e02dc340878b0d9a4bc43b84e1d83424c3437247719b9607bc0b480071c1a1dc470e8e1523f6111c72d8df10b3a282c0308c209cb70a8c96847719b9607bc706807300a6381c0d08e1d1c2a0a5c05b86870d121d9c3a187410ed2111c7038e15052e06840b487711c26390628f864d1c6f128c2e0857307b938760f78dcb0b9a38326e5c169000e17fc2f9863f1b9610dc21e84391cb646ec97792f522b248e47168de31c720ccc6c78e1186ae0c3459f4dcb88b207bc320859f0bb135ce11c822f071e37723c7c053045e47123b8c0070a5e12fc2588e108b3f14d422a92f48a6b03dc07cc455250903de003845501ee06840cf8d7281ef167c22a816900e6014c07b8ddf22b2196411782871c5a37d405b86830b021e342e3869b0e16030c05e91c504b2097412d8d471b860124050809d081a062c1ff824302ed03de2cf85b702d201cc029863f051202dc341878d0d3614d41ab8bd717b605e407c80f70b022f542a4861b0aea4b743aa45358b3e0a2422a86590a69167e2db81ef02d201cc029863f1c0e06848ac84550cb2382c9428df124f637445eb8bdb0b0202dc2cf8bd50d06186c3c685750d361d540bc878f01f203dc3b8453580e6014c05b86810f161b349788dd486f7489c98291d083df05a400381ef248e0a6c1bd84370a6a4b7c9608dcb053a110470e80ef019a22b42de88a49b974afc0b480070c7e372c3594e1d9c3a390a29ac437087a10e489b437b872214d40f7829b248e05a4003921125820dec71b9209247d0dee717829d01de0dec72080cca41318fc904523f9c0637d46fd864d01de22b4066521188a61154908923f253249bc3595299888e38ba937c63f06ae19345ed523f88aa111c7295211888e37ea904c35717b6215c32680cd01de394a6b9c6e52412362a29ac3910a6a07bc14d8169000e35cc9428e37053a38d48ac92f91c831ab47164e378536491c0b480070c7e1acc2978d811b970d5c42b92f89b0312fc2588e368d6718fc7008e5d22b20d5c3598e489ae707bc92381690b9e35cc6fa829d22b24ba26b9c53503de0a6c923816902ce001c31f80eb019a215c456864d253d14d61c8853508a61b9229ac1ef248e173c0b485351bea0a748ac845325d514d60f792470b9e4b240398053016e1a1c3b3874102d218fc72085351ae60d5c5eb8bdb0b7216245ea4d7388a63802372c1a1034638d20f7c39103dd1b4690880b68d5b01f491f88a483df1b440f785d71c5d07be0b480070bfe17cc0f786ad0b9e456491c833325c24c0492d830d171e16f45c546ad8b9e4afc72e8441238107be0f78deb03de1b4422980070b9e489c29784a30a0e05ac8918d9083df1b440b480070c7e07bc2e786ad1bda379c6f7864d01de2f6c45680cd06ae4a6a356c6d103de173c91381690c7e456435686e506ae2f5c9678bda8dcb001c3728e511c0203bc93746e582d2001c32688ad01d6033414c8d808d5b06840398053016e1a0c3c6870b0d7e1a6c0b4863f1ca64a648dd80ef06ae073c37283fb10ae05dc123840d010a062c12c80a31aa107be0d086d102d201cc029863f018a032c2e79227016e1a043c586750d5a111c7288de71ca619345ed83571bf64c0c914825704a600bc6e5801b004a072c12c822b03de021c17181110316049c6b94e5786ae192c5ed46d19cae1b440038453261e14ba950c78d0e15395e72b843d0872173c8dd4e5783421b440b48073000e014c72b852f0946173c91380b70d061e3434d86bf0e164c046f59159247205ac97292d501d649be03e82990199102603f84089caf114c368c45902d201cc02986d11cb6395c71a8ddf0346456471685cf244e0a7405b86810d061e2c3c6866d0d361c2c95c8397002649bc9504e5b887610e48e04e578da205a4003863f0b9e489c72b8ded1bde19345ed88ad06ae375414c92f69caf456403981a100a602dc341878d0e1605a431f8e5707ce4c64985835717b64c4c0d0807302d21a0c3c6869b06ae05e4078800725ce2f8472d530b8d0e1d9c3a086830f1a1c2c0d0816900e64c2c94c531980e606840298397002649be1ec857300c228aa72bd1590d061e34385869b0d021e2c33681a102d201cc029863f24de395c1ab8bdb02f20004031823126324c4e2009312a6330e4c7144e57a2b21a0c3c6870b02d201cc94c8e570c9a309298ac29926294c5e02980b70d021e2c3368063000628aa98ac63f00fa094c723c2c301991b460b4807300a6031406584371c8e38d40d1915908aa38b4913829d016e1a04341878b0f1a19d438592b9000a4c543688df4a62b18fc1f982531a8e0964208808aa57310041fd8df508220fcc6a352a1a2b238b40b4807300a6)) (q (ReplayFast.packedGroup 6 0x1c07b803100220614058806b0f1e47c48f087b9016a167412e8d48816300c447d82ab2499029e07b81ef014e02c40188011000e014c31f8d9f1b4608bc104807d23920a8c12b82590716072c8f94209802207bc05380b10062001c31f8659041e3682056c0ad1a8907be8ac803103de082493c8031000e18fc153838b06320dec0a7920a86f700c4003863f054e0e2c191831900224aac0aa8d88841300c40f780070c7e0a9c1c58323063200446d2814f1afd07be01885ff0be607bc10488fb0cb64ab41c6832e8413035c0188011173507be01881ef0506082447d924c841300c40088d9f050e2e6a0f7c031000e18fc0f7807b0312009490d820901ee00c4008818500a6016431f837b00d61e3c220925b0b7616f4938822f1396090c91b437b841210dc34481ee841307bc018820905460dec03a80771bf10dee008818501ee00c40f7820905460aac3c7806b016a16749848de2841323ec926803083df03dc01883710022368c6d48d9f03de110421c931b1b5507be11780111b5201dc018800700a618fc05b926b0d0a19646d0877b05561ac4924838a81ef0e44018c011006249f46d3863f00f6001c07b4031a2b200c2056c451250900c632b8031248e196431f807b000e062407e88fb03de195c01892470cb218fc03d8007031203f447d8011030a491c05640318cae00c400886410e1600c432b922706f618fc03d8007031203f447d81ef0cae489c018837b0b3e174421f8441087208222e8d28b0c7e01ec003818901fa196c47d865d0ba201dc3b8465d9aca361a2cfc59f0cb90dee00880071b6219646d18da91b3e01dc220837b034a017c495d2391afd0dee11780d700fa0044029863f016e1a0434286870f161dec3b3866d0d9a1ac43a0837b1afe0c348dd821086f708bc06b807d0022001c31f92391b5e19341bd80251c490dee0088007247236bc029813f02820c1425184b7042214746d6800309ca018a056c535015a16741bd45358a6a366a3c7ce0b1be2167470a477184b21e3a385d20500bd195e22a92850062115432b868980f6001c31f8189004e16041ec46579ba200440038da91b3e195c29784bf0962381232bc01100ee368c11780d700a6017c6d792b30cad196e00391f125f917466c181491abd112e2c1821e80630044003863f0062369c93e807b01ef062407e81491ad500c68ac85cf006200440c280070c7e196c03d88fb031203dc07e8299089617446fc859f8c7e01ec003818901fa23ec00881850b3a167a32ec63f00f6001c0c480fd11f6112a32dc007262a196600892588063004401880cb018a173c003863f0cb2111c6d54031819603142e78011000e18fc229805f0cb6491c8db803103120094906465b8022114c02f85cf244e032c06280070c7e00c432cc8fb0312009407e825722b200440c2859f089617462ce81ee8b3f0164933403181b210dc06580c500220614029863f1b6245649418da924520fcc12980771b3a34e412c80b700621044919808a8a6b16746c2444b9b360dee0a48d7c83df363c0a48d6e82d30a4c6ea40f780f64bda05ac8fb1b0a18fc03d8007031203f4056c1491ac1017e0d281a91b3223ec6d7405b816e476c3404011800e05a400880cf01ae036402d80ad25fa383403c91c723be02d403584471cb637c42ce8a0b00be308205ac2ab24fd02b61c8805b82d2004406b80d900b602b49838e071c2a384c3268a0f002205a402f8c24815b05a400880d701a2036402d85d70c7e38347178e5326060d5c5eb859d0cb1016e056844b0ba2004406b80070c7e05a406c837b00b6381a056c01101b2034406b81690c7e3834717930300b70d5c4e1805b002305a400381ef002210dc05a80ad01ee01ac6a2859f0cba496c72d92d9045e196a07bc5cd03de372c00880ad01ee10dc059816900e618fc70692851bce08bc8f789c30486282a07bc5b706e210dc003837b263603da056c01102d218fc29a8689257e1974385835717ae2f6c2de80ac8e170044344915925211a262e686888d5b097452a46898a6a004421b8dcb02d2001c2ff85f30c7e38bc94283571bce4564721843f1b2249141868333167d14d60088535257e197405684412246470232ec0111b96394c2208659a2b2390a2cfd1fd1c2914d6008853524e210fc71c8e008a6b10dc32c437b9c1a37c415292d0802307bc0b487710022167c0358d4506f614d46b9865b80a6016431f89c3141e282c2dc82430b3a498229ac1ef0022167c6a2837b00d61dc46e5816900e6059c003805301ee14d472d8dd5045e283c50585b924e2197490380b70cb6471229ac0111b961dc422380f79bf60a8c07b420f85560e2c182817780a64bfa07bc0070c7e0e2c18280531bf601f449591c904ae379c12c81cb045e0a1c8f440118ee2372c0f7816900e6001c0298e1d01ee491c95a80b70d061e3434d86bf0e1614d434481771c5e0a748ac8e2d0d5a167420083ff0022004c20681750492062c12c825d1a8e038c0514177a56a3874039863f06ae215c0bc8177041e003c07980f50316091c12c825d04b645646c092e524de48e43594d819afa35446e9804d23f51a2629a8dcb1c3a01cc029877103de03dc92392b5016e1a1c3b3874102d237d490892db1c0605a42518d810a3e1aca07bcdcb1c3a1dc40b4807300a603dc91380b70d02) (q (ReplayFast.packedGroup 6 0x37c03c806700220ab40668247030a0fdc1074247800e3454223820e815b015c008816900ce37440d08073000e020c14e8d411a2a034c07280ad016d072e00386410c7e34c4701929f1cba47fc27e827b1ba6096c52a4169800e34646f88535041d03de6f78dd300ae089c8e240ef80fa190431f91dd04a5019e07b86410022019c03e82a50c7e094c12b81d30502037c0e58dd10bfe17cc06481ad0b8e0ccc2b980ef0eb606c40d680071a2634bc9318d0900ae084c07a830d255d03de320801100ce01f4152863f04a6095c0e9828101be115406640ef803602d600380691a31019e0d085ff0be6019c06380c90b8e15cc05a8de31bf206b40d883331b1e03bc72440b580ce02ec0d681b1010602d43ad8168816b02ec003875b1a29020e0088083053a05a429a80b48107190413e85ff0be60ccc0038d151be237547008d8509fa0c340418a4480cf00446e881a100e6001c0338d251bc637e402b81cf06ae00c46fc8e0b0c8218fc13e8d4904ba034c52a824714be1afc3c68683016e144c72491231c8610c4529845b14a1019e00880672246146429a829d006203da1fbc03f224103de891800701ee34ba14ec357002237440d080730c8218fc13e859f053a09740698a550fce296c27e83f71bda02dc0e792a88b3f001c31f87bd0d5a340a29ac35701da448c00386410c7e346470984fd23fe09ec6dd8a5504be1d6c6a14519a24637440d080071a2a37c46ea8e0100ae10fc27e8031000e34548918e0101da01cc6a080d3016e1a1c3b387410a6a0724298853d0a3237fc25184a51b0a0504013911c8a6b48b4898437b8d0e02da033c01100ce0dec6ea8357006237646ea8de70c8218fc13e84311a7e104412e8a5286f70044033820f00620dea1f9c43924ad0dee22b852f0946141c6e886410c7e09f4218837b06ae0fcc7068d4b04ba296c52a851b87ea294a1f9c43907e6350c06d816b248634da1f9c35701ca18fc2088a5304ba097c8e68dba86f737446f88d411bf6034c21c86ae841f00c405ac6410c7e09f421880b506ae0a741078e0d1ca2097427e8a54853b190413e863f1a86353c27e808314a9083e31f841114a62efc12e84fd1c2502d6320827d1be235047008dfb09fa104453a8083a3fe34f2033cdd1034201cc0038d131a52345468c805701b610e41ab81cf016e1a0c3c6869b0d7e091c12c825d04b6340c6878079009246fc06f8d07013a03cc0c581728023001c31f80110182031c0ce80671b4e36a46858d9f00ee015c1498083041236c491483f304a6095c2208d9d1a72096400d8037041e029c06a80b4841f001c6858411016b44846d54083855e4902033c011018e0304003863f0106347c03385351be9019e04185cf053a00446ef8e2d0bfe17cc2ce81ad066606c46c592d700ce2e2a041c011018e030400385ff0be618fc2e780831a4a378c05a83331b1e0c3410785351bf1083e725863f06ae2d1c32681b11c91020e00881b10bfe17cc05a83330b9e004406380c10c7e020c12b851b03df001c6898d091a621ef4697830d041d020e1bd8357010607ba1bdce031baa3614186837a83df18fc5a18b3f0b3a1fda077c30d01ea0a4c02b863f06ae073c59f8b47043214440f786b4816b06b4008c011000e167c68540118022001c2cf8d1e802301cc2e7863f002201f414c825304b20fcc91481a101de167c00380b51a4903be07785bb888e03322cfc01100fa18fc14c85358a36095a05ac0071a62110468980570169146e07383f98036019205ac0071a2634a46878d03052600dc20880d5014f4a2404540118022173c10481a1033e1b94016d2391b1500468fc80070bfe17cc05a83330b9e082405380111a3e38b46ef829d1b16039c2ce802d00cf0c2c1c98e18805b001c68f863f16862e2c0b68067124500462ff85f30666004431f8357005a378c6c78e4b00ae073c07a830d168e2d0c32685b91c920864229852f0d6a128c0f7c7430d2204e2016c5ff0be60ccc00883570a36039c016859f061a36d46cd408381061acc937839303dd020e27e92e3061a37b2016c3570c7e20a44168b3f16860fdc27e85350b3a0fe407a8def1cba114c0e7852f094605ac09c868f0d1a1d9c3bd865f0d821a7400a824702e600b40418259031602746a8459f9b6a37ba28dc0070c7e344c68493111a61029e2e782090bfe17cc05a8333002237d46fc8dd51b0a380c186844106f6114c29784a302d6448c0038d1501ce029c6fd437b9c024b34107c64d171d05a62ff85f30666001c31f8d131a12347c3de8e10816b02d42e78209030a17fc2f98168841346f43e941ef9bde0c1c7144185800e18fc68f8d251a620d5c2ce8bd724721ef20b4c393065649cc09f40f789fa001c31f8e571a3d02d60038d150163039c03640ad8d0e1d9c3a080ad24723802056c0071a2a37e470184411b4237d432684fd0a3614c40339134814f035491e406f808a01ba018c03f23a50046008828f051a377a008c1691be9001e0188391000e00440568030800f00c400880070c7e0a9c1c58319248e029c07b91f123c202c43dc92bd1a7902c6008803101ee351400380a700f60a9c8eb863f0716070c0668457064607bc6c381a71c25029e0188011000e18fc153838b0646491c0f7920325f61962008d1590062001c31f80a700f60624012921b014e) (ReplayFast.packedGroup 6 0x3b4238474b8ad619123a2c3310281083e023820e866318c4195427784ee1912194c3290bf20cc207cc28501f11d0e0389222814f01c4053474180ae28aa368c0570da105de14381768e7b0e8c8a6473380ea468a398c0d91c9d100603b840082d70a4c0b54729809a455a38fc63f22bd05c603881708e2f001c3de4715809a49d2387c0072251018e029806282e701cc0b9421180ae0842045c0710115092603a824882eb01cc0ba417980e605e2043c071010d0ff603b83fc842b015c10a421980ae0862109c0570425085e02b82168273015409c43fb80ee0fea1ffc07707fd02260388088849701d4125470b8f061dca384c7830e611c1e3c1874a8e0b1e2c95d46fd8f161c22377c6fd0ddd1b7e37e86de8d971bf436546ab8dfa1aaa34bc6fd0d2d1c063a2873c8df71d1439946f78e8a1ca237ac7450e2d1b963a287068d531d1435446cf8eda1d7a364c76d0ead1b063b687148d7f1db438246b58eda1d32346c7930d191ace3c987588d631e4c3a946af8df61daa356c6fb0e3d1a7637d87008d371d0c3b446998ece1d022f3c7790bcd1a463bb85e68d1f1dd42f3468d8ede179a344c44725b51a1e31491988d0b01f48b4468380fa45aa052c0790149028603c80a085ff183c17f43018c1e0c02203c07f080d095e03e8256849f01f4127425180fa0942129c07d04a51a0603e911484ab01f412a43698c7e0da224dc60d0935027e03c809e813b01e404e40a380f2028a2b8c60b0ae1128630684a0893b183424e44998c1a126224fc60d093d0bf630782fc8607183c18142fb8c1e0bea31ec6090c790dbe31f836e86d718fc1b543678c7e0d9a085c07b0215060e03d8182830301ec0c0418780f6061a33bc3f100c902d603e80b48cc3001c92f465f8c1e451a32ec3a32285196e07491cc808b01148984659800e34c232bc0071a5d17ae0038d2c8ba3001c69445bd800e34922cfc0071a4514d60038d1c8a3f001c68c451b800e345228cc0071a25144e0038d0e88b7001c68443f9800e341a1fbc0071a050fce0038d0a856b001c68f420f8332083a14ec76d0d91091e2d88644841f037c03c809f221a0272104c5b504f5072e38c84628313055c8104169836214e40e440f98d9e0922077c22d01dd03de358877b0de903be1188ee2816f1bec38740658722004201ac6750f161a6200ac0150cc21ad2008c065002201ec003863f0356062400c91311a4a347c03b81ab23ae06540c591f111f6001c68c8d0924ca340c683828900aa069401a80ef010e19dc3c6868307e602dc694843f224634ba077c00704b209749458d14816b18fc6ab4065802218fc03d81ab031200648eb819501d623ec1c98065000e3424683814b1a3900460089247016a03e410440b5816a00440778e07000e347c07292471bea38b432091ff00ca370c13d8041007e48b4022825b1ad6351c07b8e2a81df001c0588d1e816b1b8c0b4835701de004492381cb016907be0e881ee839700440f7801b039502d600386411a62481405a41cba48e072c06f8079000e3464320863f055207bc0e88d0f04f6096c04e8a55037e44ec3de41ef8552112a0e5c0071a323494320863f04fa340c2cf825d2246296c52a84310a3505a60778011248e001c68a80e51bf237c432091ff00ca09ec020803f245a01146b08d411a7a37dc07bc433031a104c47a40ef8b9e03bc05880071a4a36d469840ef81d6004492380071a2a1d6c00892471a82001c68a8df90bd617fc32083931be647fc6db82fb2256010491680451ac237dc219818d05ce104c483405f835a0332016c1d104050046008802d1b52017c0778209000e02b468540ef9b3e369c6e881b108ae14ac6d191231b56036c21c80071a16039402b80771b4e07148ff8d9d044e03bc0d2892a81df001c68591c5030a09649178d3880bf00b46d480770022369c6cf8dd11b4e017c6d180571b5e4acc0038d0b23fe36741138185006234e2033c07d222d00b6008864100ce38b4016920501dd00b66ef8e07000e347c07781b1261a00b48ff8dc2805b115c03980f7033e00b207bc227039a036c21c828700ae0fcc51586810ae61e2c2e386cd054a4b4c15a40ef9bbe38d427e8e07000e347c8ff8dc3044e02b47038dc30c8237d413d825b1301020e15285c680cf0044033921f010502b6072807d0c7e47fc0568064816b001c68a87bd24de34ba041c067002237440d08073000e020c6928de31c1639248ff8057257e371c113818500623522041c011072a019c003808301ee02d46898ded09fa1934455803101dd02d607b80b500ae03bc01880070f7a34bc326816903de06b403e80070bd617fc31f85fd027e051401280fb096e0954683849b04de320c1808115163d05a61a58a0f250e498a077c441016a01f46e881a100e6190431f80ef017a031c0b491ff05020fe412a418584c2034c8e24169800e1ef469792650c9a02dc34387670dee1d041be851f060a128c0a281ee81ef02d46e881a100e6001c6988e5d23fe4afc07b80311aa103de6e980d304c203da05ac07d000e18fc68c80e523fe02d4056c01b007e35ec12a40838022001c0b48083015a344c6ea820f07ee0a72041c01100ce17fc2f98641017606b40df8333010607bc8ff827b245d02b6008806702d2072c22085ff0be602b40c28333006207ba0c2c441015a))))) (q (q (q (ReplayFast.packedGroup 6 0x57403088489be737cc0a8830d1f5905760ae8e81061a39ea449c01f002e0d4409380b901820724455833506a2030c010821d112602e400b806909de22ac06180c100fa01ec1c58df51bee3e226fac07b1be60c346fc8dc69be73a040a88fc291270b3403e807b1bea0bac36a8df31bee04dc18688931bf305b47c94df79f060d5c7be4df580f6205c409816d026e3df26f9c2cd0dc2494c1ad816d112637c63128aa491af11d4265848a879f218c46b83cf0f6a05b445447918c4a04dc265811309521e4424543cf9bb23754400807f00f2008c00b807d00f6066c1c783530022183c0918645111a22a42d585ad11820f3c43e88cf076a090c1fa90c29bdf16ac2d688c110fa233c2a2824307ea169a6f6c47709b604546f5c48b1bcf0bac6f1c6df0e55377e03c807d00f63cec814825d2055376603c807b03360be41a94dd580f201f41c9827891af01f403d8dd511ae233c121838f2075235e46b88429bab210c16688011baa235e1b988d69bab01e403e835b0dd21c1c1c9827d04f216cc0f288c11b86233a455c0c11155374e2d7827c9ba31ad42ac4dcb83d216926e3c8ad06e620da6e1c5450ab536ee01082029b6f19443db4db58c1e19126d8c50b0a0136be32888449b5b18a431e4dab8542076410f4da99b4e07442c982029b4f0a6c8d44da3809602826d0c9f113be0ec44e741e183be07843034d9f80ea0a14958452d8a7214b26cec077087e1c1228ec5330a39366e0758d99836203326c8d0e107c643a26c4cfbb07c63ee26c3c45507b936160e9824e9a5b11ec6964d4b8a8a157a6a4c0510f0534e6208840f1e3d06260c48d390292055c813859d1ff934e669c81511f0616747c84d399f6616747e84d2f9e4a05447874d238c0e15f41d383d891f73a5c73e814d1dcd1cd607680df1e4519f633e8f7b08823dda37ec4fd07f505be12e816e8d7b0f9c1f1901a8cfb10e447d43ff809a04b20b7c0870cfa1cd2009c59d07f90026220859d0522035420880890cea1af437e83fd07fe00240098d2302de092a465c07d05460332463cea50b3a3a72462c551117b18bc30340f7851e073c186821901ee0df2458c5710b6216cc05248a18366040c0a3488988a60f72388c44d0e2121b6315834d0c791fe613d827d23fe065c13b83f30a360d5c15a47d187020b5c1b345a58a86156a097c6b10e8d04ae097801902550f461e888cb0b4a34bc46388a100e601dc27887d111111c461d183d88b4b194c45843d187a216943fc43d187a234bc46386090e2222f42d986451b1217f424c88888e2334bc4638609118a294a2d2c86d07a236140878d87117a1c442d288888e2312646a4873b053a1c422d2c3b30b4a137c24748c587a221b42fe88c509320ecc44443d1875a0f446c48889077e22f4462c8c50a8a34c42ac88798e0e1d723e8cd4b1a511c46038807504ce07a43e843d190f20f441d6807700e2107438886b31b220ef469c4d919b0a013c1e58d879a5e166446343d190f20eb403b80711112107403980770e2246046c343c7878e00741e84d8f809610941ce83c89b171b7c1744d859b0a22246c4c07700e6352c6c3cd29114116962d287269b0b126c6a58d489b070b441b645e18e461d242ac85e10911360616883009aff18c41964d7d88f612726bdc6cf0b4d35ce23d849a9adf0b3c17f46c78d661b1a6b5c3bf0ae135968bc92a49ac3142c2814d4980e601dc2398d489abf01cc03b8d2908ee1ce434a848a9aaf048424f4d518a9e15340154d4f8576391a6a5c5a50e75352628288a09a8f048c1804d438d821cea6a0c2c10bb134fe165835e9a7b074c1284d39918a22f4698c07700ea34da697c651119516963678d390d8201dc03885a50ff234c46974d3980ee01d42d588bd118a34de2a285a68b4b01d4038829d04ca0abc36786c100ee1694698c459083621e423588b10ca6232a2d2c07700ea1692697c5af00ee01d416085a58bb216dc2d288c49a5b048c24d4d2988ee1412692c2a306ca4a32691c07708821c1268fc07925d9347600c81fe9a330e6c1eb4d158096027a1bfc35706fd344e20492510815343e17c804d0409342e687819f1a15343e6878fd5034e4112687c1a5034206a47ed4d0b834606848094d0981b2034406b8f689a07340c76f82971dd119ae0d8866a9a0f183c30582049a070a2c1448ef897af00fc04f4bbf820627d25cdc5b508652e2e073806e9687080410182d305f92cfe1cd84bf0ef129d606a8039082a022a2c7c02701fe04041ef858b8b16163c30345cb8b96191252dc60d0c89062652d81490311296e7c581511f99295603c819a94a716bc32243a5874e0e943034a4580ea0a3c8ec4a2b8d321472505c44707b124ae385873909fd248e16782fa91f710f47bc48ab803e04fa414c025024d1fde2ea86448fcf150c2af47bd819611c23c9c38501991dee0de877a8f1f04a409780ff05f51e362d686448f17050401383d68f070e7c1e6477b855644ea3bcc45307ad1dde16583588eeb10540444773888e11c23b8c5d30c891dbe2cc82008edb00a41e5476b8c1219123b4c025040d1d9e1cd83de8ebf19c403147438d1a1b520e5c70503951bee37d869087430e6c1e640f984ba0a1403a8743000603e21cfc3a1073e181a3adc1a30e091d6621486448eaf1b8436a475381a600dc13087428e9b) (ReplayFast.packedGroup 6 0x16d404d827c8f2f064c392848c8a5f012c052442fa11a42742ce90a4879f15141e4c55b0613362c3a8430782ba0c2418388630fd220b445580c3002e008410e87c7067e0f24106885d0b26216c10181e91fc220b406180c1061a0e2c83643c98fd201fc03c801700fa00848468f59213a097412f9091209617542eb82030ada10bc84f909b081e212a188c59d212d0c1e184830710b20574403882d1156031405c8023002e0c444298687109e21243cf884b079211c441d4311818a008c25183d6860f20b40ae88ab00fe007c00b807b038a202c3d18853060e13c4427812908ea044c09b87911efa3e2c27e8856860f05744058853100e20b445580c50186030431e862710ba171c1c5886510be16e409b9015201e0c1c7f8430982ba22ac1888309038a0f3c40588070a5e1fbc3cb863d0f5e1ff23cbc79700fe007c00b807b09e204a43f68475022604dc3c88f7d1f1613f43f847af9156031406180c10c4e1fec2e3838b100616e41b9901521b60c2c853452f82ba201c0e288ab0186030403e852f0f62090c1c587b706e61eba3f2c155200d14be0ae8807101622ac06280c3018201ec3f2816d071614bc40988010486225c28888d2900301f403d903920620c1c81d47e582ba371c3f2824311491f9640388ab0186030403e838b0f5d1ed608988d68f5f423c7fa830b216d0f3e18481c506220f3c0ae88010f6a1f7c45580c3018201e403d887d010a210c454430986220b341e7815d0f5e22ac03f807d103220043f2860d115220fc43e88cf04860fd47fc90bb06120d6437586450d9e37ba421c16d1e563d0c184838b1e8920fe306878c8fcb0f3c40c883f0622057403f80790b5a10c440080c30042175c4678243043a02e400b807d0fb601a43f2859311920834846908b04723b023f2c7db10de22344008023002e01f401088c1079a1f9241fc8ab02ba0f3c188881910fa223445b80c5018602e40118017004221bc1e48471043a20ee22e83af2152406418590de906f41bc7f1830b209d20ce0f48560903318243d7864502ba030c06085d507160e5240bc8171e6e103c79948178822104c80c4813a0863f6c1859034900f030c010821c8f3f01fc03c8023002e16641e6842d0ba610ca188c79f06211f9610183b303d2417a3cfc3cf1086057441b880b038a1e7c40387e4901713bc6d64807908a05b406280c100fa01ec419852f0a2240f4121883e879f36bc3d7815d100e19541e78db70ca222ec0ae88ab0ca21f7c456887f02da030c03c802100f6021410e8f431e560c2c79e43cf838a20ec1e7880a8d231a44407c6f70911202e0e2888509c220ec166861900f2007c00b807b0336043c096860f0fe622bc45988850a8a227423b879589161bdc34843cf838a01fc03c807d00f6183444e819b02460d041e788b3048642ec1fa824710e90f3e40c801700fa0084457820703da416c12188b282bb05741e787950f92201e32888028fbf16b43ef47f98ab61f8e35a86da8f9301e403e82c11ba51f1616491848f5b0b24175479582ba0f3c3ca865110c91eae2758d728f2b22ac0ae83cf04b21ebc00b802107260e3c89887950f561fe46ef8d0710151eae0618021043a01f403d8fd3206240dc81d8ea9061a1f123cac01722620e3c1c987ad0186008410e807d06a6183c3f188070f561e544078ec1046a422a3cac79502da1f22407c22b044e3b4a3d5c0c30042087403e904720b21eac75887c5845e1f12403c645002e008412c88068fc70e3c1c9825900f20d5c407880b0fc5203e12f825b1ecd202e32280170042201e2d58202900b1b5c94947f980f201ec12f825b1e811f8e7a7825d20c91f7e03f807908d610c23e5c1e91b851ebe06180c100fe0e2c00847ad838a0d4c05c801700d2183c0618021043a01fc6ec8393071e0044322865510761f2c3d681e90b5622ba0aec8ab018602e403f8017004218241a88069043a05741c9838f038a004418887af100e1f043ef81ff0fc61eb40f4881d0fe716ac32247ad80fa1eb23efc38f072601f43ef87f88f5f01fc1a8838f002207141c980b9002e01a430486450f5e1f7c3f9865310051f7e00b80211baa16cc10247af802e008412c81ff100a194c43287df00fa1eba402c07d10b21f2c3d7c1e70f5b377c3d58357209a3adc11790648f5741747ee830d208d1e962a282430b451e6e1fa84fe862320ec329884482bb0d44455815d06221e6c3d2811110091e9600b8351017201a43d247a989da35ca3d2c07b0222201c3e0881702da1e9409b814d0292204c2768eac8f4b01ec747806110151e6e00f8017024e02e4034879f0f2a1eb46b987ab026e29643d2431182ba007c00b8351024e008417080b900d2182419a88ab018a008c03e807b07f21ea43cf87a30f360b3417586d50dc20c443d5847b22950c4616683108f5b1eb406280c109da13c43d287ab0a4e1ebc03081370a123a8a3d4c89306a20cd4416880505960bac36e86a9101d05761a883350f520574416880505960bac36e86a90f3e203e0c7816d106d1ea63d481130222203a3d4c79b022a1ea2188c625026e37dc188415d8186008410e88930f460b3419a83510f360bac36e86690f2a007c00b8127017201a41c7815d00c21e92449c01f002e0d4409380c30042087405c8069066a224c40387c705920bac36e8669071e)) (q (ReplayFast.packedGroup 6 0x194c66e50e995ea194c57750e7965e194c5904e0b85ae0e041b443ab87560e7470550e18092027a3abc30f0eae1eb286dc7e305dd430e3a787510dbe1bdc17785e5091942fe37b848e9ef33de43298655193542ee3298ce6a16f25c43298962a14f2cec3298b269feb11147fa509783d61692847c3b522c542160b38502a0db102c2228434a0d3143464f4d578782355a832c75d0e0e1fb282ec127093d416631f876a89ff191c27f504d804a009c12b80cb081540b606380c9205941162dc8cc6a0871b3c69b503d803a081281dc3ff2342066a81cc10f05d540de240802aa06b0eac20550318dee1d3a816c2570052102a815c32d205306cc0818182a04f1dfc810c6d70e460bac2f2848aa033362473f4a59826e296280ac02b05be404e2418606a01f11dc694918b091140360898914a00f036c02d4d919b223bc26bdcd7b0e753fe60d581829feb11442ec4ff19a7e45e494945a98a9216e42d44fdb876645927eac65316713f4619d87ac9f9b0f0c0fdc1fb0ae13ece9478b389f23337c3288cdc9f172f943288be29f07135c26c8c329efb45ec1784def9bde123a7bdc1d90542095a262c4d709b2131460d4f7999163dde3288c8c9ed319444b24f67964e3d4e3288b289e9f06ac0664f498bca0baa7a2c6130c322b227a1c4d709b22b9242cc0d910b1021e220808680030a240004a4583422912751c5ab1d45392e06d82b881ef069407b451d887614721bfc28f06fd163e22a858e81f3034c07c417781ae05da6fcc0371bf1217e118885e82f3068c0bc47fb8c1a1fea3bac0d50ee91e4623a87908a5b06c42964733851e1cca200c44108010c560ed83149c6b01447254e2f887238d20dbc1b71c5d3cee0d6814082e7040c0b9417181a205c23fac00722811efe039807723e91eee31f8187004e4754064840b036a0042363c2d106cd17b62bf85ec8d030a843404197832e1b1c03880770b5e16ac3df87bb04023d4a3ddc5ab0b5e1eea363c6c7032e01c403a87bf0b5e16ac10087bb1e911b1e3fa87bf0b5e1b1c2068251019610223fac7bf0d8e10340148404832f1efc3fa80df0b5e1b1c2d5840d0142012405187bb00e601dc0cb902c8feb1efc363840d1e8602fc2038029003a16bc79d87bf0d8e103405285ab040e1fd27a1c6c7081a16bc05180a1003600740248407019609443fac07300ea16ac3dd819720511eee3dd81eb03ce1fd27a0c07300ea34fa79dc0bd017e094401484068f9b115c15280cc8f771f340f687ba9e6f3cdc75d822f20d13cde113822b1dc53cae06f80a090f716541e8487788a612c468c47eb83da099a363c5ab0d8e16b443b46c78b5a16bc03880750fd607b443d82670d8e34c277cc2d706553b7e08a88d6903f13c431e47e18e0e156a3dfc5af0fc216ac40d881f1a621d7438385450ab607a43df429b8536088a75bc1e9047616943a486b89d5b009400c82049d5303ec00c80271d4b35cc1e64315862a0882751c5ad1ae60f1a74ec1d1044139ce302832e9cbb0b441b44e5b81c6028a72bc1bd0a5520b60e7882c9ca70ed46a54e5182b239da727c3b5076627325ebc1cd0526084247ec0dd17ad23d647a88fd076a23da725c2690ada39260e982029c8f035421e80a69c87181c1cf8e418aa600aa71cc39b223938d61cc840f07f538ce2c088528d0b07643424e2f889e14aa2f6c5f50bda17ec30091970536087a716c04b013938ae744814f1f1d38a626584cf1c4b13546454e1d80da44c405f8e19803a0f5a70ac53d1c27183430484fa9c23065c04f4e0d88ee1222705c1ff0ae1381e29a86449c0b43c4873859d217d00d601d80349c07180424f4e018c6e234c1f54dff88f6127a6fdd119093d37e6130808a9bef15b41804df5839a08426f7c72b1bbf1b7c1784dd9871e00423a0c1cf0e8137560f68dc785e236de3f185609b5f4bcc28d46778cee16f26c5cf01082639ca123c60b048d2f8636d837504752bf668d87711ddd243e306877091a71b943c348cf919e08ac11a90af0bae4252467d053210a08bc2eb906a91831b5c17847f38c161fca45dc5b5013610d2459c1ed0ac122be3a4872e915b150c2ac47e587c605243f248ab8b661912454c115091d22963a182e8913b07ac4494897844e08ac773489386121692446c22f02ae3e6209cce97029a39f2055c219015604e2442cef3201a05247df487f8dae0baa43ac115254a1b7437b88d690cb378c952485f845e08ac83146fb82520c0a310c6210df6129a0b9c1b317c100d606a81a3031a13f43ba803502e521760e682950425216e24c812c90b3117c3afc75f0e39215e00e80230052442424e485388aa0f62427c0bf017a171a350c39d080d05ce079818d02e905be8cb821c810f0ff42df869b0e1900061ab825d010e05cc000800f02dd021e350869f0d8619ec3998003010d05e627e817882df0a140b7484980aa069c9584845871e0d9a421c3ab0c0d20ee07f801b05a6049a416c28d043120660d2813890271acc36a480782820cca3c4c6df0f1218da401c803022204544a44803921e044c57e4801843e00840664797810a1e5a3fec63f0c891fee23d86310c0d1fc61d9848f0e4e1cac35a86df0abe178c17647ef87661fb62a285588fd317742ef8dea8f8f0ec42ac47b7835e232a3d8c3b30bc11ebe37a874e8f470b5408e83008f3f) (q (ReplayFast.packedGroup 6 0x105e329841716d22e145ac83f51a85105e2a286530592300420b83392241105e16485450ca60fd422e83b12312105c98f8712a2430b2453e932b18a930063298c0126663072874c1ed23b9317e62f8b8f19aa2a64164833903da0ba436d86b51a960ec461250bb967245bc58f47e18ca6476c31f92d9247243a48f787e11bda2da49648ba68fc3194c8908c991892303c0f6854507ea11741d887e1217547be5c78a99190647bc61250e98ca62c148748b1ea6670fd48c4518b85920ce48c54deb822a137c6f5507da2b241f2937ce5324dd41f61da83f5040241f2998c7e31a954a0e9418500a10708048414d4388ba0ec48828d43082d4626312847923114cbe168812306a20bf2946c2eb251a12a2807c54515de2bec5948abf15ba0ed423b861f09be1a44163900ea4df352c1d88c049df30b5c9378ef8a65b3314633900f191905fe012817ea65711e431281ed11494ca662b83b1183d4c9e0f682c9264b1a343a38dc2a647350491e931aa6430b2419c811505d526060f58980a63f2a3c0f687e0a63b0b24312870aa63711ec276929109364c66027931587360f2a989c6e50e9d4b66168835125b2065417e53118baa1ff2987c8a10286009416f9266a3134624882516f96262bd423c83f525be45ba8eed1dd147d4c3626d900ea61705248015309875a157a983c5450b454c160f688b304ce1b2c3a8530383da0f3a980c20d1d6d4bfe36b8692a5f708342bb5283a50612a2818c48d20621fb26f6c2c9067237b28f7c4d70766045419c92faa01f0fd41da8e0d201e1c9c0b386cf23de0db297ec39f07954bee0f68deea51711e4284928b19d94be68c08746a5ef40c42b052f5998a194493d52efa5de315a979c4c108a614aa978cb29157e2c2409b851120454b66168835125b14bbe5c38b15183e0ce426f8b87162a307c1648115075e379a976c04702594b269648b58a1d3194c8748b3925922b9a8b7cb1315924aa48b752eb8b323de2974c4e5099e300a973c4df0996304a972c4e518194b8e26f8adca5c3041c0a152dfa506441296dc4810c0d4b6638f82faa5af460428052078592079c90352d59e56012c0cd52d388f214248b752d18d0a0c641b3518b822a462a967c3af22c94b362c98ce4a59311dc1fa84d7075e1174244841725831b0439352bf8d2a482295ecc651c52330c8858ce69e573cac0cd4db19b6234a463983f519fd22f6305854b117936c623b8db0812f16c400e8097078641b295cc4db09be30aa893c4e719193d0e50a91269c53330c23b8c8a9c4b123464544e389c62b9459384d71605138e7128f4309c62b5a712cadd09ba2bea262ce25098a139c7148c7a9c4b389495e92b89c4b389463b52bd8992137460952bb88da10c295ccc2b098e32a295ad00b1de205247de52b39c160e040be814106514abe27c8498a5534aa458f850916254aa6286850b160d0dae1b4836b00fa4aa2956c07b00fa0daa0bfc17f24cd4aae26a84e91825149e05f8526a5530b7416f802a94ab01ec52a529f87ea408a836d06d08654a6e19c8b94a533185c30c8b7aa07311cc2f29039093d201e1c082d7100d4a4623d84ed093146ee3e8838123754a3e8b782e9251b1b5c397528b8e721c248b7528984023f9a942c39d08094a0e3848738a4ff011c04e527d8c6a2dd27eacfd5164941a62859068a28307b48a0527b9986194c66b5279804e007409352758c5e154c30352738a22142c654527180c20592937c68506cd49ae04b83c10869499e1b6836905460942932c1eb130d498619d8345136926060f68980a4bf183492ec5ad0ff9496e2888ca2a4b30b2419c82e8a4931b6438382ef2492157a8bec2c902220ce48be8190a4af0ec461f5111a22218da928c3b1185949363168606a37b46f46a55249875a043c24f52458ff20bc2921c60d0ff94906675913519c548fe028804d093d0eae2d583aaa47b18fc91cc5ad0ed548de31d906ea467321453f8dcb13dd48be30492298b5e1ff26a0c60b0b561ff2222c5ab0812101422284511a820eaa913c1ed03ce27c2912c5af1a81488e2db82af0bb1487e35a8dcaa43711d4407c3b30fde203c3a75211871e3c6a8b5c6c10d9e394c8b5841ca417195466f5209822a122a903c33705d1481626b83b30911210e4218916a40730fc8fec6531855429e7a990a6a3f311148fc51fb80a20f3285dc713082d17861da85e096eb2dd432890baa3f311ac20444ff8ca62a445238a9b08ee0b2430f85450d1e1c2c367873909fe16828faca4f026e2a3a8f9c0df013947c6089848aa3df090469b4de79bce123a8f4c115217f42fc3a751df876a1fb28eec1eb1319476e16b87d1070218ac1a7868506554766315834f0655475e1da8558a3a72bd43288af2a3a31b6c35a85a48aeb15242dc8574a3830b2417451bd8fc60bc285bcf69216d46ee3428ef8a36f04ac6ac51a38a8a1fe28ccc0810325462e6f38edea30b09043e8517988d614fa8b5c25f1a6d45a620e87af0abd458e2db85d8a2bf012405251578612394a421c65112290ea61d48842a0b32ce43289059166d45365598653153d451e19b8a10a2870ecc600514183d6260a89dc6dd226f1aa40c743ab805200741d551358a9216e42d0512b810a10727a9c6551ea544a63288b2ea2432a1c3298a7e9ed319547b4511798ca194c639511599ee) (ReplayFast.packedGroup 6 0x14444094b25826e402a544c77f0c6d204e23c916c86130ed4184480780c23af23f8c1150fe1179e23c85e68fc307140bf47138c1e49722f3c6250bcd1c1e39c87071b851be630e861f1705191e950871a8bcf151499344178a2211e420b430987662ffa16ec3b1106505fe0bf8d4105ba0c247c845a18a92168a16fd26106822b0216ec65502fe0c246a0911482ff0c245ba82dd0df20b7c0bf82d7058e179c3288aa11732497c0f6833b18ce494420ed33105d10b7637c854505be05fc16b82d1058e18141848a9f116e2c9c5cb81ed24921c4c39c875d19d6187c92f8b2518ca330c23c83f519521684920864705ba140c24f8167075a10740cd46f98bce204c16f817f05ae17c416383090ca23de45508b9924ba07b419d915718cd179e0bf82d10612429a239c1ed21b6352a079c0f30df10b7e32a847285bb0b7c16e812107a600aa239c81302fe0b5c1688309100d05fe0bf830916e905fe3f08a8902fe0c242a28b610ca211cc23d92f515420d1c92f81ed0bce319c3ae83f50b4e09043e88b9905920ba436d86b50f8e30b2239cb610ca215140bf87e118e611cc5504c7386121f44705824102ce32ac97a925f08f2319c1fa8d7b221511ce54481ed16c215140bf83092532194465592f5173211e42394c6386a60e525b0c5450fc22a240bf8309153e330c0f68b6108f633ac92f8c6507ea318c2f38343142d318e39c875d0b4e16841208647210a0db25b0ca8902fe0c2454f81ed19861514654847916c22e5c3128b2496c305fc18487e1198632a423c87d11c1609040b38ceb24e6497c2808c650e760fd48214b2585922c92548c62d0c0e154472047e190260c243f084e11ef11f864098a8905c605fc1848d410ca21f84550925d03da080427d8dcc95132a24328817f19d22d84544817f15222ca4261817f024635cc26a8caa952315145b08a8902fe2ca40bf812305fa0c0419a81e515222e6430c91110ab52d86544817f191a2ca4307925d09c21f8254ec3b9093d2a260bf83091a82339c4098b2702460c040f2871f02ce330c6758a9124be2e5c6328c5f24e62a245b08a9c98bf11ec24f8c4d80a20f2c600c02904052a2630f8ca924e6317a0bfc65502fd291e2f2850082ff291c184863f10262a240bf847b100e0e043e886310ff63be41208541066a194c409860d06122cec67f90e90bce1d742d383f524ba445a403c6530c1a2ea459d8cff15660b2419c854503da0ba436d86b524ba157c92b8c728bcf1c1c36c82f105d2043c2f19309093d05fe544830902fe179c3e88e0b0d0a059c0be88070c5e194c65e8ab319fa33b439c87071b96289a2f3c65315120c24523817f0bce059c6008167197a33b439c8c4d25162e92626c4790a8a4c745d44c01958e4a2c58845e78e3e0da41b68525197a2cec67f8ab317520e14342850908f215140f682c90c4a051c82a85e71fce1b7c18582e896c3130c1d684a09513194c1848cd6948f291c32a865315112a766a583f50e8e46042814a8982460c0438f816705fa183c1848d410696335c5d4928b197a11ec24f8051040600a492e83ca948f1954409c3091a8244541848a89153e291c59381ed19ce15146758a9d1a8238a46008b971c16059c5b087d104820e0454f8b2703da339c2f48ef9066a08046e081150c920bc4409930698030b2430f8b258bce1b7c1748337142d2a261848a8922991076040841c95132a745238309214e2dd432981ed24f62a245d48e0b02ce300488b8b251b6130067058309214e350492e8201022a06546ac4a89861249ec52390a71bda2a72523c309153a183c5ba914d0a8a300492e8c65076a4bd41fa8a4702ce2a2495e4c0185a20c245ba860f153a194c66b925d261a31ca5b0d25d18ca4af4592d2f91ca52bbe2d6843495230b440bf8a90918b12044624a9d86123de2548c7d107020d2c3428ef90c624aca544c7390e761c1c8b54a4785a238a4673836d0e3e090418085a7021e1d7434a8e24914b419498344ff81b60a2c8e2447385920cec45244178c4a3002184c4732646350496c830923b618fc87384171722321416491472472309c63f84771bd5105e6a092d90612439c8ed8653173e105c64844738612476c6a0863f261e14942398cdb1722328c66f8cbf2472456409b8511253e3182239c63f0ca632c45cf8cf5199a04dc284923922b2408c1fa8c6a882f37b4666430986124c8c184932f082e476c6a0930f0a4a11cc54e8ca7164a2e546608ce903da04dc288928888e70c2429291db261e4cbc20b8d410c7e151491c915915222bbc27f84730bca11e45448cab189a07b41fa92490eba1684323908289ff13fc5b08a4717322dec1fa81ed0a22420a27fc545228213fa548ca91170e2c540f682c906720ba436d86b52652352a27fc2c90672229430f862519550c2620b91db25b248f41848a9d1912318c5928b95253633040f68477076a0b2408a82e91bc61232184cd4125b248f420b91db078e31fc807830908ee13fc8908b6089ff0fd483e81ed09fe2a82890c2c917ee0ce46f54309988629fc5b781ed06720b24184926e98ff4bbc63f50bba5ae1b523a1c74305dd2bbe57783f525e1350e8e58e5298bf11e4600c13725051f869968ce8882f1f8499187e1265e194c8ed863f247242ec62f841715622e9c65d81ed05920ce42848479251d)))) (q (q (ReplayFast.packedGroup 6 0x13ac9b7c04f09310d661b982cd06b11e6e23c879aa6db013c093536b84c2034c8aa536988d610aa5d8c2a704392eae1218bab07ea2ec29b3c0d100c54d961528256a6c7111c1ee536181da14fa9afc01d00d103e60c680f8a6bb286c4d181ed13154d6e0f381e916594d669ac8ac103ce29229acc1eb03d228a29abcd1d024d4d5601183caa6a7075c68746a1889e1a829a8c47f02814d3e0ec844a8d070784341534d8796009c093534b8f760fca9a4c5af0b5a29b40428bfea68f0fe4322534580324d121adc2cd06b5470e0dd81449c970a2c8e18e4aa68b009c1e54961887a098427f469d8d3a19fa490c92111d208344b0534383b20a8410e53418c4e18a411180c7028906ce08181b287bf11341d183dea67f0804016933d859e0d2c02682fca67711ec26053398b5e09ea99bc0fb02854cd61548222a66706e40a2487f822a21fa998c1170f594cbe21c8460840f0144103532ba65629ea996c12323214cae3288a7ca65318142fc84c0a64f0e1c1ca5323a212126298fc34b23214c761a58922a5d3151435a86cf25d2156a7b5c0511ed50dae1b58103005543f621f843b088643f2987c24d02fd4c3606d84608a2f014c28b53098b1214a2369c6ad0da54be606b8062a5eb0b2c34652f1825e15e2977c749048a1694974d30703ca090413d52e58c1a181c249830097af10242d691f91a2500560e6801517ad392e1458e4a86ff06841bf4fcd8b6a3f326b5c5b11ad537e60698df8a5b703ec79d4df3829237ca446c22b11194b6630b86368f131e2495252d7809e458409452c982224a9295ec7490ac14ae623c816d0a014ad616a82fca32b46548bd92a48e4b11dc089848b0e4a465214fc29f1b354ace03c807f08654aae09d929fa242130294dc13b065d41567c890548003034c0005299a26214d2947c40500214a260d591a0a50f013c096528388120042937c63125b50aee13f82810576095a201c4030a7d49862748bbc84c7090c131525780c20faa3dcc51f0f720fda928d111002149264ca8991075e264a88cc3bd21ef11f424f50138c5a404a85ac07b00fa0db2826d04d21e53d76859905b04c23d727b5c07f22313d8e7b190b51ed6097c8354f63a1ee096c1308f62a1ef3d5412e90609b5f147c0088daf0a25413687b864d21f10eae1d584069c83090c1ac41b383660502079c1c501e616ac3058e410c8a41348e7c2c123c247da826c60b0b5619142fe81c300da0fdc81d851f0f7200448888ff5077e102c24f812307551ee68e487b904ba146a81dc391205b0044330c3f10cc11dd601c87749c8303cc2d5860b239e1ff43228e4103f20b048f0827d002240b4826903a9c8313ec91e91ff0bd6147c1fb8e4104ba146c920c1d304a948f61c891f7a2b200428f7ce2b256937de3288df6958f0cf41a18ac6a3bb0b4417e4e2b9c5605540a58ea09a3b009468e51cf81e616ac30581590ffa19140e184fb00da17ac1fb85131c82098412f851f0a360af41295119873a00aa6fbc3470692269235dd1270556493a173c9ef041a321a0acc2c1050103ce07982e7038a0562173c5ab0c16048c32285fd0bfe37dc24f415981e600c42d5860b037e066427d86450bd644642f985ff0d76131417e92f3071e0e4c4fa8011004e3fd420540f38b56182c3fe860b0b5603cc32285fb02b235ac22280110062144c1c78391033214d48fb83f905ce363e4d286511345056630585ab01e619142fe81990ada127a079c1c50c1616ac32280f30062066427d83f902b217aa079c0f31b1d46260709022a2df0a8c12b516d993619446454d8f8b5600c430586450bf614d42b88d8f1bb136be3278dae81e70714079516b8b3a0922079c5ab0c16164c079864509f60ffc01380fb233903ce0189287009216ac30586450a6a146c07981ff013611146ec40f387f2062c0e88519051a45ac1f9838f06a60ad418280f2a2d700a401291a1239e03248abc40b00214336197832b03720502778cef1219a08bc8505147854e087a079c35701e5449e15585c6a243114c1ec417b82f606b40865065a0ca2aca3a2c745065144467fa84089f87194c4ea4dc19b823f0a6bdc39b2085217e6bd8eb510be412a885c4e72555439e0f39292a1b70cbc842c1070c0d420e4fb8e0d141d41f65688243166d419667f824317e141563189012a0870b4c16a802a9f230b647c85023909e176226bca6d153e135c542500f81920f627f3c4af0c0d39066608c8a9af739046bd4f9185b600aa224c44908e12cf69498b3c8bbb17742444c8ba5724b946454e538f460c04169802a9c8308d41138ec487df11741f74e2982460c0a712c63109060b6c3034ded88f214442534c9b9936136626c912697072e0c86e4deb813610c264dcc3f1936135c67544d989ba13646164dc1a022052477b4db189b64ba26bdd09110be3b726a5c0ff0202181a37cc6130df1336e16582c91681330e31d90de8f2711741d784d721e90e0e1c18792857f023c15f827c98fb31f426f8cc298fb31f42698c0e9987132c60e4c7b98f6137c2658c1a880710c46898403227d330627084e914c131ee63d84d31819329e69e86c699470b240f68c8d9b6e0ba2409c3411591199e312847907ea1444333881298ff15143e34c7380a20f2a632caad03da2cca5cbc1ed03d6262a5c1c41121bd2d861cd83da9027) (ReplayFast.packedGroup 6 0x1a2c05b84012776397c118822f1e360e3478c436f849605e478b81031e22114c22684551e4e3c8479484fd2401092e69c8f230dc64e0472f417982063c440bc81a3049505e669a8d3302f2009c0128251221a10120bcc1031e2201cc148843706323c5402b837b0d3e03c40128f2104ae0d540bc824b88a63c9a10cc219020e04140138d351a66162c4294219803e016c10c80cf1a7203342238f2284333ca40818f1103420c6478a805700e60a4410c824b06f61a641b784a302063c440d08027097e12dc7938f250c9a14745058f2286df009c1ed424b820a040c22184411e4e3c848ae83de8433016c10c862d0c5e051210cc5731e52040c78881a106e20c6478a8057020e041414880270032009469a8d330c0e152c25e8f1706de073c1ab82190e66092c12c859d1e4214543a082031e2644fc0f48f270c9a2fa228ac1050206009c221843d1e4e3c8c8ae911c843301cc148923b2502110410c44bd86d2095a18cc319020a041c69a8d33064e181c012858d043d112e2c685910c0d0c66012821c85230a441418025043a0a442258f29052e3c7419183191e1e3c6c0a786ae88970a44141802508950a4678a82871e320a4c1c88f1c83bb016c0a041db8b9e34d469984bd1e4e076c0ee93b11e4a0764014801b07b23ca478b829100ea34e405f844d1e4216749e28533087a014c1f38c3d1842119428a86648b9f00a41ed45c1845e4be21bfc29122d5016e9ea805b279a3c8c06483e31e3e14a42c0837f1e51016e9e68f2300b610ec0d88f2680b74f347918d3900b6170478a819d0dc606ac0d78e5f1e223c740398293262e08bc1bf8f190b9e3ca269cc0d90d5d016e2b993cd1e46170478a8057033a03249e983d90e220e6c79080771a72016a9e9c5c11e2a0a4c9e953cda79a4f5672f80bb00d94f4e0d78f1ca79b0dfc9e3c5cd1e514e0606b85d71e3138de0f0825692ef035c357c6e31cbd170637185c11e520dfc72f45c18d5e07440ec8f1703b617040d581af1e220dbc78e83570b9e3c5c7898f1904f2096c4bb45c18dc6397c1bf8f2903de1702357c0c7089517067898235278d0dfe9c08053035a06ac0d881af1e1e3c447938f1d06fe3c542e082970c9a01cc0ce80c90d1605ac3578e36a703110c95b8f27037634ba95bc44308823c9c9c08f2086ff01541bf85c181ae03649e68f1886ff06bc78e829703623c9c326844303563c44039819d018e0dec34592b70d5e17042b982231b560c141bf8f16a7a34d0c03a8f16a79f036428b53cd8bae3c8a02fc0eb00bd4f2e21c839907f94f26258852ca78f173c78c4d9f855638cc22a802301991d96794843d01b615cc14180cb09461d947878055034a02ac78a82a11e2e367c34d85bf0b3a08668ac8f208157069402a830d001648ac9099269001e0862005c00b001a02aa3b2c3d30ec94f160348e5ea10b041484253c3827e3c3a9e0cf0f029e3c6a939c65124e54efe21c843d1e423ca42c083dea69f0a0c142828705163c5c78a934f1e514ef606c8062a7770e640378f1e8e8301d43a04765852e10f41eb83d9094612fc25b85731e4e3c9432681a90b82147434c8764a773359495153b785f646449dac04d02514ece7bc90a7022e42da9d8c4b5095a181a25ec4b9097a465a69dcdc91b8a105469d514da29a19447efc65515413cc67ef825f04b63cc27efcf2d04ba3f7a47bcf911afd23ce9d888f7022a23ca9d8c111022628ba997cd391f8d3f2e9978fcb08263c8a997c415081e3c823afc0d90ebe4cba9d7c01d07b14eb632a8a10a7570e649d4c40f265e167438d92a107f94cbe207932ea74f2f4423053a580964e429d1c39d07994e861b681b506cd4e7e4a5811512214e7608a8113122d4e6e0848180a73311ec9264a55824629529cbc085022e064a9cac5b1272947c623b91f0a72b0efc9594021802e00841024ed184be09747cc4dd380f201f46e94e6980f201f413e8079002e01f401085b3040a09e2733ce671da2398c12d8e689da3097412f8eb2918f231c74a4ec19d8216747685393892e0f326c1c07d00f6360a733ce671d6209847694be197c20bb2170c029004e0b829c6c5af0ed5380e1df8e031ad507ee2d983c503f5489e2a781f31ad5472e30684f6a2830b04100500d9b92175c6dc4215839a08ac10a4f778ca227da54dc99b164207a451a47afa2822a6c0f38a10883f107c3d785608bc7178c1744a819eee182c3068a8112f93dde305860d244d2a060f58a809917322c27084e70c1a40340e28f76a01b322c27084e90c1a183c806811115ad4036306893299171824306900d038a322a806d00d271915668e58558a01b182430784e1022a40329c7c3e507ce38ea109c28704253e0e04982808b77109c68a44e3a71e16ea26bc60f0c121834271860b09ae07b46478f8319b94e46305860d07414e3e2f485ef036206b4260538d8c1218343078b030222253a9c5c94f022a24529c4c65319f9392e06d8e4aa70f18bc19953858596090c1af52fb8c464bea9c1c1eb066e0b241e751af854e46bc10e81db05f54e06258865c82df0a9c0b741b98c1a0cac19781b921b61fec0a0476d80361db29bfc04701494df616982faa6f703940e4537987c6434a9bbc3bf0931415682a802a853f115c14f430f841a0b3418753758c8209ec6d75373a2ae0e7400853718f56)) (q (ReplayFast.packedGroup 6 0x1f0e023809e82bf044419c815f25fe1eb23b3c3a507b51d960f592448ebf1954633474184821f445f247358c1e410c8ab86068e673b7486583e3218d1b46012801904050f2632a83c90c6d1abe66190f48d4733348228cc88d3f2c5c4cc8a331b962c6234cc3c1093d19ee99e931c8793184c2ef85db198a1a7c666867b163e283c0f58345079119ee3098619171e4c74309861719421a7c66681e50bb6283c61284e900c21a8c1d986990cf51a8e2ae874f0dca0faa34fc6130c2a164c668469988f6320a345c1eb079d19ee1d683b3190613ac24c466d8b6a0a02332c2cf263a0d2c98f8395065601346d445ed873a102a2e7c685270d17062c8894702222be22c8c113022a2432296c07f089e366228ac5151f1a40240aa8e9e8a2b1454743814f1f7514560a581491ddd11368f7805b089a3e1c0ab8e98889b05440a68e7e87f717dc302832c87bf182c45542a9818e087a148c2c10729092e7858f0d0c9a3bda10cc6090c56463c8ec832d072a17b47f381b2842f01c4142825d2389084616581ed270a090c3f5818d05dd077623d937683b7045c432848e83b316cc2b8417582ce34fa0b5c4d50c6d054e0fb8125060104ce071809c821316d46f5405b9c56054c0ad8e50802710ec0d48704801f0aac8f5400d884a4a12002c43b01aa104427e81750d461a7c05b867b07f60014044400b8732004a001c003026603ac9a78f188007002c125843b1e4e000c3718e5f04324efa005c00b0dc6397c0018f0f029e4842005c1330522016c3718e5f001608d411781db1e26074478a400b8266033c3718e5f00a6000c7878f1d034a002c9159269242a1c1433680bf03b23c7c0068f15061a1b440ee8573001e20642518766801b000c7878f1d034a1b8c72f80530266033c00587050cda0764084400b80b63c740018f0f026602f4005807500ee003478b8f2102d63c4c0e98f6b1e3e076c0ec866d23ce07748d68f1483bb0c3410841db826602f43718e5f045e087478a41d982661b8c72f84550e6905ae02d80031e1e3c743718e5f046a05ac78a830d0f8505ae9e8805b9e3a016c0b58f148213042478f416b82d601d478b81d9026602f4906416b80063c3c0d28133019e02f43718e5f00a61c14336824b07be042478c8f1f08aa08d49078f12821304cc05f930880b70c140018f0f1e3a069409980cf017e1b8c72f873501d63c64117805b0212346478f4109806611541f185170cda00348f3821080b704cc0018f0f04163c74067800b00b6128c318816b06663c4416b91a0800704cc07581dd096e3c943718e5f00060f9c125400383ba12fc79384b71e4a1b8c72f8f1903b63c5409980cf00061c740848f23087614cc23241db8dc6397c02d800b027e0c7478d81dd096e056c79241338016016c226813308a63c9c0d38f0f042e0502099c44d03b63c5428a86e31cbe016c1548f0f034a3c744658f17026605da154c1dd042f11343718e5f042e3c3c0d382191e4d085e0848f230552076c78a85150dc6397c25b84bf1e4a3c9c1f3853300061c7410b444d82123c8c154851503b63c5414386e31cbe08bc4bb800b00b6164478b85c11e3e00cc1f184550a2e19b403b800d23ce3c84108844d060a232c29645c18736164478b807d02123c8c28a805b0b820f6446580cd07ae3c7415287648b831b8c72f80530a2a25dc0ed8f15050e1134790822f08a63c9c6ce926c8b23042479182a90a2a076c78a82870dc6397c117897700a601d43a0922b0ae619c422a8f1f0736214c7258f2888ab00cc1f193bc85531b8c72f82a91a5e016c95b8f2908aa3c9c21d843f1e463c8490b85c50e21115695b8f2906df12c4190c5811b0d0aa6005805b028212fc793843b08864f1c7914133860a002c02d81332785076e1908f2303b60a8478b82a91e52032c28a89770dc6397c98485891e3e1c441b78f208643076c1508f1705523ca428a86e31cbe34d469985890d12282c38883a71e42167422a8e9d24de0c5419093c088ab3c5c15786e31cbe3c4c13c823504b626220edc1db1e46016c22380cd0046162450541db8b12076c2c4805b08aa2002296cf1d061a4f0a28ec03307c61d7a28ac3df1e3112f66d387d50b264cfa200c5931b4d0f7e69a8d330fed0dbe22083e327550c668cb821e83bb002c0ee41db83b64832148c0eb1e31000e143800b00b619c493480031a5e0c1409f421792ee119210ac39b1c6505e622b852c8017085c78a81791e1e085400542178b12009c1ec800b060a05e478780250196089478a8215861a0c2c9088f1c801705e4787829101e2009c005843708a611342238f271e423c8c0d380771a72484c25183db0016114c79381791e1e10dc0d384471e4634e40788291089a3c8403b9213094a3c9425180552562467c05f80190ae601a472f814f1e36162431d8f1509ee20b410b821508fe3c5c1178f13093e38d478c400b8016092e79181099a6a34cc3b8400b804e0f5c0058f270dc6092c72f400b9a72009c1ec857307ae120c25181791e1e0a440788d351a66069c21d921300e6002c7888f150212112a001c22f0b82000c108424b82f208662588d2e82f305e4065821882f305e410cc107020a009c69a8d33229505e61b783191e2a092c0bc8f17086e02fc10c8f1d00ae040c78880730522114c22684551e4e3c8479481a309fa) (q (ReplayFast.packedGroup 6 0xbb28ecd1d90601351e09191d91a8d47be09191ef1a8d34461138d109cd739fc7558e6b1dd63bb401a8ef2a42f16b46da5215a3de0c02909c4e102263f727d1cfa31cfa08ac7cc521182520c02906cea1061a3bda905c1131f01480609b82c9251947be302849aa3db048c24f51eba6163eda8f3ce93044e3a427c2c15702a23e128ecc605093d475e04d866ca3a3048c8e2c49f233f181417e4eb3845a3aca8c9c6270c79461e2d78db4a30708d476642118e8e1d4492986cb0dbe08428b5c051168538de1518e36a2bb418c31d906a87d7150c1f5514b8b864dca864c41102e12a6e328920a8f5f1ebc54d4f4f8b3a432258ac07b1e9d2c269548b091629392e21e8e4aa197432c7b880db1ec9432e06980d5219544e63658262a207021400150fb887a110c22090faa1ef1944550505584b63d32005c40d0015184e30b861297a310e4208845f17a2022a7b0c07500e201dc7b050058ca22862800d109093d3fce93790549e6b3fcc802859d2001330e320924704f9205e40b8cc31e6a105480f50f5887a11922bcc1b10a7d0fae35a86bf0d9215741f5822b0af143a623785d8a1b7125c0954249839e0a34124445188a2101a3e6c07d0f991d6e039875a86c706d41b1939aa18f150c0f5855c96132ca42888b0899bf496c66f508f8a16142460e5059a32618da822d121227140de6d789a5206307a40f58a3ea00f10f48034ed19da2000a7fcd0091ff21452804d1ff06053fe617e82d5232227d27f3c4a32216133c6154fdd876a42fc8eb4fd5a216306c2728ca89c5b10c4716842a8f8f150c3e34fb3a6ee18046b544cd899a11e428486209f1b3e349718afa9f1b139426d8ad683bb13b40ee4f8989ca49c27b5cdf9244248c27a1c39b22413cf600b93549e6303547904f2f845e278a794ce8102a23e224a8c95109ba24ea793d39d12a204445824f2582760432595c3fb054e2caa47bc0c31f2223da1d0c0510ada0e8247bc63123da23da790c4111e413c8e23d84989e4310e40534a47831e1a9c35286d92302291c1754b03a716044c0888b029e3f180c5204f1d85961a2a0edc3b303b53c6e5138653142d378e6f182ee9c6f17e42f885ff0c0a38da309c6190c262e125d4c6f90c4a2ea278cd2ad230515de30d85769e2f18349cc4f158c564d02789c63f26e93c4621e930c800306840004f0f881e4f2a77ec45327911ee68f087b89df716b49b44edd85824ce274fc02f26cd05662d78158900306644004819832a2062739c47b26e116ee07185ba9be70b6c86d44ff887a13fa02cc0591be536be17190e898f718fc6d74c03980631ea736c2d924e9307e1cd90f698233044612850d183d398e32e8e390861345606f8d149c23037c7084b39809a461a59bc04b073a10941e54b31854a34f2595c5f71ce52c960d4864d25952c6e1538222961f4c4c8814b018b5e296a578c9a102fd2b8e3128543041a15e2187c623061d2b3e0e993648f2f16bc1608d2f02b1086e3cb8fd483c7086c0f14ac589e2126a51dc5b514b526862da87fc9227135459247d789be3f223e9ce4f09311e5e3e98efb15e22b8c76e87d7166e071448990590b5616bc5958a3b010a1e5c278936113420804051806d1d3d20860f48e628f2f2b8c77d8af116560ec448987d7166e2c0409583c70226137c7e4879709de11d458747d3967207143eb8b370c122b3c77d8af115c63b7441089130fa63bf42788a530a7e4d842cb918f147611a472d806d03822cc44d08ac5010a2c6c06691d5041a01841b98e6d02da0a9c79e4efd92261f5c59b8efb15e22b8c580812b02260ebc26f8efd161e13bc2cc83c71f913bf623a87979df62bc457183af0fa6244c3eb8b370c12294c3cb8a3a9df73ecc2d681c50fa61daa6e8c3b51ba2423a3e9c9130c7e1eec3e98acf02da2c6a76ecfb31dba14842cb8efb160214a49484efb95c6165c598859916562c6c23b83b30a86374426f84889ba337443934edd8b2e222274fc1e900c2398a74cc3c7079a012c2184e5f83da16926d8c22726d51d163a2813e8aef15242dc8576980713a426a84e1180531de6d892e7180a134c63b4e51809e4e4a6d0cda11e623cba727cf430a7d29a62a5924c94cb0b841d24a61841a04dc1894a5185960bba3cac9790f2a28b42cc859714ce07ac5348343021e474417847959ca21e52520c32d065e0a9c18c479586a21e54531880b14c91e56520865f14a20b347278a61021e11d431282fb0bf218f426185990b2e299c53485430f2939461a689229c9f29942788e3586a2393a532ce3514c9393e17d85f90c7938d63298a6e9c5711ec6b99319093137be35c823a9bd70b3496e45e383da1d2436b85e30ab5058e02a805302c511ce1d6810f08e516862dc85a09a5f080410285af253932361658c8c8bdb113c2f6400b8882002a5c1cda91a5e2e0a6d4cefd08223bea697c2370462413a661c817202d278e6618d2f13c536860408f311fba09847f94d9d810209747ae4d99805e00dc01c8eb89a730e941eb4d35803600940944d3395aa0ed456b4d2f9b42330c1d789d68f07013c3c14cc985f20ffa662c26104ba417a661ce4f1b4130869cf811302222bfa4bbc0df01451bf608b8dee887f10fc37e48ab809a01240cd4865876a40c2429c101206d020e041912706cd20b607e8182903303f47fc480181be) (ReplayFast.packedGroup 6 0x50367e882fca81701840b05409935a04dc4f554078d621c8285fc1130fdf0ecc85f87ee8aeb18742ba524f8196493aa02c2fb05fa013489754038b1a0cba9d1c4930c0d1c964b78bef0e4a33529cac5431fb9489e6a88f910ff5459e9ca83bf2745446632889e881c7380c9ca83bf0b62446483680492002489c04e80bf01c6102c8b3440388d6100aa00c60109394bee03e807904fd15262a485b925f54ffe88c91d9078a394a264c4c909ba134457b44c995b2132456b4ef59dda3bd42ce8ed4971700c45c582808ab315142ac521b89a2486a34cc69905f9121e24387eca7fb18fc58053fb83d647029fcc2e90bbe18da8b5ce29024645ac8e853f78bfe36d21f7c06107dd4fd608882f0a7ab13ac9ea53bd82260454482417b82860514082817aa73b35ac9ca93bd1c051a663028698a577152c9ce52478b5a4aea551c5ad154543d606d90f49753185c5d444bd858212f2916ca9b22291f1619c87c4836b06d49234e3788d62bba54ec3611c6d02d623e8a9c807f00fc91640418c820a0405a827e807f00643dd863f007e01049844db1850e36c210cc34f04314ea621c93a8a02b18fc80a401580ae005210bc0d3042d1d961a28764a76f0b3c9db50078516401a6cec2af1b3902ae14980aa800b068c0024683a3921a0a271c0ed09c50dae956836aa7e706ac68f53f1a66e4ad40a153ef8bee4b72622c3b118894fa630282f527d14bf6307815325f94fb61d98b5a830b01c40c253eb9b060b448ee811d262d4fa654e869985a63f4434c904295970dcc56553e7829a0c4a489c34112254d3e0a1933708fe126a987c63f269d337e29a8a5a8d8f41a466f417d9cba1b1c0be930f01994f9629290eea7c716bc9cf53a38c024e8c6a853e189c2324299ec65f05a24cf2908c029004e00741019210a7bf0d1c1a0898e964b110c59253b585f60bf436893b4a56f0b4c95b539fa73e09ea9eec1171bcd4f6e8ff8534a7b3037c13e4f238f5649e479153178c1a4c5a9ebc0e321c14f561e98f22a7a704ac00146fd875e1bf29e8cfc313b9329e31a8f78870b031c1c28ca6a79b194432a8b98a79719449e4c65514314a9e9538a24a78f2694329899aa78b19444de53c39a9604a27a4c6df1e914f0624192aaa77f052c782523b8b6648ea9dec54d0a9e3f429ddcf6d13994eae9b38010a747046c24f52ab8c624aaa9cfd0e104f94e762a69044a73711b423380cca50318fc9404e25a2e238929ccc029003a080a9c9c3fb0631337e66f8cbea7174b6c1945385859e0d2c98e933f06554e0699f932da65a0cba9bbc96915520214635536f93022662293c0bb0a4d4dae6d789a48b9f0b5c1c08e0b0fa240a42e752458c6a0d2492253678cee1ee2996c2cf0636050407d82fc9fa304947e8527585ae49d41b4531984f64d9c13e51fd88d20332791ce731e4547c69b7849aa3cb39cc2758f2387963c8a8d8c4e9183946362238d38a26f03f40c3502b85ae0e048158e0aa25b0d2c99650bba1764a927e8c11d0055393e0d983329bd719444b44de381f60cba5d5cdf3219922ee1c480cc8fa711d408b8de28e1711ac8eb8109117601449d146ed89022a421adc35b187e2d5c3e991fd12722eec61f8c330e16308c166837302da479437686a91512306c288847923192a263d5810f031d1c2e49c8c0d18460b3430f816d08ee4794374870b0a8a30ea3e9c35b0f0330fc0e291fc86b74c641ad46a5835e46c40e4435b8ca20d6a281c47b0a05141e2758f228a071eac27587d286b74dac9bb91f1225a18345de82cd12761e04261835b06e2135460e847b0f564e04791810f1c9e3094283852126e6063c35386a50db246049298fd10a060d7c57391870f1a29bc5d58c3c86b724ec5de84d506b630723c0c93b177a186454487ab2702043c0c786a70f0218da544cc35183a30945de861908f22a246f5854518790d6e3d59381021e0d6c89b86eca387470c80551f1981e138449d8c0f0c322a2439191f118494e060b68c24a6ef07149bac6512259304e608850b0a22304a9b8c653184d4dae3288b58a6d3194461a5367809208120f0c1e104a94d868148332842315141084aa3858a2a8a9aad20713ad0846108855aa69f2c040bf534180a2442299ed2a90e3d4ce626a86170f1304443c453339b42054473350bb82da42ea98cc341069226a2983c7470d664c1a98bc47b15210436086869900554c4e24f91d908fe11f40fb81f100554c360d68144a403079c0f48adea1bf0b2c9814f6f8c4a0ce49004f6d902e362c0a790df1ce339c4208840f1ed939c686e84151edd36a60eb82049b1736a46c5840f082a39c286fcf7121ca104c86f530b86860cf455a5309a512066a971d2e313214bfe24f84a108f613e2531c4d514c54be661984d518294b9e0f68c8ca5c707b44bc500fa01e466a96ec6051a714b2e1308978a56f34d418052a9830620b43688d80a51b1d5497d528194a61f8293ac1b3065949c62da8db49cb7396c05180e10bb149be18d93328bc31784544526d8b6a1daa934c5a513b1482623b81151bc7378c9045139a272370a92dc5b5013609fa89cd1390ea10c26606830918653f9e2b186069fab3f9c7ea524d8b6210d2923c36523a9491650d83471339421607d81409cdf42140a04da99b5239ba91dc1f9050148c62d88db4a4570b2c44952218592)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a4057885f051a2792057cef70e662f0c23140a9816602a4057867d21f643f46cc90892202431487f90d904b63c82399cc131da608cc61643778806422a0b7c40305f618142ff85f9263a183c1bb816f07290a3639990cb1ec20a342178e052012014c14383e31ce2072c0d1903e97870a341a0814f1687205c4a08bc314f63174121816d1fa5100e2c58ebd1ffa12f424e8e3700a23afc7838051189a2d0c8df84029d7f125c75f82fd1fd717fc3f94e37897a183c71b84990bfa11f4549c771152538de24e858b097a471417b811d1d7a3ff4307849309e246fc71b83950f721fcc7a785850b353cd69e289ba9c6f38dc9cc903b0fe538de71b84050cee175452d4ebd897a12742c5931f237e3af424b84031e0315b46264e75829e39d2201c5ad08053af625e931f023a0b3c75e87f30b2617cc771cfef21993af62c584bd204612642fb93810cc91b4e75e90b088c70a3479a8733201210bc1f1817721710a367808d8b1d820a3476980db05721b4c2314ed39da63b8a79ac14f1e6a3fb41f18feb02ee3fda7f6cfed02ee3fea821cf6d18dd408e25e849d09e2162c99f8ebb9d76166a7fecd83060d3fbe8d58da70729127624e931d05f6197c2ff8db50baa505a7eacf6d135512767ea84f9195217ac3f984bd1faa13e465485eb107e162c9cc8c731faa166c2c584bd09f232a42f5849d024a0bdc0168ebb0fee0e547af8819035e1c7c1c54bfd9eda2ff27eac5970b1616649cc83da9ee3194c4ee4ca999523f52783c1f5077a3b3a75fc051092e2d0a2c5c58b0d7530b66098c2c8b1712f40fc858b1d7e16bc52d85f3103e166a500c4e914013afe2c58627858216bc14881af039203b4811458b8b1601fc31382c10b5e0a447fa91f9038e003c2ec46278b160b0425e81f103ee01fc767839d2212126475f8641072a06bc3134ecfa08650322c5c1f703e212f430782c10f9216bc14891090b16296c3fe81c70bfe45bc9cf82fd1d9e3bea2c5c1af0b5e3d7c8a881c91a3e03b413e91e30bb22a742c54ecf87723f42313c1f703e2183c0e480b90aa24c4c88482f70932181c31384f89d7f12f427c8627072a3d7c8a881af1a3e09f48f193a322dd32a68858ca8893b467c24e4ebd9d9e0f8c8564e75a00605dc7fe45179dfe39d420a8f0682b7056c85081511fd1056e0ad814f1fdd03469e7851701a23dc270cce191d960f948544e1987ce0f847634b63a232279a489d3ed16c512f637184bd256e415c48982d10cbe3604933884501fa094409480cb1c31244e82b84bd256e4c7430782551d7a38d460185eb12260e4c75f88970fe6300c2f5835b11b23d8c3c689769d7f16241104913897a3af471a8c0320ae4adc12a931d1d7e0c0c8df90511ec60e545d88ef1131625d4489897ea0a317ac3fbc60f0fed3af682b84bd263a13dc1a8859720a217541188394912f414c44b8ebd045e41aa829d0952306414a467c8cf04560f8c83f4989809e0f3246cc9851312236485f897ca1170bec2ea93f6a10f493c1eb5057897a1aec1a884f7180617ac8c346bb9dba0a4454e82fa8c67421c86b82351e1512f68ff86330d7612f4179908f20ae16ac9088a9387ae2a4c8a850578c661aec82b908aa127424c11791eaa1273eb40a48feea11f18cc35d9057180617ac2c7c60f0ee112f631986bb1d7e12f42d593b505ee113225ec60f0c661aec82b8c030bd612f41ca81af0ee21764155858f263e47741c5458f980617ac026858f0251415e1a890568d7718cc2d786bb2117300c2f58db48d7716bc31983510c7a17cc6da4633897a13dc27a83510b2e166429e8395235218cc9da82d1046118ce30785af0ffa1aec91244bd8c1e0b041c983910baa12f475f832920a2415c60185eb089a013469a82030b26159431993c2a0af166431e85f92769414627b8599276a17fc3b55049a6f24352823ca130ca628827bad37524053b6e76d8ecc9e9f01340eb8607167215341014ef593ba19444ed4edba1560f8c8574c018ada3002146c28d052a3b6a118d24f07b903be077822d045e3bd2077c0ef21663d3c86740ef846203ba7b9d37118693bc67788f73045a08c47734f739d9a08e484a4293851a0a5414990c08e4b1c9464c4ef796ca0cf44f2cf6d13c92d967b68b64980330041e64ed9886a1022125c027003a04a207bced91d9a3a8477b824b01ed3d7e05e80c703913ba67af8f730b3a3dd275fd3f1059e501275dc2cf0c5e0cac1c482cf0c5e4cb269cc585074a451469c4eb1847208dc1189048985b3aec75f859d1d61304e11b823120ae411c2ce90509823304c608908f185903be0778ed39dd216747694f0d8f721912188d08b0622424a781ced91e1a16747814ec19d823b22a0ec7b90729506e027805106055066730814b0005505e35283949e033c24780859d1dad33c666c865319e150562698a8c9403134c500415d8696360c0ae4a27940226ec51386671419504e90c91ff008a4762a08c9e714f6503e0308e66a1db15a41de83c50ada36d472984970bd542f66578ccb0a2233da34cc49707721a62654c4e509a632a2729c34b1ca636040ae5009a1da43942ce90bc9077486480447d58b62296a1bbc7d506ee0bec41d8302a747183c6c182d123ba15449d15381a63a0b3c1c49380a3530d4498e82cf0c560e1c1c491a92659154630185510aa6) (ReplayFast.packedGroup 6 0x2f341f9859f22ae144c28f845b056a14643df80f5072e00f4113830d002904360ae8351069604341808d810c0a0b4c0d884fb27fe0d6c7af849f075a34540ac824f051a11fc231845d0caa5042231c4c308c6495a23fc4c307d21c0c3a48b750fda48b2231c7030e92118ca088cdd05ba2a7a231d40f21ed0a361ad84c3254e0a343f6874f0dca0fa4231845d0caa279a231d005142d0a369d68a1a83630d2c057810d060217e416a860513ea4ca40d892f2821b05741a880af05ea0e3c08684fb258a049414687a308c5087610e82230052455c98b44638b3647dc98b410da2a21d34400834b142a3d7c1c7835108c645b495b92d7021a225c23f923b04a23d8c4be898312f61e4c4bc447f912e278c879901b21560c344d986551375118e057847b08c612642b49151071e02bc23d849926e636d2231ce2b015d10de2d58570880713a42728a1687731fcc2cd40b3a63a197c1c540af816602bc1c6c1c300d9062681286bd1d41061e1e38f3d0eda048c8f79341093502ce0c381890b3202cc0578187031208c41a88a55024638a434c82fd189a17fc9c64187816602bc0c383510c7a16642f985f924720bf409183c6830f02cc05780f3071a048c8f7818709350e3605780f30166300c1e385eb242d02ce05980af03120d448e88231838a13d20c4c0af038a13e207bd369186502ce05780f723a2071463b85eb1b6a461c2ea817f072a02cc2cb886d046102ce07b80af23a2071463b85eb1b6a17541ca918702fe1fcc1c680b323220622059c0f7015e47440e28c770bd636d42ea8395071a461c0bf87f3023e02cc0c4d399210d03de1c6860f015e0d2c1a882f901e612842cd8c030ae617ac6da91870ee217542e485ad0da24e640e2814302fe0d6c920865d0b120f5c76d8453249e03dc824822f0312278c8268a24871b183c0578d47263a38d460180f30bd636d48c387710baa17242d681c502fe0d6c1c2c59b0ae6162444b8edb13c641fc77f90f921a6217414a80d722a5096e2cc80f2815f12f4a0980ae821b3d7c10e40af815e057425e825b05f2058c08684c3093612840c3c5fd08fa014441f83ca82c707d42b681fd20010436057825b05e60be40ae8351069612f42cd816300a2061c0f882c1230e44243dd85eb09f20c4c1dc810d252e49bc8a54313a50a00448f091b521c1061e12d8163273231342d6911d0cba346405f8e2c82c702bc1a8825b05e60be41a584bd0c1e058c1ad9229070a127a0b1c4bd015e096c17c835105e605741a583350c1e127c25093130bfa11f423f883f1b6a10140a18385030e17f43b892410b92175427c85310bfa17dc0f292dd017e10dc229924f21c2342c7b08163062601846c58c6f16ce314c09b8b4282c7184c31b87850f0e0dd435f866908c601840b18d8b047e340c1f680db03950e1638f838502150c4e18989e684b702bc25e825b071a127420183bd077e1fcc2028dd8880712f426180af06a2485417a810f0c1e0d2c3d1814306b64be431f925f0ffa48a42c2852f1dea499c0b3858708062d5a2c3c3ad14c620cc3a786a90ca2063c49d449d871a12f405790ed071a096c25e87a3015e05741a8834b0c1e166c1ad863f05a236043fe8125092a125c2ea8e431dea161c44b438d84b60e32201c939183629b49a4813703d23cb21c6c4bd015e0d441a5815d051a0d6c6c08293871e206472e428d8e660a3212dc4bd015e0d441a5849d04b6280414982c11dba461c28f934306ef498c28c42939952280426183770fe60a4a1bbc377073a4a1489f917886ef31ec1c68010852720fc29784e9282a01842698c5312b232bc042882084b712741d684bd015e0d2c3d1814302ba0d4419a860f06ee125c24890ed060236042ff82c70bf24fa46da91870ee207842ea85c90a5e197468c8877030e10dc9278d0b0b163d84309863704b638043bf878500ae0a4c68487490d7e1c14201940f07d219d479b822f045643247a5458ba8220c4ca078ab3152e29345468667155d0c4e5138a2284b7184c31b877f0efa1d2437084030626503c12d43139b420c4c52487ed14950dde24e84bd0bd60ddc2c2c83f0fe61db21bbc4bd015e05741bb849d0f4647c41cd802a893b12f4307849d0052161426184990bfa2a4a2c2c4bd015e127400d80291ca60d441a5858b09f219f42c28159230e10143e191b500211616057849d0052162c1a884f90cfa1614202883b8cee31ea2c2c49d097a02bc2c5835105a61ccc2cd85530b0a4b92399c5ab0a9e15c22c5c49d0bd600a43078a92893b02bc1a884bd02ba0ddc24e8159093213e433e880123b112760578351097a05741bb92af015e0d4425e815d051a1e8c1a5860f23b2049417a867d014a162c24e8a5b0ffa144c2cf83f704aa146c12f8a7b07622a9a33ec65d1df5162e0a180a5093a296c3fe851307ee116c12a851b04be096a24ec59b0c8234e2231c6370efe1d24201428d8b5615c4301854d0519100e3288a1d144a31fc4f443778c0a11f4146cfd10601096e32891f4815f20ec057416f83660ca2059c02d1d7502be201931d060612f42c58ffd05f602bc09282d307363b3a057c16f097a127420182fb0c0a126427885ff1b6a162c98e93f106ee14e429e87f30153197c98e835b0c1e0bec2ff878d060646fc5e681c1072a0b4c12a85310b92493c1c58bd70506)) (q (ReplayFast.packedGroup 6 0x29c20dccaab15064e5453c415d93ca1fbc4f740f9885a3db463040b387620ecc62140a996de2e443f78b94806b005401a85ff05f60bf4057815d101602a40fc82c1052247840e3859b0b024a5c3e140a9802a00d42ff82fd237e11fa01ac15d002a02bc01a931d263e19ec0548631059e183c93881f901664edca02848305e62902059d2fd0a0d02a60ae801501520e5405780350c620b3c33d931f263a183c059832f03a203e48a3854b1e2e4f0a07cc035263a02bc3188015059e0574059933f065d02ce057931d0c620b3c33d860f280a11ec28387fb03ae159c10140a9815e00d431882cf263a057400a839101521994283927103f24bf2054c631059e19ec98f931d0c1e4f0ca02832f0b1a369a01ac60f0fe6294c0ae8015093a071c307878d015243841ca81c1235e05f4057880b189a141c9da86050bf20b4417b83630d060e2c1ad915b05561dc422684c3006a03bc3928651208502a60ae8015093a0e540e091af02fa0c44057860f0f1a202c32f830305f602cc927880105aa0aac15186bb042e141c094801d07b2164c1ad87710bb202a429c83852666087201ac169006a07dc0dc40358a2a07dc07c803528320c2c0a582b51d0507de0fe81f6893b057400a80af05823ff40e091770fe6202c1ea859a82bb127400a815d097a0b0414891e101be0e240e444bd8bfe0bf48df941d08030e442ff82fb0be60cac20093848973190400893731db1127600a815d0bfe0bec31f941704e611fe8ac93aa88c727bc28589ec880f0ecc7754403a7963c6a188cd831ba60c1a077c0ef062210bc11c8ec087e7175c21a42f585ee0e920aed21702b90bce167860f27865014a0142b5882a244a156d12107b200f601e84c082bb0054057860f02ba18a43438597055a0b3c9db940509062902156c15d002a02bc2cc85970d0e0ab416093b505aa45441ec801d27321bea156c01502ba165c0578f5f0b321a1c156862727690ab600a8395035e0b441c54217a83635ea0aec7f702b9061e70c8eda82bb00541ca81af015e183c0e480b902ba13ec23d8187263a4c7c33d82cf0c621fec0eb811d0aa235442aa9187273103e673b8e97118e398474780f91d2907f60a78ff90fca36220fbc05303ee145428e84391fee3ccc7eb8fff203a068c10b41f7a03e0f8c80b41b99cd63fe20c3c015072a061c35240358da63b2c73d8ea71d92399401a8ec6830f0054057815d09f6477432f804d27d60ee20aec015072a06bc0e480b91ebe02bc307815d263a4c7c33d82cf0c62061c897813b064611ec0dc83a71671061e318920f065d057600a8395035e3d7c0ae838a82fb285495a813e82bb00541ca81af039202e48a8874d1ebe347c057860f05a2477432f919b02ba446c8d7856d0e7a07dc0fe817d1eda061a0bec17d1c3208b41178eef07c23baa0fec403277507de7788b6327763f5440b8edb061636420aec01522a21d340ae418797fe139c5fb417d82fa061c1f283e721a1061e77283e11dc105f68248ee682bb0e540d7815d0b5e4cf20aec65f23ba0134057860f0bb2166c2bd862d27d64f0a00ac059242e1fdc00a815d06a203ca0aec01502ba0f1c9a280af030e13ac091930f230e4a2496a415d802a05741a880af02fa071427d417d88f647b20aec0af002a34b41a8858f038a45b40ae834b0b360e3c0e181bf0b120f542c080cd02fa4894156835b24820e1200ac393002907d624b92d682c7148c2909176821b15f49d84015802a01661c791f6802b485c00a8059038e43841c782f902c607e4086863f0f760fcc28f83f9056a0fdc920818d0002146a086c015021a058e1c781630c8249420b1c60f015e0054179805902c60d442cd862d0afa4ec430384b90a7d058e1c7860f0ee2174c928410d8ad636d202cc01505e605741a880af0c1e3d7c8a8874d02c613ec8b685eb00b207f40fa85650ad60bd423f40598bd600540b182f905e605741a8834b015e183c2cd805903e207dc912857b05e901661e391ad071e1b449cc89771a7a27d4203810d108a0d6c76d8059045e41220b1c2f902ba058c231447f8b8e1762231c0af08f60be417983510696166c3168c5f093e0c4c97e410d9d9a145c744920d1236044c5ad405983123b6c2318059029204344d544638a2e48344d542f5a0261bb40154293902e362c0a4810d9f964cbc7e240158c1e043400a92310b624e743fe92b722b200440d8d16f1e2500560868015052606c2169ce79044e39ea149c0af05263fac18042938b5613ac96b828d8ae217ec3f941b1821a0d2c05785930b5606c42b88215224a1762086c01506a2183c086878d252e093e2c0859a821b043495b8015051a0c046c085ff02ba0d44057859b071e071c0e091870b0216241ea824e851b0bd408692b7002a05741a880af0b360a4c1c781c7038220040ac921104aa10140088db50b920f54066858905590876660821c849f095415680cc843b137c542410d802a0d2c057860f0a06141c2f6810d1bb21e32086c015015e0d449ea859a802b0d440868015273a13ec8b685eb246106c6301854d2576403c180403d8192466a00ac10d002a0c042ff9216802b0054027803d0252009c1e6403d802a04341c7915126e620fa00ac351002a13ec8b685eb242e043200ac2f5021a05741a580af0f4604941c78f5f22a2285410e925f107e) (q (ReplayFast.packedGroup 6 0x2a6c180c1eb0c6a147416583cf16e909360ec8a9b0c6a19545ba8edd02b24e0c126830117310b660e2865105ba0b649fe8377139623c42d7815914b623f49a5816d141d0dde16e837705b30b6432882e90bba27a447889f7144a045c8ef88651e921d422eec5dd1286312463881170a8a1d922eec1eb05c6147c64c85451e4e1d9228fc2e3076a15843a886df0f0d0b6632882e905ba076450e81c503b20b641bbc60d24520dda28ec65517c90c06705915127e50ba618082e905b9135628c8644860318d485381c50601134691285b725d10c063288af5122e076459789a505ba1474582830106ef16bc1608edd02b2296c7bd88fd06ee147a180cb2f122e14749fe8b0485d30564174880106010fbe1d783ee85d316bc9fb42dd8df64c7438186510bba1c7c6d782dd14fa178c3bf865518ce13443a886df05d20bc42ef810f0c6e1eac26a8c5489a3370c63842dd8ca21c0c38f86fb263a17742688fdf0caa0b749878be521be33a216ec71f0e061bec3288daf09a23f7c32a93c912ca021416e87510d961b7c3f592930e810b7616e937489a3071437d931d0e0619442ee871f1b5e1c942f1877f09a21d4436f82e905e2177c08786370f561aea268cdc30ac2156c1d685db0a0e134431b47259b5e24043cd87510dbe4fd238fc6fb263a18d485381c50df64c743818651134a40c457a8a3f0e3e1cf43a886cb04ce09043e88ad30486086a2eec5dd1b5e1c9462487a30ea21b7c08a82f08f47450c2b047258bba1c947ef8ca7076a04546ea4725838a17743928c4912861cce27086268e4b36bc39987870db61ad42b08725076a27da3c3cf2705e11c9639288328e672a1c48083b5022e371a2eec9a5160a28fc57a83b510661d3c37b84e1076a17742f0470383b218d491681c50e050b6664893e105b11c0e0ec86fb0ca24ddc4b48aa9263a2cbc50e81e702223df40c946fb802a1bec9e581d90df62a6c328865516522e649c18ce88df7005437d81d90ca2263450e89bd134a18642f1877f0c6e13a44ee46fb802a1ccc32886fb0e06071481881d90f464f5430986bb0c6e1dfc2f1878715e91e8e4808a4f14fa28fc3e286db0d6a1e6e2b083b114dd1e1e3a485e30e7b0b7457347038ca2076431a8353038a1c0a399c1c5002a19440ec863506a604ac38190311e4e3e6a392c3b50762303a38fc917010a2bd2381cb2f155225a49bb811103ce3e6c9bf8f4c8df718d40ec859a8ddb076454d46d385ae393c1b446bd81aa2f42268c6511976134461e46bb89aa46c2352c47925e9123e2478e0d0b211a6630085fb1e3d15463e88e0b1b561542341c47b077a4aac1e283bd244d199622280648bdb18fc16b83811df205bc2fa87fa82df0b5c1c087d10d0a05ba2a8d029065107660ec83ab8c1616ac33241d983b203ac03792850cee1fca16cc1150bd9078e16c81e283bf18bc327868504aa094c0f081df01964e1c25d92dc83b315441d585b30502182c32285fb03b119d616c821e8cbf11ec6b991f10ce90eae00a83ab0b56182c32f8664875716ac7fa83aa8cfb1eac739847b09d619d693c92ab024d199e1c0916e83b334540ec46658ae217ec322465f808a31ec3f9462d82da23c2132c26504cd189e08b85ed8fd2409c31b40e781ce0a022c7c33f156d16361a493de8b1702141fb86448b0f18d41a986e30b0b14d43f9457ba58244aa2b2c34710250a5614a8e468aa318d407940a38146213c72d452389d21384607452189ba383228ed21309c2176c2f0426584660992281c65106830d241a089bc89cf194c50844bd8baa3d8a24eccaf199633cc3cd8c6888ff23bc4f380851315107e6348ccb07ea33ca200d3071b850db6168836d27424aa21cfc3f522d10e16311820d25e2372a1b1c2211d3a4df2197c54525de4a320a9c15305f607c476743119ebe088a185c20d026e482a184c62314c103be07783088607021420f42f39a6a089216aca85188e02144a742b58eda0e7c2aa402b8056214c07d84c0826741b40238133013a10ac05f903485573b447cb424b813a0384125416f82de0da2151c3af076624fa128c023079a4aca125c84f21d10896933882d042f031c12893a083fb30ec5ff83f5184505f624b817c83f3032c11241b99b420524733417d8496262207ccf2b01f24c220aec477192d03e605080bb234103be0778c8f075e0ecc63440ef87620ecc6234035806a3252059c94d199902be88b86510ebd02a63298ce2806b194c64340158dc602a401a8015263e02bc05982c1080102be01a825b0152461c98e867b1b7602bc0548631006a4c7c08c82cf0cf64c7400a860f005a3d3c25d832e815300d40e280a881670664a0e40a9806a02a42ff801505fa066423f40a9a30e00d412d87f7002a0e5401a817f249e07f491c8597015202cc18140a9802a0e547fe8035038602bc0bf924f001e11c48bf85971b5a06fc1c582a70f6e05f40cc80a905f602ce9cc83d88153043c1e384c305ee456c0fc80a90ca602cc07789f70fde2872059cf6d18e102a607c80b30152057441b81e9037107f600a80350fee06fc0be81c3072a3ff4927838b06b61edc00782a703fa45ac27d844c83fb005401a81bf02fa183c091819922da13ec90b8771078e061c0c48d9122b60c2c5b28e751e0507e69dd80ef17f907de03089e0837306e477487ef1706) (ReplayFast.packedGroup 6 0x53e329899b13f6284c4e28a050a860b2c28888168297499451c411f9fb60fac3934119a6de26040f48a32805b0b3c016814b05fe1b44771402d859e248c8c8811f023200b4866414b9a6a04f609e91471bc6433209ec32d06560aa4842412d939628845078a03134a0c1c4ee40f9802a0cd42cb813d0aae08048c784c30c121b8c07c8687029e05dc2898e25096e04b41c882bd10b904b619a839510ca0e1c10f801b029604b411c4177a06207a411481eb1472086c5168a2f0aee1ec43aa414f866a03e434386e30aae080446c851324720f1c4f18eb90ac21d3c37b8177029e3f8a0bbd18f0dc63ae4289868723b6130c3158609096612bc84081e120be05dc1c890790c96420a0bbc305072a419c1918177209d03e68c786e3066a165c0df91db0aae0804315860909ea20dc47f85132472296c3df85d50d320e544328387043e19d400d9197092603e241bc4f50dc60cd42cb85570402182446c851314b61efc2ea83950c9e052c47e91bf106d23f63d1898312f20cd42cb941d0f4648e44bf89870e6625ea46cc55711f9118e23189f6829705540a58e908ceb18ac3048025043e37ca09ec3350cea04f242ec62b0c124e4c194482d8a26191233ac62b1ebe45441c8805f065a0ca42cb8674827b155c10086e322a2165c09e8865105a00a41ec413d866a3d7c8a88597231e240427a885d23e6347c00d821f027921762ab918f0986240446c91db1ebe094c37182010c12399c003885d0f1a0f1c4f19067198a3d4242ec12b10ba244e0018ed104c23ec2480c3350b2e454434383dc84733e6411c8e7891b323644bc48ff8aae1ebc329903091fb1ebc329936a827b0e2409e832891d3419c11c8eb8918f194c3d74237846608dc73e486590ca3ac47598eae914b194c4d24865846608a411b8ec290bb23cc429c1551ccd211693c8c1e906f39e40a78f7e905b3d7c10f4821822223fa40bc4790c41204e8dd863102dd1fde85381151ef11f9616d929a8f87194c79347bf9e7645c4737421985ae0e0410c8e0a8f77194c47440b5a4f202d21d4c3a908091ede13e828103a6199a3d1ce67029e36823cfc4f1231d1da60e2867c8c0318043028baa8e830ecc57446918e921692172c4770d22383417287270d6a1572399c3b1161e1f1a108c1ed042110ce32e8e6308651b0e0548cfc860f0b2c183468f8a224ae2346c5b504ea1c92309c4831e49178607484348b1f00546fb4579819a353c9934565870249d2296c84f09c3026c0e44251802e0942268cc1127c90dde00a83018b1a0c0206dc0db01ae3bba180c04306ee0c0404d84d10722478c3cf91d7221a34940e988ab1a0d13461808635099b0d4c1484341890e2ce2048c0e901210c061a0804302fe18d432893c90602429a243c02920790dde02186350aae0ddc306824d06260084160922918c6070c0e2924f001e11c49124377868219441bb874086830714021431384020932021c6510682010a124c6c304910c1e2a184cc808700543288043060e0c4c32a93cd27062862189c6510e820c1e18984870c1a010c3288635060e16d432289a10a5a13841648619079e079430685b50c8a151416084d1252e3b7436d868f0b6e090481c83ad1149138630685b50c8a1eec4d08b47124e13845c7452d8f7618d448b8ad3163e13860b683531b490c1e270848700861944189925f060e293c86f8b4689c30c4c24380430ca228fc2d6925f08d62b4c12189a5206244e49118400890f121c27080430ca22ddc9c189f6890f13840218651090e14b449344878ca2121c3b444e18ca22c143288f4509c2163c58f4487859218642a293310c4e1b6c36a86b5090e1a32296d38311e1113e3d78400860f0b249c193031319010e3288313060e16d4227896f24be18345f78645008605b466a444f8436194464c873312dd0c1e93e85e1062611ac10d925f060e16b4328856522f215e40e38e2d089e14b48bb85d9174e2ac42e282c903da224c67d4565898613ac30985650c6e1dfc2f18a5f26722a3a2f0c21b0ca217844808733150d178632885e30efe17843b486190a4618da3b4c73316ed17862f1877f124e18644a886368b1f2c1431b877f0e463c9c78245659202245c497861303da4162268c5b5058211ac26843138aae0c4a290c3b30a410c4e00a83130b1e1594189872503ca17841648651079e31c22f0c65116d11596189865115e90c4e32885650625147e0268769024d0c4e32885e10e4a147c10082c10b5e296c2fe83130e52127a103c76d040d147e39281e50a3e2ddc4fb938319311786328872503ca08042f0821b1b861ad43c2872505823d142d7863714b6130c2fe8313093117867a28b050bc22b9c26e8b04891b0ed4246479b83d2099a2c7c58f068a0cec4d547879ea60d149e5475f876232323a0c65516511c96392824d263a37da39ec4eb1e45163e2c789928e4b140c126471f893647c49a68498870b150c1c24703866e4fea2a9c0272781078e2a981e28df7128c5d446f1852e2c92376c3992751177e16093e28bbb062c2e0451d9e4e35d21bcc6cd0de20de2174c6511e4d0b7626e862685b30b2416589a6849b0ba40ec865105b2093416e8a9b261e0c049e442dd85b2194417482dd06ef4f243af81eb0c6a3de45ba83b5022a46f216ec2d90dd9093616c865105d20b740ec93c9049a)))) (q (q (ReplayFast.packedGroup 6 0x17142e18017049a00841008341090e1e5c8ab808f117504260bf825280f301e42ab8109121e355c23680690bae198400893670136109c63d849f02460802084c0791aae155c1bb81e3107e45640849131040620ea218c15325c5078e3068e6d22b2005c2d68011021210c48e4803103c614d41a5820080f3155c257837722b216b49358079221217f430681090ffa077c24481e280f301e403f8430895f11ec30285fd0c1a4632254cc590a22313a247ceed1de613f475540b381661b1c65844899b6a080221cc01504010fee0f687e687d70fac3238e2e87d710e4207873081671b1c05943c382ae22340a88f8086934b8424d43478b5e0c1a194cdc11e52055c0a68e9a84f34d0c14d8278861726cc09b89fa860f00c4073806c842f085c0c1926685d302f43de42e58c721d9a149c293169227344988bf317f60c2c5fa421187ba0f6c05f935e83e321141ed40f99c06076202dc5f70c01005e02d80f900fe004405c8079002e01a49b340f983e203e419a860b0e96248a0f8c05b04220b941a481f085cb1f041a387da8423166407cc01501f2016c40e83430f9d00b6167862b005a464408e8ee31245016e00a821100b60cd415ec291038e07042bc84691b3e4892154cdab228e0d9a132c2e9160508e61c8823283e716cc2a781f30ae108ce9ec939e843318c43f2405b9bee016a0b7d2cf075e15ea02dc05b047203cc10c405b80b6164c10c405b80b608443b4812b04722c0c10c81c70b56182c036934680cf0b6c309405b843208e4108806702562c0c11981c1038e09944bb800302de300c27b806d00b63edc0a082611a3a3e7a132c5ab08d6197471640678422086430581c70b5601b4132897702de3c34033416f8b56182c332864480cf08643058239042207042d581c700da09944bb82a9066a08cc0339085065236ac90e87a280cf08440e381c1066a019c234853d019a126c9a88b2a80cf084410c826512ee071c03685ab066a05bc11c85d900ce0cd411982bd1a3a15b479d83fb093d0af6429821e855308cc477858b13cd09960e3846b077e493493f80e28473166410cc21101f20cd411c880b043108e611c80f90b2e086211cc0f905520864108820101f20cd4304862b029e08e413286410baa07140e083950f7e1b8c4bb864f0f45099610881c504221e7c07c88030256182413242a98b3608440e282110f3e03e4401812b0c1216b4132c6e3268d08e64c28343146d08de315881e846708cc4c542198432286a09ec13d13b508463c38211214e0d0c1088f1a84670d0c51e421986862cb2108c0f90b32086410883430ca62cba10fc237047108665908343142108462738a1c82970eec1e18f9081f3005407c858f02961f6c0f8c343104907868618560832745ec0c941bf92da045c64b41779926045c4b5415587021544317902a8297055407c8557066a05dc0aa814b066a06fc409858f01f2268c51e81e90aae0804568821b20fa44e411681c502562c0c7cb86811f2906fe0aa83350bda071407c858f029624540aa8a3d1346086c83e85450f961d1c3a886b30d96169c13283f10102021457985ad08d6491c716415581f2429c0a5c15501f2155c19a814b02ef0a440e081c7070e033423492250b86166a0a5c155068603e42c7833502960714477414b9316204c0a5415581f2163c1a18f1a8297288c10889c8827b0d0c57240f981f20314011859707b103e619a862b01f218f4278880b0c12155c2cb802d02ee04f40a581550b5e0714371864502564ef41fc415582aa130c40785af038a1b8c322812b107a0fe20a5c3351016155c315863d09e2165c01684c302aa052c0df83b306862b6a0dfc55709121c9c35a88330d3e431c54a414b82960d0c5168ae115ce2b646e5861b0a221d1c3a7872d0dee4efc254415383d607a4516414b8766122439387210d6a1cb4419814b0aba150c1a18a38829740dc0f5814b1bda28c209ec3350aae18ac07c880b0c7a13c42cb802d02ee130c3048153029e04f42d782c1038a07040e386e30a7219148ea85791fea1c5a09ec343145e2bdc57f8b051b9622bc6f6402d859e00b48c8813d03e2248a0bbc33501f2165c0bb862b0c7a13c4304814f037e16bc16081c50382071c37185390c8a04ac2bc934b07f23fd43878590837f165c26181e1038a06fa0f0d2e313a626444df82cb241106fe1d9848f0e4e1ad4456899f1166261a0bbc3350c5618f427884c3101627b44ca89eb13e6053c23c854313820b2c310851113ed055623b847506862c1a0a9c34315f103e600a80f8825b194c4fb40f981f204b419a862b0c7a165c261855705820a443718153037e0f1c0aa834315f62b741d9806103c105562ab83c705820d0c0bb8ad715c22b542a183b51fba05540f0c3351dc208cc11688e91fde3b1a0dfc389070e0b042d7939b244a14b43db41778ca62c1459a83b3115a1d3c37b8e0d163d054e19a863d0b2e130c0a989d5133627bc5098a190766150c30d82e51409054e4528f71066a18f42cb84c30ca627dc51083b323d222b20a7c63f043104b607c8335025a0b3c8c8815300520b3c31586870b2e04f2096c0f9066a18ac2cb863d09861a1c2b286e3029e04b40bb8343165105de292834315ce2cd45898b090e66195c51d8af4825b04b450c414f866a1a1c29285af029e0d0c584865714b5) (ReplayFast.packedGroup 6 0x18c29c852680c74284031815a81bb03947628093896212fc0ad406382ae2efc7d282d7179900ce01980e51d8a018c85080bb02b6055c7d284bf2109018e01980bf017614e4295403381da427c05f8ddb1bba428c01985332142018c1ee93ef2291018e25a84ad1a45017e206841508a20e7484d403381da427c851843b00be00cc84e83a3036a3d6406e80e11d8a4244145828500c64294846871d08a219c404984251662426c08d8454836b428c076909f087606d433f86ad00c506d6851805f05be00cc84e80ed213e10ec1c183a3021a0a2c03190a50e3a1144338840d1d3e0ac40b8403381da427c21d826f0e3a1c6c33886ff2542492c1c180ed213e0a2414582852132429484680331eb20a54717877509fa062c0da90328067037476290a5021a03b484f8215213600cc207845507323c3c1db8235080109be08680ed213e033c22f8411081e3d6484d80e121220a2c1dc405f80be0dfa031c10d01da427c067846480bf03b484f90a308760434067807100be3fa402a81a70e0a1c6422f840d0822456c84e405f81da427c851843b021a033c05f80bd0172039402f8ec52122014c017826f213a0e8c180875b20660cc403188590ce61054356909b21ea0ee610a90a486633b1405c811b0206376c6ee8bbf036618c425b84bb21422ce40ab8fa486030434076909f019e1c6422f90f5082a429414ac215213509be762802f00a6424403880ed213e10ec08680cf017a104435e845f10b2096412e8719023642343ad80131b0a40cc1b29098821b03b484f810d21420f9c16f410d81da02fc086858101ca09ba086c0bf1bb6377414a8301213614a41cd8d190ae6043425b8fe906620e0e075909086630cc41bfc0df1eb10cc6076909f214a0a2c8518055087a033c05f807110921bc434d90990b7e2a74205842e860303b484f83e305bf0394762429581da427c05f88770962426c1eb83e3003a44c4762427f808a426a13ecb31211909be762909f07c614a484d42498fc64a4a0cdc01706020b7a0bbc7b7072905d60cd824102e901ae4718111132901967c88330806f091c006c00d006e15b41379159173500de31f800d1ef6096c2ff85fb0be617f420685b304b20dfc1dd8b8b2696144c28c805700ca0a041fb8677006e108496187f50ba219640d1829480cb109c13591631c661962006c5fb1f9a096c2d9806b04fe22c4104800d00c901ae2d9856d02ee15b412d840d04b209cc13e91c70cb6448c008859f2696146c2de86570b9a35141cc843f00d61464386859d049109f62d9856d22b210aa0bbc3f304f902a694186448147232405184b917d60b042d784cd015248949c48ce321d211a41c140a999fa02a425c8beb077209042c58cf908ae028c2d782c10b9a16dc2bd854f166618fc52d853f192605dc2618ccf1e0a1c9c36792e9222633bc1238c6c8773162c67c80bf0b6e028c25c8beb0a9e2ccc2bd83b9174216bc16082c90c7e3b749cf81e524be05dc17786db25d2091c677458ba24e1336051854f077213322a7c0a30b5e183c25c87fd17d512e625c8ccf07722e842a780a30b36287c19b8cfd06e625ac2d9860b02da49540f2864502b200c49a5454f81e6166a051c6c30af60ee45d0801516660b240518cef18ca33e42c581770a9d162e67c8015014633bc55683b917422ccc1648473196a179c66744738f5611cc28340a3999e182c00a8b330af625ac1dc8ba102220ce405185b10ffa46545f540a38af625ac1dc8ba1002a2ccc0888ccf155a31b4042917d02da2fac31f85ab14b604ac05180028af7071436143b98d8607141dc8beb002a2ccc4b5801702224a9436e86a9031e05b46674579a63e0d2c6d5938a8aef044489d82f0877318fc1dc45659ab2191225cc0151665129e00b89a5067226f21bfc60b0ae2190430342ab855624140898ad685574ef408889328423134c25341cf892e4a1a0c4c21116c20f6c9b18027028606220dcc1b912260aaa05bc01b1051003e9ae800f26b62e5c51e400f94364d6c553400b803a008c014863f01d212e428c9159002216f433b91b5249e45bc00a851b1e26073c24391a5001e096428d865906fe15b42cc86c50b3e03cc05b800b0bbd12e65d8902c81d318fc0188069017e03a48d984b88abb164c4274551802e0d0c19c89a8837b06f4465454fa3460bba296c4790a2224aa156c47b09da18a4948849b077a0ab2249c493002a2b62257c21305210c3e1b9830e8927307424984af0b323052273c77f03ca2012257c4af03d62742257c4af0a5a2ebc273922b182d14b62738c1d182e150c60c85b913a207ac2ad84010e8e090435885490fa22d32257c4af13a1139e60e86510b2e306a257c017066e2d32249c651183512262698806857f1a8488f853e84a71aec2838522844f2b9c9498bbc842700541a94203986e30fc2dc8c3a83c70a1c1138df4839b07346d882270425046e432885e811f0ddc3178079811e0ddc98f807906ee005c2ab811b049a014424383ca8237046c2d7808f1bf5046e03c8377002e155c189408f83c612541bb855700f2046c09081230c1a023c10141e3824601e41bb80170aae078c24c85fd049a2c0410041e380f20ddc2ab81e3040704840918017049a0804243820503a616bc91282bf223a47943b941e38c1a0ddc090811b0926048c03c8557011f)) (q (ReplayFast.packedGroup 6 0x48a0b9c0eb23fe07140e3801521c21fcc22293aa81d7166407541719daa42cc11a905a82b715342b840eb82b60e4c00a80dd0756056c075806f0b09056e0ad85ab071e05c43f985fb002215c494284251fea344a0b8c60b0b5611ac23480a882b703f40e3806d0b09030e06180c50b8d05161df859a8283011c0248d8080c7018c4de41298c1629a2091c46b0b5a15b42c98aef0092092a086d359131e25d40f689b4821340dc50e8aa903ce2cba083c00f1b7904066ac8c8b1b9903fe192831881fb005406e40f5a66e4b840bd40f18ca6005c5648343094d038658193d281bb005c2c68ac7002e16344d18339137503565148ab722be440a068c11302222ae2067c017261626a2060cabb1592144455e40bb841a0012049cfa11f5e08ac745408b813605d492d40638ca626ca02dcf7900c6022457d82cf069a0bec0f2805a811302249758c84811327bc0f58063002e3de40a78bcb05960f3c64440659b56046a031c9ef16de018c57d83370592019464392eb113a3212031cb6f13de01941738f7906a20d8c031407fa3fe0c1a02dc05b00cb165c7bc405b80ca005c7bc834f0dc614d402d938d14fd019664389ef1ef22dbc74e862305ce47fc19e800506a22bec1648c0500c208ec5f086b7227a1b849f38ecc80c70cf4002405f835e4dea02dcf7925d627bc12c801515f6016c5b78017029e165c5e58c8721ce1f8c919405ba5d632144f7801515f607a490386db0d6a165c2d28c8680ab087c7cd8fb5046a39fa019c36522dd00be29d8448801304ac093810109310016002909f1bb637743b84005800a00c40028ddb1bba00241078fa480133b14004909b0292055c7f490a1035a12dc0d9903307c619743c58493213a114c85184fd184a14341f54009800a376c6ee80091f4a05240ab8fe900b64282004c759100100166ed8ddd00be426c0028fe90012030406481af005e3b140ad81491f4a013c24b839b1a3226248a783d9095a152c39a8d4b039d00be02f827e8013001402f909b006600240ad806f1d8900266ed805f2136018c0028fe9008a3b140a48fa5092e013c6ee8009038a1914094878f0ade09d4368400980c600147f48ddb0066017c84d80451d8a05247d28391213201547ac80d51bba07240c581950c8a40cc07a8877214610ec522908d053209b4084400580124b6c7d28f59036640cc0c681ad028203c402f909b167e19748518005213900260d68033001204fc8cd80191f4a12dc850815700d23b12004c05f213600247d2803300de3b140ab84b72141002610c81ad00c6017c84d8f590066013c037839b00ca01ec03e807f2066423484e80090316049c1c882cf0e890026762802f00120ee2032c04f07220192031c05f21360e6c031803300be426c0378ec5012642840ab8fa502b64b6c50a863101f60f9c7ac80d5009e062c7ac8ec5005e376c6ee808b13120f2c0918495081a022433c86711d3e046c01083408127017c84d8ddb1bba024c7f4805b835a0e6c06e84b707b6051402d91488127018c019805f213601bc76281491f4a0654819819f092e3d647628053212201c410a83a1214a412c08d8960811742447ac856d0ad2412c08d82812595018e019805f213601bc76280632142056c0ab8fa501f6013c00a812680c700cc02f909b00de376c6ee8063023615b400a8a530401018e0198169214610ec02f909b00de3b1402990911eb203540388215214a0a2c0318531011613fc0c281cb04b2412c2068f008117068c0d3903302e63fa2031c1c9033a392a02fc03300be0f8c0368ec480bf3d6420a83ad08b2018c045805f0722024a02fc05f082a035405d818b274e1dd205dc3912132017c7628053082a0354230871900be03540388ddb1bba172c85282970e0a06940d08fe9205240ca049d09900f601f403f92ad2066423421683571095022e0318ec51eb2424404986ff00c63b148488f59012610541d68459011601fc21688668127105433c871d02e237e4788825904ba412c13e90a481174244762841500720eb40388ddb1bba19c474f811b01163e9402680bb019e285496d8631012612ec25b81d700560bd442d40cf80a6376c6ee8fe902b6033c80390a51c660c841cb8481074e4ec425a83b705ee155c1a040cf834e04d485184b1092502ee7d28053004e03ec07e8fe92066067c8038e332149022e6ed8ddd02ae05248508fe901ba12dc79d8027020e45241ed4063806601b202fc43d0876429414f90a28067017c7d280e51d8a00cc0a481571fd20374850405f817602f405f8d1f1eb20394762802f00c6428c01985f90c0a0434076909f0172376c6ee80ff103240cc0d180e100be075417b8b39072e08140ff85570ada096484d841514ea1a741db405f817602f405f8d1f1eb201c40728ec5005e03ac84880ed213e018c851843b021a033c08d904b1d3e0344130866f0516492c85290c90116017c84e40e181d6424405d80bd017e347c7ac80e51d8a0434076909f009a013c08d904b21363a7c13091a714e9037608284b71e75018e06e80330c0617e405d8ddb1bba03947628063213639bc7f4815b029214e49638fa480c7018c81980bb017a02fc68f8f5901da427c20a807101ca3b1402980b91b36424406e80330c0617e40868ddb1bba39bc7f4815b033e401c0bc90a480c7039476280dd0066) (q (ReplayFast.packedGroup 6 0xc068c9918f064e0cb41808317023e18f408785f72326463c1988005041a238c562865312410cc618b811f0c7a17e408782fd0bee0cc456287bb0176047a198c909066e238a180c317023e18f42fc810f05fa17dc8c98dad231e071424d805b0a1a0c9c180833901762652180c005041a50242678300865b0c5c08f863d0bf2043c17e85f7093627dc1928b04862f045418b4325a326463c1964317862e047c31e85f9021e0bf46d68b13064a04bc4d284750b322b9c5978ae3280e4812192c3170c7a17e408782fd090a07147934317823e18f418b8325022a0cc4265813701760cf478a900a8663071431e85f9021e0bf408988da865b083419b832b800a0c9e58d829b07290c9608a8317038a18f42fc810f05fa36b4089890a862f18f42fc810f05fa045417f4301a38643ba08fc63d0bf2043c17e8611232636b48c7859906022aec561898f156a2b04187811f15710c3e31e85f709350c06087863d0bee126c31e85f3247216648c7811516e22d2c8c98b731b5a2dac5ad873300b60714180891c823f131c1d9811e860f071417f43018c7a17e408782fd231e034217fc653025d0bee42283d685ef03ac2cd42f583ce2a2a177c6510d75039605a813280df00c4072806f08690bb647d8f85212504e616983c3027205348f342d39f460b4c11a822f1f2904e61e1813881770cf405d42e7a3fe48646b742a3854623d44a4891d070a252a16fc06114090b3e02292191af90afe2d782008563370c10d42a985921d5a004c3bf01c63ecc0268008853f194c0bb429d8a861c0c0f587f8801300242504299802e0d3c29a42979d063f1c1f38fc8852b102438b428589ca137c02d427f80d6044c08a88da84fb13c42fe8499158a0afc0228801275500b61a6802c84f33a7413c4175820a05d2017c0ed005d082e10588ce84eb13941f7426f84b61c2a107c0511801063e088818e828727747e181c502850746167832b065a0744107836a84db002c94741439dea00544c8814304da273c9e884ef092615448c588751352053c4df426d8286277477a84f11f85050e7b889d51dea463c4d48015132223843e286d524a61b6c35a80eb0b2e03dc4ec8543028610c42ad41439dea27740a186090b5e3b7412083590ffa26fa0a1c1431dea09b41a789a884db09f400a899103ca050c19a91c10db61ad413680f6828727740a1827504dd050e77a89dd139e050c11b8fc282873bd44e786870926005413e88e1132226a47568339022204dc39481431f0d09f62cc8ef484eb238400a8991022e3bd40f280170c560bc431e86dd09861bdc78289d284df005477a89a904de0dc4148876e84df00544c888e1022e079416482ef0daa1b8477a85511be2124c4058fc284db3bd42cb9268827b0b8c1368345027909b600b89a905c60cec09ec599027903de032801716a2005456f833713ad01960328bb504da299c00a8adf01ee053c5a8935500ca2ed431f80f70c1230d4137826d14ce005456f86dd0ca6309c3c68bf90d52301c9cb81c5126909be1368065176a005492f8f7304de2d443cf8313186509be0328bb51ee630c492f8bf9002a09b45338c35060a4da461981c5126a25dc2cb8085185e275c10085b9041a48047ab93351e8d09b60328bb526d248bc61942638e7211dc26d92be80cb019400a8ade80cb30d403281c526e1019607b806525261b543708935059630d41319371231e130c1a7879f1016301c3e9849284c703dc61a8b5113ae0c3c2cb8c2e80cb24d4171806514ce48044eb4065986a01945a8837303ca3b7412087770dd21b643e2406583ca0d3c4eb859703ce299c16081591dba00c40324243869e1a1a11fc2dd00b508ee7b3812f8b2e04bc4cd823f0476463c125824304bb47fc1a3424b9d3a441c76e4243825e165c4cd823f0476463c5918abf041a18242d784d4847f005c19e8abe847704bc371863b0c1216bc703412f825e2c8c7a98597164d04be7a98b27025e1664590412f8aae086c7a98b27146a2ca42dc812f157e476c11d8176825f086c51a899b1b9604bc2a4423b8486113a0d0c3810522204a01dc1ed0a8a0b2c12192931fe2107436d86d500760a7436792530fd6098c2d185a70eee034c0c68413052e11040d09234843f0b2c0f692930db61b5436792530f4a1924720420f85a218fc30782a906460c9c4629274840b00c403680450bc107560f585610fc60bb20e5cfbb0c763f3a0bbcf8b0b323e2c0e5801517662b345ee81d5002e27142cb81eb17be01840bb87490bc623048638a57022a0eb4102805a82ef2f740ea8acd138a07ac00b86b9047e0abc5ee81d5159a27140f5834f002e05dc1008dbf247105de2d6829102ee0e2406f84e0840b043c887849e8397271400a8acd03962d045d98bdd03fe2f020e5c1cb17c62ecc5ee8bc10762005456689c503d615843a786e5231e130c92b41ff876207ac6db870283af0d3431582cf002e183c02285350f06352417f41d583aa005456641d5938a0ddc5f1859717be2d0466d83371139073e0f58690839719445f241b58c7614d20d3d33714b1068e96f92d2833f04444b141859ad607620bdc01706ed05e689683768247005c5118123043505d618b814282e701349ab416f96d2293c5d38b8516b22e3c5bb83f502dd048e19b8ba481d716ac30580eb0b3205cc32280f3001a) (ReplayFast.packedGroup 6 0x130423d83a107260b4a125c483098204147f38ea883ab02dc027802a82df00243148023006a0d4430481d5008a14641cd824b02de4db2125c035008a463c73d8fad02a23e041c989f505a615b475441d5801218a4011803506a2463c0ea806d80da44c405f93ae83ab1c440ea8a0b07b24484064824b0256466c99d424b9f4e39ec7d68fab1f523ebc0a885331f020fac5df84fd1f25075601392791cf63eb40a889f51f0101561ed8b6110ad002624981d5004600d41a8918f00c2002402a820d0dc6463c0fc8ecd029a4c3474940559576044448f400989260754011803506a2463c00486e300aa08f693c83da80ab018474484e516f608341888e7a80131b8c0ea803506a2463c02a8abb041a124c030838f001239ec7409107062a2c4c1b38aca801300d42498061231e07541a88abb041a0e3c0118335001228c475b80eb1615002601a83510256463c004938d0bfa004428c8499166e0e4c661400987be00241364055892601840ea8023006a0d4419a918f00aa247c10682c917c207940f581e712aa23e42d9807f047a04ac7d9827d14b508f674483f909be296c4a240558dc6124c03081d5004600d41a88335231e01540958e8909be2dac311820d071e0aa473d9107062a31f41b38373178d01560ea8035066a463c02a823d1486079c17880eb0db6487c5be423d804600d41a88335231e2e0412582f10db61ad46e18b7d001208f2125d18f03ca07ac5be8fb3047b09f41ef4055a31e00d4249806103aa0cd410682c90f8a0e3c5f086db03ca0dd411e82af00aa4e342fe86410bf609b40088499050235ac59b40558592124c030820d17c203ac02a41d5806a0cd41a88023231e2dfc249806103e20752105c045243212820eacb0d12ae1f1436e86690222124c63c84df02c9008e01a8351231e008c2cb81d5161a2dfc0318c51092616640ff8cac83ab008c031918f006a07141c685992636165c005835103120f6410080cb0446069c44b82851852136c60441a7872600d2050c63f014104e609c889680cb0bf42f281d480ab07ac17a402380aa15cc01a8351066a463c03180230b324c6c00586e307b206240e280cb019208040bf8223071609b43b585d5034e01940a985a50ea21b7c92c8b3c834f0a1444b41899c66282c912400b8c5200d41a8918f0c12002c1d282e101434e343f04023806a062400e9131231e15cc01482210046124c031835107ba361c5b09363038a02fc9919225030e166463b80a104020834105851716b906262b983da812700d48c7838f04d9018e91c8059006901562b9803506a2463c04981c5025e015491c806301d208342728ab482df03ec8228d4a80ab00d41a8857300aa024c2cc931b038a3e3437180e90726225c9c6820081d31b8c2f540bb9d5a3322049d18f00d70884111802901960f62031c519007e03a202ac03506a2463c55d820d0ae60cd4304859909262c2c0308eb7146216bc125825d09a900d68c78dad232601ac0318015006a2aec4cb8327017500d600a8063232636b48c78035131e05bc0a14035802a1664031806b006a18f42f99193231e024c11d81c5271a069c100805501762ad49ac848880ab088405b80548127194c00a8063232636b48c78ae702de2b2202ac2211d3a088c14d801b017a01a402a4063861e18f42fb8dad0312018c24c8c7680c70624049806303d6166418782e3006a18f42f985f7038a12649c681a7025608047cd8f9d1cf20f942a841898126018c0f58599061e0b8c01a863d0be617dc8c98dad0312071424c938d025608047cf418983121544268418986860622031c30f006a18f42fb91931b5a463c0a1829703120ce40318dad232600d418781430c7a17dc14b81890672166417185f3231e071424c938d025608040868f9e852f137c269849913d506267de921926c63642049c599232636b48c780f7012626d44fe816f89a604dc0c440938b3203dc18782e3006a18f42f985f7232636b48c78317038a12649c681a70256080402a88890e220f6c9b181f9058a45e400e82972032024c04e82a31f960cdc254816e862f166407b91931b5a463c18b8b7d173e2e4428684d3068622248774317864a01aa187cdad23262d82180c7e3115907e61ed83dd005207e2035c59900d6464c180904680d70c048c9918f00d62e8c3298b9280d70c04035803523260c3c0f583070db61ad46e18ce100d60c3c0f58035060e1b6c35a8dc32326194c67d430f8602464c6784307866e4882180c63d0bee0c040e2806b05c617cc2cc92390e3d0c060d3806b05c607140958dad231e4c3422641a7838e01b2035c01523262b848c98301060e463c561806b15fe267c31e85f7158a36b48c786e3034d0c1e8c9801505fe2cd2180d1931b5a0c02035d1931b5a01ac180c015161901ae00a806a85fb0ed497b848c80d7463c8c98b35060e244456187910a222c6201ac06b0c7a17e408782fd23260c3c6109193006a18f42fc810f05fa01ac1838b34806b0c3c035863d0bf2043c17e91931842071408a8034823f194c652406b823e18f42fc810f05fa464c6d6918f062e01ac18789eb041a0cac19b8af680d70c5c31e85f9021e0bf4180818b061e0cb4035430f821e0c3a196c32d067a047a196c63d021e17dc24d830103160c5c08f863d0bf2043c17e9193231e0c9c002820d00d5))))) (q (q (q (ReplayFast.packedGroup 6 0x3a22048c009006a0d4411d84cf007e128c1c98b090c6501fe32b85eb094a116a035d21903ce4d6452c879480ab0024251915107ad014626984cf169d012618386db0daa1ad4370804900a2370c2678ce080a3133c66c404985920c22000c035231e062c01f838f072606640ca907b112e41ac7aa902f26860004830403f801201ac024803f0bfa4e3201fc03500aa48642f58051009201fc01f835107be1c7a03fca3b243217aa02ac0510012128c8c7834900a20124048803f006a00241a88055026e3e3c6ca81111476266403f818d1e723454250407f826e3f6494581ab025e042c5624055a31e00d4004805101220d444c7811100aa26d40248d77147626ac7c781351362096419a814307623f240228e89071e0e4c02e919506523edc14483790565015625180548093024402880350012128c1a8918f01260d2403f898f0222012402ac59500a901fe8c780350012128c01f80510122024c1a48351026e01fc7c781110726400c04e8f3923e6012c250409d9b2a021413089931fca1f54100407f826e128c4b9811100fd024e048803500120d440498137013a057c4b9409da31e00d41a8800909464cdc01f80b70e2a024c09b8fe5072646fc79c82612005024e01a8351231e263c087803f066a002493c8093021a0bc436d86b5136a370c4dc4093894616541ed4091807e239c048810f006a00fc1a888db231e237400484791ede14444784091806a00fc1a888db231e23741648009026e189402884a311ce11e49a784a11b2a0eb43b5856911d61564476407fa69e3e3a028c03506a200fc13f812b0012128c8c7807f00a2263c09b930d1f1d01468c7803506a20024251803f00fe0244095827f1aee0cd4028926d231623743da872b0dbe0bc4123810c80a3463c01a83510012128c01f807f012209fc09583351dbe21d439086e10126237446f8137059237c47c7837100a1024e004918f006a0d44251803f00fe024476f872b0dbe1aac13f812b066a1eb417889ab03ca4664001808502b225d2048c8e3281226b40af899480ff01ac004403f801200fc035c4d302850146450817506d100fe2cc803506a200fc004918f071e0e4c0e181c500a201fc0ac803100d501fe8ff806b8bd64e32028c4a3261a062c10080511fca404480182890ea63ce40cc8da30942278c80d4051894604dc1858653137900fe01f9238809308047c78f9f026e043201fc6410bd600fc022809100d100f608a83af09be379a004c009006a0d440058997231e26bc164833500c627fc049938d0fe625fc98189fc80170024024800b0b3200d41a88051231e00f46b9827f066a165c03589f3135a27c43d686db0d6a01fc72f897c80ff16d403f80a680d700d41a88051231e00f46b9827f0c12050c26f85ad1aee191201ec6290c1249e409580b708f612641e081dd059e343c01e857d007101462cc8051006a0d4419a918f263609fc2cb89ad13e2278c4f983010f59014601a8351090a0454095859902860f1c4f187d68017012401a8009066a463c005806300a201ac08a85990142071416c814313c60a146f3406ba31e01440e2805a80a34c6c2ca82ac8017002402880630b3200d40a184e5066a4c6c1e389e313be117435785970016282a028c0090092018c0288035022a12140a184e5066a463c4d582c90b32278c6f340518286139422e83af11521c9c35f83e8809300d400483510c12018c4c98049025e01442cc931b028603a44ca83c70ee21e4a028c4e5028501260e2803506a218a48c780490b2e00f2024c04900a235cc1cd85970b323a8c3888e9880a301242cb9124809300d40a183511afa265413f84df1f920ecc2cc899c8013165c0044039816e0f54093801f1a9640548ac923d0362455a011c3c7079a012c3364009804600d41a8918f001200e4087806b013a47fc02480511afa308415580bd041a092c0c340518ada01443cb820080930274087803506a20124063856d090e3a92063c03506a2027402b91ff00d6043c8c78d7d184202f410685190ed502f6068891d022a240a04ec0d30582043c3d480c700d600d405e8031112e034c1a8918f18420aac04e84df01a2247204ec031231e083428c80df13ea006404e82710ed5031e05e803100d6031a069c0bd006201ac087918f034e04e48f9801913e902f601a839302b201ac08780bd0dc604e2063c10f027102f68c789f5231e00d405e80c7004a0064013838f06d5031e4fa802504a902f6035803506a2463c05e89f5021e00648988897018e23cc0ab8e66818f120c24d40bd821e18a401a8351017a23cc7b1814d1b4102f623d8d7d1e861302035c10f006a0d448c7910704423a74111829b0036009405e80c72262027409f82790f5206e44794039a31e01ac01c409d813a082404f40a787f21daa02bc56b057d00e60048629004600d41a8918f007a01b401c403da4f204ac1ec912108f600f201cc0090c5200e425d918f13ea0fe43048025004e041430385990aa900e61fc8009004607540b78057006a0d448c78609071e0e4c19482d305da0a241178e891cee0c340d28039009209dc8f940398e223a14741800301a600e420980a7234a282c2168e8707c22d22053c259014e3cc42208e870b9a3a32125ca0b0b32121a0eac629006a0d448c786090a520e6c06280c908a607541fc824b027e) (ReplayFast.packedGroup 6 0x3cfa03bc07300ee1c0469488a6816f03ac45f40a7838a022604480a7002a02dc06080c7032e01dc03980d1220a358444c800109da223a068c0010c1201cc03b80710e721cec39f87090d821aac377818f1e8203441e880d501a613b43d3884d10d22bc4438845d0835035603b84790a12068c108882f029e211a068c0d5000221a406884ed09250356000860900ee01c406880d309da1e9c4268af110e2117420c83b10b2a221a069c88124862142068c00100ee128c0d184f501a2490c41540d194b6033e3718298818f0004039880d09da204440484790a1233b439c87090422165c1e840c180e601dc03a8d290e761b3c060821b1a62209c40d85a910f5030603b807304c634a205bc0010c12205401a80b7112213b44418197022a02f43fe8854817b35947a040b7806a20540398075016e220c43580bd10aa3d047f886e90dd6079436c86c10d9e4a9408780c11c06228c698889e818301dc038887308ba10640cb83ad1bf502f640a8035016e220c31f819714b502de76f88750e56215436f814f264220d2044c8b51136022444a847900e601dc00a8505025e1cfc3778f41016e05da044c001098600542768089025d02de45c80010986053c00a8839025e02dc44a84ed0113022408a8d5e816f00042618073082d029e32988d48127044c0c8402d805600b2047d31d0cf60d2c3e883810af218c40e8408d811a18d485b817b014e19440498655011e3392053c09302f23d4c12c81ed11261954165817f02ed024e00a865106ee005c31a8f5303da178c3bf8c9b00fd023600a808c81230bbc96c8caa811b19543288a190316010c67487cb0ea21b7c2a28635002e09642ab823b0402439c3b2872502ee045c92f8f7880ff005c31b93f90bb61fe2035c60d09f645b47104067870e22ea01ac06b0672019c452833500d60ce407e823b1016019c4cb803509e2265423a84c30c4a04dc255872f0e461ed40e288da80d7005c03380dd00d6165c4db406b81ba01ac0468335101601fc0338017094e26bc4d687b50e4e1b242ba89b8811b0cd4278803480ff019c00b806b038a2372035c067002e26cc32984a680d316b494a40678dc60d0c03381c504760cf40784067867a033c00b833d01ba0cd401a80670686018403f915100d213b405e8f5f0b2e088c0358e7b058208b473e407f89de13c429c80bd01823a2a035c061067a005c1a1890300ce037419a803500d613bc278853d15762ae405e87b51cf61cac11486ab1cf219748cc80d5041e10b2035c06100ce005c19e80dd066a00d48a8806909da02f473d82290ede39e2034c0dd0b2e0f72033c0dd066a00d4095868709e2454417d4063a53a0a0202fc3772459011e2d782c1046500ae023802b08f648fc00a847b0c1a017c03486311b5200aa02fc02b002e0f4c1ea915723fe00ce1c7853480570094034801708f600ac24f864105820a040188b3700c500ae2d7802b058209ea015d2fb008e00ac3fd857f08f61834736802500664c5c02f826b05760e043188d5280bf00ac01287ab0c620a0404a808d0cce44cc19940338c6204ec03380330665011e034805f0b350106318860d056a1fea012c5af004a006c023804114b5009652d8025002e016429a406987be17ec0fd806b226201a2035c00d22b501a600b80639bb214d202fc4ed2522017c1df83bd00c61a1c2ca928500220c6c8ce406380be16cc94884ed005611ec3fd81290ace4bec341405f8f5213b423d91f12522017c00c938d1c56026c8e740198032049a02fc4ed10d900e61e9859a805717fc58040258062039c034401f81ae0a1c8aa81e28033006400f8025002e00e4015817d092e07d402f812b05f24f6a015c0390aa618c4013801f003200940158453272201ac031812b0cce3ab468e856f077e08e2035c48302760b6c013863122ae35fc094935280c70be48ff80628073009c00c801f004a18c489880391312394408e802b08a601ac31f8641247a455c205916f263231ea035c60d023a197c24182db2291018e24182db002e086429a844a80730064898848302760b6c0138631002e182c01c88f7043214d409483188073182c00c91310276009c31880630256436c32f92bb0071018e00c913109060b6c013801f004a18c47e8916100c600ac2a98453117a102c006883a80c70d3407592c480bf182c0a585671fe50156949817680a3200c47981e904fd012602f8394807f208451e40098df21bec65e40018b2e1b8c2cc803506a2000410084870311000601a86390012128c03f800118ee17ac01f8351231e1824172831507b6225c9888a64800301fc01f8009094600d41a88335231e015407a80630126126425085fd021e04842cc91310a4a02442cb8b0100d600040248050814316545b040938b2e00242518b6080c7018c049856d0931024e03185fd0ad6296a031c03506a2080403184990bfa2c02031c03506a2121c0318c7280ab024c250803506a249e403f8054812701fc00484a322a2346203fc09304160024251918f269e1824050853f00fe1dc2050c009094602842ca88888143024c0318035038a002425183510e3e11f43bc4093838a0024251918f261a165c01a835100c600fc00484a3231e387432e83dd03f22d841ed9363017e007404f812b09460a4c0498a59017902765708c0923162d4a049c06109a6)) (q (ReplayFast.packedGroup 6 0x2d5c61f861f1846005457282c903da30ec2a280d917fe07f4296849301ba30342398f7481bb151423b8d4281b302fc07b8a6d1876151400a8ae503da2d5c1648c3f0c3e02a4611925f0fc2303449c8477022e1d0a054c0d914da02a4006835a81530364536800d01ee2eec00a8ae50596005c0548c3a81b32eec00a8ae501ba02fc07b8c3f043e30ea05fc0eb1ee902ee00a8ae481531a2c77a40a7833e08ea04fcf5d014e41547b2408381c605cc2d8818501f20efc072407583360c4a031c7af00ab015411d40219cd2008434692fa804747ec01140378ca6284a00dc2c31f0500362d9860b0f9201d400d8037001a019c054400d8b660b04006855d0bb1006e2d982c1001a17646a0825b0c1602fc05d939f26ca006c04f8062801b350412d82c101d616cc06c81f3001a0ba404180bf04ae4e7a041c0eb0e990036305800d0ee101d600a859901060f7c00680748107020c91280d90b660a3206cc25b0ada16ec0ac40838b32084c06c8593054a096c0758291035e0e2c1b091510105036612d8037008d02ee006864480eb0b042d9844501e6004403a91e0811b32dc659811f002a2c3405d8001098613c463c8493022a1fbc04640bb8146194465b408d81d632b203fc3bd02b501c6328810880df19445e74069a5a21b4a020ce730032141a009c04101d21944038807f011a1f2415e85af00561f2407580170696004c12680bb090e01a423784690a46019c0e291570c8a14f428e4069802e093491282c10b5e0714567823280270d2c16085af00560964075846b00d207140958f27038e07041c7806f07f219146828d711ad2358c02980d905120adc36680f5002609ec3e68d7881eb3ab40f781811aba3554005822f0c59023603f80eb00e2005c328808d09d600541898109040207142d682050a2604ac7938564811b1944038807f01ea03ac0818091002a0232081c0eb002e0d2c18981090402373c6e6878c81eb03ac00b80f506960c4c084820108d616b40e2806f0a26191452d8c8b236d03d6261809101d61c9400a820704a502463ef917902c6071c034877b0729023600b831280ff041431a8655002e194403f8aa1011a48b431b8615259901fe0388655002e1944015805b00fe18dc00a80f5047501fe01584d880e3195400b865101220bbc00b80710ca218dc30b8015162601fc0f58a0280e303ac3288071196103d608a87e880830b5c85a8e0b0fa20e0431f865101ea0bbc318810501d603c419982530a46040c306847b1ce6497c5488040820b18d42748f7481eb195400b86510c6a18dc30886170c2a03d46558ce503420d2c11d81050056016c3fb87e8820b195431a8aa1011a164c91640f585ae42d470587d1070203c407a833281e303c46d540f59c16071481440f185421a142c185af0582489487481ab23f903a632880e9002a2b4a074c6510caa05dc0758be924c2194403f81eb139501c630b816a807701c401d40e780e21bc2009c0710025037e038837a816f01c49584079802a01e43288ae703d6050a03cc015002e19445738079181e148c05b877f00fd01e600a865115ce005c06f8079187a1dfc1e7807f05960bbc5de802b0fc219f203cc62f002a005c06f877f0ca22b9c03f82ef0a46094c03c87ab1ce6006206fc7490dae0ac46e192930bc623045dc8a6b022a18fc5808c0a80cb0ed40f580c700c9037600b8ae5027a0d6a06acd3307621d02068c6530015031e00a8034818300d43f840bd89e20002016c4ed0001009684b8a0c801730940058a0f005a335c05e83c90efe1d240128ccd002a2c7c0f580c0804b00940168cd7001602f41e4877f0dae005458f825b0f8a257a012c0bd005a335c0058b8f0b26005458f80c703b216c4068895f0c4e320c0c280f9028a1534012813281a703ac27c40d1805a03ca063c015163e00b466b800b017a0f243bf86d703ca4a4c6a08bda817b00b466b8a0f002e0cfc5c7402d8b2e283c0308599199a283c668802d171e0cf405e8015163d02f610681cf03d637ba016c599199a283c0168b1f03d600b458f8599199a02f436d86b50183370c66a40bd802e4a4c0a78bda805b005c05e8a990b323334016834d03ae0b9c2038c82817b16646668a0f19a2372c3a886df017a2e3c00b8015029e2c7c8738bda817b0cf4980409783b2025c8b38184816f0454810400b898613a42698cd700163282053cf5d1b3a097c83140a599a625b45f692b91971024e0f58249212d022e087808a81130504052407795e624540428a3c80e73d7c3354071802a01c432888270fba195445c80eb00ee07ac03988d080ef01c432888c280eb43849eb8593231101ce6e188791a6101c6044807500020054278807300e201dc4068035038a1e9c08880bd109a053c8be883080ef000400a84ef098601dc04981c50f31024e00084c309de005403b8035022a02f4049872b0dbe4c840e287a1029e1e72049c001098604546af84ef11ae224203bc0770d4e1b6434a8093022e122c2f2803505d5024e3da881080ef01cc038809280eb022405b80c1119a34c43b187610dde01d43ff80a700ee2184921888a80eb34c43b186cb00ea1f62060c089016e1f644668d310ec61b2c03a85af0ffd01d603880750f35029e053807300e201d41aa8f4106ba0d7c4118371059a21041a58923263e44dc1ca827304d2) (q (ReplayFast.packedGroup 6 0x3c32185d9042a4e3a01cc039004614ec035c0d9005d00e60178007001e190c2ec8d2707c20854690402f805e00e4695402f8046182c306802f007238f41cd8b3f1312364c0a48d748073008c0078643096201ac29b80e2805f001c011800f0c1218341f18039005e383c258853709e500be00383e30072008c007860b0c1a190c307802f04a211ac03580790e22108c0db85730b1235346f481cd1b9a34bc455807280f3008c00383e3007200bc235806b00f212fc6c984a30b9a3964145846d081a035c30586091c8a0e642cd84410046114c2b98589010e37a42ce80ab1bfa06f47184079804611ac292406b8c12183425884f28073008c00786430bb20dbc726402f805e008e07480f10176001c03580e501b6182c30680230a6211ac1e3803907ca322c6b681c500f100e62e680d700a6396414584430072128c1c78e310352193451580de8073182c30683c71c7a1a247978de88047036c07480f10176001c072860b0c1a008c06c8e3d00721a240598de9076608bc231403981d2036c07280f10b9a01ac05d84470122182c3048038812317a4304860d0bde0f5c1ec84c10ae645b406b80530c1239640738e310636084a011c0e901e2036c007860b0c1a190c1e38427224a0e6c71c840d04a226248fd8023017e04040488d4d1ed60a0c27140e981e2001c06d8459001e182c3068e0f013a0f1c1cd83a1201a11ac0118090817f162405f40bb81ca036c0748d9701ea02ec72a40f5800e039406d860b0c1a0f9407a8e3e81d3001c30585e90c1218342f781311c2a395426083e501d2131203cc60d0c1e04aa035c0db01ca01e403540f5878e11ac142406b8c161824306800700d611ac29e83c71c420f9470d40f19c2a036a074c46b078e38fa072c5e90bde03a40788d2b09820392078c4c301b6116430586090c1a183c0038e1308d60f1c03c8d211a3603bc1a9801311a60fb2074c0db0c1218340748d2b0a7a13ea074c00f1a2e182430686430c1e322c68280fb25da0ffc68082811a1a098410e800681cb18243068c0281c70c842ec40db801e190c2ec860b0c12093a06cc6090c1a45b205fc0bf01b234341178db281b308d468840bf801e345c6dc822b1bad02ee304860d096e13da04ec00f1a2e0f947044091800e13a426b400f858202c4305860f0402003c30480ba801f175c007860b0c121834321860f0582080404e8433078e02440548d3a81230244003800f0c1618243068a7114f629dc53c921b14e50246305860f04b2080404840bb8152343204ec60b0c12166c007860d0c8602746e4865d0b124e942158de51c7608ac4f1409d800e0f8c1f3800f0c1218349d284f71c79024604882590726027403c80be813b001c007860b0c1a183c0cd8dbd1c42137454084c8812318248e5800f801e01e63078034801f02ec2f8800f0bd20e446a9400f817617c406c80bb0c16183c18e800f228236f2007c0bb063a01e42c1860b0c12183c0f282c100d6003c03a809d012103661c983911afd02fe30586090c1e080408340bb8c12183c1a9860b0c1e0b041008609017500161158004817736f4054c071001d027600b860b0c1e0c7419184b31b7a389c70b8e230c9a042203cc60b0c12166a003c0150152071405f809d059602a403c8001006a13bc24984f101c614c400382ab254a1b5436e86e10dee02ec072834f01b603643da893681cb02a403c84ef092613c45a587b5123102ee30e8373154902760548079000213c427784930176001c0a78597013902ee0548079000213c407282ab006a13bc24980bf000e2edc4948bad0f6a050c39580bb1bbd03960e280a8817701e40f580ba81c7001c06d8c38817f001c06d8ae08177165407b40a980f2165c00380bf1871001e03c8599002a03dc2a18079000e02a457380bb05fd02a60a180f703d603dc03c80a90286031c84b829d0ea21b7c94980e30ca603945ac40e380f2038c5a740a980f2000407b84ef09e2124c01a814300f2425c14e874f0ea21bdc36f8edf25262d2c0a78bac800f03dc05480790c12001c1008431040a20b2003c079000203dc05482c10f92050c07480070b6e16e42ec8aa315ce18ec233829d0522019c5ac40e9828601e407b80a904360a745aa876b040a0a62003c0f700f2050c06382c101520cbc97486db000e2b9c5ac81eb01cb053c1134007858202a403c814325de1a4c19780c70002194c003812f169e3c74071c14f02ed001e26180a900f21dac278826f000e0aac0b240dd94b61b8c28940db8b2e01e206cc079185208dc60440bb80f2000427784f10176124a05fc653185102a603c859700f2000405481430c824e342cc8015040218ec19385d50dc6046a054c0a900f219049c640bb80f20004261801515aa374456b40a980f2053c1a7862b002e000426180150c8218242cb8599247217242ea85d30286080407b839502a61b8c327907722ba41cc08d817101b6451c18f876d20de1bb41d4907080f302fc07b80a906ee02fc05480f700f24dd2054c781015202ec7058167002a2b9400b8c23127240a408880d91856291c2858c3e81b302a405d87d1048230ec0a18e0b0702005457282d710de03ac07880f7270e07ac1018400817702ec05f80f7028607ac5ab82c901b216bc61f861f015218fc6118a5b181a11dc61d85452649036605f80f714da) (ReplayFast.packedGroup 6 0x7ac3918007001614847bb40218042043c1bb801b00261dfc46081eb0ca2272a010c37700261dfc00d874900de07ac0338021093e443c038406f86ee004c3bf87491b8619445f74067875a1fb44e3402186ee004c3bf8723000e002c290806e803700541bb80130efe09143a4878500e216d410d82b103ca00841608edd00364ba412085b71a6e17641f8846700e6019c008402180e2155c01040718ca201c4558801506ee01c400b80130efe178c10d407186ee004c3bf87490aae370c0f2931d00e1025630b86a48047008c0034059812a190416082810062016204ad1ff00b301641608535002e002c31f81c5072a1ee492780950136384472b829480eb0b8c01a4029a45a071403a802917ce33dc4b380d9191e045c005816d08ee031c06b864b21750366005807505c600d40148be712ce044495286dd0d521b548c0922d19ee05b49dc8a890c9645d46574075802a2cb2014c07500522cb4059896702222a9c31f809d18d2021406c80db173a064c3e240db8342382c16b83810c624b449b040d980522cb485e807519e618fc67b809d093a107c39c873b0db21b3c89a80a301b2259c2e787c5173900a603a87e10e260db416880291b021b44044c1d3042d00a616882f3154e259c634808501120db450d82d10c7e04947248a5b2432107c11280290d0a10142ea8f371eb503660e2911481af045c9dc406180c2001a068d0e321ba13f481f40cf83da0bc2060c56300bd022e94992a503ca022a007c00f01fd02fe00783188177003c0ef40b3801e4a02055c00f14a50276007878c8127003c8864075801e48a2039c00f0ee1018e007864480bf003c303403d96760b2c5f84039801e1ff2017c503002a161c00f40238c6a1954853823f1ed1007e00384e9002a008c328801f0b5a01d200fc00f06ee2e7c30c802f002a491400f87fd17d207143c4896880470ddc31a8023245900be31a805e8047071400f8377000e194467a82c10b5e002c017872518d644440f283f50046296c00885bd236a4732017c00f0b5e002c4b480390f1a2fa40b682052695008e5cf8969192231ac19d84dd0df9007e00a83772251002e00f8023002a002c17f803d0046018c00380d1170e00bc65f81ff1409008e0e2802280c7007c00084c3002a00f403184ef09e2024c5af8aed1882312c1648115006a04dc43f8693013a0582031c063012601cc6204093802a00d400f800124721b8c0da4073803e166462c801515da0004261800700e62782031c0630046007c2cc8015247216b42fe80931aae026c3cb4093802a080400f86e3000213b43b580dd0016149408c87af20d2195a031c0d118ad00f600f85990156007c067834f002a001c91c803d162e2bb44cc83b10f8e1d3c37286f700c62be48b28b07101609d40974063800e005401e8b170156007c067923915da1f1c3a886df069e053c00b879f0d0e2c040318733160d00f600f814f007a2f4c005809317921e7c14f4093803e053c4e18001098600540398006807b007c0679239002e001c165809318b202cc01e8c808167003c00f800b015615cc067834f002e1e7c3439173197e149483486a321e1024e00f80cf2472005c003809313c20ec4646938d1301024e0558017012502ae00f80cf2472007c017814f002a005c0038597198e2c645ea8a0918b607ac3af409d83ee001a043c3bd078a3e4200fc01f010d02461d88006810f008c0e2927a804b003c92e4023804a007c0114039801e2682012c015012204ac0128001098600e40a7834f002e166400380870dc639fc0308a0711ce27b40ed89c2812300e41218597002a07c2012c025002a034411d40258072001c00084ef09e2053c1a78017004a005409580610b8201e2043c111022a251a03cce1d1cfd009600a89f9133227b443a89c280472834011800d1996005458e81eb0072005c0128bd912ba044495286db0d6a370c66940258046257400a8b1d0072382c0b38017001a332c50681eb0aed008e4ae8015163a00e400b8a9700f2028c01187d119a609040058a0d0b42079c3ae86d927e9008e5ec80250046332a012c07901462a5c00a8b1d0072005c0f692930db61ad40124079952e005458e8039002e173c0058bd924f603ac665821f19a501ae1d980068073007c03c806b00722e346658a0d2706334a03cc01f0072008a035c0150072007c58e4039802a00042618007007213c4277806b121a2af457c8b070bba1ed409b80350e56266434b940a80d7000401c84ef09e2001c261801500d62de44a98c75059200d42cc93dd0766327a035c06b0002001c2618015231616645c489b100e707ac060406b800200e42788007098600544a38b6d0bba00d409b87c50dba01cc4f64039800e00042618015007213b4068812f12b62e1c02d82c9006a4f741d98599197d00e60358039001501ce334940a80d7001c00a8b0716f232744a987c5022200d436e86691f1227e201cc653000e00042618015025e256c5c38111006a1f1409b86dd0cd20b7c0b0402f803e1664011c0eb24f5007e328800a801f1b8c007401d80b6045411d400f8046182c304860f000e00bc01c83e508a6003c03581bb097e2cfc1eb8689013a00a4013801d1bc2341c1778147045e37144d18a1b060a07b400f406b805e001c01c83e50c161834035800f08d60f1c0a88d8c801f)))) (q (q (ReplayFast.packedGroup 6 0xec057403d805a00ca006c019005a16ac00680fd008a084c66f400d9bfe00f401680f3009a003400a9356807b16ac03f859301d6010401e847b0756125c94f9151229d010601680f2807b006450a402b853e023a00dc65315e9006600d8599003600ac02083bf077a011400c80f30a5e00f402f8405275500f603d807d017203142c980d901c6025c0618e0b08e2028c02180610079017e00d863108f6021c0604019808200543d581c50031010600d847b00560054020805f0756347482e405f84b6006a020c01b008211ec91f4041878a0eaa01ec01f1e123b5c2dc80e480370054016801b038a00f4015810f229a004c00b90a7005f011c00f401b8056006c009803d0a3e006428390a7229a07b40458091015e4864017401b807a02cc02090a7005611ec00d8541007a043c00b914d002607b406786db0d6a157c048925f015d00f600b847b0f561ea424f8013075a01ac01e808b0036150485381ed0abe1d4436f80cf014e194c02f408b8116429c009801703da194c646808e807b01ac3d4847b093e0eb400987ab002e02cc04590a70ca607b401e841d003d022e009801704764b9c0bb406b8f521eac015914c80d304540454067816a4392028c6d514a100fe04891bc807702446ea403180d60782010c015006207140108265006a000405580eb00a2080404e880304ca0f1c91b806b01aa0244088893c8063071401086e3002a0994000863b00e100860e280bd004203f4008806712ee03ac0098015007602a410080911e9a41bc074804500c23ad2010c0bd05ee03ac00a80bd00220804054801300ce00ec048803f006215843a787510dea1b2c05e80eb00260244008806712ee007c01080852256099c2ce8f5680cf00542d680bd002203ac10280a90402144c031403ba3a604440524031866a005405e801101d617142e181c7071e070458a80cd1e3200c2010c015017a210c05e801124ee036c0758013003e03f408787ab03da00ec033925f014a024420e82c7059200843178813070201a202fc06f0222017a05ad0eb09fa4102045c0cf0fc60fea044d27301121424045401b8c62006a02ed1d301d60244009400787c6001a02ac05d000d013e00b80548033013c00c40ad8b321db204cc0c71e39003e0078b1a80e3031c29a400f854e003a018c071003e004c01880de80e70b2c164807280b300d41a984f9195241d2023c1ed2346033a021c45d000d00c678e809680230b0400a8035008e024c00891e101320e3c94c40118086011c04981c50b5e00cc00a82c100223fd45eb8265025600c41fc404780860714019800d0b5e039c1e3804700c602b42cf4043806616bc27d916d04ba17ac03140338086016400b8015058216bc58080b500661eda02cc059160102d600891111fea02d48ab4059802a00d425782c123c200ce0188032805316bc02c80628027004c014403d802600f2053c013014d01de0098076807f004c01f40ef80260b52004c0130011038600980e08147004c05140e9802611fa073c01301dd0396009906481c7004c43e40df8026209206dc0130f65036600988b681af004c58840a58026250204dc01315a1025e00987da812b004c559408f80262fc2045c013197902260098cea8107004c52e407380262d12038c01310c501be0098b3a80cf004c496405f802625c2012c0131519008e0098a3c8043004c492401f96ea004c00a821b003e2fb400581c512da00d40889194803f008c00980150436007c31f809318de00845118025001a00a2010c63f1602007e0058013002a086c557801f005207b40108bed00be4a4c36e86a90daa46040118b7512da33fc0b692550c9602942808a8902b9017e0098015024500be289809c804707145ba4021802a008200fc013003e03ac67340218026007c67380eb00261f844b680210052086c557863f013a31bc0428023000d00960098c97037e0192011c01303fe0ec45d29185260900860098a22803f004c3298cfe803718fc16b805e8027006c2c9858f005e006c0118025002a025c0f2801f00261dfc36b80211a82006a012c067002a007c01780130efe1b5c00d858f004a07640f28020804b009401180830035019e00d800d005e008c00d808f05ae1f44705838102aa4b4481483330bea061468e8088804b003400d4023802a006c00f858f04b6008a010c65500a9007e075801b803600846f580250ca2007c009877f0dae00542c7801b02124fd459740258ca2006c010896900ce324400d8007002a00945974067803619440108015165e006c4b481110b1e007c015801319621dfc99c86d717d20bc431f81e501261c92012c58f05b900860e28635245a006e0bd83770036093401080130efe1d240f280910ac10086010807127fa0084038802500870164580402580360054012865117890096005804300261dfc39b802100e200ac00d802515ea2bac3478906804b006c021872509ce004a010c377000e006c12681e500261dfc00d92bd07661d246e18c452579006e012801b06ee004c3bf87370dce1b5c3be8305081a01c400580210116019c04a84790a8a151c328896f02da45d469f92a30a0a143c0d4828f06fa0ff495086f280cf006c1bb80130efe1b5c010929303d61b9c038808b00ce00ac472801b06ee004c3bf86d72591019e1bb80130efe1b5c00d80212526) (q (ReplayFast.packedGroup 5 0x3444483db0016307c006865d032a006401e4017802a0042007c00300020054007876b002718ec008c0350dc614d2007c0030c82000424b8491002a02f4006863b0b2e15a42e9938d24724c3c2ea80ad006a1b8c02b825525aa0e5401c81b3001e027c28a811b1306010c4bd40098b2e000e0058011004a11e40158009012a187400a80230006020c07580130042005400f854501524bd4028400381d6004c00a80230006008492f932b003e02a4063803e8013000c0158021002a03ac00981c50012497c00f85450152031c017805d00ee0e7c8e940098056071400a80eb0026009423c8021003e02a4004806f0136210c288816d0e0e45d2004c0eb00261514001800d005e005c00480730e8500be0758047002500960158003001a00440128003001a005406b80eb0026008403a802e805700c400a80030066164c92f801f0026100c8538099005500ce00a8045000600cc02080b300960804054801f0026017c0188dc30ea21b2c36f804f00b2099c040804d0dc6144c05d40598ca60392026c003001a13e465484bd01b9010605780450026005400180330152012c02f80910ac21d44853806b00821b7c9828043230a013a025c045000600cc00a80a90402003402c40458b2600c6008859b002a00c40228d1d009a096c09340458b36000c00685ab00fe0f6a018c00b0062166c001804b008a500421b40458096000c006859b01d614940448403008a32a40308f0a8097000c00680d30b3500c6001859b01d615b497f400380623de403d8115002a00c4853803100063de42018063015e01940254063806200440018015229a100c0f385ad04b60804033806280070054095800280f7005401890a68007005401893b30062100c00185ad09f60814030916d1d11000e008803112ee01ec035800280f700c400a93b280d7453485b8085015d019e6ad92190a2500c60e2801501d60044054820100ce25dc07080ef006201da033c0210b5a04ac6ad8062806303ac00980210061012e12d8012807b0654033800a80773ad47f081491f3500e6214804b262900b6033801981a2001c247400d805a00440068439005a0064109802d0022003400a80350072004c00c80a90dc63ad403080071b1e3cd465191b88073005401e8039007501068a680af00d642dc0488302807316b4006802d006a004c01c8019002211ac020403d802a00d40168019042600b4006803d002a387c8398093015101ae85381ed00bf00448a6403d802a00ee01e802d001a004c07e8019007602cc0e28041a29a429c00f8073260500ee01680fd001a004c02090b7007604448534041801a1cf201dd14d214e) (ReplayFast.packedGroup 4 0xc000853d01da002c00a800d00261b8c095803504fe07240b485cd0bae39fc7e08fb51f7e01540ce805305160ae42218663016d004e00986e300e202aa009c0030b3200541008003000214f4076800b03923d7c37185970bae06b40d7807102362174111401180c239fa005c003002a00440018599002a003401a800b0dc614d400980ab0401004e1e3906f00263ad2005c0030b3200540148109006a003400081c50dc63bf43d780170a16002a00bc3c721c63bcc009c06113c5003e00180010c76000c00a800d002e04ac007800109ea008401a80191f72004c03080788027004c00a800d24910066001800d001e004c05083c6802f000c007800d04620002008c0112471003e0018015000213bc11d800f0086006c009c003002a00040099238801f005401a800f00c21b8c00180010c7614d457e400f8006005400084ef278d0036007800d00122d82007c0030002005c058863b001e02f402440178006002c2cb80010c76003c00a80bd001a00d429280170cba0f741ed80c9004e060c0164017800602f400c800b001a1494000863b002a00d429a800f22a21d34076859924da072410081ad002d0066001800f001a165c00a823c802f00ec44281090a161eba007c003000218ec00b8a5b0ba6000c00086e3002a00d431d8597001e))) (q (ReplayFast.packedGroup 3 0x4ac004800109de016c0368e7f00c204b2007c015001a002c0108012800b000c0078015006a0034005812b0012000400284f5004200460368010800b000c0078015001a002c00084ef000a004e3e1801c800b000c0008015006a002c006812b0986001400981ca800b000c0058015001a04ac01a8001001201b473f8d670c52001c7dc84ad0a520e840658f9b017e0012007c00300120004007808d144213bc01b400f800600542cc8017006a002c006827f025608047cd8109118e000c00b8599002a00d4005800d025609fc6b3800f101602744bf89fd13c601a200bc003002a00d4005800d025609fc6b3938c8027) (q (ReplayFast.packedGroup 1 0xd4006800b025600240368e7f16c24d8c7dc80071f75001600a8035001600340958009000a003c009801113d5004e001800f000a005401a800b001a) (ReplayFast.packedGroup 0 0x180010c76000c0068001000a128c003802109e9001e00284a3002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34936 : (runProg 6 (evenMask 217) (s34936,get4 s34936 0) p34936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h94 h96 h99 h100 h109 h110 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u32 := (R u96 Z1606 96)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s34936 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4248,Z7242,(R u1 Z5 1)⟩,⟨(R Z912 u84 84),(R Z5163 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1897,(R (R Z5662 u100 100) u127 127),Z1897,Z1897⟩,⟨(R u121 Z2961 121),Z6484,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z247,Z4555,Z7543,Z247⟩,⟨(R Z1128 u94 94),Z5271,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2123 121),(R Z5762 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3382,Z6739,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z422 65),(R Z4936 u127 127),Z7847,(R u65 Z422 65)⟩,⟨(R Z1339 u94 94),(R Z5378 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5954,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3641,Z6869,Z3641,Z3641⟩⟩,⟨⟨Z646,(R (R Z5065 u84 84) u109 109),Z646,Z646⟩,⟨(R u96 Z1580 96),(R Z5477 u117 117),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u116 (R u99 Z2645 99) 116),Z6180,(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,⟨Z3860,Z7040,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4300 u117 117),Z7279,(R u65 Z29 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5186 u84 84) u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1951,(R (R (R Z5683 u100 100) u109 109) u117 117),Z1951,Z1951⟩,⟨(R u57 Z3032 57),Z6554,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z296,(R Z4631 u109 109),Z7593,Z296⟩,⟨(R u71 Z1167 71),(R Z5297 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2188 u110 110),(R (R Z5795 u109 109) u127 127),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3447,Z6760,Z3447,Z3447⟩⟩,⟨⟨Z484,Z4959,Z484,Z484⟩,⟨Z1381,Z5397,Z1381,Z1381⟩,⟨Z2432,Z5998,Z2432,Z2432⟩,⟨Z3707,Z6895,Z3707,Z3707⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5084 u84 84) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),Z5501,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6248,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4067,Z7092,Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4363,Z7357,(R u65 Z63 65)⟩,⟨Z1023,(R Z5210 u100 100),Z1023,Z1023⟩,⟨(R u7 Z1993 7),(R Z5709 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3197 126),Z6628,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4688,Z7659,(R u71 Z324 71)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5321,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2238,(R (R Z5819 u109 109) u117 117),Z2238,Z2238⟩,⟨Z3522,Z6806,Z3522,Z3522⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z5010,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u12 Z1404 12),Z5424,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2507,Z6056,Z2507,Z2507⟩,⟨Z3754,Z6921,Z3754,Z3754⟩⟩,⟨⟨(R u96 (R u80 Z794 80) 96),(R Z5105 u84 84),(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨Z1756,Z5535,Z1756,Z1756⟩,⟨(R Z2850 u56 56),Z6366,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R Z4128 u84 84),Z7136,(R Z4128 u84 84),(R Z4128 u84 84)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4415,Z7508,(R u12 Z161 12)⟩,⟨Z1088,(R Z5248 u100 100),Z1088,Z1088⟩,⟨(R Z2053 u56 56),Z5732,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3325,Z6714,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4909 u84 84) u100 100),Z7744,(R u71 Z363 71)⟩,⟨Z1282,(R Z5358 u100 100),Z1282,Z1282⟩,⟨(R u12 Z2258 12),(R Z5843 u117 117),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3572,Z6831,Z3572,Z3572⟩⟩,⟨⟨(R u12 Z570 12),Z5037,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨Z1484,Z5457,Z1484,Z1484⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6124,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3808,Z6976,Z3808,Z3808⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5140 u84 84) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1829,(R Z5568 u117 117),Z1829,Z1829⟩,⟨(R u57 Z2945 57),Z6418,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4191,Z7205,Z4191,Z4191⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4267 u100 100),Z7252,(R u1 Z11 1)⟩,⟨(R Z916 u84 84),(R (R Z5167 u84 84) u109 109),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5667 u100 100),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6502,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z269,Z4571,Z7565,Z269⟩,⟨(R u7 Z1137 7),Z5278,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5770 u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3388,Z6744,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z430 65),Z4942,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1347,Z5383,Z1347,Z1347⟩,⟨Z2402,Z5964,Z2402,Z2402⟩,⟨Z3661,Z6877,Z3661,Z3661⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z5069 u84 84) u117 117),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u96 Z1585 96),(R Z5482 u109 109),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u116 (R u99 Z2649 99) 116),Z6196,(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,⟨Z3864,Z7044,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4313,Z7308,(R u65 Z33 65)⟩,⟨Z972,Z5193,Z972,Z972⟩,⟨Z1969,(R Z5688 u100 100),Z1969,Z1969⟩,⟨(R u121 Z3047 121),Z6568,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4644 u109 109),Z7607,(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),(R Z5302 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2212,Z5800,Z2212,Z2212⟩,⟨Z3456,Z6767,Z3456,Z3456⟩⟩,⟨⟨(R Z488 u76 76),(R Z4967 u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1388,(R Z5402 u127 127),Z1388,Z1388⟩,⟨(R (R Z2450 u109 109) u127 127),Z6012,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3713,Z6900,Z3713,Z3713⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5090 u84 84) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R Z5508 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2745 u61 61),Z6272,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z4084,Z7101,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4376 u100 100),Z7490,(R u65 Z67 65)⟩,⟨Z1046,Z5216,Z1046,Z1046⟩,⟨(R u71 Z2012 71),(R Z5716 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u64 Z3220 64),Z6664,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4704,Z7691,(R u71 Z331 71)⟩,⟨(R u57 Z1239 57),(R Z5326 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2245,(R (R Z5824 u109 109) u117 117),Z2245,Z2245⟩,⟨Z3531,Z6812,Z3531,Z3531⟩⟩,⟨⟨(R u12 Z548 12),Z5015,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u12 Z1414 12),(R Z5443 u100 100),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u57 Z2518 57),Z6080,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3776,Z6947,Z3776,Z3776⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z5113 u84 84),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R Z1760 u100 100),(R Z5543 u109 109),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6382,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨(R (R Z4160 u84 84) u109 109),Z7148,(R (R Z4160 u84 84) u109 109),(R (R Z4160 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R Z4475 u100 100),Z7516,(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨Z1103,(R Z5253 u100 100),Z1103,Z1103⟩,⟨(R u120 Z2064 120),Z5741,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3337,Z6720,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z367 71),(R Z4914 u84 84),Z7759,(R u71 Z367 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5363,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u12 Z2262 12),(R (R Z5849 u117 117) u127 127),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3593,Z6838,Z3593,Z3593⟩⟩,⟨⟨Z602,(R Z5046 u127 127),Z602,Z602⟩,⟨(R Z1496 u94 94),(R Z5463 u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u116 Z2598 116),Z6134,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3824,Z6987,Z3824,Z3824⟩⟩,⟨⟨Z877,(R (R Z5147 u84 84) u127 127),Z877,Z877⟩,⟨(R (R Z1839 u35 35) u52 52),(R Z5576 u127 127),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u121 Z2949 121),Z6434,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4200,Z7217,Z4200,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4279,Z7261,(R u1 Z16 1)⟩,⟨Z938,(R Z5172 u84 84),Z938,Z938⟩,⟨Z1928,(R (R Z5672 u100 100) u109 109),Z1928,Z1928⟩,⟨Z3018,Z6520,Z3018,Z3018⟩⟩,⟨⟨Z288,(R Z4591 u109 109),Z7578,Z288⟩,⟨(R u7 Z1145 7),(R Z5285 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2164,(R Z5778 u127 127),Z2164,Z2164⟩,⟨Z3428,Z6750,Z3428,Z3428⟩⟩,⟨⟨(R u12 Z452 12),Z4947,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1364,Z5388,Z1364,Z1364⟩,⟨Z2413,Z5978,Z2413,Z2413⟩,⟨Z3671,Z6885,Z3671,Z3671⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5076 u84 84) u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5488,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u99 Z2659 99),Z6216,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3880,Z7052,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4331,Z7320,(R u1 Z38 1)⟩,⟨Z978,Z5199,Z978,Z978⟩,⟨(R Z1974 u110 110),(R (R Z5694 u100 100) u117 117),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z3060 121),Z6586,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4655,Z7624,(R u7 Z314 7)⟩,⟨Z1183,(R (R Z5309 u117 117) u127 127),Z1183,Z1183⟩,⟨(R u99 Z2220 99),(R Z5806 u127 127),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3501,Z6794,Z3501,Z3501⟩⟩,⟨⟨Z493,(R Z4991 u100 100),Z493,Z493⟩,⟨Z1392,(R Z5408 u117 117),Z1392,Z1392⟩,⟨Z2454,Z6028,Z2454,Z2454⟩,⟨Z3719,Z6906,Z3719,Z3719⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5094 u84 84) u109 109),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1724,(R (R Z5524 u100 100) u109 109),Z1724,Z1724⟩,⟨(R u126 Z2815 126),Z6292,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4108 u117 117),Z7107,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4387,Z7495,(R u65 Z71 65)⟩,⟨(R Z1072 u117 117),(R Z5223 u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2019 71),Z5720,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6680,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4719 u117 117) u127 127),Z7707,(R u7 Z335 7)⟩,⟨(R u121 Z1268 121),Z5338,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2250,(R (R Z5831 u109 109) u127 127),Z2250,Z2250⟩,⟨Z3550,Z6817,Z3550,Z3550⟩⟩,⟨⟨(R u12 Z555 12),(R Z5020 u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u96 Z1433 96),(R Z5448 u100 100),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u121 Z2547 121),Z6100,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3783,Z6951,Z3783,Z3783⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5129 u84 84) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1764 u100 100),(R Z5555 u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u120 Z2914 120),Z6392,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨(R Z4171 u84 84),Z7169,(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4515,Z7525,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1112,Z5258,Z1112,Z1112⟩,⟨(R Z2078 u100 100),(R (R Z5749 u117 117) u127 127),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3353,Z6725,Z3353,Z3353⟩⟩,⟨⟨Z387,(R (R Z4920 u84 84) u127 127),Z7767,Z387⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5369 u117 117),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2280,(R Z5856 u127 127),Z2280,Z2280⟩,⟨Z3606,Z6844,Z3606,Z3606⟩⟩,⟨⟨Z618,(R Z5056 u127 127),Z618,Z618⟩,⟨Z1553,Z5467,Z1553,Z1553⟩,⟨Z2611,Z6150,Z2611,Z2611⟩,⟨Z3835,Z6996,Z3835,Z3835⟩⟩,⟨⟨Z895,(R Z5151 u84 84),Z895,Z895⟩,⟨Z1871,(R Z5586 u127 127),Z1871,Z1871⟩,⟨(R u121 Z2953 121),Z6452,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4224 u109 109),Z7226,(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4288,Z7267,(R u65 Z21 65)⟩,⟨Z943,(R (R Z5177 u84 84) u127 127),Z943,Z943⟩,⟨(R Z1946 u46 46),(R (R Z5676 u100 100) u117 117),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z3022 57),Z6536,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z292,(R Z4619 u127 127),Z7588,Z292⟩,⟨(R u71 Z1158 71),(R (R Z5291 u109 109) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2183 u110 110),(R (R Z5785 u117 117) u127 127),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3441,Z6754,Z3441,Z3441⟩⟩,⟨⟨Z472,(R Z4954 u100 100),Z472,Z472⟩,⟨Z1372,(R Z5392 u109 109),Z1372,Z1372⟩,⟨Z2423,Z5988,Z2423,Z2423⟩,⟨Z3689,Z6890,Z3689,Z3689⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z5080 u84 84) u109 109),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u1 Z1666 1),(R Z5493 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6224,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z4059,Z7084,Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4343,Z7333,(R u1 Z42 1)⟩,⟨Z987,Z5203,Z987,Z987⟩,⟨(R u7 Z1981 7),(R (R Z5701 u100 100) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z3106 116),Z6608,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4671 u127 127),Z7644,(R u71 Z318 71)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5317,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u99 Z2226 99),(R Z5812 u117 117),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3509,Z6798,Z3509,Z3509⟩⟩,⟨⟨Z519,(R Z5000 u100 100),Z519,Z519⟩,⟨(R u12 Z1397 12),(R (R Z5414 u117 117) u127 127),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u80 Z2487 80),Z6040,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3737,Z6913,Z3737,Z3737⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5098 u84 84) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,(R (R Z5528 u100 100) u117 117),Z1743,Z1743⟩,⟨Z2836,Z6358,Z2836,Z2836⟩,⟨(R Z4121 u84 84),Z7129,(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨Z141,Z4396,Z7501,Z141⟩,⟨Z1076,Z5229,Z1076,Z1076⟩,⟨Z2030,(R Z5726 u109 109),Z2030,Z2030⟩,⟨Z3319,Z6698,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z341 7),(R Z4904 u84 84),Z7731,(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),(R Z5354 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,Z5838,Z2254,Z2254⟩,⟨Z3566,Z6825,Z3566,Z3566⟩⟩,⟨⟨(R u12 Z562 12),Z5027,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5453 u100 100) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6114,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3801,Z6961,Z3801,Z3801⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5133 u84 84) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),(R Z5564 u109 109),(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨(R (R u120 Z2928 120) u128 128),Z6408,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,⟨(R Z4183 u84 84),Z7184,(R Z4183 u84 84),(R Z4183 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4535,Z7531,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5264 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2095 57),Z5756,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3375,Z6734,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z405 1),Z4928,Z7814,(R u1 Z405 1)⟩,⟨Z1328,(R Z5374 u109 109),Z1328,Z1328⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5864 u117 117),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3611,Z6855,Z3611,Z3611⟩⟩,⟨⟨Z625,(R (R Z5061 u84 84) u100 100),Z625,Z625⟩,⟨(R Z1574 u32 32),(R Z5473 u109 109),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2637 u35 35) u52 52),Z6158,(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,⟨Z3841,Z7026,Z3841,Z3841⟩⟩,⟨⟨Z908,(R (R Z5157 u84 84) u109 109),Z908,Z908⟩,⟨Z1888,(R Z5657 u100 100),Z1888,Z1888⟩,⟨(R u121 Z2957 121),Z6472,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4235,Z7232,Z4235,Z4235⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4252 u127 127),Z7244,(R u1 Z6 1)⟩,⟨(R Z913 u84 84),(R (R Z5164 u84 84) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1898,(R Z5663 u100 100),Z1898,Z1898⟩,⟨(R u121 Z2962 121),Z6492,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z259,(R Z4559 u109 109),Z7554,Z259⟩,⟨Z1129,(R Z5273 u117 117),Z1129,Z1129⟩,⟨(R u121 Z2125 121),(R (R Z5767 u109 109) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3384,Z6740,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z424 65),Z4937,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1340 u94 94),Z5380,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5956,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3653,Z6870,Z3653,Z3653⟩⟩,⟨⟨(R Z647 u109 109),(R Z5066 u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u96 Z1581 96),Z5479,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u116 Z2646 116),Z6184,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3861,Z7041,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4307,Z7280,(R u65 Z30 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z5188 u84 84) u117 117),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1954,(R (R Z5685 u100 100) u109 109),Z1954,Z1954⟩,⟨(R u57 Z3033 57),Z6558,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z297,(R (R Z4635 u109 109) u117 117),Z7594,Z297⟩,⟨(R u71 Z1169 71),Z5298,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2189,Z5796,Z2189,Z2189⟩,⟨Z3449,Z6761,Z3449,Z3449⟩⟩,⟨⟨Z485,(R Z4962 u117 117),Z485,Z485⟩,⟨Z1384,Z5398,Z1384,Z1384⟩,⟨Z2434,Z6000,Z2434,Z2434⟩,⟨Z3708,Z6896,Z3708,Z3708⟩⟩,⟨⟨(R u7 Z720 7),(R Z5086 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5502 u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6252,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4068,Z7096,Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4364,Z7359,(R u65 Z64 65)⟩,⟨Z1032,Z5213,Z1032,Z1032⟩,⟨(R u7 Z1997 7),Z5710,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3204 126),Z6656,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4691 u127 127),Z7661,(R u71 Z325 71)⟩,⟨(R u120 Z1224 120),Z5322,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2242,(R Z5821 u109 109),Z2242,Z2242⟩,⟨Z3524,Z6807,Z3524,Z3524⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5011 u127 127),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u12 Z1408 12),(R Z5427 u117 117),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u57 Z2509 57),Z6060,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3756,Z6922,Z3756,Z3756⟩⟩,⟨⟨(R u96 (R u80 Z798 80) 96),(R (R Z5107 u84 84) u109 109),(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨Z1757,Z5540,Z1757,Z1757⟩,⟨(R u120 Z2857 120),Z6368,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R Z4131 u84 84),Z7141,(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨Z164,Z4416,Z7512,Z164⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5249 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2054 u56 56),(R Z5734 u117 117),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3326,Z6717,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z364 71),(R Z4911 u84 84),Z7745,(R u71 Z364 71)⟩,⟨Z1288,(R (R Z5359 u100 100) u117 117),Z1288,Z1288⟩,⟨Z2259,Z5845,Z2259,Z2259⟩,⟨Z3575,Z6833,Z3575,Z3575⟩⟩,⟨⟨(R (R u12 Z571 12) u16 16),Z5040,(R (R u12 Z571 12) u16 16),(R (R u12 Z571 12) u16 16)⟩,⟨Z1485,Z5458,Z1485,Z1485⟩,⟨(R u116 Z2589 116),Z6126,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3809,Z6978,Z3809,Z3809⟩⟩,⟨⟨Z859,(R Z5142 u84 84),Z859,Z859⟩,⟨Z1831,Z5570,Z1831,Z1831⟩,⟨(R u57 Z2946 57),Z6428,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4192,Z7207,Z4192,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4268 u100 100),Z7253,(R u1 Z12 1)⟩,⟨Z917,(R (R (R Z5168 u84 84) u109 109) u117 117),Z917,Z917⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5668 u100 100) u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6512,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z270,Z4583,Z7567,Z270⟩,⟨(R u7 Z1139 7),Z5279,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5772,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3390,Z6745,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z431 65),Z4943,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1349,Z5384,Z1349,Z1349⟩,⟨Z2404,Z5968,Z2404,Z2404⟩,⟨Z3663,Z6878,Z3663,Z3663⟩⟩,⟨⟨Z652,(R Z5071 u84 84),Z652,Z652⟩,⟨(R Z1605 u127 127),(R (R Z5484 u109 109) u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u99 Z2651 99),Z6200,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3866,Z7047,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4315,Z7309,(R (R u65 Z34 65) u67 67)⟩,⟨Z973,Z5194,Z973,Z973⟩,⟨(R Z1971 u110 110),(R Z5691 u100 100),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z3048 121),Z6572,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4645 u109 109) u127 127),Z7608,(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),(R Z5303 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2213 u35 35),(R Z5801 u127 127),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3458,Z6769,Z3458,Z3458⟩⟩,⟨⟨(R Z489 u76 76),(R Z4975 u117 117),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1389,(R Z5404 u117 117),Z1389,Z1389⟩,⟨(R (R Z2451 u109 109) u127 127),Z6014,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3715,Z6901,Z3715,Z3715⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5091 u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1704 65),(R Z5521 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6276,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z4088,Z7102,Z4088,Z4088⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4380,Z7491,(R u65 Z68 65)⟩,⟨Z1049,(R Z5218 u117 117),Z1049,Z1049⟩,⟨(R u71 Z2013 71),(R Z5717 u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u64 Z3221 64),Z6672,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4707 u127 127),Z7692,(R u71 Z332 71)⟩,⟨(R u57 Z1242 57),Z5331,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u12 Z2246 12),(R Z5826 u109 109),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3534,Z6813,Z3534,Z3534⟩⟩,⟨⟨(R u12 Z549 12),Z5016,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u96 Z1421 96),(R Z5444 u100 100),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u121 Z2535 121),Z6084,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3778,Z6948,Z3778,Z3778⟩⟩,⟨⟨Z811,(R (R Z5114 u84 84) u127 127),Z811,Z811⟩,⟨(R Z1761 u100 100),Z5544,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u120 Z2908 120),Z6384,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨(R Z4164 u84 84),Z7158,(R Z4164 u84 84),(R Z4164 u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z191 u67 67) u76 76) u84 84) u100 100),(R (R Z4483 u100 100) u109 109),Z7518,(R (R (R (R Z191 u67 67) u76 76) u84 84) u100 100)⟩,⟨Z1105,(R (R Z5254 u100 100) u117 117),Z1105,Z1105⟩,⟨(R u120 Z2070 120),(R Z5742 u127 127),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3341,Z6721,Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4915 u84 84),Z7760,(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5364,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2269,(R Z5852 u127 127),Z2269,Z2269⟩,⟨Z3594,Z6840,Z3594,Z3594⟩⟩,⟨⟨Z606,Z5049,Z606,Z606⟩,⟨(R Z1497 u94 94),Z5464,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u116 Z2599 116),Z6136,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3825,Z6988,Z3825,Z3825⟩⟩,⟨⟨Z879,(R Z5148 u84 84),Z879,Z879⟩,⟨(R (R Z1842 u35 35) u52 52),Z5579,(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨(R u121 Z2950 121),Z6436,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4211,Z7219,Z4211,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4280,Z7262,(R u1 Z17 1)⟩,⟨Z940,(R Z5173 u84 84),Z940,Z940⟩,⟨Z1931,(R Z5673 u100 100),Z1931,Z1931⟩,⟨(R u57 Z3019 57),Z6524,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z289,(R Z4592 u109 109),Z7582,Z289⟩,⟨(R u7 Z1146 7),(R Z5286 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2166,Z5781,Z2166,Z2166⟩,⟨Z3433,Z6751,Z3433,Z3433⟩⟩,⟨⟨(R u12 Z453 12),(R Z4948 u117 117),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1365,(R Z5389 u127 127),Z1365,Z1365⟩,⟨Z2415,Z5980,Z2415,Z2415⟩,⟨Z3674,Z6887,Z3674,Z3674⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z5077 u84 84),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z5489,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6218,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3881,Z7055,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4336,Z7322,(R u1 Z39 1)⟩,⟨Z981,(R Z5200 u109 109),Z981,Z981⟩,⟨(R Z1975 u110 110),(R Z5696 u100 100),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z3069 u127 127),Z6588,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4660 u117 117),Z7633,(R u7 Z315 7)⟩,⟨(R Z1203 u32 32),(R Z5312 u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2222,(R Z5807 u117 117),Z2222,Z2222⟩,⟨Z3503,Z6795,Z3503,Z3503⟩⟩,⟨⟨(R u12 Z499 12),(R Z4992 u100 100),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1393,Z5410,Z1393,Z1393⟩,⟨Z2459,Z6030,Z2459,Z2459⟩,⟨Z3722,Z6909,Z3722,Z3722⟩⟩,⟨⟨(R u71 Z742 71),(R Z5095 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1726,(R Z5525 u100 100),Z1726,Z1726⟩,⟨(R u126 Z2816 126),Z6350,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4113,Z7114,Z4113,Z4113⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4388,Z7497,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1073 u117 117),Z5224,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5723,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6688,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4720 u117 117) u127 127),Z7708,(R u7 Z337 7)⟩,⟨(R u121 Z1270 121),(R Z5339 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u12 Z2251 12),(R (R Z5833 u109 109) u117 117),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3551,Z6818,Z3551,Z3551⟩⟩,⟨⟨(R u12 Z556 12),(R Z5021 u109 109),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5449 u100 100),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u121 Z2548 121),Z6104,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3784,Z6953,Z3784,Z3784⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5130 u84 84) u100 100) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1805 99),(R Z5560 u109 109),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6400,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,⟨(R (R Z4173 u84 84) u117 117),Z7176,(R (R Z4173 u84 84) u117 117),(R (R Z4173 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4523 u109 109),Z7526,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,Z5259,Z1114,Z1114⟩,⟨Z2083,(R Z5752 u127 127),Z2083,Z2083⟩,⟨Z3359,Z6726,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z392 1),Z4921,Z7772,(R u1 Z392 1)⟩,⟨Z1316,Z5371,Z1316,Z1316⟩,⟨(R Z2289 u100 100),(R Z5858 u117 117),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3608,Z6845,Z3608,Z3608⟩⟩,⟨⟨Z620,(R Z5057 u84 84),Z620,Z620⟩,⟨Z1566,Z5468,Z1566,Z1566⟩,⟨Z2613,Z6152,Z2613,Z2613⟩,⟨Z3837,Z7010,Z3837,Z3837⟩⟩,⟨⟨Z897,(R Z5152 u84 84),Z897,Z897⟩,⟨Z1876,(R Z5653 u100 100),Z1876,Z1876⟩,⟨(R u121 Z2954 121),Z6456,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4228,Z7227,Z4228,Z4228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4291,Z7268,(R u65 Z22 65)⟩,⟨Z958,(R Z5181 u84 84),Z958,Z958⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5678 u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3029 57),Z6538,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z293,(R Z4623 u109 109),Z7589,Z293⟩,⟨(R u71 Z1161 71),Z5292,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2185 u110 110),(R Z5788 u127 127),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3443,Z6755,Z3443,Z3443⟩⟩,⟨⟨Z473,Z4955,Z473,Z473⟩,⟨Z1373,(R (R Z5393 u109 109) u117 117),Z1373,Z1373⟩,⟨Z2425,Z5990,Z2425,Z2425⟩,⟨Z3690,Z6891,Z3690,Z3690⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5081 u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5495 u117 117),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6232,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z4060,Z7085,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4344,Z7334,(R u1 Z44 1)⟩,⟨(R Z994 u52 52),(R Z5204 u117 117),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R u7 Z1986 7),(R (R Z5703 u100 100) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 Z3117 116),Z6610,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4672 u127 127),Z7646,(R u71 Z320 71)⟩,⟨(R u120 Z1212 120),Z5318,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u99 Z2230 99),(R (R Z5813 u117 117) u127 127),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3512,Z6800,Z3512,Z3512⟩⟩,⟨⟨Z535,(R (R Z5001 u100 100) u127 127),Z535,Z535⟩,⟨Z1398,(R Z5417 u127 127),Z1398,Z1398⟩,⟨(R u80 Z2489 80),Z6046,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3738,Z6918,Z3738,Z3738⟩⟩,⟨⟨(R u71 Z749 71),(R Z5100 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,(R Z5530 u100 100),Z1744,Z1744⟩,⟨Z2837,Z6360,Z2837,Z2837⟩,⟨(R Z4123 u84 84),Z7132,(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4400,Z7502,(R u12 Z158 12)⟩,⟨Z1077,(R Z5231 u117 117),Z1077,Z1077⟩,⟨Z2031,(R Z5727 u109 109),Z2031,Z2031⟩,⟨Z3320,Z6700,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z344 7),(R Z4905 u84 84),Z7740,(R u7 Z344 7)⟩,⟨(R u121 Z1277 121),(R (R Z5355 u100 100) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2255 12),(R Z5839 u117 117),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3568,Z6828,Z3568,Z3568⟩⟩,⟨⟨(R u12 Z566 12),(R Z5029 u109 109),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5454,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6116,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3803,Z6965,Z3803,Z3803⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5136 u84 84) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u100 100),(R (R Z5565 u109 109) u127 127),(R (R u99 (R Z1815 u67 67) 99) u100 100),(R (R u99 (R Z1815 u67 67) 99) u100 100)⟩,⟨(R u57 Z2939 57),Z6410,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4184 u84 84),Z7185,(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4539 u117 117),Z7535,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1124 u94 94),Z5266,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2112 121),Z5759,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3376,Z6735,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z415 65),(R Z4929 u109 109),Z7834,(R u65 Z415 65)⟩,⟨(R Z1336 u94 94),Z5375,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z5865 u117 117) u127 127),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3613,Z6857,Z3613,Z3613⟩⟩,⟨⟨Z626,(R Z5062 u84 84),Z626,Z626⟩,⟨(R Z1577 u32 32),Z5474,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u116 Z2640 116),Z6160,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3854,Z7030,Z3854,Z3854⟩⟩,⟨⟨Z909,(R Z5158 u84 84),Z909,Z909⟩,⟨Z1893,(R Z5658 u100 100),Z1893,Z1893⟩,⟨(R u121 Z2958 121),Z6476,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4236,Z7233,Z4236,Z4236⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4256,Z7247,(R u1 Z7 1)⟩,⟨(R Z914 u84 84),(R (R Z5165 u84 84) u109 109),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1919 u109 109),(R Z5665 u100 100),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2963 121),Z6496,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z267,Z4564,Z7557,Z267⟩,⟨(R u7 Z1132 7),Z5275,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,Z5768,Z2136,Z2136⟩,⟨Z3385,Z6742,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z427 65),(R Z4940 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R Z5381 u127 127),Z1341,Z1341⟩,⟨(R (R Z2320 u46 46) u61 61),Z5958,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3656,Z6873,Z3656,Z3656⟩⟩,⟨⟨(R Z649 u109 109),(R Z5067 u84 84),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u96 Z1582 96),(R Z5480 u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u116 (R u99 Z2647 99) 116),Z6188,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,⟨Z3862,Z7042,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4308,Z7283,(R u65 Z31 65)⟩,⟨(R Z969 u67 67),(R (R (R Z5189 u84 84) u117 117) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1957,(R (R (R Z5686 u100 100) u109 109) u127 127),Z1957,Z1957⟩,⟨(R u57 Z3034 57),Z6560,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z298,(R (R Z4636 u109 109) u117 117),Z7596,Z298⟩,⟨(R u71 Z1171 71),(R Z5299 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2196,Z5797,Z2196,Z2196⟩,⟨Z3451,Z6763,Z3451,Z3451⟩⟩,⟨⟨Z486,Z4964,Z486,Z486⟩,⟨Z1385,(R Z5399 u117 117),Z1385,Z1385⟩,⟨(R (R Z2448 u109 109) u127 127),Z6008,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3710,Z6897,Z3710,Z3710⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5087 u84 84) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5504 u117 117),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6256,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4076 u100 100),Z7097,(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4368 u127 127),Z7367,(R u65 Z65 65)⟩,⟨Z1038,(R Z5214 u109 109),Z1038,Z1038⟩,⟨(R u71 Z2007 71),(R Z5713 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6658,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4695 u117 117),Z7686,(R u71 Z326 71)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z5323 u117 117),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2243,(R (R Z5822 u109 109) u127 127),Z2243,Z2243⟩,⟨Z3525,Z6808,Z3525,Z3525⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z5012,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1409,Z5429,Z1409,Z1409⟩,⟨(R u57 Z2512 57),Z6064,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3763,Z6923,Z3763,Z3763⟩⟩,⟨⟨(R u96 (R u80 Z800 80) 96),(R Z5108 u84 84),(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨Z1758,(R Z5541 u127 127),Z1758,Z1758⟩,⟨(R u120 Z2858 120),Z6370,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨(R Z4132 u84 84),Z7146,(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z4420 u127 127),Z7513,(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5251 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2055 u56 56),Z5736,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3328,Z6718,Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4912 u84 84),Z7754,(R u80 (R u71 Z365 71) 80)⟩,⟨Z1290,(R Z5361 u100 100),Z1290,Z1290⟩,⟨(R u12 Z2260 12),(R Z5846 u127 127),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3589,Z6834,Z3589,Z3589⟩⟩,⟨⟨(R (R u12 Z572 12) u16 16),(R Z5041 u127 127),(R (R u12 Z572 12) u16 16),(R (R u12 Z572 12) u16 16)⟩,⟨Z1487,(R Z5460 u117 117),Z1487,Z1487⟩,⟨(R u116 Z2590 116),Z6128,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3822,Z6982,Z3822,Z3822⟩⟩,⟨⟨Z864,(R (R Z5144 u84 84) u117 117),Z864,Z864⟩,⟨Z1833,(R Z5571 u127 127),Z1833,Z1833⟩,⟨(R u57 Z2947 57),Z6430,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4196,Z7211,Z4196,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4275,Z7254,(R u1 Z13 1)⟩,⟨Z926,(R (R Z5170 u84 84) u109 109),Z926,Z926⟩,⟨Z1924,(R Z5670 u100 100),Z1924,Z1924⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6516,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z285,Z4584,Z7568,Z285⟩,⟨(R u7 Z1141 7),Z5283,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5773 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3425,Z6747,Z3425,Z3425⟩⟩,⟨⟨Z436,(R Z4944 u109 109),Z436,Z436⟩,⟨Z1358,Z5385,Z1358,Z1358⟩,⟨Z2407,Z5974,Z2407,Z2407⟩,⟨Z3668,Z6880,Z3668,Z3668⟩⟩,⟨⟨Z657,(R (R Z5072 u84 84) u127 127),Z657,Z657⟩,⟨(R u96 Z1637 96),(R Z5486 u109 109),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u99 Z2655 99),Z6202,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3868,Z7048,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z35,Z4316,Z7314,Z35⟩,⟨Z975,(R Z5196 u100 100),Z975,Z975⟩,⟨(R Z1972 u110 110),(R (R Z5692 u100 100) u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z3058 121),Z6580,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4648 u109 109) u127 127),Z7609,(R u7 Z311 7)⟩,⟨Z1177,Z5305,Z1177,Z1177⟩,⟨(R u99 Z2217 99),Z5802,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3488,Z6775,Z3488,Z3488⟩⟩,⟨⟨(R Z490 u76 76),Z4977,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1390,Z5406,Z1390,Z1390⟩,⟨(R Z2452 u127 127),Z6016,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3716,Z6903,Z3716,Z3716⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5092 u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1712,(R Z5522 u100 100),Z1712,Z1712⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6280,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨(R Z4092 u109 109),Z7103,(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4383,Z7492,(R u65 Z69 65)⟩,⟨Z1051,Z5220,Z1051,Z1051⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5718,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z3231,Z6674,Z3231,Z3231⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4715 u117 117),Z7693,(R u71 (R Z333 u67 67) 71)⟩,⟨(R u57 Z1248 57),Z5333,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2247,(R (R Z5827 u109 109) u127 127),Z2247,Z2247⟩,⟨Z3545,Z6814,Z3545,Z3545⟩⟩,⟨⟨(R u12 Z550 12),(R Z5017 u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1424,(R Z5445 u100 100),Z1424,Z1424⟩,⟨(R u121 Z2541 121),Z6086,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3780,Z6949,Z3780,Z3780⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5127 u84 84) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u100 100),(R Z5547 u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6386,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨(R Z4167 u84 84),Z7159,(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u76 76) u84 84) u100 100),(R Z4495 u100 100),Z7522,(R (R (R (R Z192 u67 67) u76 76) u84 84) u100 100)⟩,⟨Z1106,(R Z5256 u100 100),Z1106,Z1106⟩,⟨(R u120 Z2072 120),Z5745,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3351,Z6722,Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4917 u84 84) u117 117),Z7762,(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1312 u58 58),(R Z5365 u109 109),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2271,(R Z5853 u117 117),Z2271,Z2271⟩,⟨Z3595,Z6842,Z3595,Z3595⟩⟩,⟨⟨Z609,(R Z5052 u117 117),Z609,Z609⟩,⟨(R Z1498 u94 94),(R Z5465 u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u116 Z2602 116),Z6138,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3830,Z6993,Z3830,Z3830⟩⟩,⟨⟨Z882,(R (R Z5149 u84 84) u109 109),Z882,Z882⟩,⟨(R (R Z1843 u35 35) u52 52),(R Z5582 u117 117),(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u121 Z2951 121),Z6440,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4216,Z7222,Z4216,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4283 u109 109),Z7264,(R u1 Z18 1)⟩,⟨Z941,(R (R Z5174 u84 84) u117 117),Z941,Z941⟩,⟨Z1937,(R Z5674 u100 100),Z1937,Z1937⟩,⟨(R u57 Z3020 57),Z6532,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z290,Z4595,Z7584,Z290⟩,⟨(R u7 Z1148 7),(R Z5287 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2171,(R Z5782 u127 127),Z2171,Z2171⟩,⟨Z3437,Z6752,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z456 12),Z4950,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1369,(R Z5390 u109 109),Z1369,Z1369⟩,⟨Z2417,Z5984,Z2417,Z2417⟩,⟨Z3675,Z6888,Z3675,Z3675⟩⟩,⟨⟨(R u80 Z679 80),(R Z5078 u84 84),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5490 u117 117),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u116 Z2694 116),Z6220,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨(R Z4052 u84 84),Z7082,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4339 u109 109),Z7329,(R u1 Z40 1)⟩,⟨Z982,Z5201,Z982,Z982⟩,⟨(R Z1976 u110 110),(R (R Z5697 u100 100) u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3071,Z6592,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z316 7),Z4667,Z7639,(R u7 Z316 7)⟩,⟨(R Z1205 u56 56),(R Z5315 u100 100),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u99 Z2223 99),Z5809,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3505,Z6796,Z3505,Z3505⟩⟩,⟨⟨(R u12 Z500 12),(R Z4996 u100 100),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1394,(R Z5411 u127 127),Z1394,Z1394⟩,⟨(R u64 Z2462 64),Z6032,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3733,Z6911,Z3733,Z3733⟩⟩,⟨⟨(R u71 Z745 71),(R Z5096 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1729,(R Z5526 u100 100),Z1729,Z1729⟩,⟨(R u126 Z2818 126),Z6352,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4116,Z7118,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4391 u109 109),Z7498,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1074 u117 117),(R Z5227 u109 109),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5724 u127 127),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6690,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4731 u127 127),Z7723,(R u7 Z338 7)⟩,⟨(R u121 Z1271 121),(R Z5352 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u12 Z2252 12),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3563,Z6819,Z3563,Z3563⟩⟩,⟨⟨(R u12 Z560 12),Z5023,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1447,(R (R Z5450 u100 100) u117 117),Z1447,Z1447⟩,⟨(R Z2556 u117 117),Z6106,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3786,Z6955,Z3786,Z3786⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5131 u84 84) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1808 99),(R Z5561 u109 109),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6404,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨(R (R Z4175 u84 84) u117 117),Z7179,(R (R Z4175 u84 84) u117 117),(R (R Z4175 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4528,Z7527,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1115,(R Z5260 u109 109),Z1115,Z1115⟩,⟨(R u57 Z2086 57),(R Z5753 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3372,Z6727,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z398 1),Z4926,Z7808,(R u1 Z398 1)⟩,⟨Z1317,(R Z5372 u127 127),Z1317,Z1317⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z5859 u117 117) u127 127),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3609,Z6847,Z3609,Z3609⟩⟩,⟨⟨Z621,(R Z5058 u84 84),Z621,Z621⟩,⟨Z1568,(R Z5469 u117 117),Z1568,Z1568⟩,⟨(R (R Z2634 u35 35) u52 52),Z6154,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,⟨Z3839,Z7015,Z3839,Z3839⟩⟩,⟨⟨Z899,(R (R Z5153 u84 84) u117 117),Z899,Z899⟩,⟨Z1879,(R Z5654 u100 100),Z1879,Z1879⟩,⟨(R u121 Z2955 121),Z6460,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4231,Z7229,Z4231,Z4231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4292,Z7269,(R u65 Z23 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z5182 u84 84) u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5679 u100 100) u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3030 57),Z6548,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z294,(R Z4624 u109 109),Z7591,Z294⟩,⟨(R u71 Z1163 71),(R Z5294 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2186,(R Z5789 u109 109),Z2186,Z2186⟩,⟨Z3445,Z6758,Z3445,Z3445⟩⟩,⟨⟨Z476,Z4956,Z476,Z476⟩,⟨Z1375,(R Z5395 u109 109),Z1375,Z1375⟩,⟨Z2426,Z5992,Z2426,Z2426⟩,⟨Z3691,Z6892,Z3691,Z3691⟩⟩,⟨⟨Z705,(R Z5082 u84 84),Z705,Z705⟩,⟨(R u65 Z1692 65),Z5497,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2735,Z6240,Z2735,Z2735⟩,⟨Z4063,Z7087,Z4063,Z4063⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4355 u117 117),Z7340,(R u1 Z45 1)⟩,⟨(R Z995 u52 52),Z5206,(R Z995 u52 52),(R Z995 u52 52)⟩,⟨(R u7 Z1987 7),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3120 u128 128),Z6614,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z4675,Z7647,(R u71 Z321 71)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z5319 u109 109),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u99 Z2232 99),(R Z5816 u127 127),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3517,Z6802,Z3517,Z3517⟩⟩,⟨⟨Z538,Z5002,Z538,Z538⟩,⟨(R u12 Z1402 12),(R Z5419 u100 100),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u80 Z2498 80),Z6048,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3739,Z6919,Z3739,Z3739⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5101 u84 84) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,(R (R Z5531 u100 100) u127 127),Z1746,Z1746⟩,⟨Z2839,Z6362,Z2839,Z2839⟩,⟨(R Z4124 u84 84),Z7133,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4404,Z7503,(R u12 Z159 12)⟩,⟨Z1079,Z5233,Z1079,Z1079⟩,⟨Z2041,(R Z5730 u109 109),Z2041,Z2041⟩,⟨Z3322,Z6708,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z361 71),(R Z4906 u84 84),Z7742,(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),(R Z5356 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2256,Z5841,Z2256,Z2256⟩,⟨Z3569,Z6829,Z3569,Z3569⟩⟩,⟨⟨(R (R u12 Z567 12) u16 16),(R Z5034 u109 109),(R (R u12 Z567 12) u16 16),(R (R u12 Z567 12) u16 16)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5455,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6118,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3805,Z6972,Z3805,Z3805⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5137 u84 84) u100 100) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u100 100),Z5566,(R (R u99 (R Z1816 u67 67) 99) u100 100),(R (R u99 (R Z1816 u67 67) 99) u100 100)⟩,⟨(R u57 Z2940 57),Z6412,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4187 u84 84) u127 127),Z7203,(R (R Z4187 u84 84) u127 127),(R (R Z4187 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4548,Z7540,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5267 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2117 121),(R Z5760 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3378,Z6737,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z418 65),Z4931,Z7836,(R u65 Z418 65)⟩,⟨(R Z1337 u94 94),Z5376,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2310,(R Z5868 u127 127),Z2310,Z2310⟩,⟨Z3620,Z6858,Z3620,Z3620⟩⟩,⟨⟨Z628,(R Z5063 u84 84),Z628,Z628⟩,⟨(R Z1578 u32 32),Z5475,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u116 (R u99 Z2642 99) 116),Z6168,(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,⟨Z3858,Z7037,Z3858,Z3858⟩⟩,⟨⟨Z910,(R Z5159 u84 84),Z910,Z910⟩,⟨Z1894,(R (R Z5659 u100 100) u117 117),Z1894,Z1894⟩,⟨(R u121 Z2959 121),Z6478,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4240 u117 117),Z7234,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4260,Z7249,(R u1 Z10 1)⟩,⟨Z915,(R (R Z5166 u84 84) u109 109),Z915,Z915⟩,⟨(R Z1920 u117 117),(R Z5666 u100 100),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2964 121),Z6500,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z268,Z4567,Z7561,Z268⟩,⟨(R u7 Z1135 7),(R Z5276 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2138,Z5769,Z2138,Z2138⟩,⟨Z3386,Z6743,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z428 65),Z4941,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1346,(R Z5382 u109 109),Z1346,Z1346⟩,⟨Z2401,Z5960,Z2401,Z2401⟩,⟨Z3658,Z6874,Z3658,Z3658⟩⟩,⟨⟨(R Z650 u109 109),(R Z5068 u84 84),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u96 Z1584 96),(R Z5481 u109 109),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u116 Z2648 116),Z6192,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3863,Z7043,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4311 u127 127),Z7289,(R u65 Z32 65)⟩,⟨Z971,(R (R Z5192 u84 84) u127 127),Z971,Z971⟩,⟨Z1963,(R Z5687 u100 100),Z1963,Z1963⟩,⟨(R u121 Z3046 121),Z6566,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4643 u109 109),Z7604,(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),Z5301,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2210 u35 35),(R Z5798 u117 117),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3454,Z6766,Z3454,Z3454⟩⟩,⟨⟨(R Z487 u76 76),(R Z4965 u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1387,Z5401,Z1387,Z1387⟩,⟨(R Z2449 u109 109),Z6010,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3712,Z6898,Z3712,Z3712⟩⟩,⟨⟨(R u7 Z723 7),(R Z5088 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5505 u117 117) u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6260,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4083,Z7099,Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4375 u100 100),Z7489,(R u65 Z66 65)⟩,⟨Z1044,Z5215,Z1044,Z1044⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5715,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u64 Z3219 64),Z6660,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4703,Z7689,(R u71 Z330 71)⟩,⟨Z1235,Z5325,Z1235,Z1235⟩,⟨Z2244,(R Z5823 u109 109),Z2244,Z2244⟩,⟨Z3527,Z6810,Z3527,Z3527⟩⟩,⟨⟨(R Z545 u67 67),(R Z5013 u109 109),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u12 Z1410 12),(R Z5430 u127 127),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u57 Z2515 57),Z6068,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3775,Z6946,Z3775,Z3775⟩⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R (R Z5111 u84 84) u117 117),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨(R Z1759 u100 100),Z5542,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6380,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4136 u84 84),Z7147,(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),(R Z4472 u100 100),Z7514,(R (R (R Z189 u67 67) u76 76) u100 100)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5252 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u120 Z2059 120),(R Z5737 u127 127),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3333,Z6719,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4913 u84 84) u109 109),Z7756,(R u71 Z366 71)⟩,⟨Z1302,(R (R Z5362 u100 100) u127 127),Z1302,Z1302⟩,⟨(R u12 Z2261 12),(R Z5848 u117 117),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3591,Z6835,Z3591,Z3591⟩⟩,⟨⟨Z599,Z5045,Z599,Z599⟩,⟨(R Z1495 u94 94),Z5462,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2596,Z6132,Z2596,Z2596⟩,⟨Z3823,Z6983,Z3823,Z3823⟩⟩,⟨⟨Z875,(R Z5146 u84 84),Z875,Z875⟩,⟨Z1836,Z5575,Z1836,Z1836⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6432,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4197,Z7212,Z4197,Z4197⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4276,Z7256,(R u1 Z15 1)⟩,⟨Z932,(R (R (R Z5171 u84 84) u109 109) u127 127),Z932,Z932⟩,⟨Z1925,(R (R Z5671 u100 100) u127 127),Z1925,Z1925⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6518,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z287,(R Z4587 u127 127),Z7569,Z287⟩,⟨(R u7 Z1143 7),(R Z5284 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5777,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3427,Z6748,Z3427,Z3427⟩⟩,⟨⟨Z440,Z4946,Z440,Z440⟩,⟨Z1363,(R Z5386 u117 117),Z1363,Z1363⟩,⟨Z2412,Z5976,Z2412,Z2412⟩,⟨Z3670,Z6884,Z3670,Z3670⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5073 u84 84),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R (R Z5487 u109 109) u127 127),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u99 Z2656 99),Z6212,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3875,Z7049,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4323 u100 100),Z7316,(R u1 Z36 1)⟩,⟨Z976,Z5198,Z976,Z976⟩,⟨Z1973,(R Z5693 u100 100),Z1973,Z1973⟩,⟨(R u121 Z3059 121),Z6584,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z313 7),Z4652,Z7623,(R u7 Z313 7)⟩,⟨Z1182,(R Z5308 u117 117),Z1182,Z1182⟩,⟨Z2219,Z5805,Z2219,Z2219⟩,⟨Z3498,Z6793,Z3498,Z3498⟩⟩,⟨⟨(R Z492 u76 76),(R Z4978 u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1391,(R Z5407 u127 127),Z1391,Z1391⟩,⟨(R (R Z2453 u109 109) u127 127),Z6020,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3718,Z6905,Z3718,Z3718⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5093 u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1723,(R Z5523 u100 100),Z1723,Z1723⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6284,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z4096,Z7104,Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4384,Z7493,(R u65 Z70 65)⟩,⟨Z1070,(R Z5221 u127 127),Z1070,Z1070⟩,⟨(R u71 Z2018 71),Z5719,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3237 u61 61),Z6676,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z334,(R Z4716 u117 117),Z7696,Z334⟩,⟨(R u121 Z1265 121),(R Z5336 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u12 Z2249 12),(R Z5830 u109 109),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3546,Z6815,Z3546,Z3546⟩⟩,⟨⟨(R u12 Z554 12),Z5019,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u96 Z1427 96),(R Z5447 u100 100),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u121 Z2542 121),Z6092,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3782,Z6950,Z3782,Z3782⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5128 u84 84) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1763,(R Z5550 u127 127),Z1763,Z1763⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6388,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨(R Z4168 u84 84),Z7163,(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4508 u100 100),Z7523,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1108,(R (R Z5257 u100 100) u127 127),Z1108,Z1108⟩,⟨(R u120 Z2076 120),(R Z5748 u117 117),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3352,Z6723,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z370 71),(R Z4919 u84 84),Z7763,(R u71 Z370 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5366,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2274,Z5855,Z2274,Z2274⟩,⟨Z3596,Z6843,Z3596,Z3596⟩⟩,⟨⟨Z615,(R (R Z5053 u117 117) u127 127),Z615,Z615⟩,⟨Z1499,Z5466,Z1499,Z1499⟩,⟨Z2605,Z6148,Z2605,Z2605⟩,⟨Z3833,Z6995,Z3833,Z3833⟩⟩,⟨⟨Z885,(R Z5150 u84 84),Z885,Z885⟩,⟨(R Z1844 u52 52),(R (R Z5583 u117 117) u127 127),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2952 121),Z6448,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4220,Z7223,Z4220,Z4220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4284 u109 109),Z7266,(R u65 Z20 65)⟩,⟨Z942,(R Z5176 u84 84),Z942,Z942⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5675 u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z3021 57),Z6534,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z291,(R Z4608 u117 117),Z7587,Z291⟩,⟨(R u7 Z1149 7),(R Z5290 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2177,(R Z5784 u117 117),Z2177,Z2177⟩,⟨Z3439,Z6753,Z3439,Z3439⟩⟩,⟨⟨Z459,(R Z4951 u127 127),Z459,Z459⟩,⟨Z1370,(R Z5391 u109 109),Z1370,Z1370⟩,⟨Z2418,Z5986,Z2418,Z2418⟩,⟨Z3677,Z6889,Z3677,Z3677⟩⟩,⟨⟨(R u80 Z680 80),(R Z5079 u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1659,Z5492,Z1659,Z1659⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6222,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z4056,Z7083,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4340 u109 109),Z7332,(R u1 Z41 1)⟩,⟨Z984,Z5202,Z984,Z984⟩,⟨Z1977,(R Z5700 u100 100),Z1977,Z1977⟩,⟨(R (R Z3095 u52 52) u58 58),Z6600,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),Z4668,Z7643,(R u7 Z317 7)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5316,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u99 Z2224 99),(R Z5810 u127 127),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3508,Z6797,Z3508,Z3508⟩⟩,⟨⟨(R u12 Z503 12),(R Z4997 u100 100),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1396,(R Z5413 u117 117),Z1396,Z1396⟩,⟨Z2485,Z6036,Z2485,Z2485⟩,⟨Z3735,Z6912,Z3735,Z3735⟩⟩,⟨⟨(R u71 Z746 71),(R Z5097 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1735,(R Z5527 u100 100),Z1735,Z1735⟩,⟨Z2825,Z6356,Z2825,Z2825⟩,⟨(R Z4120 u127 127),Z7124,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4392 u109 109),Z7500,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1075 u117 117),Z5228,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2023 71),(R Z5725 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3318,Z6692,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z340 7),(R Z4732 u127 127),Z7727,(R u7 Z340 7)⟩,⟨(R u121 Z1274 121),(R Z5353 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2253,(R (R Z5837 u109 109) u127 127),Z2253,Z2253⟩,⟨Z3564,Z6824,Z3564,Z3564⟩⟩,⟨⟨(R u12 Z561 12),Z5024,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1461,(R Z5452 u100 100),Z1461,Z1461⟩,⟨Z2560,Z6108,Z2560,Z2560⟩,⟨Z3789,Z6958,Z3789,Z3789⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5132 u84 84) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u100 100),(R (R Z5562 u109 109) u117 117),(R (R u99 (R Z1813 u67 67) 99) u100 100),(R (R u99 (R Z1813 u67 67) 99) u100 100)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6406,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨(R (R Z4176 u84 84) u117 117),Z7180,(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4531,Z7530,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1121,Z5262,Z1121,Z1121⟩,⟨(R u57 Z2089 57),Z5754,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3373,Z6731,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z404 1),Z4927,Z7812,(R u1 Z404 1)⟩,⟨Z1322,Z5373,Z1322,Z1322⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5862 u127 127),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3610,Z6852,Z3610,Z3610⟩⟩,⟨⟨Z623,(R Z5059 u84 84),Z623,Z623⟩,⟨Z1569,(R Z5472 u127 127),Z1569,Z1569⟩,⟨(R Z2635 u52 52),Z6156,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3840,Z7022,Z3840,Z3840⟩⟩,⟨⟨Z907,(R (R Z5156 u84 84) u127 127),Z907,Z907⟩,⟨Z1885,(R Z5656 u100 100),Z1885,Z1885⟩,⟨(R u121 Z2956 121),Z6464,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4232,Z7230,Z4232,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4299 u117 117),Z7278,(R u65 Z28 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5185 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5680 u100 100) u109 109),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3031 57),Z6552,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z295,(R Z4627 u109 109),Z7592,Z295⟩,⟨(R u71 Z1165 71),Z5296,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2187 u110 110),(R Z5790 u109 109),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3446,Z6759,Z3446,Z3446⟩⟩,⟨⟨Z483,Z4957,Z483,Z483⟩,⟨Z1378,(R (R Z5396 u109 109) u127 127),Z1378,Z1378⟩,⟨Z2427,Z5996,Z2427,Z2427⟩,⟨Z3696,Z6893,Z3696,Z3696⟩⟩,⟨⟨(R u7 Z716 7),(R Z5083 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R Z5498 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2738,Z6244,Z2738,Z2738⟩,⟨Z4064,Z7091,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4356 u117 117),Z7354,(R u65 Z62 65)⟩,⟨(R Z996 u52 52),(R Z5207 u127 127),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R u7 Z1992 7),(R (R Z5707 u100 100) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6618,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4687,Z7649,(R u71 Z322 71)⟩,⟨(R u96 Z1222 96),Z5320,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u99 Z2233 99),(R Z5817 u109 109),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3519,Z6805,Z3519,Z3519⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5006,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1403,(R Z5423 u109 109),Z1403,Z1403⟩,⟨(R (R Z2501 u110 110) u128 128),Z6052,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3741,Z6920,Z3741,Z3741⟩⟩,⟨⟨(R u96 (R u80 Z787 80) 96),(R (R Z5103 u84 84) u100 100),(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨Z1755,(R Z5534 u109 109),Z1755,Z1755⟩,⟨(R Z2848 u56 56),Z6364,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R Z4127 u84 84),Z7134,(R Z4127 u84 84),(R Z4127 u84 84)⟩⟩⟩,⟨⟨⟨Z160,(R Z4408 u117 117),Z7504,Z160⟩,⟨Z1082,(R Z5234 u127 127),Z1082,Z1082⟩,⟨Z2052,(R (R Z5731 u109 109) u127 127),Z2052,Z2052⟩,⟨Z3323,Z6713,Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4907 u84 84),Z7743,(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 Z1280 121),(R Z5357 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u12 Z2257 12),(R Z5842 u127 127),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3570,Z6830,Z3570,Z3570⟩⟩,⟨⟨(R (R u12 Z569 12) u16 16),(R (R Z5035 u109 109) u127 127),(R (R u12 Z569 12) u16 16),(R (R u12 Z569 12) u16 16)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5456 u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6120,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3806,Z6974,Z3806,Z3806⟩⟩,⟨⟨(R u65 Z854 65),(R Z5138 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5567,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u57 Z2941 57),Z6416,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4188 u84 84) u127 127),Z7204,(R (R Z4188 u84 84) u127 127),(R (R Z4188 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4552 u127 127),Z7542,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1127 u94 94),Z5270,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2119 121),(R Z5761 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3380,Z6738,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z421 65),Z4935,Z7841,(R u65 Z421 65)⟩,⟨Z1338,Z5377,Z1338,Z1338⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5871 u117 117) u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3635,Z6859,Z3635,Z3635⟩⟩,⟨⟨Z631,(R Z5064 u84 84),Z631,Z631⟩,⟨Z1579,Z5476,Z1579,Z1579⟩,⟨(R u116 Z2643 116),Z6172,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3859,Z7039,Z3859,Z3859⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z5161 u84 84) u117 117),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1895,(R Z5661 u100 100),Z1895,Z1895⟩,⟨(R u121 Z2960 121),Z6480,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4247,Z7240,Z4247,Z4247⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34936 ok34936)
