import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s40545 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16510730430) (lf 7674638261661448142890) (lf 57349)) (node (lf 846764701413228684) (lf 1035922479140667403) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 103916399583387) (lf 9150485875051465343020) (lf 103916399583387) (lf 103916399583387)) (node (lf 1728659) (lf 936845487771353136) (lf 1728659) (lf 1728659))) (node (node (lf 9740205152082650513412) (lf 3195173) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 55528894275619) (lf 1035937872303685643) (lf 55528894275619) (lf 55528894275619)) (node (lf 141300197630113) (lf 7527136373262611120182) (lf 141300197630113) (lf 141300197630113)) (node (lf 12913148743045081579550) (lf 8781397851398063046664) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 2214731789) (lf 3375437) (lf 2214731789) (lf 2214731789)) (node (lf 6862972516324592599178) (lf 85767678656540) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535120453701) (lf 8633977051981774651456) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720846502) (lf 7674611223571009454092) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14563860617) (lf 3375485) (lf 14563860617) (lf 14563860617)) (node (lf 106114751783085) (lf 1035927976698888232) (lf 106114751783085) (lf 106114751783085)) (node (lf 51132727140365) (lf 1117015860944044118) (lf 51132727140365) (lf 51132727140365)) (node (lf 909393) (lf 7453376403172240179226) (lf 909393) (lf 909393)))) (node (node (node (lf 1204357) (lf 3482023) (lf 7969876242132420296752) (lf 1204357)) (node (lf 12819112095) (lf 128649974415371) (lf 12819112095) (lf 12819112095)) (node (lf 864795044787617948) (lf 9150620983040286703660) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 52232641372183) (lf 6124949611188743929864) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 42333143932933) (lf 3457325) (lf 42333143932933) (lf 42333143932933)) (node (lf 1368103) (lf 1117004865827602443) (lf 1368103) (lf 1368103)) (node (lf 15235326147) (lf 1008906378532274230) (lf 15235326147) (lf 15235326147)) (node (lf 140752589619408) (lf 7453340364479616499720) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 11879587985) (lf 3342681) (lf 11879587985) (lf 11879587985)) (node (lf 130304007577771) (lf 8486322014807327686684) (lf 130304007577771) (lf 130304007577771)) (node (lf 5973352521) (lf 9150611986836148224064) (lf 5973352521) (lf 5973352521)) (node (lf 8121000009) (lf 7674737328758622568468) (lf 8121000009) (lf 8121000009))) (node (node (lf 972878685320429704) (lf 819740903148535836) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12282388627) (lf 1008916274136809512) (lf 12282388627) (lf 12282388627)) (node (lf 936861435992506508) (lf 8486529217773582450784) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 111830139851395718072385586) (lf 7453250305681208459296) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1409359877) (lf 3211535) (lf 114361558089808) (lf 1409359877)) (node (lf 123705863954589) (lf 1116992772475125814) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575607) (lf 109956934729780) (lf 12953575607) (lf 12953575607)) (node (lf 136904298930377) (lf 7305577260705321746440) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 7527046280383705464964) (lf 3440955) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1035927981531652230) (lf 1035947767908483083) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13758931139) (lf 8634112154473037873206) (lf 13758931139) (lf 13758931139)) (node (lf 15504007363) (lf 6051198665889813790732) (lf 15504007363) (lf 15504007363))) (node (node (lf 12013756563) (lf 3473761) (lf 12013756563) (lf 12013756563)) (node (lf 1433647) (lf 1116978477548617756) (lf 1433647) (lf 1433647)) (node (lf 972888033719779464) (lf 9150566955237920948296) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 130307900137643) (lf 7010555464011580047382) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 120409073901723) (lf 94560953106443) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015777091751) (lf 1026940568519524392) (lf 105015777091751) (lf 105015777091751)) (node (lf 14027448519) (lf 765688910319009804) (lf 14027448519) (lf 14027448519)) (node (lf 7986798647) (lf 7969849213937586257956) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 11074183301) (lf 3195163) (lf 11074183301) (lf 11074183301)) (node (lf 2617548835) (lf 1035933476472012864) (lf 2617548835) (lf 2617548835)) (node (lf 175926222913568) (lf 1053962166686400564) (lf 175926222913568) (lf 175926222913568)) (node (lf 120410617757850) (lf 7969687068957837836296) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 1187975) (lf 3178821) (lf 1187975) (lf 1187975)) (node (lf 58827831877675) (lf 1117015860944044043) (lf 58827831877675) (lf 58827831877675)) (node (lf 47834058006599) (lf 1116994970223034426) (lf 47834058006599) (lf 47834058006599)) (node (lf 1062975421309026468) (lf 6493947545257412608012) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 10256632915856606773254) (lf 3457393) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819226795) (lf 1026915279751708712) (lf 12819226795) (lf 12819226795)) (node (lf 120410282221763) (lf 9150566957436944203852) (lf 120410282221763) (lf 120410282221763)) (node (lf 1067481769849749676) (lf 828752501724708890) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10477894764999764770828) (lf 126450682626059) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9076653869361651826838) (lf 1116987273641361452) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709085556937) (lf 101165808181280) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007723) (lf 972878685722574886) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 548869) (lf 17249018081) (lf 8781541985277836836906) (lf 548869)) (node (lf 2214846491) (lf 1116987274916986924) (lf 2214846491) (lf 2214846491)) (node (lf 102816351084699) (lf 1026915279752052780) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564352149) (lf 118759604838488) (lf 14564352149) (lf 14564352149))) (node (node (lf 1138699) (lf 3227943) (lf 1138699) (lf 1138699)) (node (lf 29140078338053) (lf 1117002667811340360) (lf 29140078338053) (lf 29140078338053)) (node (lf 9445602264933595480224) (lf 8412580088802280210486) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 53332689952801) (lf 828759097586614280) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 3288473609) (lf 3539277) (lf 3288473609) (lf 3288473609)) (node (lf 8633913991695749628042) (lf 1035913683047612444) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933703852103) (lf 9150503900445091135552) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870067985174806694) (lf 909828289194442764) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14563942549) (lf 3473789) (lf 14563942549) (lf 14563942549)) (node (lf 97318457409680) (lf 1008908577555300392) (lf 97318457409680) (lf 97318457409680)) (node (lf 12249052440094493409292) (lf 1117019159478976598) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 202317522141232) (lf 6125057710773940551712) (lf 202317522141232) (lf 202317522141232)))) (node (node (node (lf 1204359) (lf 3178761) (lf 891817192172601406) (lf 1204359)) (node (lf 855771900802187414) (lf 900819990092513334) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 35738356244511) (lf 1008906378532012084) (lf 35738356244511) (lf 35738356244511)) (node (lf 66526963769431) (lf 7010393326728413020168) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 81000833945388945089052676) (lf 3309873) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 56628540203047) (lf 125353654517846) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161633475) (lf 8265123229802647207990) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214162190496) (lf 7674737322161552801800) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 1204243) (lf 3473755) (lf 1204243) (lf 1204243)) (node (lf 130303739125901) (lf 9150449837458353291292) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455614661) (lf 8043699260418551283784) (lf 114912455614661) (lf 114912455614661)) (node (lf 991273) (lf 7969930269934786052116) (lf 991273) (lf 991273))) (node (node (lf 32437539397651) (lf 918820095219302428) (lf 32437539397651) (lf 32437539397651)) (node (lf 1387172460461703204) (lf 112155958018088) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1695823) (lf 9150639026026098540640) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 7305766425083811184672) (lf 1859795) (lf 1859795)))) (node (node (node (lf 2483134469) (lf 3326223) (lf 7674737355146901635140) (lf 2483134469)) (node (lf 10805813393) (lf 1026922976333217803) (lf 10805813393) (lf 10805813393)) (node (lf 105015911309471) (lf 1053952271081603124) (lf 105015911309471) (lf 105015911309471)) (node (lf 1794139) (lf 666607517949919240) (lf 1794139) (lf 1794139))) (node (node (lf 139271) (lf 3162431) (lf 139271) (lf 139271)) (node (lf 2751782949) (lf 1117012562409111563) (lf 2751782949) (lf 2751782949)) (node (lf 125907840344261) (lf 9150449853951027707962) (lf 125907840344261) (lf 125907840344261)) (node (lf 8634112179769926238370) (lf 828743704692031500) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 29139004465171) (lf 3457381) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449485359) (lf 8412724189696705167388) (lf 7449485359) (lf 7449485359)) (node (lf 50033081294923) (lf 9150593976835685220424) (lf 50033081294923) (lf 50033081294923)) (node (lf 129207851638955) (lf 891813891356016662) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 8043618172539944263818) (lf 102263909990440) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 135802102669479) (lf 1026943867054456872) (lf 135802102669479) (lf 135802102669479)) (node (lf 16040714439) (lf 936825696159399948) (lf 16040714439) (lf 16040714439)) (node (lf 16712130743) (lf 7305676356389798494246) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 73735) (lf 3326235) (lf 73735) (lf 73735)) (node (lf 11476967587) (lf 1116998269764829248) (lf 11476967587) (lf 11476967587)) (node (lf 106115691389105) (lf 1053965465221333044) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241869853) (lf 7305631303900850290696) (lf 6241869853) (lf 6241869853))) (node (node (lf 1302667) (lf 3162439) (lf 1302667) (lf 1302667)) (node (lf 90068884478223274941366282) (lf 1117018060974129252) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98531217785703672605851654) (lf 9150566947541339553850) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927719) (lf 7305631306099873546252) (lf 7449927719) (lf 7449927719))) (node (node (lf 12282159251) (lf 3359091) (lf 12282159251) (lf 12282159251)) (node (lf 16040583343) (lf 109955995041832) (lf 16040583343) (lf 16040583343)) (node (lf 129207314800843) (lf 9150593979034708475980) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960495) (lf 7305658335394219212826) (lf 7449960495) (lf 7449960495))) (node (node (lf 10478164980977407000588) (lf 136347495235595) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16711622839) (lf 8486322023603420708908) (lf 16711622839) (lf 16711622839)) (node (lf 1008921229322191048) (lf 101166210785318) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 208915397509212) (lf 7453376409769309945894) (lf 208915397509212) (lf 208915397509212))))) (node (node (node (node (lf 286731) (lf 3187075) (lf 909828291610361904) (lf 286731)) (node (lf 2080595991) (lf 105557411659787) (lf 2080595991) (lf 2080595991)) (node (lf 846779546229620890) (lf 8412697176895033917484) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14497235092) (lf 936859781019861066) (lf 14497235092) (lf 14497235092))) (node (node (lf 614411) (lf 3457321) (lf 614411) (lf 614411)) (node (lf 125905692565667) (lf 981896878281670732) (lf 125905692565667) (lf 125905692565667)) (node (lf 4765294659) (lf 8043681236124437119030) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738600517712) (lf 7674638242969750470664) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 5436219409) (lf 3260753) (lf 5436219409) (lf 5436219409)) (node (lf 24741897609229) (lf 918820090991247388) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166964745) (lf 8265123235300205346880) (lf 48933166964745) (lf 48933166964745)) (node (lf 991335) (lf 6272640663966070390804) (lf 991335) (lf 991335))) (node (node (lf 12416458889) (lf 9060401163) (lf 12416458889) (lf 12416458889)) (node (lf 1466419) (lf 105558888153128) (lf 1466419) (lf 1466419)) (node (lf 130305886871749) (lf 8634085152666482901082) (lf 130305886871749) (lf 130305886871749)) (node (lf 1007735) (lf 6272640670563140157472) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1335435) (lf 3293449) (lf 936856486981271620) (lf 1335435)) (node (lf 53328528777233) (lf 981884783385329718) (lf 53328528777233) (lf 53328528777233)) (node (lf 34638576148511) (lf 900822184887795764) (lf 34638576148511) (lf 34638576148511)) (node (lf 1549304248486510664) (lf 7674476113383164837896) (lf 1549304248486510664) (lf 1549304248486510664))) (node (node (lf 112709673787525) (lf 3473717) (lf 112709673787525) (lf 112709673787525)) (node (lf 88859811120685952419553286) (lf 136347495612423) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 55530505183301) (lf 9150566945342316298294) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181492323) (lf 7674755336560062316552) (lf 7181492323) (lf 7181492323))) (node (node (lf 1812127763) (lf 3211615) (lf 1812127763) (lf 1812127763)) (node (lf 103915460010125) (lf 8265042150715703230492) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912455614601) (lf 1008916274136924232) (lf 114912455614601) (lf 114912455614601)) (node (lf 58830516477995) (lf 6125039690877872898070) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 85231410240267290920763402) (lf 1026906486276390940) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1499191) (lf 1035940071326973992) (lf 1499191) (lf 1499191)) (node (lf 7449747535) (lf 9150639029324633423974) (lf 7449747535) (lf 7449747535)) (node (lf 991349) (lf 6494001601647080685604) (lf 991349) (lf 991349)))) (node (node (node (lf 4630814725) (lf 3326229) (lf 7969930297422576746566) (lf 4630814725)) (node (lf 123705863938193) (lf 1116994970222805003) (lf 123705863938193) (lf 123705863938193)) (node (lf 12819292335) (lf 1008918473160097844) (lf 12819292335) (lf 12819292335)) (node (lf 50033349713947) (lf 7305586267904576503816) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 253963) (lf 3350935) (lf 253963) (lf 253963)) (node (lf 26940786647049) (lf 1026943867054456843) (lf 26940786647049) (lf 26940786647049)) (node (lf 125907571875973) (lf 8265042167208377647162) (lf 125907571875973) (lf 125907571875973)) (node (lf 13134604253569890156580) (lf 7453151215494289850380) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 10537312403) (lf 3457387) (lf 10537312403) (lf 10537312403)) (node (lf 4228243495) (lf 9150611967044938924060) (lf 4228243495) (lf 4228243495)) (node (lf 58829979623499) (lf 8634112164368642523208) (lf 58829979623499) (lf 58829979623499)) (node (lf 1062978719843958954) (lf 7674737329858134196246) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 18143888236565) (lf 112155286634507) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015642742935) (lf 1035953265466703912) (lf 105015642742935) (lf 105015642742935)) (node (lf 53331750395977) (lf 936831193717538838) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 7305703377987562766374) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1122439) (lf 3473693) (lf 1122439) (lf 1122439)) (node (lf 12013854883) (lf 109960223178824) (lf 12013854883) (lf 12013854883)) (node (lf 141300197744817) (lf 1117018059967332404) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332690034775) (lf 6272631650169745866760) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1433735) (lf 3293511) (lf 1433735) (lf 1433735)) (node (lf 129204361732267) (lf 1117019159478976523) (lf 129204361732267) (lf 129204361732267)) (node (lf 127007083520195) (lf 9150620990736868098106) (lf 127007083520195) (lf 127007083520195)) (node (lf 65427854647335) (lf 6272640659568023879692) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 10805764245) (lf 3375481) (lf 10805764245) (lf 10805764245)) (node (lf 35737416622121) (lf 125351036878888) (lf 35737416622121) (lf 35737416622121)) (node (lf 8634058124478226456714) (lf 9150621000632472748108) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16040943847) (lf 7453250302382673575962) (lf 16040943847) (lf 16040943847))) (node (node (lf 103914654638235) (lf 837764092583575563) (lf 103914654638235) (lf 103914654638235)) (node (lf 34638576050203) (lf 7379562415175108132908) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008921229322158224) (lf 101166479269930) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17181802684) (lf 8781559997477323096102) (lf 17181802684) (lf 17181802684))))) (node (node (node (node (lf 548899) (lf 3260675) (lf 1071957878195994672) (lf 548899)) (node (lf 6375596055) (lf 119856096297012) (lf 6375596055) (lf 6375596055)) (node (lf 12685107357) (lf 8634085127377715462188) (lf 12685107357) (lf 12685107357)) (node (lf 52232775721031) (lf 5460866824533992112136) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 1663115) (lf 3260715) (lf 1663115) (lf 1663115)) (node (lf 1026915284114751620) (lf 1035940071326973963) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6644392003) (lf 8265060179407863906358) (lf 6644392003) (lf 6644392003)) (node (lf 12986944727638820388896) (lf 891813890416492552) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 14026940557) (lf 3178841) (lf 14026940557) (lf 14026940557)) (node (lf 1351104630041640972) (lf 1116978477548339228) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535120437257) (lf 8412724209487914467392) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912811049) (lf 7305703368091958116372) (lf 6912811049) (lf 6912811049))) (node (node (lf 828750302433935496) (lf 85771235426332) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 3557187603) (lf 1116998268757737512) (lf 3557187603) (lf 3557187603)) (node (lf 114912724033677) (lf 9150612001129799385178) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007667) (lf 7453232291282698944544) (lf 1007667) (lf 1007667)))) (node (node (node (lf 1597603) (lf 3244301) (lf 108863999950918) (lf 1597603)) (node (lf 10625756950164884652048) (lf 1035927976698888203) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691405495) (lf 900825483422728244) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843417) (lf 6124985639985762959368) (lf 1843417) (lf 1843417))) (node (node (lf 112710479093893) (lf 3424567) (lf 112710479093893) (lf 112710479093893)) (node (lf 127005875364007) (lf 1008926169741606923) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940559313576148996) (lf 9150593966940080570422) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15772459235) (lf 972852292611670024) (lf 15772459235) (lf 15772459235))) (node (node (lf 14161191059) (lf 3342687) (lf 14161191059) (lf 14161191059)) (node (lf 8707655931444491223180) (lf 8265060165114212745244) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119310502109321) (lf 1117002666804428872) (lf 119310502109321) (lf 119310502109321)) (node (lf 13355992207350703931434) (lf 8781370837496880168982) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 120407194837147) (lf 1116978477548142599) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437512784544503578646) (lf 125351037157416) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6375989319) (lf 936823497136144392) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 7969786163542802956324) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 13221568645) (lf 3277079) (lf 13221568645) (lf 13221568645)) (node (lf 15101075617) (lf 105562176667712) (lf 15101075617) (lf 15101075617)) (node (lf 35738356162593) (lf 126450683002932) (lf 35738356162593) (lf 35738356162593)) (node (lf 120410684874907) (lf 6272586614173472079880) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 647199) (lf 3473729) (lf 647199) (lf 647199)) (node (lf 10920688686960707141640) (lf 1053965465221333003) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 15369543813) (lf 9150485882748046737466) (lf 15369543813) (lf 15369543813)) (node (lf 130307497435301) (lf 8781316788803793485836) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1286293) (lf 3285391) (lf 1286293) (lf 1286293)) (node (lf 11879702695) (lf 837764092583575592) (lf 11879702695) (lf 11879702695)) (node (lf 99740291233317385855918090) (lf 1117004865827684428) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906726061) (lf 7305631313796454940698) (lf 15906726061) (lf 15906726061))) (node (node (lf 51129237069837) (lf 125353386082344) (lf 51129237069837) (lf 51129237069837)) (node (lf 7010591510958326464662) (lf 1117019159478976552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 101553310987325458780586000) (lf 909811795379175450) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140754200477880) (lf 882806693175001126) (lf 140754200477880) (lf 140754200477880)))) (node (node (node (lf 1122313) (lf 3211553) (lf 1122313) (lf 1122313)) (node (lf 8338730055520019054755) (lf 1008916274136809483) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115557105825) (lf 8043618185729653817398) (lf 106115557105825) (lf 106115557105825)) (node (lf 12913153249393756520526) (lf 828753600028393480) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 1695919) (lf 3244363) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 1117021359777448042) (lf 102816082649251) (lf 102816082649251)) (node (lf 1035937878814244998) (lf 8043681241621995257920) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 135805726941383) (lf 6494019602851450667020) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10805764233) (lf 3506553) (lf 10805764233) (lf 10805764233)) (node (lf 4362477613) (lf 900819985864507432) (lf 4362477613) (lf 4362477613)) (node (lf 44535388921925) (lf 1117012562409111638) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943791) (lf 7453277323980437848090) (lf 16040943791) (lf 16040943791))) (node (node (lf 88521223348365) (lf 918828887084204043) (lf 88521223348365) (lf 88521223348365)) (node (lf 11585104751532957843482) (lf 8043681230626878980140) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6107586627) (lf 101166881873968) (lf 6107586627) (lf 6107586627)) (node (lf 17181884654) (lf 7010555475006696325162) (lf 17181884654) (lf 17181884654)))))) (node (node (node (node (node (lf 90117) (lf 2105593) (lf 909828291207708714) (lf 90117)) (node (lf 846763051944411276) (lf 1035922481624170540) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 105015911276715) (lf 8043699245025388494892) (lf 105015911276715) (lf 105015911276715)) (node (lf 14698569923) (lf 104465953677374) (lf 14698569923) (lf 14698569923))) (node (node (lf 9740205152083120300038) (lf 3309861) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 29140078370853) (lf 1053952273028038728) (lf 29140078370853) (lf 29140078370853)) (node (lf 7121298999747529801888) (lf 864791189785149494) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1843297) (lf 6494019600652427411464) (lf 1843297) (lf 1843297))) (node (node (lf 3288473613) (lf 3391821) (lf 3288473613) (lf 3288473613)) (node (lf 8633859947400709554314) (lf 981870486713860124) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166964805) (lf 9150485886046581620800) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071983720075411622) (lf 8781415867995595816972) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14564139159) (lf 3391869) (lf 14564139159) (lf 14564139159)) (node (lf 106114751766673) (lf 1116992771199516712) (lf 106114751766673) (lf 106114751766673)) (node (lf 12249052440094493458500) (lf 1035953265466703958) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 909361) (lf 7674737332057157451802) (lf 909361) (lf 909361)))) (node (node (node (lf 1335429) (lf 3514795) (lf 7674737344151785357360) (lf 1335429)) (node (lf 10671579287) (lf 136348502523956) (lf 10671579287) (lf 10671579287)) (node (lf 1564735) (lf 9150638997438796218412) (lf 1564735) (lf 1564735)) (node (lf 103367511432038939215151174) (lf 6272523563778688778248) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 42334217674757) (lf 3506477) (lf 42334217674757) (lf 42334217674757)) (node (lf 56628003282983) (lf 1117004867103031372) (lf 56628003282983) (lf 56628003282983)) (node (lf 13624729795) (lf 1026920777310191670) (lf 13624729795) (lf 13624729795)) (node (lf 123709555343520) (lf 7305793433487435923464) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 14027071633) (lf 3359067) (lf 14027071633) (lf 14027071633)) (node (lf 103915460059301) (lf 9150404801462079504412) (lf 103915460059301) (lf 103915460059301)) (node (lf 48933703852041) (lf 9150620994035402981440) (lf 48933703852041) (lf 48933703852041)) (node (lf 8120999977) (lf 7969885233938512265236) (lf 8120999977) (lf 8120999977))) (node (node (lf 972878685320413320) (lf 819740903416971292) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12550824099) (lf 1026930672914726952) (lf 12550824099) (lf 12550824099)) (node (lf 1062963875027697804) (lf 8634103170363527299168) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023651) (lf 7305703374689027883040) (lf 2023651) (lf 2023651)))) (node (node (node (lf 2483101701) (lf 3244303) (lf 1071971072872398928) (lf 2483101701)) (node (lf 12953329823) (lf 900822189115768890) (lf 12953329823) (lf 12953329823)) (node (lf 12953575599) (lf 981894675969933364) (lf 12953575599) (lf 12953575599)) (node (lf 15101272265) (lf 7453151213295266594824) (lf 15101272265) (lf 15101272265))) (node (node (lf 7527046286980976582794) (lf 3473723) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8486322024707295297670) (lf 1053962166686400523) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840311491) (lf 9150620988537844842550) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 6124985642184786214924) (lf 15504007331) (lf 15504007331))) (node (node (lf 14161240211) (lf 3490145) (lf 14161240211) (lf 14161240211)) (node (lf 3288719403) (lf 8265123215508996046876) (lf 3288719403) (lf 3288719403)) (node (lf 972891882211819656) (lf 8412724213885960978504) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 131407411962059) (lf 7305703369191469744150) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 120409073868947) (lf 94567328481320) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015777091735) (lf 1035947767908483112) (lf 105015777091735) (lf 105015777091735)) (node (lf 16040730831) (lf 792710508083281932) (lf 16040730831) (lf 16040730831)) (node (lf 7986667575) (lf 7674737337554715590692) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13221666949) (lf 3244315) (lf 13221666949) (lf 13221666949)) (node (lf 2885984291) (lf 1035933474257109003) (lf 2885984291) (lf 2885984291)) (node (lf 106115691421881) (lf 1117012562409111604) (lf 106115691421881) (lf 106115691421881)) (node (lf 120410617757850) (lf 6051252706886319079432) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 1302673) (lf 3195205) (lf 1302673) (lf 1302673)) (node (lf 58827831894059) (lf 1117015862219309152) (lf 58827831894059) (lf 58827831894059)) (node (lf 56630687899719) (lf 8265123232001670463546) (lf 56630687899719) (lf 56630687899719)) (node (lf 129757741613220) (lf 828747003226963980) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 10256777031044682629126) (lf 3482023) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16040452267) (lf 1035922479140667432) (lf 16040452267) (lf 16040452267)) (node (lf 129206375243971) (lf 8412724216084984234060) (lf 129206375243971) (lf 129206375243971)) (node (lf 1957999) (lf 738675007592628250) (lf 1957999) (lf 1957999))) (node (node (lf 85837127537679366701088780) (lf 126453166161960) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9076653868811560468630) (lf 819749695953223724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 114912724066449) (lf 936836691678330912) (lf 114912724066449) (lf 114912724066449)) (node (lf 1007707) (lf 101166210596902) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 155655) (lf 17249018049) (lf 7674755355251759988778) (lf 155655)) (node (lf 2214846487) (lf 100064618266676) (lf 2214846487) (lf 2214846487)) (node (lf 855787295844221098) (lf 1035922479141011500) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14161584277) (lf 12349038686) (lf 14161584277) (lf 14161584277))) (node (node (lf 106507) (lf 3260711) (lf 106507) (lf 106507)) (node (lf 55528894341157) (lf 1117002666804314123) (lf 55528894341157) (lf 55528894341157)) (node (lf 9445602264933327044768) (lf 8633941017687197483062) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 53332555800609) (lf 7010555456314998652936) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 5435957257) (lf 3178833) (lf 5435957257) (lf 5435957257)) (node (lf 1417261) (lf 1116978477548240924) (lf 1417261) (lf 1417261)) (node (lf 5436416071) (lf 1008911876090413120) (lf 5436416071) (lf 5436416071)) (node (lf 843877) (lf 936849886958714892) (lf 843877) (lf 843877))) (node (node (lf 12416360585) (lf 3506557) (lf 12416360585) (lf 12416360585)) (node (lf 864788446912544912) (lf 1026922976333217832) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912724082885) (lf 1117021358502264918) (lf 114912724082885) (lf 114912724082885)) (node (lf 974965) (lf 6493992592248802672672) (lf 974965) (lf 974965)))) (node (node (node (lf 1335431) (lf 3211529) (lf 972881985465417790) (lf 1335431)) (node (lf 1318945) (lf 918834388602028086) (lf 1318945) (lf 1318945)) (node (lf 35738356211759) (lf 1026920777309929524) (lf 35738356211759) (lf 35738356211759)) (node (lf 66526426882121) (lf 7231754255613330292744) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 81000834017446539126980612) (lf 3375413) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 88858040197222780681601030) (lf 126450683002891) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15235375299) (lf 8412697182392592056374) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 7969885227341442498568) (lf 1859683) (lf 1859683))) (node (node (lf 1543675923) (lf 3490139) (lf 1543675923) (lf 1543675923)) (node (lf 97318390243469) (lf 7527172387765978988572) (lf 97318390243469) (lf 97318390243469)) (node (lf 119310502125765) (lf 8265060189303468556360) (lf 119310502125765) (lf 119310502125765)) (node (lf 598057) (lf 6051225692985136201750) (lf 598057) (lf 598057))) (node (node (lf 50031738724379) (lf 85770967367708) (lf 50031738724379) (lf 50031738724379)) (node (lf 1387172460461703188) (lf 981896874993221672) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 5436465227) (lf 8634112179761805312100) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 7305793446681575456800) (lf 1859763) (lf 1859763)))) (node (node (node (lf 4630618117) (lf 3178773) (lf 7969885260326791331908) (lf 4630618117)) (node (lf 12953329821) (lf 1035930175722176523) (lf 12953329821) (lf 12953329821)) (node (lf 12819325111) (lf 1117002666804314164) (lf 12819325111) (lf 12819325111)) (node (lf 52233044189259) (lf 5903633718300100444168) (lf 52233044189259) (lf 52233044189259))) (node (node (lf 253969) (lf 3244351) (lf 253969) (lf 253969)) (node (lf 26940786663433) (lf 1117012563684425818) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713432342661) (lf 7527172404258653405242) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 7010429357724455305228) (lf 1876069) (lf 1876069))) (node (node (lf 29139004465157) (lf 3359083) (lf 29139004465157) (lf 29139004465157)) (node (lf 3154468903) (lf 9150593952646429409308) (lf 3154468903) (lf 3154468903)) (node (lf 58829174317131) (lf 8486529204579442917448) (lf 58829174317131) (lf 58829174317131)) (node (lf 1071986469458690250) (lf 972878684648833046) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 8043618171440365453450) (lf 105562176487464) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 135802102669463) (lf 1035951066443415592) (lf 135802102669463) (lf 135802102669463)) (node (lf 1071971074416656582) (lf 936825696562053132) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2023655) (lf 8781415882289246978086) (lf 2023655) (lf 2023655)))) (node (node (node (lf 188423) (lf 3375389) (lf 188423) (lf 188423)) (node (lf 12013838499) (lf 1116998268757737483) (lf 12013838499) (lf 12013838499)) (node (lf 106115691389089) (lf 1117015860944044084) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510321741) (lf 7674566185375712411656) (lf 6510321741) (lf 6510321741))) (node (node (lf 1433739) (lf 3211591) (lf 1433739) (lf 1433739)) (node (lf 90068884532267570048622602) (lf 1117018059967332363) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 98531217821732469624815622) (lf 9150593969139103825978) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 7674566187574735667212) (lf 6912794663) (lf 6912794663))) (node (node (lf 12282224791) (lf 3424627) (lf 12282224791) (lf 12282224791)) (node (lf 1450033) (lf 5771788328) (lf 1450033) (lf 1450033)) (node (lf 129207314768067) (lf 8486529206778466173004) (lf 129207314768067) (lf 129207314768067)) (node (lf 7449927727) (lf 7453232287984164061210) (lf 7449927727) (lf 7449927727))) (node (node (lf 10478164982626875768844) (lf 136348770959400) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 16711688377) (lf 8633895976193365557292) (lf 16711688377) (lf 16711688377)) (node (lf 8265082710607389065360) (lf 101166210834470) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105581) (lf 7674737338654227218470) (lf 2105581) (lf 2105581))))) (node (node (node (node (lf 548875) (lf 3195139) (lf 936849889374634032) (lf 548875)) (node (lf 4228112411) (lf 109960223064116) (lf 4228112411) (lf 4228112411)) (node (lf 855786745484361882) (lf 8634058105779951190060) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 118761350267028) (lf 972891876573773904) (lf 118761350267028) (lf 118761350267028))) (node (node (lf 1155211) (lf 3162411) (lf 1155211) (lf 1155211)) (node (lf 125905692565637) (lf 1008918475777507404) (lf 125905692565637) (lf 125905692565637)) (node (lf 5033730115) (lf 8265042165009354391606) (lf 5033730115) (lf 5033730115)) (node (lf 12986944728738600517664) (lf 7969786148149640167432) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 9731940489) (lf 3342673) (lf 9731940489) (lf 9731940489)) (node (lf 26941055082509) (lf 1008892084880834588) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899528713) (lf 8412697187890150195264) (lf 4899528713) (lf 4899528713)) (node (lf 843849) (lf 828753600833699860) (lf 843849) (lf 843849))) (node (node (lf 14563942537) (lf 123154362793995) (lf 14563942537) (lf 14563942537)) (node (lf 3691421747) (lf 1008911876090232872) (lf 3691421747) (lf 3691421747)) (node (lf 112713566560397) (lf 9150593986731289870426) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 6494001599448057430048) (lf 974947) (lf 974947)))) (node (node (node (lf 1597579) (lf 3326217) (lf 972885284000301124) (lf 1597579)) (node (lf 53330676293661) (lf 981884783653765174) (lf 53330676293661) (lf 53330676293661)) (node (lf 96111964126363120197550110) (lf 102260353220660) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1549304248956297288) (lf 7969624018563054534664) (lf 1549304248956297288) (lf 1549304248956297288))) (node (node (lf 95118293082253) (lf 3506485) (lf 95118293082253) (lf 95118293082253)) (node (lf 88859811120685952352403462) (lf 136348502523990) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940561512800755778) (lf 8412724203990356328502) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7181459523) (lf 7969903241739952013320) (lf 7181459523) (lf 7181459523))) (node (node (lf 10134659219) (lf 3244383) (lf 10134659219) (lf 10134659219)) (node (lf 130303739076749) (lf 8633977032190565351452) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502125705) (lf 1026930672914841672) (lf 119310502125705) (lf 119310502125705)) (node (lf 13355992209000575549514) (lf 828750302432985110) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 85232590831888008332066826) (lf 1035913683047514123) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 30239992635415) (lf 1117004865827602472) (lf 30239992635415) (lf 30239992635415)) (node (lf 5302214727) (lf 747672312786239496) (lf 5302214727) (lf 5302214727)) (node (lf 958565) (lf 828753601907441700) (lf 958565) (lf 958565)))) (node (node (node (lf 9463472261) (lf 3162391) (lf 8781587036667273412678) (lf 9463472261)) (node (lf 123708011454621) (lf 1116994971498381370) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819292319) (lf 1053954470104891444) (lf 12819292319) (lf 12819292319)) (node (lf 104576584825608357357961290) (lf 7674521149379438624776) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 385035) (lf 3375425) (lf 385035) (lf 385035)) (node (lf 3288670245) (lf 1035951066443415563) (lf 3288670245) (lf 3288670245)) (node (lf 15369609413) (lf 8412616119798322495546) (lf 15369609413) (lf 15369609413)) (node (lf 130307497681093) (lf 7674512144379207122956) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1220755) (lf 3506539) (lf 1220755) (lf 1220755)) (node (lf 7449468967) (lf 9150620974244193681436) (lf 7449468967) (lf 7449468967)) (node (lf 58829979639883) (lf 9150620998433449492552) (lf 58829979639883) (lf 58829979639883)) (node (lf 1071985919098699946) (lf 7969885235038023893014) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 18143888236557) (lf 9060401192) (lf 18143888236557) (lf 18143888236557)) (node (lf 135802505322663) (lf 1053967664244621352) (lf 135802505322663) (lf 135802505322663)) (node (lf 5436448841) (lf 765696606900404250) (lf 5436448841) (lf 5436448841)) (node (lf 8121147481) (lf 7453277330577507614758) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 1237127) (lf 3490077) (lf 1237127) (lf 1237127)) (node (lf 15235080355) (lf 109960491614280) (lf 15235080355) (lf 15235080355)) (node (lf 141300197744801) (lf 1117019159478976564) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332690034767) (lf 6493992579054663139336) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1695879) (lf 3342663) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 1117019160754192486) (lf 102815948431523) (lf 102815948431523)) (node (lf 127007486189767) (lf 9150639005135377612858) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526599) (lf 828753600296828940) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10134659209) (lf 3408249) (lf 10134659209) (lf 10134659209)) (node (lf 4362477615) (lf 126450682724392) (lf 4362477615) (lf 4362477615)) (node (lf 8634058123378647646346) (lf 9150639015030982262860) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411994831) (lf 7674611231267590848538) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 86322065875085) (lf 864785690750451723) (lf 86322065875085) (lf 86322065875085)) (node (lf 32439015923739) (lf 9150449846254446313516) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008921229187940496) (lf 909820591069544490) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17249001663) (lf 7969930279830390702118) (lf 17249001663) (lf 17249001663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 7305766433879904206896) (lf 77978150488493595035746308)) (node (lf 6375858207) (lf 123154631229492) (lf 6375858207) (lf 6375858207)) (node (lf 12953559213) (lf 9150593961442522431532) (lf 12953559213) (lf 12953559213)) (node (lf 52232775720983) (lf 5682227753418909384712) (lf 52232775720983) (lf 52232775720983))) (node (node (lf 1155085) (lf 3309867) (lf 1155085) (lf 1155085)) (node (lf 125355399856260) (lf 1035940073810214988) (lf 125355399856260) (lf 125355399856260)) (node (lf 13356277955) (lf 8486421108292781178934) (lf 13356277955) (lf 13356277955)) (node (lf 141302345441489) (lf 936849886690279432) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 10805715081) (lf 3211609) (lf 10805715081) (lf 10805715081)) (node (lf 1351106279510409228) (lf 7527091322972686172188) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5973286981) (lf 8634085138372831739968) (lf 5973286981) (lf 5973286981)) (node (lf 991333) (lf 891813891221798932) (lf 991333) (lf 991333))) (node (node (lf 972865490509791368) (lf 774704900767711243) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 3959873587) (lf 918844280247222312) (lf 3959873587) (lf 3959873587)) (node (lf 130306155323533) (lf 8634112174264247173210) (lf 130306155323533) (lf 130306155323533)) (node (lf 811091) (lf 7674593220167616217120) (lf 811091) (lf 811091)))) (node (node (node (lf 7158066364012550996100) (lf 3260685) (lf 1071965575314260038) (lf 7158066364012550996100)) (node (lf 10625756967207516225552) (lf 1053942377691824182) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12953575611) (lf 1008911876090232884) (lf 12953575611) (lf 12953575611)) (node (lf 16711885001) (lf 6493920521460625080328) (lf 16711885001) (lf 16711885001))) (node (node (lf 112711552966797) (lf 3522871) (lf 112711552966797) (lf 112711552966797)) (node (lf 819750800901554310) (lf 1008926172627337306) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 11953940561512800755716) (lf 8486529194683838267446) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15369789635) (lf 5534689831825006821388) (lf 15369789635) (lf 15369789635))) (node (node (lf 10403111059) (lf 3375457) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488486540) (lf 8412634117704157593628) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311039013001) (lf 8265123239698251857992) (lf 119311039013001) (lf 119311039013001)) (node (lf 131407546245323) (lf 828753600967917590) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 102814874558611) (lf 1116978478555529244) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015777091763) (lf 126450683002920) (lf 105015777091763) (lf 105015777091763)) (node (lf 7449731143) (lf 666609718516678668) (lf 7449731143) (lf 7449731143)) (node (lf 8121147479) (lf 792723700679311396) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 10000375941) (lf 3293463) (lf 10000375941) (lf 10000375941)) (node (lf 123708011454609) (lf 1008911876090232843) (lf 123708011454609) (lf 123708011454609)) (node (lf 175926223028272) (lf 136347495612468) (lf 175926223028272) (lf 175926223028272)) (node (lf 14698561738) (lf 6493947543058389352456) (lf 14698561738) (lf 14698561738))) (node (node (lf 647215) (lf 3506497) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 1053965467436007520) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 8043699252721969889338) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 129757741859012) (lf 6051225687487578062860) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 1220741) (lf 3309935) (lf 1220741) (lf 1220741)) (node (lf 12819243183) (lf 918828887084204072) (lf 12819243183) (lf 12819243183)) (node (lf 99740291233317385788735498) (lf 8265123241897275113548) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676941) (lf 6125057707475405668378) (lf 15906676941) (lf 15906676941))) (node (node (lf 18143888187405) (lf 125351036780555) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653869361651925158) (lf 1117021358502264872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 114912858317001) (lf 84670247845914) (lf 114912858317001) (lf 114912858317001)) (node (lf 1153058410315055288) (lf 891813892429758502) (lf 1153058410315055288) (lf 1153058410315055288)))) (node (node (node (lf 9740061023700435124228) (lf 3244321) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1351717) (lf 1026930675263766600) (lf 1351717) (lf 1351717)) (node (lf 106115288670369) (lf 8412553067204515938358) (lf 106115288670369) (lf 106115288670369)) (node (lf 105784551419033653416149022) (lf 7010510420318724866056) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 7600842271574581133446) (lf 3260747) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 129204361715875) (lf 837755296490520604) (lf 129204361715875) (lf 129204361715875)) (node (lf 1035941177416278150) (lf 8265042170506912530496) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 135805726941351) (lf 828755799320117260) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 12416458903) (lf 3539321) (lf 12416458903) (lf 12416458903)) (node (lf 4362477609) (lf 100061329932328) (lf 4362477609) (lf 4362477609)) (node (lf 44535388921869) (lf 1026943867054456918) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911055) (lf 855785094605422618) (lf 16040911055) (lf 16040911055))) (node (node (lf 103914654638221) (lf 94567060389932) (lf 103914654638221) (lf 103914654638221)) (node (lf 11585104749883086422042) (lf 8265042159511796252716) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6107586579) (lf 101166881923120) (lf 6107586579) (lf 6107586579)) (node (lf 140753999085758) (lf 7231916403891613597738) (lf 140753999085758) (lf 140753999085758)))))) (node (node (node (node (node (lf 155653) (lf 2105569) (lf 936849888971980842) (lf 155653)) (node (lf 846764701413179532) (lf 1053936877918584843) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 105015911276699) (lf 8265060173910305767468) (lf 105015911276699) (lf 105015911276699)) (node (lf 14698569875) (lf 108864000188486) (lf 14698569875) (lf 14698569875))) (node (node (lf 13490069641) (lf 3162407) (lf 13490069641) (lf 13490069641)) (node (lf 55528357437477) (lf 1053952271081603083) (lf 55528357437477) (lf 55528357437477)) (node (lf 9445602264933595545776) (lf 8043645207327418089526) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 53332690018385) (lf 7010528434717234380808) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 5435957261) (lf 3457357) (lf 5435957261) (lf 5435957261)) (node (lf 8633913991695816810634) (lf 1008892084880736284) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 4899528773) (lf 8043699256020504772672) (lf 4899528773) (lf 4899528773)) (node (lf 1108012517094375590) (lf 828759097855049740) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10805747849) (lf 3416479) (lf 10805747849) (lf 10805747849)) (node (lf 864788446912544912) (lf 900822184887795752) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12249052440094493458444) (lf 1053967664244621398) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7449747505) (lf 7674755346455666966554) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 1597573) (lf 3547567) (lf 7969885249331675054128) (lf 1597573)) (node (lf 12819095707) (lf 136347495333899) (lf 12819095707) (lf 12819095707)) (node (lf 35738356244535) (lf 900819985864507444) (lf 35738356244535) (lf 35738356244535)) (node (lf 1777753) (lf 6493884492663606050824) (lf 1777753) (lf 1777753))) (node (node (lf 42334217805837) (lf 3522861) (lf 42334217805837) (lf 42334217805837)) (node (lf 56628540153895) (lf 119855827861590) (lf 56628540153895) (lf 56628540153895)) (node (lf 14161600707) (lf 1035927976699150390) (lf 14161600707) (lf 14161600707)) (node (lf 140752589619360) (lf 7674728314962298044424) (lf 140752589619360) (lf 140752589619360))) (node (node (lf 14027202705) (lf 3391835) (lf 14027202705) (lf 14027202705)) (node (lf 95119232770189) (lf 7379535384781250838556) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436416009) (lf 9150639008433912496192) (lf 5436416009) (lf 5436416009)) (node (lf 6778593321) (lf 891794096388620308) (lf 6778593321) (lf 6778593321))) (node (node (lf 1269787) (lf 900805696441352220) (lf 1269787) (lf 1269787)) (node (lf 12550824083) (lf 1035937872303685672) (lf 12550824083) (lf 12550824083)) (node (lf 1062962225558880396) (lf 9150612004428334268512) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023635) (lf 882806692772347936) (lf 2023635) (lf 2023635)))) (node (node (node (lf 4630585349) (lf 3260687) (lf 7674737351848366751806) (lf 4630585349)) (node (lf 15100813471) (lf 900822189384204346) (lf 15100813471) (lf 15100813471)) (node (lf 12953575583) (lf 1008916274136809524) (lf 12953575583) (lf 12953575583)) (node (lf 16711950553) (lf 7674512142180183867400) (lf 16711950553) (lf 16711950553))) (node (node (lf 7527046286980775231620) (lf 3506491) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26940786663461) (lf 1117012562409111559) (lf 26940786663461) (lf 26940786663461)) (node (lf 15369543875) (lf 9150639002936354357302) (lf 15369543875) (lf 15369543875)) (node (lf 15772442819) (lf 6272559594774731063308) (lf 15772442819) (lf 15772442819))) (node (node (lf 7748434236364146507923) (lf 3514795) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719399) (lf 8412697168098940895260) (lf 3288719399) (lf 3288719399)) (node (lf 972891882211803272) (lf 8486511190180933402696) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 131407411962027) (lf 7453277321781414592534) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 6862900449933387776138) (lf 3489988619) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 135802505339063) (lf 1053962166686400552) (lf 135802505339063) (lf 135802505339063)) (node (lf 13893198023) (lf 792710508485935116) (lf 13893198023) (lf 13893198023)) (node (lf 2040055) (lf 6494019617145101828134) (lf 2040055) (lf 2040055)))) (node (node (node (lf 13221798021) (lf 3277083) (lf 13221798021) (lf 13221798021)) (node (lf 2886000675) (lf 1035933476740448320) (lf 2886000675) (lf 2886000675)) (node (lf 106115691421873) (lf 1026943867054456884) (lf 106115691421873) (lf 106115691421873)) (node (lf 6510321755) (lf 6125039683181291503624) (lf 6510321755) (lf 6510321755))) (node (node (lf 1433745) (lf 3227973) (lf 1433745) (lf 1433745)) (node (lf 58827831861283) (lf 1035953265466703883) (lf 58827831861283) (lf 58827831861283)) (node (lf 56630687883331) (lf 8412697184591615311930) (lf 56630687883331) (lf 56630687883331)) (node (lf 1892455) (lf 7305604284502109274124) (lf 1892455) (lf 1892455))) (node (node (lf 10256777044239291965446) (lf 3506545) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12819226791) (lf 1116987273641295912) (lf 12819226791) (lf 12819226791)) (node (lf 129207314784459) (lf 8486511192379956658252) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449960551) (lf 6272640667264605274138) (lf 7449960551) (lf 7449960551))) (node (node (lf 10478164982626875818004) (lf 128649974317067) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12953526455) (lf 8264961094718503436332) (lf 12953526455) (lf 12953526455)) (node (lf 123709085556881) (lf 792723702222815268) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007675) (lf 1071957877524906022) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 548871) (lf 17248821441) (lf 7969903260431649685546) (lf 548871)) (node (lf 4228128799) (lf 100064886702132) (lf 4228128799) (lf 4228128799)) (node (lf 855787295844221082) (lf 1116987273641639980) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14564237461) (lf 936857581996605510) (lf 14564237461) (lf 14564237461))) (node (node (lf 221195) (lf 3309863) (lf 221195) (lf 221195)) (node (lf 55528894275589) (lf 1117002668079775816) (lf 55528894275589) (lf 55528894275589)) (node (lf 9445602263833815416992) (lf 9150449851752004452406) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 53332555735073) (lf 7231916385199915925512) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 3288604689) (lf 3211601) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131685) (lf 9150359765465805717532) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120453641) (lf 1026926274868330560) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121016421) (lf 101164465766412) (lf 8121016421) (lf 8121016421))) (node (node (lf 14563844233) (lf 3539325) (lf 14563844233) (lf 14563844233)) (node (lf 105564995960976) (lf 1116994970222805032) (lf 105564995960976) (lf 105564995960976)) (node (lf 130306155323595) (lf 8412724223781565628506) (lf 130306155323595) (lf 130306155323595)) (node (lf 958563) (lf 7305649331493499338784) (lf 958563) (lf 958563)))) (node (node (node (lf 1597575) (lf 3227913) (lf 891820490707484740) (lf 1597575)) (node (lf 35736342749213) (lf 918834388870463542) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738356211743) (lf 1053942375476805684) (lf 35738356211743) (lf 35738356211743)) (node (lf 66526963769417) (lf 7305541231908302716936) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 81000834017453136398098442) (lf 3391797) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 88859811084653856798556166) (lf 128649974693899) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8338874188302428700867) (lf 8486484158687564480566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913040483) (lf 891787499318853640) (lf 6913040483) (lf 6913040483))) (node (node (lf 1812111379) (lf 3539291) (lf 1812111379) (lf 1812111379)) (node (lf 103915728511117) (lf 900805693153017884) (lf 103915728511117) (lf 103915728511117)) (node (lf 110514274869385) (lf 8633995070778330677320) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 6272586621870053474326) (lf 1925227) (lf 1925227))) (node (node (lf 50031738740763) (lf 981870490002604060) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363716796102272647188) (lf 1008918473160097832) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 5436465223) (lf 9150621013826612281444) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 7674737335355692335136) (lf 1728691) (lf 1728691)))) (node (node (node (lf 2483200005) (lf 3195157) (lf 7969903275824812474438) (lf 2483200005)) (node (lf 15100813469) (lf 1053944574500093963) (lf 15100813469) (lf 15100813469)) (node (lf 12819325103) (lf 112155958018100) (lf 12819325103) (lf 12819325103)) (node (lf 51133398212635) (lf 828744803935240200) (lf 51133398212635) (lf 51133398212635))) (node (node (lf 385041) (lf 3277119) (lf 385041) (lf 385041)) (node (lf 3288670247) (lf 1026943867054456839) (lf 3288670247) (lf 3288670247)) (node (lf 15369576645) (lf 900822185827434554) (lf 15369576645) (lf 15369576645)) (node (lf 6778806309) (lf 7231790286609372577804) (lf 6778806309) (lf 6778806309))) (node (node (lf 10182836931262867980292) (lf 3391851) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4228243499) (lf 8486529180390187106332) (lf 4228243499) (lf 4228243499)) (node (lf 50032947060803) (lf 8634103157169387765832) (lf 50032947060803) (lf 50032947060803)) (node (lf 1071986469458690218) (lf 101165136855062) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 8043618172539877081226) (lf 109960223064104) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015642841239) (lf 1053965465221333032) (lf 105015642841239) (lf 105015642841239)) (node (lf 1712209) (lf 101165002874900) (lf 1712209) (lf 1712209)) (node (lf 2023607) (lf 828759099599880230) (lf 2023607) (lf 2023607)))) (node (node (node (lf 319495) (lf 3391773) (lf 319495) (lf 319495)) (node (lf 15235063971) (lf 1116998270033264704) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744825) (lf 1035953265466703924) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510321693) (lf 7969714090555602108424) (lf 6510321693) (lf 6510321693))) (node (node (lf 1695883) (lf 3227975) (lf 1695883) (lf 1695883)) (node (lf 90068884532267569981440010) (lf 1117018061242564708) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 98531217821735768226848774) (lf 8634103149472806371386) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 56631493189671) (lf 828752500785184780) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 100615985488019) (lf 3539315) (lf 100615985488019) (lf 100615985488019)) (node (lf 26941189365801) (lf 119852807651368) (lf 26941189365801) (lf 26941189365801)) (node (lf 8043708269824413548682) (lf 8634103159368411021388) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076833839) (lf 6494019610548032061466) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 88521223397525) (lf 94561490010123) (lf 88521223397525) (lf 88521223397525)) (node (lf 136352328261814) (lf 9150404810258172526636) (lf 136352328261814) (lf 136352328261814)) (node (lf 941365585509941392) (lf 91267317612582) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2105533) (lf 7969885243834116915238) (lf 2105533) (lf 2105533))))) (node (node (node (node (lf 286739) (lf 3227907) (lf 972878686393663536) (lf 286739)) (node (lf 6375596059) (lf 9060401204) (lf 6375596059) (lf 6375596059)) (node (lf 12953559227) (lf 9150566939844758159404) (lf 12953559227) (lf 12953559227)) (node (lf 14094467220) (lf 972891876976427088) (lf 14094467220) (lf 14094467220))) (node (node (lf 1269899) (lf 3195179) (lf 1269899) (lf 1269899)) (node (lf 94569074278532) (lf 1008918473160097803) (lf 94569074278532) (lf 94569074278532)) (node (lf 5033746499) (lf 9150485880549023481910) (lf 5033746499) (lf 5033746499)) (node (lf 12986944728738600452128) (lf 792708307516522504) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 10805715085) (lf 3359063) (lf 10805715085) (lf 10805715085)) (node (lf 1351106279510458404) (lf 1026906483658752028) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48933703852101) (lf 8634058116775067467840) (lf 48933703852101) (lf 48933703852101)) (node (lf 843817) (lf 7305658332095684329492) (lf 843817) (lf 843817))) (node (node (lf 14564139169) (lf 126452897726475) (lf 14564139169) (lf 14564139169)) (node (lf 3959857203) (lf 1026926274868150312) (lf 3959857203) (lf 3959857203)) (node (lf 130305886871693) (lf 8486529214475047567450) (lf 130305886871693) (lf 130305886871693)) (node (lf 974899) (lf 828753601639006240) (lf 974899) (lf 974899)))) (node (node (node (lf 1335443) (lf 3178765) (lf 936857586492899398) (lf 1335443)) (node (lf 53330676293649) (lf 1008906381418037302) (lf 53330676293649) (lf 53330676293649)) (node (lf 11732417495893935505438) (lf 1053944574500094004) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101272265) (lf 630578720930889736) (lf 15101272265) (lf 15101272265))) (node (node (lf 112711552868493) (lf 3522869) (lf 112711552868493) (lf 112711552868493)) (node (lf 100617059360931) (lf 136347495612427) (lf 100617059360931) (lf 100617059360931)) (node (lf 11953832472922519257092) (lf 8486511180285328752694) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7181459491) (lf 7969930263337716285448) (lf 7181459491) (lf 7181459491))) (node (node (lf 10403094675) (lf 3277151) (lf 10403094675) (lf 10403094675)) (node (lf 6936768500368374268044) (lf 9150485866255372320796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311039013061) (lf 1035937872303800392) (lf 119311039013061) (lf 119311039013061)) (node (lf 13355992209000575549482) (lf 7305631311597431685142) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 85232590957989897410068490) (lf 1053928081825431563) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638307581975) (lf 119852807929896) (lf 34638307581975) (lf 34638307581975)) (node (lf 6375989323) (lf 101164197568520) (lf 6375989323) (lf 6375989323)) (node (lf 958517) (lf 828755800930730020) (lf 958517) (lf 958517)))) (node (node (node (lf 10000343173) (lf 3211543) (lf 972886377472131142) (lf 10000343173)) (node (lf 12953329809) (lf 900825487650652224) (lf 12953329809) (lf 12953329809)) (node (lf 7084410014100092207262) (lf 1117004865827602484) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 104576584825608357357961242) (lf 7969669054559328321544) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 385031) (lf 3408193) (lf 385031) (lf 385031)) (node (lf 2751766537) (lf 1035951068926492768) (lf 2751766537) (lf 2751766537)) (node (lf 13758931077) (lf 8486403096093294919738) (lf 13758931077) (lf 13758931077)) (node (lf 130307497681061) (lf 7969660049559096819724) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 10537312403) (lf 3539307) (lf 10537312403) (lf 10537312403)) (node (lf 7449600047) (lf 9150638988642703196188) (lf 7449600047) (lf 7449600047)) (node (lf 99739700883462732043010058) (lf 9150639012831959007304) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726117) (lf 7969930271034297679894) (lf 15906726117) (lf 15906726117))) (node (node (lf 51129505521691) (lf 119856096297000) (lf 51129505521691) (lf 51129505521691)) (node (lf 135802505322647) (lf 1117018059967332392) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510223437) (lf 101165405528090) (lf 6510223437) (lf 6510223437)) (node (lf 1693419988264583256) (lf 792724800190939174) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 1368199) (lf 3522845) (lf 1368199) (lf 1368199)) (node (lf 12013887651) (lf 981894678989979720) (lf 12013887651) (lf 12013887651)) (node (lf 106115557171377) (lf 1117021358502264884) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332690034719) (lf 828752500516749320) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 1433759) (lf 3162443) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 1117021358502264839) (lf 129204227498147) (lf 129204227498147)) (node (lf 927851487757353094) (lf 7527172407557188288576) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407143526567) (lf 7305658327697637818380) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 12416376981) (lf 3424633) (lf 12416376981) (lf 12416376981)) (node (lf 35737416605737) (lf 128649974415400) (lf 35737416605737) (lf 35737416605737)) (node (lf 8634058124478159274122) (lf 1026940568519524438) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411994799) (lf 765696605356900378) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 103914386186389) (lf 900814492534374444) (lf 103914386186389) (lf 103914386186389)) (node (lf 11585104751532957909034) (lf 7527172396562072010796) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1728595) (lf 909820591472197674) (lf 1728595) (lf 1728595)) (node (lf 17248936127) (lf 8781587019075087368230) (lf 17248936127) (lf 17248936127))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 7453340386469849055280) (lf 1106053)) (node (lf 10805829787) (lf 125351036878859) (lf 10805829787) (lf 10805829787)) (node (lf 12953559197) (lf 8486529189186280128556) (lf 12953559197) (lf 12953559197)) (node (lf 48934106488855) (lf 5903588682303826657288) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 24740957921293) (lf 3375405) (lf 24740957921293) (lf 24740957921293)) (node (lf 1026915284114751620) (lf 1053954470104891403) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13624713411) (lf 9150503894947532996662) (lf 13624713411) (lf 13624713411)) (node (lf 123709622460577) (lf 972878683709308936) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 11879456905) (lf 3227993) (lf 11879456905) (lf 11879456905)) (node (lf 97318390292645) (lf 8264961085922410414108) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933166948361) (lf 9150593972437638709312) (lf 48933166948361) (lf 48933166948361)) (node (lf 827465) (lf 7305793440084505690132) (lf 827465) (lf 827465))) (node (node (lf 972878685320429716) (lf 85770967089180) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12550856883) (lf 109956934729768) (lf 12550856883) (lf 12550856883)) (node (lf 130305886822541) (lf 9150621008329054142554) (lf 130305886822541) (lf 130305886822541)) (node (lf 811059) (lf 747685505382268960) (lf 811059) (lf 811059)))) (node (node (node (lf 1089541) (lf 3326221) (lf 936859785516154954) (lf 1089541)) (node (lf 10805829789) (lf 1116992772206690358) (lf 10805829789) (lf 10805829789)) (node (lf 106115691372719) (lf 1116998268757737524) (lf 106115691372719) (lf 106115691372719)) (node (lf 1777865) (lf 828743704423596040) (lf 1777865) (lf 1777865))) (node (node (lf 6346382602072256233604) (lf 3359035) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1035923583015338118) (lf 1026940570868416602) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490495683) (lf 8634103147273783115830) (lf 13490495683) (lf 13490495683)) (node (lf 15369789603) (lf 5682263784414951669772) (lf 15369789603) (lf 15369789603))) (node (node (lf 12013723795) (lf 3408225) (lf 12013723795) (lf 12013723795)) (node (lf 8707709974640019669132) (lf 9150503880653881835548) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 972891882211819716) (lf 8486484168583169130568) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 131407546245291) (lf 7305658333195195957270) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 120407060603027) (lf 1116978477548142603) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107957927) (lf 136347495612456) (lf 101717107957927) (lf 101717107957927)) (node (lf 7449862223) (lf 666609718919331852) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 909828290805055524) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 11074117765) (lf 3326231) (lf 11074117765) (lf 11074117765)) (node (lf 8265006124671624773776) (lf 1026926277217255488) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 175926223028256) (lf 1008926169741606964) (lf 175926223028256) (lf 175926223028256)) (node (lf 14698561690) (lf 7010456377123196321800) (lf 14698561690) (lf 14698561690))) (node (node (lf 81605370723245044590002182) (lf 3522881) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 32438747504683) (lf 1117015860944044039) (lf 32438747504683) (lf 32438747504683)) (node (lf 1630279) (lf 8265060181606887161914) (lf 1630279) (lf 1630279)) (node (lf 129757741858980) (lf 6125012663782550487052) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 10537312389) (lf 3342703) (lf 10537312389) (lf 10537312389)) (node (lf 16040468655) (lf 94563771711528) (lf 16040468655) (lf 16040468655)) (node (lf 120410416455883) (lf 8412697194487219961932) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676909) (lf 6272631660065350516762) (lf 15906676909) (lf 15906676909))) (node (node (lf 51129505521685) (lf 125353654517800) (lf 51129505521685) (lf 51129505521685)) (node (lf 9076653869361651925142) (lf 900814488306352172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709085573325) (lf 792721503199559712) (lf 123709085573325) (lf 123709085573325)) (node (lf 136905708208312) (lf 909828290939273254) (lf 136905708208312) (lf 136905708208312)))) (node (node (node (lf 9740205138888510980100) (lf 3277089) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 29139809902627) (lf 1026930672914726923) (lf 29139809902627) (lf 29139809902627)) (node (lf 141300197695665) (lf 9150422830154240180278) (lf 141300197695665) (lf 141300197695665)) (node (lf 12913153249393756454942) (lf 7305658325498614562824) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 1187857) (lf 3293515) (lf 1187857) (lf 1187857)) (node (lf 129205167055019) (lf 900805692213231644) (lf 129205167055019) (lf 129205167055019)) (node (lf 1035941177349128326) (lf 8412616123096857378880) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143297191) (lf 7305676342096147333132) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14563942551) (lf 3187075) (lf 14563942551) (lf 14563942551)) (node (lf 4362477585) (lf 1008906378532012072) (lf 4362477585) (lf 4362477585)) (node (lf 42336231399437) (lf 1035951066443415638) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 909828290133966874) (lf 16040911023) (lf 16040911023))) (node (node (lf 720662262378037388) (lf 1008900880973791243) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105016045559979) (lf 8412616112101741101100) (lf 105016045559979) (lf 105016045559979)) (node (lf 1794259) (lf 855780694075883568) (lf 1794259) (lf 1794259)) (node (lf 17181884606) (lf 7305703380186586021930) (lf 17181884606) (lf 17181884606)))))) (node (node (node (node (node (lf 286725) (lf 2105537) (lf 7674737340853250474026) (lf 286725)) (node (lf 1302559) (lf 1116987273641295883) (lf 1302559) (lf 1302559)) (node (lf 105015911211163) (lf 9150503889449974857772) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564352197) (lf 114361558327376) (lf 14564352197) (lf 14564352197))) (node (node (lf 900799099506311300) (lf 3211559) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 55528894308389) (lf 1117002666804314119) (lf 55528894308389) (lf 55528894308389)) (node (lf 9445602264933595545760) (lf 8265006136212335362102) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 53332690018337) (lf 7305676339897124077576) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 2214731785) (lf 3490125) (lf 2214731785) (lf 2214731785)) (node (lf 8633913990596238000266) (lf 1026906483658653724) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 40136939708425) (lf 8265060184905422045248) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108016365720617126) (lf 882806691430170636) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 12416458901) (lf 3441021) (lf 12416458901) (lf 12416458901)) (node (lf 105564995961004) (lf 102260353220648) (lf 105564995961004) (lf 105564995961004)) (node (lf 12249052438445024641036) (lf 1117018059967332438) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 663601) (lf 8781559990880253329434) (lf 663601) (lf 663601)))) (node (node (node (lf 1138823) (lf 3383707) (lf 7969930285327948841008) (lf 1138823)) (node (lf 12819095703) (lf 136348770959412) (lf 12819095703) (lf 12819095703)) (node (lf 35738356244527) (lf 100061329932340) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332287348809) (lf 828739306377019400) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 80999653353768227677749252) (lf 3244337) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 30239724199971) (lf 123154362794070) (lf 30239724199971) (lf 30239724199971)) (node (lf 15235342531) (lf 1116992771199778870) (lf 15235342531) (lf 15235342531)) (node (lf 140752589553824) (lf 7453376393276635529224) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 7674638256168252833928) (lf 3440987) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 103915460059277) (lf 9150422815860589019164) (lf 103915460059277) (lf 103915460059277)) (node (lf 5973286921) (lf 918844280918343752) (lf 5973286921) (lf 5973286921)) (node (lf 991305) (lf 7674755343157132083220) (lf 991305) (lf 991305))) (node (node (lf 32437673631771) (lf 900805696709787676) (lf 32437673631771) (lf 32437673631771)) (node (lf 837769598262853778) (lf 1117002666804314152) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1062963875027648652) (lf 9150621011627589025888) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2023603) (lf 891813892027105312) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1409392645) (lf 3293455) (lf 7969930293024530235454) (lf 1409392645)) (node (lf 123708011454623) (lf 918836583665713163) (lf 123708011454623) (lf 123708011454623)) (node (lf 105015911309487) (lf 1026930672914726964) (lf 105015911309487) (lf 105015911309487)) (node (lf 16711885001) (lf 7969660047360073564168) (lf 16711885001) (lf 16711885001))) (node (node (lf 139275) (lf 3522875) (lf 139275) (lf 139275)) (node (lf 22542605918217) (lf 1117012563415990362) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758963909) (lf 7379562422871689527354) (lf 13758963909) (lf 13758963909)) (node (lf 15772442787) (lf 6493920523659648335884) (lf 15772442787) (lf 15772442787))) (node (node (lf 1220629) (lf 3424613) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 9150566931048665137180) (lf 4228259887) (lf 4228259887)) (node (lf 1663051) (lf 8634085142770878251080) (lf 1663051) (lf 1663051)) (node (lf 131407411765419) (lf 855785094336987158) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 8043492070650799079562) (lf 100059182333963) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 101717107859607) (lf 1117012562409111592) (lf 101717107859607) (lf 101717107859607)) (node (lf 16040714443) (lf 101164466003980) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 828755801064947750) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1105927) (lf 3293467) (lf 1105927) (lf 1105927)) (node (lf 11208532131) (lf 1053947873035026443) (lf 11208532131) (lf 11208532131)) (node (lf 106115691421857) (lf 1035951066443415604) (lf 106115691421857) (lf 106115691421857)) (node (lf 6241869901) (lf 6493974564656153624584) (lf 6241869901) (lf 6241869901))) (node (node (lf 1695889) (lf 3342661) (lf 1695889) (lf 1695889)) (node (lf 90067113590792198824411146) (lf 1053967664244621323) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 98530627489893313900199942) (lf 8634058113476532584506) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927751) (lf 7453178237092054122508) (lf 7449927751) (lf 7449927751))) (node (node (lf 84023517546408279781031942) (lf 3539313) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040452263) (lf 105557411659816) (lf 16040452263) (lf 16040452263)) (node (lf 120410416439491) (lf 8634085144969901506636) (lf 120410416439491) (lf 120410416439491)) (node (lf 7449960527) (lf 828753601236353050) (lf 7449960527) (lf 7449960527))) (node (node (lf 10478164982626875817996) (lf 136348502523944) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 136902151184567) (lf 8412535047308448284716) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709085524113) (lf 792723702625468452) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007709) (lf 7305793449980110340134) (lf 1007709) (lf 1007709))))) (node (node (node (node (lf 155659) (lf 3162371) (lf 891813893100847152) (lf 155659)) (node (lf 6375612447) (lf 102263641554996) (lf 6375612447) (lf 6375612447)) (node (lf 855787295844155546) (lf 8265123224305089069100) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14497235140) (lf 108859503657030) (lf 14497235140) (lf 14497235140))) (node (node (lf 352267) (lf 3326247) (lf 352267) (lf 352267)) (node (lf 88255274378863047984037892) (lf 981896874993221643) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1597507) (lf 900819986804178998) (lf 1597507) (lf 1597507)) (node (lf 53332287299617) (lf 7305703361494888349704) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 5436088337) (lf 3244369) (lf 5436088337) (lf 5436088337)) (node (lf 26941055131661) (lf 900805692213329948) (lf 26941055131661) (lf 26941055131661)) (node (lf 5973286983) (lf 1116998268757917760) (lf 5973286983) (lf 5973286983)) (node (lf 6913040457) (lf 7674737324360576057356) (lf 6913040457) (lf 6913040457))) (node (node (lf 14564139157) (lf 3383707) (lf 14564139157) (lf 14564139157)) (node (lf 105564995944592) (lf 900825483422728232) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912724082829) (lf 8486511200076538052698) (lf 114912724082829) (lf 114912724082829)) (node (lf 958547) (lf 7969732118148251156512) (lf 958547) (lf 958547)))) (node (node (node (lf 1204363) (lf 3260681) (lf 909834889216999492) (lf 1204363)) (node (lf 53330676293663) (lf 100064886964278) (lf 53330676293663) (lf 53330676293663)) (node (lf 34638576148527) (lf 1116992771199516724) (lf 34638576148527) (lf 34638576148527)) (node (lf 1549291054346977352) (lf 7453115184498247565320) (lf 1549291054346977352) (lf 1549291054346977352))) (node (node (lf 86321394720901) (lf 3424565) (lf 86321394720901) (lf 86321394720901)) (node (lf 88859811120682653817520134) (lf 128652189450326) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 8634058111277509328950) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 8781541966586139164680) (lf 7181475939) (lf 7181475939))) (node (node (lf 5570207763) (lf 3162463) (lf 5570207763) (lf 5570207763)) (node (lf 130304007577741) (lf 8043681221830785957916) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311039013063) (lf 9150503904843137646664) (lf 119311039013063) (lf 119311039013063)) (node (lf 61030076604459) (lf 828747003898052630) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 50031738707987) (lf 1026906483658555403) (lf 50031738707987) (lf 50031738707987)) (node (lf 1387172460461588500) (lf 1026932871938015272) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6376005711) (lf 9150639028225121796196) (lf 6376005711) (lf 6376005711)) (node (lf 135255098540210) (lf 7969930276531855818784) (lf 135255098540210) (lf 135255098540210)))) (node (node (node (lf 4630683653) (lf 3227925) (lf 8781560015069509140550) (lf 4630683653)) (node (lf 106113677893777) (lf 1116994971229945914) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819325087) (lf 981896874993221684) (lf 12819325087) (lf 12819325087)) (node (lf 52232909840411) (lf 7010438362724686807048) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 647185) (lf 3309887) (lf 647185) (lf 647185)) (node (lf 2751782921) (lf 1026943869403299936) (lf 2751782921) (lf 2751782921)) (node (lf 13490495621) (lf 8043681238323460374586) (lf 13490495621) (lf 13490495621)) (node (lf 6778560549) (lf 7305577262904345001996) (lf 6778560549) (lf 6778560549))) (node (node (lf 1243008891726479364) (lf 3441003) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 7449468971) (lf 8634103132980131954716) (lf 7449468971) (lf 7449468971)) (node (lf 58829040083011) (lf 9150611991234194735176) (lf 58829040083011) (lf 58829040083011)) (node (lf 1071986469458493610) (lf 7305766419586253045782) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1286173) (lf 109960491499560) (lf 1286173) (lf 1286173)) (node (lf 100617327796375) (lf 1117015860944044072) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510223439) (lf 101165137092630) (lf 6510223439) (lf 6510223439)) (node (lf 16577781943) (lf 7010555472807673069606) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 581639) (lf 3440925) (lf 581639) (lf 581639)) (node (lf 11476983971) (lf 918844284206678088) (lf 11476983971) (lf 11476983971)) (node (lf 106115691323553) (lf 1053967664244621364) (lf 106115691323553) (lf 106115691323553)) (node (lf 6241755165) (lf 6125057697579801018376) (lf 6241755165) (lf 6241755165))) (node (node (lf 1302663) (lf 3260743) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 1053968763756265483) (lf 102816082665643) (lf 102816082665643)) (node (lf 98531217821735768159698950) (lf 9150611983537613340730) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808136231) (lf 738667311011233804) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 819742003734659206) (lf 3252619) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35737416622125) (lf 123151745187880) (lf 35737416622125) (lf 35737416622125)) (node (lf 8634004080183119200394) (lf 9150611993433217990732) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13503516619794991923246) (lf 828755800259641370) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 88521223397517) (lf 819749699509993516) (lf 88521223397517) (lf 88521223397517)) (node (lf 1531963) (lf 9150422824656682041388) (lf 1531963) (lf 1531963)) (node (lf 1008921229322190992) (lf 792727000757698602) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1941693) (lf 8781541983078813581350) (lf 1941693) (lf 1941693))))) (node (node (node (node (lf 548883) (lf 3252619) (lf 101166881685552) (lf 548883)) (node (lf 4228112407) (lf 119855827861556) (lf 4228112407) (lf 4228112407)) (node (lf 12685107373) (lf 8412724198492798189612) (lf 12685107373) (lf 12685107373)) (node (lf 14497120404) (lf 130849736343646) (lf 14497120404) (lf 14497120404))) (node (node (lf 1400971) (lf 3244331) (lf 1400971) (lf 1400971)) (node (lf 125355869642914) (lf 1026932871938015243) (lf 125355869642914) (lf 125355869642914)) (node (lf 5570650179) (lf 8043699250522946633782) (lf 5570650179) (lf 5570650179)) (node (lf 12986944728738332016672) (lf 882806691161735176) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 11879456909) (lf 3424599) (lf 11879456909) (lf 11879456909)) (node (lf 1351106279510458380) (lf 1035913683047710748) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436416069) (lf 9150566950839874437184) (lf 5436416069) (lf 5436416069)) (node (lf 8121016361) (lf 7453232284685629177876) (lf 8121016361) (lf 8121016361))) (node (node (lf 14564139145) (lf 136348770959367) (lf 14564139145) (lf 14564139145)) (node (lf 3557187619) (lf 1035933474257109032) (lf 3557187619) (lf 3557187619)) (node (lf 130306155323589) (lf 8634103167064992415834) (lf 130306155323589) (lf 130306155323589)) (node (lf 1007715) (lf 7305658338692754096160) (lf 1007715) (lf 1007715)))) (node (node (node (lf 1597587) (lf 3195149) (lf 972886383511928902) (lf 1597587)) (node (lf 10625612834976808796176) (lf 1035927978913873974) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 11732417495893667069982) (lf 1116994970222805044) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 16711950553) (lf 5534689829625983565832) (lf 16711950553) (lf 16711950553))) (node (node (lf 95118293049477) (lf 3359031) (lf 95118293049477) (lf 95118293049477)) (node (lf 127005875298467) (lf 136348770959446) (lf 127005875298467) (lf 127005875298467)) (node (lf 97926681079912863791333380) (lf 8634085132875273601078) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023779) (lf 936823495592640520) (lf 15504023779) (lf 15504023779))) (node (node (lf 12013707411) (lf 3318163) (lf 12013707411) (lf 12013707411)) (node (lf 8707709976289488486564) (lf 8043699236229295472668) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455598217) (lf 1053952271081717832) (lf 114912455598217) (lf 114912455598217)) (node (lf 13355992209000575352874) (lf 7674566193072293806102) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 102815008792731) (lf 1053928084040663068) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437512784544503578662) (lf 123151745466408) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7449731147) (lf 891787500862357512) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 828759099465662500) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074084997) (lf 3227927) (lf 936859779476357194) (lf 11074084997)) (node (lf 15100813457) (lf 918839882200645643) (lf 15100813457) (lf 15100813457)) (node (lf 1581121) (lf 125351037157428) (lf 1581121) (lf 1581121)) (node (lf 104576584816600607743361050) (lf 5903651732698609958920) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 385055) (lf 3440961) (lf 385055) (lf 385055)) (node (lf 3288670217) (lf 1053965467167572064) (lf 3288670217) (lf 3288670217)) (node (lf 125907840311429) (lf 8633977048683239768122) (lf 125907840311429) (lf 125907840311429)) (node (lf 125909316706469) (lf 666609716973174796) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10537312389) (lf 3260783) (lf 10537312389) (lf 10537312389)) (node (lf 11879702699) (lf 94561490010152) (lf 11879702699) (lf 11879702699)) (node (lf 99740291179273090748661770) (lf 1026932871938097228) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726093) (lf 6272613645666841002010) (lf 15906726093) (lf 15906726093))) (node (node (lf 15944730714125) (lf 123154362794024) (lf 15944730714125) (lf 15944730714125)) (node (lf 135801968320663) (lf 1053968763756265512) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510223433) (lf 891797396467007514) (lf 6510223433) (lf 6510223433)) (node (lf 140754200477912) (lf 855785095410728998) (lf 140754200477912) (lf 140754200477912)))) (node (node (node (lf 1630343) (lf 3178785) (lf 1630343) (lf 1630343)) (node (lf 15235113123) (lf 1008916276754251848) (lf 15235113123) (lf 15235113123)) (node (lf 106115557171361) (lf 7379535399074901999670) (lf 106115557171361) (lf 106115557171361)) (node (lf 52232909938767) (lf 6494001586253917896712) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1695903) (lf 3195211) (lf 1695903) (lf 1695903)) (node (lf 129205167038635) (lf 1117021358502264843) (lf 129205167038635) (lf 129205167038635)) (node (lf 8486430125394151096454) (lf 900825484362317888) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 127008828350631) (lf 7453232280287582666764) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14563860629) (lf 3449251) (lf 14563860629) (lf 14563860629)) (node (lf 3288703017) (lf 136347495333928) (lf 3288703017) (lf 3288703017)) (node (lf 1679437) (lf 1035947767908483158) (lf 1679437) (lf 1679437)) (node (lf 16040943823) (lf 7010555466210603302938) (lf 16040943823) (lf 16040943823))) (node (node (lf 103914386186381) (lf 900814492802809900) (lf 103914386186381) (lf 103914386186381)) (node (lf 11585104751532957909018) (lf 900814489246040108) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6107619411) (lf 936842188833816618) (lf 6107619411) (lf 6107619411)) (node (lf 16577847487) (lf 828759099868315690) (lf 16577847487) (lf 16577847487))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 7305793455477668479024) (lf 1138821)) (node (lf 10805829783) (lf 126450682724363) (lf 10805829783) (lf 10805829783)) (node (lf 12684992669) (lf 9150611975841031946284) (lf 12684992669) (lf 12684992669)) (node (lf 52232641470535) (lf 6051162634893771505672) (lf 52232641470535) (lf 52232641470535))) (node (node (lf 42334217707533) (lf 3440941) (lf 42334217707533) (lf 42334217707533)) (node (lf 125355869642884) (lf 1117004865827602439) (lf 125355869642884) (lf 125355869642884)) (node (lf 14161584323) (lf 981884780365398070) (lf 14161584323) (lf 14161584323)) (node (lf 141302345375905) (lf 7305766411889671651336) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 14026940553) (lf 3277145) (lf 14026940553) (lf 14026940553)) (node (lf 97318390292621) (lf 8412535038512355262492) (lf 97318390292621) (lf 97318390292621)) (node (lf 4899512329) (lf 8634103152771341254720) (lf 4899512329) (lf 4899512329)) (node (lf 827433) (lf 7969876226739257507860) (lf 827433) (lf 827433))) (node (node (lf 972878684649324680) (lf 85771235524636) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12282388643) (lf 981894675969933352) (lf 12282388643) (lf 12282388643)) (node (lf 1062963875027697860) (lf 9150639022727563657306) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 679987) (lf 7305676353091263610912) (lf 679987) (lf 679987)))) (node (node (node (lf 872488965) (lf 3162383) (lf 972891881070067792) (lf 872488965)) (node (lf 106113677910173) (lf 1116992771199516683) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691372703) (lf 918844280247222324) (lf 106115691372703) (lf 106115691372703)) (node (lf 2040025) (lf 7231790284410349322248) (lf 2040025) (lf 2040025))) (node (node (lf 7526974222789667537028) (lf 3391803) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1035927981061849222) (lf 1026940571136852058) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907571876035) (lf 9150611981338590085174) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772475619) (lf 5903624713299868942348) (lf 15772475619) (lf 15772475619))) (node (node (lf 14161207443) (lf 3440993) (lf 14161207443) (lf 14161207443)) (node (lf 8707709976289488437388) (lf 1026906483659030556) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7969930299079227113608) (lf 8634058121173113978952) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 130307900334283) (lf 828755799991205910) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 120409073885339) (lf 1116978478823964700) (lf 120409073885339) (lf 120409073885339)) (node (lf 101717107957911) (lf 1008926169741606952) (lf 101717107957911) (lf 101717107957911)) (node (lf 14027448523) (lf 738667312957390860) (lf 14027448523) (lf 14027448523)) (node (lf 7986798679) (lf 101166076379172) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 13221601413) (lf 3162395) (lf 13221601413) (lf 13221601413)) (node (lf 1335331) (lf 1026926274868150283) (lf 1335331) (lf 1335331)) (node (lf 1441187619047604256) (lf 1026940568519524404) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14698496154) (lf 7305604282303086018568) (lf 14698496154) (lf 14698496154))) (node (node (lf 1187979) (lf 3547567) (lf 1187979) (lf 1187979)) (node (lf 32438613270563) (lf 1117015861950873696) (lf 32438613270563) (lf 32438613270563)) (node (lf 47833655337027) (lf 9150503897146556252218) (lf 47833655337027) (lf 47833655337027)) (node (lf 125909249589412) (lf 6272586616372495335436) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1237015) (lf 3408241) (lf 1237015) (lf 1237015)) (node (lf 11745452199) (lf 981879282806915112) (lf 11745452199) (lf 11745452199)) (node (lf 129206509478091) (lf 8634058123372137234508) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906480301) (lf 6493992588950267789338) (lf 15906480301) (lf 15906480301))) (node (node (lf 51129505521677) (lf 126452897726504) (lf 51129505521677) (lf 51129505521677)) (node (lf 9076626847213796245654) (lf 94563771777068) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709085573321) (lf 792721503602212896) (lf 123709085573321) (lf 123709085573321)) (node (lf 140754200232120) (lf 936849888703545382) (lf 140754200232120) (lf 140754200232120)))) (node (node (node (lf 79791760605864921497911300) (lf 3178789) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 29140078338083) (lf 1035937874518523976) (lf 29140078338083) (lf 29140078338083)) (node (lf 141300197695649) (lf 7379562420672666271798) (lf 141300197695649) (lf 141300197695649)) (node (lf 12913153249393488019486) (lf 7674593206973476683784) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1140957193) (lf 3342667) (lf 1140957193) (lf 1140957193)) (node (lf 129205167022243) (lf 918820090991149084) (lf 129205167022243) (lf 129205167022243)) (node (lf 1646665) (lf 8486403099391829803072) (lf 1646665) (lf 1646665)) (node (lf 1108016365720846534) (lf 7453250294686092181516) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 12416376969) (lf 3219847) (lf 12416376969) (lf 12416376969)) (node (lf 91880723694654925561987088) (lf 1026920777309929512) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 44535388872717) (lf 1053965465221333078) (lf 44535388872717) (lf 44535388872717)) (node (lf 1076488969238724782) (lf 936849887898239002) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 846764701413228692) (lf 1026915279751708683) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 105016045559963) (lf 8633977040986658373676) (lf 105016045559963) (lf 105016045559963)) (node (lf 1728707) (lf 909823889604427824) (lf 1728707) (lf 1728707)) (node (lf 17181819070) (lf 7453277332776530870314) (lf 17181819070) (lf 17181819070)))))))
set_option maxRecDepth 524288 in
private def p40545 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2642ba51cf80ea0d6407d51cd8a3217628e3c213011a471a8e5c0e701f20e228e4c3b5223d471e09883b522b147163e19080a38700fc05551c181ce0e328dfc82d112d46a608485b3235146ee2d58069092a46ea8dec0692377143427451b981ba210c416807ea36f1a742f84849909203728dac30b071146ce0348162a363038c07a8388a35f1cbc2ad51ad87620aea8d5c82d121d46a616b8513102f01a440b51a789861b828d2c83f01b9444688882aca34701a4163804300f5468641688a6a33f041c1658345223d467603480450a3e01f28cdc20701c603d421b919988ae0e3288fc069228624dc44682ab002a001c88f514380d220c442d9142a26f44dc15848cd92b223328cbc30b0709449600d80dd224a204a44dc937113523964b788e4a32b09a419d48f391a223ca8c9c4690719464649b8866910b221406e518f80ba0c948c6c2690529210642080dca317045c1c2512b84ce44aa8c4c06122b9461e03480ff014e01f48c2c82d1071460e098816085cf0fc417351818cca17dc338865492c301d44b04d6b9b2a15446b5517781ea45da8bfc08f05cd45f61ba8460a2f7133436d48bf930a22fa429c85312fa212c0a7517980d2041c105823702c244ec43d517781c60e328b6c11722d945d6090838ca2e7244c468883c89eb01dc2e0849b09e945c61ac838ca2a3024c08b832b22a145be4ba88d6a2db0cac1c4516b86b20aea8b4c7e912e626144c1516789a61b82448c8b112c622424b0c35912c117ce2f98692924b261449250eb8f7a0edc166845a917b43ac45e497592ee25d2423c84701b945963da83950755458e22d8827904e22f28b0c3950751457e2e180fa903b044c40e515d84ce0a52885c0e301d2442a8abc7b5072a455a44ac0dd224a2252449c97d112522264b78888a2b721ec416c96f1059454e03682cb22a5456603580dd2272059a8abc3a921c20fda8aac98f1179454e020807a906f25fc41b50818f421fa48408968a2a3017405e514f92fe225289bd1371111451e0369146a26708240e980dd0152221641f897d10692076049805301792046442888d1022207441488f12265453642180dc902f037441f88431022205c41488ed226744cc03f514b81ba13a4421914992de23b28a3c2650559451624a862109dd450e03d800502c1450604c913f8b7e03ea89ed13901b944d689a80dca27725bc42b513990ae44de4b78842a26b21148588160915320744545133801213a2898c97d10a544be0358043020e44b603d910d81ba4434414512b86ca01d41e082ba90cb2564432511ba2362212894c21102c1449e4be888490c325fc43048e992fa23a2892c97f1081448e43b8238839302540e4512181c60e1242cc85912b2222a88fc16100f64476429911b92fa20a288cc879222f25fc426429f812e0a7a88ac81d111925364c2894ca227045c1c45111911a037440e8846853f0d841824297852e008c14f41cd812a0732887c2650555073609d81cca21b25f441f510b80b602f2884c07506ca258613382ba904320844b0510780ee126c27c5105804a00e414a509780b2425a4c0c9810fd1440e266860e917702540e64825904a22ea870d0e11179440613882730f5d43fe31d87d6a1fb06ac0f250fb92e622b64c288aca1f317f487bc4c70c1d43d61b5845aa1e71efc2718622a1e317f430850e98fd21a5487489829047250c41190ef91b61172876d0ab0075234e3128610904f209c46950eb904e234c22e48b7931e22da874c9851279439e119845ca1c7092487150e58456438e0ac81fe915f18a4604481f915e117440f88d6a1c3263c45550df875642b63f490ad115d1f563d887d492d725ac3d049239246263c43550dd8f8a1fea86dc92b128a231286cc98f124524564c78914a1af103420783a30605435643790d392ee22ba868c27706c60c0a867c361060143361af8302a1971d6c269859ea19318dc40487d68bf717ec25a801b11c225f440745f392ea25dc49f45e98bd2039c2f9426b84d609a420850c7881a104404b826906c20c0a191c26906460c02862c43b08194276251909ca18702642e284a30ae942fe85f90c18e161c6c6b850bf9ade1c446b550bda17a3ad42858eaa8fbf20243ef50bd8a42143c75450bb882e1042464c97d119142e640390b788361fc285ac07709e942ce47790b192b22162857c0ed01e600ea856c977130d42ae135826d0f5d42a603b85c509e9429e3e387dc925f25f449750a58f8a1f6a851c071023a021a850c47b0719427e2ec88e912fa242a84ec0990b8a15b284dc69f0fe1424e04c849d212542662e080770a52126c27b509780e2047c29b8086a12b01c42e0853109ed424e2c585bf0ad942462e0853109e9423e3f4845b1306261446a508d8ebe422e20f87f0a11310743f850878cce1f8c2a890858ca6420e3f489232103263c4c0507f86c60c1283ec26f060141ee3f185510e6d41e618a90778fd222844b18988a0eb1d7c3f850738fc6199c2a88656a0e31bf483145df8bbe179c07d506f8c8a1f6a836c143038d41ae3d887bd0fa941a62ff86010075419e3d887d50f2a0ea2832c7e5073610941fa506384de0d7c16150618cca1f8c33885f70ca5417e33585829a17342c314862b19f5342e67b862d1a1541766878d1d0c4e340a82dc379062941662e985d71ad1) (ReplayFast.packedGroup 6 0x496a93cc5af11e949de039822701f549d62348384a4e711d43f85271807e14642bf807d24df4614054526d8eae1d42935c7770ff149a635c86daa4cf089c1ad846907861152932c66512d1498e1ae8384a3c701cc8f15261824a17b292fc34f2299497632481b4a4b711bc1c643e1865a0f8292cc49109cd495e099816ea407089c0399202a4ab08e40549253906e21e2928c01909cd493e35c8750a49b456c11c524b8cce423a924c39507e9491e2bf80a8a48b0ec422a5243807e01ea920c1d7029d48fe2e090b4a47b0ea445688d508b548ee3478238a473058c42c82b2a46f17042f543e1822a0f82199c33306621fc291ad155130111b623687f0a467126c85a52318072136a917c523010547b63ab91eca45b058c898884aa45718840b3512391ea448a135c26b052948a68d4914ca387470c11c5217a42e1152913c02b052948961f78454a44742ac14e5221905a01fa90fc5c9093613da90ed153243701044265219903622aa90bc3690ff148563759213892213a2908c5c109f9483e2cd80c0a41b1d6419b520b91ba1fa219cc5c901f50cd619c87ef066947b614a826d0ea1473648585d8a38f1d5c3f851c3a35221ea8dec84d00f9455e0539157107146ce4168082a35f04642cc80c0a35b20e48d4c84f029d46963f488dd08b91286250849f0f5d467e10a88f4a30f01ec88e9128a14b200c8525157905a01ea8a2c98712861a4289bc1230bd544ce483898687c317c48fa85ec87b30f643d383e0908701d4421488581162212888c06d222144be03691368bf7040489945f98bf217ea82fc091235120460378810a0bb082c89742e7811e0b9a685c10b2399263e04891ae931b16f4340498b86a2471a4c4c5b52289261604591869307342c82e497f841647b24bec077235925de10591b292df082c8cf496b8b5a46f24b1c08b238525763f2915680ff01a403f407b80d201ea040c069010101f6034807c810701a404147378fc21cda39cc7e10e711cd63f087348e671f8439946538fc6194a368c7b30da106c604681b0855701b415540ab811602aa174c08f05d106ce04681b2836b02340da44eb80de13aa274c06f09d1029e04580a68aaf02442ab44e780de139a277c06f09dd13b603784ec855f01b415742b380da0aca156c06d05590ac603682b082cf01ac0b3416380d6058a0b2c06b02c9058603581608aab02442aa455981221562054c08b015102b604580ac92b7175482f43ad8f6a0eb21d5c7b507550ebe3da83ae87531ed41d442ed811e0bb22adc0910ab50fd63f283f48caf1f8c32b46558fc619521fdc7e507f50fe63f283f887ef1f941fb42eb811e0baa4acc97712d5245e4bb8916917325dc45c494792ee251a4a2c9851305240e4c2890290db2614436481592de205248ec96f1239213e4b7884e91eb25f48d2480f92fa203a46fc97d11e9237646f88dc918f237c46348b591be22d2452c8df114921d646f8874928725144a1492b928a24aa483c945120d21ce4a2887292a3258c4a8490592c624124a4c9631291206e4c7881a9297263c4a548d191a2257249cc8d11271248646889209227234448948e791a2239a49bc93712b5220e49b8882926b256449a491f92b2247a43ec95910f9204e4bf881291c725fc471488192fe22023f4c98d0fd1261e4c587e89307260c3f4496d93121fa24b4c9870fd11e864b687a0903725a43d0401b9036006a40cc8190035205640a801a9027204c00d480f901e006a904c3f104260d34219510f80da443a894c13100d644a28ffc20923fd45ae03a916aa2c31ed48b051818fc64602903c7c721fd434604b90d0a19b025c86650cf812e433a191c0970645424603b90908adb02642b640c581260312060c093018141c603a9070857701d415d456f813215ba2b9c0990ae50b0e03a82c2857f01d415f42bd80ea0af2160c07505810c2604b83088603025c1804303812e0c0a182c097060941f604b907c860f025c18344f780ee13da0b7c07302dd02fe04980be817b024c05e40c38126030a043c071010d41b604a906c838f02540e341c5812a07120e5c095039513e603b84f889f701dc27d50a9894642a2851c0572145418e03a9062a40b20143f8520386d2457a426c82b12fe21340a752018eb61fc2256c6bb095947fe046812d03a206c28fec6c5007547ee2cc85eca3f30c648fbc8b11143258c45051538212454a8fac59b213511fe23f87f10eb60a628f9c347021a11641bf51f1901a106c83a51ef8ebe167a8c1c21300da0ed48c14f1783a6075c7cc81871e2d13f603b84fc919744ec4655191882e103a467d143111b24dc467448ba3222232241c48b0fda120a47fc8d111fd217e4be885ea3db04ac0b051eb867a47a608b838ca3cf0f941c651e586b20e228f1c21f01f5225644a82eca0ff025c83f484580e2015c04346518ca2193484040dd908a03728d6c1250b8203ea442c8850155215e1ae838c908701a406e8069108625bc42b91ad02c1478622c8236a3bf046410251dd91d220a28edc86111d547668618708a3af15dc2f651af892a46ba89bd13701b9443e1a5910ea3ab19bc84051d3824a474247bc97f11ed474604b835701f515c604c8570907f01a406e883f12fa20a403f8007222144e606e913902c523b606e883f108625f44b7882911da01f400484e68aeb)) (q (ReplayFast.packedGroup 6 0xea297fc6650d254be62fe8614a5ef022c04792f2a5cf02ec972c1bf04054b762fe84d30c294b3e4c0894b0e6d3766266861695e325b44a8873895df2304869916495cb0bdc85d4ad38d721d2a560c5650cb52a66439898694c724f43484a4b895e183a51cc1bf0cb9287e35e803a9367238c48643f987f220145698091011628e44618905143e4b3c50f83f9100e298c4028ad3147223144398a81136645544018af10f62260404680910fc61f943f08ac114962bbc2b281bf1bb1287e1fc880315e22014569866b1532287c269871b15c9287e1fc880515a6199456085fd147223044ba90d310062bc430a860f028e189450f92f707554b260ae861495571af435d803a950319b49644a3995022b041fc880315e2201456992dd12e628e43148aaaa5bb0fe44028ad3011a24948c08aaa94732a0456092dd07f2201456986650fc6200c57887b10fda41ac51c87cd25ce1ebc97c8a4b0896200420587630e8a2bbc97a92e4a5f3023404783fb25ef1e543ea52e7811a023c1c8839d25cd4b761fc880515a619943f1880315e21ec404680910bea420c32b4a81a5ba2bbc2fe92f707f2200c57887b1100a2b4c4038a630122022c32d865d0aca2a642ea85851212241443a896d25921f9454052f787f22014569866b15324bbe2b292eb8bfa196a96ec3f9100a2b4c046808f25d619b44d985fd0cba06fc96e52eb87f21f844018af10f622014569880714c60234048808f130e2604439894b25921ce44d9879d07f6292c96fc1bf140317f432e49e18f4a196a1fcc3f9125a231c494895111424bac57792d915ca4b7c3ae89e114014bae1fc8929125a231c45092df13c21d6450052df811a022c04787f125d6280418b837925be298a975c08d011e105c96e49e187f224a4450808b011e0c5c1bb89e0a5cb02440478736a58f1eec3ea916fa2de1172120c251048203ea540ca4b037e26ca4cac1590c210fe69638ad3132a0224046808f25de0fe49728ac125d62a6433789b30bfa19740df8a4b25ee4bbc0448995258e2b4c1fc92e515824bac54c85fd0cb619bc4d988c311424be454087f10e761fe297cc08b011e107420f8a6314024bce1bc8316a5d7159432f92f90cb54b96046808b011e19a433389b315321d5c97543f995de4bcc54c92c715a60fe43d28a8087f32bbc9638ad3011a024404787fd0ff2108c3b183690e6e1dfc4aa85c311ba231c35392e507f208ac5318a4b08be0de450092fd8ebe4bee20b87f0a5e7023404786670cde2b044d985fd0cb619740df8a4b25e64bde1fc83fb08460e6c3fe87cd14714bce9638ad30122023c46088c312ea254439b873925b21d8c3c98ae50ff24bdc3e286250faa2bc2977d2ef25e62b0297cc7a50ffa08943fc83690eae1ddc3f880fb07fe179494682510d4d4bce9638ad30bfa4bcc540c7c515022bc297bc6a10d4a183c2df812309a613342f64a818e4e1c6c5408ae50c6a440a97ac95112d94bce2fe865d0cb60234045808f0ffa1fe4211822506d2171c3bf87430e761d1c3d787f1080a050452581c50fca0fe40fb88c71b821fa2977c08d0122195c2fb8aaaa5a70bdc3a652c7a5a60234045808f258e19b44d992eb8fe2107c20c8a1f1402292c1ca83fb25de230a973c3fb14954b1e96992eb14c64b9c52592c70fe14bc63f487910fa94b1e045808f258e105c4388a01143e4bbe450831905062782973d2e70fca023404792eea5d7023404792eb14961f9450f87b525d94bbe50f92ed93020e548aa83faa5d74b4c974c4150fe14b9e3da8a1ea5cb0234047842307f210ec52552e385ee102a970d13325b54b7e20a92dd9496287c96bc39507f54b561348302a5a74b5496b92d325b62a643ab875b15de4b6457252db8122022c96652d38122023c48292d315ca1d5457787e10e721e344b652d392122294045808f25b22bbc3ac92d314014b66048808f25854b5e96a80910116254c4a88907259e1d5c3ad8aef15ca1f843d9896ca5ab0244045808f0cd62a643af87570eb628045778ae50d5e1ce44aa88a525a70c6414289e0a5a345a43ea52cf95324b362ea8584a5970dac1158488a593023404592c4a58f1064963866d13654b1e046808b083226cc962c23303cd249e8c0892712ea1f52961c6af0e714b062e3877ea57f241443852bd80da23c48a49115229a004415652bb812216dc47a52b98126045407d52b780420a5295ac49b0a5642d2959c05f017d4ac6030829aa55f125428992ad89d24aae8ee807ea55301ac31089892166059a953c1db014d4a961a3845908654a8e022810905ae147c03f52a18d7e1d2a94fc34708b2211c4468432a53b040c2be804b01554a6e022850709d240868ee807ca03f4084812851d203d4086283851120414a6602980bea52f170c3bf5295844604ec0e252938ebe1692948c6430d45494e053925304714a3e10b83b502c1493e3aa924ea51b07140e481430cb547f636391fc8de71bcc37c87aea51717f433052898d921eba943c7cd0ff1225625384a50f5d220e047834d07e2225200dc88300354a1688d82aca3070ed48c18859055512061ad846924f511c62388479890211e43f8447183f6426c1c6838f01f202ec2f7446588ca11c43f8520f865e483a941c52f21694a061ad812108de0e1293fc671047149f68fb8314a4f704941c6525b8242) (q (ReplayFast.packedGroup 6 0x27c16e82df261127be0d58ee2936f2b8c07680df0132024c4db8af90eae4f8a4dbcf5b1596199450493b505c23d6c56587e512da4e349d988a10846201c0d589bf083a1fc4242875b06d6289c576828b062926c63e086b12101269e40589a6935b1ab43d9908093531f14405895d134f18fc3ed49a381da037c2f8499f80620aea246c48d27ba024c04a899f2792268a349d34f0d25267e0d58a350cca1f9404a8a2f230219c44958ddb130d12364ae93dd2786268c0d5848d13dd02764ae93e51e5602744d18f5b146606ac246c0990126007c04b80951ede3b8c17080a5062228ec51691ed1ec102769dc895d27ca027479587bd1eb6267c24689a715763d6c50c8099012626a454885a509a61c6c55f49a98f621f943f48945116a25cc8b287d5028e189412c819c934f1ec40758031012a19a40d5839b0fca3cbc3f488c707ee0ed415d8f66891b4f949dc895d1e56267c1cd87b10fca024c00f8095091a19a40d587e927663b8c79788c706220fdc7b083b522ba3d9a246c09d1eb62aec12c87ef0fd6257407580df071212324cfcf5b135a267c4ae8099012e269c4d4871b1362493c4cc89b6934f1d6c9ed499f9eb626b404c8093133e269c33389a90b4a134c9ed49a787361ef43d887e50fd2251445a897322c20eac4d387d504f6051c4d886250c221ea436e499985c215448014431900e480204ec093012a4f249f2809d08623d6c3d887e5135a19943f488b5133226c44cf89a7851645824cccf5b135a19943d887e5128a25cc3f488b5133e1ef48b287d5028e18943168dd9134d10c634189a3083a283204ec7b10fca19b404e89811eb6436451981ab230228ba04ed3b912ba4f9438d87bd0cda1ec43f280990126022404b8095130e25144a189730faa18a404e8aaf249e2aa204ec39b0cda0b849c68f6f1e7e3bec8018431085e02740e9937d0b5616d434a495d87d625744cc93d727cb1ca44e153e38b4a168c26385f0a7c30eac9efc8b512f61f529eecf5b14654f5e9eb8f5c952319bc3348a90a7b71c6c4d853d7a7ae11f49ecc41b260d4f5e20d93ab8126025c19d83350eba4eaa9eac6350c1d4f4e1c983aaa7a3024c04a820293330fac4ae899913914f3604980952797056410153c3883a024c04a93ca93931ca44e44a0d8fca1ec45068a352786459445a87e91eb6199451953bba1a64582984c5490a9a44927aec7290e36277276dd3090fd12756856916093330fac4ae8f2b1db626640d58f5b0e522752770c757100e1fc276dc30b003e00c47ae93cd1dc20a5476d4f5d81d60c2c06f8093012e025476f93bb1eba0c4c1c48f6c9dc3024c04a8311061a3b829e7c2e1276526663948998a79b0c2c9cc53cb84a608029e4c24b02b207f29e3c5510e654f162a88652a787024c04a93c1828e080a4aeca532772257479589bf251706ac7afcacb1eb7026404a928a9db7024c04b80951db63d741878f5e9e5710740498095049608024aecf2b1eb627ac513828312b93cae7ad8a4101d600c404a93c1057627ac7958283144d4f0618593bb803e00c414a4f5b948203ac00f80311412106c9dd82bb13d6289c7ad829b277f1d7485c4f5b8126025c04a833d0eba2bb41438f2b9eb60ed479553bd8e3e27aa9ddc41b0126025c4f58a2712ba09ec143833d0eba2bb29dcc0e9005e05ba9dbc8070ff93dee0d58f7aa76b1ed451353b38fca025c04a83fb1ba648d29d8c9510e694ebe19d93ad81d6037c1c652af8b664aba9d5c01f00620a6a9d4d2f50e694e9e4b688210f114e963f28944a71b1f949c653a38f7a0ee43ea882512f54e862f885a2a73f0e5486f539d807e461603e918512c54e6e1b58788a73303ac06f8388a72f0d7c13782bca72b46749c9d11d02c14e461ac9386a71f017c060538d85c226048aa83f4a71709d413b87aea713023c1a18846a70f099c15e5385a606107c05f5383824a17ba9c0c12108f60e129bfc5b7092a1bbc277537d826244e29bdc0910b6a23d29bcc351043645329bbc6870d1e3ada9bac6850cfd4dce08b831f01814dc6112936f880e07129b6c12126d7088407d53698b9213ea9b3c35707114d961ab831d26c709a4180506791aa235c456897520cd4d8635786d0a6bf4d2407d809508214d763d89169a2d241aa9adc379211d408681084e6a6b31d4c3ab856ca6af048c08a8ed2a55716b428692ab09d94d5601f857b01514d4e3278554a6a3219441d80a8a57716dc397834f020a15ec05488351126237c2ab8559001a006495d81ad05d94d3e4a18986a69b042c2d59138a697013c0a75349812e0d8407d5347a18642749a2c7570e9946f628e91bca68704ac0988ebca683166c2f7533f828222ea99ec813105544e60359138a37f46fc8bf533b861e4ce6132917ea66f019401d5335900a1fe2999c6c126631f3c3d7532f8686098c18682e8a65b16ec37384e8a657088c09d816ea6171714985513d841644f40b25329844a101c1b08454a64f101c8675325865e0e3e08b80c0870f0e3c0728386a647434c46b532188720e74205531f8176081298ed31d16ee1c7c638531d8e521c6c5b8531b84b21a9298cc6450d494c5e09a81c4a62b131c30b53138f521b6a988c5fd0c1d4c3e1b18322a61b04642f7530b894613da984c87503d14c1e3ae87f0a60b1ed44b6530382320302980c393116a) (ReplayFast.packedGroup 6 0x3ad603b8eb51e523c8c2918f209e5314442868f289d6b01dc03894331c8111e675a8479206640fa84dc6871cd540ce23a940288f31fb43f784ff01e603c407085f10d4a11e493d4eb589fe03cc070807700e601c475a903f20663a6474e85031d2e426c2f85033a07e13fc07980e100ee01cc03885f1206640dc28e909b205940ce81f84ff00e601c428385112066426ea1d909b034140fe03b9457227a1444286903ea27b40dc2919034a08f01dc038851321793ad63838eb508fa500a7d7c72715653ad60c386a5280613fc9fa8469249a3ebc2878e6d80e601c47368eb51caa1a243108aa69f5f16e403a807300ce14342888faf1fe63d5482381070c42264489e524d89fe4fd403b8f2500ee01cc0388e691d564ddc728861b154d392613291108e0f512c2898e490e0e4934a2d51478696451aa1dc0f301c250eaa2dc80500ee511481c5459900a061c354545780ee01c474c8e9d0a123a6aa25d24d2895515672f84170389514e18783131ce1513652c837913f5512e03b80711d72143c7565445830e1a92a1dc5970bd950e607880e107114ff60df839d08194f7e3e693fca49b18e43834acfa7be45924d3d24d23451c1e4d38e490c1a392438389a7159e13fc07980e100e250e474b8501288950e64d3818f1c912b3e306850d09fe03cc07080770be2063ca1c49a78e0e144c27f80f301c201dc03885f121791c1ea258e49159e1c1c27f80f301c201dc0c789a72875512e7248acf00ee01c40c78e98959f01dca2690548e0f1c1ca078adf1c92512c2698721159d5136383940f289a2b7aa28c973115a4f4aa27c3b52089512ea25944d8c562a9aa25c4ff01e603842f5860d00ee01c47558f258a4a149c8284e4980ee3924792544989fe4fd2724c5131c9150ce72385091c8939260388e488e0f13fc07980e100e21a0c2eb87072866511e2f88e44a88723bc8a490b1229a003c0b154338d06503ca1994429d4b141475254438bae1c1c27f80f301c201c4a2194458be23a6aa21c18f0e0e01c407980e109fe175c2f88eb4a8831adc36e45fb811a17eaa1fc35123911c1e38385d709fe03cc07080770a26149c28f943f0be24142a1fc0f301c201dc30685f120911c1e2898706a87b22b41d747078bae13fc07980e100ee50f2381c7070f461c0aa1ec5f11e4150ee2f89439a06a141c8184f5983b650ba772cee51eb2075c7744ee583b607447725437a2620582a1ac32d070944f61da8351227950ce3168627156550c63af80bb0b4d4df6108937c9caf25cc45683a89c37386c70e81d71cad386e0ed81d11c3550be8d680a8a85b264489c542b80ee01c42858e98a85301dc038850b1c814ab600c80072559509e03b80710a1639a2a12c04500fa508e25b942191c620aaa0fc077283e143428c8f1ca83f01dc0388e410a0238fa4d3c50d0a3240b21f3c7c907ce269a852c3eb214950761f488030fb548f61c9923ca8370dec230529b89224a6aa0cc4910969505e2489414a81b1f14a0654159056238c25a541387d6502aa08c37b14b1503e3e2863f281b200c3eb540b8c7e429298fc41f263d502645683aaa80f04ac89c54058756434c49f540381e203841c65401863a0e129ffc43b082a12229fec07500e6112c1ce83e2a7f70b2c1638fb6a7f301dc03a93f78d6e1c12807c07700e23a64165900ea1e70074015829a922b43cc348891512754fd607980e10be14fce41788ef0a1a139c004807ca7e31d1c3a486fea54b0834952481190220ab29f7c7a90f5a09e29f6c30906060e749f5c41708194fa6248850309cd2cfe59f862916914f9e1a982aca4431764910890ea7cb172427b53e38d7e1d4a9eec59327b712742b653d78f9a1fea9e7c349020645329e4d10105754ece20c87f0a693193c0da4167842204c40b3532180d60864423530f89561eba984c34b05654a1609f816ea423044c04351ed89b20184370517b8402081409a88baa2bb171c3a184ab0add44ce12086a6a16f25b44a88732a0df25444945003882a4c827dec07300e209640cd4fb580ea0af401880fa9ec3248c0f34f3f8f961fe2797c80d216d3cae2a092110a893bb63e68441276d3b8e11093489bb71fbc10081ff00b6030255dc6b9249e4c3c3a54aaf8d6e1b6a554c6b905e21d32548c0a5147725b44828588946b19ac899895a94671d943588732945f107c3af80bb0675134625f84d1007528b631c90f09433017c0624a0d8f6a27524f7ce791fb2141c7ed49b79f8e3f743978fe4935325744d489b7134e27244eecaf30e2a27aa4dbc9a9136e2726394871113c526de4d489b70f8a27aa4dbc7150f8a2bca4d4c7cb013a26a438d87290e4e27744cc89ce935325744d3809d13d61c7c3958aed151a26663ae870f8d6e45ea246c96921a60ea204ec09d13520b7e4e48a52814713342a0409fa50a01fa04ec95d013e203404e87c520dd027604f93c3091a02744ae8a09137e028c7af8a09278626fc1cd81ab0cd20b7c9e78af885bf02640498097249e1d5c57685a30ea2178435f8a8d0e1e2bca051c093012a2a8c0528f5b13de2b2a04fc48d073602744ae8099012e26a45048f5b159626dc551809f13322be204fc09d13522574246839b136e2a8c7ad8acb1412265c04c80930112007c04b8031012a493c5768a27053a0a2c7b08eed1f7a3ed40d681af0146)))) (q (q (ReplayFast.packedGroup 6 0x3b949b881c51f3e0fbc99d4e7d88ee0ffc38380771cd2073c070801d017e149428f8fad0b323eaa736c8030fe139a603b80731e6a04ac03a921d1f2d1c1e1ff807700e61c1c7348e7d1cda082c2928f509cdb0ffc23b807700ea01cc7468feb1ea2408c73691529d1b0ffc23b8107008201dc03a80730bae08e443d882d109e3a3c8a98e8d1e793a3e03b80731e863a36095814e9cfb0ffc2928e690e0e0ffc23b807700ea01cc81a8feb1ea204aca01845708d2513c8bc4e6d8256486a734c70707fe11dc08380ef01c201dc03a8073005200740e781db03a239b47f58f511e1e3e0c10580bd038a0c2c1f78e6922a20c7c7e19007234609841a591be9cd300a407781c507de01cc03b8f5100ea3fac8118e6922a60b2c8e48829208a224c9b89339200d39b629283fe9cd301dc014834506a20d2c80d93711ff9394631c86a89c5b11dc0a3819980e601c40cc470789fe03cc07085f108ee051c03980710c72066a290c01d244d0ffe03b807108ee13fc07880e100e63a64728812b0a4239f47558ea31cd2082c0b1913b10f61c1c7568ea907fe04040868e2d1d1e3a34736847d28690ffe341807100ee01cc728820b04720ffc0ed8e8d1c593ab6341807100ee01cc728820b0256058c89d887b10ba24e40778029021e08e40e781d11cbe071c3248ead0b5e19ea753c1db1d4d3ad60238ea7820202a2751c07700e239f40ca8eaa9cfb01c403b80730c4a051c07780291c8e39f47168ea31cbe071c0f7819a9d4701c403b80731ca2051c7238e7d1c5a189409580f30422058c42a88611d4626ac552861703564f7475393491d593a8e038807700e63944095821102c6215488b88611cfa38b407981cf029e06cc0278ea327ba3a9c3278eac9cfb01c403b80731ca204ac73e8e5f042248b478d4e7d808e01c403b80731ca204ac03a8e7d01e203bc01481c71176073c0a7884b109e44c441c928f02c63a7c065820b080e029c7348e8706160c3c9c08e8e9c8f1894878452180e201dc7238ea91d6a14847554f1b808e490278cc84f10c53ad631c870687ff01c403b80731ca2082c09580751cfa03c407780671d6a08e443d8879227621844bf928f07623a7c231845507de0ffc8ff8e5e9d6b01dc03881db1c5a03bc070807700e200a400e81cf03a2515405e4ea583b64952723c70708ee051c72386450e4e1cac4f34e479c8e3a76038807303353a5e0238e9382023d62723c07100ee01cc728869d1d5a186c755470789fe03cc07085f10e0d390e36d8e378f521852383c07100ee3aa4a0785d70e4e2b7a23bc4ff01e6038423b85f11c6e1c1c03b80711c863a6474b85011d35390e3838e371c85391603b80711c8e3a8c28b8ea89c87390c72244778c7211da746c69b0fe239b607980e10b3617b2723c50b1d493916038941f1c8938de23b8639289238dc28c851308ee01dc81a818f1e41390e0c784769c7f0c4c0554e398d3a4fd271bc0770e0e144c8168477031e3c72553c67b12722172383c4770e0e2a9c71c85131c6d38f631c85ea9c6f01c427f860d01e603840398e372852188472285eb0c6e3eba71cc4770c1a1c1c5538e3d1c7e391c289862104321a0c2dc807500e2019c7228e390b161bac72189891c9b23bc49a867e9c8f01cc03885131c6d38fe71e8aa709fe144c71f4e41a80611f623e92729c7f01c407980e1288d38f62858aa780ee2a9c71e8f2100ee01c42928e409c7b183423b4aa788ee274e31c9448932322d41d7447f90ba24e433f44798f761f5223bc70708f211dc81f8eb508fe26444e98aa71c7720143504aa7830e39b24e9c99100e2142430c9459154e061c84d499180ee01c40398ea91d563944342861b28b22a9a23fc47f00ee3c9223fc07500e614442868ff31eaa274c813447788ee144c23b8991289213fc03b807508fe3fb478a851d1c7638f47f3447f88ee01dc039847f1c4f149c7a9447f88f211dc4c8944909fe01dc23f8f19203e38ec71e447f88ee0b2c3838991289211fc7134e2ba1f60eaa713c0771e462014a2249fb82120b2c1a288f5227220a4002807a932311dc03b84790e0e01d40398991206e3d2c7f0901513a7188416589d2932301dc383807500e614447a48fdb201e11fe30d89d288ef11e438384ff01e6038403b807500e601c423b8e891d3239e47268e9d0b721864281834504323a5ca2485ed0b32389c0d085771322019c12c8a5906f20df44428005227111dea24847708f21c1c27f80f301e2038403b807300e200740158e3b1c563a4c7558e550c4217b490287eb0ebe1d5c2cd86a5289a27ec181847f1c6538ae383847708f238ec27f80f301e2038403b807300e2007401585ed1c563a3c728861b1c7e1fc4352875f0eae166c4fd944d060611fc7164e2b81c213fc07985ed1c7601c430c85031c7a3a347158e3f901a3c6a715c07101e2007401587f10d4a1d7c3ab859b13f651341818e2b08ff11fca294e3da876481271dc7ed288911de23c870709fe01dc03980711c76390471e8e371c8e18842818e3f287611dc78dd41113a511de07980e10be220343f884770d4911e627f80f301e2038403b807108f23ad478d8e411c8e140c71f927b28763ca42f84f1b88f23ad427f80f101c23c6c28385111e3e4fd493d943b1e533cbc1c44f1b9d6a03c403b807300e23c6c0cd847b24f5) (q (ReplayFast.packedGroup 6 0xfaca054f558e5227121f5c9c507d61ca45124f5388761fea508c44127ad0fae3f580910116023c1f58a11062e3d4c44e88a112962364519845b07f2108c3e387fa9ea72714048808b011e1d8c7a889ed062e22744a5873714421cf439d83871ffd3d463ae8a1d8e3e28727a1c359058123b647680030026408279ec40d0826105c8684f2984ce0afa792d2ad055d3c8e3d587049e431ae43aa86dc9e3f4d643a64f1d8f5a0f7a78dd11d00f93c3e24884ea9dd304640614ee5861a47ca75bc5c706c61d1c3bf4811a55a204275ac26526113ace40287fc9d631c6c3888daa9cfb1c7473e4ead8e3a1c4c3938dac9d4b1f3c35b86fe9d3b3a74751c7110e522e9274ecba70e2a354a746ce8d21793a4e08e838c9d1f104418e90c69d1b144c7924e7f9cfa353c3948ba29cfb1cac3938bd49cd71c2c38e871b1aa5352e6a787111a95389e01f8e269cab143c37582af1116223c85888f302ca03642764e5382264a62722c2690531221608285b11109390633490fc9c6b1ebc2508e338d8600ea718c4930af21552717c26f2199389e07f91569c43050c32c88ba9c3b014428b86cf096d2966943845493a71d5c36285630e9526ce38186ff07ae05ba4d5c2f7066d264e125841d100e121a4bfc3590579203e18f805f01791a7e25a89b30bb11646046813104224492270c39321010ffe37793e6805b138401683ff0a2601cc038850f1ca913861ff851300e200b4039863907fe51242858e5289bf076c73e447d905201ea23bc1ef017d0a9e32e857480cf011c752402d87fe11dc713869f1d1a274c270850b09fe0654038802d003a0a9c26d863900ce137c23e8eb11cd638c42ce812b00e216447208e908b2316cc04880710b2111f627f8195054e18e403384df025601c47478e2f08fa387226fc07500e239fc7478e2080cf007427f802d09b615dc095807500e2011c0338e931cc9019e00e84ff005a136c2bb80f301c201c403384df0be239aa153c195025601d403880671326022c02389ab1d6239fc73585b3092a082c0ed8101029e29644259131101e0a9c4bf49ab89fe134c4d54a93a69e1a6226fc047011604ac105810109be3a9a4c9c195025613fc03a807113263a3c7178e1d1c4211f604885b308fa38d47124993832a01c47358e3113263a4400e84d3264a39024c9c0711d6216cc04880751cfe04ac2c8c3451c66188475b44e193a63a3434f8e27032a11dc09583ff09fe01d40388e4509c218e44c98e7f1cd6082c2c88e91068a043475b85b90c4250b24c9c5d30bae2a4a2c8c01d09fe274c01684e109b603cc2b787551d3913864e98e270b2239044c944df907220dc89d84e102c6036c26f8ea29d3b3904713499393a6164c27f869f1c8a3a340388e9d011638c42eb863913253a764e984ff0d3e39147468e27032a01c474e94271cd53a764e985930aee13fc34f8e451d1a11dc09583ff00ea01c474e8e311c4238942d68e35868a38cc3108e349d3b082c746847702560ffc03a807100ce011c0ed81011d6a3a9441b85d709c239fc1a28e909c8b162c4d5432387fa0c8a719c20b021a44e24e9c69f13a638ca71ec69b0fe1138642a84e1108138ce7468e449c3745fc44d9388954b0ec49944a59825648a2270c4e102c511f627f819501e603842f685f128721a6c322875f01e203bc0708071005211f43f8838b083e0cb420b81c51c361c9c4dd49ab81e6038471e447f8c4211fc290469f9d1a0ffc82384771c660ffc30e81471d3a08aca24869f1f7a093452c89ab1d5a2acc7238611154a1e943f186691d66117475cc4230ff93ace3d8920a9d5b051c30887a50fad3a760a38e9c9c6711dc0a3807300e238cc0cd4eab900a1aa2719c3ff208e0ffc23b84ff01e6038471985f09cc3118434c894311b538ce09580ef01c201c4014801d0d063ae410c85b90c42148442e824d127226ac33d8649038e39840eb864f1c663acc2c780be9d53051c30b4e2780e23a34713942b1d353a8e023808b0256082c7538101107220d489d881511ea0a9c0b04e8f81e603848fd4e8d8a260ffa716c58b0bd9389e71684ff01e603848db807108ee051c383c073033d148610c84338c42058a1ffc70707fe01dc290843309fe03cc0708525236e40d2383c47700e614840388147033d148621983ff00ee148474687070a4e4092383ce8d0e0e11dc1ff8e27028e01dc7928e990a4e042403b807500ce3fb4826834522a620a474790549d3343c48494e8f84324dea713c07700e6389a746c195086539f618980a69c7308640b0470788660ffc23b80771c7206543834e6986f2118271cc14709fe38e430b47078e0e148c28e90488e0f412c28c90508a4311eca01443387fe11dc03b87071f4e39a47d1843328720cbc720443380ee01cc79a812b00ea3e5c0208ee901fe10cc73e8839014e0c2c2908f8d109a468a73ec43300ee01cc79a812b008246a2219c0771dd203fc0398f35025601d47cb804101e203bc0708029039e3b940e283ef1d1a3ea410b8351076a4a3c8e4885b058e22347c6843308ae0e14185831d1cfa3e7a746c02901de07141f780f101c201dc23493711f3e465c73ec07500ee3e5c132834b01fe45fc44b882d059e01ea734c47700ee01cc3838f35025601d47cb83ff01de00a48a983451052224c898928f1f5239a40e78e7d1dd2) (ReplayFast.packedGroup 6 0x298e4928a62a19b069496b50c58406051c1d550bd8bc603ea84dc23d01f541f6225904ca0ab201479f5051900e1fe2826c7cd100141263f287b5273d25962e3836320911e364b2878d0f1e1ce4837865692cb260457890d912c9412e24e86da84ef09dc13486dca0930c2401c8574a08f0e4c90c93d2a08b1324557503f844604ec0e35037903e4f4a7c1c43b1f0540d611981eaa06750f44b9502d850e2f6a813d3d3204b4c8c230493ba1b224ea811c0250535407e10e84889f07201c7c1501ba5ae43848b0501584d21b82807c8d521cd401e26486e08997132c2d34ff3a8a241aa715ce2b20d53fb68b7906a9fcf135c7e1c2930dc13ef63ce83aa9f5f434c1d54fad843a03ea7d5c9691f53434c9e94fa389ae169a578c7e115e1284e0168a129f3f0d5c1c64f8da1aa0eba4d2c02d13493d463d98f509f0f08cc0f24f8584de0d7c1844f838ffe1ff43e58eb69ef31f143fe4f59843a09727a8c7e11ea13d563f292ec9ea31abc5784c358fca1f8461a4f3d8c524b42781c23315253c060859220952319bc5484efd8202494a441c2131105137e08684de80cf04040334ee382164fca753c08b279d38fe03693789c63041c11c4df58b5e4dd26edc10b25552b9e10c92a895b30d448c14ad38f563cf24d5c759135501260248e3e95771fbc55d4ac3842a4d22556c11926812aa61269318953b04149234a9786b64db2547c047254d2a1620c92e694cf041493842e7869a0b9a4c7c5b3131d263610d898c931301bc4c44985807e261252fc5ab1c61203e08b880e94af011c7534a4d8eb22aa2524c11d23c9291e08c938494430464907496381fe258a508c415218927fe4038a1093f31d54569432386c20c8a4f9c053242127963a290d0938b200c86e49c186be41f24dac6650cd62a3a4d7c5710ade17f424e861493371bbc40849658f36195a4a0c1bf0cbd24260df865d0f5a1042480c08d011e4b5a1f5c5d50d2109460a3861483c70fac0f1890104a227144e087eb0122022c4a08909120a22944f24941a5b616144a089fe920327043f58091011625944d789010eaa1d643da87eb0122023c4848905114a266c4b692f713f21fe439d873d1be9266e045808f13e629f452f496592021d543ac89c5138215dc3f5808b011e27fc2ea92db121222944cd89650ff124064e289c1136a299c48089ff25b64afc540490193821fac04680910116291c35086a50b9a08ac2c292bf03cd094696f89c5138215dc48089ff04a2271448089ff13821ed43f5809101162b0c3f1896d120a26be2c289418b9a291c35042518fd60234048808b011e25042e686a704a21cec39e8eff03de3dc2128c7eb1282173435382510eb21fbc045808f0ff21ffc3d387a3089a0e2c5108411135e3c0c3c28ef89443023404884070e823e1c3c28f7892831d643f5808d0122022c4a087f91e7e1ffc3d387a30f9a0fe42268a21080e1d048318ee71ed63e147c386ef260604647c0801d1bb617047714a2187f21fbc045808f0ea610449a389af1e023c0c77e85bf0dde4d647788039058526be3a987590fd607bc35385bf260600949ac49418eb2022404680910116023c39d873d0ef21ddc8058eff1ee24c0c08c81b7003a03ea480c9c5138215dc3f586830baa4b6c4808909120a436445289af12821fe44cdc73d133526be3da8ac30fc625b24cdc0910116023c39d877720164c3477f49418116023c4a087590eaa25964fc831706320de41458a5e9283024455690611585078e1f589c503c627fc4e289c125b6241448488a513ca21d44cd890712ca25042ea89ae93cb27c44f28759149927c63da87e512d927963da896d0fca29343aa89f0935f1fbc3f5843b13ca1ff411587a50f4e1a64862862503da18424cdc9c50f6a1fbc3f5896d0fca266c4d7875513e210ec3ff87fd0e7a28163d3840a93cb10ec4f249f18116023c5248a7d13e127963f787eb0ffe12243b1939a935f1fbc3f5808d0116023c4da8a4d140a079c21d92cb062d266e4e2875914421c7c4f241e387d627144e087eb011a02440458a470d421a942e6822b0246091c1298585121221d40f181e71369078e048808b138217342c28909114a21d42bb808d011e1d643aa80c314ae051c0f189af133629f6145831894af0234048808b0c22185c878906d21263b9a523c9c50c6a18dc523875514ae1c7438d8a8a94af29f43938aea948f2a143938af694431d743ac8ae693ff2704048808b011e2b643ac875513fa2b441458319113e227445190d321b2241c2c384af13fe18540a383ae93ff023404885f50bfa195c55c49f98f961f141fc8711140d27163f58091011e271439b8a330ec63cfc1fc49ed84ce0aea4e2c7e10f6a4bd24e0c7b50fd60244045808f13821d543ae875b153a27e43f092f50e6e28cc39c876307f21e743e587fb138a274683b8316938b108c1bc8a57271a27124e0c9c10f6a1fac045808f152e1d7c3ab89ff15ce1f844e8831706f2297c97a87e1011a0244047873714661ce43b183f90f3a26043e591550ff60fec21d8a4893a31f8483b49c193da27043af871f13a127b6047808b05160c6444f90d3114a1ed41d487990fd1270638f89c087b70e741ed49c58876291a1f5c9c507d60ddc4f64a1d8fc24b3a1f5c9c507d628843aa8a1c87d727141f589ed9ea227b21f5cf55144a))) (q (ReplayFast.packedGroup 6 0x1e942fa87b5249651549788393296625144b4898111aa434c86c83a904f61b843f587fd084652d469294b71a2d52d622d94b5296e0de460a54b7a0e646046ac54b586f2308aa59c7e30fc2367a978ccb1194e32746628671210d492e3d487a525e2492a68ac7e30fc23452978c7bd0faa25cc45687a92965492e64b86db0fd61ff421191a917c631fc6428c811906322c2eb91bf8aa252525f1c7b5244e423c3dd837917c546a63f187e1195d40564bd92f0992f19ac3328c969f5746a42d24e2b8f5236463ad86da9acf10641ce844b0f9a38aa602cc05195317f4a294c8786f2116a607c357060530166548419190e18540ae8d910c2a051c4f287b5180a43f46c98cb928aa1f8c7d54c058f6a108c21d8d670fc22f941c983ab116a22b43f488d52866116c1bc8c0f0cce30126c8cca90eb651f44018ae315be46fc36d4c8788321e943d68c87202a2002643d4a30f4a52b46548423278252ba5f2d47b17ca4d6c6434d679ace30646c88d1b06f21f8c92554af8f6a364c60d8d1d28aa1f8c9ad4ca9a5be32a286bc8070876435c20783630ff532863dd87bd194152a61ce844b0f9a51141f1545d8c4a5172a33c7eb0ff538ae2058e2f07c60f6c0c1945c99531064a518ca90c1e18944f294a90fc218540a3860f0c4a519ca538e2b28f527961ce907d08961f3420589e50f5d32a6a2e87a5295a1064a5787a929461894a548ca90f7a1f544b988ad29670e4c1d4827b0dbd52c608691c2a95f1eb483e844b202b102c1b19014a95b201c21d87fca957260486c9072a9531ed46b38d91196e1f8c3339168a9131ef47f6943325a132a6654947b19322f94a448c86a02b1eb43d287fd08161fac80a54a78f6a1e541c9947b25a152966b38d911a8e35fc33387e32919528e3ad81591c8552863da8d73293f17543359144a93b12742b7549b87461af43d754998f6a51546b4948f1a91525e2a88a34a92b19c45319060a92718a43168d26a923056431e8616a6ef05649bb548f92da154448285d30b0552363dd862b244d522e1c883a8a9131f843da898121b20de4a33908f0bea1eb42119073290f069420653858f4a181c3eb443988724e128dfc7a90d7a1aec8df8614a90b0a0c1d45483856e5206382870128ff172485a50458eb64112a3ec75b276551ee6548667193151e68558294862f106444f88d708b61184211822b0816081416d809b062d4f0631f945c86331ed44b4896d21a622841d6831901364f02a3bc1a528eb0e74225840ca8e70e74225840aa14f191c853547185064b3aa37c7bd244d51b64a288d508c151ae2ea80a50b0938d63e58e34a8d312742b953478b8e4c0640193009a9b1c6c3938d4c9f0710547c18807268d519e30a860f028e18947d754658f76489a7d7cfaf0f221e649f05463900e4ba2a30c05b017940b681692cea8bf1ed46c88c191b46359c65b87e30516199c9564d5f8cd619946af545d82b2185a437c7b510de21d486987e90f320eaa7c3c66d1f0d516e314862d1a6d516633586651ab9515e04381a0a8ab515433386651ad151566c9866b1ac1514e0ac8614a8a3164c30b544f8f9e513636187aea89736643328da4a8930a2c1438b64a88f511c6c986691695511e332866d168d31768308d8698a331443338c5ca88b38bc205543d89aa169aa1dc411081a0d841814c5f98be19946324faf8f623ebaa1cccb30cca32aaa1ac7b125a13a6e7ef82cb1d3550ce6828d070cce3442682c6650cd634125afc28b16bd50b63128147206550263ea861512e6051ca04542b8f56102a128d0d3128e0eb412886d0a85317f430790f1093a018c26d5427814a4b127d7d22712d21e547d74251895e0942a0fcc6b0cda2c62877c87321dd111e1ce844708155046a018b3d0cd62d2aa01c66f0cda35a29fac63d0c212c4e589866b0cda2cea9f9c14721e12c4e6b1866f16912c465888c510cde2c4a588c66b0cda2c429f3c5fd279f01940308614a73f1ed4956539ba1a64b3a80ad01506054e263d38704a70b0f941ed521d8cca48729c0c39d08254c261b59308a6f30dd491e53778496081280ac6bd20294dd615d8704a6db075c2c34fbd9f7a1cca9acc11501794d3e3108ed6a6931ed42465347887628129a0c1c1089e19743d287fc90370e4c3e0881a943f1b8c36e84d7143d43d621190f4a67719643d7533999724b9c60d531985164846908906a9caf0e4c72b87d4a61f38bc1ed530984561182980c7c50ff14bb602e80c4a5cf0a2c967c39307514b2e20c8908a59312a4987499193221fa295fc0a50b0d4ab698087e8a557171c07d52a9882a0e7421c840ca54f1e9432e5299a0ee0c62943c0a5130e241c2c3527380ba02fa938c3932499495611991a4a4a716fc350524d84f60ea2923c60503861972920c7a7142148b62df856ea453112c3e687fca44f1ed49685221894617142b74a05940a1ff290ec3930bee420290dc40b044a071a53bc02d14ed48461c98e56a16f1f8435790b6a41f162c2df860f0bfe47ee2fe8574a3e716fc2f851e581ce15d2819d0330fa946fe0aa803aa35315d42df85a6a32f00dc2ba51838e361c746aa515789aa4b22525c6251495454e3d887b318e144f6316862b1afd43f64018f78a1f700b45444a55805a2952873c02d1505437631e90f69e7b1eec79e50d1806a00dc18480f90ae9) (q (ReplayFast.packedGroup 6 0x3cde86c86549e6b191c8524f3180be080a74ac5d50f11392e1c8924c9c6b10ec86b4e2b85062f1a6c7c3670575359e1c98d04981f09a46074d658d6e1b7a1dcc393077106c63f1908712b241cc10a86b3025a06c26afc7e128dd06c60d888651031346e0ff8203022a030268ad0031c5e1f3421c4d118d6e4cc23cad015116a0ea43cc879525a1341e8fc83a8992f1d6c05c8fa299071d6c01280b909ae3eaa628c37706292f9620c840d081e2f941d1879e9807024c04c80df01da4e825f2c095004e20924f2c67f08151e7e5f2879e91af0254018943a8b9719946414277a81e314426984cd25be09dc6018c970b96312420c8c4f034a279465088d718ea318c8df8c5a980722e463548d791ae1c9c6014ca18baa175c61f4c4f82b23136871938f040527966278c4d0bee279264bcc970c5a189c62d4c97989618a462049e58b9631544f287b1210531469e08c50990746043388a6299034d1c2b84c519952528c6b3827728ba31442e58c811ace09dc61385cb189250d2628cc4918a1320663a8c6318aa38ac62d4c538d621d9439a4c5198a231ac650943498931f8c3f08c60984f1ef43dd8c26980b1c9c3898c729807172c61f8c411c56310a5f2c0f10605279662989e5189d2f8e11081fe94ef102c2448357222527968c09073189925c6393872916d1235e3938c4891731c9c62245cb8cd619946274277a5be301426c84c5083209dc40187c50fe21b4ca0693850f5e1834a4d83a527a242bc3cf85cb26012096206840f012e19fa3dbc095012e103a2e5c0f127f21dfa13bc5cb180a134c26c84cd098a12bc3da8159104a34544c187b704ee345c69294971a1109de412841927a232049ef839d08961f343cf82770815209620c88070876092c1028489022e4e3a3dbc7b52866345468d8d111a0e523c67d45cb980a136426284d30b96200c3e2940b281a4e14306949b032a20923cfc4190cfe00ec0dd943a8c97112c3e694a9081605ec98745cb883205649e88c05098a134c26684d9095e192c46b879f0cfe52e40d281bb265600ec35e85cb0c223f542fa87a5271e081411587b711721ed44b89455296646924b8c7b52926516c22e866b0fc2482a3dbc6bd08321edc45cc42308161ff413487eb0db91ede3da8c971fda2f8a3cfc7b521ce1f840168a75292e29ba2e5c79f180a181c31287b509a6106426685e90c9605649e884c50ae6136401580350746526c71a840d08161edc27c81a5036e0b6c17c88b90fc2279412480fb0b961d8c4b89455130243644a587350f361ac4a5b8d9c93cb1ed420c8205013625c4a2a87e91302229486c92f3134f30548c08c0c92e31f5491389750cd619944b88c029173357c45c87d5244e25d43f18c1312e30de418b479f8c4a301426984cd0c96235c0ac84d9098a108c4b883a30f3e101ca5c497188324f4422b87b5104a08ac124938f040606ec01d90e721f61f84a448be2904b10649e8820503fe4e3c0dd80e100751e7e227844d0846301430386250f6a134c20c84cd0bd2192c46b815927a213142b984d9095e00ac01a83a30d7a526c71a94b90f6e1fcc3fb84f9034a1fc42e586d926be09e412482a1040a026c4b894b328aa1fa44c088dd104a4364a5a879f076e327464a85d3147522e6a5988b9294125c6211897117c5235e20c815927a213649ef839d089648a44f289a7081522e66cf86711b15192e20c815927a2301426984d9099a131453b8e95117219fc206840b037600ec32586110f4a09de3fe87eb04ed192e20c815927a229dc33f840d037600ec2058fb90fc2073c312860711ae2f949c5864b0726320a33fc3a3074a00ea325c7b51f721f845f2867f14ee15cc2f48419081a102c04a81b703764cac16d8e2f007638d49c582f904d213e43db864b049203ec2e587630e6a1ac46d38d8f1aca199c913467f929e25444ba896d20d65152325c42b085a17a425781cf040a4e3c08b811301ce03f43bf864b0cfe3cc47ce467f876a19fc79b8f351c9614346a24f319f3639947cb8f311f3218840958091269919fe1da8f350dde3ce2325c4590cfe192c7a2cf45076a3f4a5f2ccb928f6328491348d788ae1ed4a578ca10faa2f94a53897312f64e8c7f693e1115a2374095820b259e116c02694b09173301426984cd0832115c7dc87e114ee056426c84c50f6a108c22794af19422f941c989710c4a18443d68601297205bc04a840720d23f549c782050456117446a88d7115a22e496783b7054209ec9f74fd584920814089819a92e30e4c21184190faa3fb44b98971045622b445b820503fe4b3c1db809303761014203827b054200ec7ddc6bd04f13a5660284cd083229dc26c839d089651d491489e5081602544d3c7eb04ee41a233fc459041a3f547dd89a71d29192e2da87e1041e08e443b892f0cfe19f4a4c864b0aa252346954fb9a94a36a27c7cf8f08b23ee2602cca918090fae33583eaa1af103c20680970f4e435a64bd45529661fa44c088dd21b252d25f1cc9723522f8a602cc0528a534163da90de99174904a564c858876121a641c7b70f6a0eac9f090d328aa52cc4b44c818f6a341464087bd1a2a4b42640cd05190a32046418c8b1c5717548df4c059c561e94a5687ad1ace30140ac94912782185c31294b9034a492aa5cc1590832080ca1d90e325e3008c060524b8f52) (ReplayFast.packedGroup 6 0x25a45688acd039e1ef41c989a71a0a0ea42fa827f051235ec0d8862b1ac647e46a14abda0de41ca4bac31704ee0c646d187e1281e369463294651af50c6618b940f04ee0c646d78a7712ea199496f8d9694ef18a46c2497584ee0c5c18c8d8504ee503c18b83191b5e1eec63792df25a2489a18cc97506321e9ca56431992ea0c5c96f827714ee199418c8d1519550c6618c8a77062e09dc4ba92df0f7a19946ba86290faa25cc4a6831704ee106421d94ad08161f2c16d8c531b2929de4ba8d1515ad25d618c831704ee4b7c4ba839d07221eb453b8c5f28b250e433291570f7a2afc55e8d750cfe18a4260940894ef1f8453b8adb134e328a53bca7718ad25d613b92df06321f8418b940f083225d4a5487cd089651140c181590c2e2dc4a2c84c71cfd2dc656d87291771269e1c98e5728dd25d613b8317134e4b7c18c87e112ea30445f38c090cca516a4bac9a7063209dc18b92df15ae50e433287bd0726344c6ba862906f24f84835814712e92b5e4d3831904ee0c5c96f87b10fc21fa445a8ad715b6328ca4b83930c4a18b41d58d33028e47e430894b91aae17d40d290e695b71ec479e4ad79aea29de3149496934f0c6418b82770e522dc2390c62918ad0c6613b8317281e31c43da87e108320c6471a81a5037e3664a259492863309dc18b940f1b0e0c643d68277062e503c63887e125be512c1c88d05028e184431287b5130243646cc867123021a4c0d2822b291d0c6618b940f04ee307c96f944b1b3231c420c87e10f6a260486c948d14ee361a18bd40f062e1eb41d183a5073a0c644d38c691b52306465b828b15b62b5c90886250e4218443078d791a8d269e38d940f063231ac6838c1a86330c5c3d683190f3718944ca43198f360c5c1ce8c2d063231844d38665195e4c6460949a7862e1e6c616831918c20e741c887b3202a22d41d4828b261e269a630c7ad147131262b0803a863330b43cd940f18460c5c3d692df2966367c3328318985b1e6c18b940f18ea0e7461687b325be3124630866522d1395e3128d7f9f1e18426bcc15d097a00ea3cdc71b0f3512363d9848c9a0f0c5c3d683910516341a3cdd40f0f361abc3f08317073a1ecc6bc8bed181a1f0c96f921d182935e6a07879b0d5e1f8418b83a507460e443d687b3051609444b4866525be2b2c563945522ae00ec26094529a0f0ea4458894926c22d7e25794528f37503c93e8d78862f2d7c18b8d0718320a2ca078da925be09dc3cd8d7f0f7632dca2f8e57227a47e46a350e78fc2199ca554fc18cce3e3e0a38d049a0f1c6c6834e338d8238ca683c317281e4b7c6c98b5f18361abc3f08d810bee1e6c7e04b5f96be0c5ca2e4beb898218525afc317281e31aa53bd4872301269ea378bea928f4e9c8c0479b85161064225947329521f340ac864b05b6511410281830136185c53e8d07095e227c3ce94a0862f1c6c18b43198f660a2c4b4894721a60ebc1d481470f3a4e1430a4317862e1064403843b02b2092c53b8204862f0c5c18c8b5f034a503c20c879b0cca1f8c32487b312d226044a390d92302269c6c58d0f05163e3c9b081590c4a3f5625786168f3719943d98c7518b63f54495947723010c6618b940f24fa1e6c0d283188f3719943f186490f661e6c873828b181a17dc90c479b8f361abc9208d8aa1cf19943f186490f6625a49cd920a8633503c18b927d0cca1f8c3d9841908220b6c18c86af26f20a2c5f690e718190c66611831919894de693e86650fc6503c35787b312d22604869894b0e6a4de49678beca6f31ecc3f488a50f060c5293ed40f0f6631d462d86710bee421c62a91f90e3a312a18bc317281e4b7c60a841926f20a2c5088807087634542058cb10726092c93e431782b20c5a9bcd40f1af34b7c6314317862e503c5af81bf29312d7e20c9474862f503c9bc81bf18c652cc60a8d9f1a2e2f1c6588d7916be1abc1ba93c1062d4de6a078419081a4b7c2118c63182a345c5e38cb126f22d7e5af8c62924f18a449354a1928e1b42a4cc71f178d49f616d840709120dac93e83a8a92f1ec43f09169185651946515493a10646046c3548f883207faa46cd210fc2108c847837517a9522646f883492eb25d418b547b8ec6200270dc3431c3551763918b6ea6730b6c3b18734a48352cc3d992190d5e49046cf521992d2261c4ac892b230232c27e0c7b31972486499c4f8fa81e09dc20c839d08961f34a3a94a90c9651140d28183134e0a5c1c3828b1f1e3f02a2dc62928dd482e6628ca7241632c2a22c39d288a0f6a5d6cbad0cce2efa90cc7c3072648629e0c3930f6625642fa825096bf0a1c5af431985160e4c18c495987261f0c4ac53b182b24e9e0d281fe8fb30fa43ec4a938baa2a4a9d1c09b26614e8646a8e68a70b12bc368534d82b218fc3084d078516341a998c37913a14c3e3f187e118254b463f187e11b2d49364b686af2761492e99183aaa483420c8c0520ba30224ac7ea51f9898e52428e2c5c7259215d285ec5db217946fe8378732867301dc19c448d851612328d4c5510b05444e1418ba2a1cf0e4c2fb91c4a1c71d843f850df912a13f286bc36727914296323940c9fab1f844c349278f76249a7e9d383024a03e41c54fb986c63e727d1c72916f13e7640387fe9f371f2c3fd4a638cca298c3294f99a22e23aa79cc379274d))))) (q (q (q (ReplayFast.packedGroup 6 0x1894908550f8cda1a4aa86c7a90cb924c633d81b310c224c2a85d0690c1d5426121843f0905541e2b5865a85130a248b0550580ca4c3a986c58f2619540e86d8654a49b1ecc926550180f231a2a7fc073104a04ec01d54fd8c9e3d9a95dc2fd05de06c289fc21d012a048c89f48fd843a0712056c4950b6601bc04882111092210447f914f106e15548bf81ab015920d639783490b6e15ec41a830f0012001c2ab82e9113623f241ac57b061e1cbc1a481110b6e4aec05588351126237c17581ab0ab120662498051103146e603491b8a9f7010409681d1020e06cca47807c9c3b15e470e54f98432186c92054f78b724fa2a7ac5b3092a139aa79c12d041206ca8dec041237953c6108816288e711cc23387f0a457086491554ef8922140c25a54ed823216fc2c780bf004a15b2a75c6b90e9953a62ea90e8a9af535c46a54e7821201faa72c7bb159d538e213845aa9c31afc969479b8f4a1e6aa6fc7a5147128de3e58a36a9bb19ac4a254db837e106420654d98e8e15baa6bc8bf29a1535675b87fea9a706ac8c053f582b24fd2a68c39507ed533e03983b51e9953167ed86211fc52b7e31e94c493af2b7c4eb54cd8c423b8aa65c39b084a0eda56fd40f0e522b7a971c41725c553263ae8e370dc1531e96982f728554b4e3ac92d2a98b133498854c386c64e2c9f654c18dfa35e226fc04709bd32164038c84a2cf02ec9494fe78ebe3f9a4b2c74712c92aa63ad91669357105c4d5404982060122404c80915512a3e0808a8ea5b719ac96d4f7990063de2a2fc75d28bd454e3da915289c31ed427049b18fc226c2328c7e30ca1466e1aa919a9cab187472a513580d644d298dc80d26354a7e106929e88e30464238544380d6510aa5fc20b2481408628c804500f93b8e771850d216225dc00b8005204140968129164a97b0e0c1c080faa977199c4b44f798f8a1fe41b48f78a9731f2c3be87fa9ca3201472854b78246457aa5ac669128952c672090d522c952be0a394ab8c72184222fc37908bd15762ae865aa953111422180fa990b105464254a7a70a0e22a52c09301321692a50c09501321982a4cc7a50f4e0512a4bc1130181525635d84c50db5524e3d587a307b9523e430882aa91b1bec3d754878f9e1c12837c67f20dd51de3358adaa8cb17f430088baa0df41a4837803aa8bf1af414886dca8bb04e4101545b874222eaa22c22103f950ee01d81bb104950e612694098c721a927aac2e11ea90c561708314a7f7056451653e18cd62752671c6652929337626285ff0c29336e66d8ce30cce337266dc6650cd6336a9e0c2db24914e8e04a809708214e6e3f68204a61f02649874c53837a314a9c2c35706ba1d329bec2e107e9365e35c86dd1b2e4de603286daa24303d48904a9d80962a7298cc22511754ade01a92b6a61f127401d527d801e23d2920c12b02c5489e71a8be0a43b1cbc1745219895215b2905c6390c2d46be3d486e0903f207c1d4516986ca0af289ec62126f9438e302865b0cba15bc0de90aea13706e432e506f9a32055420c904b837605140be81fe9f1f1f3c6c287ae9e7b010403e4caf995e39d49fd8fb29e6f0e549c64e898506458272bc13f0f5d38d661b82e118e9365e35c8751231a1b726c2c39f1b0934ce02f91ae995f34cc6574d85874200ea6bfc02d139935e61b382bc93f701b44fd4d438cd6174434c4d3385a20b1473c4d19a0d200ec0aa86109a2b0814101823d1175344e05d85a29a0f1ed47aa4cb7849a1a8a657cfcd27f63a22655c3a7094123b603788ec826f04dc09c87ae98df092484d4c69957e3f341678e8898bf08040c48202910709944414c57979e0a946d34c538c0a1972616c42524792afe16682d71cf1242620f82f712121ae43ac82f70e9a1d442e38abf209615b2608c41f24092b3661e837b16ed2afe32586b90eb20bdc3a880990e9a107c05d8fe7145e158c19e835d05220e340708121007606ec10048d7912621da3b0c7f70f5d192e3ac90b88b2f180c2b742f985f218940d88419100a1fc40ac824d0b2e185a17cc2f90f5a2afc4ca42f9957e2b3446b8abf0c9606c420c88050fe21d8417c8c1918212b360d88419100a4f7c17c90e291af06c420c8c13157e06c460c8a1305f3106446b81b1062e0be42268acc9833178471d4c138ec24812608c02d14524c644fa4c098626389a5f2c5ff16e3130430745978b2e1aa2568cd710aa236723cfcc21051631ca325cabf0362106440287f10ec22b4417c87ad0c22183c8ab84c10b2e2f940f686a885f306c4402841911ae0c5c205864b05f20d8c3fd87a50c1e455c260879e8c97192c5664ad18362106440287f10ec22afc56887ad13292b46227844d0362106440288d7159a00aca1d8ad703da184430b87a5098e2b4256bc8050d492b463eb90fa959b201413b86a0957f18e40d849758d5e1cca325c02b06051906333946e8bcb3cdc4c043198f8e0c622eec22b28d90c6640486410fad0c5e20c844f036e103213fc24d0d5109de2f285dd01f506c618c8277062e06c496f8d8d0cce358ca078da523f21c9c6a141b192ea189418b82770632368c3f081b10f5a0e446bf8c6483630c5c18c827725be36344ba8da30fc2305ca078da50f6210641f78c65036232cc68a94730c96056468c82db274608120d8c7b10fc21fa445a898121b2) (ReplayFast.packedGroup 6 0x3a024fbcc03099252924e1c39d274520d604b89c301323fa404980950dd21b9c41a8f689387270c37486e71f91270e80486eb1f95265e3758eae85b3076416c80ac9123025c04a839d21750b6607580df071a0f9c4ee41d9815a4ef407580df012a1adca4382a103b20dac1c4838d0eba0f9c954944113d6289c529827b05b222448b041d9932e56ac04b95bb03b2270c57c89eb14a628241bb82e11d05270e00f8031281650341de82951a22181c6b241d9ab761f3c35b95ab0126025c3ae833506761b6c85c827b0fda107c0ec940b0fae0ef43038d1083b3024c04a8af913d6294c5138a6d137e1f843da837b1c4a396c0ec89d4932f56ac06f8093003e025c043941d208a2be44f58aa30fc2265cadd8a53138628243ae83350676289c13d841f0f6a26fc33789d493870264049809706ee0b8477c8fff0afa15ec7fd90972001265e07580df07124efc1c640ad815a4e644cb89a9087646424cbd3ad015b4ef40568ad3132e36cc4e180eb00620b0c06f801f010e0a5421d90a513d60fb4aaf4997a77a02b45698db3132e270e04980970eba57024cbc01f00620a544cb8a091406270c40187c521fe1c644fb4db381d603a44d4845495a7570c9de49978126025c71189971c3e0c347124997861e0c4473940ada77a56ac04c80930112025c04a95c72b7a36dc4cb8a4115f229b46d98ad32772294c72f84251cba3a147148ea11d16393c17182e105ca040c2d98495042204c405680dd224a154443280a103652b4ead580eb012e02542078ad30fde57126d9d3bd2b562be43f08a6d148203ac04b8031012a2bcc1618db31cf6294c209840f144e1eb43d587ef0832528436e89bf159609ec33492ac9cf7397c21286eb1cf536de9de80eb00621f146db86b726e936de4e295ab01da03ac3bf4db39b6e1bac6d94e878cda3c0a72fc097012a3a1c74f8e5eab8b27b4a2055bdab7a571cae28a6cab8f024c04b91db013a1d7420d833aab8b27ac52084572b8e294c21295c4ab8f009c07480ed01be03ac4cf8097012a104c8c883ed0f5a1e9caa9955eab8b115c01380e901da037c075899f2b862bcc1f69028ab87037c01380e901da03ac4cf86b70f961c12ae0c41706754e2607580e9013a1152791c7a71e452b4e3818097012a104c5699388ab7f3b043678ecca83b1f2406f801f010e191ca0e55bda81a065ca0555bb812e02542259380ab73074c11c51db812e02548ed53bda81e39c28c8c097012a46428edc415081d26264c491db158539c69de8aec9c47388c73883131d0555f63e586bf2af93a7e1f88e9eab6f02640498f5b1596154455185e10b453d7e2a88f5e943f1d6c50f43a7807200dc1d34c498bfa18540ad865b02a63122ac0c6b72b0138de2698e37155156d63f0866f128951363e5944cab67180c32d543d816a105c3af833d067e0bcc092943d007556c620b95b105e62792ad8c03b03862092ad7c4c10ac24a4aad6c6b9006e0bdc1d292d3249e42ec2e381c30ad956ae04b8099249d3f0e3ae84d91f8556a617b841713560cf408b80beab4f1af41488aa898bf1d7426980bb2862459c9078c5f1f56056466e4c5f8176105c0df8c5eab4b1f84a1a4399873205241d555a38cda2512ad0c31f1039567e2e3865a98db1c6c3888c6c855f098416382aeab3b23a448c51dda3ba53d2acdd1dd0101566634185eeab2f23a447045998b324acaacac10b2041564e12b86a8a9df013ca775591872a563e17083faab1b1afc3a6558b843a322aac4c43b21f9561e35f87710e9956163f086af09c1560e3f2908eab03548c384557f85e642eaabec7710dfd55ee3b189fea463008c91855798d6e55de3ad84d30db555d63b889feaae7200c90355718eba1b72ab7c4d30c1d55b63b893009fdf15944a04fd18f961dc438048359fd63fbc7e888351de90e5e1cb83aaaad700e4018802b004610644f2437faa7a0b441bf51c38256082c8e1549780a6525aab4c0630c1d4f162fb93c4a6774cec20855678eb61b8a09cc13502721972ab2c1db03a23b72814d0290dd63f5a4cdc3510561215e2dd899a88f711ec42b5423808a124c2be94232ac703fc03f556186c60c228b1d065084a458aaafd55f05a60b247e6555f9f6e0b347d9555d900e52a43fe504f8fc219943c64ff18d42048c3524fe9a09e3fa43738ff0a09f1bac374904eaab748fcaacc025010d55465e8955117aa1c2c5ec555797aa2ddc1458b64aaab0a0c1428c7097a31ca438d871117a1554e02b9478aaa31c7c38a8dacaa9f2bb4504828b144d267e4cf80faaa7b010ca9e554d85ae020aaa5c04300f9552616082bd07924402aa3c03f014d55160988162aa8742ac9585541883a0802a9fc225080e4a328d0c6490cf90dfe8d0837eaa7b0b4403d553b8c3a18baa9cc52909e954de24a85b309d154d601f807caa67038c07b85eca93b16fca4e552d804254b2a98c39b07ed54be047808d1dbd54b601b84da995700e401b8caaaa573f6c1da9028907b239c41e552980ae0a6c14a95278eba1b6a91dc10f247554968a8831f04f1548e137835f057545c608e9170aa43171425184fcaa3f0494a8ec531010d546e95e84e92a33004c00c9110aa2f160418d54eb8eaa53aaa8ac5bd0edd544e2b28660a5ff0d9c1605253a4a6196a86ad0d51c81301e33892fe96b7301c3948b5aaa23)) (q (ReplayFast.packedGroup 6 0x162c7664a9b8dd22a6c04fc0030022027a738c0831c3139be3c38ed29cc3472475d4e5fa72e3b1272ecec91cb705fc0c18e190a223b52727c17b1d7e08249958ebc9c5305fc7644e25803e1e043c18ed31d8e0d6c4be4e2395de534270fc41f016608126fec159262d36de3088995262d339e3f08ce69b67041c11b49cf882e273a673c7e30fca339a601cc031e4e15f47694c038afe15e47684af98b92530437e803909f92b56105861d02c92b4e8a782e6956f03fc9ce4a9b86a60b3c41f4a93842242c4432887d02c649fc0d94a6d8b9213f2532c5bd20b9294e3368e60948344e4a218a09802e139a4f5c9eb059e0b2473a49eb9f660b5473c49e38c8a1f5a4e7d0bb044a102a4e4c2450d45268e12286a48fb305040e241a79346069c3ec89a3034e39ca4d1c2d305aa0b2473b47d9859a39ba328c7c90fb103b602c8086804f535c22d401f804e3d7407689a3004e1ca400f8031052a272432889ce81db1d744f181a90c7a03b24f1c02713461ca44e749dd8fc22b6a4eac66b1525268e39380268e63175434c465386f2458a328c4cd1ac902b63ad80ac8b23261c43981e4853b024c04a95408353133498993d481db133407680df006602b42f78aaf09fa14f2056c4d32949027631a8dd8804f009c0d48f5b15962b8c2c881a9004e02b414e8aa31eb62b2c57186510aa20272328c0990baa415a14ec0ed01be17ba056c6510b9a009c0d48ae31eb62b2c33287e3015a0264049801f006202544d1852923f24a4c4cb8ab7137e19c414e954f22a643a477781d31ec519460d480990126168486584c715da1c74546464d8ce245122c8c671156d0ece2a891bf0ca506a605680ed006613f40768033015a55cc85a4027815a03b40198027216a0c6427e4027804e3bb40d4409d813a2be20d4c6510846275401381a915f229b407580df0132025cadd8a530c9a0ecc7ad8acb0e622a8c3338590933f1ecc85b4731815a0264049875f2526168c29489dc8c9b3d6c56580272b76294c328842313aa06a457c864d0e622772326ca6d01d6037c04b809514120e2c1bc82e11bde3db4326938d072a289a328c9d5004e1f3c75943b394120e2c1bc82e11ffd06a63b8899e804f009c04ec1a913d5009e4ea80ad01da03a4019802f15f242d455b816f004e4f0c4df8f5b15960ecc21191db013a1cc432843b3a78626fc33485f714820ecc21d8a53013a06aca98873121b6195a398d5b70aa22992328c099012a294c4ae81ab1ef90ece04a91db14a625747bd402795f229b452087c301d6009c06f80990066007c04a87cb100a3d6c56589e30ff61bf41d9842514a646444128a0907161fbc1bc95b71e890ece53680eb01be026404b8095153628241c583791e823fe47bb901d1f9e37f41d987310ca12a6e04c919114a616443348667137e2a8c263916693c729b43f08a4101d603a42118455144e1ed44f184171536423c1b593aa9537199c97d8a658ebe2a8a4f1ca270f6a28241bc935b247a199caa7904515452776546872b13d5275605680ed006613f24cfc099012e4f8a41ac7a70f561bfa2c8ca270fca1ed404980972b0627541b582e584f60cd2171c66d24a90b6620d8415013902b6a0780ac834f0b3c16b82d51f6102b607680eb01d2009c06f8097012a27ac0d481a705b24f0c20e80ad14a606c44e190bb133e3c8c4ee40ad834e0b649e18ae313d606a457c87e1015a0b54075803105c60af438f872b15da2a348228a2715461ed49f042e3815a27ac16781a915f20b6417189eb13ba1f3c38f93f715d90b8e1f7806901da03ac074802701be02640498097012a267c9dc895d1fba3bcc7b38fdb1f8e3cec07f803f0b66125417282e30b210b6605689eb106a29b40d389eb03522be405682d7059e01a407580df0132024c04480970062025416c938114a6278c1c28a0905c23f147ff8ffd1df23fe415e85130b66125407f8429084e1b948a549e381d6037c1c6841f13c50b660d389eb03522be405682d7059e024c04b80312b76294c16c841f275a0cd419d93d10eba4ac24f1c093012e0cec3ae8e7085b303ac06f8097070a28241708fc507823fda0d3c0ad13d60b5416b82cf01d6037c00f8097006202540d38a5305b2278c9c08891070a0a547d883c11f6d278e05689eb034e294c16c883581da03ac074802701be267c1f6838d2a010b6621d91da834f26fc4f581a915f202b416a82d7059e03ac01881a7057a0aec3e78e711d4a0b644f189f714120c5444f90d3106927de3ae8f2e93c729b45139161115622b48aa88d513c627dca688a0388463aca32ac5f70ca927de1f8845a93c74a2c80d42d9937e27ac16c8ae2906b458451342d98cda4ed43b187e50e562a344b6904510423a5455141d98cda1f94119946c835356ac38f8aec834f26fc05681a703b20b640d48093012e02547b28ef103a6075c7c881871e210b6604c8093012a3bdc78b8f6a83b3024c04a8ef51ed2074c0eb8f97030e3c520d4c0ad0126025428981a925163b720d4c2e101fe00fc7af9184834f01a404c80930112025c04a8fdd1de63d9c7ed8fc701fe00fc0d381a90b66125417182e5224902b60ec82d9015a4ef44ee87c9219250741f380ed01d656ac3bf8835132f1d6c4fb4835806203ac15e80ed01be17bc41a89e314ca2b5454d837b0baa3a4241ac835132e) (q (ReplayFast.packedGroup 6 0x233a1bfce1905ae3b2c22c8347020e27b4760804306fe0c2c1868ec504de41c483183031d9e1b943a392af1da108a69588e19020e08a475e8ed70b7a49d4765820701ea03bc074806922860b547608ec904ce27b4476939107620f241de8ecf0dee1ebc0a18fc51d9a46749ca927d1051450e76b85bd22860ec44b08ec120bb41749f4d523011e3b128a1cecb020e081c8a1888d2335233e083845905ae233c21b53e381ea1bf49c348ed820e081c07180f50a2618842dc88ed068e0d347638ec524ef0c741c442298456057c0d28228908704c4046820701ea210a93ac0f51c3203341a7835506923b147658ec704de089c1128ebb1d7a1124760804305aa461c8e4c3b1057511264b0844926c93d7e03b801f01f60d6c9584f358dce144cacd84ec94cb088475f8a651dad00c6137826706ca1b0c01c803100463c0c04391c91d9e3d7c279852d24ee1b7cadf819d1e6a49d45b051c98046021c27f826f1d8a3b641a782b7006a1b942dd91c909da4f8c9dc8ebaa7c73c0c75f836502be082ca21810d021e3b1c769853b24f611a40ce51c9806a4ee48e453e19cf638629e1d3e10dfa4f0a9f0c03914da4f0e9a78ecea2e30d3c76c83431d8e376c8b84ad395a61b9497f53b9844e05ba569c0cd27723b1c4b08ad31d814ee61a193ac9dbb007c9da8ecb27723b7476253bda756548a9dac34706aa4ed29dcc343069e4ed67638ed9024a170c8e74f258a260b3c3758f24a75b548c76251e7823a0d648f353ab823a0d648f38ec8a73b04848f15399a0d21eba9c6c5ab0926155a9bad2b11db14256298955921294cde3c08ed2a5631e0c763510f876a443c44788f30c3a3c3a945c5311da549fe27f851f09ee126c766525586b23b1c1b3923d8f063b62739ce730bd948e61ac8ec706ce3c9a8e9c21700d60ed48df914d22b2222400a82b2a37f003c008923882cf0acc42c8166a333082c1068e579d760f447654ddb81ce038c07280df1bb6386408f90091e463b4a6edc26304f61bf476786e501fa039c021851305aa01fc957882910563b444498ddb11023b1c186932f051e1cb4adf8787093a3b4c2c5856e9bb704947698ddb0b5a16c476786fd1db1376e0908ebf024a3b4c07e80e300861b9404791991d9e376c8df834d069e3b2c76c86f50df6395c8e4d34f1d75395e1e8816f027a395a8dfc06920ba23d475d8209041a3af476583d1265546660928ed30086149478b86e51052449c8cc8ec30dfa3c428ccc26306960b1c1565171824a3b4c8cc811d1c32049476981211d7e45c476180e523923b3c8df82bca393048475f811d1c32049476980fd269e3b8a8dfc03901ce13f28ccc5ab0b5a461676895211d9d45c6047834b058e3f2c82e4ef78c423bda8b3c8e91d5e41c48318ecf0dca144c276514b89fe03f4769811f2a9a386288dc5b11da5436e764912b1d8142de08f8ed3023a3c8a82bc72d061140768488ed2a01301c408e80faa0033b147ffc31d070d3ff61f781cf03893fee047834d22992e4e1e6818317262e460bd8ec88307060c76443cd83020f321eac34506963b1c8e98ec4879b05e47e58ed317223b2c1e683d51fee3fe67a28ece9fef22548484b939c32068c1e38ec3059e38641d880cf0b523b540d183cb077e0f0c7658b911da616b42918ecf0106437c41486e51ff12e4675f816b00e63b547fb80df01ca049408f8ec71c32068c22c83c707ca0fa476182cb17322e44314862b1726177c5c74ff782d601cc1d880cf0b523b547148e1903460f1c1e583bf1d863fdc76790df112a1b9491f85291d9a467416788291ff3449c4cd4ff7819e036c2d485110b6616ec7688ed9013203ec1b1835d1d8a3b1c13282cb05563fa688d80829f9f128c8484fcb8b5e3b5a7e4cec9078e3b0a7e2c4a1266d3ec67648f97878e3aea7c8d19904753df62848e809ef7060476a4f778f0a3b1a78ac11b26ae386477c82d100863c5a569c2d500864aba43fc26f04ce0cd476985ad00de0c2c78a8ebf021e21fc20d820515a63da62348ec89def05bc75d4ad384de3b14047827104be00d4765840b1dee0d340e2884115a63af279ac02304de099c19a811d010e3b1401c8f5f2a3e3b547698ec9032205fc75f8ebb0d1e01ac105887f1d7e043c22b8f35047621dc2348ebf021e023c765834d2aa21bf447a8f638b623b6243fc26f04ce45c419a40518062099c7608f6304de008c04382730a5a1b7cadf8b61239e3b34028853100723d7c762825f1ed20c2c147887f11263ddc110821d1d960b9c75e4f779da63b5475f868f0d462f227b4c26704de008c7608f63010e09cc29686df2b7e29245b0cec51d823b1c19a830d16c13d8e139826f1d8a09ec073811d1d8e0cd41868f630a5a1b7cadf8b6185a62d827b1c03921693d7e2998f5da16a039c0434f458b723b5a7a0d3e9212e3b32793c7851db13c8e3c38ec69e2f042c03f4f159d923c441ae811b21413c463c08ed89e0706447644ef98a1a142470c81931da93bde10682171d7e05e475d4ef5878e3b22778c081059e0b5476189ed1d813bbe0b583dc9dbb548c757c3c11d913a868948ebc9d3f14b40764e9180da212488888ff0032156a745c0e706c25002724c08f1c913a1676293291d793a0e1078ed688fb0ac48979127000611f2740ced51cf7065c7644e779d9a39d62c5949c9ce7) (ReplayFast.packedGroup 6 0xc476184ff0a7614c429b8ed51d9e3b343758f0f0c323b5a074c0511c32038c04380250042211484b95bf1d9a03dc07780e90be254cc50f8ba30a3639f43228ed48263115c21b405180623b0c1678131020e3afc10f821d04423aec75e8ecb076a014456c885b2162001c88a882f04521b944cd4131886600c476182cf040e04c476786eb0a26546c1a88ecb04e225de88e8082826325dc0988ed101223b5c21980f711523b5454d919d15f74ad47664a9b812200c4761806d040e03dc0718829105e20b4898885f26f621f471f834b068a3b2c1108227044a05b475f8ebb1d7a17c49a1864f0d0606d48b1823a915300c476182cf1dae149c454497782623b4404880311d860b3c76b843309fe14bc76a88a9810620a441691311c7e3b2c11382251d763af430d934329e104c60188ec3059e10cc10390a909fe14a47668083008a20a4415885f11c622a476c84eb06963b143a3813089d700c4761806d040e44b40468ebd0446089427548a9859e0d4c54d41318a523b3427f9221218615dc09882692b7e12ea098c649040e03d4184830307de070475e865d036a1eb409893eb044e3aea421d38b061120c635f87470e0110ce0188ec3059e03dc0718ed70b6a3b4421984ff0a3e39ca219c8311db2033c76b85b91d9e10cc4148082906316f476b44eb9cc23b2a23dc3b51d9510ce893885f2262036c0188ec308661b948a382ad05623b1412f801508f63aec1da8ecb04423afc76b89770b6a186c76890a90a5e3b5223dc20701ee03d41118ebd1dae16d476884a30e8e1126184857507de4972219ced70b6a0f3ea908ed08633043408482739d7e3c0c70c4271840e089c1128ebb268610cc76b422980f60204085851f0a263b4c76690991d9d014610f821d00a105b6113822500a33a8475d40318062014470c8ef5063101460288031043e3afc08382231d7a089c765827301c603d403d88291062224c454816d0576548c12f82671d8a3b0477282e7236a3b1a0b6cef50061014601880f501de03a402180451d823b3413382bd05761f3c1e7816d1f8900c61398ebb04e23b640288e19045200c422444139d5e3b2a114cebb04e6081c70c8449020e08a476a847502ca42c44178527010509c613984eb04e2014673d805084e309c475d822b0452066a138c26704de3b14138827301c63afc10e82211d7a104c7658ec907e211ec4214a498a4a042c2d791b890873b147608ec7066a0c345ac44499d7e08847658ed7043a3af413980f508920aec27583b11db244a42de835510b6210c44681092285112675f82211d96087475e827301ee03d407780e91b7636f4138826f1d8a104c1f8824518de2e2457d866d153207aa114ce1904e6041c2248ed909d6099c760804300f620a48988229040e08949e1934302c5112670c810704e6081c93a80311492000c0028043226a3b041a4834f04523b1c2248ec4949309cc0188107040e292403d800f272529260348273040e041c0189187225a3af41aa82251d9511d676a861b1dad014618c827301ee11d402884eb1db24eac95844759e063b5475d831907623afc1398ecf0c3a2b5442e88f31dae16e43438f4113922eda18cc2732a4603d415d827101c6008c07b80511d9e292475d82c113da021c76481971daa18747818ebf1dae1a1c5bd8bb700621a8c18c8ed9212e11d45de8d650e362d82524cec5044e088c0c08ecb1d7a104c76b8ed507e218645c3427384e63aec71490a084e709cc8f390a084e703d415d80230582038c850808704e61bf429893371db109ce07a82bb0046038c850808709fe3c0c75f95231d8a023c1338ec105821b941038ecf04e60b4c7648ec7032e3b5430e84751da6043c2d684ed148223bc1a690b11d96058c112934288eb03d415d80e305821beca91826701ee49ec524846908ea0cf43af8eb30bdd09ce07a82bb04e60b043e586fea3cf479c15b93ab1d8e0b4c760805705361adca9490971cdd479e07a938705823b041698ec923ce3b1aa06c3891d8d428670c80e301ea0b5416b8ec11d923b1c4f683c707823aec11490a11d7d13aea608ecf281a03d415d816b1d764d3c07a82bb02d63aec1d882bd0dca081c0b2885d216223cc4178e7b1c32144c040800909d5503607a82bd29823b3c15d83b10dca081c76a850f02d63aec30e816510ba42c4479882f09d63c3c27680091d9a16b40408ed3212e3862a00c2d51d814f8e27e8ece9c9b186472694f6a5ff24d4477527d894a185293ac5bb0b6216dc7678ed31da2466e29790a8a287466c7634a658c4213b2018c7630762038c07a82bb2a460b041338ec51d82023c1a7914314ca00c470c51438762548c762834f011e03d415d82671d82008c160820701ee038c7648229010e01440cb84ff1d9e3b542dd861d1482043c76990971d9a35943678bb891db023489a46f780263b1427786e5272d08a670c8ecb04523b6437b82d511da3b0237bc6f704523b6470c81071d96081c034914307622584760804325fe548c03d86fd1d8a20b47678f451ff5450e1148ed91c32041c10380f722863b04021807b105220ac89888e31dae05940b086210c36005c7678ed50dfa4da495a95210a5e3b347688e1d1da5450e1148ed91c323b2c476d3e31d9e23b476b48cfa2623a8237bc2291db23864765820701ea3b1c1a3837f0762)))) (q (q (ReplayFast.packedGroup 6 0x3b4470c85b11c920b1c95b8ec0902b108c40045b1806e00a401780310b5216c42dd856f1da63b3c85e923e8827023406981291132453c4328841036a16ec2db86491d9e430c768430386124fac18143a19dea0e821ebc55b07de415a138ced3024a047c7638e190a265532069c3d71db209c43b880d3068200d415e43d781a60d0401a82bb06aa3b2c75780d2874300d415d427181a60d0401a82bb01a609c476c8355082509c60698341025200d413885c30b92171c7698ecf1dae3b441d082c307620ff41eb8ebb0c4248ac85994f487af00d4069834107420b0c09d813f07ae0f4476594c315350ff62868f7d1c310e863bd827181a60d04014802f006a00c407d827106123b141a68ecb057a376c86d4271805e0d0401480d3006e008401a867f04e20af437a948c84e300dc1f780d3068204a401a813f0c0a050c75d85751d7a3b4413886e50dfa3b3c4c48ed684e30b0c22593ed2701034e0668341025200dc0108029005e00c4761835306a20d141a58ed91d963b1c76283d51da6034c54b90091d7e386413883ef0cfe101c1fe8ebd07423a3c760877f00860b1c76b87f70d12205430285751da2468ca478ac2902b1b9406d80cd0f5e1bcc767850d255e3c04768857722b90e8676b8ec306963b141a98ed90e8e3b4439683511d9609c42038ebd07de0d147638031005e0d0406990091c3200a454b8ebf01b604a401b864f1586218c434882d11fe156c00484951d9e51fc27f82a884e33b0c1a28ec7006200bc1a080d3201238641a88ecb00522a5c75f80fb07aa3b4c1a58ec506a63b6406d80cd006e00d418490cf070611541d08b590ee23b5c09f8a6d1d76533476740d39d860d4c76c85c71da2172476784951dae00a41ea8ed306963b141a28ec706a23b2c06d80d701aa034c1a08129006a1ddc1818309063a0fbc2038ec11d7a09843278ac310c621a440a8939008619f470c868904e10f561a98ed90062170c1ea4b598fee1d143d74afb8432083c75d8af997223afa56cc7cf056e1c020b3c3530c421bbc0b34ad58b6216ec2db8ed31d9e3b4404c897c95370d347624a93842e20b403582731ff63b1441488e9001e005c47a8351068e3b0c76393bd1c324e5c37286fd12d63b3a4cdc21700d609cc4bb899b105220b4474913102c2003c00b88ed1db22be476785ad12d63fec3728e5e933709cc4c5c52500f925de10b806b04e6000c004800500860584760885d22764e4447986e512d63b3c37e8ed911db16c41aa914c915305ec75f44f78596539a275c5c900620d7400f9008886704748c943cf86ba457a154c10700f90a8e447912711e620a42748009010108a61a7921c83ab510c27340ed80620d041a490091d8d014616482cd1d82428c763403183aa386401884ff00a23b4c0718ec9032e3b5407685151d99075601880511da608a476780f70a46146457d8ed4806301447698fcb006105b629990a880630144769820705463afc0188ecb044e089475d93431dae1a240b68ed50c3603a40b1416d83aa4f82018c0511da609cc0b681d51c320aa41518ebf00623b0c036820706a2037443e8ed70d1208ec07180f508ae11641c68ec685530144769827304523b3c0188ec301ee024404680d31da23af42518223044a3aec7658ed723a6186c85a85331da907560288ed304e600c476181d5011a000c0078ebd0446089475d8ecb1e364a3a0eac2a31d7e0144769827302da00c476182071b7636f4167883f1dae0d441a286891d96089c1128ebb1d7a4d0c041882f10fa2a4c11d81d5211d0a8e0288ed304e600c47618207043e087411084331d7509ce085810f04e509c67818ebe82db1b941148ecf00a23b4c0b68e191e063afc151852d0a663b3476a868f04e208a4767952100a23b4c0188ec300da081c07a8ed11806124c2ec890f121a242c47288f711ea38742ab834b068a3b043968ec51d8e09a418e8302854708a476780f709f505b637282291d9e03dc0b683cf09ee126c4768ecc82db00c4761835105520a8c765897702d90f3e37280311d860f3c76a82cf1152000c27548ed80a23b4c0188ec300da081c022902109d620a4152913111ea02340078ebd02c2088c75d43cf84523b3c0188ec3040e14ac76682cf008a46e4138c091079d08a60188ec304523aec1138ecb06a20144769821f1d7e043c1388e190a1a16b447682cf102123b601884378dd63b0a138c2291d7609c40c0843688f7140492c443780a23b4c1148ebb043e3afc76b86891daa1a8c28486191a6109c60288ed30b5a08a475d82231d7a023410380311d8601b410f8ebf021e089c765835101ba24d48a691491dae09c476a86191be908a69a7822888673b2c75e934306a20ed4476427189fe14e490a8ecc8453014476982711d7e16b40878ee31c3208a4740427180a23b4c2d680311d863c0c10e82211c323af476b8ecb021618844c5422980a23b4c2d680311d8618741148ebf1e0608741108e191d7a3b2c085898a845318740288ed30a121a3c13880e990ba2484317405180623b0c07180511c323c0c75f80e905923b247608197108a05fc76a853104523aec76788ef216209c2074c0511c323c0c75f84371daa10cc42e899b1d7609c4767853101d109c60188ec315aa09c423d499b80a219167148e18886f01449f0443391e603a4114c0511c32) (q (ReplayFast.packedGroup 6 0xc41f9835907ad13de30f8e190ab242c4417885b222a13fc06984f70b623b1c06783f28c3f14c476987871d8e0fcc2758f628b6313fc06982cf0b6201fa27bc2cb09ee16c600382aa8ab3006475d80370062156476585b101b2082c1088ebf1d7a05040a184fd0c3e1bcc9ab8f5f1db1187e1f98ec7006e13f43798f268b63006475d812902c1156600c8ebb0252085c0b0448b859e027c89743f380323aec09483f306ba0d641ad83571db23b0c7658ec50dd23ad488a885b251d120642c8eb487e7006475d80d3025200a4017803101f625f480480fd02423b4c70c8ebf0416058489a90b1000620bc4c543d795aa3b6437e82bc85cf00d48e4421387620afa09fc867111a226c431888904ca0ed417382ab06ea482200cc03707ae3b6409f88fb00320f5c76c835d1d8e0d9c76183f302763af41b48ecb06c63b141f883190426034c764817f1c32396c0bd80831d7e20a422c88c908690fce1658644827f00641eb8ed906ce3b0c1b18ec504ca0d74763831906d23b2c07c813b1d7a04fc09e80d30dca1bcc76782cd131a122c15643d780321e0c763835706b23b1476183d7110e0fcc37291471c520b3c70c43f387ae00643c18ec706b23b0c036813b1d7a084c04680d310d221047148ec91c32041c45443d782763af400c87831d8e0d6c76583571d8a0fc41ac8ec304ca084c07c80d3025200dc8a7886105da06d4396872f0c9215d476843a1810613fc85a42138276156475e4019805e00a4018801901f6084c75f935707e63b649ce8f768427084c76883f31db20e841eb88690b62112635f8fd087af04ec75e82090902084c76883f31db20f5c01780290062006407d80fd07423b0c036808d01a604a401b803501ba211c43289371c921dbc762872d089112062408ecf042616de76886e52a4112061f98ed907ae00bc0148031003203ec07e83a11d8604ec75e80d30dde16ec240421387e63b641eb802f005200c400c80fb01fa0e84761813b1d7a034c2db82131d9e1bbc240c61f1d7e0824240461f81fa3c0c9ab8ef910ae3862109c3f31db200c41098e251d95120672e951a87ff0fbc56143f387ae00bc0148031003203ec07e82131d960e84761806d02763af4046813f027a034c0948037006a1fdc3d78ed7042a0e1476885b50c9e0374424886511fe2b0c1f783f306123b1472486e50efd0fce39686bf12ad0f5e0178019074224d476143858e860a9a181c3c31d9100661098ecb07423b0c09d813d01ce0f5c00c8303059a3b1c764926708d242ec1c2430387423b0c1eb80191d8a04ec75e813f07e63b3c2e285c91dae198c7688ed9042a193c397830317890fce2408ed307423b0c1eb80191d8a09942d4806d02763af404680d3025236ec6de83ff1db2171c76b8ed1042a193c1fe849501ba4534424911110ca452447f86ed0de22b0c0d994f50aaa0fcc30f91d487ff16a409d8ebd01a60ffa2acc2151dad12061eb80191d8a16a407382131d960e84761813b1d7a034c01785c124063b3c76c83ff9dae1bbc10a8e4887af084c76583a11d8604ec09f827308263b4c2df866307ae3af41398ed30b7e3b4476b864f0b823b643818ec304e63b4c2e08ecf0dde2f0a1ebc2cd1d8e08c62408ec88033084c76580191d920f0c72740198b52039c1098ecb07423b0c036813b1d7a023406980dd108e45344248865222a452447f82311db20f5c2e285bf1d9e3b4c377855900320ffc1668ec71ed20e322acc5a909d225ac2848f7b1c310f5e09d8ebd011a034c2d483a11d8601b406e8865109223fc1188129006a3b44181830907de2b0c76b43039da216a404680d300da212447f914d105a1cb44fc83030c9e3b5a181c5a9006e00842ad8559092a124c2bb8ecf1d9a136c27f852d1c320b3c04142318b5204a401a85c90b8e3b3c76b8ed10c9e2b0c24a83d684270e84761806d02763af4046813d01a604a401a8423042608c4209881510ca0c0c2d485c90b8e21247678ed71da223fc3278ac3092a0fc444c855a860720544328231082604ec75e821308460e84761808d027e04f4069802f006a220c37286f31d9e24d44c68ec506061cb43a38ed71da216e43278e90931b084c0698129006e09941f88e49228e06d42d988870c923b448a785750e5a0bb249ac031059a0b3c76390091c31220e118841302763af404680d304260e84761806d006e04f409f8935109223fc40a8865084604a401a8ed711063b443278ac307e23b14181872d12af156c24a88fa91073af4153806d0e5a1d1c4418ec4926b3b5c2dc88fb94da3b3a40ac037027a04fc118882f02763af4109808d01a60e84761806d082603740178029006216a407d8ed70b5e16e47698ecf024a1bcc9f2914b1d8d104e014802f006203f413980fb0b863b4a118c13b1d7a084c21183a11d8604f40698129005200bc01a80311db2104c07e827301f63b4c2e085bf1d9e3b5c76886ef0c9e205430c8ed50462255c47d9515131e226639683031d8908c61398ed31dae16fc768864f019e219449a81b30cfa08c40be8ebe902b4dfc97f898c88273b6440a813b1d7a0234069821307423b0c0368869108e24dc76b86e901a65454396841290d316ec2db9184902b1f2c40a441382763af4109842307423b0c036813d01a600d41818ec504ca0fc420982e705da3b24185872f02fe) (ReplayFast.packedGroup 6 0x3d1476b8035005e3b0c09f836523920062014d329100e3cfa00cc02f1d8604fc1b280191d7608640b18ecf0c4200a475e81430282034c094803524562174479816722b2023c04880131d8a3b4427784070dca3e14161874907a61eba0b3c035042504fe0178ec3006a04fc0b383191d8e0d64109c2130dca0af20b3cecb02ce058c767812900323aec09f922b10ba23cc89d802f1d86086431080291d7a050403580d3006a45647fd80131d8a13bc1af86e505861f341ee416782c63b3c09480191d7604fc915885d11e644ec0178ec30432188403580d302ce45647fd86f682cf00a475e814306323b1c1ac95490dca084a09fc02f1d860ec401a80dda4aa0aea017c0191d7600bc1da813f1d9500be0178ec702c63b3c06e8ed90dde059c00c8ebb043218840698129042646fc8ac413f827e3afc0178ec702c63b3c06e8ed90dde059c0148ebd00323aec069812907623b2423493291d8a023c11881071d263862118c2190c4244e209fc02f1d8e058c76780dd1db21bbc09f816782c63b3c00c8ebb02520d5c1ad8ec51d960ed4240922a827f006475d813f04e6084c76983b504623b2a09fc1631d9e037476c86ef005e3b1c00c8ebb0c42034c8e98ecb1d9211a48ba40dd805e3b1c00c8ebb0432058c767862101a604a41ae8413227200a475e8037006a023c0488ec5027e3b42017c0191d7608640b18ecf0c42034c094831901ba38647818ebf005e3b6489c8035011e02447628ed102ce1d1cab0402f8632006475d821902c63b3c31080d30dde0b34017416780523af40b18ecf00323aec09483ef080e3b2c1da922b11964a9206ec31900323aec10c81631d9e18840148ebd01a600dc01a82cb005e1bbc76c80dd011e02447628ed106c604fe2e387470612070c2ba40dd80323aec069821902c63b3c3108129227100be95e951909dd00a606e81671db2006475d808d02c63b3c0698029005e00c41ae8413027e03ec0928ed30b5a44f476b413f82ce3b6400c8ebb042202340b18ecf00d6034c2d485c70b8621247688ed71da623cc09f40dd82ce3b6400c8ebb042202340b18ecf00d6034c763831909ee212447980dd0b8e170c7688ed71da604fe24a862107fa139a06ecec70632006475d821101a6023403584f7109224e4420914f01ba3b0c1388ec9076a3b2c1d8813f1dae0b9c76280dd1d8609940b18ecf00323aec31081671db20844069803700621fd434086490c9e3b442ba872d0e760bb41f7845508c61fc2173c1631d9e006475d81671db23b1c76b862106320844069808d00d613dc4248939006e1a04324864f1da21d1c2ba427182c63b3c7a28ec7063209c209fc31902ce3b6406e8ec300323aec10881631d9e034c094803701f20da41b18ecb1d8a0ed41f8813f04e206d42d986491da21de42ba4167a5620b9c0b18ecf01ba3b0c00c8ebb06ae0d6c7628ecb04ca0ed40b38ed685cf058c76780dd1d861bbc00c8ebb025200a401780310ab20b9c07e82730632084c07d8ed31d8e0ed42df8ecb1d923b5c7688469244a2622173c2e7256116c6003912c85cf006475d80dd1d860b9c76483b51d96058c76785bb0422034c046806b109223cc4238937108221842ac86ef025200dc018846908aa0fbc3b781b50e5a19247498e19071a49ec0738ed30aea46ec768455982c63b3c2dd80dd1d861bbc00c8ebb042202340698129076244d4109c1631d9e006475d8129005200bc01880fd04e603ec76985bf1dae2b9c76840dd806a0374109831912fe3b1a109c0dd09ee00d4109827089ef058c7fc40dd806a03741b2837f9d5e0aea173c1631d9e16ec138c0191d760234108812901a644d206ec1a502c63b3c00c8ebb005200bc01884f706ce104c06e85a90b5a03ec769935704e2049408f8ebf10523b1c898912907620dfa06ec01902c6069427b836708263aec108808d1d9e01ac069812901ba42c4173922b1dad13dea4c88350dfe1ea40a243f38b823b4a0b1c0191d76058c1ebc2191dad058e2ac8ec309ee38641678037005e006475d83d7076a3b2c06983f30dca058c27b8e190b620ec40188ec90c3e3b1c234897d1da609cc7248ec526523af40469111107e098427f8ec11d1642d230fc4f71c32058c1f986e501a600dc18c82cb247a172485a84ff013e20fa2d8c35b06c23b1c7628319059639222acc3f307ae0ec401a86fd22d64dd227bc3d70762006475d80350ab23b2c1da8ec309ee0aec29892391da5156627b83f3005200bc01884f3216e03ec1b4835b26e913de01b80211eb90e8607390b482c7058c1d08eca82c7058c70c83d70762006475d8037006a0ed476182bb247240721d0c1631c3216a401b8029005e00c485b80fb06d23b64848911a82c7058c2d483d7076200bc01a80310742039416b82cf1d8e473c76143a185760b3c761416382c6033c2d480370741058e0b184759f963b4a0b1c0370b5204a406c80191d7620a48988163216a14bc23a43f3806e13f400c8ebb01a604a42d485c50b823b5c7688ed30432024413991390b823b4c13980191d7601ac2d48ed70432034c2e28ed1012223d441480370c3613e476a852b0a663b348108e1887af0f5c76b80191d7616a410c85c11da609cc09480d30b8a3b44048913487af00dc85a84ff0ab242c4417861f1c3213dc76183d71d8e0c64aa643d7806a))) (q (ReplayFast.packedGroup 6 0xd140288e1905960c6403481411db21bbc2dd83f90b6244420a0c06d00fe3b0c1a280511c320b2c18c86eb0a26417c7688eb71d8a3fa48a3407f80fe0d9c076ced90f0601b203fc075006201fc76991411da205040768ece828301fc7698075006217040a040ed81da3b5a0a0c01f01f503b603f8ed300ea01b40288e190062007c07d85c31db21b9c1a48afb20bd01fe036836b1e4501b676380511c320064018801f01da1b9403681411d860f3c9c881671d82010c0b28ecf0dce144c76c807f0b8e20a47688ed711d253d476486211f2e3bda0b2c35900a238641af83f2828303b400f80310dd21bac76c8ecf02630d7419c40ed9d9203b409880f1232504c60288e1900ea3b0c167807302ca3b2c1a8827081db014470c80ed02620b3c16a8ec31d823b244b083c922562002098c0ed1db2007c0288e19006204c4761826523a203ec762821306b6023c8a38ecb1112449c414808300a238642938ed524ea38fc76b4131856203b476c801f00a2386401891cf0b5208a476788350a2609cc76985bf1dba3b4476b8495028223cc419813112c23b0402180808263014470c8495028223bc46680910a260d641d883d3102e041c0b28ebf07a204c48ba427380a23864289801f003209cc1598ec112c2099c3e78fc51d9a0ff402288f310663c5a114c359003e00c411442b1803e014470c803105623b0c1e7835927223b040b382b31d9e25f41af8ed28567014470c8513008616a400c803100fe20a44748ed709da29947d88ef6856303b476c801f00a23864018835304ca474407d8ec50426451c893882905623b3c2dd817e8563014470c927f00a239c2132c353003e014470c803101f216a40b3817f1d9e08a64be933682ff144c408416780a238640b3816481db007c0288e19006200bc1ae8ed301f609cc2d485c90b8e3b3c7688ed7237602444789149222a1dec03692af00863b049c88ec31c7e451c7658ec50eee4d94191840708063a3a036c0511c320b3c16a8ec327223b02028c0ed0dca42dc02882291d8d014685b80ed0dca01b476780511db2007c7818ebf00e2006401883190f0e3b4c2e1909701f63b341a0836706c60da42828ec31d8a3b2c73d82cd011e09941068ed52222443c1e68eba81db42dc0368ecf01da3b0c37580511db2007c7818ebf00e200c41148ec70f0e0b3476985c3212e03ec766836306d214147628ecb1cf6116476a8b97221e05fc241422980da3b3c0288ed9003e3c0c75f8071006200bc1ae8413071a3b4c768845704e616b428584951dae13a4107868911de21f411d40ed80da3b3c0288ed9003e01c401883671af242dc07d85c31da621fc3c3940c80db014476c84eb1d8e01b408f8e6e80db014476c84eb1d8e172400f8f031d7e01c401880fb06820d9c1b183691d863b1476582cd04ca01b437282ad1112229c7728ec10f0e4a2c422406d80a23b642758ec700da39ba028c0510dca1b9c767933700db047c84a40518f023b4c0288ecf0b76425c7668505092213a4478911500da3b0c1a980ed0f063b1c7148ec91d760ed4765835b086503b608f82b11d6a0b341648ec51d8e3b041ab927680db03b41fc80511d9e16ec3c08ed3212e3b34282849109d223cc08f806f1e063afc9cb8ec5069e08a48cc884906323b1c1ac9391057a01b4a2f838884534e5c7628f431e523b1c19a8ec105a60c345b140ed80a23b3c2dd87811da6425c7668505092213a48a4806f0ec6007c7818ebf00e20064018870301da015c133803b0d821bfc4d987cf1d762584a91910904163b1c7628ecb06323fea076c76300a21c0c3c08ed3212e359403693bd256101b63c08ed3212e56fc76080511d9e16ec7668505092213a4475914f023e007c0188ec516c2098c8e783590b7e3b441c4830b0451014602885c1266d014600f8071003210dc0288ec7059a0b4c7618ec100ae099c01d849b094e54a2028c437003e03b47818ebf00e200c408e91d12012473c762835b1d86023c1328e291d9601b40288ebb041a14c41da8ed3056609cc44488ec886f007c01884371d861e0c763811d239d10de9588ed71e063afc10785bd003e03b40388031023a474476291471c92223c13988d11da654543978fcf1da105fe0bf8eba86ff0dfc0e243cd879a05ba209c5c706ba40221fec5ad0a02484a1e9c2190436395a1afc35f0b923c421afc35f00623ed21e7c03106be473a1bfc3ef25490d7e7a181251da60bb676482e787620f1c1e08ebb13363b2a151c2cb063246ca138cebb042e3982118c6b90dc104c60988eca82cf041c57c4165803e0c6476382731da600c403c821312fa3b3c0838ebf1d76059430e8ed5032a3b220b2ced71d76007c18c8ec704e63b4c0188079042625f47678513019e032c0b2816714ca01d421b41658a2623bc47990b11066059429083b1000a3bc2109ce1906323b1c067835d06b20d5c76c8ec31d8a1ba4167914704263b3c28982a2842738640838ebf17223aec18c8ec706b23b0c1ad8ecb076a0b3c1ae8ed90dd20d5c7629147224e20a444590b104e63b4c0658161000a020427f851f09ea3b320b3c03101fa09cc769801f06323b1c1e78ed912fa03ec76785bf02821254768416386b20dfa0a0c513265904fe107937a81a73b5c2dc8ecf0b6a3b4425185a92506057c0cd402f824a0f3a00cc1631d9e) (q (ReplayFast.packedGroup 6 0xd1476383511d9611a41c3830b04c200c4021828f06a63b6407083d51da61494adf80d10fea0fb476b87f721fe278c3448ba081a3014470c806d01fa01fc76091a31052449c00283511d96036c07383b1078a0eec1578f2509421b949f1407f800a0d4476583451d8e11a41a59000806300140288e1900623b0c1a2835106960b1c7638ecb1d8a3b0476484691ffd00c6002806d01be014470c803100fe3b2c1a393b51d8e3b4c17681668023001403681211d8e0d1c76583431d8a0d2476c83451d86036c04f8ebb00a238640038ecf002220a49a79166802301b40908ec7000e3b3c00283471d960d147618f1521b5001e00283471d960d0c76283491db20d147618eaf20e100160368005000e3f2c9ab4007800a0144003806d024e027c0698eba800f0014036812508e9001600880071d86001403fceaf00a238648849400800b01fc00880071d86034404f8ebb00da03f40288e1900d244b40028043226a3b041d880dc81a3027c75d806d01fa03940288e19003200c4047808d01a2000c0078ec51d7a01ec137840726e220a49938f8522621d640b08e1f08e64912003c011013e3aec03680fd00a238640348dbb1b7a03b422b8007105220bc0bf887d1d7e082c6d9823b11ea19b40468eda800f050403680fd00a2386403d807f0006001a0bfc46b1d9103b60a0801102fe01fc003c0ed1d8e050404f8ebb00da03f407380511c3201a447a914d225a27ec4148889000e020c15684ff09c61b9427d8ece82ff027c75d806d01fa014470c808f011a03447628ebd154a447a076c1410022027c75d806d01fa014470c81211d7e082c88f8ec9076211a4076808f011a3a12076c09f1d7601b40908ebf0416049476980fd01ce014470c806911ea44b44148045010648bc0768ecc828301b407380e501be24d2076c50d1daa4ad47674011813e3aec03680fd00a238647658217002203b47614011813e3aec0288e1900da004476381211d7e05044b08ec120ba059e0288e1912c25002008c14100a2386400882d1059605fc76082671d85004603680fd00a2386404f8ebb1d96085c008943f1d8500460a080511c3200440218ec101bb099c06e416581ca0aea008c09f1d763b2c10b80511c3201a403680fd225a0504765809f1d7601b4072808f0006004476281651d8209a40bf81671052449c0c189ed1d85060e1da82aa82ff01b407280511c320b2c15d8ec282cf01b407e805100f638620b2c141013e3aec76580511c320b440b28ec3076a271a0b2d3e90283027c75d8ecb042e01b407e80e100a2386400c83b102823b0c0b3808f0122003c7628ed104de05fc76695051d82059476981250305059600c808f1d8a09bc0488ed100da0384a828ec1001e0ec404f8ebb042e03f40288e1902ca060e7638161223a54f20bfc167001e000c1d8809f1d76085c03680fd00a238640bf8ec7024a3b4c28c939300f905fe0b3808d1d7a003c1d8809f1d76085c03680511c320064018878726ae3afc22c816122f2216c0e7888d06fd059e1d8809f1d76085c03680fd00a2386403488f5229a20a443b913b02fe05940b38ec725463b320bfc09f1d76085c03680fd00a23864034801900623b4c9ab81251d7e3b1c8948459253e3af47fe8db282cf027c75d821700a2386403680fd01c2037c00c81651d8e3b241de83c902ce3b0402182d10a4a46e20b3c2671f89059602882ed1c31050604f8ebb1d96085c03680fd00a23864076c2cf287d027e00c803102de3f2404f8ecf0dd603b4763834500a23864165809f1d9e0064018816f172601b407e8e5d102103b600c803102de03b41818eca81db027c7678019006205bc5c983b101da3b0c375806d01fa014470c835102423afc10681251da6143424540ed803200c477a816e813f060c00c803102de2e4c1d8806d01fa039c0288e19013e3b4c9ab81251d7e068c76383c707860f2c1df8ec31d96437c1658345041a1b9423e409f9daa0064018816f17260ec403680fd01ce014470c8523013e3b1c0908ebf03460b9c1e183cb077e3b0c76590df06a20834372848a813f01442e6806d06d62e44093406d80da01fe57d8ed680db03b4769816502823b3c036807f1d860d140288e1905960c640b38ecd008a14648dc809f012216da0b3c1671d8a025c0b281411d9e01dc036807f1d860d140288e1905960c640348031093605fc8a680911da2171407d83631db2084c372809f045313fc854421380fe3b0c37483f882ff0504767817f216a03b476981411d9e01b42e48f2682cf03b4769816502823b3c036807f1d860d140288e1905960c64034808f1c924534372882d02ce3b3424d817f27ca3c9a0bfc0511c3201b403f8ec309fe0a8a0b3c0450a323c5a076c16502823b3c03b806d00fe3b0c1a280511c320b2c18c806900621704076801f01f60d8c762808f02ce4534724882d0dca4a8c84c8ecc82cf03b40a08ecf00ee1704018801f01f60da4765821b1dad059676b806d00fe3b0c1a2831900a23864165816504e23b2c0a08ecf00ee00c42d785bd0b6a3b4c76c8ed106d245020b2c0190062059a0a0c16501b205020b3cb9302dd059603f8ec30dd6014470c806d05960d140a083191022144476a8e831d7e05f41eb8eba828301b403f8ec3068a014470c82cb063205043728f4502fd0506036807f1d86) (ReplayFast.packedGroup 6 0x2cd431a93110c2e3f045a34a93883e2a4c38e8b509527107c19987ef16161cac0d48b3494cb107c585871f16a213343958b34937f171c9ed48fb8f9a3aca0a0c41f028223ec5a8470986be1c2247dc41f11f50506199841f137626fcad38141052641a431c956e8283107c26989bb137e2aa43d4814093f755bc3d48aa8922b06944c54333922a0ccc20f89ad96a223ee38f8b0a8ba318f498a43338836107c5948b4b137626fc20b8b2716321fb43f7870f166a0ccc5a389ad28222cf42e8855912be3cfc47d87630f1115663f287b512890cce20f8b410fde1c3c59a8417164e1f9458c87b506662cf42e883be8667107c5a086710bee1fbc3878b350c4e1adc3f684d315520ccc2d285d70a8e298a0a0c6150282056c2ac4915883e105c58c8915168127b631e90f8935b134cad38c48922b2d4c3df8b4b164e0e543f289ed028e27ec5a394470bee19c44d68b510c8e2cd42eb8627122927ee5a98a9321e127b65a98b27072a1f944f689fb14ca4c44549c63d0e262cd2532c4d314a7131c00849fba82234124f6cb27072a1f94a238d0493c74f4c87088ce917b109445e88ce85cb026c17249c78992216a4d9d0ef1c81266e3b892a0931f046c422497f8d5625fa4c6c6b70281262ea6b845c93130cd404d888892ff12bc0a049778bae3a1a4b7c4af04f605024b0c3ed033925662e3856c92af4f4c61849358456469247fc221069523ee1bd8b0a91e3540ca9848eb8fa20fb2468c0ff2485233e2129530919b08cca8743519eda3d5c7b28f2d12de39621a6c351069a3f1a465d15d0cb522a60d2865c914f1544671489b82a6056c01d46fb84121bea23ac12308e917ce1e585f291330824a7d488f8ac256ca446c6672789222e084954c902b00d440a42f98d960be2444c66d2589221e2bc938c8807049420142578bce095a151c3e9054511ee2d6847a882702642094883824a498a440c0ff2a6921fe01f956290d316fc98648678c3253da432c1d129e50ef61f29508858f20141de41f983f20b1a164c1ed0591216e3aa926890b3022ca9741cd844607322ccc1190b311e363f1878c90af1064a1d47958f6a1e52423c7b1202920fe336946a907b1f1c38048178c724c6a40ac02121c520463da89588f93110c7dc47a18cd64b323b7c39f289d1d265539240822b045495947438f621ed463147338a5248da23bc11508ed1bf603090ec8df70404adc42118422551237bc6a90fd6167a379c30f2a8d1bc602f849d0b26136a376c5bf1c591b0603980950446177a340c3630e8e4b52326c7a51e390d961b282c08c8f18f46ec46458466294a23ed40f08fa31d230fc66b0e6117ce0d8875f276516de3d294ac8b6326048aa95308ab3054c55544798be611e2292c1a50cc114161f490a689ef17f49fa44f5856e09e2277d28524ae1842276c4bd0c1d13ae31c899489d319a40d585e48973051c9d344a7a15247ba245c6b7155112069888e7525d511f63948b7488eb170c028446988a24f5a21bc5fd27ce488a219c75b0ac2130c2d244038b8617c21f9c65f0cb608941ebc7a510010f5632f865b251a1e943d494ad20fa2004994875287a71ddc82843d1814a19bc83b831a879f1a7489b42c386ca0b0a1e6c551157a1cca1e5c757276508c63aa82308793012c25a883d01510f1e3148478878b1ab43df87a0877f1994313864c877b1f2c3bd87f886ff1324ab343678cb6072a1afc89521690d6e08a80c281b3203497440cf8c5e246448e88e910f6139c06c80cf04710d662dc86870c32139cace862e86a71f2c3fe434ba42e1ff21a2c8eb1056139c067807c85ab0b543678081284212e219cc5bf0ad90c6691d911926950c0e09691bc85db16d49a942e78402016c0ff42cf80c2017410142cb826a071a164c135043a071a163c115058b016c05f42b38ea20cf42e393dc80233ab400842b185620acc73382c71f250ace16882c51cc90ac67c58e6305963e22157c04b0202074c9a881b2853300d40108298855b1d6417b841706790aae3da908e8547191c3e487dc84e7135430a4271883e07fa12bc257252109963dd87b91aed098604c807506ce4aaa109c39d28b508366bc874c84171ed47aa4183883a10540e2417f8ebe17b20b3c395051656441708a7d03ae0eb20b1c0a50cde4a620b0d1f7075105063ae86e0824f1e9488140eda15a51c206ec75905ee1d4206dc56524d9034e3f580d18b3e169404fc119017901fe3af8d1280db16bc10d88f480a30da49b5403d883a1222018c225288900660879278802339ac6a54007822e0c7c9b3400580320ec403f8ec3013e3aec002806d000e258476091712759001e00c83b100fe3b0c0288e190022001406d806d01fa3b1c09383490686001c76c8ec51d9e418c56986e50df63b4494d93f11ced006603f8ec3013e3aec0288e190022001403680fd003200c47638343068e001c7628ecb1d9e09bc289954d01a2233c414403180fe3b0c002809f1d7601b40698ecb00623b148b88ec104ce058a018c0d31d9601fc7618031013e3aec0288e19002201b407e801904de034475e9187007a010c760831d0529034e03681251da601fc7618031013e3aec0288e19000a036c06b80fd06aa25dc76c807b10522a4ca1b40d1a6e2387c993407f9d92014470c80111d7e01b407e807f1d82468c4158881000a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d8c1fa879d0e691c8e35f87710e9a1fac79f40f38fc64212070c01d012600ec8348b708147101c0e4407782423e7a00ed40f003a279c6bf80a30e362762038c4cd0461007600e872921f5007600e863d01e6038403b80710a82150c26385ee8e1b1d643a644e78eb2481200ec8170039069e3aa87f081e310649fe40ef8b5a139a03ac6490ad901ce3ae908a805b1d64845402b83fe291c0fe401d80e603bc1f48723005a00744f389d90e1a277a00ec02b003a00b414d80f101c201d403881a6933b18f4881402d814600b2391c0ef0f9e4fe403980ef07d21c8c574872913b11c8e38f807301de0fa438d89e6805b01cc07783e921f600b44e687230e2e29fa391c02d0f9e4fe43918a7a81df267401680ef281e2a220d3c38d034d26963f194ba933b028c879899c934318a423c499d933a028e03b80710c7a028a4cec07301e2038403a8071071a069c4ec870b07da55cc4ef48eb8fc63412383c41f01761d7c19f41eb819601f20ccc8051f3503be475807383d6066407780e100e601c431e87070342056412e41eb934a26740f58a14933b01c403981990c860684126822b0e0e051c4e589a501de01d44dd899d1342275c50583d90c9a4f7c2118dfd141e19744d98a1693af08ac4e5807714aa108c7f6861d0c3640e24ddc9a503d701c403981990c8606841268707028e07aa4d0c07700e629820f5c9cb045601d403981eb07b21f3421183df08ba0e4492541eb83d6272c11587b1033226844eb85e1137628ac211866f10de07948d281a50fc6280451849d780ee01c42a149bb9d661c4451b41eb900a272c115819900ee01c49e988ad11aa15040f5845c934b0664a05807700ea01cc038863d0e0e06841158a231566269451e89bb084629547a48f3b1e961864a6749bb828e272ca059037147926960ac89bb1446051c077807500e619349ef8dfd149e19748b290d5158d21b6107823883d71334211835317a106664e581eb281643ec43689d7033200b403b807300e206840ac8625134a29c4336823308f23ccc3108fa690db01cc0388639034107ae11581eb095e502c87d802d13ea28a455f87070c4a18e483589d714e221b44bc85fd1286301c53a49f583d612bc03a80730c9a21b431c860e90db03bc0708a5c83d7272ca0590fb005a01d40398a6907b219342118e57045607ac53d8a7110da275c8b783c690db08aca5581471426117446a88ad1c9e0eba0f5c9cb281629a472b822b00e601d41ec84230c9a43ec3d8802d14e207ac3838625258d07ae115802d1396051c0c481592ade284c4d28a6f08ba19bc46a886d115a56d40f581e522ca0eac54180a5034a290c1c88ae513e9395e03980710332068431c860d02b2275c7d28233134929a6039807114d206840168a29045601cc038819f157f051c4e5807500e2284c8138abf1afd29a60168a6914f6502c87d8a290f7a18943ea89791286395c11581890c72275c5388c0714ea17f430a84d30c3e29ba72bd40b21f600b451487bd0c4a1f544b988ad0332051c9e98a1294d300b4514940b21f629a43128a130f7a1f544b988ad07260ea4727c2871afd29a60168a29139601cc0388a690846067c0d08a13028e08ac81b4a69805a29c403b807314aa29867a48f4b0c323d3252aca5500ee01d4a9583b50c3a3f8252ac07314aa3d1c30e902a94bb514c12e4a5580ee01d4039952b1e9d272e52a8a610e2a272a52aca5514ba55cc5344a5d8e2229843e5807700ea1c6c9fb8a5c9c930bfc2084e4380c63cc2720c75905ee2b9420787ab0fe21fd49694e3f8bfa41b221cd29508724caa41ac7ab0f4e1eb438290d710691c1e03887069c53175c2ea8cca87b74e5c1ed4e258eb6134c7214e1d899236426a6c1370c161bf26a5c6bd04ce1b72689c055010d29068f7881c8deb06ac68343a19a9a460c6d741d5812a3eb20cbc1970e3639fa0cbce7d1cfe1c7c5d34165893614b41d0405780ae099c0cb808701ca039c9c381652466352a0b2c07100ae099c0cb8165010e037c07293870f9e075437a8d4b05361b649cc94951b0907561338057032e059404380e51a264e1a009ca410026075270cc08b01223b9a57dc68915f537d620b840a815716ac2bd85d922e602aa6edc08f0116024477f4d798c6a185a624d0690c292d761bc8b5c832f312413381971a96099c02b80711e520af40b4829b01d62aaca9441979892099c6bc8f2922d2065c0c58dda832f35e4794826722d231246ed81972a52184e3d486129bb7524ca944dbd9136184a6ddc805297136ce3028603007535e662482671a97015c14d86b72a51344e1338ea505351e0e3c1901298eb2d941bc8b989893015c13384cd053511d64028eb30d4a11d43504c038fde1fac225947326721fea5d1c0dd0b8e4b4a5cbc05d05352e4e96982f70eb2102c3fa87f097232194a478aa6970f1d6436382f50e992dd62e394d8828b070c302814496c702348cf4b618c36084257dc5ab021e04fc8e647d9844a10143ec4af981c603dc2f84ae78d8a1b1c44d4ad588762b4e20a840a82cb05940434ac38d8a15ac3a9473f8f521cfc3304abd8c3a53d2553c041020e01ea552c08f0686453213fc7eb04fd2a6e17b94ea95333e1c3368a98952702ec3af8faa94cb17dc199c1ab07990506532841f02822cf41998b19082e2c9c1ca87e51526) (ReplayFast.packedGroup 6 0x177a01dc01d0075295600e9068949f069454c4a478ebe4812522c233283524d649a86a68bbb25a486992cf27a609ec0a38707263e0dac2ee4a43876a4b4a23cc67108f128f697e83cb05f1165e32e85970cbd28de946865e94631d7c85c4a2b88b60b6c1b58a2e945300743e582c72ab9288e184956106c21fea1dec0f501c60e241de4a178eae266a50ac42326b5284e3af80bb0679283e3b1899e9417175481e49df8f4a49ac90c47538d7e1dc43a949d78f961dc4a33899a9327105c720497385ee50ac06e4941803a10640df89410ad62092441c4d923da1852411c01d1f8656c2062c0c51432016c30a47e7818a286402e82308e7b0074a5b88831bbd1cc69c2918a8cc72b047f787a90aca036ca9f865e8c7f08cc2ea882289cb00746d9950700750ede39e87fe856325049d987412595051620c92e480270ac44eb85fd1eb6004c30a83b709ca198c0a290f10c7e0042331c01d0f961afc3b887af07460e9433f930f1586102433044e5828a0edc4eb801321e218fc2fe8615056213549f3805f055a13946978c4b1a9e30041458dbf014a2cd420c81bf189d13964eb85fd0026185402f82b1076e4f9c156814521e218943f3871b17fa311c8898794878f0ed43d74145803a0edc00989d70bfa52ac878863f0c4a18547ad82b10d72337426c867f0f5e1f341e381451a9241ac6494145878e275c00990f10c4a1e443ea801d0562264c4eb8f5b002643c431f83b719ba17f430a84d90d7219fc3d787cd07da1f2c88394df09a6340c5458a871a72354c59a8c4b1c0a373411984e5029605246f0817d032604540a28db51b8e00ec440825f26790f1e00989d721e218fc3988663078e34e2398c993078e33da331c01d0562264c4eb8f5b002643c431f83b719ba17f430a84d90d7219fc3d787cd07da537c2698755295618943f3866316623114695879504f656a450c89df17f5198e00e897912860ac44eb80130bfa0edc35c8f5b0c2a136466e867f0f5e537c26990f10c4a0f1c5968d27080308cc30f43c7803a0ac44c989d71eb6004c878863f076e33742fe861509b21ae433f87af0f9a0fb4953932b1416373a1dbc01313ae17f4a5590f10c7e189430a899305621f9c3f08d011aaa34dc6a383c712f210044a183b709a6537c6968b3304661cc21dbc3b7056110063f083a0876f00742fe86151eb6337426c949b0cfe00ec3d781c32a19004ea078012876b00748fe401393ae004c166c5fd100a18e47f892530c1e4bac71686a08027004c00e89d71eb6051c1db8ae70bfa0ac43f782cd0cc210043a842cd803a0ac44eb87ed2682105c3f78f5b1326051c1db8ae702b617f4854856b113619fca2682ff0f5e1d343e687f724ae004412f8d4b10b60fb41c38deb0c1a38247028e031b9e37ec1da82cd1ca9004e0a383b713ae4bac00e89d71eb62b9c0ad85fd056215942b5889b0cfe0bfc3d7840b0fee004ca75818f28510ede3f387e108fa35546a38d370c523eba0b7c01d1eb611d499a4013876e108c3f386630c4a25cc42388dd08b61174705820f021a0ac4227844b13ae264c9238a0125d605bc99490a91b9e37c47028a0b068616e40094a0b9c164bac31090a91c0925ce33189d705624b7c7058d390fc23554158844f0896275c59a89731b9e188470290a907aa1dc49b44973a4ae4cac0be8dcd1baa07446f046638562113c22589d71c1225cc69c86631c1525ce70482b1089e112c4eb8e0b12e6198e30d86191b9e381499592852152198a4b9c01d1c163824158844d13ae1f8469b89731a621a143438a0125d6381c89f8de092e720144ab87111a690ede4c98c390562112c63f87e11a02108c3cc879112e6051c1d588ab116e0edc1508a0b1a0655b463f8cff054a2e3a505c7e113263404388844919fd25ce50589d70bfa1e444c98d0313ae391c3ea897312061f844c98d0113ae52ac30a8cfb095e2b049758cf50a8e256a505c9931872282c5c789930562112c63f87e11a02108c3cc8791141e284c1d488ab116e0edc152956d19fd284e1418bf1082e2e4a507c7e11a021ae435f8cfd0e1633fa505c2b113ae1eb4202865c93eb1dc4a7049e7870e37ea4ebc7e313ae35043948b9e93af4c043f187e11a7e1dc44eb49df814a371a4ecc44d0ef21fea4ebcd3d0e2a2e7a4c9c2b11326272e3e594ac93270ac4ac482b1082a201c3f089931aaa069c00849938562105440387e10022069c3888d5092af1dc479f42b18fca255c66c82b12826331a4abc7e512ae1c6c66949578fca1f8466b87550562331c40387f10e223c8466a8abb215255f231bc44113250ac63f28c310c6e0ac23edc7590fe118de3f289cb0c6e3362158c01d0fc61f9466785fd139633643e28803148a33444ab88d5269a194431f8b250fb64c4487882330316061c6558153113611845c286fd22020dac15849578fc61f9466789cb19b2200c45686510c7e31dc878814712ad272e3f187e5199e1f9c2fe89cb1f5e1894666862919a220144e6c65d134636da4e5c7e30fca333c2fe8147145a18546668cd1095e0f1c4b989030fc61f9466785fd0fc2335c3f392eb1582151c6658e290b0518de00e87e5148a1f14980863708e9208e4118698893f0bcc05d89cb093e12a494949cb803a106442b803b080e51724ddc01d259628e41798db293671f2c1a987f90846)) (q (ReplayFast.packedGroup 6 0x9fe35b801f0c7209fc275949528822c3c3d28a7b04ce520213fc63902b209fc30b45978b2e393c3ecc7d91d6526ce17089b295b306acac84927968a199c59d481f8cd235723c9c75b240909fe3f7824d04fe34cc10246d584f612bc6b2464380ae3e8a236c7d1032d0f7e0c4818f090d015e49387cd00ae1d5442d84cd1c821adc00f94951cee1b6a02bc46d124e30fc266863d17fa1d7432391050c860f7c02b8f2a8c87249c61f84cd0c7a4c445fe87ef0eba11b43238061231a51cc6739105003e226c0a38eed29221b543ad827b0c863a4456c84230ec61e4c5ab8b1119b650cc3948395175a1a2c40f4b578f6225a486983af16ce1ca49ad8b568f271e4c5889433206637f43dd872916b930fe493801f1c821adc61f8e7b8eba517c73386da987f249c72086b72aee25c4236827b0f9a007c95b910529020adc8c48e2f1cce0a5436d92f900ba1fbc30b94731a2a189431c8e7b0f2911b64938c3f099a11b472048cb8f52232c99a4d9194da1fe2261c4c31b213a862298eee9d2753ac92787770ad936ae6d593f69d231f3461ac7eb0ff930ce13d879496cf1ca45b34bdf80ba018410247938f621e5423e8c35286a1e4c3dd93a918660b845ef4e8f950e0812745c6b727ee126ca404b738e522dca694c66b0cca1c9c6944e67898a399a740c27b1d013a163ad837f1c4a263c741c27b285930fe00f86df0f521aec35e889b0c2930c6406908882d330c432d412794aa30fa02bc057099a18f40b481272aa6191c0b9864c89a300e42684e818dbe1ea43074b738e222dca0b4c75d052605a436d44d1806e0094882875d09a139fe07280f90bdd39063938ea288db1adc3e7801f1aca136426294831c81118e231846c9cf71c9c6a34e77a9020adc733c6b709b2390266ac4d30bd130fe44d94aa961f008426c8cd51ccd2a465ee8c3f15222c3a66ad495003e1b6c3d487a319a908369cb820c89a3007c2688aab0db539ce26694909ce3133431e8bfc87bf063c0c58f2a82d3007c1ef8169155539be296805727ed350e1198d429cd72e743148ba097fb525400f86db0f521af45fe43df8f560f7a733c01f0dc61b74731c4d91555263e26993132add0f7e3d183de833f067c4c7819c87bf0f7c73183dc9ccb007ca4a84d31c4a1b6c35e889a9cc7352c8b44e618f9a114c3fe4dab80ae15026b5cd6b1b55382631e90f11c124c4272fc4bd14f533b63f28cec9cbb10749bb43d982e20f6272dc0390601396620e82049caf017c1024e55a18e06c471f4e4f8bfa1eba723c1ab21cd390652a8ae89c67114407d4e2d893651fa714ce0b0c22183c260889a9c1717fc52a889b09aa185a5cbc337172e0cea6bfd5690c21335637e8614924f1c6c4934643858e335432141cb826a072a23cc66508f118de1f28636924f2f4466b892719aa0b1c00f86438c8620144d185df1afd382625e889a88eb201423a4d4d900a190c71d89a30bbd249e4938d4c9c0b112c0784b958efa1dec07d4b8ba2ae055401d4927924e2e543e881970e522ee43948b8b0fca47e4a3b8bae9c07055461c4dfda0ce116a493cb950e52249a6f8c6291771249e20c844b28ea03c40d28bc1124e2ee25cacd4d0e522c1c3e881970e522e541f28df0972b1ca433687d1263a065c5ca82330c7a2ee431484791f5e4fcc5e04df18cda18f45dc86291c122b6a6f0cadb177133b63f08cec887f10fc07d4ddf94ea1eba6eac7712aa135363948bc8965f105ca6341df83be0c6a595cd4d16562cba6e7c0bb04011dd6406825300791dce3b9877501f537369c583069b8f40fc1f14dbfaa5a30e26dec6712a1d36ee87e8225140114962a385249b6f004c5ee8bf90bfa269a695c6671a5511e631484789b6b004c6228adb188136ce7b086569b0b0b346a04d7fab2603ea6a8c7cd140511d623a87f89a9f41543e58474939b20142fe89cc9a9b19a43378d289657199c59548478cda08cc3d888471d0e23743c3846084e709cc01d4d479a8e19bc3368d2a9a8f2cc43358b2a9a8b33646818425192934fe3ff822114b134f63e587711001300e3e68c029a6343c430886011a2934b66968d310af615e47834d31a05e15fc7844d2d9e1640f42be9030888311049c48ab29a4f1dfc3ff4d19900e50e2680d3231cd133fe33890e8988731146208927188533f6338949e99f74b3c9e9827b19eb051c6694cd7a81e065a66ac4511b75285e2b28a1699a74c7c984870699971dc483f4cc785ea1d42509c41f142500c69cd834b00621ff2655d1eb066d31fe6a286291a6931be40294388e131ea43d68708989f2fc412091df01f52f8e1128be29893045c0614c4788460aaa00ec01d1a9930e600e8c4883ab00740ea4c31803a36ca23ac01d08e92ff600e8dbc8dfb007437e489b803a226a5f8c01d22652e4e00e8e3296e300748a04b33803a5412017c01d005d014600e8050964b0074ad84ae9803a3e3a555c01d15552b9e00e943c958f0074aae4ac3803a542a4f2c01d13c92afe00e94bc95670074a544a97803a52da544c01d227d215e00e8856950f00746374a83803a41ba53fc01d261d29ee00e8d1884ef007413b4a75803a3612538c01d217919fe00e867e904b00744124a1f803a287a268c01d09a129be00e91d094d300749af4a61803a2a5a52ec01d2571090600e824081f7007407d45df803a) (q (ReplayFast.packedGroup 6 0xcac1c7437f8342068c9dc41a989d610041bf801d0fa206a498e44eb89d6100400e837f0dee1ca438d81a9131d1bde31a84c7262a43e42a2853d2186061437b4597924e19bc40f44eb803a015c3e887110e5213ac2cb955089d71004394801d0c6a13ac38d837f00ae1ec40d48b7f17a62c1c6b389a7145226044c381470bea17f45d790d9120e35e45e084af0aa24db483941a98c6a06a404e84cd0fd615140c286a889d71f8c3f084eb17891b563be870089d71f2c0b74401880211f43f086d508da2c443948b6f15b62daa200c7290e22007402b84010daa11b4275859688031b5400e84cd0d6e1b7c13d90450e521f4c00e84cd0e52015c3ca8b7d08022f323cac01d099a1ca431e86472622051c3d88795075e18a48698ba9134a2ed236ac057003a1c6c36a872917a62f243f08de088db1d6c732437f803a0dfc23685e10f221c4439484ea88db0dfc00e80570e221ca438d86d508da2c448228c670cda2c5a236c0570fa611b474284ea8fa7133402b90451aca232c13d92110c4a4c4457f46d5962a2c4a1bfc01d06fe1e445b9801d06fe1e4402b87110e5225e42cbc4cd17022f5c200c7e116350dfe2008b7308020dfc00e80570b2e18943e987110daa13347429311108e1f8c3f08d9a908f1ec458d8987164232d464d8be9198232b448389b28dab1c4438d801d00ae1f443d88eb1197636845a68c1d0fc228a46b38987217e051c483883f21e235aa2cbc401003a015c38887290b2e133436a8b1b17011b563f187e11982211c6cd45978e361c4402b8eb11abe32ea200c01d080241142cb88af0e361b52457c8af0b2f0074200904500ae165c31290f90e3627749688a288b2f007420090450e36165c4f692d08b2f007420090450e36015ca3789dc8803100453b87290b2d29de20088af80ae2c72200c37f003a015c20087290e3622bc5828629160122be31287cb0f6222bc266870f1aca440c98887ef04f636ac3d6861709e6051c2f783af01c622d472a8ce70fd122be5bf88af0fc229da457c6250b9a1ec44c38d67120e051c87888af160629de53b8da296072c7c6b18b031b192c7e3148d571aea26ce2a8883e915f22bc60b4401803a2c7c38d837f0f96015c3d88401100e52b4676946f13022f9c65e8c7b22aa252c4d94b1f899a30cc6b24b03814a15442c24aff963e2c0c57f4b3b8cca2ce2581c66716052c7e337866917552c6e3d887e928de0e4c45a86251d020ea258acb1b162a19b46324b1b963618f498a90f9028e3fcc59d8b3e963732cc3368b1e945351bc3128b1b1acd263e583866f175d0dfe00e837f131e2d3a1bfc01d169e0dfc3e8801f2aa2179e2f38a28969f0dfc9df871b0e52190c5a78a3106fd2d3e38d8b1306fe015c5a7935d13b92d3e38d87e119da272c75849dd996632f44ee8ca29637051c98a437f803a0dfc4bc898f8eba06a24bcc01d17a21e4631a801f1a9d0dfe00e80570f221d7c4bc904506fe38944c78b7308da3a0a4bcc01d0f22015c38d89790c4a2cfc87c8b1b167719b43348d8c96371e4438d801d00ae25e431290f925a24c540a387290f6237c44b48c651f5232ca4bcc4c716362cec6328cb312f23fca59dc6650cda2d1458a8847163d2c6e58d8b1d88fa309cad24b1b9f5e25e60a385d0908f4be40a38ff28f2300743c8875d1ce11e4602b87290e3610043128b130b9a1ec459f8df118ca35ec6598d631b460e4c3f08d05130e051c48390f11b1a17dc2a88b1b21cd100638d805708021e4442344018e362c4ca1a87d50fc225e46d18d1f169e35b44a184009637075c2c248478f7a32cc6448847163d1eee3dd87bd19452c2671f90ba8347068c09981a095fb131c2d347b994aa13b631e86110c7a13b444d446d8f7211b22a0d2211cea1502465c8cb0cda19bc64c4a91848e1a9a4b8c0610075232e58d866b1639208e31e93108e4318d487c46d58e423192321cdf11791165e5b7862916d513ae584866f176111b63dd87bd1949007600e8e4084ff107c825419f89a6528a09ec7a31195007613f8727003e007466b86b70eba517c5879571292a09ec53d89712a22190a00ec72708da55e4275827f08da015c35b945f003e3f0c52a875d292a00743e582c70f5e42d441a401d84fe11b43e880570daa0fb439386b71f86517c00f875d292a00ecab8827b14aa1b6c41185970f9625c400e87af242204f40cf48238fa20fb435b8fc3007609ec20b8afd1522108c411882529fe069409a8c432422067e312819e95fb004c6498adb191d2a466da87d107264b3c90888ab115a260c73588b711aa43aa36ac72704fe11b43ae86b72ae23cbc13d89710c8648443948e6a8b2f004c6128a0d18ed09fe36a859704fe335a36ac7270b2e335cabc801f0daa2a442fe945309b2131440a803b0f9644047454a919a5234ac69d46d596761ef439380130e5239aca1a44eb8e5213aa2cbc6d50e4e335cabc86b715222cac3e582c70b2d2a4636a872716761ef4009801f0f9650d431284748dab1c9c66b95791a8e2cec00987b1130e1fa448388b5152236dc5fa8bdd17fe2fec2a892cf0daa256a548c7bd0e4e335cabc8d47002650d43d887e9116a2a4413d8afc9523335cabc8d4700261ec46b284af16ae22e46508a9096af004c3d887e9116a51c47354b3b8e4e190a57ed2cf1b6913ae57e866f1735) (ReplayFast.packedGroup 6 0x3a3e4028e8594521f3469587f898bf17f43b78a7693574b8c87a89aa827b04f43ca8e4e982f36f466b4b39889a1ffa57fc057182d2a465a18afe8d87242462f439f8d860e7a406c66516711b164068a90870b171c1c245638d8a158a741c7b5208d3a069e88e8e9b6719a46d940e180b6038224fc097093d13967ad84e485ab147c16a42af84120aba6adcdbd1ab539fe1908e089cef1d647044d5b8fa2015c00e95511ab6548c3914e7185ee28126abc37707a1249e0ca90f087e70bdc4938dfd07e6008401292f91cd61eac6ab8ae49cd703745d1856c9ccb0ddc18d4e61849600f21d3c3a72591394620c947282d329fc0b44b3f9eb617f459f88fb1ca2196c22885c70481394659f88fb1ca2114494b40ab820a02aa72bc1571cad395644d92f887b71f3420b844b07b651ca0c7c177031e524a581c7a916061852726d1af0c1d1f6697590f1262212743ec44f58042057468a439f873e13d2384c7cf1c5e0c1483f8dcd01f21c2213fc67f14f6295401d860d04fd38de3e483049c6710649024e198eaa382640390889c07090c12a8da08567105c17b82b29bfb249c02f82ac9be319bc2c34de18cde4afa6e3cdc727d536f6790801c8e9308643a44ce785ea0aca63acce718e936de53885a69b6b1fb431c8ff09b5736ac3d7430186020c1a6d5c27914a9368e3b894ea9b4356ac6954d9b88a638ca6cbc0f70add35e673f927a9adb170c3ff4d6b96162ecc0528b6499cf0dec6734d5f9ade36642a88dae9ab711245e84d57939e071a6a3c71f183d34ce85592889a571de43bb80fa9a530e6cac74d1f8e3e2eca5d6c71f17b50e3e02e838e97572eac5d64a23a716288a676c807088652e2673c37717e5336e16d8cc18a8e493a65ecb8d0e3e33ba65dccbb168e199c59e4cbb8cde19a46b04c198c6a3062279c4f109e50cce35883328f8308cc45e47bf8f82329c3df8cc28f831f043e18d88996b548429e4b49a5ba2d22656cc0d014a356215fc7551a960afa5d5c6650cd62eaa650cda516a208cc6904c9b846636f264cc0f70389324e33880f28c87216c00e462d8c8618b2626c7c926c52f7668a8bdd189932265aa866d1b5131e62eb83be98ef1d944ee4c438f9a3a822d2d2c90b4930fe5a8866d1b4930e65a9866f1ae11e362a8878c97d32fa46d74c338b8e1fe2613c7510e961de49b14c258fca1f84679429fa0fe0a7c3fd43018602433c3bc8800983b1ddc3a543f3924e016c15643d587e60f5251bc8fb14522cfc22892c1146d14fe29f859e982f1c4465d4bfd8baa3a1a5eec05f17b92fee3e58bfc876f0edc205441188222fec1654c0f9aaa34bc2a88d4097ff19bc05289d097fb1afc9a289c10e012fee205822508212fd6985921f0e952fae0528c1e97d333bc1708c1e97cf47cc2d24bdd9a2a030407188ba97af06fc301856b0cc12f4e9b083a0975341645d44bcd8cda356a5e2c7770ffd120e3f187e519c90f661ec84828ac7158c93644f389e61afc78f46978bae1a5a5d8c0a506352ebe2e085f0975334bc2ea8d4897271d5c2d24b81a1524da44fc4b6796ce39e25b9cb730dd21bac81d4b739fb61b9c7f24b679fb614347ef474f8242529a1dac74d0e9e02641da43119f663bcc1888fc696bb0c746074005808200fc0024b57820e08ea5a7c0990b412d361ae877e96932d2471b4b438cd6199c3378b42969302b4269875b19ba3eac02e8c392b4e02f407381190aea432a5a2c44b11f52cfe3e6933483bf45f41ba828303bd2ce6334866716712ba69998b9315d1210e3838a1306ae210a03fc707145e50c403f8269012e019424e8b3310ae314c86842d185a22722166c9ed05992cee0568e371552054c0ad8aaa966f458463c4b1d963a5322592c4af14752c8604b8093275d184e31e84cd0c261b8258fce3709a6569c58ec29318712c6e4f98e788c5b36343348b488c5718b43158d7c915322a47c34b1582b2105c9d18b1511352c5e05695a71c1655ba29fd5210a7d2c561d182f30822273c1654b1380c23912587c27b09152c1e13d81471c6d2c163ae9204960705740aa8aaa960350c453f807e95ff2cec59b4ae7894a183a56dc7b52b69268e40289a2888310ec22049bb9eb626ea379c0ff0de50e163d48384943f130c50f47958f4e1e5253bcf5b1c11028e11280a292e7105c4b94a698fc211f240ac037102928a64028e6089871aec2614a0d811a38624f2c5ff17d513a63f284e893bb1f849d442b385661d321dfc7e3077d2726034912c9367037c57342d580860b524c7c66f250d25e62dd8f349263085449849618fc249321e2c7b3078900661078018895716e4726438589560e121d9c6670765249e3ac95a890371ed440d48198122206247fc7e51419232e3aa8d96915f19b4a134847a3222c9240fc7b713c91f66975856f01ee1f4e98b8a008f2b1eb43ec865c8def09040ff46d58c161eba321c6650cda2d12320c44f089a29a2275c8ff1d65100600f84cd292a2c3c701803a83530564138401d89d60074394871b00ae2dfa00ec71b003a13ac20092d109ee06a2200c4eb0f7a1c6c00e8401035247e427b86430c825164a1a464198ca358c3208d8c8c8713ac20087290e36190a200c01d00ae1f4431a81a923f20564a48824d080113be3e586d489d706a4739801c8803133c40b8961265613bc01589c8871f)))) (q (q (ReplayFast.packedGroup 6 0x9c6d6879f22c222c445688a1104223541bc8e6911fe30b422d8cc3084641343b187890022545c3468d711832369a013c027184233dc6394027984231cc1288d2306f231e46b88cb50cce36742fe865d034a009c70cc2511a46108c21288fb198531e612883ef0eb6067c5a984210cda48146d34bf7845612e2580c8b5097102e63af8a7101722c02529d0751ae10946403825127b234da460c6651b390eb62fb881084a309445a98c211dda330c1d68d71014a31cc69c8bd8875b205c1288b531b4e3bb466188c11b5a0eb43f287e119e22fdc6d843ad98e60e4c3cf87b30cda294c4b490d3075a051c97c85d11b12367463c8d529183308440b825116a6369c3368eed19861d6c4038c7325d21ed44608cf09bfb1ed46394d39a8e20a0c45888a11cc9149631c8ad684a334646108c730f6a09446b88eed1986149469c8cf11bfa36b4973841d21a626946ce843b128137f670c85249a73308463987b504a232d47768cc311831f944b490d328e22f62292cc2118e61ed41288d71196a369c20e8eed198636c40d887e119e20b8468381a51ace051c5ee81ff0c4a08ac4ea4251984209442928eed198631cc3da84311b5a1e7c97388ff116a33c43f48fef0fc63672292c251184236c463987b51dda330c3f0896921a610c49738dac84a3369c3328d9d25de369c3328d9d1dda330c6d881b119e209442188dac84a330841708c73072617f4357879f04a223044a785251a51251e3ae8e088d2719c433289870d2624ac115894699ef33dc47f4d379b5a1c7c5ec4d3585b6330432b4c518506314267bc28317b133363da87e113ba1e746824c8fa8fa0be46d642ed820e448a054c4930afa0bb4a4480a8979b2f3463843b38bee0eca641c08f24bd3106327893097ef10547704b9d973a555a14acbdf05292e76539955528922f82596d1b1203d29ce5ea9555183d10c620e843089af10643c9844b28ea51cc70281bb09ae29cc17f82f30361135e26b8231190529ce3ad8aab234e215a159c75d0d72242417b82310566036c6fe437586ea3c3a0efc1df1a6a1c545ce480b84f63c823e3c6cb19ad1c167528e6a83bf335c62081df0f9e1adc78a877b0ee21f1c405839d06be1c1471794730fda48a2405cbf71e2a1dc469b8ccd173a1f5e1bb8f0e8f8f077c35b8a731cf5077e78d8bf7173a3c5c69c81df19ee31041418c8f28e222c44508c5105b61f1c40587d706ee1adc78a877b0ee234dc7878ccd15aa20d4a3f92b5220a1b7a0efcbf7173a0ddc3e38c8f1e2a004c62090c90f6a0a0ca388c2d116222d44568ccd11421fa446a87710362077c5964f1b973a1d7435b8f150db6517c3948d390f8e363c7454f178e522e7278acb9d26021ca469c4f118f5e0bcc52a4f0f85060c548fb8e889673143400243cd8cce0f324e6c8050bfa4c4456b89cd1fe21a849759253093a091407d922d1a562ce2785c293052200ea71cc12b1c710016002807c8b6701bc04885b3229939be7378aae97bb43c430886170c022f72784c1b106093c1e8e291d89c8b01942668e449df3367465882a5178d39c620b8807087639c2548c7b50cda2a4467f42b1900a0ac21e6c6af20e60f3449489050f0246a26eec72f0f110d6e6ee835b1b852e2e77c905a8b0b026c2c24a9b8eb6401a38ccb8319861c6464a4433817610cc2fe8b1f2b4e2e2a3b0c4170cc61ae454d82f71fce158c40f867f15ca273c8368760850b0a145c14f0384f623fa77cc27b0db926463da899087fb15fc84f83fc9def039407184548207040c5524ef584f636f2778c5ab0af2342a777c405267d3b9e46f8a5e941344c447486210b7228242904d91844243f244ac8951b2123f647e865c9dcb03e48e04ee3aa463d0c19a4edda59215b276dc78720853b667ed85b91fc53b5e3da8f369dab0bcc7dd4ed38d7a29549ea4ed185e60e7a767c33d00ee0cfa581c4cd16061b6a766c60f098a226a371c75d0526136437146bd8eba1af414886e094ab1ea47e18a5499ff1f8c67f43b38ce20eca765c8032119049e31c812714aa13143074ec99c7e0b2ca5547218cd219bc6cc87211add3b1e3aa8c3099fb1f8c67e4c9b8fc6326a712ce250d7a55da762c6b113b93896261889b1c493b0e2fe93e728f1398e7318b02841b099c1064ec1882e51d275fc5f5295d3af63d994dc9d77207429f493b9276301a75bd1f928a9397ea2389ed28212f9e5f385e89a3706ac6314d1583565342529c6cb14a5339e0ae8e430c2932d66d3866b1ae129ee5f28a7b09aa057430b4bcd8e1631ca5a1c39d08964b8a406cb4310192a460e89180901b2a444068bcc98ff0bd4272433b812e024c19d462b8c5631fa27bccb523dd133e3ac8159083e524427b93f5099e12f43d4860114aa345467344f5816e13d2561c7ad1afd09ce2fe888f0ede226c13944cb9cbe2b0a0a8c021037a054468d40b98172132a272cc5309c93ad68cb88ba9d6329541e34eaf883a056472e81ff0b3a519430a4ead8b921ffa4e9c9d3268a0bfc01d4d158eb239ac68a83250ea21d342e392189d4b00e481144b9a2ca12e4a684941837e25040ae8e4325f13a8e14b8d5a9d43561ca9184489c1718f470584ec97f71ecc145907892e71dc45fd441185fe10421efd2f907be4c42292c5252585198e2b2866312e511d63d284749d2300743e889572aa1) (q (ReplayFast.packedGroup 6 0x2bcc2198c3907e6189431f43f3886635c4166802719e231cc3da80f116a6094469186c308b64f9c1f98db10fc22ff426b46c3886603c461c82511a4631cc5a98af30c7f43c44e681471b4e21bc7c38563834a280222dc0f1086630e46b88b5304a2348c22d84230c7e135e31c8da688b70b340138cf1086635c463987b501e22d4c1288d2315e6211c01c87b91aa6174c22d8da70bd208cc7438e07032a378a22dc8050f2a37d4a6a92ea8867094469182cd004e33c42fe8c730f6a105c0788b530ebe198c9028db11b4e1f841718423067a18944bb90dd1aa50cf62fe8be51afe211a166c0f116a60cf433682cd1b4d0cf65ec8c2101e22d4c1288d23067a45f411582330a4a369a19ecc2118e61ed446a88ad290a1e644a242b18846207a09ec1bf132503c6aa882b11b4e135c6b885d508b603c40138cf1067a06c421982db1bfa36c409e87e1130e241c2a891a912fe2bc226bc45b01e2009c67882b1067a06c46fe8db10fc209446918af318e625143f484d711aa22d467d8cc288b7009c67882b1067a06c43618cb481e30944691802719e20ac419e81b117b20dec639827b08660b6c6fe8db10fc20aac4a287e91302108c46a88b51296118496783af075208ac66181470f3a03c498f8ad10e7110ce0138cf105620cf40d886c304a20ac419e8c7308b636c43f08d23196a311c219445b84a21bdc6914433856232d46b8802719e20cf40d88dfd1b621f846d384190816103c63987ab073a06fc4c387e91986367448388b5259e15444b7895a867b09441588da7004e33c420c8d2312121d5435c8c2106f210cc19e924f29d6151c3b185631ae217543c4895f12ce22b448188dd12b6116c25784230dc2102c13d948b18e5158e219833d29d61d8c0138cf11212308420c82511a463fbca3e85631b3a31cc3f187b50fea3ce440f85cd192d10ce1588da7004e33c465a86651fde367219ec2db18e61ed41288d23004e33c44848c2106f21ae43aa8419067a23644b6845b0fc6108c4a08d9c867b22845c542b198e6009c678880524520ac42198d9d067a108c6c485f7100a1f8c3da802719e210645798cc30f7e0e4c3a2840d08160c5c0d287c10fb20bf46828147178a313a3ecc02719e236c464790e71ae11f060138cf105ee01cc6d895851b590cf6402802719e210643338a5306791d161588423100a1e9c3fe44338846009c6788c6129b50ac61288d230f6a009c678841908661d146ce81bf05624d6c61091a504560b9c4dd42b1804e33c43f082b11b611d163f182511a4610cc15586f786f62f62219c433067b009c67886f7067a35c237bc805004e33c420c91c7191d10ce0138cf108321d145238d70867b199c09ed2df1b39009e1288d2318e6009c09e8cc3084a0cf420f86f71b4e1de46b884330e8b199c9fd8d9c8def1a0c1288d2318e6009c19e813d198610943bc8cb5083e10ce3da87e5130246943f4915504562c0219ec2511a4604f46618b530866369c19e87c088672d4c1288d23027a330c1668e19119e0cf60d281ab14023672166cb53187219a41668d9c827b0fbc19e843316a604f433686691b4e28dc6ce413d88662d4c19e8db10f9a31cc1ca87b50fca1bdc6b88d05028e1d146d3813d295636743cfc5f51c8d1d1663984330fca0cf437b8d7104a2348c5a987b507de08cc54889d51b3a18943ec46f788660cf463983950fca34140a38b491a6d10ce0138c73072a1ed41288d230fca1bdc21988ff0fd2341413d88dd19e910ce01386f707de1d7c05d841f067a1f3457992051b4e19946ce84332b5e17f48ab884314ea34ca37bc33d1ae21bdc65a8667167e367237bc2511a46009c20f8c730f6a1f943f488b5118e1bdc5fb91a48def1f342118eb3067a36c46b88c730fca094469187b50fd223743e68da71d721bdc63983950fca34140a389f1120a009c3f5939b04e2026c0d287a11a0e1cbc16d8c788def08aca0d8bd8867b1d1437b842318e61ed43f2879f11fe1fa413d88c727820cf23bcc779028e459445588ad22aa235451592488ef302ec20f931f040608ac48a474596a61bdc21180270eb231cc3da82511a461f9457982e31b4e3a3c6da92048def41344c488c10f3e009c20f87790eee1d8c1288d230eb231cc1ca87b50fca2bcc47f87e91a0e4e94682827b11ba06944af814719a61bdc6b88da70baa31e43c4874506d655c419f8dad01361b3c51d48c198e60e543f28b5319ee230470c92d7034a06ac6ce89f11a0a24140a381d70bfa4be43309513095e151c6f88d709c3331cc3da87e5246933de63982511a46492447d88bf201e369a4c4c2511a4631cc3da87e505b6262467b8b5311f60b8c6d34cf798e60cf413d879f11fd0cf6013841f0eb231cc3da82511a461f945798a13067a0cdc059836b1d1e32d4847498985b61d8c013875918e62bcc1f888c11312107c47f8c7904f6369c19e880501663a1263cc027083e31cc3da88ff274a09ec4af8a13066e35c41b58e94931323041288d230f9a009c63987b50fca2d4c7598da711fe261c0ec827b10e60dac4c44a9184a2348c1198c730f6a1f94a588c791ae226042ea90d91522362263ccc7304a2348c11994b1028e1ed43f285d11b12354c33886272a1d23063cf8b530cda38646d3479f804e1d6420f92051b4e32d497788c0804f31cc1288d231842) (ReplayFast.packedGroup 6 0x3f8c00086891f2a0484024400182323f7c7f185af046e00047ed80a31de604747ca811b024239e47e6803f01ae3f742bd800d01560db478040d7823639e401f81211f9a035c08c8fdf0b5e08dc07e81030bb23c044868caf106e258c185830f05d5040e0908fcd023639e408c8fdf0b5e08dc07385770afe149c7ec8fc7093a15bc39681030a2e225a081c30f068601bc174932f04be3ecc59982d70206085410c8f6702763cea16bc82d05ad04761fe8e79023a0122293c5770afe2dd424e8fd887fb083c08c8fdf0b5e08dc07e80e70a4e243c49985d90aee15ec2bf8fdd1fb246849ed41658c1a3f6206bc1191fbe16bc11b80fd1fca035c7e6811d1cf205947ee857b0bb2149c48741659fca035c7e6811d024201bc0b280d71f9a04847ca820f023a39e408c8fdf0b5e08dc07e80e70ed60ff47ec8527121e24cc2ec867d0aee155e32493da8a4f08dc28bc82d110105967ca808b02323f7c11b801910521ce206bc1190f0a3f7a000c0011de6028e08b80498a2e3f32000c237000220e441685171f9a047439c40019fc600040518fdd0946037c06b8e79023a046c7e68f9506920d0c7f28fc716ea1d1c2bb90c30092295c7d98f13027209a44b840d781463f7406b81191fbe16bc11b80fd02ca20a4419892f122617642bb91a12139059611b8880814704647ef85af046e149c487890d105a23dc41b80a31f9a045c08e87391de5028e11b81191fbe0d1c1a18fd71f8e155c77980a31fb20b5c0b28e788147297c54e86490c9e073c0518f6685af0b5c43f4557846e044c4458e788a4f08dc08c8fdf01fa17642bd8526800304647ef80010a4f3bcc08b806c800701a4487890b105a0064001807c8a2f0464285c7871fbd000608c8fdf1fc616bc11b80fd01ce022c0008f3b00d6086447a8849121624e42ec85770afe15ec7ec8fdd213a192433d861b256a3f82000c1191fbe039c07280df00023e549ce806d8f0e3f32006ce79007e01a47e6808b02323f7c2d7823701fa03942bd80ab0bb23c04185830f121632bc7e38b6300da4d8c7b384071fad000604581191fbe3f8c2d7823701ca142c46f801900d200040068e79023a3f3428b8fdd0af602ac2ab830b06260c3c3968fb325aa3f1a28bc0691cf20214854450b846e04647ef80fd1052242c2ec857f0af63f647ee90a90a5a54d473c423782323f7c07384ff046e3f8428a85091fb248cc7ed423782323f7c07382370a2e4ad47ec436f8f0a3f3211bc11903473f7c2858fda823f060479d4119824a046408f8fcd1de639e40d182d711a1068e2dd8fe5023e39e40918f9502323bcc0928fcd0b9a03f40d186f70a4e3f841b78f130d0254e411b46818c1a27ba26fc5131fb508de28f8fd88347048c7ca86f7105e21f441588371052217c08f8e7902463e5408c8ef3024a3f3407e80e503463c4c0ed84df151e08dc3798fb3061611647e3936304d23f5c1f7932723fe3d9a0d1c1251f9a0464779811f1cf216ec7f2882b106e1be434081a30ef220b403480fd0f7e3f1c76c8aa48f7f15dc2dd8fe501ce1d1c2b88e7526211a0655b804906160c3c7d982eb8d023f1a0d1c7792152128c41588371052224c2dd8fe5023e39e40918f9502323bcc0928fcd01c6178c2a08b750e5a3f1c1a186f3061e073c0e982eb1ece0fbc0d181c48df320ac41b811f1cf2046477981251f9a3f743df8fdb0df214a46348fd90afa4a74a11804906160c3c3658fb316263f1a37ccfdd0f7e1be47ed47bf8ef23f8441488e929ea1e5630c8fe28df33f743bc882f10fa20ac41b811f1cf2048c7ca81191de604947e682d70df21a0c5ab8379253a54e47ec46f99fc216ec7f2936903be1be43ee8ba10c522e9a3bcc7791fba1e547f1477981fa17340928fcd02323bcc0918f95023e39e42dd8fe50c4a1bdc1b78f1323361de23cac1231f2a16ec7f286f701fa17340928fcd02323bcc08f8e790c4a0dbc789882f10fa20a403480e3027e0d1c1a18fd71f8e1e5411b81cf03a63d9c09a936e8f2b04941b98fcc86df20bc43e882b106e20a40348de91bd6076c26f8a8f14ae08e411b86f31f660c2c335836f1f8e1a048a2813f1fb91de67ed88291fc61d16504817782ee3cea2ddcfe302463e5410781191de6047c73c85bd024a3f342dd8fd900d23a9c41692a28e73220473c45bbaa723f6c2dd81251f9a0d2408f8e7902323bcc01f808b01fa1ce416b89c88e73048c7ca86f7841e3f8a361cd4b1b1d18fe3d9898089af200c2f94315862a4eec44f44c384060b6c866445ba2ca22ac8aa8395083e284c38382db06d60fec81281a50456373a219c4250ef10fce3ac841f067e483405b8c7e859b1ac463b42519b421dfa126c24d263e107c6e78135012a287c126931f083e373c09a809509863c2a126c24d132e3892078c01d1a4a33142128cf2804f009c67882cd082e03c45a98c730f6a0fcc6ce87e30cd20944402920525fa1f6c9838d891ae236c46d689a5130217dc357894b1022300c661425184a2348c0788b5318e61ed46d383f31b3a10cc3128c9b1b1110ce2198d7104a2369c0788b5307e6367433487e318e61ed41668d23004e33c44c082e321b2108c22d81a52302362222dcbe5082e4fac56188248867094469180f116a6369c11983f31b3a19a463987b50baa33fc6c443f398e6094469180f116a6))) (q (ReplayFast.packedGroup 6 0xaa2031c0491fb200fc7f0804b0d06140c0318f3b2a762464041ca091fc5018e0258049007e4c447ec8fe10a060564341800102e240fc7ca8f6702e639e4022810700fa20ac41788e310fa506437d857703c101260248fdf00c63f6c01f8fe1212e39e428880491fbe425c73c81590b323bcc0318fdb110220bc48f803f1fc2012c34187950c5d01260318fdb007e3f8428480491cf2042c0418009121d020e01f8fe10a1202a42768ef280933f6c01f8fe10a121734025804903be06149484063807e3f840318e790a5a05cc79d85a701063f7c29b81de8107018c73c849b2121018e03195391fbd018e0318ef30096020c2bd8fdd0132171411b85cd00021e1c7e6835d01f61b148bb4083807e3f8429188811066244c07f804b0d0604642ec4063807e3f840ac85991fbe018c73c810b0a4602a4487882d2a96020c7d9915118d1018e03180010a5a021a054c1590b323f7c00082c5007e3f8402586830216148c05140438b263f742d584ff0a5a39e408580a3121e242c41688f501060d040d08c68807f0594168804b031a39e40218ef3007e03fc34182d71fbe1a747ca8fe3041e0c9c7ee85b5092615f40548f6706622d5c16581d311f10b2e22b8fdd02b2155432482cb044a3f5c22c91211f990cc607f887b03a720b48ce40a983a602a2193c6f30d0242a216bc68107fa1bca168c0431de61bcc0c68e7906160b447ef82d709fe14ac55b857f1fb10b5e16b8fdd21521bca16bc2d11fbe063473c85ab05ad0b461858001009605640c68e7900863bcc01f86f30d061a7434d85c10a5e3e547f1817f041e3bf497d81d31ece42a491f8135094a0d9a021c001009605640c68e7928c20b143af83311f66010c2538fdf0d3a163c71e8f951fc63f741968327020e083c2da80911f9a3f1c1a182d0894f012c0008159058a518437985cd0c6a18342534331809600040ac82c528c21d7c0c68e79066238f47f18fdf0b5e0b5a379c18d1cf23f6c3798fdf0b5a0b5e16b81648de70594025869d1f2a3f8c0c68e79020e3f6c283804500fa1d1441446818c6a012a16bc15900961a0c16b95952356342a305d0971cf1028e2bb8593014617622ddc0ff110220bc7f1887d10d9160644080ff24dd14f61a080fa8a4f39e4040888118d227ac8a88ef28007083c087890f1222000c416887d1102020caa58b571de60dc47d991511f99002626e8e79229220b4440807d01063bcc0048c6913d625ac5b9835d22d90b5e00085770afe07861628ef2834345b44f541779a2639e2025c14700963f7c0bb8fe105ae149c79d85370a7a39e4085858102b206846228b310456169c3178919123e44c441782111102552c7c681e08b4f186c7f1458180963f7c0bb84911fc114f616b80011a2514de00085150a463f6473c8063010d149e0bb8fe100963f7c293852302e639e2293c1771fc2012c7ef82d70a4e3f6c7f1868502b242a47ee8fe325d634ec81f94fc8a4f05dc7f0804b1fbe142416b852689db1e54440882f123e124431742d782ee3f840258fdf05ae3f6c29e8543099a06140b98f951e761a3c30e8d7b0e3e2eda16bd0a502b2007c0bb804b028e00046f582d71c4a2b7c266885b058a427440685450c1e007469681730c9a31546b38c9c85af056400f81771fc2012c7ef82d70a8a4c440c28f950d1e5544278889b09da43dc3d2853721861d5c41885a727de4544036453794821682276ce53213a34b46b4871b1ac50b5e0ac817700963f7c00084c70c1612f4959852d1de60b5c27f8e79110220cc489882f123e041400f84ed1fc237ac3b78fe30b5e1a1431985d90e36160465989a718c912463428fe282ef18f4248857702ed12460258fdf0c1a3f64248818d1cf20114aca882b11c6506425a8fdb092642a47ee44918a32063473c41778c1a3f640258fdf02ee3f6c1fec18d215239e47ee8519008a07e6aca8579092650520bbc60d1fb2012c7ef80010a0212440ac818d058a39e477980452b2a15fca0a404b80020ff40fc8fd9009648dc7ed8fe30a6e06344f781df0c4205da29bcfe31fb63f84281861903bd012e0fc8fd90a6e3f7424983fd000213fc31e8fe102b20b14779804b0afa12d447088e711d220cc4408e790a6205cc7ed8abd1e7514de1fe80010a6d07e61fe800103f214de2df85ee83f316ec29b8e7909fe0ff400087331fb618347f08fdd1fc6125430c83590a2e3e540fc8ef28cfb567431845bb87fa17a228bc5110967477444043fd8aee12cc0c483fd1f2912ce2bb8fe117ca145c7ec93110b7613fc25985311cf2011433e81711f2a3f8c34382a9105620bc471891f097712ec38d86328cfb39e40228fe11e7606841648fe31ece186c108885510ba238c4908681097512ce7f08be50a2e3f642dd84ff0aee3f6c248867d1e7618747f18a0911c2246425986818e3618c233ec1711f2a0d647f145bba47e3f6c28185278f2a077a28bc4c709a6335a1fec001031a183473c8fd9020e0ff428b8baf13dd145e08383fd008a01f441588e3283212d47ed848f247d0ff602284ff0a5e01f4a0b8fda879354e47ed436d8ed63f92175c34d14910b5e53682378f023f9208ec35d0b8e478a055c30b0155046e0be8f3a823316bc7f141038afe0f2207ec92f0cf9035e44c8f66814716ac7ee40498c3a05cc79d400d8f8e12da000c1191fbe) (q (ReplayFast.packedGroup 6 0x75c46491311f2a3d9ca7c81d51eb23cec1a0845708e64a547eb83ef043610d202cc03f00b2162c30b40598d0616fc7f08099007e3c4c73c80410002016403d8829105e23a4898892f123e53e479d80651fb2147443386331fb6488484e84a32a42192435f805726563d9c0318b910ee609147ca40658d063f8473c90930c92026401f8f130082000437685291fb63b6430c89790cf63f9410d92031fad016673c800100b21bb463489eb0a520e3c7ed8ef3014e04cc7b340598d063f8401f8f1300823f6428e807d105e247c3948632808f477403e4017802e016403280ab1cf2011c7e68c691c4e0c2c17e40478156005c08f830b008e13fc5b3849b239642d2023c0ab023e0c2c73c801700b2019401f8f13020604b47b3809502563cec00581291fbe041402380010b0222042bd882d1fba29fc1348fe31f8e16bc1578f95023a4a047f28fd70436320a055c01700b2019401f8f13020604ac79d812d1ece088c7ef80470002021c0bc84ff0a723e547f0868f0f021e1c7f28fcd08260d747ee80ab0711016604d80011f660164185831106264d9c7e640599fbe00fc7898047002e0b2402c810302563cec000808702f214e47ca8fe10d1e1bdc77e42c985920b7408fce79007e3c4c081812b1e7604b47b380171fbe026c4c284ff16ce148c24d8fe109f242d4995817d0f9e472c7728439083e0812081cfdf007e3c4c02381031fc2047c11482d11cf2213444042fd861e46347e342dd8616026c00082c926ce0c42168c01700023a7c16842d7a1e24272168cfdf02063f8408f8229007e3c4c0238fdb029e21444908fe30c321a1431742298a1208a47ed411f9fbe041401f8f13008e3f742bd942e82073f7c082803f1e26011c0818e79023e3f748d69354823f040c73c80171fbe041401f8f13008e026c1658fdb109a2ce2081cfdf020a00fc78981931f2a060479d8103008e470a081cfdf0d123f8a00bcfdf007e3c4c0238fd914ce2a7473c8839109e005c28a8fe10206053a00bcfdf1fb200fc00b8f12820700fc789812b023d005e54e8839109e04149a5801702050b2e29590a8859339e47d98fcd195e3022162c58b00560f3c7ca42af807e3c4c0ed86890b750876045803f1e2600040958219227249041a0885503aa20dc52b8f94842300fc7898f6703ae39e407f80011fb2299c1818fdf1fc216fc104c69d0bdd078679d95392989068601f8f130256076c0238853297d06162bb85470b16163c0c28fd91de620e441d88370116040489d887d03c23d9c7e781a083c300fc78986250b9a04b437d82af19c6084408f41d3a97e3cea0d0cfdb00de00fc78980011fc63b64107804b108249041a08f3b04462dc2015c5bf000200ac73c853b0bd900ae0158fdb0b7e00fc789800100f2041c0d08829105e21f40e981cf03b63bcc05f85991dd200944f7856f1fc6282479d8223252a4cac5b882f7082e111a0e9c5bf000217bc34186f704710686083803f1e2601042df800100fa13fc2f6402b9fb608ac01f8f131ece04b40e88209005639e40208107034221ec43c882d10c201f40d9817713dd06861158fdb005639e4083803f1e2601047b3820903a218942df85cd0a8e000411c86830bd613fc29a807d11323f644148ce311d23b6492c402b9ece16fc01f80010a7617ac7f181331de6014c01580be830b00fc78985770b1e295c779416586ba0da47e681651fad05de324909282e33f3c7ed4165821a4782065c12b08fd029e2dc85bf0d06026401f8f130002026c02381651f2a1a7410e81d51fc20d0430c81770196086c10c8fd71e760d84530813b1f8e3f341878171014e073c0e283ef02f239e428880051052224c474925122fd05c67f0803f10724524433817082ef3f8401f84ab02e33a647ec4165811616e4037803f1e260004107810103b6448c11c834110f62dc489d82231e7618849204133807e3c4c023808b0b7201bc341812d042a075c0988fe10d3a3e5408086fb1dfa448c43c830b068221840d991ff0c920fbc16e83391cb63f1a098c03f1e2604b42dc8619126219248498fd901d3219c7cc934a80c7197427e87a50e01015679d812b0a41012e30c8621023e3f82024c01f00021e1c3c08fcd02623f92022d59523563bc201fc04b007e015479d804502e23aaa022c0631fb601247ec803f02b21704074860f0f4a1eb47fb835f1cf213fc022852681d3018c7ed85c101d242d40318fdb009200fc57340e99056238c0318fdb00923f6401f81590096000427f85310bc239e416287df008a3bcc074848f094613c47ee857d218212da074c0631fb6007c01f804b0fbe14c402a8f3b026601247ec80e90f5a1e9c3d586fd1f6627ac36f8d5b0d9e2f52074c0631fb614c473c800102b2012c2f082c51de603fc034882f10fa20b441480551e761a0c0b88f950df63d9c81f86c106823f8c074813f0cb23f72074c0551e76012c360834102b24a5481f8001007e018c7ed81711f2a14c473c85e1058a3bcc07f808b00d23f8c352865b041e1fb42a0914d05fa16f420587f51fc901560248fd9007e3f84000805509fe14740bb40559fc601547b3803f1fc2012c341861b01d22d8202ac049007e015498882c880ab3f8c01f8fe10c36018c7ed80491fb2012c34180011f2a1a8c02a8e79015220bc48f862e80ab0154a8e40a9808a) (ReplayFast.packedGroup 6 0x19c43b6855a818f02a47f0853503c2077a055c0a91fc23f8c0018fdd007e3c4c096864f1132219473c88632276060479d8521079102a60438fe3041e00fc78986870c16028e02082a922b638c2043c03f1e26073c0ed85991de501b601f822b033901ae0e780a3256501962be8e96805701a428e8107221a02a200bc12d1ecd002e01f8f1303b6005a002c101020e2c6c7794003807e3c4c00580651f2a000c77981db002e466c0018ef300ca3e5401f8f1303b6005c0028fd9009e002c0158577030a39e44f78580800701947ca8fe3041e01ac2c78fdf0156073c035858f1fbe01947ca8fe30d1216bc0438fdb021e15dc005806d2152176429980031cf102ae0328f95021e3f8c05586890471021e035858f1fbe00147ec85010b5a01947ca810f0aee3f8c055820f0d1208e42ec81cf121e000c8a480871cf101ae0328f95000a3f6401f8f13000201ac7ef810f018e03dc2d48fe30156083c3448239039e074472980bf1ece39e40109595038e20a432480fc818f01947ca806b1fbe043c0008fe3041e1a240558239039e02fc012856d000a00fc97c40ab800a3f64005887b105a565473c80ab02da3f6a055c0051fb221ec41695951cf245247f18087809611ea036c0051fb213fc28090a91fb501ae0328f950016466c0154065801600040328ef300d616fc2c7820880d700147ec800b013200047ef806b1cf201a408595951052217c03d80871fb61714251817d1e7601b407d81d5040e08847f18f67272a3f5c2d78b6306aa0d342178fe50e8e06d4053c6490ae901b60058fdf00d6021c7ed85c502fa3cec0028fd91cf2565441680f51fbe39e408580690002029c7eb821700da04645378ffb1f8d01b60368fde814f3f7c1b48236810f002c08d800b00f600147ec806b1cf256544149131010714847f1407b807e3c4c095811a80d7064c0054065800a002c0c9806509fe42a44f74065807e002c0028f1300ca3d9c0eb81931cf23f6402785810aee0842032c08b001600fc789817d1e7604ac7f1821900ca2a241a0806b1fb63b64310913901fe064c73c406ba336002a032c00b02fa3cec7f18219007e3c4c095806b011600147ec804f00023f7c00b8105039e01942d78fdb0b8a42a40ea84ff0a660d04886852680cb14042d680598a42188442e88f324b10016005803f1e26016477982cb1fb601947ef8017020a076c7ca81931cf22d9c002882902fa020c79d406580160b2c2df853505890166005863d00be00042c980bf271e002c378807300b23f7c2df869b0bd501660008593271e017c05f849d0de200fc78980591cf201040e7800b05963f6c04c850d021601f44159117029e04a4a2f803a80b3017c000800b0a72021a005c03f014e3bcc032800b1fb2164c16b400b8156073c03284a30b8a01640058f671fc6085401f8f13025a029c7798fe12696212c898885f29f206cc79d86490ada163c7ef831900f502ae0538ef301920162032c0a71de601640298fe31fc200fc78980011fb6186403280bf0aee163c2c98fdf1fb211ecacb94ee80cb3f8c7f08fdb0c323b6401f8f1300163d9c09680a71de6073c0748fd90b263a647ef8685126219244df8b730e0632dc6be40599fc6002c7b380a71de63f842a380011cf2016408181091fbe3f342df858f00ca0e3c7ed85110156073cacc8130815718642cc8d5b1fb219f4433407b82f23e52005c00b1fc5003e6958a42801702ac7ef80a71de63f842a3803f1e261a1408180c7022207bc7ca820f0196043c11c887b22762474a7c8f3b044604ec0058fd90b2608a403d8099000203ec067856e8017043c342820f047221ec48e884f10ee02642a3803f1e26000428a934b0016003c03d853d003104460538ef30a8e02ac7ef8103019300fca288e52818f029c779854701563f7c0818fe10d0a16bc01f8f13039e394c2bb85931fb2013c28a80c70bb2243c472891d0975031e0558fdf1fc2029c77981cf0a8e040c72985931fb2145401f8f13009e15dc40e86850b5e069406480c7021e04447ca8fcd02f20c7c8a88f3b1f8e3ecc30d82630e9217e46d941039cf2042c02c40ab815600fc87840cf8e5a0d04029949700760c2c178825f170e3f1c17488d702c9032e343848f093a128c7ec8fdb0a06186406740ab814e3bcc7f1858f0b7e3f84a7693dd213a15b40f78fd91fb6123c7ca850306b1029e0538f9501563f8a053c5470196029c7f140cb8196128c84880cb01ae3f642e28fe1007e3c4c7ef80170afe075c7b381791e763f8c08285af0c36087206bc0011d3d032e01f80cb1d32185a065cfdb1fc200fc7898fdf02f23cec7f186850b5a086406540ab8a8e029c01f8f131fc2040410781db0d0e005c11c8e9910f63f648a4886702e1029e73c80ff00b1019601f858f05ad01667f08fdd007e3c4c73c804100b23f7c29186850b5e01f4414882f106623a448f89130bb215dc03d80651fb2219c16b8fda80f71a147ee85c51fb6186431740659fc201647ef86851cf2148c2d7803f1e26010403e8833122617642bb90f127b5012673c8fe11fbe148c01f8f13008201f4414913129f23cec031892f0d0a16bc0248fdb0c3219e2031c03f1e26087c11180d71f2901667f08e79000216fc02c85ef0b7e00fc7898041000215dc2c7858b0b1a3bcc7ec851d00fa160441481cf03b6))))) (q (q (q (ReplayFast.packedGroup 6 0x18740c98fe08017002479d80031fba3f6c00594f5000a3e540c9850f1fc1002e01f8f13025623bc858808280133cec7ed80031fba00fc7898e790082002c00c800929e9006626f8e788017531479d400991de23cc858883303d64902002c03f1e2600047f1820f000a3f7c005810f0d123bcc0158fd9003215dc95981cf047221ec89d80091fb6016402a40099fc600147ef8689021e002c779802b1fb2000400c85772566073c02f80c10012024c1158003007e3c4c24d84db25d609c40178f3b2386010458d402f839a04ec33f827f1e163b5200cc00500163bcc004801900d22c6a00ccfe3000a3f7c344810f00063f742da820f012200fc789802f15f600648a68841224621dc89d914f039e07440ee823b1ece010c7ed805916ce3cec03c9406808700140058ef300563f64000805f017a3f7c0018fe3007e3c4c6f48deb0936013c79d94f900863f847f292b50f0a03dc7e6908f251a203c19682b0809f0004002800b1de600ac7ec805f017a0c2c049813b207e4a5401d884707de101c12f917f1f8d00be0158fd9001200bc79d805300b238b47f28349009e3f3202cc0051fbe3f6c02c8b670a12032202cc0031fba12544169149000a3f7c087803f1e2603bc03c8f3d1cf1014e002800b1de600ac7ec805f01263f8c7ef8689021e083c001803f1e26000443d82390476073c0e88373017a3d9c7e6831f065604ec81f816927de196a017c341000a3f8c7ef8689021e083c000802f1f9a013c7f28043227621ec7c84043807e3c4c095802b1fb200240218fe2809f0d04002800b1de600ac7ec805f00020d541a78fd71f8e4dcc18f859d08ca0e2a021c5211c5a3f6a017c0050a1500ae004800500163bcc7f18fdf0d12000c7ee8045163500267f180051fbe1a2408780031fba16d401f8f1309fe00247ec804f092615e434f400980123f6c27f800500163bcc7f18fdf0d12083c0018fdd012200fc78980010a5a39e403480a3008600aa004c4ff000a002c7798fe31fbe1a24087820f00063f740008495005e3f640048fe10c3203bc477914910fa243c035923a805f000c7ee84951fc600147ef8689021e16d42bc80450bb239e44878079229203ba004c4ff000a002c7798fe31fbe1a24087820f000214e4004887b121e01ac11c402b839e4aca002cfe3041e000c7ee803f1e26021c7ec804f005e00ac00284ff0a7614bc73c8fdb020e01f441685b28097166c0bf9302800b00fc78980871fb2013c7f180031fba00147b3812d03a2193c02c814e800b00ac0438fd91fc6083c0018fdd007e3c4c002868300ce3bcc0258107021a39e47e68053144238f4196806280970014015804b1e76060403240678afa019a032c683005e00fc78980871fb2013c0018fdd1fc616d410780911cf201a4176914d039e20b481f807d0cb627bc301923e809700ac002869b0d0600bc01f8f13010e3f6402780031fba3f8c2da820f0122000409591c300ca44e40e78ef30c423f6c91f8037004a12941b380bf25fa02f2002c02b005e000c7ee80871fb2124c01f8f13009e3f8c2da820f012200042f485f10aee17047ed806f000a453489d88e5096a27bc0c0804b03a5018e0fb881c80573f840438fd900063f7401f8f131fc6018c7b3802b00da02a428d81de8057000c7ee8091010e3f647f185b5041e00bc0158e79092613fc29883591fb502ae2e091d68153088c001861926563f6c2e0923f09f61294999865b0425018e09681d10c9e4d2c02ccf1910c900be7f1800100b200bc73c806300f2556c7ed407980963f8a031c5310a763f6c30c8fe0805f03341a0803f1e26021c7ec804f00063f747f185b500f202ac27f807d1052031c7ed929b14123cec05480631f9a007c0178b72818f13fc01f8f13000214bc2e08fe129f2007c79d806301f502ae0438fd90a3e021c01f8fd91fc602ac7ed927d247d02ae01f8f13009e033403e88290682000c7ee85b500024a6c50486e51e76018c1b685c304a2335a031c0031fba088ca7e806280b303340438fd900b239e4055851f03bd02ae01f8f13010e3f6402780031fba3f8c2da84ff00fa20a441788e9123e49647ed852f1fc21a1c317405980063f740438fd909263f8c02c84ff0a6214ec7ed83591fc1016602c8f3b01523f341a080871fb200fc78980ab025a3d9c04a822312fa3f6c0ef8503019102ae02c8f3b01523f348518fb301aa03340438fd91fc6083c0018fdd007e3c4c00080ab1f8e0d341a782631fae3f9440c9203080621f404a80930d06559411c40ab80b23cec0548fcd0682021c7ec8fe3007e3c4c04b80ab1fca0d547eb822712fa3f6c06380e9019306047f040c7807e3c4c0e781db2b423bca055c0031fba3f8c2da803f1e2600bc20182230d063d9c0e88c40815300041a3834306923f5c7e38fe5012e480a02cc0871fb200fc7898fe3297e01e473c81a11de627cc01f8f130256000c7ee85b509fe14c402c8fda80f342c4417913b10f603341a0803f1e26021c7ec804f1fc6083c000807900fa2a9c4f784ff0b8217c434180a90475021e04390971cf2144c1e440a988ae0dc493d8fcc810f021c0548fe101563d9c04a80c7044603240c08e788193000c7ee8fe30b6a083c01f8f13000201a4020810700fa20a441788e911be04fc43e8341047203ec2e185c11fca3f6c24a94f52a6e) (q (ReplayFast.packedGroup 6 0x13e3128ba716f21ef402783ed171e0fbc21294cb19ae0ee422e82a10d721d540af822b019a018c77b9456809f2da45d380cf1ab609ec0278b8522c2434c5cd87b111fe26943358b9f001a2e82027cba7003a201c0278cd681ab151c51a40cf832e55e474e40cd8c8636f400e86d70db211245d28bf52051032e68183791801031e20c840a81830e8c5cb40bf98ae32e205ec6b1278d02ae05f8c6501724efc05e8c6701721f2c0658803018e02ac06040c796de031c05e8c670172286c3ae9441155e0a4473340cb8196007463540cb819630ec05e8c6701721d640668b11019e020c3f2958705b6035463587b10fd2231c83280571851035605e956d18cd033e05e8c6713ea02e2066c0cd18ca01ac622872b16dd0336066871d1889033605c80cb1436133a065cb6f017a319c395871f188a411463240c9849a1d8205ec71516dd02e65b780bd18d61cac05c40c78e3e319205ec0bd0e22319a05ec0bd0183319405fc71f16dd02f600e87552b0e36f43218e45117101163b887cb000a011205cd0a5188902ae35b93010eba1b0c87f8e8b0db502a63da85dc81471ed44c340879dca4982041c083010e429467540878e522e22041cb890e563342040ccad168100362928f5b100a28b404081ed0cba197c3d28c33001902065168139102e2014040808309d61e9447e40839eb620149a080830f4a196c32e80870d423fc4544844d0ffe34ac2404087831228b2041ca2d031205ba040ca2d100a28a491487d280fb183c30b87ad0bfe104444d405380a6179c354407b9ace32e202cc05917d901e620d87da80df17dc649406d899a190a035c4cd10b501a640393fe80cf1ecc4b4406585ca2222031d3790db9017e1ce8dc680bb1aec3704059850a32fa02ac2ef0171014e12d824719da0b1c07d404f8eaa4ba2022cced0089012e7d580bd23ca0342024c4d30c85011e1528000808b1adc3aa8da326c61b72021cec31551010620f80bb0986284a01fcc6d179900be3ac8c1c80571ed407640299d4600a46a38b6480530e1c63a8297173a55440cb8fb707da379c017802b005100be98e91530fd241e447f801911ba229445a82db197a4d6c734831b075e0e7421181db081610644d6402b80561c7c0178c6f161500be3348c5f178d00ae3908c6f16a100a672f8c5f1d6d007e5e78d1d1b52306c675837518d50036006824080332e6438f8d20802f0d2c22887fc801b4cd41b48eb2801338242fe800880170b043e593c88013426c51c824b1d5d00164038f5280073fd4375905280033f8c0008fd9001200342948fdf00063f7400b857b1de6017c2bb80051f2a11dc7b3800b1cf2042c00c864f0091005e0058e79001a13fc01f8f13008200240008fd90a523f7c085807d1066244c0018fdd0b5600647f084910bb1000600684ff007e3c4c0058e79008200240028f9500063f7424981f91fbe170416a8fb3000220ac44080810a4e3bcc63481fb08e20e3c8fa8aac800300fc789800b1cf2000c7ee8493001a010427f82d51f6600147ca800111c6445c25a85770afa3bcc93981cf03de005c9a54019801a13fc01f8f13001639e40208009000a3e540018fdd01220004297852b1fbe3f640859595008a15e400f8493284a20a436788df1f66221c52f87870f021cb438f8fcd1fca2d742e480511fc63f5c33a82ea801b00340158fdf005200647ec800b1cf200147ca80010a3a46dc7f0400d80563f7c0048029216a009401f8f13001639e40028f950002003479e888102123bcc7e6804b08e20f849ac400d80063f7401780191fb2124c01f8f13001639e4020882b11c60032017c02b1fbe002400080aa8057000c7ee80191fb2124c0058e79021614642bc87c7284900a600c8fd9001639e400480031fba17047ef8fe30a32565402281df105219c47734019801639e400480051f2a126ca9c90b528fe3f7c07c85a91fca3f8c0148fe10a461a1400c8785049645d47e640298012126c85a947f220e00147ca807b02fa00247f195391fbe3f942d486e51e7600ac014836e8057002c73c810b1fca000c7ee80911f8e26dc1a79321126e5452014cfe31e7608640058e7902163f9407b80f900d200147ca80031fba024401f8f13005620a4416913110be23b471c8fd7076211bc014845507fe3d9a015cfe31e7608640058e79021600fc789804100d200147ca8f3d00563f5c1aa85d32396001c18588851de500ae07c925a8017002406b800b007e185a005c00503263e52004c0051f2a00240bc80051f2a00247ed8e79001614440be8fe0801700fc7898041005600bc0e7800b00063f747ed849500de00147ca8091096653d41a28ef311e6445c0f788331ece020479e812d0212204c0a68fcd04fa11c47d9805d144100ae0d180051f2a3f7c0048043021600aa021c0031fba002c7ed94f511e620cc0028f95001200fc7898f3d005500be00580091fb600147ca80031fba00fc789802f1fbe05e473c8b670082042c023402f801600147ca800900063f747ed8495007e3c4c00081791cf205f40208fe10a2e144477994f5068a166447788e31fb2247ca7785770c6249cc6ad400b9fb6002c3ca8fe0805705e473c4019800a3e540018fdd007e3c4c020810b008a01f47ec8833122617642bb857b022a3bca005c0051f2a05f4004cfdb000a3e5479d80090016) (ReplayFast.packedGroup 6 0x1f84081898710e62a04089c00d15c1040e3da8a2480a300c44de81dd14d602340458ac90cd201440f38a8115c20226115852480a300c44de8669011a024443590d903c100c60188103113a436408b8ac922aa07e452884190112281c02881dd14d6044c3338aa1100a1e4c51e8aea82271f8c046809102261e3c32b4117801a0142081c0310112281c0ee92f714d50226028800d006204ac550811700a20224048808b1592040c3338929120a254409e8af712120bdc0c08aeb025a02dc2c384b1151618d4265413d8062073c0a0805125b22c14575412d82064364018812b1542199c3f1808b011e37044c0412b80620934575871f13d1045e0188a51006201440fc88c51256040c0068ac882070144018808d01222ad42fb8657100a199c8468aa080a300c45128ae100a22b2433287e30f6a420c0469181156901460188051147e040c7028a50820707740188a6b144a1ed40818a0715c2023404787e5120207ac80d88bf22aa051c13d88d519a604b45504103806228940188ae102062b2433287e303ba29ac3da81138116023c9984103806202340478a250206294480d828313d1040e01880511c0a28fa028c031144a00c4570808900a2281c0818a51022619ac3328aa1159202ec54295af037e05740aa8188822700c43da8091011e044c57b87e11ea22bac12692e11541044e018810314a2242457589f50e160fe2081c03103ba29ac3da808d0fca10cc212953115424554096405180620774535808b011e07b40fd88b080630774404803100a2200c26b8113157226d408141138062135c40181130cca040a089ca950cce040e0f193b280a300c40df810303622f5c20c80890f8a200c3f8873f0bfa074c727403182060224046808f0f8a200c09e9347006243f49808f79070a045c7ba81131dee0e9c0288f57025647ec153412b90b20234047873b10d21cc47b98f6d0d12296c1bc89fc8227114c08941178e8e0a7a089c08901f60ec4046808f10b23dbc52e8113022e0f0c1e08350806304f440187c5020600c414f8747260100c6095813d0286200c3e287f103ea07c40ab8030825704f40a193470f8a0224045808f21fa4c047bc82250e7611547108eb5037a3bec1dd92c90256455c574877e82874d1c40181f703e61fc42ca89af0e764c0209ed0fd027a0894a32934c827b4c04048808d011e3dc408190fd219e09d44e08f6b19960fe440187c5011a024444a86eb1f01040e048808b011e07bc09e8145041e3bfc50690fd26023de498c8103006a050c5ac8308841f4d1c09e81ef041e21643e28ecb21fa040c76e420f828a04f44b29300828b135c0a241578116023c1f48efa828b04f40f781450f8a4d1c6408edd05ee055c202885882af0ab44848b2f22ba1c120a2c1ef011602440478eff141a101c87e413d83de107c044808d0116023c10781bf028a04f450682011dbe0bcc17784d7102a2a1c0ab8567215d083e76581ef083e17f4045808f0f8a200c6dd87db1446376c09587fd06964b241dd8efa83df07bc500880303de02ec20f808d0122023c84587db065232047b8420995ca0bdc1d2840f089e003a0f7c80303de07cc05d841f005a01cc3f883290412083c378861525f217fc2b9420f8bd202440478fa12016078c3468a950ba629e2104c63b0652082430b90f128d10826048808f1f4240340f1868b21e22a543338ab8840f11d430841fb91424bca0f0c1e10cad077640b81dc83f3240451241e18bee2ad20eec1e103ba504c564809103f2418455a41f983ba0784a098807159219940f18a25125a231c48092e914a107b6a3889e883d72bbc48041dd811a022c0f09413144a0774528890111862314450890510e607ac4de866d03d2078c0a392f903da42e450341ed895e0244045808f14fa2bac6f084d3154107ae51281dd14a2240446189051142022c04781eb15d629f45038a3125b62a820f5c41d100e10c43f88aa10cd6078a0eec807082a16dc0ee8a391379077633681dc83c3504c57041dd83c61fc2085c7a90c0217f42ff81811cd6042c01d41d7834a43920eac41f07e62f7c27241d399ce19fa0e6c1e5124619520dacf031ab506ce21e843e82bf057c055407b80f602aa0d1cb3d1a1208cc6b441a181762f9ca18419d9a3630da0c9d195067d060601c87590d8e0bd40c04189807619fcabf4185a79e0a6a0c0c74d12b21d420bfc7e91a0a22d41ca83af171a0a0c5f7403d847e00f20bec7b712b905e60238bb882e3119c1bf416f8c4e1a5a0b6c56f0cb505a61bb8bb082cb0d947a1848480972f945a484d30eb6056c988804a82bf4594041414da1d245141158625040a185c09fc09b164904ee38d8026827319046fa41338fca261a098ce3f0c2104b6335898082574d1c2b741299b7a047e8699270823b1ed415588ff0fd20dac13d88c727820cda08dd3bf19ad046635c9576822b1fac767939a822339bca20410f9e523b8a086c4cd1da5042e20f84f48213199c8d4410789a23a92082c0ad163d040e1128eee81ff1b2c5e940fda94a36da077c7ef076d03b67ad816881d319ac4c340d78d7a2c72067d40f009d03361c3901680c753ac16d905a809f013c00e8ba6809f2e9c027827b182d013e5b48ba700ae2de49679211115622b445b88d5032e2e9c02b804f170a36f435c875500c63a744fa918d1b45))) (q (ReplayFast.packedGroup 6 0x4a9c38681c483cf201c00e87f707aa356c19187410fe1071614c81c483c7131c2d041798876201c20a81790ff605b43e88dd5003905b66de816d100e105421d92e90db20f7a0b6d3bf08da201c6de81e303ce17f495b816d193228020f3cadf277e011472041e38bfa422436c94528007000c37486e71fd503b692380ec83c3134c65441dd8fc649920e9c7b5059906d614188fe8303131402e406180c251e2089c5ff0959040e0c0844b02064b54089419985223b420c0c771073a112c1eb8d1082f718f43074031806244920b4c0311081051633585d5028904be334915521b206ac69a92d680c719ac2ea8f3912da3c843b188a104f6018a08fc66b12d2047c790412994aa3b343084107850605a200dd40f020e006c0978129030206640ee417582ea05ec10241999b7a1d7420b8b2105260a443dc405fa72e017a0c0c1e10332503c0ee8dbd04f606d402b81d3116a25ec39487d503022efa0e9d2cf166d06d64cc82648333503c0ee801d2b560432094c1070036078466b81290e3606646728c1918de165c0da4199882e139c00e412999ae078438d8199003a27d409441999b1a33942418d750c5253940a394770ba235720c0c629176904be9df8807003a1c6c38889571b2904a63888d948037503c6a0810700361d645e3871f1b321c3c0e940418082209c669401ba81e350408381e103ce00c46cf94b3158a2b2c18587430d96266401381290fd2260416688b505b606044a58ce91466105ca398cb107264b3c38a8d6713620134131828f025e125c00d4181959604a4a59875d072a23fc682827b028e184a094c75d0252107c902824d28a904a60869446820f503c3a1812903c6041c5658d411a2e07ac0f6806b03de06040cc844f089a177c31e8e3a83db07b40c0c181004d05860b0905a83db345c60a8acb0e8641143b8877b0efa52cc0f781ed100a108c227935b0bbe2fc465d41efa96630546c981b102562d1a0f6c7cb1d6507aea078028820f04a4a07810703bb1ca40274107870e00a402b801d1b7a190c08388cb07da132419c89bf03b9078ea0781e103c600a40f58dbd03d630546748d1706f238ac18a80711b3d07ae13d806d182a33a468b916106f222c418a88a11b3e416c16d8bc71b46074a0f1d40f03c235045fc8cf9199e0de40f1827b185a015c64841e3a81e305c6a0412983c2503c0f18d4119ae04a466781eb1dea23fc0248b2a83d7335c047c807083a023c3f8412983c2335ca078d410026201c3a1843b082a3bb4648812912d21fc43ad87551b7a2cac0f781b083c7078c0f681ea83df1054763877504a62d74ab5829483db00743948711008a2f0a0f5ceed178e30541bb8acb1962060469c8027008a33b48228d9f1ac23c3c0528ce9168e35340d841e383c6079e5e3871f1b31078e38d801d0e2236543e588070ee21124abe87fb09e610ec4e041e1a81e318c3948b6c825708cc09541dd83ba3b6c80c41dd8f021e0a0e3c47d050e36ba0c1c1c70306055a0e9c715004d061e3aa920483031c545e341659ade361c6cc94d3125603a20abc80702ca01e40b280370f96201c3d2818102ae201c1c08d268303567c3ff417983a605960b2801d100e356c0d3829682cb1f2c3e280270e2a1c4c067870b15be2f520abc489030e249a01bc18102ae201c3e587cd02ca121c24281210f8a1e9c3d293bf0fe20e248e591b106ae0d74569824b0eb61d540b68d5b02f200dc0e2865c82f3009c27e8b7282db44140b64157900e121c12c87cd0f961f144038165000205e405f87ff090e12140908157048634ac00e40bf804e3be405f867103c105e63e281e303d62ddc3e68b83100e121c24287cb02ca074c5b2822b02f207740008ef903da4b9c5ea81212402079c6b580c31e1907b63e28b770f9a2e0c1c985f70fc61e8c45588b510360f143588bd517b61d543a741eb8f961f343e2880702ca00040f184870456074c0bc81dd054a30bc5f6828303d60a5c7df41eb8f8a078c3e68807090e12143e581d317da04849008c9d03ce2c8c06180a51e19079e40390890eaa472c5a68f9c83c71ca43e6871b0f961f1440384870456074c0bc81e316fa02ac40384870f961f340e9822b0f8a05e438d81e317922efc3f187b1240236f45d5827b2559078e23c89a1178248045d541dd8f8a1f2c01381dd179611e45e141dd8f961f14394802682f305940ee8179004e2eec6058c59194a1c6c1418d83242201b431541798fc607843d8871b02f21c5c5db8b6b16f61994094896883c3329c0238bbc82f305e465141dd9aee327c0238bb483a74efc0c0c7c50f9655420aec7a32ae1055e8ed89a882ab00346d2414591fe15644af82d30f1104ce09989070f41050e0d88f09060e039497840c78722031a09ec90513e104b6211861f08b251ec3c4412bab464e8208bcc55163202945f04113a8e61fb41a941038d6e0ae427740918fc22512018c0310e361ca44ed872700da033a047c7550039023652a8d108063503c018408b8f661fa2028c66f130100c601889bd00a2022c3368112811701440ee8a6b006226f4046808b011e024450392f3114621cc08b409182062bdc0288091011604ac438886b120a45540fc8a510cc6003455087a115c104ae02881dd14d600c44de808d0116045e0f48a81028e28b4570410380a207745358031137a) (q (ReplayFast.packedGroup 6 0x1ea43d285d102b6208c09380e1056e0e7c78381e301a65184885920701ca41b401492a9060903865f28153113603845a74127803218f426394910096049c3f586512aa1049e31e8be5098e208ca488ebb1f5500660938019098e18f427b401980ae131c31e8be510461d7c7d5809b2922174430787ad162a012c0a385e105463bb400c412780ae131c31e8be510461d7c7d580b50136529471485d10c1e1eb458a949100961ea43d28147056e3c1ca92859f0bb6178409385050033006c3f191531cbe05b44b489870032434c439903502bd049e1f281b307b1031e1ce81b101761f3470280c680731e643f0847d1846349468083aa806700e4019812680972c5c0254121857e1d5436181208037503c00d41998e26004a00dc1990e4e006a104c70f00250106020845a823b4d6c2118d3d023907ee6b38ebf2b0907de2e98012826304c40144199978e1cac00d41298c7204a2098ce29006a008c5f28b1505e606244e7813080cb105c6fa840f0722069403283a8811b066404641f58e56004a0f9c72700da004a0f5c7270025036e363803505fe0e8c04980db2435077e363803500462e1c4e98420838b00745e881c50fd6255a0e2c3b1003a3a845e8413baa1a070c3718aaa825f105c1ce87cd1e2251ca06cc12f0eaa1cb44e3813b179e07ac6b587e701b206461c38c7507da3c1209dcb770f6a0714a318190825f004c3aa8ea1023904b63f081090cce241c0514121aa46563208ec7130e4e009a08dc70b0275033e9cf8b828197048412e4041828e0102063c1571525004ea078012809f05647404013809e1ca46258cd7025e34bc08d8b35019e340c3da8013018e107c3ae80cb12da261c48289511042250c0ef8cd9209223fc08e814704f6351490287cd1a922ea40fc812d0c4a43c46aa8d2f1a82303c0848a33095e263401341df8f6a046c59a8013019625b44a880c70eba107c0978d2f121235540ef8c0f1466009c35b81f5146a12bca9341df82364b7c59a40cb825e34bc3358d49018e1d7408d8c111669031e06780cb1802077c08d8b35019e340c3da801303e61fa447f935b20f222d466c842305b6031c1d441f3825e34bc335866703f5077e141804e825f046c59a819f19ad046e0fb87b50026335c104811b1aaa07cc6a4800d1a82077c2fb812f1301046e10480cf1a061ed4009894511aa083408d8d48841b07dc1ca80130e5a335c0e782091a0a051c5a48d2f0f6a0034a55879f1a8107de3da8cd903ee32541068c01082e2d0c22587cd28e6355416d820f004e1ff416688050cda3522107ccd919ae07dc64a820d1802105ca3982f3073a2a34046420d83ee32543da80cf1a06004c0958b451a9107de3da80cf1a06004c0fb8c010256352410687ef041e09ec95686691b09083e06780130f6a340c0958d490c72335c4fd8e4d1a5e12bc4c78f21001a303a106c0cf00261ed468181f7180204ac6a480cb0c72335c0e7820d04f627ec697866f014a423c4e8842305b600344d18ec9081d08360678d030026335c3da812b1a920f443c98d2e83ef335c20b875d03e607d69028d4883e7033c68187b50026568c46a811b948a013a083c2db0599033e66b81f70d7208340fa8cd91896033c7818aa8819f07d466c811b180207cc59a8c4b1a5e033c74491f7020d07de62581f519b2046c60081f71aa908360f98209166907d60f98b3503ea0826334866d03f735040068d4883eb046c6008c4b00264c1445081fb03ea32520fdc11b1802312c80182db18a2033a0fccf031e4107ce0f98cd683bb1ed497390d303b907ce0fc8cd9102e352462587b5002607ec6aa8eed192a0e4c08f8d2f1fde350433281dd1a0a434c0f941fb83f2336440b872d128e06c20fcc8171896033c08d8d4918021f5c0da8d550cca19ac6a092ef1a5d07de3eb804e83eb00ac02741f3960e4b3a0f8d0a92b0107be04b809924d9024e1d18e48801f106404980b3016e08240dd81b7001d07b60559249010507ae3aa8e3280d30e4c0b04037806e01a20eac7a30f4e07520f3c0371909075697187f725a507165c18bdb023e2eca0c8c3ed18ea279a030c715170500de21d91db082a0954ac5941300c2201ca5687a70f962b5401387c901f63ab46b68037032a064474685430e2a033a0d3ce9b2025000e001880712ad05e63f185e482db2c648248b26811f051c8244003800655443e294ad07ce023c6c889a904aa34aa047c9c508d6502a001c8070006380c4e28467034d000e12c808f0bd21ae43aa8061004e2ea479086db041a441c701800281c7009c5d485e90005023e70193bf13f253ac7c18c4d00e101860b693bf02da038c59d817902da038c218808f16920184304804a83071f8ca5a417981c604640b640e3811e05b407188071b7a05e402b801d0eaa1ae461389df074e42ac1808e9282f352b4047c16d0f960074790808f01c631343d191051d263874720408f811e05b400e87a7100e105421d8a111e424adc5968182811f023c0b6403d900e11148d8803c82db201c748415789421692071c16d003a055c0bc81c51d46093c0718f5b083a1d6455f80b3032607520e2c1791eb6201c5598ac70ffe1e9484d8d2a82f315a44f083d282af05b40ab8d5b086e201c03c801c82af05e40e2841b02ad07160b68ea282f300746ad87a302f205b422287f703ce) (ReplayFast.packedGroup 6 0x92c637944b2762341a01ec0d90006027c67787e518e2032460f866d014624ac6c394d3003617f45608a011b5e069410540038192000c6d7809f0215000e7768d6f0192307c0018b51014a031c63840038006032404f8c1f18e2002420e8637197e2f5469c803d013645ea064c09f0192036640b8da4819333bc8a980c9017e28c40698b50819333bc00d80c916a21a0ca2587e522a6260486c94d31b0d032600d8cef0fca201c8a9908d1ade03a44958e771abe3172063ccbf1a722f5205fc12f25be33bc3f280091a4205540068c7122a619240648425197e1f34400876301b2307c09e80bf06f236bc5008e69034a031cac840d9a5be33bc0048d210192109465f87cd18a60554638915315da17f497580d91ade01048ab8561215600ea09ec15525be33bc97780fc82770dd45ea412f884603260048d2122a631c496f8cef025e4b7c67780091a420554638866b1ade17f40008a0125d6514c0d286f11316388c1158147019104be1ca87e52b0623fc07787e9234a455445a822b07ea12e4186841f183d002640b8009025e10745768da501fa33bc0df81b117ae024c125815105ce00ea097ca310bfa454c68c8da51ade036451c8cee824f00d46df410f8c4a301c6c3410b99de307c5ea87d718e103f66b7866b18e229cc47f40ef8f6a2602070cb510c4a05040ac8aed07de15dc63890f10c22185c698801b021612bc04d86671abe04f42c340d39ade034c06cc0d901b7151c97540d998e21f943358a35095e023c97c40d38fca0592068c12b1a41033600781b0813f272c04f406d837e2d440d282f71b5e1f846b7845702aa00348a98a99028e17f43088d870c4a01b2064ce59040a107c01440c79186231c41087e90d1a1e2205fc01b18e2235445f8da519de0c2c1ca85590cd617f46b78a01158206945f483fa801f003c05ad2df0035003e0078c1f016a34846c3841922a619243f180bf100a3694a2587e9130e19c446e892b0caa075c734400f93ea003c5a18e71004e043c65f83ed008e2f5205fc3cb1ade199c3f19153016a348450a80b5079635bc20c80bf240a3acc3d380ee817f454c3f186671a424d6c6c38da519fa1e6c75c40b5816a1f2c04f40b5900e10ec3fd8771013f009c38a8bd480db454ca3b8ca113a901863f0841700c2454c3e68ec1089651cc0d282f300da006c046862d130e24ac02b8d8723023692046c75f11220e7405d80c702ae021626a827e80db22441ce833d0386393c0c7827313ca1b22030c4170ebe39b202cc891027604ba024c891073a023200ed40f003a07ac687401d9a1e007438d8d0c803b01b46874019801a006a000d0a5183247e404f89ed00360064263863d0ba2183c0a385f500021d6c3af8757003a511c8a987e3130e26043f489691256455445a804900960ebc02c828b0d9a2044606404b81562c6461b94d318b501266d78c7116a233bc56c8c1e800300042e881471832027c00c80490169000600084c70c7a183c3d2804b098e47e42e8815b0192034431e860f0f5a1e944f68019100e41443f887fd238a1ddc0b880850881012e23193b68003032431e8c1923f227b400c80cd208a012c15f83ed000202fc03040cd8052032626394a51c1618f430785f50ba2051c60c91f9013e27b400d80190d7a42e405a9447019a032406c80d318fa1f0c67040d996461f0c5a040d38356034c6538cb9191a19c411981cc81a71f0c4f18d0e819b511c00d80ab163230f461b8c2f18b60674212867111e103264f6801b013e47e460c85d1028e131ca528e0b0d7a42e400c80b50192511c31e860f0bea1f8c0668c7d2b0a3a0c67986ad05ea561c01340cd93da006c04f91f9183217440a38e0b098e1af400c80b5288e0e5447540c996a2328463894b119dd02d638d81c50f7631ec6598ca3185618a4567407d80fa1fc204fd1f900b501861f68c750199016e2638c1900c21c6c00e8757294a016c06489f5038a2bfa02dc4c71832018400e8757294a016c3f680db1c1501f63f987ae80b73064030801d0c7a1d5c263860f0f4a276402d80fd089e1ff202dc4c70c1e18043d493150eae529402d809f103a274c3b8853e80c302d44f6801b0fc60064263944701c21d5ca52863d0ba201f47148147082a105c0ef877101a6009c00c82bf07da036400082a500c103864f69447016a006c3f180190c7a1744025814701a731c46b38cbe816b27b426386cb0c7a17443078be50f4a1eb458a94ad00510066263863d292217440a9860f02b61e943d487ad00321d5c0f78eb101a62bf42cf80b5231e1d1c17a826f1536207429f883d2aea00a205ac0190eae034c57e863d098e524405a881d0a8902d600c87570ba2131c069859f0abe2bf431e860f0f5207bc3d287ad016a1c8c29f818b02e6366c1ee40d38ba2054c263863d0c1e1ea400c81ef02b61e943d68eb10eae52442f180d328c2163c66340d381a600643ab85d102a6056c263863d0c1e1ea40f787a50f5a3ac413483b504ce176c2f18d2b02d6366c1f140d38032131c5c985e30ba2054c31e860f0f5207bc0ad87a50f5a3ac43ab8a9b01a60bec17a826f14e20ef40b5802907d21932069ceb1076a36ac15a82611dda49ec621833507d200a200cc4c70c7a17440ad949100960064070920f01a61944776802881c318f426394910096006414b860f0f5a)))) (q (q (ReplayFast.packedGroup 6 0xe46fa800f0f9a012402f803901a60164020403980ae003c5aa805b1b5208cc22b847d0f6a308c09594b30072051c077806680b701045a280d28083015c23e8cc50726034c0078b550f6a01046d48c890466362c03280d1003652cc33894e91ae6016c5a48013028e50140b740d180ae362c0078b551b522b7c00985d70c4e19141bd8bda80cb015c06c847d01a6362c0078b5504662bd400180652966019c0a3886f0ac60792033d0f10c7a0e82032c7c304660e4c3da806701164ab431f82e31a0a434c46e887505020a3486c8423085a10ac0a3814908c20dac1be806505e603c400d90f114ee189406840f18bee33fc83090810b9e126401840d980ae11f40078b5518460364077c0571846003c5aa823308ae03bca5980391cd2051c46d8b4921e2250c0308d7281b3015c1c98003091a0a2c9738797296622c445985fd129221cc36884af25f2051c454404180ae33140208003001a006c0078b550cd252cc23e87b50fd222d4816404180ae003400d800f16aa201423e80d30f6a0104611875d25f5034e02b80d901a611b402b800f01a630946c58b550cda11f467983950f6a35cc5fe8d050c4a189c0a38dd9002503be02b800f16aa11f43da812a81a7015c06980d99b52015c0078b55001a006c3348cf3035611f41ca8c2501de455446783f71aa23312069c057000611f46798395184a003c5aa87b50cda362c31f8d0521b2051ca69801b21e2189431e80d192ee004a007c05701fe349423e80d919e60e5461280fd01a24d2407880d3001d03fe02b811d18de36a407f8d730cd6201c06c8cf308fa2f6c03981c711fd047602b8c6f1b5203fc6b9866b01b2049467940ff80ae201c6378da901b233cc23e8431211a000c611828b22c223fc45886651292000400d80ff0bfa2d7a087ccc51a722f6a06cc0d9100a043c02b8c23023a349423e80d925be52cc00d841902161e4c0698d73198a199c097c02b17b5047640b80d981b206c4087c0730215036602b92df003636a433281b1296611f43da880702163494069824d01de33146b990d907260364682410b80ae038600180571759034e069801b01c2043a069c05708fa1f340068e05021633cc0698423023a015c679800d1b5211f41268d7310021d8c0a28bda821f015c097824d1ae633cc3e68c2501fa043c6d4847d0f6a03a4824892b01b3051c06c80e9120e107c0d2820304e2026c11587a10c9e53a2097c05719e603f4092c47d023b308c0da8bda821f015c23e87b5100a01cc6118a0326b503f602b80fd0216003400d8667033e35ca085c0571b521994335801b03c235ca07ec057021636a433580fc8217015c006801b0cce03f66b980010741038602b84191c0a006c07086670cca35cc6d488050f2628f400140e180ae3814a59801b083251d40d2844b08fa1f3407790d91d6636a406cd1811b15034e1f7847d01a3015c6798c250f6a4d6c8d280ef0fd2308c1159155116a107c25c4097812e09fc18440cd98a6006a064c5fd0035031e1ce87ae80af1ca402b40bf8f5e2e8c06e9219082e037417b933a81531064167826a80af015c0f9871b038a2dfa051d2f90035027e383875f082e284c1798a7b010a50c471e812503410216260808480ab06dc0dd80bb083e1d7c517819300a9024632d801a80db280400d403d86e6538a008d41f163230dc5f08e3514d211f405c801b1c6e0674694904f118e154404587e918aa000c6e981cb1691003e0e38bda8013115c0144003a2a600246b780111b4a000c0e780bf02b2006c6c387e30bee19c48438daf001e33bc07e841f01c21a4a001cb51002236948a980090006034c67740039b0e000c6908c71002232840048d6f16a200f46d78adb11aa11841b591531b4a1f8417184230cd61fa445a88750baa034467f8c1f003601940368a0080c3189431e8d43002500f60018011194236940048d6f22a6018400985e9007a17544ea8de31c0e065470a4061801235bc0088da50baa000c6508b510cd631c4690915315da18f46c38cff003617f453b90f11afe00d41d18147078e21bc0ea8beb206900466378b51001a006c40280031a42454c0088c1f0083060c46a8e6904565022008c00d18de18e44d18ec90036361c2fb8b510fc620140048d6f000634848a98aed002233bc0d580411b5e1f6c0289155119e36d47478cbe808331bc5a8800d0036361c2fb80091ade454c72340119ade003400d8667100a31c48a98aed082e3b043ed8cbf1b5e0e4c4d88d4f004d00260048c6f001218e40088cef16a2003400d81ab000634846388ad7045622f44c58d51197d0046004800d0c722bb47148003074604c2004c0031b4a002405f8ca1187e00040098011007b189c6c340118002004c8a985d70d3224f40488daf142e0042004c00318e2348400d944b0fc6002401e800f019a36bc0548061197d00f6004801b1b0e016c0098b510fc6000c6d28d2122a619c431388cc8013006c0018da519de00245a88ca10002004c6c386271276534a004ccef0036000c6d28c711a420024020827b22c222cc4a180bb039e05040ac8d31263e08ac08740098012006c3f1944b000634848a98c1f00020474009400999de006c3f1944b000631c46908daf00120e54020827b2691002609d8c1e800731c440380c9013e33bc001803d16a2002420e91c717d2) (q (ReplayFast.packedGroup 6 0x14e105823680a3005c06c80d1015608ccad188d500850046068801701b200d43f293a50fd2235443a87e507de02ac11980110326117c1bc8bff07e222ba00bc03501a200140aa80170326014c0ad93a511aa01e402c87e500a245540f588050032255c0d58027119e054c7478257033101e60688017032611f403c800502aa022c7234079800a0554068803500a6056c9d288d50032016603e80aa80a7005c00281550fca00d4403805312da2544064807908fa3bb404881010f964144048877b00b1014e00b80d1048a00140aa81ab100e064c0f5807913ee11f400186af038a29942fb8765079a009c111863500a5091600281550fca00d44c090d90095005e3af90b9000a055401a801701a24e9446a80ab02b601f6119807c802f00140aa87e5006a03440f58805003247c40d5815b0fd2231c46781530f9a23ec5148017084609dc49a41d789fe075a009c5070025090e27180128483189c009423f8c9215c20e4c649039108ee32488ba8037197400d42378cbe006a113c6610035082e2b2801a838715a400d41b98372006a0e0c1c1003506fe2b5801a82fb070c00d4139837e006a089c603003503d6302801a80ab025402a409f8002027a019c41702710096012803281b70b640be406f8cca33fa00bc0f5002d008e3f285b0800b0014011806e80fb506c033406f8036105c0028a470156199400081c5002617dc33886270bae1c4c3488a630b96009c49f8547034a1f2c48b8ec102a61f0c31184dd00de134c089807c80df0014006c001032d0016113800f032608b41059153001a02ac002801b0aa201bc0e2400581b608dc3e5823b0ec6001400680ab0416454c0c9822714d217f496f815b01a22ff45258a348477064c00680ab044e003c10580030d5e1c7400980db12ea254c483895b095e07141d988230035036e0c98227001e154406d801a847308cca744237841600fa006c20b007e064c113800f001a006c2a8820b000608b450790548417082c013806704131d743958208844f27d4013820b8e2a019a08cd0610389022e2fb81c4808745f403340118086004408c808b25de006a08cc11922a5022e055808b0026175c1df81c4811700444e3803e80870044185897280230c2c0aa87e5001e08e43b18765004e1f2c045880713fe1fec0a9842307364df48aa8011046e2602008c7cb22a610c435b80430021022e11c800f0eca009c055823702b60de4185821902aa1f94000808b20ca054c38482270256082c068408b9186231c450808b20b62c3c001423986160864007823712c2000c00080132af2301211bc20b006902e63e6830b0432003c0aa87e5032608b411b80b90baa25840018239003617f46e68adf0bd237dc8028f3907ca056a11cd07b129a257c3c483791dda056a11bc7cd001a006c83d895511ba3acc7768423190e056a116c6670cd6006c00680aa845317540c94227870e37ba112c7710f96001210ac6670f19082e0008013033e39f2065d12101a2045c0ad82331892032c7e98eea84071c2c0014185800627d408d41018a8e28cc01340a1882e1ed43f488b510ea251446a81e300f606741ce8d0513220e641cb879d04f626ac007947528e6069416d859103d233345788101045a02843b387690a9e00c209bc283029104160c5817302d6293c76040ed8092009a056d41b01e100d60568001002600d423680030e4a05ba01ac0350cd20062056c035001a085203ec48b0d6e02b47858137020900d60c28027040600040cc4023911e1d7c2fe855d082e03b4011803507460bcc423813900fa09b44d940ed9eb6395426a80ec830b080c105888f0f9600040c2848b032d06162fe8f5b030a42ac2698e54844712c40094185a1560612110c395072604720ded08f0315030620b80c080af06f400d401180ae004210fc0571a3d000e02b80028097015c025419180ae0642067c057019d05b602b816c81c7015c071411780ae045a0d1c057034505fe02b817e80f7015c03d408180ae020200fc057003d009e02b8026843b015c38c421b80ae35aa10cc057244d085e02b8cbc842b015c65d421380ae2ea2108c0571849083e02b8c748283015c0a0420d80ae2b32105c057288d080e02b941083e7015ca0141ef80ae2a8a0f5c057144d079602b89b883c7015c56e41e180ae2b8a0efc0571561075e02b8630839b015c65341cb80ae33820e3c0571b01071602b8c5a8367015c664419d80ae34720cac0571939064e02b8c54831f015c6ac418b80ae34220b9c0571ad105c602b8a9e82df015c585416b80ae2cf20b2c0571695057e02b8b0c82b7015c61e415580ae30da0a9c057185d054602b8c8c8293015c5e7413d80ae306a09dc05717e504c602b8cb8825f015c66f412580ae2fba08ec05718f9043e02b8bec8217015c59440ff80ae2c9a07ec057171903c602b8bb281df015c60640e180ae2ef206cc05717c1034e02b8b6481a3015c58c406780ae2dda032c0571731017e02b8b8280b7015c5a0404180ae2c8a01cc05705f251f4001400f80ae00e4692810b277e015c0208cf300723494403810b082a48046b9800f16aa11f46118eed014a043a020c05700b633143f2800f0082322408580391a4a11f49df812f1845016e02b80391dda349202cc3a70add010602b8039102e349201cc05701c2034c020844b073a) (ReplayFast.packedGroup 6 0x9ec41f8cdb02c5023635c80bf1c960aca042c173148a03c203fc7cd1bbd01c611480aa80d751040134069a09253440a381a50c9e16140fe406396b603c40c987d7025d00fe098802b029100e601f80390832001c776824b02b239740ff9497032e4cac31e819a807300e440385f28073001c20c80630072304c01482252aa1018e618803e80731fac00387570071013e12085ca807f001c01440338066001c20c92050362382401f95870f96266c3b8804f00d607c2027c547000e06c402787e322a6018c0558665130e24ac08c4063800e000c16d81b1009e018c1458071033a01a409840718fc619945fd837903ba0542031c0070006151c0d8804f0fc604f4332863f21b24184077403f8832481400381b1009e1f8c0198027007e018c0878203027a1ed40cf811f16b5018e01f87b50832481400381b11c12013c3f180330236000c03b819f00e20544031819480e31064902803f0236000c03b80070362013c3f18665004e4e7c13d8071033101de01387150291013e20c93cd02720324113809319ce06fc541403f8066106490280ab000e009c9d981b1038a013c04980770fea0b0c05a86650bee19c401f89f90a8e54840798e0f1c2e1bbc6f640778832481405581c5009e00fc20c9205279a001c0d88093081a1eb4673885701520602027c1a502721f8c33291810ce224ac4928987127a05648a98647033e01e412086908067001c20c92051ca24aec4e181b105fe51d40dd87cd073a3ac418b907d0eee34ac057804e800f00cc00387eb245100ce20c80071ca200cc16d94750fe202643b1907c8067001c72882f308321f3403b872d148e0232003c0770e5a00cc21d844d000e1d7c05d908d0fe601fc09c8407080a28bc0ab8ee524f6029c2d1407f800e106405d93ca800f31bc019843b0846001c00180770d5e1f8400287b306160fbc05a8043017a015400e81df039a063c0e382ab06fa4e7c2a891a5133e098c11787671c35015602187e10bee01542a8896901e62044338813080ab06543e184e0806710640198807006e39fc5024033810a025416d805506420c7403f8419240a001c03b872d000a1e9c3e5840d004e04e401980c0810b025402a831d00fe1ff404b880080ff464404f4055812a02cc03b872d010a015403f40858e0e1064179919117be127c042945280ab1064523875f05e60bbc8c88123019e015404281a0819f106420687a710022a5c0008af88167025403b8005000e106405980c1027210343d6801a81830b6c00187ff100a02f602186af0fc21ecc4b48f510aa202f2059c09505b6001c00180770d5e1f8400287b30ec61cd44a7894b016604e405e8667130102f60ca83ad031d02ce04b8007000601dc357809505b61d8c39a894f21a6001420c840d07221fc419490c4812f001c00180770d5e025416d87630f6610644028099081a1eb404b801a81332014003800300ee1abc3d98139012f010c4ee4095800e106420587a7012a1ff43f580c0812b106420587a7186a106420587a70f5a001c04a91e9195645d4aa1939b0ff902561ae880080ef001c0c2800e80b31c7c0a440498b8e08fa003c75d1c1210643ae9205000a09344848099000e394483e82db01da00ce3b180430f6a3b14007400787da012420c8099012a1d74902824d000a2424007800701f2039c07b8ee5066e0cfc16d82f3016e0164019802680bb062c1bd80f080b31f2c4c68b952b02126c04b40338086074a003c04908321d740198007067d00ce3ae8099009200cc484824d047e106404a9205016e02cc2f780fb036e113c412805d097e084c02c903c800f10643ae8049013200cc6558909049a08fc9028005001e0dac9c1800700ee033c211815d0179033e02187b50fc206f415585511416067205ec7fd100204545a686b70daa263203bc00700ee106420482008067106490280e52576113419b803306ba1e9c4004049813210643ae9205049a24240078005009203e495d8447047e033a024c41901321d7490280051212003c12680bd01ce08fc06f8049019f09ec02187e107da033c9cf819502a204c42ea855106f640f49c1901081bf0a4413d809908321d74902824d0086242400787e1000a009c15e80eb0e2a033a05ec29104f6106404c80950eba481412680431212003c3f0800501be009c15e80eb07da033c05e8047032903ae20c87cd073a394422583db07c60c940ba40df883248143e580df073a41f418b8b9481bf0e3413d83ed019e0aec06f811118d1037e2f48213108a069a05ec0bd004d02563ae809501be03ac19d8c8b0719026609c84190226033400d80990f5212a40be40bd8f6a1f84021876525ea02f20c1c715004d05f63ae81891e16390c3704113827208da080c5f521ce0322065cf0b2ae102c62a8800e8117043c0528194811308841d5407d8e3e000a03cc1f703250166820864f1efd014e2668cd480a3032430840438cca199c0b9401180220064008808901a2005c0c188d51cd20362008c0ab01a2014400b823300220554021805302560362029c45701b207ac3f187e108fa014c105875702fa070404883790f52044c936874b06c60bfc695873d007602c42d1404381a202ac119801701b2064c457887311b6010a028c0ab08ae005c06c81a500a21f8c3f0847d06f2014c0c981170baa032c7008ee91b89))) (q (ReplayFast.packedGroup 6 0x4f41bc8037027a001401c8043004100e611887550d7204f40c08379026e07840028c2d02621364064807e806f1d5435c81e102e600141f7827b184e23fc6168667026203240df888300fd00ae637802a80671d5435c8019100a3c8442d8c270aae05dc07c87771a7e1a9a015c00507de10840158187005100ae01a813d004306d40a44011812602c441f400781920242002c005000e00445ad819301e200843f187990fc20064a42800f007205cc456816b11aa1c7c522800303161d5477680bc80430044078802100721c54013879103e9008600881930f6a2d6c0788021006a05ac019818b037a00ac0958423032a23ec0b94033802203c40c98b5b1dda00ac0ca4011804200444038415006e10ec8e5803f189200cc03380d302de086c3da804117fe0b6c50240418fc600640a493830baa372a01fc817007100ce00889cb030500460088c6f007100461c38021006a00441f68dfb1bf21fa445a803300ce034c032816f0436017c09593d3032200fc0a38a19241500ce1c383ed1bf600d46fc87e9116a237401480330322045c02092cf0115010601a80a70506359c09d815f03b61182019c81d0186286497680e51aca0b04657401180420e1c225803302b6034408b88fb01560044119835a806700cc225802100520e1c3da8041050601940b7821b00aa04ac47d814880ab1f846e287e7001d0106019827b005204ec06980410fc23c84007404182be1ed401a87e911ba29145a2813c8067008401a8029070e00cc6f38de50fd223740208991028e015409d80d302be07d4522809d027901561c38de71bca00d4225839d005241e41e882db02de102c38a87ef00d5010606c83d101a100ce01483870042040c97680270066036406881171b860292019c7b50e2a034c052816e80430dac01b820e800f001409780fd030600cc0aa812501fa0a0c1bb87b5000e1dc410b94eb008a0b6c0d981610f3241e2003c0fd00fa055407e87b5006608440fa817f028e1adc00385d5013a020a003c21102aa049407e828306ee001c257803302aa049407e828306ee1ed46ab896d0fd205fc01080ff114223740a381b3063639a436d809b04561fbc10240338cce19ac00c808280430ddc0aa87b512da00ac410811d2af61e22003c211001e05543da8007102e020c335898712da41e448388211bba160a003c211001e05543da81b3025a0064041866b146a3ce43979078800b008400787e1000a04bc16f81550f6a001c0d98033010619ac3f488dd01fa1c7c522800303ea03fc3ae8b02806705543da87e10032199c2a88981129628cc01380fd0e3e082400140078042001420d880701fa1c7c9838002800b003c00280070f6a00d40198041004e52b43d3810715a9010677681e7006e0e0c21d80db0f96027a019c007000a1ed400787e100aa00cc5a280bb020900ce0038005006a1f840448005000e1ed401a87e10fd222d4020896d12a2261c495806127a6065403d8551006641845198763012e028203dc01900f62a640d2806c80c3001400380350fc2359c0a84055801e02b40a38007000a00d43da87e1130e241c4a18085017e01540e3805b003a175403080511faa042202ac007000a00d43f087b5130e021405f892b00aa02bc2a885f720c2439c0e88164815f00d44c38907028e032402886150c7a12bc109808d0b0501560038005006a1f843da89871286021405f87e9116a23744958907028e105c05781e3033a0594098939f08ba11840a5839904f610ac216836b06fa015406480510c2a18f425782131476160c04d854b0a9e0cfc018875d0502000a02ac7b500aa223435986b50cee00c2057c5d50c3e01bc05740bf828e001c01a8417003248142a8875d00063d4416d86392956268c3d68b08810b001c0028035082e1f840c781950f86021490281fb0eba000a042c007006a062c0b587b50fd2237404240ad800e001401a87b5001e1f845a287e911ba02ec0d180ad031502ee00380050f6a00d4007841728e60b6c76081a50f9a040410a80c70d562bc4046c547012102266b381cc80834f4c02040338aa23ef40024021804202243ac8033000a27d401387b5006a07543f1870b0fd2000c45a808c811300843ac812f011202ea05ec7151d42009a044c1550f6a199c7048f2f039603fc04185f7134a1754338806f21a605e40e88eed011102ee0aa87b5004204bc33387e30366261c49581cb0176020c2ea8671230201bc11c81a5045606a407f40bb804204bc33387e302aa1ed44c38907134a434c16f80bb000604340fb80bd10160eba05ec14701ae12bc094858305ea330205dc71f01f900860108185042d00863ac80bb01fa00840df899b0305008605d81550f6a0064041812f0baa03f4ad586b9017a008407a807f023a192c0d983ed023e0dec7038d791bf502f6ad58f0b1e4102eead586b901ba56b40df80ca8167107c059402f838600ba05ac249047a2a1c6d08a4c816709c470f820500ae06e46d080b713f22e1c0df803a809f084c027408f83e6023c9df863d032d023e064808f0c2100e601c8007036102be06488d28117022c02040a9826a0d9c6cb9316814f043c141805e814b02941c3820f1b8a0f4204fc8070ff21dec56340998eca025e82a802680131b2c00440958f96009a01cc0390eaa00ca008c01102b5024e4b68f21120a) (q (ReplayFast.packedGroup 6 0x4c9473084430016006c9c780e72466007436c8cdd0eaa1b4c01d814304f220d43bf80e2803b004c00a80c927ea065a00dc0c900e61bc4048401580260564004841d049607fc14e8e5d1c12201c00c800507de005403980b7065e39845f1946504764fd4093401582b2107412581ff034a1a0c5ee863d009d004e00d80150bee006433880130f6a001401a84e902be06d40b7401b802a17dc00c8671000a004c3da8035001213a4079816b0aa2192c0074015800a002440383ef002a106c3ed801b0012201c20d9307032d006e064863d00a2183c25e80a90035005600987b5000a00d400c86830fca00545ad80af2091005600287e5006a004c3da801512d2434c744821a802f108c011800e802b004c3da8005006a00643f2896921a600545ad8e8901e1005601a89f1120a1a0c824814700a2028c31e84af04261622009c005006a006434187e50326034400980c9002a005c07480af022e21cc0f48133034a151c113401580321a0c038800922a64efc08b80c51b9217a4029817a8027034400c8683032600141f786710bee009402581ab09d218f4496915310ea034401a80091bb24efc0a3811703d1002600c8683000a1f941f7801f0cd6004c0108009127a249475e8559009639cc00140098032007c00287e500121ed4074892b0cd6156446a8021002600a40ef801d007a00ac0eb861f07d62ff411a822f0ce6016c00a8168805719ac2ac88d5007a077c3f287b501d224ac48d891d002a016c0ec82e304721bd41be84290ce63fea00ad117229e19ac82488ff009a18f41ca87e5039e2654739814f0bea000c00a81af20e612341748d068053006400f80050fca1ed4074892b0042004c2ea866b00de460411581a50052056401540298032007c00287e50f6a03a449580210ce2223400794d30cd607e40018029021500aea48813f03f900a600c801f0baa00141f787b5004201bc11a87e501d224ac8c081ad035e41842a6854929a619ac2ac88d503ca05b447f803d009a0a0401840098042004c00c801f0baa19ac00287e502b607143388695046603440ac8e730006454c004841f02990086064808d0026006400f800501921f940108a35095e05ea010c0c9133a454a009c019003e175434180050fca17a401081eb02b607141208025019200a42a390a9002624f430f83eb0466034403680cd28a612bc51a8e0d0c4212748a98dd109b24cac731807e802717543358903128a256c7098e0d095e004c051818d1b7100a600c801f0042071400380258482175467e88a70ce217dc671878b22a6003c1f585470eaa24fc4cd8917004e090c311402180321a0c2f4801f0baa19ac00283ef0fca1ed42ac80e912be24ac010878903321f1c3b1802700061f2c35b86ff0e0242a44fc800f1f0a0094016855120c2402c17080ee804b42a40034021800a0e543da8019003e19ac34187e51a0a051c0108983003a33f406480a3012212bc06a40218032001400f866b0fca0e5468281470f6a26048aa89f1120a175401080a3004a18944ea949f17fa33f4115845900d2016a012c019000a007c33587e5072a3aa468240218032001400f866b0fca0e54682814707de1ed44c0915513e224142ea84af146a151c01080510212003c0fc800324621c2c01389d713361d64867875280431ed43f284af146a151c312860713aa527c22c94d10c9e024200fc01f03ea03c200fc01f043e000a00fc193003200143da818b00ba0764739816a8033006400f93bf0032000c38f88170291006600f8021001e00940148003043e00643338551133e1d8c04c4029900a00140398035005207bc0c99049028e18e41034029900a01cc01a8019000a003c2a88029004e0b1c11f802b002e00b63ae8f03288100ae3da820d133237fc03c80871c2100a600c8551006a00143f28765146625444f8896d01a21e3c1994025800a007c055802511fe09ec02c80030eba510403b4025803e00d40a4871f00061d740fa945f0801007e010800507de009400f8005001e201400c80290f6a00ac5ad80ef0bee391ca1c815e805700a400c8805001e00ac002801907de199c031402b800a0b843da87e513e215646838ed70fd222844a888d5084622d4011907b0e6e05c40c58553084e4bcc73482890bf500a60ad8019001e064c2a8800507de086411680d9100a1f9432981530f9a28a414f80291be602e4024802308d22962014ca1d26b6108c01140258042003c0028817015604f43eb814880471d8c3b280950ff50026004815a8043008401181e1004a00a401a815900561ae4059802f016900ae001802300b100a6011802b004602ac0029049028e00940f080210d7200bc01480b5016500a601180050156412401287b502e61f9405740258042008c00287e501561ed4021898122aa01dc00283ef0eb21dc4ac682db03da108c69e4023900a255c4028021005a006400283ef004e008c00b81eb01a2454c0d5810d038a01e45c082431bae3834a9981c88047008401484e7004e008c38580032b563a3c0738019000a0fbc0128f2100ea2aea011c005003205040d587b5100a00b401a83ed0066019402f8425004500ce013870b000656ac090810d008e0872014c64b0043008440b80290057016400140298042205c022807680430084055815b0012000c00283ef00650086015819d0052) (ReplayFast.packedGroup 3 0xa078003000200140cc9579004d00160068003803200143f2800b038a063c3da866b01d227c44b48981120e228486991550026016c004808101de1e842a38007000629f4385816705b6009c3a9800e800f03a4483866b0022001a004c00b0026016c00281c50f6a1f9400c818f0cd626048aa8009100e1a0c07081450e3e023c0018d1503f2005a009c00b0012201c009807300061c7c0704013800a1f9400c800b031e19ac0e287b512d2434c0778e8901c1002e004880700321a0c009841d1c1218dc12581591cba0a740ff80150192028c02b93f51cae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40545 : (runProg 6 (evenMask 217) (s40545,get4 s40545 0) p40545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h52 h54 h56 h64 h76 h84 h90 h106 h107 h110 h111 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u42 := (R u106 Z2136 106)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s40545 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7638,(R u1 Z3 1)⟩,⟨(R Z702 u110 110),Z4235,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1481,Z5256,Z1481,Z1481⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6515,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩⟩,⟨⟨(R Z165 u12 12),Z3489,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z873,Z4495,Z873,Z873⟩,⟨Z1652,Z5432,Z1652,Z1652⟩,⟨(R Z2427 u63 63),Z6817,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u7 Z336 7),Z3671,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1070,(R (R Z4912 u84 84) u107 107),Z1070,Z1070⟩,⟨Z1819,Z5594,Z1819,Z1819⟩,⟨(R Z2661 u116 116),Z6977,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u76 Z581 76),Z3873,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1210,(R Z5097 u84 84),Z1210,Z1210⟩,⟨Z1939,(R Z5800 u107 107),Z1939,Z1939⟩,⟨(R u56 (R u52 Z2884 52) 56),Z7377,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3335,Z7708,(R u65 Z21 65)⟩,⟨(R u71 Z739 71),(R Z4299 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1547 u90 90),Z5305,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2207,Z6718,Z2207,Z2207⟩⟩,⟨⟨Z265,Z3531,Z265,Z265⟩,⟨Z917,Z4547,Z917,Z917⟩,⟨(R u65 Z1695 65),(R Z5474 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2501 u110 110) u111 111),Z6850,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩⟩,⟨⟨(R u71 Z368 71),Z3732,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1106,Z4961,Z1106,Z1106⟩,⟨(R u52 Z1835 52),Z5641,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2680 52),Z7153,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u76 Z597 76),Z4062,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u121 Z1277 121),(R Z5131 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z1972 u110 110),Z5838,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2948 57),Z7428,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3384,(R (R Z7760 u28 28) u111 111),(R u1 Z37 1)⟩,⟨Z788,Z4364,Z788,Z788⟩,⟨(R u127 Z1586 127),(R (R Z5354 u90 90) u107 107),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2285,Z6741,Z2285,Z2285⟩⟩,⟨⟨Z296,Z3593,Z296,Z296⟩,⟨(R Z968 u84 84),Z4631,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u106 Z1743 106),Z5499,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u121 Z2547 121),Z6887,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z430 65),Z3761,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1129,(R Z5027 u107 107),Z1129,Z1129⟩,⟨(R Z1868 u116 116),Z5685,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2755,Z7239,Z2755,Z2755⟩⟩,⟨⟨Z641,(R Z4123 u84 84),Z641,Z641⟩,⟨Z1372,(R Z5166 u84 84),Z1372,Z1372⟩,⟨(R u71 Z2010 71),Z6053,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3033 57),Z7535,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3443,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z814 1),Z4450,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5393 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6775,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z3632,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1032,Z4667,Z1032,Z1032⟩,⟨Z1770,(R Z5557 u107 107),Z1770,Z1770⟩,⟨(R Z2611 u122 122),Z6921,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R Z514 u12 12),Z3829,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u71 Z1169 71),(R Z5067 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1902,Z5730,Z1902,Z1902⟩,⟨(R Z2821 u120 120),(R Z7310 u28 28),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4171 u84 84),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1392,(R Z5206 u90 90),Z1392,Z1392⟩,⟨Z2067,(R Z6311 u28 28),Z2067,Z2067⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7593 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u126 Z3302 126),Z7672,(R u1 Z7 1)⟩,⟨(R u7 Z707 7),Z4248,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1490,(R Z5279 u107 107),Z1490,Z1490⟩,⟨(R u106 Z2166 106),(R Z6555 u28 28),(R u106 Z2166 106),(R u106 Z2166 106)⟩⟩,⟨⟨Z194,Z3501,Z194,Z194⟩,⟨Z881,Z4506,Z881,Z881⟩,⟨Z1656,Z5437,Z1656,Z1656⟩,⟨Z2463,(R Z6829 u28 28),Z2463,Z2463⟩⟩,⟨⟨(R u7 Z340 7),Z3679,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1075,(R Z4916 u84 84),Z1075,Z1075⟩,⟨Z1823,Z5606,Z1823,Z1823⟩,⟨Z2665,(R Z6995 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u76 Z585 76),Z3877,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5108 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z1950 u54 54),(R Z5809 u107 107),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z7398,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3351,(R Z7734 u28 28),(R u65 Z25 65)⟩,⟨(R Z754 u111 111),Z4322,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1556,(R Z5320 u90 90),Z1556,Z1556⟩,⟨Z2248,Z6722,Z2248,Z2248⟩⟩,⟨⟨Z269,Z3550,Z269,Z269⟩,⟨Z935,(R Z4600 u107 107),Z935,Z935⟩,⟨(R u65 Z1703 65),Z5481,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2506 u110 110),Z6864,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨Z387,Z3738,Z387,Z387⟩,⟨Z1112,Z4989,Z1112,Z1112⟩,⟨Z1845,Z5655,Z1845,Z1845⟩,⟨(R u56 (R u52 Z2684 52) 56),Z7163,(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩⟩,⟨⟨Z605,Z4080,Z605,Z605⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5139 u84 84) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z1977,Z5848,Z1977,Z1977⟩,⟨(R u121 Z2961 121),Z7454,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3390,Z7798,(R u1 Z41 1)⟩,⟨(R u76 Z795 76),Z4399,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1591,(R Z5359 u90 90),Z1591,Z1591⟩,⟨Z2295,(R Z6745 u111 111),Z2295,Z2295⟩⟩,⟨⟨(R u7 Z303 7),Z3606,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u52 Z974 52),Z4643,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1750,Z5519,Z1750,Z1750⟩,⟨Z2556,(R Z6891 u28 28),Z2556,Z2556⟩⟩,⟨⟨Z446,Z3780,Z446,Z446⟩,⟨(R u7 Z1139 7),Z5036,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1873,Z5691,Z1873,Z1873⟩,⟨Z2764,(R Z7250 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z649,(R Z4136 u84 84),Z649,Z649⟩,⟨Z1376,(R Z5172 u84 84),Z1376,Z1376⟩,⟨(R u71 Z2022 71),Z6081,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3048 121),Z7571,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3449,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z843 65),Z4462,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1637,(R Z5399 u90 90),Z1637,Z1637⟩,⟨(R u62 Z2358 62),Z6786,(R u62 Z2358 62),(R u62 Z2358 62)⟩⟩,⟨⟨(R u71 Z324 71),Z3642,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1046,Z4686,Z1046,Z1046⟩,⟨Z1788,Z5564,Z1788,Z1788⟩,⟨(R u52 Z2620 52),Z6939,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u76 Z522 76),Z3833,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u71 Z1175 71),(R (R Z5076 u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1911,Z5736,Z1911,Z1911⟩,⟨(R u56 Z2829 56),Z7325,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4183 u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u76 Z1430 76),Z5217,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2077 u120 120),(R Z6409 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),Z7612,(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3318,(R Z7691 u28 28),(R u1 Z13 1)⟩,⟨(R u7 Z716 7),(R Z4263 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1498 u125 125),Z5286,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6653,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3512,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z897,Z4524,Z897,Z897⟩,⟨(R u1 Z1663 1),Z5446,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2475 u64 64),Z6834,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z3692,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1082,(R Z4941 u90 90),Z1082,Z1082⟩,⟨Z1827,Z5625,Z1827,Z1827⟩,⟨(R u56 (R u52 Z2671 52) 56),Z7095,(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩⟩,⟨⟨(R u76 Z589 76),(R Z3939 u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1235,(R (R Z5118 u84 84) u107 107),Z1235,Z1235⟩,⟨Z1956,Z5819,Z1956,Z1956⟩,⟨(R u57 Z2938 57),Z7411,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3357,(R Z7743 u28 28),(R u65 Z29 65)⟩,⟨Z773,Z4338,Z773,Z773⟩,⟨Z1565,(R Z5328 u90 90),Z1565,Z1565⟩,⟨(R (R Z2266 u12 12) u42 42),Z6726,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩⟩,⟨⟨Z286,Z3568,Z286,Z286⟩,⟨Z942,(R Z4613 u107 107),Z942,Z942⟩,⟨Z1724,Z5486,Z1724,Z1724⟩,⟨(R u57 Z2518 57),Z6869,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u1 Z398 1),Z3752,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1119,Z4995,Z1119,Z1119⟩,⟨Z1851,(R Z5673 u107 107),Z1851,Z1851⟩,⟨Z2738,Z7189,Z2738,Z2738⟩⟩,⟨⟨Z620,Z4100,Z620,Z620⟩,⟨Z1341,(R Z5143 u84 84),Z1341,Z1341⟩,⟨(R u7 Z1987 7),Z5864,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7490,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3420,Z7823,(R u1 Z45 1)⟩,⟨Z799,Z4415,Z799,Z799⟩,⟨(R u127 Z1597 127),(R Z5366 u90 90),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2313,Z6757,Z2313,Z2313⟩⟩,⟨⟨(R u7 Z308 7),Z3613,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z982,Z4651,Z982,Z982⟩,⟨Z1754,Z5525,Z1754,Z1754⟩,⟨(R Z2585 u54 54),Z6895,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u76 Z467 76),Z3806,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u7 Z1146 7),Z5045,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1879,Z5698,Z1879,Z1879⟩,⟨(R Z2770 u125 125),Z7273,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z653,(R Z4147 u84 84),Z653,Z653⟩,⟨Z1384,(R Z5178 u84 84),Z1384,Z1384⟩,⟨Z2041,Z6213,Z2041,Z2041⟩,⟨Z3071,Z7581,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3455,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z851 65),(R Z4478 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1641,(R Z5406 u90 90),Z1641,Z1641⟩,⟨Z2402,Z6794,Z2402,Z2402⟩⟩,⟨⟨(R u71 Z328 71),Z3649,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1053,Z4703,Z1053,Z1053⟩,⟨Z1794,Z5579,Z1794,Z1794⟩,⟨Z2633,Z6959,Z2633,Z2633⟩⟩,⟨⟨(R u76 Z573 76),Z3858,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1187,(R (R Z5082 u84 84) u90 90),Z1187,Z1187⟩,⟨Z1921,Z5745,Z1921,Z1921⟩,⟨(R u127 Z2862 127),Z7337,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z681,Z4199,Z681,Z681⟩,⟨Z1461,Z5235,Z1461,Z1461⟩,⟨(R Z2081 u120 120),(R Z6455 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7622,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3323,(R Z7696 u28 28),(R u1 Z17 1)⟩,⟨(R u7 Z723 7),(R Z4284 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1536 126),Z5294,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2194,Z6713,Z2194,Z2194⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3522,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z913 u84 84),Z4535,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u1 Z1678 1),Z5457,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2480 u64 64),(R Z6841 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z3725,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4950 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1831,Z5632,Z1831,Z1831⟩,⟨(R u52 Z2676 52),Z7121,(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4052 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u57 Z1245 57),(R Z5125 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1963,Z5826,Z1963,Z1963⟩,⟨(R u57 Z2944 57),Z7417,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3375,(R (R Z7751 u28 28) u111 111),(R u65 Z33 65)⟩,⟨(R Z780 u12 12),Z4351,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1580,(R Z5340 u90 90),Z1580,Z1580⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6735,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩⟩,⟨⟨Z291,Z3575,Z291,Z291⟩,⟨Z961,Z4623,Z961,Z961⟩,⟨(R Z1736 u42 42),Z5492,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 Z2538 121),(R Z6878 u111 111),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u65 Z422 65),Z3757,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1125,Z5005,Z1125,Z1125⟩,⟨Z1859,(R Z5678 u107 107),Z1859,Z1859⟩,⟨(R Z2744 u54 54),Z7201,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z629,Z4113,Z629,Z629⟩,⟨(R Z1364 u28 28),(R (R Z5159 u84 84) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u7 Z1995 7),Z6009,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),Z7518,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3427,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u76 Z803 76),(R Z4434 u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1614,(R (R Z5385 u90 90) u107 107),Z1614,Z1614⟩,⟨Z2339,Z6767,Z2339,Z2339⟩⟩,⟨⟨(R u7 Z315 7),Z3617,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z991 u28 28),Z4659,(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u106 Z1758 106),Z5530,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2605,Z6900,Z2605,Z2605⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),Z3823,(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R u71 Z1161 71),(R Z5059 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1895,(R Z5723 u107 107),Z1895,Z1895⟩,⟨(R u126 Z2807 126),Z7300,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z661,(R Z4166 u84 84),Z661,Z661⟩,⟨Z1388,(R Z5185 u84 84),Z1388,Z1388⟩,⟨Z2052,Z6271,Z2052,Z2052⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7589 u28 28),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨Z141,Z3470,Z141,Z141⟩,⟨Z859,Z4487,Z859,Z859⟩,⟨Z1646,Z5423,Z1646,Z1646⟩,⟨(R Z2422 u63 63),(R Z6808 u28 28),(R Z2422 u63 63),(R Z2422 u63 63)⟩⟩,⟨⟨(R u71 Z332 71),Z3665,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1060,Z4716,Z1060,Z1060⟩,⟨(R Z1815 u107 107),Z5590,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2656,Z6971,Z2656,Z2656⟩⟩,⟨⟨(R u76 Z577 76),Z3863,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u56 Z1197 56),(R Z5090 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z1925,(R Z5794 u107 107),Z1925,Z1925⟩,⟨(R u127 Z2866 127),Z7347,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z689,Z4211,Z689,Z689⟩,⟨(R Z1471 u30 30),Z5250,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 Z2100 57),(R Z6493 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),Z7634,(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 (R u126 Z3291 126) 127),(R Z7646 u28 28),(R u1 Z4 1)⟩,⟨(R Z703 u110 110),Z4236,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1484,Z5260,Z1484,Z1484⟩,⟨(R u121 Z2126 121),(R Z6535 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩⟩,⟨⟨(R Z166 u12 12),Z3495,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z875,Z4498,Z875,Z875⟩,⟨Z1653,(R Z5434 u107 107),Z1653,Z1653⟩,⟨Z2454,Z6818,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z337 7),Z3672,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1072,(R Z4913 u84 84),Z1072,Z1072⟩,⟨Z1820,Z5596,Z1820,Z1820⟩,⟨(R Z2662 u116 116),Z6981,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u76 Z582 76),Z3874,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1222,(R Z5100 u84 84),Z1222,Z1222⟩,⟨(R Z1945 u54 54),(R Z5802 u107 107),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u56 (R u52 Z2885 52) 56),Z7378,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3337,Z7713,(R u65 Z22 65)⟩,⟨(R u71 Z742 71),(R Z4306 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1553,Z5308,Z1553,Z1553⟩,⟨Z2210,Z6719,Z2210,Z2210⟩⟩,⟨⟨Z266,Z3533,Z266,Z266⟩,⟨Z924,Z4548,Z924,Z924⟩,⟨(R u65 Z1698 65),(R Z5475 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2502 u110 110) u111 111),Z6856,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩⟩,⟨⟨(R u71 Z369 71),Z3733,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1107,Z4964,Z1107,Z1107⟩,⟨Z1836,Z5645,Z1836,Z1836⟩,⟨(R u52 Z2681 52),Z7154,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u76 Z598 76),Z4064,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u121 Z1279 121),(R Z5132 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z1974 u110 110),Z5839,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2955 121),Z7437,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3385,(R Z7762 u28 28),(R u1 Z38 1)⟩,⟨(R u76 Z790 76),Z4374,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u127 Z1588 127),(R Z5355 u90 90),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u76 Z2286 76),Z6742,(R u76 Z2286 76),(R u76 Z2286 76)⟩⟩,⟨⟨Z297,Z3594,Z297,Z297⟩,⟨Z969,Z4635,Z969,Z969⟩,⟨Z1744,Z5501,Z1744,Z1744⟩,⟨(R u121 Z2548 121),Z6888,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z431 65),Z3762,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1132 7),Z5029,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1869 u116 116),Z5687,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2757,Z7241,Z2757,Z2757⟩⟩,⟨⟨Z644,(R Z4124 u84 84),Z644,Z644⟩,⟨Z1373,(R Z5167 u84 84),Z1373,Z1373⟩,⟨(R u71 Z2013 71),Z6057,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3034 57),Z7547,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3445,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u1 Z817 1),Z4451,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1633,(R Z5395 u90 90),Z1633,Z1633⟩,⟨(R (R Z2347 u111 111) u125 125),Z6779,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z3633,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1038,Z4668,Z1038,Z1038⟩,⟨Z1773,Z5559,Z1773,Z1773⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6922 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R Z515 u12 12),Z3830,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u71 Z1171 71),(R Z5068 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1903,Z5732,Z1903,Z1903⟩,⟨Z2825,(R Z7317 u111 111),Z2825,Z2825⟩⟩,⟨⟨Z674,(R Z4172 u84 84),Z674,Z674⟩,⟨Z1393,(R Z5213 u107 107),Z1393,Z1393⟩,⟨Z2069,Z6331,Z2069,Z2069⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7594 u28 28) u111 111),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u126 Z3303 126),Z7673,(R u1 Z9 1)⟩,⟨(R u7 Z710 7),(R Z4254 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1495 u125 125),(R Z5280 u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u106 Z2171 106),(R (R Z6559 u28 28) u111 111),(R u106 Z2171 106),(R u106 Z2171 106)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3503,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z882,Z4507,Z882,Z882⟩,⟨Z1657,Z5439,Z1657,Z1657⟩,⟨Z2467,Z6830,Z2467,Z2467⟩⟩,⟨⟨(R u7 Z341 7),Z3689,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1076,(R Z4919 u84 84),Z1076,Z1076⟩,⟨(R u52 Z1824 52),(R Z5618 u107 107),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u56 (R u52 Z2667 52) 56),(R Z6996 u28 28),(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩⟩,⟨⟨(R u76 Z586 76),Z3878,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1232 u120 120),(R Z5109 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z1951,(R Z5812 u107 107),Z1951,Z1951⟩,⟨(R u57 Z2933 57),Z7400,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3352,(R Z7737 u28 28),(R u65 Z26 65)⟩,⟨Z758,Z4326,Z758,Z758⟩,⟨Z1558,(R Z5321 u90 90),Z1558,Z1558⟩,⟨Z2250,Z6723,Z2250,Z2250⟩⟩,⟨⟨Z270,Z3563,Z270,Z270⟩,⟨Z938,(R Z4603 u107 107),Z938,Z938⟩,⟨(R u65 Z1704 65),Z5482,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,Z6865,Z2507,Z2507⟩⟩,⟨⟨(R u1 Z389 1),Z3739,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1114,Z4991,Z1114,Z1114⟩,⟨Z1846,Z5656,Z1846,Z1846⟩,⟨(R u56 (R u52 Z2685 52) 56),Z7174,(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩⟩,⟨⟨Z609,(R Z4086 u107 107),Z609,Z609⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5140 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u7 Z1981 7),Z5853,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),Z7461,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3412,Z7799,(R u1 Z42 1)⟩,⟨(R u76 Z796 76),Z4403,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u127 Z1592 127),(R Z5361 u90 90),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2297,Z6749,Z2297,Z2297⟩⟩,⟨⟨(R u7 Z304 7),Z3609,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z976,Z4644,Z976,Z976⟩,⟨Z1751,Z5521,Z1751,Z1751⟩,⟨Z2560,Z6892,Z2560,Z2560⟩⟩,⟨⟨Z457,Z3801,Z457,Z457⟩,⟨(R u7 Z1141 7),Z5040,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1874,Z5693,Z1874,Z1874⟩,⟨(R Z2766 u125 125),(R Z7253 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z650,(R Z4138 u84 84),Z650,Z650⟩,⟨Z1377,(R Z5173 u84 84),Z1377,Z1377⟩,⟨(R Z2024 u111 111),Z6083,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7577,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3451,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z845 65),Z4463,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1638,(R Z5401 u90 90),Z1638,Z1638⟩,⟨(R u62 Z2362 62),Z6788,(R u62 Z2362 62),(R u62 Z2362 62)⟩⟩,⟨⟨(R u71 Z325 71),Z3644,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1047,Z4687,Z1047,Z1047⟩,⟨Z1789,Z5570,Z1789,Z1789⟩,⟨(R u52 Z2623 52),Z6941,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u76 Z525 76),Z3837,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1182,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1182,Z1182⟩,⟨Z1914,Z5738,Z1914,Z1914⟩,⟨(R u56 Z2832 56),Z7326,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4184 u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u76 Z1439 76),Z5218,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2078,(R Z6411 u28 28),Z2078,Z2078⟩,⟨(R u126 Z3201 126),Z7613,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3319,(R Z7692 u28 28),(R u1 Z14 1)⟩,⟨(R u7 Z719 7),(R Z4266 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1499 u125 125),Z5288,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6673,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3517,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z909,Z4526,Z909,Z909⟩,⟨(R u1 Z1666 1),Z5447,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2477 u64 64),Z6835,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z3696,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1088,(R Z4945 u90 90),Z1088,Z1088⟩,⟨(R u52 Z1828 52),Z5626,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u56 (R u52 Z2672 52) 56),(R Z7097 u28 28),(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩⟩,⟨⟨(R u76 Z590 76),Z3947,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u57 Z1239 57),(R Z5120 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1957,Z5821,Z1957,Z1957⟩,⟨(R u57 Z2939 57),Z7412,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,(R Z7744 u28 28),(R u65 Z30 65)⟩,⟨Z774,Z4340,Z774,Z774⟩,⟨Z1574,(R (R Z5331 u90 90) u107 107),Z1574,Z1574⟩,⟨(R (R Z2268 u12 12) u42 42),Z6727,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩⟩,⟨⟨Z287,Z3569,Z287,Z287⟩,⟨Z943,(R Z4614 u107 107),Z943,Z943⟩,⟨(R Z1733 u42 42),Z5488,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u57 Z2524 57),Z6870,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u65 Z415 65),Z3753,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1121,Z4998,Z1121,Z1121⟩,⟨Z1853,(R Z5674 u107 107),Z1853,Z1853⟩,⟨(R Z2740 u54 54),(R Z7192 u28 28),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z621,Z4103,Z621,Z621⟩,⟨Z1355,(R Z5146 u84 84),Z1355,Z1355⟩,⟨(R u7 Z1990 7),Z5977,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7491 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3422,Z7826,(R u65 Z62 65)⟩,⟨Z800,Z4416,Z800,Z800⟩,⟨(R u127 Z1598 127),(R Z5369 u90 90),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2316,Z6759,Z2316,Z2316⟩⟩,⟨⟨(R u7 Z309 7),Z3614,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u52 Z983 52),Z4655,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u106 Z1755 106),Z5526,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2592,Z6896,Z2592,Z2592⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z3808,(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R u7 Z1148 7),Z5049,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1885,Z5700,Z1885,Z1885⟩,⟨(R Z2771 u125 125),Z7274,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z654,(R (R Z4154 u84 84) u107 107),Z654,Z654⟩,⟨Z1385,(R Z5179 u84 84),Z1385,Z1385⟩,⟨(R u56 Z2042 56),Z6245,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u52 Z3079 52),Z7582,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3456,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z853 65),(R Z4480 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1642,(R Z5410 u90 90),Z1642,Z1642⟩,⟨Z2403,Z6795,Z2403,Z2403⟩⟩,⟨⟨(R u71 Z329 71),Z3651,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1054,Z4704,Z1054,Z1054⟩,⟨Z1797,Z5582,Z1797,Z1797⟩,⟨Z2651,(R Z6961 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u76 Z574 76),Z3859,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u56 Z1191 56),(R (R Z5083 u84 84) u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z1922,Z5748,Z1922,Z1922⟩,⟨Z2863,Z7338,Z2863,Z2863⟩⟩,⟨⟨Z683,Z4203,Z683,Z683⟩,⟨Z1464,Z5245,Z1464,Z1464⟩,⟨(R Z2082 u120 120),Z6469,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u127 Z3244 127),Z7623,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3325,Z7698,(R u1 Z18 1)⟩,⟨(R u7 Z725 7),(R Z4288 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1541 126),Z5296,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2196,Z6715,Z2196,Z2196⟩⟩,⟨⟨Z247,Z3524,Z247,Z247⟩,⟨(R (R Z914 u84 84) u90 90),Z4536,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u65 Z1689 65),Z5459,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2497,(R Z6843 u28 28),Z2497,Z2497⟩⟩,⟨⟨(R u71 Z365 71),Z3726,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4955,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u52 Z1832 52),Z5634,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u56 (R u52 Z2677 52) 56),(R Z7130 u28 28),(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩⟩,⟨⟨(R u76 Z594 76),Z4055,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u57 Z1248 57),(R Z5127 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1966,Z5828,Z1966,Z1966⟩,⟨(R u57 Z2945 57),Z7418,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3376,(R Z7753 u28 28),(R u65 Z34 65)⟩,⟨(R Z783 u12 12),Z4356,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u127 Z1583 127),(R Z5345 u90 90),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u106 Z2282 106),Z6737,(R u106 Z2282 106),(R u106 Z2282 106)⟩⟩,⟨⟨Z293,Z3579,Z293,Z293⟩,⟨(R Z964 u84 84),Z4624,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1738 u42 42),Z5494,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u121 Z2541 121),Z6884,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u65 Z424 65),Z3758,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1126,Z5006,Z1126,Z1126⟩,⟨Z1862,Z5680,Z1862,Z1862⟩,⟨Z2748,(R Z7217 u28 28),Z2748,Z2748⟩⟩,⟨⟨Z631,Z4114,Z631,Z631⟩,⟨Z1368,(R (R Z5160 u84 84) u107 107),Z1368,Z1368⟩,⟨(R u7 Z1996 7),Z6029,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3021 57),(R Z7519 u111 111),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3428,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z804,Z4443,Z804,Z804⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5388 u90 90) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z6768,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z3618,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1023,Z4660,Z1023,Z1023⟩,⟨Z1761,Z5534,Z1761,Z1761⟩,⟨(R (R Z2607 u116 116) u122 122),Z6918,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z3824,(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R u71 Z1163 71),(R Z5062 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1897,Z5725,Z1897,Z1897⟩,⟨(R u126 Z2815 126),Z7307,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z663,(R Z4167 u84 84),Z663,Z663⟩,⟨Z1389,(R Z5188 u84 84),Z1389,Z1389⟩,⟨Z2057,(R Z6281 u111 111),Z2057,Z2057⟩,⟨(R Z3120 u122 122),(R Z7590 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3471,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z864,Z4490,Z864,Z864⟩,⟨Z1649,Z5425,Z1649,Z1649⟩,⟨Z2423,Z6809,Z2423,Z2423⟩⟩,⟨⟨(R u71 Z333 71),Z3666,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1062,(R Z4907 u84 84),Z1062,Z1062⟩,⟨(R Z1816 u107 107),Z5591,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2657,(R Z6972 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u76 Z578 76),Z3864,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u56 Z1200 56),(R (R Z5093 u84 84) u107 107),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z1928,(R Z5796 u107 107),Z1928,Z1928⟩,⟨(R u127 Z2868 127),(R Z7353 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z692,(R Z4218 u107 107),Z692,Z692⟩,⟨(R Z1472 u30 30),Z5251,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2102 57),(R Z6495 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7635,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 (R u126 Z3293 126) 127),(R Z7647 u28 28),(R u1 Z5 1)⟩,⟨(R Z704 u110 110),Z4239,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1485,Z5261,Z1485,Z1485⟩,⟨(R u121 Z2128 121),(R Z6543 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩⟩,⟨⟨(R u76 Z185 76),Z3498,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z877,Z4499,Z877,Z877⟩,⟨Z1654,Z5435,Z1654,Z1654⟩,⟨Z2459,Z6820,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z338 7),Z3675,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1073,(R Z4914 u84 84),Z1073,Z1073⟩,⟨(R u52 Z1821 52),Z5600,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2663 u116 116),(R Z6982 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u76 Z583 76),Z3875,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1229 u84 84),(R Z5103 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z1948 u54 54),(R Z5803 u107 107),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u56 Z2888 56),Z7383,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3339,Z7714,(R u65 Z23 65)⟩,⟨(R u71 Z745 71),(R Z4307 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1554,(R Z5315 u90 90),Z1554,Z1554⟩,⟨Z2242,Z6720,Z2242,Z2242⟩⟩,⟨⟨Z267,Z3534,Z267,Z267⟩,⟨Z926,(R Z4590 u107 107),Z926,Z926⟩,⟨(R u65 Z1700 65),(R Z5476 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2503 u110 110) u111 111),Z6858,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩⟩,⟨⟨(R u71 Z370 71),Z3735,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1108,Z4967,Z1108,Z1108⟩,⟨(R u52 Z1837 52),Z5648,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2682 52),(R Z7155 u111 111),(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨Z599,Z4074,Z599,Z599⟩,⟨(R u121 Z1280 121),(R Z5133 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z1975 u110 110),Z5841,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2956 121),(R Z7445 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3386,Z7777,(R u1 Z39 1)⟩,⟨(R u76 Z791 76),Z4376,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u127 Z1589 127),(R Z5356 u90 90),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u76 Z2287 76),Z6743,(R u76 Z2287 76),(R u76 Z2287 76)⟩⟩,⟨⟨Z298,Z3595,Z298,Z298⟩,⟨Z971,Z4641,Z971,Z971⟩,⟨(R u106 Z1746 106),Z5504,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 Z2550 121),Z6889,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z436,Z3763,Z436,Z436⟩,⟨(R u7 Z1135 7),Z5030,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1870 u116 116),Z5688,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2758,Z7242,Z2758,Z2758⟩⟩,⟨⟨Z646,(R (R Z4127 u84 84) u90 90),Z646,Z646⟩,⟨Z1374,(R Z5168 u84 84),Z1374,Z1374⟩,⟨(R u71 Z2016 71),Z6059,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7567,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3446,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u1 Z823 1),Z4452,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1634,(R Z5397 u90 90),Z1634,Z1634⟩,⟨(R u62 Z2351 62),Z6780,(R u62 Z2351 62),(R u62 Z2351 62)⟩⟩,⟨⟨(R u71 Z321 71),Z3635,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1041,Z4675,Z1041,Z1041⟩,⟨Z1779,Z5560,Z1779,Z1779⟩,⟨Z2613,Z6925,Z2613,Z2613⟩⟩,⟨⟨(R Z518 u12 12),Z3831,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u71 Z1172 71),(R Z5071 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1905,Z5733,Z1905,Z1905⟩,⟨(R u56 Z2826 56),Z7320,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4175 u84 84),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u76 Z1426 76),Z5215,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2071,Z6357,Z2071,Z2071⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7596 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u126 Z3306 126),Z7674,(R u1 Z11 1)⟩,⟨(R u7 Z713 7),(R Z4256 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1496 u125 125),(R Z5283 u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u106 Z2177 106),Z6633,(R u106 Z2177 106),(R u106 Z2177 106)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3505,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z884,Z4508,Z884,Z884⟩,⟨Z1658,Z5441,Z1658,Z1658⟩,⟨Z2469,Z6831,Z2469,Z2469⟩⟩,⟨⟨(R u7 Z342 7),Z3690,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1077,Z4935,Z1077,Z1077⟩,⟨Z1825,(R Z5619 u107 107),Z1825,Z1825⟩,⟨(R u52 Z2668 52),(R (R Z6998 u28 28) u111 111),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u76 Z587 76),Z3879,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5113 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z1953,Z5817,Z1953,Z1953⟩,⟨(R u57 Z2935 57),Z7404,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3353,(R Z7741 u28 28),(R u65 Z27 65)⟩,⟨Z761,Z4328,Z761,Z761⟩,⟨Z1559,(R Z5323 u90 90),Z1559,Z1559⟩,⟨Z2259,Z6724,Z2259,Z2259⟩⟩,⟨⟨Z271,Z3564,Z271,Z271⟩,⟨Z940,(R Z4607 u107 107),Z940,Z940⟩,⟨Z1706,Z5483,Z1706,Z1706⟩,⟨(R u57 Z2509 57),(R Z6866 u111 111),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u1 Z392 1),Z3741,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1116,(R Z4993 u107 107),Z1116,Z1116⟩,⟨Z1848,Z5659,Z1848,Z1848⟩,⟨Z2719,Z7176,Z2719,Z2719⟩⟩,⟨⟨Z615,Z4092,Z615,Z615⟩,⟨(R Z1312 u28 28),(R Z5141 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u7 Z1984 7),Z5855,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),Z7469,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3413,Z7819,(R u1 Z43 1)⟩,⟨(R u76 Z797 76),Z4407,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u127 Z1594 127),(R (R Z5364 u90 90) u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2304,(R Z6754 u28 28),Z2304,Z2304⟩⟩,⟨⟨(R u7 Z305 7),Z3610,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u52 Z977 52),Z4649,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u106 Z1752 106),(R Z5523 u107 107),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u52 Z2564 52),Z6893,(R u52 Z2564 52),(R u52 Z2564 52)⟩⟩,⟨⟨(R Z461 u12 12),Z3803,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u7 Z1143 7),Z5042,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1876,Z5694,Z1876,Z1876⟩,⟨(R Z2767 u125 125),(R (R Z7254 u28 28) u111 111),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z651,(R Z4142 u84 84),Z651,Z651⟩,⟨Z1379,(R Z5174 u84 84),Z1379,Z1379⟩,⟨Z2030,(R Z6131 u28 28),Z2030,Z2030⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7578 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3452,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z847 65),Z4464,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1639,(R Z5403 u90 90),Z1639,Z1639⟩,⟨(R u62 Z2364 62),Z6789,(R u62 Z2364 62),(R u62 Z2364 62)⟩⟩,⟨⟨(R u71 Z326 71),Z3645,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1049,Z4688,Z1049,Z1049⟩,⟨Z1790,Z5573,Z1790,Z1790⟩,⟨Z2629,(R Z6949 u28 28),Z2629,Z2629⟩⟩,⟨⟨Z531,Z3841,Z531,Z531⟩,⟨Z1183,(R (R Z5080 u84 84) u90 90),Z1183,Z1183⟩,⟨Z1919,Z5739,Z1919,Z1919⟩,⟨Z2838,Z7332,Z2838,Z2838⟩⟩,⟨⟨Z679,(R Z4191 u90 90),Z679,Z679⟩,⟨(R (R Z1442 u84 84) u90 90),Z5220,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2079 u120 120),(R Z6437 u111 111),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3203 126),Z7614,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3321,(R Z7693 u28 28),(R u1 Z15 1)⟩,⟨(R u7 Z720 7),(R (R Z4278 u90 90) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1530 126),Z5290,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6675,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3519,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),Z4527,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u1 Z1672 1),Z5452,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2478 u64 64),(R Z6836 u111 111),(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z3716,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4946 u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1829,Z5628,Z1829,Z1829⟩,⟨(R u56 (R u52 Z2673 52) 56),Z7100,(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩⟩,⟨⟨(R u76 Z591 76),Z3955,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u57 Z1242 57),(R Z5121 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1960,Z5823,Z1960,Z1960⟩,⟨(R u57 Z2941 57),(R Z7413 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3372,(R Z7749 u28 28),(R u65 Z31 65)⟩,⟨Z778,Z4344,Z778,Z778⟩,⟨(R Z1577 u63 63),(R Z5336 u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u106 Z2279 106),(R Z6728 u111 111),(R u106 Z2279 106),(R u106 Z2279 106)⟩⟩,⟨⟨Z289,Z3570,Z289,Z289⟩,⟨Z954,(R Z4615 u107 107),Z954,Z954⟩,⟨(R Z1734 u42 42),Z5489,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u57 Z2525 57),Z6874,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u65 Z418 65),Z3754,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1123,Z5000,Z1123,Z1123⟩,⟨Z1855,(R Z5675 u107 107),Z1855,Z1855⟩,⟨(R Z2741 u54 54),Z7195,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z625,Z4107,Z625,Z625⟩,⟨Z1358,(R (R Z5157 u84 84) u107 107),Z1358,Z1358⟩,⟨(R u7 Z1992 7),(R Z5991 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7502 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3424,(R Z7827 u111 111),(R u65 Z63 65)⟩,⟨(R u76 Z801 76),Z4422,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1600,(R Z5371 u90 90),Z1600,Z1600⟩,⟨Z2318,Z6760,Z2318,Z2318⟩⟩,⟨⟨(R u7 Z312 7),Z3615,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u52 Z986 52),Z4656,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u106 Z1756 106),Z5527,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2593,Z6897,Z2593,Z2593⟩⟩,⟨⟨(R u106 Z473 106),Z3809,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u7 Z1149 7),Z5052,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1893,Z5703,Z1893,Z1893⟩,⟨(R u126 Z2803 126),Z7283,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z656,(R Z4160 u84 84),Z656,Z656⟩,⟨Z1386,(R Z5181 u84 84),Z1386,Z1386⟩,⟨(R u56 Z2044 56),(R Z6255 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7585 u111 111),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3458,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z854 65),Z4482,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1643,(R Z5413 u90 90),Z1643,Z1643⟩,⟨Z2405,(R Z6796 u28 28),Z2405,Z2405⟩⟩,⟨⟨(R u71 Z330 71),Z3661,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1056,Z4713,Z1056,Z1056⟩,⟨(R Z1813 u107 107),Z5587,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2652,Z6964,Z2652,Z2652⟩⟩,⟨⟨(R u76 Z575 76),Z3860,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1193,(R (R Z5084 u84 84) u90 90),Z1193,Z1193⟩,⟨Z1923,(R Z5790 u107 107),Z1923,Z1923⟩,⟨Z2864,(R Z7340 u111 111),Z2864,Z2864⟩⟩,⟨⟨Z684,Z4206,Z684,Z684⟩,⟨(R Z1469 u30 30),Z5247,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2083,Z6471,Z2083,Z2083⟩,⟨(R u127 Z3246 127),Z7626,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3326,Z7699,(R u65 Z19 65)⟩,⟨(R u71 Z733 71),(R Z4291 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1542 126),Z5298,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2198,Z6716,Z2198,Z2198⟩⟩,⟨⟨Z261,Z3527,Z261,Z261⟩,⟨(R Z915 u90 90),Z4539,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u65 Z1692 65),Z5462,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2498,(R Z6844 u28 28),Z2498,Z2498⟩⟩,⟨⟨(R u71 Z366 71),Z3727,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1103,Z4959,Z1103,Z1103⟩,⟨Z1833,Z5636,Z1833,Z1833⟩,⟨(R u56 (R u52 Z2678 52) 56),Z7145,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4058 u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u121 Z1274 121),(R (R Z5129 u84 84) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1969,Z5830,Z1969,Z1969⟩,⟨(R u57 Z2946 57),(R Z7420 u111 111),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨Z35,Z3380,(R Z7754 u28 28),Z35⟩,⟨(R u76 Z785 76),Z4362,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1584,(R Z5350 u90 90),Z1584,Z1584⟩,⟨(R u106 (R u76 Z2283 76) 106),(R Z6738 u28 28),(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩⟩,⟨⟨Z294,Z3589,Z294,Z294⟩,⟨(R Z966 u84 84),Z4626,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 Z1740 106),Z5495,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u121 Z2542 121),Z6885,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u65 Z427 65),Z3759,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1127,Z5010,Z1127,Z1127⟩,⟨(R Z1865 u116 116),Z5682,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2749,Z7220,Z2749,Z2749⟩⟩,⟨⟨Z632,Z4115,Z632,Z632⟩,⟨Z1369,(R (R Z5163 u84 84) u107 107),Z1369,Z1369⟩,⟨(R u7 Z1997 7),Z6031,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),(R Z7525 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3430,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z808,Z4446,Z808,Z808⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5390 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z6770,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z3619,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1025,Z4665,Z1025,Z1025⟩,⟨Z1765,Z5535,Z1765,Z1765⟩,⟨(R (R Z2608 u116 116) u122 122),Z6919,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u106 Z484 106),Z3825,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u71 Z1165 71),(R (R Z5064 u84 84) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1899,Z5726,Z1899,Z1899⟩,⟨(R u126 Z2816 126),Z7308,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z665,(R Z4168 u84 84),Z665,Z665⟩,⟨Z1390,(R Z5196 u90 90),Z1390,Z1390⟩,⟨Z2058,Z6305,Z2058,Z2058⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7591 u28 28),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3472,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z866,Z4491,Z866,Z866⟩,⟨Z1650,Z5429,Z1650,Z1650⟩,⟨(R Z2425 u63 63),Z6811,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨Z334,Z3668,Z334,Z334⟩,⟨Z1064,(R Z4909 u84 84),Z1064,Z1064⟩,⟨(R Z1817 u107 107),Z5592,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2658,Z6975,Z2658,Z2658⟩⟩,⟨⟨(R u76 Z579 76),Z3866,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u56 Z1202 56),(R Z5095 u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z1931,(R Z5797 u107 107),Z1931,Z1931⟩,⟨(R u127 Z2869 127),(R Z7356 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z700 u110 110),Z4227,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1475,Z5252,Z1475,Z1475⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6497,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),Z7636,(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 (R u126 Z3294 126) 127),Z7668,(R u1 Z6 1)⟩,⟨Z705,Z4247,Z705,Z705⟩,⟨Z1487,Z5266,Z1487,Z1487⟩,⟨(R u106 Z2164 106),(R Z6551 u28 28),(R u106 Z2164 106),(R u106 Z2164 106)⟩⟩,⟨⟨(R Z190 u84 84),Z3500,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z879,Z4505,Z879,Z879⟩,⟨Z1655,Z5436,Z1655,Z1655⟩,⟨Z2461,Z6822,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z339 7),Z3677,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1074,(R Z4915 u84 84),Z1074,Z1074⟩,⟨Z1822,Z5601,Z1822,Z1822⟩,⟨(R Z2664 u116 116),(R Z6993 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u76 Z584 76),Z3876,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5106 u84 84) u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z1949 u54 54),(R Z5805 u107 107),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u56 (R u52 Z2897 52) 56),Z7387,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3341,Z7723,(R u65 Z24 65)⟩,⟨(R u71 Z748 71),(R Z4308 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1555,(R (R Z5318 u90 90) u107 107),Z1555,Z1555⟩,⟨Z2247,(R Z6721 u28 28),Z2247,Z2247⟩⟩,⟨⟨Z268,Z3547,Z268,Z268⟩,⟨Z928,(R Z4594 u107 107),Z928,Z928⟩,⟨(R u65 Z1701 65),(R Z5479 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2504 u110 110) u111 111),Z6863,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩⟩,⟨⟨Z386,Z3737,Z386,Z386⟩,⟨Z1110,Z4977,Z1110,Z1110⟩,⟨(R u52 Z1838 52),(R Z5654 u107 107),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u56 (R u52 Z2683 52) 56),Z7158,(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩⟩,⟨⟨Z602,Z4076,Z602,Z602⟩,⟨(R Z1282 u90 90),(R Z5136 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z1976 u110 110),Z5845,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2957 121),(R Z7446 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3388,Z7787,(R u1 Z40 1)⟩,⟨Z794,Z4379,Z794,Z794⟩,⟨Z1590,(R Z5357 u90 90),Z1590,Z1590⟩,⟨(R u76 Z2288 76),Z6744,(R u76 Z2288 76),(R u76 Z2288 76)⟩⟩,⟨⟨(R u7 Z302 7),Z3596,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z973,Z4642,Z973,Z973⟩,⟨(R u106 Z1749 106),Z5509,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u121 Z2551 121),Z6890,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z440,Z3778,Z440,Z440⟩,⟨(R u7 Z1137 7),Z5034,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1871,Z5689,Z1871,Z1871⟩,⟨Z2761,(R Z7248 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z647,(R Z4131 u84 84),Z647,Z647⟩,⟨Z1375,(R Z5170 u84 84),Z1375,Z1375⟩,⟨(R u71 Z2019 71),(R Z6063 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),(R Z7568 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨Z88,Z3447,Z88,Z88⟩,⟨(R u65 Z840 65),Z4455,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1635,(R Z5398 u90 90),Z1635,Z1635⟩,⟨(R u62 Z2356 62),Z6782,(R u62 Z2356 62),(R u62 Z2356 62)⟩⟩,⟨⟨(R u71 Z322 71),Z3641,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1044,Z4679,Z1044,Z1044⟩,⟨Z1787,Z5562,Z1787,Z1787⟩,⟨(R u52 Z2619 52),Z6926,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨Z519,Z3832,Z519,Z519⟩,⟨(R u71 Z1174 71),(R (R Z5075 u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1908,Z5734,Z1908,Z1908⟩,⟨(R u56 Z2828 56),(R Z7322 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4182 u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1427,Z5216,Z1427,Z1427⟩,⟨Z2074,Z6359,Z2074,Z2074⟩,⟨(R u62 Z3182 62),Z7605,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3317,(R Z7690 u28 28),(R u1 Z12 1)⟩,⟨(R u7 Z714 7),(R Z4258 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1497 u125 125),Z5285,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6641 u111 111),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3506,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z887,Z4523,Z887,Z887⟩,⟨Z1659,(R Z5445 u107 107),Z1659,Z1659⟩,⟨Z2472,Z6832,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z343 7),Z3691,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1079,(R Z4940 u90 90),Z1079,Z1079⟩,⟨(R u52 Z1826 52),(R Z5623 u107 107),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2669 52),Z7017,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u76 Z588 76),Z3881,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5115 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z1954,Z5818,Z1954,Z1954⟩,⟨(R u57 Z2936 57),Z7407,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3355,(R Z7742 u28 28),(R u65 Z28 65)⟩,⟨Z768,(R Z4336 u107 107),Z768,Z768⟩,⟨Z1564,(R Z5325 u90 90),Z1564,Z1564⟩,⟨(R (R Z2264 u12 12) u42 42),Z6725,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩⟩,⟨⟨Z284,Z3566,Z284,Z284⟩,⟨Z941,(R Z4608 u107 107),Z941,Z941⟩,⟨Z1712,Z5484,Z1712,Z1712⟩,⟨(R u57 Z2512 57),Z6868,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u1 Z396 1),Z3750,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1118,Z4994,Z1118,Z1118⟩,⟨Z1849,Z5661,Z1849,Z1849⟩,⟨Z2735,(R Z7178 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z618,Z4099,Z618,Z618⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5142 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u7 Z1986 7),Z5858,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7479,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3415,Z7822,(R u1 Z44 1)⟩,⟨Z798,Z4414,Z798,Z798⟩,⟨(R u127 Z1595 127),(R Z5365 u90 90),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2310,Z6755,Z2310,Z2310⟩⟩,⟨⟨(R u7 Z306 7),Z3611,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u52 Z980 52),Z4650,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u106 Z1753 106),Z5524,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u52 Z2576 52),Z6894,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z3805,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u7 Z1145 7),Z5043,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1877,Z5696,Z1877,Z1877⟩,⟨(R Z2769 u125 125),Z7258,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z652,(R Z4144 u84 84),Z652,Z652⟩,⟨Z1381,(R Z5176 u84 84),Z1381,Z1381⟩,⟨(R u56 Z2038 56),(R Z6195 u28 28),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z3059 121),Z7579,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3454,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z849 65),Z4470,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1640,(R Z5404 u90 90),Z1640,Z1640⟩,⟨(R u62 Z2368 62),Z6793,(R u62 Z2368 62),(R u62 Z2368 62)⟩⟩,⟨⟨(R u71 Z327 71),Z3647,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1051,Z4695,Z1051,Z1051⟩,⟨Z1791,Z5575,Z1791,Z1791⟩,⟨Z2632,(R Z6956 u111 111),Z2632,Z2632⟩⟩,⟨⟨(R Z545 u107 107),Z3854,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1184,(R (R Z5081 u84 84) u90 90),Z1184,Z1184⟩,⟨Z1920,Z5741,Z1920,Z1920⟩,⟨(R Z2851 u63 63),(R Z7333 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z680,Z4196,Z680,Z680⟩,⟨Z1447,Z5233,Z1447,Z1447⟩,⟨(R Z2080 u120 120),Z6449,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3208 126),Z7617,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3322,(R (R Z7694 u28 28) u111 111),(R u1 Z16 1)⟩,⟨(R u7 Z722 7),(R Z4282 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1535 126),Z5292,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z6705 u111 111),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3521,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z912 u84 84) u90 90),Z4531,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u1 Z1677 1),Z5456,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2479 u64 64),(R Z6840 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z3719,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4947 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u52 Z1830 52),Z5630,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2675 52),Z7101,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u76 Z592 76),Z3966,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u57 Z1244 57),(R Z5122 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1962,Z5824,Z1962,Z1962⟩,⟨(R u57 Z2942 57),Z7416,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3373,(R Z7750 u28 28),(R u65 Z32 65)⟩,⟨(R Z779 u12 12),Z4350,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1578 u63 63),(R Z5338 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u106 Z2280 106),Z6731,(R u106 Z2280 106),(R u106 Z2280 106)⟩⟩,⟨⟨Z290,Z3572,Z290,Z290⟩,⟨Z958,(R Z4616 u107 107),Z958,Z958⟩,⟨Z1735,Z5490,Z1735,Z1735⟩,⟨(R u121 Z2535 121),(R Z6875 u111 111),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3756,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1124,Z5004,Z1124,Z1124⟩,⟨Z1857,(R Z5676 u107 107),Z1857,Z1857⟩,⟨(R Z2743 u54 54),Z7197,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨Z628,Z4108,Z628,Z628⟩,⟨(R Z1363 u28 28),(R (R Z5158 u84 84) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u7 Z1993 7),Z6001,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,(R Z7512 u28 28),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3425,(R Z7834 u111 111),(R u65 Z64 65)⟩,⟨(R u76 Z802 76),Z4427,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1606,(R (R Z5384 u90 90) u107 107),Z1606,Z1606⟩,⟨Z2320,Z6764,Z2320,Z2320⟩⟩,⟨⟨(R u7 Z314 7),Z3616,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u52 Z989 52),Z4658,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1757,Z5528,Z1757,Z1757⟩,⟨Z2596,(R Z6898 u111 111),Z2596,Z2596⟩⟩,⟨⟨(R u76 Z477 76),Z3822,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u71 Z1158 71),(R (R Z5057 u84 84) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1894,(R Z5719 u107 107),Z1894,Z1894⟩,⟨(R u126 Z2806 126),Z7295,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z657,(R Z4162 u84 84),Z657,Z657⟩,⟨Z1387,(R Z5183 u84 84),Z1387,Z1387⟩,⟨(R u56 Z2047 56),Z6265,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7588 u28 28),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3469,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z856 65),Z4486,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1644,Z5419,Z1644,Z1644⟩,⟨Z2412,Z6807,Z2412,Z2412⟩⟩,⟨⟨(R u71 Z331 71),Z3663,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1058,Z4715,Z1058,Z1058⟩,⟨Z1814,(R Z5589 u107 107),Z1814,Z1814⟩,⟨Z2655,Z6965,Z2655,Z2655⟩⟩,⟨⟨(R u76 Z576 76),Z3861,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u56 Z1195 56),(R (R Z5086 u84 84) u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z1924,(R Z5791 u107 107),Z1924,Z1924⟩,⟨(R u127 Z2865 127),Z7344,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z686,Z4208,Z686,Z686⟩,⟨(R Z1470 u30 30),(R Z5249 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2095 57),Z6473,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 Z3255 127),(R Z7633 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3333,Z7705,(R u65 Z20 65)⟩,⟨(R u71 Z736 71),(R Z4295 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1546 126),Z5301,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2200,Z6717,Z2200,Z2200⟩⟩,⟨⟨Z263,Z3530,Z263,Z263⟩,⟨(R (R Z916 u84 84) u90 90),Z4545,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u65 Z1694 65),(R Z5473 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2500,Z6849,Z2500,Z2500⟩⟩,⟨⟨(R u71 Z367 71),Z3729,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1105,Z4960,Z1105,Z1105⟩,⟨(R u52 Z1834 52),Z5639,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u56 (R u52 Z2679 52) 56),Z7148,(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4060 u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u121 Z1276 121),(R Z5130 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z1971 u110 110),Z5833,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2947 57),Z7427,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3382,(R Z7759 u28 28),(R u1 Z36 1)⟩,⟨Z787,Z4363,Z787,Z787⟩,⟨Z1585,(R Z5352 u90 90),Z1585,Z1585⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6740,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩⟩,⟨⟨Z295,Z3591,Z295,Z295⟩,⟨(R Z967 u84 84),Z4628,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1741,Z5497,Z1741,Z1741⟩,⟨(R u121 Z2544 121),Z6886,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u65 Z428 65),Z3760,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1128,(R Z5023 u107 107),Z1128,Z1128⟩,⟨Z1866,Z5683,Z1866,Z1866⟩,⟨Z2751,(R Z7228 u28 28),Z2751,Z2751⟩⟩,⟨⟨Z635,Z4116,Z635,Z635⟩,⟨Z1370,(R Z5165 u84 84),Z1370,Z1370⟩,⟨(R u71 Z2007 71),Z6047,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3032 57),(R (R Z7528 u28 28) u111 111),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3441,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z811,Z4447,Z811,Z811⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5391 u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z6772,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z3620,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1028,Z4666,Z1028,Z1028⟩,⟨Z1767,Z5540,Z1767,Z1767⟩,⟨(R (R Z2610 u116 116) u122 122),Z6920,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z493,Z3827,Z493,Z493⟩,⟨(R u71 Z1167 71),(R Z5065 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1900,Z5728,Z1900,Z1900⟩,⟨(R u126 Z2818 126),Z7309,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z667,(R Z4170 u84 84),Z667,Z667⟩,⟨Z1391,(R (R Z5199 u90 90) u107 107),Z1391,Z1391⟩,⟨Z2061,Z6307,Z2061,Z2061⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7592 u28 28),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨Z164,Z3488,Z164,Z164⟩,⟨Z869,Z4494,Z869,Z869⟩,⟨Z1651,Z5431,Z1651,Z1651⟩,⟨(R Z2426 u63 63),Z6813,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u7 Z335 7),Z3670,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1067,(R Z4910 u84 84),Z1067,Z1067⟩,⟨Z1818,Z5593,Z1818,Z1818⟩,⟨(R Z2660 u116 116),Z6976,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u76 Z580 76),Z3868,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1203,(R Z5096 u84 84),Z1203,Z1203⟩,⟨Z1937,(R Z5798 u107 107),Z1937,Z1937⟩,⟨(R Z2874 u120 120),(R Z7357 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z701 u110 110),Z4231,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1476,Z5254,Z1476,Z1476⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6509,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),Z7637,(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40545 ok40545)
