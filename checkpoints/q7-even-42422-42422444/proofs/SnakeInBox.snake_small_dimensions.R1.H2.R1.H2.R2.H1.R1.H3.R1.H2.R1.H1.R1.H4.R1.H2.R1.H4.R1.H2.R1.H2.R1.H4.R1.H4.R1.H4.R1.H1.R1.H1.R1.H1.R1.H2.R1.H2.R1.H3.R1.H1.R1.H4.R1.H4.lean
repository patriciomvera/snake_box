import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s31393 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100059182432267) (lf 90117) (lf 90117)) (node (lf 1035927981531652258) (lf 14228750388) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 127007083520195) (lf 1103489671985922086) (lf 127007083520195) (lf 127007083520195)) (node (lf 15906480301) (lf 7231916400593078714404) (lf 15906480301) (lf 15906480301))) (node (node (lf 9887652990688889487364) (lf 15034056715) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3154468903) (lf 1117015865104990262) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 693629115311538184) (lf 1695823) (lf 1695823)) (node (lf 2105581) (lf 130854232637528) (lf 2105581) (lf 2105581))) (node (node (lf 83572884127876) (lf 981890282084106264) (lf 83572884127876) (lf 83572884127876)) (node (lf 16577454263) (lf 123158188245056) (lf 16577454263) (lf 16577454263)) (node (lf 1549304248486395928) (lf 7674512144379207122956) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3440941)) (node (node (lf 14966579355) (lf 8486367059599694495788) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389089) (lf 136354476015736) (lf 106115691389089) (lf 106115691389089)) (node (lf 108203214755541699262988326) (lf 738671708655091732) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3391845))) (node (node (node (lf 873787397950750852) (lf 126453166161972) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 90067113590792198824411146) (lf 14630764596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259986953) (lf 134703329247300) (lf 57729259986953) (lf 57729259986953)) (node (lf 202317522337872) (lf 7231916401692590342182) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 1433745) (lf 14630764555) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 1008916280176607290) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 828753600028393480) (lf 14966972619) (lf 14966972619)) (lf 3195139)) (node (node (lf 18143619751945) (lf 1026937273474383896) (lf 18143619751945) (lf 18143619751945)) (node (lf 1414162721943142426) (lf 123159933681736) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101321375) (lf 6051252709085342334988) (lf 15101321375) (lf 15101321375)) (lf 3391803)) (node (node (lf 1008911880453079192) (lf 1035944474071318572) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9445602263833815416992) (lf 1103473177297993736) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8781695141208057757862) (lf 936849887495585812) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3482023))) (node (node (node (lf 11074117765) (lf 116560715268107) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 837769594705231926) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614601) (lf 1103512764549021776) (lf 114912455614601) (lf 114912455614601)) (node (lf 2023603) (lf 7674728331454972461094) (lf 2023603) (lf 2023603))) (node (node (lf 5435957257) (lf 7379472332187444281368) (lf 5435957257) (lf 5435957257)) (node (lf 105564995944592) (lf 119859250708538) (lf 105564995944592) (lf 105564995944592)) (node (lf 941365585509941392) (lf 792708307113869320) (lf 941365585509941392) (lf 941365585509941392)) (lf 3244301)) (node (node (lf 828750302635262088) (lf 900814488306352172) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 105565801365676) (lf 15034122444) (lf 105565801365676) (lf 105565801365676)) (node (lf 15369789635) (lf 8560036924712169029644) (lf 15369789635) (lf 15369789635)) (lf 3178821)) (node (node (lf 12013887651) (lf 116560446799924) (lf 12013887651) (lf 12013887651)) (node (lf 1459205866317692932) (lf 1103478675124649996) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 66527500738633) (lf 8560009910810986151962) (lf 66527500738633) (lf 66527500738633)) (lf 3408255))) (node (node (node (lf 110511187435657) (lf 116561118584896) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390243469) (lf 900819989488533558) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698537163) (lf 6124985639985762959368) (lf 14698537163) (lf 14698537163)) (node (lf 16712130743) (lf 8781541988576371720240) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812111379) (lf 6863008534118911098904) (lf 1812111379) (lf 1812111379)) (node (lf 169328347742228) (lf 900825487046672448) (lf 169328347742228) (lf 169328347742228)) (node (lf 134154714497172) (lf 891787498916200456) (lf 134154714497172) (lf 134154714497172)) (lf 3326241)) (node (node (lf 270349) (lf 8486322023603420708908) (lf 270349) (lf 270349)) (node (lf 105015911309487) (lf 136353133084792) (lf 105015911309487) (lf 105015911309487)) (node (lf 125909316706469) (lf 7674539170375017906196) (lf 125909316706469) (lf 125909316706469)) (lf 3342667)) (node (node (lf 125355399856260) (lf 900825483422728244) (lf 125355399856260) (lf 125355399856260)) (node (lf 117111747289221) (lf 1103478676466827296) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040960227) (lf 828753601639006240) (lf 16040960227) (lf 16040960227)) (lf 819749693805658123)))) (node (node (node (node (lf 548899) (lf 105562444922932) (lf 548899) (lf 548899)) (node (lf 3288653833) (lf 126457528238132) (lf 3288653833) (lf 3288653833)) (node (lf 15503843527) (lf 134701315194918) (lf 15503843527) (lf 15503843527)) (node (lf 7449927727) (lf 8560081973902582349860) (lf 7449927727) (lf 7449927727))) (node (node (lf 774698310208405636) (lf 14631469063) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449468967) (lf 1035927978309894198) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 720650713075810312) (lf 7449747535) (lf 7449747535)) (node (lf 1941693) (lf 8560226106682844512324) (lf 1941693) (lf 1941693))) (node (node (lf 116558232961156) (lf 981894680130682904) (lf 116558232961156) (lf 116558232961156)) (node (lf 136901614297241) (lf 119860459274312) (lf 136901614297241) (lf 136901614297241)) (node (lf 122060489244874) (lf 8781316788803793485836) (lf 122060489244874) (lf 122060489244874)) (lf 3375413)) (node (node (lf 1318945) (lf 954873083708637228) (lf 1318945) (lf 1318945)) (node (lf 106115557171377) (lf 125358956331108) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805726957799) (lf 7231871355800711905300) (lf 135805726957799) (lf 135805726957799)) (lf 3359079))) (node (node (node (lf 2483101701) (lf 837769590141796363) (lf 2483101701) (lf 2483101701)) (node (lf 102816082665643) (lf 15033417780) (lf 102816082665643) (lf 102816082665643)) (node (lf 57730333745221) (lf 134705745166440) (lf 57730333745221) (lf 57730333745221)) (node (lf 974947) (lf 8191147093527231856678) (lf 974947) (lf 974947))) (node (node (lf 1695883) (lf 126458870415371) (lf 1695883) (lf 1695883)) (node (lf 4362477613) (lf 116561924276282) (lf 4362477613) (lf 4362477613)) (node (lf 16040845519) (lf 7674593206973476683784) (lf 16040845519) (lf 16040845519)) (lf 3449251)) (node (node (lf 1261056276323049492) (lf 123159933288472) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 105015911276715) (lf 119860190232648) (lf 105015911276715) (lf 105015911276715)) (node (lf 141302345375905) (lf 7010483400919983849484) (lf 141302345375905) (lf 141302345375905)) (lf 3162431)) (node (node (lf 1335331) (lf 1026940573351444524) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 1103489669972656136) (lf 5033746499) (lf 5033746499)) (node (lf 1908841) (lf 7674728321559367811092) (lf 1908841) (lf 1908841)) (lf 3375481))) (node (node (node (lf 13221798021) (lf 123157785698362) (lf 13221798021) (lf 13221798021)) (node (lf 11068262641749675245580) (lf 981890284097372214) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 128106595131529) (lf 5460866824533992112136) (lf 128106595131529) (lf 128106595131529)) (node (lf 1108019663920054450) (lf 936839987864404006) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 9731940489) (lf 9150359763266782461976) (lf 9731940489) (lf 9731940489)) (node (lf 3959873587) (lf 123157785591866) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 882806691161735176) (lf 1728595) (lf 1728595)) (lf 3244303)) (node (node (lf 120409073868947) (lf 123156845461548) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956087) (lf 15034171596) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007331) (lf 855785093665898508) (lf 15504007331) (lf 15504007331)) (lf 3342661)) (node (node (lf 3557138469) (lf 1035927976698888244) (lf 3557138469) (lf 3557138469)) (node (lf 117111478853827) (lf 1103472078591655956) (lf 117111478853827) (lf 117111478853827)) (node (lf 991337) (lf 7453223280784909303834) (lf 991337) (lf 991337)) (lf 774702701744422923))) (node (node (node (lf 109961364447364) (lf 123158187737099) (lf 109961364447364) (lf 109961364447364)) (node (lf 103915460010125) (lf 1026932877441138742) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323595) (lf 7231790284410349322248) (lf 130306155323595) (lf 130306155323595)) (node (lf 2039929) (lf 936853188446388286) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 7084387477402337886232) (lf 12013707411) (lf 12013707411)) (node (lf 1396180759832092722) (lf 119860996079680) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 1827027) (lf 1044909887320686600) (lf 1827027) (lf 1827027)) (lf 3309863)) (node (node (lf 2214846491) (lf 918836590108164140) (lf 2214846491) (lf 2214846491)) (node (lf 864796144299262110) (lf 136354073313400) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 130307497435301) (lf 6272613642368306118676) (lf 130307497435301) (lf 130307497435301)) (lf 3342673)) (node (node (lf 3691372583) (lf 123158187737140) (lf 3691372583) (lf 3691372583)) (node (lf 7822338331541218279556) (lf 1103475378200330276) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040681643) (lf 1044936279357980704) (lf 16040681643) (lf 16040681643)) (lf 900814492802809900)))) (node (node (node (node (lf 1335429) (lf 14228217908) (lf 1335429) (lf 1335429)) (node (lf 7046832165) (lf 125358553464884) (lf 7046832165) (lf 7046832165)) (node (lf 48933166964805) (lf 1103489672657010736) (lf 48933166964805) (lf 48933166964805)) (node (lf 13503584176538181550126) (lf 936849888569327652) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 918828891447050372) (lf 136353669906443) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819243183) (lf 954868686601584698) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 6493992579054663139336) (lf 6375989319) (lf 6375989319)) (node (lf 1720444884563640382) (lf 1044943972181147718) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1302681) (lf 9150485864056349065240) (lf 1302681) (lf 1302681)) (node (lf 136351858475160) (lf 1117004871196672072) (lf 136351858475160) (lf 136351858475160)) (node (lf 999919527894007962) (lf 828747003226963980) (lf 999919527894007962) (lf 999919527894007962)) (lf 3506485)) (node (node (lf 123705863954585) (lf 116561924161580) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197695665) (lf 1117018066946818148) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805324288167) (lf 7453250299084138692628) (lf 135805324288167) (lf 135805324288167)) (lf 3539303))) (node (node (node (lf 2483200005) (lf 119858982379574) (lf 2483200005) (lf 2483200005)) (node (lf 12550774955) (lf 126452293746740) (lf 12550774955) (lf 12550774955)) (node (lf 48933703852041) (lf 134703328460868) (lf 48933703852041) (lf 48933703852041)) (node (lf 679987) (lf 891813892429758502) (lf 679987) (lf 679987))) (node (node (lf 927837191354318986) (lf 1035953267949748324) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 532529) (lf 123159530913850) (lf 532529) (lf 532529)) (node (lf 123709085573325) (lf 8781397851398063046664) (lf 123709085573325) (lf 123709085573325)) (lf 3383707)) (node (node (lf 12416393365) (lf 1117015863091724312) (lf 12416393365) (lf 12416393365)) (node (lf 855787295844221098) (lf 123158725115976) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1153045214564843680) (lf 720652912099065868) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3350935)) (node (node (lf 3422871587) (lf 123156846067756) (lf 3422871587) (lf 3422871587)) (node (lf 15235326147) (lf 134699301928968) (lf 15235326147) (lf 15235326147)) (node (lf 8121032807) (lf 6125039693076896153626) (lf 8121032807) (lf 8121032807)) (lf 3473785))) (node (node (node (lf 581639) (lf 1116994970222805003) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 864791192469504054) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044945627757707400) (lf 6124949611188743929864) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8523817079) (lf 882806693846089776) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715081) (lf 112160387006488) (lf 10805715081) (lf 10805715081)) (node (lf 12550824099) (lf 1116994970625966138) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 101164197281800) (lf 14295916691) (lf 14295916691)) (lf 3490067)) (node (node (lf 2214813717) (lf 94566456131628) (lf 2214813717) (lf 2214813717)) (node (lf 96111964126363120197550110) (lf 14631403646) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 57731139018789) (lf 6051225691885624573972) (lf 57731139018789) (lf 57731139018789)) (lf 3260743)) (node (node (lf 6778429477) (lf 112162668757044) (lf 6778429477) (lf 6778429477)) (node (lf 125908377182403) (lf 1103486372243030036) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108608659657) (lf 828755800259641370) (lf 128108608659657) (lf 128108608659657)) (lf 864774695634010123))) (node (node (node (lf 221195) (lf 105561572507659) (lf 221195) (lf 221195)) (node (lf 8707709976289488486540) (lf 116560447389750) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323589) (lf 8781316786604770230280) (lf 130306155323589) (lf 130306155323589)) (node (lf 206716307046488) (lf 936856486981271620) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1728659) (lf 981886983549173784) (lf 1728659) (lf 1728659)) (node (lf 12416639155) (lf 1117009268706312256) (lf 12416639155) (lf 12416639155)) (node (lf 2023647) (lf 6124985642184786214924) (lf 2023647) (lf 2023647)) (lf 3457321)) (node (node (lf 6375596059) (lf 8412553061706957799468) (lf 6375596059) (lf 6375596059)) (node (lf 35738356162593) (lf 136354475966584) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003074085041038983332) (lf 7305631310497920057364) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3293529)) (node (node (lf 100617059360931) (lf 112163608395828) (lf 100617059360931) (lf 100617059360931)) (node (lf 8412670172896167501956) (lf 1103490771363348516) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 130857723052202) (lf 747687704002871332) (lf 130857723052202) (lf 130857723052202)) (lf 123156845395979)))) (node (node (node (node (lf 1597579) (lf 15033524276) (lf 1597579) (lf 1597579)) (node (lf 1333122666856742920) (lf 15034171444) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 57729796874311) (lf 134701986283568) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944145) (lf 891802892078989348) (lf 7449944145) (lf 7449944145))) (node (node (lf 647215) (lf 125358956118027) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 9150449853951027707962) (lf 16040452267) (lf 16040452267)) (node (lf 14027448519) (lf 7305649318299359805448) (lf 14027448519) (lf 14027448519)) (lf 17249018049)) (node (node (lf 1499283) (lf 123158993764376) (lf 1499283) (lf 1499283)) (node (lf 34638576050203) (lf 1026937276695609416) (lf 34638576050203) (lf 34638576050203)) (node (lf 1576329145188204574) (lf 7453178237092054122508) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3424567)) (node (node (lf 123708011454617) (lf 112161729789996) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602264933595545776) (lf 1103463281693196296) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 127008828350631) (lf 792714904183635988) (lf 127008828350631) (lf 127008828350631)) (lf 3375473))) (node (node (node (lf 10000343173) (lf 864793392365174842) (lf 10000343173) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 981886985562439734) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912455614661) (lf 1103509465343000646) (lf 114912455614661) (lf 114912455614661)) (node (lf 2007251) (lf 999900283486847014) (lf 2007251) (lf 2007251))) (node (node (lf 3288473613) (lf 125353654730852) (lf 3288473613) (lf 3288473613)) (node (lf 105564995961004) (lf 123159933567034) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085556881) (lf 7010555456314998652936) (lf 123709085556881) (lf 123709085556881)) (lf 3260681)) (node (node (lf 88520954912905) (lf 1116976278928293912) (lf 88520954912905) (lf 88520954912905)) (node (lf 855786745484361882) (lf 9150620998433449492552) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6778806339) (lf 828752500785184780) (lf 6778806339) (lf 6778806339)) (lf 3473729)) (node (node (lf 15235063971) (lf 837769590141796404) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 1103463281961631756) (lf 14161633475) (lf 14161633475)) (node (lf 7047274569) (lf 7231844337501482516506) (lf 7047274569) (lf 7047274569)) (lf 3219847))) (node (node (node (lf 1677860873) (lf 900825483422728199) (lf 1677860873) (lf 1677860873)) (node (lf 103915460059301) (lf 1008916279908171830) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893214411) (lf 8559919828922833928200) (lf 13893214411) (lf 13893214411)) (node (lf 8523800631) (lf 1044936280431722544) (lf 8523800631) (lf 8523800631))) (node (node (lf 14027071633) (lf 1026904284635496472) (lf 14027071633) (lf 14027071633)) (node (lf 169328347856932) (lf 1008916280579260480) (lf 169328347856932) (lf 169328347856932)) (node (lf 14698569923) (lf 7674728314962298044424) (lf 14698569923) (lf 14698569923)) (lf 3490077)) (node (node (lf 221205) (lf 918834391084875820) (lf 221205) (lf 221205)) (node (lf 106115691405495) (lf 1035953272311824484) (lf 106115691405495) (lf 106115691405495)) (node (lf 1603338648727093284) (lf 7010456383720266088468) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3162443)) (node (node (lf 125905692565637) (lf 1026922976333217844) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377215173) (lf 134702523695130) (lf 125908377215173) (lf 125908377215173)) (node (lf 136355080093924) (lf 6125057710773940551712) (lf 136355080093924) (lf 136355080093924)) (lf 116558434230296))) (node (node (node (lf 1269899) (lf 1035937874786959432) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 1117012566570106934) (lf 3288719403) (lf 3288719403)) (node (lf 936861435992506508) (lf 6272586614173472079880) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1153058410315284664) (lf 1044943977549987910) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3556974613) (lf 9150422813661565763608) (lf 3556974613) (lf 3556974613)) (node (lf 135802102669479) (lf 1035947773948379200) (lf 135802102669479) (lf 135802102669479)) (node (lf 189124053770312) (lf 7010429357724455305228) (lf 189124053770312) (lf 189124053770312)) (lf 3244331)) (node (node (lf 12819112095) (lf 954868685662060588) (lf 12819112095) (lf 12819112095)) (node (lf 106115691421881) (lf 125358553677924) (lf 106115691421881) (lf 106115691421881)) (node (lf 57731273252903) (lf 6493992585651732906004) (lf 57731273252903) (lf 57731273252903)) (lf 3318163)) (node (node (lf 100067236438178) (lf 1026930672914726964) (lf 100067236438178) (lf 100067236438178)) (node (lf 12027736542807803314182) (lf 1103512761596231716) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1941709) (lf 7453250307880231714852) (lf 1941709) (lf 1941709)) (lf 1035922481624170540))))) (node (node (node (node (node (lf 286725) (lf 102258474123275) (lf 286725) (lf 286725)) (node (lf 3288653861) (lf 14631403572) (lf 3288653861) (lf 3288653861)) (node (lf 13893181639) (lf 1103490771497566246) (lf 13893181639) (lf 13893181639)) (node (lf 1957999) (lf 7305703376888051138596) (lf 1957999) (lf 1957999))) (node (node (lf 112709673787525) (lf 126457528238091) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228243499) (lf 123157517156406) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 6051252706886319079432) (lf 5436465227) (lf 5436465227)) (node (lf 2105533) (lf 7674737355146901635140) (lf 2105533) (lf 2105533))) (node (node (lf 954846693886673028) (lf 9150449835259330035736) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651925158) (lf 1026926276613275712) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066907) (lf 666609716570521612) (lf 122610245066907) (lf 122610245066907)) (lf 3457325)) (node (node (lf 1564831) (lf 9150449846254446313516) (lf 1564831) (lf 1564831)) (node (lf 106115691323553) (lf 15034171518) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777123) (lf 8560027921910960783380) (lf 131407277777123) (lf 131407277777123)) (lf 3424613))) (node (node (node (lf 1089541) (lf 136347495333899) (lf 1089541) (lf 1089541)) (node (lf 10994466657705893576714) (lf 125359358771252) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 48933703852101) (lf 134703463465030) (lf 48933703852101) (lf 48933703852101)) (node (lf 202317522337840) (lf 7305703377987562766374) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 1695889) (lf 14630871166) (lf 1695889) (lf 1695889)) (node (lf 3288719405) (lf 8486403096093294919738) (lf 3288719405) (lf 3288719405)) (node (lf 16040714443) (lf 7010510420318724866056) (lf 16040714443) (lf 16040714443)) (lf 3227907)) (node (node (lf 48930482233365) (lf 1035944472729141272) (lf 48930482233365) (lf 48930482233365)) (node (lf 11584834533905444192282) (lf 1026940575230492744) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14967070927) (lf 6125039685380314759180) (lf 14967070927) (lf 14967070927)) (lf 3440955)) (node (node (lf 1008911880453079184) (lf 1117009267364134956) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1597507) (lf 1103478674856214536) (lf 1597507) (lf 1597507)) (node (lf 9076843046387410583718) (lf 1044936278552674324) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539313))) (node (node (node (lf 13221601413) (lf 116560715931706) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 7379562420672666271798) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147913) (lf 134705744511064) (lf 128106595147913) (lf 128106595147913)) (node (lf 1859795) (lf 882796792335859750) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 954857689203441688) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 1026943872825851962) (lf 1466419) (lf 1466419)) (node (lf 1008921229322190992) (lf 8191147077034557440008) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3326221)) (node (node (lf 1269787) (lf 112161729183788) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 125358554316900) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 765688908372852748) (lf 15369789603) (lf 15369789603)) (lf 3195205)) (node (node (lf 15235113123) (lf 119858981683252) (lf 15235113123) (lf 15235113123)) (node (lf 11953940559313576148996) (lf 134702523580428) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8121032805) (lf 6125057707475405668378) (lf 8121032805) (lf 8121032805)) (lf 3441023))) (node (node (node (lf 83572548509828) (lf 119859652853771) (lf 83572548509828) (lf 83572548509828)) (node (lf 130304007577765) (lf 116561924243510) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698504387) (lf 6493920521460625080328) (lf 14698504387) (lf 14698504387)) (node (lf 2023655) (lf 936845485422542896) (lf 2023655) (lf 2023655))) (node (node (lf 10109185075051814354963) (lf 7379517368183718068248) (lf 10109185075051814354963) (lf 10109185075051814354963)) (node (lf 1499191) (lf 116561924325440) (lf 1499191) (lf 1499191)) (node (lf 1098995421161226388) (lf 8560181037701221892104) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3162407)) (node (node (lf 172045) (lf 819749698637578284) (lf 172045) (lf 172045)) (node (lf 7084410014100092207262) (lf 15034171604) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 130307766132933) (lf 693635712381304852) (lf 130307766132933) (lf 130307766132933)) (lf 3178833)) (node (node (lf 1026915284114751620) (lf 112163071459380) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840311429) (lf 134702523744288) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906660523) (lf 8560036935707285307424) (lf 15906660523) (lf 15906660523)) (lf 837764092583575563)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13690634251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832167) (lf 13691240500) (lf 7046832167) (lf 7046832167)) (node (lf 1035941177416278210) (lf 1103509463195516966) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 8523735119) (lf 855785095276511268) (lf 8523735119) (lf 8523735119))) (node (node (lf 918813498284261508) (lf 14631469195) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449600047) (lf 1116992771602710582) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 8560009900915381501960) (lf 5302214727) (lf 5302214727)) (node (lf 140753864851644) (lf 1044942872669519940) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 116558434312324) (lf 1008916277894905880) (lf 116558434312324) (lf 116558434312324)) (node (lf 136902151184537) (lf 123158994157640) (lf 136902151184537) (lf 136902151184537)) (node (lf 122060489244826) (lf 6051225687487578062860) (lf 122060489244826) (lf 122060489244826)) (lf 3391797)) (node (node (lf 4362346521) (lf 1008916279237083180) (lf 4362346521) (lf 4362346521)) (node (lf 106115557171361) (lf 1117019166055792742) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407277777095) (lf 7674593213570546450452) (lf 131407277777095) (lf 131407277777095)) (lf 3408231))) (node (node (node (lf 4630585349) (lf 837769595577647158) (lf 4630585349) (lf 4630585349)) (node (lf 11745468587) (lf 1035953265466703924) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 134706147819630) (lf 48933166948361) (lf 48933166948361)) (node (lf 974899) (lf 8560081975002093977638) (lf 974899) (lf 974899))) (node (node (lf 1433759) (lf 126458870718566) (lf 1433759) (lf 1433759)) (node (lf 401453) (lf 119860459159610) (lf 401453) (lf 401453)) (node (lf 1712209) (lf 747672310840082440) (lf 1712209) (lf 1712209)) (lf 3482023)) (node (node (lf 10330573015638421438472) (lf 1026940572009267224) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 105015911276699) (lf 1026943873765376072) (lf 105015911276699) (lf 105015911276699)) (node (lf 140752589668560) (lf 7231844329804901122060) (lf 140752589668560) (lf 140752589668560)) (lf 3244351)) (node (node (lf 2617548835) (lf 1117012565899018284) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 1103490769484300296) (lf 13356277955) (lf 13356277955)) (node (lf 7047274597) (lf 7674737328758622568468) (lf 7047274597) (lf 7047274597)) (lf 3408249))) (node (node (node (lf 7231862348606289805445) (lf 1026922976333217803) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351106279510458380) (lf 1008911881861595190) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 128107132035209) (lf 5682227753418909384712) (lf 128107132035209) (lf 128107132035209)) (node (lf 2040053) (lf 1044926379995103270) (lf 2040053) (lf 2040053))) (node (node (lf 10805715085) (lf 819738698689445912) (lf 10805715085) (lf 10805715085)) (node (lf 12550856883) (lf 8486529196882861523002) (lf 12550856883) (lf 12550856883)) (node (lf 1745107) (lf 891813890416492552) (lf 1745107) (lf 1745107)) (lf 3260687)) (node (node (lf 837756402512576650) (lf 1026915279751774252) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823350956079) (lf 125358956970084) (lf 69823350956079) (lf 69823350956079)) (node (lf 1859779) (lf 1044936278015803404) (lf 1859779) (lf 1859779)) (lf 3162439)) (node (node (lf 3020201989) (lf 100064014286900) (lf 3020201989) (lf 3020201989)) (node (lf 125907571876035) (lf 1103473178103300116) (lf 125907571876035) (lf 125907571876035)) (node (lf 860233) (lf 6272640667264605274138) (lf 860233) (lf 860233)) (lf 774702708119928856))) (node (node (node (lf 109961364504713) (lf 1026926274868150283) (lf 109961364504713) (lf 109961364504713)) (node (lf 6936768500368374268044) (lf 119860995997750) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082829) (lf 7305577260705321746440) (lf 114912724082829) (lf 114912724082829)) (node (lf 1693419988264484952) (lf 104465953390654) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14161191059) (lf 7379535382582227583000) (lf 14161191059) (lf 14161191059)) (node (lf 1396180759362289702) (lf 123159530963008) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1728711) (lf 5682263784414951669772) (lf 1728711) (lf 1728711)) (lf 3326247)) (node (node (lf 4228128799) (lf 954865387127128108) (lf 4228128799) (lf 4228128799)) (node (lf 864796144030826654) (lf 14631469182) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9003074085041039229124) (lf 828750302298767380) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178841)) (node (node (lf 6912598055) (lf 1026926274868150324) (lf 6912598055) (lf 6912598055)) (node (lf 8412634141899923931268) (lf 1103478676735262756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15235375275) (lf 6494001601647080685604) (lf 15235375275) (lf 15235375275)) (lf 112161729118219)))) (node (node (node (node (lf 1597573) (lf 14630158347) (lf 1597573) (lf 1597573)) (node (lf 7046733833) (lf 126458065109044) (lf 7046733833) (lf 7046733833)) (node (lf 57729259987013) (lf 1103490772168654896) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911055) (lf 101166076330020) (lf 16040911055) (lf 16040911055))) (node (node (lf 253969) (lf 136353670062200) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 981890284365807674) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 828752500516749320) (lf 7449731143) (lf 7449731143)) (node (lf 1720444884563509310) (lf 1044949469739286608) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1499289) (lf 900803496814116888) (lf 1499289) (lf 1499289)) (node (lf 1116998273120780440) (lf 112163608838216) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1826911) (lf 7010456379322219577356) (lf 1826911) (lf 1826911)) (lf 3522869)) (node (node (lf 123708011454623) (lf 119860459044908) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197695649) (lf 1117019166458445926) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108608413863) (lf 828759098391920660) (lf 128108608413863) (lf 128108608413863)) (lf 3285391))) (node (node (node (lf 4630683653) (lf 1026920777309929483) (lf 4630683653) (lf 4630683653)) (node (lf 11745452195) (lf 7084387493895012302902) (lf 11745452195) (lf 11745452195)) (node (lf 57729796874249) (lf 1103509465208782916) (lf 57729796874249) (lf 57729796874249)) (node (lf 1666396739890462770) (lf 909828290939273254) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187857) (lf 1117018059967332363) (lf 1187857) (lf 1187857)) (node (lf 106114751783085) (lf 1026937275756085306) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085573321) (lf 6494019600652427411464) (lf 123709085573321) (lf 123709085573321)) (lf 3178761)) (node (node (lf 10805780617) (lf 123155503890456) (lf 10805780617) (lf 10805780617)) (node (lf 855787295844221082) (lf 8486529204579442917448) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140752589553824) (lf 8560009903114404757516) (lf 140752589553824) (lf 140752589553824)) (lf 3375425)) (node (node (lf 11208532131) (lf 9150611975841031946284) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 1103503963624030216) (lf 13624729795) (lf 13624729795)) (node (lf 7047274569) (lf 6272613645666841002010) (lf 7047274569) (lf 7047274569)) (lf 3506553))) (node (node (node (lf 1122313) (lf 1116994971498381370) (lf 1122313) (lf 1122313)) (node (lf 103915728511147) (lf 918844287360761910) (lf 103915728511147) (lf 103915728511147)) (node (lf 1044949476249747592) (lf 6272523563778688778248) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8121147495) (lf 891813893100847152) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456905) (lf 116558433517592) (lf 11879456905) (lf 11879456905)) (node (lf 12550824083) (lf 918844288031850560) (lf 12550824083) (lf 12550824083)) (node (lf 1794259) (lf 1044936277747367944) (lf 1794259) (lf 1794259)) (lf 3195157)) (node (node (lf 2214813709) (lf 6863008545114027376684) (lf 2214813709) (lf 2214813709)) (node (lf 96114251527134608856825886) (lf 125359359623268) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1603338648727339076) (lf 6125012668180596998164) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3293511)) (node (node (lf 6778298373) (lf 116560715268148) (lf 6778298373) (lf 6778298373)) (node (lf 117111747322053) (lf 1103503964429336596) (lf 117111747322053) (lf 117111747322053)) (node (lf 136904835915977) (lf 7453250302382673575962) (lf 136904835915977) (lf 136904835915977)) (lf 900803493189844999))) (node (node (node (lf 352267) (lf 116561654906891) (lf 352267) (lf 352267)) (node (lf 8707709974640019669132) (lf 123159933534262) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 5903651732698609958920) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303956185273) (lf 107764488273988) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013756563) (lf 1008908581313396760) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091751) (lf 116561118478400) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023623) (lf 6272559594774731063308) (lf 2023623) (lf 2023623)) (lf 3522857)) (node (node (lf 6375858207) (lf 837764097147093036) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028272) (lf 15034122366) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 7674566191972782178324) (lf 1892455) (lf 1892455)) (lf 3162463)) (node (node (lf 127005338427555) (lf 116561654906932) (lf 127005338427555) (lf 127005338427555)) (node (lf 1630279) (lf 1103496268921569316) (lf 1630279) (lf 1630279)) (node (lf 129757540335786) (lf 8560036937906308562980) (lf 129757540335786) (lf 129757540335786)) (lf 1026915279751708679)))) (node (node (node (node (lf 1335443) (lf 125351036878855) (lf 1335443) (lf 1335443)) (node (lf 1333122667527847944) (lf 125358956118068) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 44535120453641) (lf 1103509463866605616) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449944113) (lf 936838888352776228) (lf 7449944113) (lf 7449944113))) (node (node (lf 81605370723245044590002182) (lf 126458467762187) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 918844287629197370) (lf 12819226791) (lf 12819226791)) (node (lf 14966989007) (lf 7674584199774221926408) (lf 14966989007) (lf 14966989007)) (lf 17248821441)) (node (node (lf 1499295) (lf 1117004867975446552) (lf 1499295) (lf 1499295)) (node (lf 1414164371814629418) (lf 1035944475950366792) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101321435) (lf 7674539165976971395084) (lf 15101321435) (lf 15101321435)) (lf 3473719)) (node (node (lf 123708011454609) (lf 119860995915820) (lf 123708011454609) (lf 123708011454609)) (node (lf 9445602264933595545760) (lf 1103466580228128776) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407143297191) (lf 855785094202769428) (lf 131407143297191) (lf 131407143297191)) (lf 3408241))) (node (node (node (lf 11074084997) (lf 900822189384204346) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 1008908583326662710) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 1103512763877933126) (lf 128106595147973) (lf 128106595147973)) (node (lf 2007219) (lf 1044936279760633894) (lf 2007219) (lf 2007219))) (node (node (lf 5435957261) (lf 1117019160754192486) (lf 5435957261) (lf 5435957261)) (node (lf 97318457409680) (lf 1026940574290968634) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085524113) (lf 7231916385199915925512) (lf 123709085524113) (lf 123709085524113)) (lf 3326217)) (node (node (lf 101715631349909) (lf 819749693805723692) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953559227) (lf 1035937873914544200) (lf 12953559227) (lf 12953559227)) (node (lf 6778806307) (lf 738667310608580620) (lf 6778806307) (lf 6778806307)) (lf 3506497)) (node (node (lf 11476983971) (lf 864791188308672564) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 1103472078054785036) (lf 15235375299) (lf 15235375299)) (node (lf 8121032805) (lf 7305631313796454940698) (lf 8121032805) (lf 8121032805)) (lf 3416479))) (node (node (node (lf 4899151881) (lf 112163071459339) (lf 4899151881) (lf 4899151881)) (node (lf 95119232770189) (lf 8412616117599299239990) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410282221763) (lf 5682263782215928414216) (lf 120410282221763) (lf 120410282221763)) (node (lf 7986798647) (lf 1071957878195994672) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027202705) (lf 1035911484024455192) (lf 14027202705) (lf 14027202705)) (node (lf 169328347856916) (lf 8412616123096857378880) (lf 169328347856916) (lf 169328347856916)) (node (lf 14698569875) (lf 882780299661443080) (lf 14698569875) (lf 14698569875)) (lf 3178785)) (node (node (lf 221197) (lf 954863188103839788) (lf 221197) (lf 221197)) (node (lf 106115691405487) (lf 1117018065604640868) (lf 106115691405487) (lf 106115691405487)) (node (lf 130307766132963) (lf 7231817312605183361044) (lf 130307766132963) (lf 130307766132963)) (lf 3195211)) (node (node (lf 94569074278532) (lf 1035930175722176564) (lf 94569074278532) (lf 94569074278532)) (node (lf 117111478853765) (lf 1103509462390210586) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108541542600) (lf 6493992592248802672672) (lf 128108541542600) (lf 128108541542600)) (lf 123155503054855))) (node (node (node (lf 1400971) (lf 1117002668079775816) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 119858982273078) (lf 3288719399) (lf 3288719399)) (node (lf 1062963875027697804) (lf 6493947543058389352456) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1121531563521933496) (lf 114361558040656) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10182836929063844724740) (lf 837753102030815256) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819292339) (lf 1117012567241195584) (lf 12819292339) (lf 12819292339)) (node (lf 189121973256216) (lf 7231790286609372577804) (lf 189121973256216) (lf 189121973256216)) (lf 3309867)) (node (node (lf 14966595743) (lf 981890283426283564) (lf 14966595743) (lf 14966595743)) (node (lf 106115691421873) (lf 126458065305702) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029808136231) (lf 828752501322055700) (lf 61029808136231) (lf 61029808136231)) (lf 3342687)) (node (node (lf 126455515504802) (lf 1035937872303685684) (lf 126455515504802) (lf 126455515504802)) (node (lf 12027736546106405347334) (lf 1103478676869480486) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1941677) (lf 765702102512386084) (lf 1941677) (lf 1941677)) (lf 1116987273641295879))))) (node (node (node (node (node (lf 548869) (lf 102263909990452) (lf 548869) (lf 548869)) (node (lf 2617548809) (lf 15034056756) (lf 2617548809) (lf 2617548809)) (node (lf 15503794375) (lf 1103492970520854566) (lf 15503794375) (lf 15503794375)) (node (lf 8523735143) (lf 7674638258362913259556) (lf 8523735143) (lf 8523735143))) (node (node (lf 112711552868493) (lf 136353133035531) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468971) (lf 8486529194683838267446) (lf 7449468971) (lf 7449468971)) (node (lf 5436465223) (lf 6125039683181291503624) (lf 5436465223) (lf 5436465223)) (node (lf 2007277) (lf 891820484265033796) (lf 2007277) (lf 2007277))) (node (node (lf 116558434312338) (lf 918844285347495960) (lf 116558434312338) (lf 116558434312338)) (node (lf 106115288719513) (lf 1116998269160849472) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610245001371) (lf 8191020978444014092300) (lf 122610245001371) (lf 122610245001371)) (lf 3506477)) (node (node (lf 1826975) (lf 864785694911365164) (lf 1826975) (lf 1826975)) (node (lf 141300197744817) (lf 1035953273251348580) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608643271) (lf 6494001592850987663380) (lf 128108608643271) (lf 128108608643271)) (lf 3457381))) (node (node (node (lf 872488965) (lf 8456142859) (lf 872488965) (lf 872488965)) (node (lf 10994520702001000833034) (lf 126458870415412) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 57729796874309) (lf 134704134553680) (lf 57729796874309) (lf 57729796874309)) (node (lf 1657385142991847472) (lf 7674638259462424887334) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1302667) (lf 125359358771211) (lf 1302667) (lf 1302667)) (node (lf 401455) (lf 9150485882748046737466) (lf 401455) (lf 401455)) (node (lf 14966972615) (lf 7231871349203642138632) (lf 14966972615) (lf 14966972615)) (lf 3318163)) (node (node (lf 48929945329673) (lf 1117009266021957656) (lf 48929945329673) (lf 48929945329673)) (node (lf 103916399648939) (lf 1035947774485250120) (lf 103916399648939) (lf 103916399648939)) (node (lf 1008928926708908190) (lf 6272613637970259607564) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3473723)) (node (node (lf 8265006124671624741008) (lf 116559776301100) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 4765294659) (lf 134702523547656) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266164902) (lf 1071957876316946452) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359091))) (node (node (node (lf 11074183301) (lf 119859250151435) (lf 11074183301) (lf 11074183301)) (node (lf 11068262641749675245580) (lf 918839889314185270) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 128107132035269) (lf 134706147213400) (lf 128107132035269) (lf 128107132035269)) (node (lf 1859763) (lf 7674737338654227218470) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 981879286967664664) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 1035951072080609338) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322158224) (lf 8560081958509419560968) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3162383)) (node (node (lf 10404224882845061103626) (lf 116559775694892) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356244535) (lf 136353670594680) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892579) (lf 792710506137124876) (lf 1892579) (lf 1892579)) (lf 3227973)) (node (node (lf 8338730055520019054755) (lf 123157516566580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940559313576148996) (lf 1103509461450686476) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047258185) (lf 6493992588950267789338) (lf 7047258185) (lf 7047258185)) (lf 3473791))) (node (node (node (lf 900803498022609028) (lf 119859653468224) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 103915728511117) (lf 119860459126838) (lf 103915728511117) (lf 103915728511117)) (node (lf 8043708269824413548682) (lf 828743704423596040) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577781943) (lf 1044931877553242160) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220755) (lf 954863186761662488) (lf 1220755) (lf 1220755)) (node (lf 1396149973036711974) (lf 119860459208768) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 134154714382484) (lf 936823495189987336) (lf 134154714382484) (lf 134154714382484)) (lf 3211559)) (node (node (lf 1279039888104259596) (lf 7084387488397454164012) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 864796144299327662) (lf 125358957035620) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 130307766132901) (lf 6051252713483388846100) (lf 130307766132901) (lf 130307766132901)) (lf 3211601)) (node (node (lf 125355869642884) (lf 116561117970484) (lf 125355869642884) (lf 125355869642884)) (node (lf 125908377182341) (lf 1103509462792863776) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040878283) (lf 8560081971703559094304) (lf 16040878283) (lf 16040878283)) (lf 837764098019508268)))) (node (node (node (node (lf 1138821) (lf 13691346996) (lf 1138821) (lf 1138821)) (node (lf 7046750217) (lf 14631469108) (lf 7046750217) (lf 7046750217)) (node (lf 1646665) (lf 1103478677137915946) (lf 1646665) (lf 1646665)) (node (lf 8523735087) (lf 891813892295540772) (lf 8523735087) (lf 8523735087))) (node (node (lf 7527046280383705464964) (lf 15034122379) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 7379562422871689527354) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 6125057697579801018376) (lf 6375989323) (lf 6375989323)) (node (lf 69826438225983) (lf 936857580050448454) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12282175635) (lf 8412616101106624823320) (lf 12282175635) (lf 12282175635)) (node (lf 105565532897432) (lf 1026932878649098312) (lf 105565532897432) (lf 105565532897432)) (node (lf 122060489179290) (lf 6125012663782550487052) (lf 122060489179290) (lf 122060489179290)) (lf 3424565)) (node (node (lf 35736342700049) (lf 9150485875051465343020) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115557105825) (lf 126458467958886) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407277777063) (lf 747678907909849108) (lf 131407277777063) (lf 131407277777063)) (lf 3424615))) (node (node (node (lf 2483134469) (lf 864791188308672523) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431523) (lf 1117018059967332404) (lf 102815948431523) (lf 102815948431523)) (node (lf 57729259970569) (lf 1103509464806129726) (lf 57729259970569) (lf 57729259970569)) (node (lf 811091) (lf 855785095410728998) (lf 811091) (lf 811091))) (node (node (lf 1695903) (lf 136354475212811) (lf 1695903) (lf 1695903)) (node (lf 4362477613) (lf 123158994042938) (lf 4362477613) (lf 4362477613)) (node (lf 1513254010252492816) (lf 8191102041038283653128) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3514795)) (node (node (lf 10805780629) (lf 1117012564556840984) (lf 10805780629) (lf 10805780629)) (node (lf 105015911211163) (lf 1035951073020133448) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709957996704) (lf 7305631306099873546252) (lf 123709957996704) (lf 123709957996704)) (lf 3277119)) (node (node (lf 2885984291) (lf 119858311184428) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 1103492968507588616) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755045) (lf 1044916484390453268) (lf 66527500755045) (lf 66527500755045)) (lf 3424633))) (node (node (node (lf 73735) (lf 1026922978950807610) (lf 73735) (lf 73735)) (node (lf 1351104630041640972) (lf 8412580088802280210486) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 936859236700815496) (lf 5903588682303826657288) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2007269) (lf 792726998811541546) (lf 2007269) (lf 2007269))) (node (node (lf 11879456909) (lf 837753097467363352) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 1026922978078392378) (lf 12282388643) (lf 12282388643)) (node (lf 14698586323) (lf 909828288926007304) (lf 14698586323) (lf 14698586323)) (lf 3293455)) (node (node (lf 981871590588432522) (lf 1035922479140732972) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823350956063) (lf 126458468597862) (lf 69823350956063) (lf 69823350956063)) (node (lf 1859747) (lf 7674737324360576057356) (lf 1859747) (lf 1859747)) (lf 3211591)) (node (node (lf 6778363941) (lf 864793387331960884) (lf 6778363941) (lf 6778363941)) (node (lf 117111747289283) (lf 1103478675661520916) (lf 117111747289283) (lf 117111747289283)) (node (lf 8121032777) (lf 828753601236353050) (lf 8121032777) (lf 8121032777)) (lf 83572212269080))) (node (node (node (lf 1138699) (lf 1026926277485690944) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486564) (lf 123159530881078) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 7674512142180183867400) (lf 112713566560397) (lf 112713566560397)) (node (lf 206716307161192) (lf 1044939579503476798) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1269907) (lf 918836588765986840) (lf 1269907) (lf 1269907)) (node (lf 1396180759832092710) (lf 1026937276158738496) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 16577716423) (lf 5903624713299868942348) (lf 16577716423) (lf 16577716423)) (lf 3408169)) (node (node (lf 6375612447) (lf 981886984891351084) (lf 6375612447) (lf 6375612447)) (node (lf 860289795624386718) (lf 125359359688804) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9003074085041039229092) (lf 7010483405318030360596) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227993)) (node (node (lf 6912663591) (lf 1035933474257109044) (lf 6912663591) (lf 6912663591)) (node (lf 8412670170696942895236) (lf 134702523777060) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130857723248842) (lf 828753601907441700) (lf 130857723248842) (lf 130857723248842)) (lf 116559775629323)))) (node (node (node (node (lf 1204363) (lf 14630871092) (lf 1204363) (lf 1204363)) (node (lf 7046832137) (lf 136353669906484) (lf 7046832137) (lf 7046832137)) (node (lf 40136939708425) (lf 1103492971191943216) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911023) (lf 1044936279626416164) (lf 16040911023) (lf 16040911023))) (node (node (lf 647185) (lf 14228111371) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 1008911882130030650) (lf 11745452199) (lf 11745452199)) (node (lf 7449862223) (lf 7010501413119470108680) (lf 7449862223) (lf 7449862223)) (lf 1720444884026638398)) (node (node (lf 12282224787) (lf 116561923997720) (lf 12282224787) (lf 12282224787)) (node (lf 136352328261784) (lf 119860996145224) (lf 136352328261784) (lf 136352328261784)) (node (lf 192420910841886) (lf 7231817308207136849932) (lf 192420910841886) (lf 192420910841886)) (lf 3359031)) (node (node (lf 106113677861009) (lf 1026932876770050092) (lf 106113677861009) (lf 106113677861009)) (node (lf 141300197630113) (lf 9150621013826612281444) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143526599) (lf 7231916391796985692180) (lf 131407143526599) (lf 131407143526599)) (lf 3309935))) (node (node (node (lf 4630814725) (lf 100064014286859) (lf 4630814725) (lf 4630814725)) (node (lf 12550791339) (lf 7379535399074901999670) (lf 12550791339) (lf 12550791339)) (node (lf 57730333745161) (lf 1103512763743715396) (lf 57730333745161) (lf 57730333745161)) (node (lf 2023669) (lf 936849888703545382) (lf 2023669) (lf 2023669))) (node (node (lf 1140957193) (lf 1117018061242564708) (lf 1140957193) (lf 1140957193)) (node (lf 106114751766673) (lf 1035944475010842682) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085556937) (lf 7305676339897124077576) (lf 123709085556937) (lf 123709085556937)) (lf 3211529)) (node (node (lf 12416458905) (lf 8486529178191163850776) (lf 12416458905) (lf 12416458905)) (node (lf 855787295844155546) (lf 9150611991234194735176) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1859683) (lf 6272631652368769122316) (lf 1859683) (lf 1859683)) (lf 3408193)) (node (node (lf 11476967587) (lf 1026915281496997932) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 1103509461182251016) (lf 14161600707) (lf 14161600707)) (node (lf 860263) (lf 828750302701420570) (lf 860263) (lf 860263)) (lf 3539321))) (node (node (node (lf 1140924421) (lf 102263037575179) (lf 1140924421) (lf 1140924421)) (node (lf 97318390292621) (lf 954873084379725878) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 6493884492663606050824) (lf 1663051) (lf 1663051)) (node (lf 8121147447) (lf 936849889374634032) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940553) (lf 119856968400920) (lf 14026940553) (lf 14026940553)) (node (lf 837769598262853778) (lf 954873085050814528) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728707) (lf 7305766411889671651336) (lf 1728707) (lf 1728707)) (lf 3490073)) (node (node (lf 270363) (lf 7084369473998944649260) (lf 270363) (lf 270363)) (node (lf 96114251527134608588390430) (lf 136354475901048) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1603338648727339044) (lf 6272586620770541846548) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3342663)) (node (node (lf 55528894341157) (lf 119859250151476) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840344261) (lf 1103509461987557396) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835899593) (lf 7453277323980437848090) (lf 136904835899593) (lf 136904835899593)) (lf 900803493189845003))) (node (node (node (lf 614411) (lf 123158724673543) (lf 614411) (lf 614411)) (node (lf 8707709976289488437388) (lf 1026940574022533174) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 6051225685288554807304) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153058410315284712) (lf 936857586492899398) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161240211) (lf 8412553050711841521688) (lf 14161240211) (lf 14161240211)) (node (lf 12819308727) (lf 123159933616192) (lf 12819308727) (lf 12819308727)) (node (lf 135254830104774) (lf 6493920523659648335884) (lf 135254830104774) (lf 135254830104774)) (lf 3162411)) (node (node (lf 10805829787) (lf 7379562415175108132908) (lf 10805829787) (lf 10805829787)) (node (lf 175926223028256) (lf 1035953272848695396) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029942616135) (lf 720657310145576980) (lf 61029942616135) (lf 61029942616135)) (lf 3211615)) (node (node (lf 127005875298467) (lf 119860189790260) (lf 127005875298467) (lf 127005875298467)) (node (lf 12027628456416746422278) (lf 134701180977188) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 130857051963562) (lf 828755800930730020) (lf 130857051963562) (lf 130857051963562)) (lf 1026915279751708683)))) (node (node (node (node (lf 1597587) (lf 125351036878859) (lf 1597587) (lf 1597587)) (node (lf 1333122667527831560) (lf 126458467762228) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 57730333745223) (lf 1103512762401538096) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449747505) (lf 828755801064947750) (lf 7449747505) (lf 7449747505))) (node (node (lf 1187979) (lf 136354072559627) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 954873084648161338) (lf 16040452263) (lf 16040452263)) (node (lf 16040730831) (lf 738665111585325064) (lf 16040730831) (lf 16040730831)) (lf 141303889002688)) (node (node (lf 100066162573458) (lf 119860995751960) (lf 100066162573458) (lf 100066162573458)) (node (lf 1414164371814629402) (lf 1117009269243183176) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195727) (lf 693631314334793740) (lf 123710025195727) (lf 123710025195727)) (lf 3522871)) (node (node (lf 864779649745617040) (lf 123159530799148) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 9445602264933595480224) (lf 1103469878763061256) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870068535266394310) (lf 891813891221798932) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3441009))) (node (node (node (lf 13221568645) (lf 112162668757003) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 8412553067204515938358) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 134704133767248) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023651) (lf 1071957877524906022) (lf 2023651) (lf 2023651))) (node (node (lf 2214731785) (lf 126453166358630) (lf 2214731785) (lf 2214731785)) (node (lf 864788446912544912) (lf 1035947773545726010) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322191048) (lf 7305703361494888349704) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3178765)) (node (node (lf 101715094446217) (lf 837764092583641132) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685107373) (lf 1117002667207360584) (lf 12685107373) (lf 12685107373)) (node (lf 15504023779) (lf 6494001588452941152268) (lf 15504023779) (lf 15504023779)) (lf 3522881)) (node (node (lf 12013854883) (lf 900819985864507444) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 1103473177566429196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7047258185) (lf 7674566195271317061658) (lf 7047258185) (lf 7047258185)) (lf 3359103))) (node (node (node (lf 79791760533807327459983364) (lf 116561117970439) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130303739125901) (lf 8486403093894271664182) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980291) (lf 5903624711100845686792) (lf 13758980291) (lf 13758980291)) (node (lf 16712130791) (lf 7674728336952530599984) (lf 16712130791) (lf 16712130791))) (node (node (lf 7674638256168252833928) (lf 1116976278525083672) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1387137825643986964) (lf 8486403099391829803072) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 117112149942421) (lf 8560172030501967134728) (lf 117112149942421) (lf 117112149942421)) (lf 3244321)) (node (node (lf 2214764557) (lf 981884785868062764) (lf 2214764557) (lf 2214764557)) (node (lf 106115691405471) (lf 125358016807012) (lf 106115691405471) (lf 106115691405471)) (node (lf 128108474425541) (lf 7305604288900155785236) (lf 128108474425541) (lf 128108474425541)) (lf 3244363)) (node (node (lf 125355869642914) (lf 1116994970222805044) (lf 125355869642914) (lf 125355869642914)) (node (lf 125907571875973) (lf 1103472079396962336) (lf 125907571875973) (lf 125907571875973)) (node (lf 136355080093896) (lf 828752502127362080) (lf 136355080093896) (lf 136355080093896)) (lf 94561490010119))) (node (node (node (lf 1663115) (lf 14228750347) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 1026943872557416502) (lf 4228259887) (lf 4228259887)) (node (lf 1062962225558880396) (lf 7305604282303086018568) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1153058410180968632) (lf 1044949475108126800) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 117108257235091) (lf 7379562404179991855128) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388647) (lf 119859653361728) (lf 12282388647) (lf 12282388647)) (node (lf 1549304248486395928) (lf 7305577262904345001996) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3326251)) (node (node (lf 1302683) (lf 1008911881190506540) (lf 1302683) (lf 1302683)) (node (lf 106115691421857) (lf 125359359737956) (lf 106115691421857) (lf 106115691421857)) (node (lf 108203214782563847118798918) (lf 7231862348601457147924) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3514795)) (node (node (lf 126456052375714) (lf 1117002666804314164) (lf 126456052375714) (lf 126456052375714)) (node (lf 12027736546106338197510) (lf 134702523793446) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676941) (lf 828759099465662500) (lf 15906676941) (lf 15906676941)) (lf 1116987273641295883))))) (node (node (node (node (node (lf 548875) (lf 105557411659787) (lf 548875) (lf 548875)) (node (lf 7046750245) (lf 125358016593972) (lf 7046750245) (lf 7046750245)) (node (lf 15503777987) (lf 1103496269055787046) (lf 15503777987) (lf 15503777987)) (node (lf 7449927759) (lf 792723700276658212) (lf 7449927759) (lf 7449927759))) (node (node (lf 112711552835717) (lf 13691240459) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243495) (lf 1026920779055136822) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 6493974564656153624584) (lf 6376005711) (lf 6376005711)) (node (lf 2007229) (lf 936856480538820676) (lf 2007229) (lf 2007229))) (node (node (lf 954846693886673028) (lf 954873082366459928) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136902151184567) (lf 116561924390984) (lf 136902151184567) (lf 136902151184567)) (node (lf 120410684874907) (lf 8559955859918876213260) (lf 120410684874907) (lf 120410684874907)) (lf 3522861)) (node (node (lf 14966841503) (lf 918844286689673260) (lf 14966841503) (lf 14966841503)) (node (lf 141300197744801) (lf 1117018066544164964) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108608643239) (lf 828753600833699860) (lf 128108608643239) (lf 128108608643239)) (lf 3539301))) (node (node (node (lf 1409359877) (lf 9329164340) (lf 1409359877) (lf 1409359877)) (node (lf 10994520702000933650442) (lf 136354475212852) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535120437257) (lf 16443179096) (lf 44535120437257) (lf 44535120437257)) (node (lf 202317119488048) (lf 792724799788285990) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 1433739) (lf 125359359090788) (lf 1433739) (lf 1433739)) (node (lf 4362477615) (lf 900822188511789114) (lf 4362477615) (lf 4362477615)) (node (lf 16040714439) (lf 7305658325498614562824) (lf 16040714439) (lf 16040714439)) (lf 3350935)) (node (node (lf 48930482233353) (lf 116558434123800) (lf 48930482233353) (lf 48930482233353)) (node (lf 103916399648923) (lf 1117012567778066504) (lf 103916399648923) (lf 103916399648923)) (node (lf 123710025113761) (lf 828750301761896460) (lf 123710025113761) (lf 123710025113761)) (lf 3522875)) (node (node (lf 1008911880453030032) (lf 123159933452332) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 5033730115) (lf 1103486371437723656) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 7305793440084505690132) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3252619))) (node (node (node (lf 13221666949) (lf 119859250815034) (lf 13221666949) (lf 13221666949)) (node (lf 1351106279510458404) (lf 954868686333149238) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912455598217) (lf 1103512766159634536) (lf 114912455598217) (lf 114912455598217)) (node (lf 1728691) (lf 891803991590617126) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 8412490000317058220056) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 1117015865373425722) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229187940496) (lf 855785093397463048) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3211535)) (node (node (lf 120409073901723) (lf 119858310578220) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823350956091) (lf 14228750462) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007363) (lf 8560081960708442816524) (lf 15504007363) (lf 15504007363)) (lf 3260741)) (node (node (lf 1351717) (lf 1026920777309929524) (lf 1351717) (lf 1351717)) (node (lf 1459221259681832964) (lf 1103512759985618956) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 8121032777) (lf 828752501724708890) (lf 8121032777) (lf 8121032777)) (lf 3539327))) (node (node (node (lf 109960827576452) (lf 123158187737095) (lf 109960827576452) (lf 109960827576452)) (node (lf 130304007577741) (lf 123158994010166) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082885) (lf 7010429355525432049672) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023607) (lf 891817192172601406) (lf 2023607) (lf 2023607))) (node (node (lf 10403094675) (lf 8412535036313332006936) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 1026932878112227392) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967005383) (lf 8560226073697495678984) (lf 14967005383) (lf 14967005383)) (lf 3227943)) (node (node (lf 1302559) (lf 7379535393577343860780) (lf 1302559) (lf 1302559)) (node (lf 864796144299327646) (lf 126458468663398) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 128108474179749) (lf 6125039689778361270292) (lf 128108474179749) (lf 128108474179749)) (lf 3244369)) (node (node (lf 1368103) (lf 119859652853812) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 1103473179177041956) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040878251) (lf 855785095008075808) (lf 16040878251) (lf 16040878251)) (lf 864785690750451723)))) (node (node (node (node (lf 1204357) (lf 14227505163) (lf 1204357) (lf 1204357)) (node (lf 3288637449) (lf 15034122292) (lf 3288637449) (lf 3288637449)) (node (lf 44535120453701) (lf 134702523875376) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438291535) (lf 909828290805055524) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 918828891648401546) (lf 125358553464843) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879702695) (lf 918839889582620730) (lf 11879702695) (lf 11879702695)) (node (lf 7449731147) (lf 6272631650169745866760) (lf 7449731147) (lf 7449731147)) (node (lf 1720444884563640414) (lf 8560226107782356140102) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1253523) (lf 8486403077401597247512) (lf 1253523) (lf 1253523)) (node (lf 136352328261814) (lf 1035940077903855688) (lf 136352328261814) (lf 136352328261814)) (node (lf 120410617757850) (lf 6272586616372495335436) (lf 120410617757850) (lf 120410617757850)) (lf 3473717)) (node (node (lf 10625612834976808763408) (lf 900814491930394668) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115288670369) (lf 136354072608888) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805324288199) (lf 828755799856988180) (lf 135805324288199) (lf 135805324288199)) (lf 3457383))) (node (node (node (lf 4630618117) (lf 900819990360948790) (lf 4630618117) (lf 4630618117)) (node (lf 11611234467) (lf 125352782102580) (lf 11611234467) (lf 11611234467)) (node (lf 57730333810761) (lf 1103496271069052996) (lf 57730333810761) (lf 57730333810761)) (node (lf 811059) (lf 882806693175001126) (lf 811059) (lf 811059))) (node (node (lf 1695919) (lf 15033417739) (lf 1695919) (lf 1695919)) (node (lf 3288702993) (lf 119860996030522) (lf 3288702993) (lf 3288702993)) (node (lf 114912858317001) (lf 8560036922513145774088) (lf 114912858317001) (lf 114912858317001)) (lf 3547567)) (node (node (lf 10268876937) (lf 119856969007128) (lf 10268876937) (lf 10268876937)) (node (lf 102816351084699) (lf 1117015866312949832) (lf 102816351084699) (lf 102816351084699)) (node (lf 140752589668512) (lf 7674566187574735667212) (lf 140752589668512) (lf 140752589668512)) (lf 3309887)) (node (node (lf 2886000675) (lf 1026943871886327852) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 1103496267042521096) (lf 14161584323) (lf 14161584323)) (node (lf 7047274597) (lf 6051252716781923729434) (lf 7047274597) (lf 7047274597)) (lf 3449251))) (node (node (node (lf 319495) (lf 1035930178205564986) (lf 319495) (lf 319495)) (node (lf 1351106279510409228) (lf 9150449851752004452406) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8560226109437932765320) (lf 6051162634893771505672) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2007253) (lf 855785096081817648) (lf 2007253) (lf 2007253))) (node (node (lf 14026940557) (lf 864774695634239512) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 1035930177333149754) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 936849886690279432) (lf 14295916739) (lf 14295916739)) (lf 3326223)) (node (node (lf 8043618172539877081226) (lf 1116987273641361452) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823216705591) (lf 136354073247864) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 5903651739295679725588) (lf 1876069) (lf 1876069)) (lf 3227975)) (node (node (lf 3557072901) (lf 900822184887795764) (lf 3557072901) (lf 3557072901)) (node (lf 125907840311491) (lf 134702523645972) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835916005) (lf 6494019610548032061466) (lf 136904835916005) (lf 136904835916005)) (lf 864774695634010119))) (node (node (node (lf 106507) (lf 1035933476740448320) (lf 106507) (lf 106507)) (node (lf 8707655931444491223180) (lf 1026937275487649846) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871693) (lf 666607517547266056) (lf 130305886871693) (lf 130305886871693)) (node (lf 206716307161176) (lf 891820490707484740) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1466515) (lf 954865385784950808) (lf 1466515) (lf 1466515)) (node (lf 101717107957927) (lf 1035944475413495872) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827015) (lf 6051198665889813790732) (lf 1827015) (lf 1827015)) (lf 3424553)) (node (node (lf 4228112411) (lf 1008908582655574060) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 126458871316582) (lf 1581121) (lf 1581121)) (node (lf 9003074083391570215076) (lf 7231844334202947633172) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277145)) (node (node (lf 88859811120685952352403462) (lf 105561572507700) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 1103489671851704356) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130857723248810) (lf 7305658340891777351716) (lf 130857723248810) (lf 130857723248810)) (lf 119858310512651)))) (node (node (node (node (lf 1335435) (lf 15032811527) (lf 1335435) (lf 1335435)) (node (lf 1333122667527847972) (lf 14228111412) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 48933703852103) (lf 1103496269726875696) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407076245678) (lf 7674737337554715590692) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 385055) (lf 15034171403) (lf 385055) (lf 385055)) (node (lf 12819226795) (lf 8412580091001303466042) (lf 12819226795) (lf 12819226795)) (node (lf 14027448523) (lf 7231862342004387381256) (lf 14027448523) (lf 14027448523)) (lf 17249018081)) (node (node (lf 1302675) (lf 119860458881048) (lf 1302675) (lf 1302675)) (node (lf 1531963) (lf 123159531028552) (lf 1531963) (lf 1531963)) (node (lf 1576329145188204574) (lf 7305604284502109274124) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3408183)) (node (node (lf 123705863905425) (lf 1117004869317623852) (lf 123705863905425) (lf 123705863905425)) (node (lf 7121298999747529801888) (lf 1103458883646619656) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407143526567) (lf 7674638249566820237332) (lf 131407143526567) (lf 131407143526567)) (lf 3342703))) (node (node (node (lf 9463472261) (lf 864793387331960843) (lf 9463472261) (lf 9463472261)) (node (lf 12550758563) (lf 954865387798216758) (lf 12550758563) (lf 12550758563)) (node (lf 99135754527527676485877768) (lf 1103496271203270726) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2007267) (lf 101166210547750) (lf 2007267) (lf 2007267))) (node (node (lf 2214731789) (lf 125352782102539) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 116560715825210) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912724066449) (lf 828759097586614280) (lf 114912724066449) (lf 114912724066449)) (lf 3227913)) (node (node (lf 12416393353) (lf 9150611964845915668504) (lf 12416393353) (lf 12416393353)) (node (lf 846779546229620890) (lf 1026930674659786824) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6913040483) (lf 6493992581253686394892) (lf 6913040483) (lf 6913040483)) (lf 3440961)) (node (node (lf 12013838499) (lf 1116987274044571692) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 1103512759717183496) (lf 15235342531) (lf 15235342531)) (node (lf 8121032807) (lf 7010483408616565243930) (lf 8121032807) (lf 8121032807)) (lf 3187075))) (node (node (node (lf 1677795333) (lf 102263910547514) (lf 1677795333) (lf 1677795333)) (node (lf 130304007577771) (lf 981894682143948854) (lf 130304007577771) (lf 130304007577771)) (node (lf 1486230763019452426) (lf 630578720528236552) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 8523800679) (lf 101166881636400) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879587985) (lf 123155503284248) (lf 11879587985) (lf 11879587985)) (node (lf 29140480991253) (lf 981894682815037504) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728659) (lf 7305793433487435923464) (lf 1728659) (lf 1728659)) (lf 3326235)) (node (node (lf 1812111373) (lf 7379517379178834346028) (lf 1812111373) (lf 1812111373)) (node (lf 96114251522628260181950494) (lf 15034056830) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 13134550210374361710628) (lf 828747003763834900) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3490121)) (node (node (lf 125905692565667) (lf 123157785034804) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713432342661) (lf 1103512760522489876) (lf 112713432342661) (lf 112713432342661)) (node (lf 1117020816129425608) (lf 855785094605422618) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 900803497686532120))) (node (node (node (lf 1155211) (lf 123158724673547) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 1035947773277290550) (lf 1433647) (lf 1433647)) (node (lf 1062963875027697860) (lf 6125012661583527231496) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9445854497302812360888) (lf 108863999901766) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1220629) (lf 8486340027006813945880) (lf 1220629) (lf 1220629)) (node (lf 12416639143) (lf 1026940574693621824) (lf 12416639143) (lf 12416639143)) (node (lf 66526426767385) (lf 828743704692031500) (lf 66526426767385) (lf 66526426767385)) (lf 3195179)) (node (node (lf 1319071) (lf 918839888643096620) (lf 1319071) (lf 1319071)) (node (lf 175926222913568) (lf 1117018066141511780) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029942616103) (lf 6125057704176870785044) (lf 61029942616103) (lf 61029942616103)) (lf 3277151)) (node (node (lf 127005875364007) (lf 123158724673588) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217785703672605851654) (lf 1103509463061299236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941733) (lf 7305676355290286866468) (lf 1941733) (lf 1941733)) (lf 1026915282369413164)))) (node (node (node (node (lf 1597603) (lf 125353654517812) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 136354072559668) (lf 1400875) (lf 1400875)) (node (lf 48933166964745) (lf 134702926594110) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047094321) (lf 828759099599880230) (lf 7047094321) (lf 7047094321))) (node (node (lf 1302673) (lf 136354072715384) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 981894682412384314) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 6494001586253917896712) (lf 13893198023) (lf 13893198023)) (lf 3162371)) (node (node (lf 1253401) (lf 123159530635288) (lf 1253401) (lf 1253401)) (node (lf 1414164371814563866) (lf 116561655349320) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101321423) (lf 8559982881516640485388) (lf 15101321423) (lf 15101321423)) (lf 3359035)) (node (node (lf 1008894837821472912) (lf 1026937274816561196) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 9445602264933327044768) (lf 1103472077786349576) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076870068535266394278) (lf 909828289731313684) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457393))) (node (node (node (lf 10000375941) (lf 112162669420602) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 9150422830154240180278) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035271) (lf 1103509466014089296) (lf 128107132035271) (lf 128107132035271)) (node (lf 2023635) (lf 7305793449980110340134) (lf 2023635) (lf 2023635))) (node (node (lf 3288473609) (lf 774702702281457688) (lf 3288473609) (lf 3288473609)) (node (lf 105564995960976) (lf 1117012566838542394) (lf 105564995960976) (lf 105564995960976)) (node (lf 8265082710607389065360) (lf 7674638242969750470664) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3195149)) (node (node (lf 101715631349897) (lf 864785690750517292) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953559213) (lf 14631469260) (lf 12953559213) (lf 12953559213)) (node (lf 1876195) (lf 828753600296828940) (lf 1876195) (lf 1876195)) (lf 3547567)) (node (node (lf 15235080355) (lf 112162400288820) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 1103475376589717516) (lf 1613893) (lf 1613893)) (node (lf 860261) (lf 720660608680460314) (lf 860261) (lf 860261)) (lf 3383707))) (node (node (node (lf 110510650499205) (lf 116561117970443) (lf 110510650499205) (lf 110510650499205)) (node (lf 103915728511141) (lf 9150485880549023481910) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698520779) (lf 6051198663690790535176) (lf 14698520779) (lf 14698520779)) (node (lf 2040055) (lf 882802289893998640) (lf 2040055) (lf 2040055))) (node (node (lf 1204243) (lf 83571339853848) (lf 1204243) (lf 1204243)) (node (lf 1387137825643986964) (lf 9150485886046581620800) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 134154714497220) (lf 7674737322161552801800) (lf 134154714497220) (lf 134154714497220)) (lf 3277089)) (node (node (lf 270357) (lf 8412535047308448284716) (lf 270357) (lf 270357)) (node (lf 106115691372719) (lf 1117019165116268646) (lf 106115691372719) (lf 106115691372719)) (node (lf 128108474425509) (lf 7453178241490100633620) (lf 128108474425509) (lf 128108474425509)) (lf 3293515)) (node (node (lf 1026915284114751620) (lf 102263037575220) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 1103473178908606496) (lf 125908377247941) (lf 125908377247941)) (node (lf 136355080077512) (lf 6494001599448057430048) (lf 136355080077512) (lf 136355080077512)) (lf 94561490010123))) (node (node (node (lf 1155085) (lf 14631403659) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 1035951071812173878) (lf 7449485359) (lf 7449485359)) (node (lf 1062963875027648652) (lf 7453178234893030866952) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2105589) (lf 127555697705048) (lf 2105589) (lf 2105589))) (node (node (lf 117108257235077) (lf 954868684319883288) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819292327) (lf 1117015865776078912) (lf 12819292327) (lf 12819292327)) (node (lf 1549304248486395928) (lf 7453151215494289850380) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3391789)) (node (node (lf 12819095707) (lf 8412580083304722071596) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389105) (lf 126458871365734) (lf 106115691389105) (lf 106115691389105)) (node (lf 108203214782563847118798886) (lf 7674584206371291693076) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375461)) (node (node (lf 126456052433063) (lf 109959619084340) (lf 126456052433063) (lf 126456052433063)) (node (lf 13490512067) (lf 1103486373450989606) (lf 13490512067) (lf 13490512067)) (node (lf 15906676909) (lf 7010555471708161441828) (lf 15906676909) (lf 15906676909)) (lf 94566456066059))))))
set_option maxRecDepth 524288 in
private def p31393 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b8e06a8ee2a04f17f4345502582ee04d408e502382ee04b47a250218a96008280fc70f0e071e84381501d82ee04cc08e501b8c0209b27f8c17702663fc2757c69b067e3aba80cc01d0815405e292872f89a6143a395c0d909811b9e3bc872e873f1b9c3d3872a872f0e7c34183968ec31cc43b04f0980763c227d3c0391f4d405606682bea027039c010501182ee0bdc08e500f85ee07e2806c0371ef1402e0bb80b0a01306cc0f046cb8366077a04dc09b0d96401e3c987770a293aee01e8ebaa00b00ec0335003894a169a7b8c0371ee1400601b8ee49fff1b2c04d4f71826e3dc27fec03b1dc93fee22180669ff3036c24c80b09fef036c3644f5d9eba02027fac13700d53fce25384f49fe304740078f789fdf00dc7b84fed85260afa7f5c74b0d653fa602680750d4e3f4a7f3c7a31fcb1cfc39e83769fc719447b24fe18e9a1d6e3dc875a8e9f01ec14680b08d93126c05846c581361b1436487b70f4e1acc3a7805d000a0fd27efc28f01613f7621384ac9ed73dac0c74fdb814602bc15d4fd9804a02027ebc0a3057d3f4e241804d07523f4a7eac04d1fa7106c1fb4fd1809a106c1fd46cf8d9e026a28cc68d0a313f3e04f80ab05753f3635b87669f971b1404d472d8f261cb27a4c09b1e92063a7e4c09f01560afa37dc7790df51d163d387449f8f06d41384fc581ca3da23aac7310ea93d767ae809a9f87010412d8fc1836a076a363c6c701353b4604d84ad1da21b127dfcf9b06ed3ef606682b69f770bcc1ce4fb983663d3a7dbc6b70d81088618c82209f6b0a441b44fb380e608827d8c2170de21ec2385c7bb0e153ebe15483769f5b035c1c78f9e9f570d1c1b94fa98f821c863dd87209f4f04bc03142df9e5e0b7a7cbc0cd1f2d3e9606b82be9f471da439886c29f4301140804f9f851e0afa7a3c077019a09847a34f9d833214ca7cdc7ad0e6d3e662e48f8c9f2f098415d4f95851e07e27c9c70f0de31e843784f91813e3d527c7c28f1e753e36328866c9f17195433682e704160dca38fc2b106e51ac6358871e8f5b1ebc3d646cd8d9a026a7c4c2c705b53e1e163831c9f0b0b1c16c4f8382fe0db27c0c5ad1d693dfe164834f06393df60658f508f7b1efc3de8f309ef70b1c18e871f0f7e1ea43364f7981a204cc0314f77893a02c20e7c0c9039d3d0604f80a51e813da60c182f502393d2e1638f688def088c04d8f4b0ded1bd63db86f49eeb1ed43364f73856226127b8c0c900c53aae01b8eaa9edf06bc2bd81ee9edb1e9c3734f6b8dba1ade3d386b69ed30b6478d831c9ecf1efc38f4f659e5e19b2385c70b05b11afe3dc86be9ec73a9c3bf4f618dca3d7e3dc86f69ebb1b143db86bc839f01dc0e746a78eaa026c35386ce9eb71b2404d4f59874a026c1fb86c91eaf1e9c3a746e98dd21de43a94ee380763b8a7aac03900c53d4e220859c9ea301dc7a041cf806e02220e5c1cb03a6073c4a54f4381363d0c3594f4f85360bcc0fc4f4d8ba20782371c7b70dc51d2e3db874a9e971ee43634f499e861b6a7a3c04101113d16072811c8da71ee436946a5888213d20f2c6a50dd107760ee801103c9053e03c80ed029d3d0e3db86c49e8300fc0444f3f826e018a79ec29b1e7706cc0fc479f836607ea355c6ab0f3d3ce6754866a9e6f004c00f81da9d8300f47604eab8192019a1b3c6511d550d961b380ab06c91c7632783d309bd1abe357871c9e373c6c38f4f358c9e19e20dfc1bd037e1922799c64b0ba619d2798c6510d253c5e78b871e9e5f1eac796c7bb0e151aa63d686a90e6e0dca795c2a106e53ca607b82da9e4f19843258699060e19e2792c6510cdd3c8e0dc80209e43196434946b18d621ccc1ba4f1f86ea0ba439987158f7e1c52386c70d06ea1aa439b4f1d8f7a3c6e3df87089e330b1416d46d5858a07b417346ad8d5a1b5278bc7bf0f513c56354871905d13c4e3d7870c9e230a5c11c469f8782002c3a087b70d3d131e2fc845f08ed12f625e80a3098d3c3e32c834905cd3c36007801d07d13c2e0da825904713c2606980629d9b0ecc7664f0781ca0402782c5850c912d665ac8f038b5616ec5af4b5996b616c45ac4f019e02339420c8ce08cfb1a5c33e4f0199c6339c20e8cde9dff0cf419b4efd8cbe19ea394c7b70e513bee19f868a9df3028c056819e99c710bc20b8ce29def198c2054ef58816163e2c2858f0c913bce0548020837306dc0dc86489de3197c33a4eef81a205dc099819c9ddb12a40584eeb8d3219f2774c65d0cf53b9e06881770266067a772c0d1027e018a3b9c7b70ee5069e09680e5020506860d3809f03413b8e22580669dc3192c33e4edf8a4e3b7624d84c49db7034c0334ed98892019a76bc0d71dab0e3c15f4ed3895a1d2c768c7b70ec53b3e14986169d9b01f424f84649d9714a43454ec982f606740cf8ec78d361a2a75cc07d075a3ae2762c49908723b0e1d5840a9d83035422380669d7f05ec293849b0a493af624c844108153aee06a844700c93ae6233849708c93ade0dd82389d6b19b42aa8eb38f561e063dd87809d6318e4757c6010d1512ce25984bb01613ab632885a30b4e16a43018eab8cda1a44754c7a91d4f1efc3de4ea581ea0532751c6550cdd3a8626784d100413a7e31582d89d3b0ab43134e9b85920d1418d4e9983760a541004e97855a091a74ac1ed042d) (ReplayFast.packedGroup 6 0xd246a4cdd71a92055c6cd515780ee45648ab8de79a92054c6f3515980f2375c8abc34522ab0d2442b5153852a06ec0fd5151851e1e7a8a7c67f038707040e18648875f0ebc26583ef0ba20fa2831c3ab20c5453624783a90af60ff28a5c57b07f5452603a848d0eb1451e10a8e3aa28b033412a808ca28705fc196814aa283195c348513f81ae05e4058513d871e0ae289dc0d7227305ec05851379ce6109c73d5135851a0aea899c499098144c61468251225f06d411c501181a24042896c7bd0f513ace2dd85591d6619b2891d123062544ae31191298d561ec2891c65f02f2448a893d09307e944962fa85f908c9448e0d28697061a19e2176c0d901963402172c2e50c560bb2890c045020d447e03d829701614476766911b8bf217ba88cc29b03f1445e1958364a22b0a441b55113809244462b381e0a21f0124010510d8a8e19943244085856a0cfc300808504e1442e13c81ad047a088a884c0af014607ec0088066a1db127c87642c1819a023215cc2c101420ae2883cf130e6d44161ac82cb0661440e2548ecea1d7066487551018a6e155287fc57f21fb1de43bf50fb8d321a2a085c0e702950416085800f020943e61e984e4a1ef1a5c3c650f58baa1e32879c4df0c8615aa878c4cd0e3943be14b836aa1db0ecc20550eb8a6614bc1d09045073543a62ff868aa1cf192c872c5fb0d150fc60e4824c87cf0f9c00983f0a1c7010c23690e1875a0fa286fc6750c7a15b286ec62f0aa5436e26684e2863f0d1c18f50d980de01cc85550d7899a1382867c6510a7e117c28490cf0bd943561ef84e2a1a70f6427250d18d3614aa867c6030a261a3a866c2c506920ba2865c6430ada15ac02483af07d1432626584e09153117c287489b87be15ba441c8831152226c863c45f210543163918f131f11430e1188efea18314fc2f650bf88be142285ec3bf09bd42ee2a18020a04f193481350b9899a137a85bc3bf0aa542d62a18541004142ce2668508a163134c28550af867a1a2a856cf9b06e942ae156824aa1530f6426f50a7846217ba852c23106610c86163832086470b241a783229f070a5c1968f82a14701dc06580b0a143003c0ed509f8086022a84ec04503c1413606c904c8d9305ec06c86c8a13709f41b88350a13319340f050978a8a17b283cc0b920f14256015841507ee424e7f5805ca12300dc045508f81da4072291c52309a61422846c17d01da052a845c60108f9140e2818ea4a113028c2a2902c9dd73bac33e81a29db3034c01e8ed8a10f04c408e508589c20fba841c4d30a361422840c141023941fe073907d82ea052a83dc0bb20f300bc04050358bee40d207ac14b029e03d42845077857641d605784c0a0e7036c15d50218a9a4082838c2650d1541be1db83b50c9141b6148837f20c941ae7ae83e8872b0e541c6868aa0d3126420550678996137a832c0db057d418e21d840aa0c3121c3ac4f51819a3d4282fc183016141761c4868aa05f05dc817505b830a0472817c38f205d41662fc85f2a0af04dc7b4800f00c5415629f856aa0a704dc784505185260aea827c12d03390e0e1c182911f49413629381a2870b0e14345504b86d60b2c19b504986fe0a4415f504786ba02c2822c291030e3fda821c1871dd9410630b903f8a8a17ca81ec4cb0e3940ee1d283f4a07312a4816503780120fd2776c29f1dd940d629f85f2a0670b1c18d503185b23cb439a8372897f126425f502f826a0672816c29f0c2d40ae1698100a05306e40f14ec3894e3b0a808c03b00c53fa61d283f684df129c058426b84de1a241354fdd875610ec1f64fd98082032c13480889fab17e43454fcb87560fb27bdc5fb04e13dbe39e83749ebb0ec41d786489eab05c43ac4f01853e0daa77ec7150e1104e606881391ea93bc6221900499c703943dfc13102011ba637483f68f7701bc7ae47b98caa3dea3dbc48b1fd1088603982208f5f03047ee4519892a14623d3c0511edd1e963258efc8f4316a47804797890a3f523cac06f1fb11e4e02281da8f1f10c4671405d809a0172040c06f0101088e0398222828b01c40a243f980a20fe21fbc05107ed0fd602883f487fb01441fe43fb80a20fea0f7c04f03dd089e039822688af01d422b422580e608923c6c64b1de11e2609a90108f071ebc3c647198f5e1c62377c7af0ddd1df63d787828dff1eec37f400b8f4e002a3b6c7a70ed91d663db8fca8e7f1edc3ac473d8e7e1cf2393c73f0e4d1c4e39f87128e0f1cfc38346f38e7e1bca071c77d01c51d5e3be87568db31df436c47858f421e3a3bdc7a10f0918ce3df86328ef31efc3c447318e621e5a3bbc7310ef51da639887688e931cc43a4476f8ef21e523a1c7930eed1b7e3c9876e8da31e4c36f46a18f721a82351c7b90e8518ce3d2863281c71b44071400b8d46002a350c6a100153cd632f8f349e2301ec788467d8c9619f2774c64b1dd13c2e03d8f0a9dd7192c7754edf81b23b7a232c07d08c9024603b8090811b01dc046456d8c9a15b211cc07b04713ade03d8eb68ceb192c33a44e18c9e1382045c0770115022603b8088811f01dc047456b8c9a15aa2b8c64d0ae115be326856e89cb193c27244df8c9e137a271c64f09c519de32586768cf7192c33d46798c9619e2752c0791d49053603c814c829701e40a54fc582623f1276dc03b1db5)) (q (ReplayFast.packedGroup 6 0x3ce4347523f874e115a91ec36d06d60cec19b52018b1637927c1c2f51f0537be6f78209240148ee15c828d04e5413e0bb80cb209d48e60768f68a46f17e42a5845d0bd9421e07282f1210d48d6331859ca46708c413652318c0a1a443e187190f060b9c317857ea1ff14dc880860521fd48be31e86370c8606fc14781faa45b010c044522b884600bc24283a52366474c3a646a780e201440b886a7236548a61d2848520f61b04913cf5707e9489601e844900c9488e0cf8efb033946363298537231a19b2910c0f721911aa63548670a43f14140a64d1d82ba054468e46a180e606bc350521d8ad6486e32184e2a433090c04052178a7a15aa82ec73d06e50e461c8905c8eef1ddc28a457d8c0a15f290ac60506924502909d213199610ac7375213883e104466452118cda3cbc16d520f883639ea906c4311ce9482e20f841b08423a4a904ced70a65481e0ea82e1240b375c2ac5203843e3a6a900c2051c053aa67c686510c163aa434751ff840632f2896d12d1f1947f61018c50a3f73d9478c51f9847e090c64751f7881a177a8fac7ab1e5a3c62747ce8f086210cc7484e8f9d1a10d474751f38a7a15b23abc7570f6539e62ef85dd0a7a15ba738c5370aa5169679682e08b43169431e85a09b77107c73c4d2d882a39c268bcd171b76055c6964d1782ba054468b50d5899643528f8c6510d1d47be22f85eca3db0d1c7984c738752115a62ec70b0f55316e0e88f849897312c626cc5d1892054c62d4c4b989631340ab8c72989705740a88c4aa3d707542ac51e9a3c6332a8f3c70d1f11369e20d84271b4d4796635840f18d1478e20d84271cdd4786359874b07e9477e330830722c540c61629030a3bb3cb439a91db85620dda84ac3a5212937be6f7820f1c45476610182051981475e88091d59bae0b628e9c6a3078147462a285a2a39f181434751cd86923c848e5c37323931cf43e351c7841632428e2cc850416321a8e1c20d042a377a8e0c33b073946fe10482051bf946f6031801103f146ee35c875108360fd4002805ca37317a42f5859ca13705ac84d51b78c86191c0e251b5867a0cca8d9c3a508220fd28d8c4df020d46be01b80c900c946b63a2875ca3573bcc2054de5894e102a6f1cde50412378a8d4c6130a8a16728d3c46d234b0eb423251a384fe02e47ad51a1837e07e28cfc0cb01110eee26a83bb0c91467607480110201466e2828ecca3330a040f75197808e114c1f5519587ca01142b745e58bca19228c9c4b30a55441619d9104a323284407c8920a31f07ec00b80b0a31b1eac3c08552a3170cec34551898996461e33386489df71a6c77d5185807201a28c1c6612303176c33a42df8b7646043bd85550c5218bc16f866ca3031c3c3d882dd0c5619b28bfc179223d45f622f847ca2c314f48b050e18ada15ac02490e0a2f714fc11585eea2f3199c27a517787960f74010517586920dd28b9c043012140fe03e807b207d45c61508622a2df1e1c3798216a2db1df43ce516b8b6a22ea8b4c53d22cf10142d151658cba458e34c8676a22302a4053807d00f618f432e9110a2c317442b5515f839a15628aec07d00f214328adc0a722b3005c0fc5157896a14ca8aacea70d21444630b85f4a1d3180c3484fb79ad6355c0a98cf69eeb0cfc78fc64d21d1379e03b807b04e209ac2ff8dc69baf1dec3874dcf858a03e416d4d25858a349416c4dcb9aca054c6774db3869e0d9a63ccdcb1b9e082463c4d698f563cb47c24d258e261ed46aa481f8392073440f48a380f6228c692815302ae35a2692c8a300ee01ec67981511a4935562e4866c9a9316fc2aa481180fa01e46a447d98fb203e44084d49899a143a418c00d002e076a3f2c0a7014a1f941b68015014a0474418807700f235246eb90231bcd34a615f826a8b07160c3244831826a04c469447e58fca34e441848a380ee01ec03c8d0f1b6605746aa483191460d3c4184f1584e2029c04e82be9bbb14f43244dc7801a005c0f04dc19b8219b26a4c07700f23522694c07700f2344e68991591ada055c6944db79e2a1f0a689cd131b6d370635787b49ab3131423d4d3980fa01e43974d33804a01747db87949a37195416483451e3d20e632f8678905705740a88d1a8fcb1f9405480a700fa01ec3408805a08217c23f2c82b1072455c42188530caa1f941a185c90cda1ea438a82e9058a201268fc0a7013a0aea3f2c83922ae029400a811d1a3e1f940cc88488fcb2014006801707360cfc3f281db0392377268fc077001a005c03c818907360cfc40287e503b6072469c81531b8d210e32f86990cf120e600a80a5023a210c429830b22aa20e2421c82b0caa20141628015014a04740988137026a029c006801700f207e468f8d331ab2055c4218c731b621394102820d1b5e44446e04d5998ba0b6c6ac8d669a6701dc0068017189a348c102820d10863484699911109c9347e40280771a3e05440a982db189235646784d1f900a01dc006801700f23dd40ae88431a1a312c2728205041a342c8888d1e9eeb01e462d82db1aa63566389820d1ee9344e6ac815d1a2545660a8815319f134c60ab8d30a2ab20ac402915510ae0b1403b807b0cb20ba438b87191e5a1cdc16c8373038e0724150826b0fc9455e41c882b014a029c1b19157107220ac05280a706c601dc03c902310ae) (ReplayFast.packedGroup 6 0x16ec4f2931d15e54ea62dd834906cd4e9e46984f713e54e964c484f711854e8e331859ea40b481416c53a1a0b613d29cfc0a1013e0daa4cbc1cd132d4e762899276a63b075498e539b86920dca9ccc3bf23194e5e0e68e969e5f144c7975395839a25129c9d1c90d213cce32e86971e6512c625c84b101614e461e684dea3ab47542aa538f8cc61924920c54724814e361e684e2a7170dac14f829b0b414e2637f8734a70f0aac10e53858c8a48d274ac7870de63a528aad1550f314e0e02d821ca70316a43c6537f94e60d245c1537d80fa02c297ec1d525f94dee0e88950a6f30c2433b5377861219e27f3cfe70c4d4dd69b28372a6e745b43135371a20e0b6a25bc1ed0afd12be25784b6a6df0344035536d83a20b148e1536b807e041a9b4c29d23414d9e2b5804903b54d963558738a6c70ac44ba53498b6218149a453618556188a9afc4d50c914d76184867aa6b71a0433a50ef866e43bc1995359855a188a4bec2b112f94d5e2698648a6a314f49a851678cc6459a9aac29d03f14d4e2028452a6a3101491a534f8022007c1f4534d89d219226eec64d1bb94d2e32c8690a6930aac99552fb85564bea9a3c2ab048d48c632c9230a68b0b1432a82e6a687194c5184d5980ee01f404e80a91ab14d0699b8330a67f194432a865315114cf62e389f6a6770ccc19a807b266d4ce603c807b06694cde16882d300414cd61568372a667193416885430c913ca681e84c48c63173c33d44c9899218c4794533185860b62997d1cb0d214cb60e482d8a65744ac7c653298c0a16c431052af8bfa4aba794cf2909c54c9e0e492dea64b171c928524380420b44921532383aa16ec98ec65126394c861ef84dea63f0f7c833531d9f1a1c2e75a87ab0c5e1c2a8eac62b23a94c6e94f8670a4cf499c86b51019bae440298cc0f903161c3298bc6650a92192298ac0cd01114c4e321863f03ea169a988c64506614c3e1659188a61b133426f90d726170eb4984c04707d54c1e07b8f18a60b0b2c1b08330a60703dc86b5301899a4bfe024804509c54bf678992dea5f7072412352f985960ce297bc34920614bd60e89030a5e71df439b52f180920fb2977c6350c6e1672825c14d20960cd2976c7ab01f216928dec0d323794bae330830706051de63bc87a89f0314dc3298f80a17715c42b683e321753cae1a18f2aa5d3375c170517989a645e2973c5070c9137763338ddc98bb317475152e5a20e0b82971c663080a13d2968c65325a102460208090a5c3066429752df858a0b6296ec33b21f54b6e19d82cb06b20cca96cc04101154b5e6eb82dc8e1b0d243864f2f895614aa335cf2f0cd54b5626d81490a154b4e0e89100a5a316b43364f6f9ede1f1a825c14d20954b3e77f92cd866205fc0a64c5d858a3172965c08704e14b263318648a58f3e2416d82c514794b1694f866ea58702b41b5501380fa137c27083ad20254b0619f90faa57f039c080507fa0fe14ba95ece790ae112de25b80b0a577192c34b868a9f7f3efc33752b9862a2fb295bc65906921a4295ac66309e94ace33185a69e373c6c8194f17868e3e3478b90329fc73f8c7c452b18b62473c5e9cbd30f854abe1ea9160a55b05f4955c0ed02991c363868f18a55316ec31152178b9e485a8e7c657239d4a9e93c8623254b080c2bf52a38cbe13d2950c9e1069226f294fc5a50f554a7601082d30f43135c324478f8f421e3a94dd10706ed44de89b8cd0a533004c0f0529782ea0e7294ac1d105bd43ee32590fa86430c8478d8f84a5273a9c946529187aa15ba8fad1f51d454a3e1f18bd783b215ba5e9c7ad1f192f465e98bd10d1a2f5a946c60522814a2e0ba80b09e7315e479c5289851a0afa943c6630bb94a1621f85a70bb14a0e0ba81a2a3af194432a89caa38716ac8eb5081830a4202867c5f9219d03ee01980faa1ff16ac87f46a789221a9a8c6c5ad231915f632b857ca37703048dd4de3a386378a8d1c06f23451ede06087b69ddb01dc77652338bf648ca90cc02d24311a8602786a0a37b0a3c8de414582e205128c4c64f2311452e249914aa503036c899513f852244fa110c283044114660b985188f4f0a143d342ef837a0bba93fc483247d49f60c0921ea4f70a4c76b517b8bf645ea93cc5ab220149de1a48f20a4eb061c780504d82f64132817c0d7205d415e06990569ff7034c7fd4795816a1e52860c5f7218148be2c3922ea4e71a5c41c52718616210a281c1810a053ade14a8eb6a4df01c40398320a4db12a4935c299016149a60ea824ca4cf03dc17052658b6219b2931c5cf0ce9498616583029a9307446a4525fa2f2408a92ec5f91015496e2d781cd2201449e14781fe8d8b006c00781e0800f1b140008007224d4966072800f003a495e86483ec85df0bbc0fe5255836607f2929c53f0bee15b2892d1250bdd494631391290ce1448e1c0912287f30e941fc5199819e023a6dfc1af233134c602281089a3b34746988dbea49f036c06b852ca49b16f42d985c717293a3e332853d0b391e8674787a0a417034c15f478f9d1e339c3c78ce89d1f482c7474b358b96172459a4b398b5616f42dd8b3896672cd42d88b32a4971564924d16d0c453bb60648eeca1230324848524780720394097810283bf06d40ef5245899a142a085c1810215490e3248f5d248315240104f398ca2))) (q (q (ReplayFast.packedGroup 6 0x512e0bb86350c72512c05854dd807a3f2aa6dc64d0c9e3f2aa6cc5bb1631535e28f9192a9ab19fc29785330a4212caa69c64b0c9e534650a80f91249533e32787d8a99b18ec3438e4d0fc9532e06780c908a55326326864b1729531e326864b0c9e53162df94c38b922ddaa60c67f0976065c299543f806650faa5fd3a3256652f620285dea97717eca5cc5450bdd52de0e88d68896f196c25b54b59f264f72a59c29b234152c6287810b0a1152be0ea870a9c2f08b477f4c9b9936107c70b54ad880a1672a55c1d10e1552a60e38eb49cbf109c72f5413a8260082a0fc4a9283d4dce9b98558a94f12a425090969a8706046a154a589a60ee24c0c985251a2602a51c211040632ba730c48509123982a50c04d017e09e47ff509d83664272a4fc64f0d1546b61d38457235a0f0a3dfc4cb21921efc26f549da192526e02384dea5cf0d3c164831aa3934b9c19b4db58caa3552693d1c91b6a349aa4cc5fd0ae1525e07380eb0a15508603d8299284147260ae8d269a1b05740a88d0c9b7305ac06286ce9aeb35d470a8e59040638ea6bacd750422081c70f4d759bfa082c6f64d71a39245d2695c52b01b214ba68acd1502ae05446954d159a2a05746dc4d5d9aba33f26a9cd5319e135be00980669ac7340c6b181531ae9356e6ad81531add35766b881531ab9354e6a981531acd349e69381511a2136d60ab8db4972b17245ca5495839207345165129a252189aa49d493138e07244af549383a2073449d4d13869e344a5cac5bf0b6a2e528acd159016152461048d40a91f00a402e51f9a14204026fbc07f1a7637dc648841f1c0537de11f91f9083e37daa46c01b0201522e9e28100a91306e484e54878c2a08cc2f747bf81ca011c3df548581ca011c0805483838608e2a40c17f065a03d2a3fc1bb0b1a07eaa3ec27d1e9151ee2c38648a8f31ae4a3bc6df09f551d6012805ca8e7027c05684c0863b0b2418e54718302052a687c07300e2343a6a6c489092635329e4c01f003a4f223a4c7490d8551be01d81e103b617fc2b5523b8cea1a04341923b057d51b634b8532a8d714f42e7856ca8d306ec14a81f89f2303947c8811ca8cf3cec01d94658142018aa31d44703fe03c4a30c0ab0239517e0698f9ea8bb00e478351cba51a0ac48e549339602062c499545b85263f5c7675459882e12b2a1dc5f72875475614e81fe8e171c2c31491d48e171c2c33654578c0a16c46d9516d8c4245b42a954558cca15142cf54539d42137aa28c4630a11513e0248d44a89b1a5c33a4efd8cb23bf26dbc6591b6e3c82a25c6c9093213d2a24c6010571511e0df81fca88b12448d9544389160ea41fa544181da49f21c3c177026a067a1bec38706fa1a2aa1fc3a508220f02a1ec0cf092e11ac045801308c950ee29f85ee9f0f3e1c39a51c383a2470aa1cc545214d50de14383509e3b3c747c45435a3924f927c3c7211f0d3ce62bd8f38a25344a43364633858e18caa19cf2d058e1324319543185920d1417350a5867a4292953c5370f821f0c3e287810f061aac953542fa43615baa16d0a704624c42853c5fb214d50ae2a292b2a1ff195c87f51bb890a46ea947c601251d226e2fe889a9ddb061c7765233867a48ca90cc0b9243145f62fc917ca50310fc9404b058bfe2c129bbc6610d2e4dda875c69b21d550a632e9262806300c420e83a50aa20f12a13c4270056017294dd29b1f11509615a82b30161508e01c8064a84303647bb50ada15a19b2a0fc29322754dc69b893e4a83b00f4034541b8bde3adc2d35419868e4cbaa0bc07700fa11f2a0ac07900fa143aa09ccc327ad211e18c8846a82315041e8856aa81f15c42b6854107d150361a389cea817144c29754098cca168a582c54303ae15b2545ca8b1609501e7168205198d4d7e333935ea80b146c8585403858e4ffa9f6c3df08fd4f8e33187a09c9b01e403d83369bf70d1c9f147cb8f96016c3f44d4580fa4fb26a1c187066534ee69d8e4d1a8a09047034d3b9a7608f41218d429a7734ec11f8dfaa8030d241a38952a7ff0d1c18e53fd813a029c15b53fb86064fe60898314a7ef330c8c3c4d3230d4fd680b850ca7e70a3414985eea7ab14fc2b693d527e301242b553678c8a06dc9b353ef82fa03b408e50a1803642829f6c3ad00414fae0f68b6e87730ee423253e999a2395c1048e36a7cf0a6c0fd50cd8cb24332545cad1068a2a2a9f2c34706e94f8e99a91071f093bf696f8efd2199293e3328cc30c9128fe51f8a4ea7c30d1c51a53df804e01728dfc3ab235538a67148c93237e37b29eec1c9042d4f6e0e48f84a7b3028404f8368a7af199c3d053d58a7e17cc7e0856c99870b3466153cb815a102a714d3d52795330e1678020995b330c71482151959330e105820d19852a6614e81fa949f2a641a78a4ea7ab083c1018ca0a7a7334c72c82091c754f468bb93cf8cce135c1678648a79b144c5e953cb9c3e46fc65b53c985aa3d72003c051000d041e0238106a78f2a441a78a46947f0d241a38a3ea78b03a40758648a7674ecc70f820d196d4f0e26a83bca7830c2418153bf858e0b1451d4d699ad23e329dec2b123994eee0778648a7730d1c94653b78b4a1e6a9a1c66d1f1a4d0a9dac34520614ece105821519414ec61a78eaca75f07b44dc4bd397a647c2823c35b208d4eb62fd8efaa757) (ReplayFast.packedGroup 6 0x16a42bc85af014e029400b88b5117221348ef836910da0d1c0fd8ca283c7080427c8853014e003403d801700f20b2c77f81e30a2215e42d787f7103e07ec6464511801a005c03d807905963bfc0f19105014e027445888210ff207540fd82b7238e3232100c4f910a6144410085791176202441348498d324e02413c07d00f617c434093809013029c05486168403029c0548617014e005c100807d00f616a4658857511764d6c2f845118c82029c052807b00f248f419c87e489f3144440488530152029403b8019001a01e42d484e91a72149441388b51092224c26f90c907d63f148cb840d1d7e13e462b8c8902a6320227cc07d09f21dac3a59443199921262d485bd10f612d422945118b52202405380a500fa005403d807910924e2c91e811d24e2191c288889e9093199417f91d09013202463e483b8eaa36e2413c0a9014a43dc29248098b52202432e915b23a1202603c807b25f216a48ef93fd104e202442685c510763ccc4244809801a005c0f0807b00f20d1c4368c8f1011209e006801703c201ec03c88b910ae209c647c1d1191d4ff6006801703c23254053809d04220afc65c4c8f98ea0c646474cd580f601e46594cb580f601e419e833499670cec19a4c7d8b7e22d2629cc53191e090c65948538b52543c9fe8ccb10a6505444f4853814e029403d80790c7e190c32385a32a1a01e463e807b196a335419c8852aa1b0bcc91e48538632214a9fec077014e0274006807b002e16a4a8691df03c2326469493fd042232f2a86c0a7002e07e4653800d2a19543e053800d002e07ec653950d840e078464c50bb8bfa42ea94fc5c303a24a7c7c6550b803e007416a55098bfa15aa90dc3df2436226aa83c01d09b251c628794710a11541619e825505220cdc0bf80b0aa07170ca5554ff867a4cec1169340a9f713349c8533b8042052499d54f98a7e007411882d3214e40d477f84a302921192a7bc07b00fa40d25ebc5ff07ca2f5aa73c231067a48cca72c27329b7033404554d58a86075c44d54d3865e19229c9c34727264f927c3c3471f0e4f92a67c64d0c9e30447ee8c12a98f19fc29951b3976a46cc61f544b894640b28fbc41b084e47da9f5c513217d47dea6d8c38a367106c61c4bd9818202fc60b41b1835606c416c47918f22533ca638135185246cca678791026a04cc5d28027023e2f6461280c125092f66a67879117b2065409a8133174a19343278113299a512c8fb81dd17da4fac9ca8a10a3ef1a1c33f82b30732303c14d820917f946ce326864b23ed2f663c894cf026a04cc5d2802702ee2f6408f81a301660364612843100ba1ae436f8791299e04d40998ba50862047c27d4bd98f22533c08f94c70c9a192c0cc8191032e04d40998c29174a009c0898bd9085613ec3b586df0e961ae402e8095018246cc61294791845530632a8f6525bd4aae236909e97b35334614863b0d0e3084a7e840d29ca535ca738445184609dc28d8c25090a4aac060800717b243bc0b78365183d28b651681cd129d464e51181cd129126be0e881c9135d223631782d88f23533c07b94f70282531c8c9879111194fae0e4864d0c9e534a6e0c64d0c961762446c64d0c6e18d4343867f0c96193c31c888d16e22db45078111022613d41878a6d058a19546e082eb05d2079c9f5834325660e742549425295e26723c8d193299e03dca7b8141298e1934343867f0c96193c1f9811102260c3ca668b7116da283c5368655058a1e442048dc105d20d0c1ce942516e64c8c4ce479196de4fac29b858105d61abc3c85479887e177a8c9c67f0a5e193432584ef2326177ca7b94cf023e531c5f28bb51872009c05e841f250b51e402e5193a99e03dca7b8113299a192c0a0830f0cfe14bc27785330936061408f94c7081a5304a6a84fb0dbe1ae48c98be5176a009c05e805ca327193431b86870cfe192c2ec9193073a3f7c14992b2a327193431b86350c96464c14d9284a9ef53e4a7d94f6a9fb193432585dea9ef533ca7e94cf298e53dca82864d007607840da81dd1dc653fca8155058c9a00ec0f081b503ba1a1c3428eab1db609c2a81d4cf023e1034224813718423094611848509f646cca80c74b0ed553fe343868508863fec7558270a9fb04dc5f654f98cfe14cca6794c70c9a192ca7c85df29ed53e6a6794c7089653de09b8c28a9a707444cf54cfa98e1a1c33f864b29ee048c09294cf17c62f945ce831506220bd41ce905301a62f7403594fb089614caa67d4f7298e533c32686870c9e1a14a698fef2022034403594f929f646440bb94d7033a02bca7e942504e953f632780f9272953ee326864f16da074450754f981a201aca7c94faa9a7531ca7b8125176a534c27b86350cfe193c31c94fd09ea03e450789f3087e14aaa7ec64f01f2283c28d8a0ca9f7018c808803d17dd53e67f7901117762fdc225844317e648ac5f854f7a9ee192c3278924a9ef193c46994c7295619343278920a9cf18d433f863909ea539c2954feb9fd6510aa7ac46b019e125c26054f384624412a78c57d239e0fcc28984f4a9af19fca6b80b0a32719fc821829f2325536e619804929b553be3a58740a9db12147699442a9d711b41f754cb88a2114ca6594e988e6427aa73c439087e30caa72cc2908763082a71c0c1284d53860c894df8a4214ba856c6552159)) (q (ReplayFast.packedGroup 6 0x3d7488752c98c3e341a8b5d16b075221343ae848308ad423e13b827904f609fc6798cf128fe342276ac1bb03660cf42fd8272837b06ec0d9826b1a021214028823b1a0e3b5467680c525920cfc1398681037a34ce1bf8cf6837b06ec6798073037a06a400d8cf906620e6c847828302961b1c6998ceaa59306ec0d9945f04d54ae6677821119e93b967728cf124eb33dc7fe820319dd3b967bc8d09053a16340fd80111dc93de63018f78a47318746804f7981a204cc7bc8d011f07112c0354f799a1203440bb8f8319ea3de400691c7015e3e948e8c38f19ed471e7ef874f19e247163748cf2a357187c67a4ed599ee46ac14980d11da946ae30c8d08a32f04fc67b4ee59dca33da8b5c4171a05423e0b5816f19da33ac17b908ea2c70bdc67b515b89260fea8acc43d1091448e77191178c36341a888c20b040608246838cef189218747718d00a12713bc6825089a47233da82bc169288233aa829c05519ed40fe1078ceea05f3d5c1fd42ed9892107c681405580aa33b4812813501da40bc6758cf502e205bc6828cf90702448c93a82ed1f071874684405582ce05a40b6816b19d6341467c84e909e22ee402a94b319e101562778f8319e633f49f781371892340c20f811f09d213c403c8bb900aa342414f904306da0cac844864880ab01548a5800521250156249857b00e60a240278bb907ee0824102874d0ea63d5c3aa8cf519de079435d87a705c601547ad902f023e04d484a805d19da33ec011816902da05ac6758d0519f201e407684f109d20dfc0dc91171eba008202ac0bd00aa33b435080df204940be9f78ceb02d23a8e8178cec8dd31ba46838d4d840e33bc8298cf68dd33edc2068ed919f6110c2258cfd1a9a15ec1d286e91d453ede0698eff9bc601aa751ced919f6034c0398289009e15ec3d38493074a0b8c7f88ced19ee415c09b8cf900d6103422583f7107634026f1c13719ed0ff62bd83a509260ff22c1c5890b05372e21d92009b5f4cd4883932c9ae335c466d841b1d0d35c6207841519c935b65b88d27962e13dc48f4a979a4e3eda545ca8716060d145664a4d951629341a78a9695170d241a38a3c92e725cc4aa8965069e26124b9d40112c60d144b94a3f947e2a2a6b2cea3150d358e525834f1529316619e8c589abb0d043454d59918603e44a24d519f4e328e6518c269a9f19348044d478026102a69ecbf50f222f22699cf5f0441348e05a8d329787192c18a8bc29a43192c95c4d1d807e0422666c0430c9a193c6664d17808e0422666c3ad29d532c68908cad8c960c545e74ca38f222f3a64ac7911885323e31b86352959322e5d88791173132268a9915104e532063258315174931f6325830f185131c66338e151c7608146694c6798ce08341038c9298cf37b41098ca098b33bfc0bf833098af06442974c5198ae316462a820b18a1316610682151a79315e6a3949118b1314e9d993d2989b378c8e28c8a92674d9c0ee48bd838e48ca45dc347069228ea45cc0f3029522d606a94229163104448348ab86924f82453ca71156e0d1457948a38cc24de2427c0d3109300f4033484781a601aa40fc4cb25911fde03e807b00f20ce4323850e89f317f427c47cb9a3a358a27cc3df282d040e2e48102840335c493b41038206213a0f1c3d920cd068e05480a500fa01e49fa4103914e078c05380a500320054006807b002e16a43e591ab0f4a1e34341869909f2412c0d1810306121f920d1c4cb09be0f641004103814e02942d4800d002e00543e580a90f1a1a6427c807b0d06229c8258369013a068c03e861700f2405c3d281030fb2228c4238933061a07ec40f80630fee32b4638868d18cd1f2e424865d014e029403e801500f601e42d487cb0cea19ec34183090e5e412c3f247cb8cba16a43e587bf0cf51f2e424809d014e0afc3e5484780f235b44238d4e8f972124453800d002a040c3ec88a31162027405281a3002e16a43e581db1bce1a0c3c647f7841a08546c247cb801a0274032807700f609ac45a87cb11561fda451c0a5013a068c45148b580ee01e462648b1880a078a455c241047e35e2453c5a921ee213a436c33b1c99215e2fd903e8ff30cec3f242b7858e4dc20f1c1e3014e027442787f9114e0adc15f8de6856f21b43fc809d014e0adc1098215001a005c0ed885705ee37f2453c6832701224e6e58d5090f734846d781571ac921be0c580f91ac9215e053809d001a005c42b486d814a02a404e80a722b21fe4006801706d61f9465a8857856e215a3fcc5a923be1f9405280a9013a029c2d491df22b2003403d801700f2335491e864122c60dfc3fc885783b6083410a82131bd51fe603b800d00f6005c13587f903c1214e32685ff1df5213ea7b8c7c909b3d5ca2148278bfa35641ea94169043055c691481f814e02742d482bf23be45aa404cd171ab91fe603b807b0bfe1fe2288cc530a22313c11e8c548a2308fc1208c9083c753dc0f185108ff30cf413845118a2231f23fbc07700f633cc677823d19e9144605480a7014a02748ac91110b5251348e8820089f302a4052807d00f2197ca2693f483c7078c2d48c7d0cc20274006935d00c5080645585ab114d078e10084f9014e02942d481e30a2222ec45e884f23be0da44378347014e003400b81fb03c2328c1038c948a23078c10084f910a6) (ReplayFast.packedGroup 6 0x3b4675801502d205bc6768cf905f244fc14d8c492a1e33d204cc015014a0514058810f19f2026467883011a12444467a8cf705ea0dfc9cf4301802a0264678814506c6341c07880ef1772160c30b41458602043c67c809919e20bf40a28d011a12444467a83fda0da33da180c10f19f20c0467b82f500a90c0624080a3021e33e404c8cf1009e03b46758071012e1b3c3b083011a12444467a8d33057d0c0624084a7094633f46398cfe821f0264678804f01da33ac038809702de043c0a283010902129c25186cf19fa33fc3b08c728603043c04c8cf101e203bc00a8bb90602160c6838363814a082c1068cf526e23122180c617021d09ee1048c48828b005405280b305fa02c424e8d00821f02646788015014a342408780b305fa02c468084990936125c67e8d0519fe4534a488518821f34240768ceb02de0264678804f00e2025c06f8fff1eb61d0c7ab810f028a33f41fe914b19f61034a0e82ec828b13bc28c8d0481bf125424993f48133458c04c4097812e037ca0082cf17720a2c1418d0919e6179c9eb40df812e09dc04cc01b03f1025e678828119e609ec00e8015001e0a24684801b1772179c04b8d0509e24a7204bccf1050233cc1438cf904f60cb467583170132025c06f81450eee1b5a13dccf104f633d4052801504ee0c041438cf901620a0467982891a12006c5dc8f110bce0ad49e78362860333c41408cf3050e33e41448d0904ee02945dc908906da0b3c2f383010f4142261448d09094633fc2538cfd075212a4682828119e60a1c67c809901be0c5c1968ceb028a1b5c3b08456a05b05cc02a82f519f13af68768c49090e0bf475e8cf5205a341c21d8cfb284e05c435987730a2940b624f86192a193af624f8ebd19f6418c9644ebda1da3124026848705fa509c81686b719f205c430e935b1d7a34220b8c40d05fa05c40b6817319d633b467c80792112509c35d8769227a127c89f8cf5080a40b2844c11f211140b624f861d205a3422a75c04d090e0bf43ac87630f5d4c4e1669313262d51fe244828b1eb541ce0278cf300e61acc3ac8cf71d4733e40b58ea28d431acc3a586b5081a41b421f844519f233f467d8287074a51fc67981af0d42037c83982931a12124c2bd83f6a0e751fc679906d19f21acc37a80a520e608ec7d9822126b952ce0a58ceaa8ff0a34a75500782da33f424290071a061814a56500782da33f41d28485081a0fdc8038750a27b0bf467f848309593ee625380a505264dc400681031ff6341a7dbc44b1f6d3dde1498f769f5b080c1058cef1dc6341a7acc3a5092610442b983f70eaa1aec0158eff19da3d646788d4d222233d27acc3a5092610442b983f70eaa1aec7ab80511eb233d405f820f19de3ee417b8cf928d201549ad8cf29eb310440158eff1f5a33b277fc0bd024e01726a6c2f91892036c0528bb919e2081467b8cef227a0e3c0d2c26304be3b2c09a81a499130bf402882f91db233b467d816d081e3d62353c2850445060e2b9818319e20a3c89382bf05760cfc64485ff0bb20c1c67b41838ae615ec8818d0882cf035477f40a59a9a34040528487030a3412052c1831a9a340417e951102ee33b40528cf1009e059c1438fff0da251fc353818ea8ff027c055836f06e20afc67a46a7830a1a9c68242fd8182031417e503b881e40ea6a6c0a519e251fc62494b31a0e54546a68cf4aa2b52cc68380a52a27082c678551180e205f467554b3a8fe3124225809f1dfd51fea3f8183830633e2a3fd4b31a0e0294678816701560a1c0be818502ee33ac6828ced00e202f4a3f951119ea544ca8a86db031d54560528cf1009e059c8a4875919fe12542488d0919fa10fc1d99200aa270dbc8325511814a543e1048cf0aa1b3b3c68454eb84a241caa59c0a5041a33c297cc4670981465e06180bf05fb33b417c8c48814b027c05582fd014a458c0fc80111bc7378c03142fd813e02ac08f947f1892018c008916303f102960558c49014a1e7c8cb40a5a966341c624804d02ce027c05585730b1a164c2c88d0919fa124c0c1817d02ee33e46758ced051601c405e90950d8e33ec7af80a503f251a40d48cf3044208ec1558115857633d2052c0a5177207d497c82fd022a443c67754b3989202ac109900f99de33dc17b8f3a8d4f027c055811f28fe3124031801119ee1a9c8078cf08d4f340ca3f8c4905f233b40be8ceb023e027c031803b19de0a1c35382071a0d52b6a22851729231d0c3a846a7824e312408f922519f601ac221844b19fa340406286a6a8ff340c093817719d949d612882baa477458ca34519783fe4be46774f09842633bc67b82f71f1d3b9606b900a9d7b17a467942f99e123b9468380d119ee04fc7fe8cef042233d48de838f05f248ec18a4d6f888235bc75e4f798c323402784ccf11dca341c7bc8d0924ea33d48cb8f0928bf081c67752759dca445a7bcccf11ef249d467a54238c3e34027bcc29301a2474415f4ee59ef234247728cf724f633d2a0ac16b28030bfc67c51aba35634029fec0db1a02121424393f5a12633f29f0c11f02394f4e01d8cef04063edc67a538b88863bfa9c0c4430b2644242055379801a01f404e810319fe341c033844b1a02110c8b58cfca6e3034c058536782d609f43ac535d99d60c5c0a5535b80e60a0c7ad52f9840a33dc17b8cf0a21f)))) (q (q (q (ReplayFast.packedGroup 6 0x3e7c678426f99fa340424281151892106c17e82210032013413782f119e60afc67b829119f23a8c817935a85e302943a7426f8442029403e8fdf19e233f41378d09052602c2137c485022a312420d82fd0032013402c80a5051208146778cf7071e0dfc6768cf902d60be4679907326b63d5c7b683f70f4e001417193e100b9095ea348f8f04e5088605782bb090202bc08a8c49009a0164052823b04de0afc12b826319e633bc03981ad040a33c467b8ed706fe33b467c80bd02d6458c14186cd1f2a1bec76a8221296509be05782bf02e32ee41c88cf6803309bc678857302ce341c00c8fed1a1215ec67e817121da0bc468092811d8a422c15c42f182ce341c00c8fed1a1209bc678857b19fa15cc0b890ed19fe045462482f119f6418c05782be85e3123c0158427235a153c2ed417184de33c40b38d0700323fb46848289014a10fc68082f10e9e13bc6798d0500e605c2178c4a5093e341467f807502e100661378cf10ae6059c68381151892006482882bb1a1202bc13b8291051a15ec67e906319f600ac17885db21da40d2178c1671a0e0454624840d087e340468182fd091241cc0c1ceff060100661378cf102ce341c15982f11a0200640c18cfd06aa33cc0398281212605c621d8cfb022a31240b894ea86ab0294201874e8307059c1378cf105660bc4680823b1a0e0454624848503060d5467982510a310d5668282fd022a31240268073050206bc6998cf902e61bda00cc16704de33c415985731a0e045462485db003233f42bd8d09040a33bc1288ecf094640d200cc1670ae609bc67882f11a0202948768019094a0d542538d0886ab341467f848300ea0bf41b78115189201341448d3319f21a340b986cd0dce07b41aa4019803202c2178c5731a0e02941b18d090af633f424c8ff9087e006600c840a84df15cc3744211852609ba0b3c1151892059c7848cf082cf04541068c48822b04542b98167083233d20b3c72d042234240b38d07020602942ba8d01093a0bc22bac167259104562ba8cfd02ce341c08a8cf10af210641058cf4883315d467e82111a12059c6838103014a043c6758d0119fe0bf4242841907523b4c1fb47518ece12b20dec03d00c504562ba8cfd042234240b38d070206029414e8a990e5a02c424e8d01037a187c08a472d82ce341c06980d5235515d60b38d07042234247dc8cf50aea0354a114575842234247dc8cf5094e059c6838103014a0bc6058829d2a2508460b38d07042215cc2ba8cfd05e23de22d0c0672212351a178c0d51add08460b38d07042233c4a2f82f11a02084467880d5224633d417c91c4882733d467782f9851a49d2108c5a11106084467e849302ce341c1788d011d8233ec20983a507ee1d5402882f919da454c67982850ea25054367919719ea4544396475182ce341c89392552571168610881671a0e180c08180590b421d4401d81b30042151c91a47518c06059c10885a124761cb23a1c27f1eb51cb60b38d0705e234047608cef042233f42498cfb08260e941fb874d1ebe035467992b9035a0a3c306c2bb04761a9a108c21109323404178c1670eed08460b38d07020601641788cf5041608446788cef007606cc01083ab076e51ba178c1671a0e040c05280d3238d059e1788d010896059a178c2f919da0bc40b68d0509de33f48b5905719fd0bc605282f119ea034c9bc872d19d618346848d050942471a396ccff22d61cb467e460d85e233d49bc80a519d6342430684431ff60ecc9c093d319e11836243851305e233d476c8cfb09560be46768cfd081e0e941fa87510e86145c80386050c1a3224296887699d7128c14993708e5b0bc467a80d327150bc602c80a517721cb467e8cf7088604dc7fa811d00d2028c27582f100263bd2396c72d19f600f42248cf7026e01a2396c3a5081e121484782fd19ee014417c8ced00b2029409b811d1ed20b8c67c83f50ea23d5c3968f5b213601c49ae4acf890a103c7f447778c32341a374d163224d1b5e8408d048133026417b92548d4314fc2b7459199e605ac9ad43639a0e164406a8c4906c633d424e950f0142163430b45919a0e0d8c67a849d014a163c67882091f5a31222c7c29d0b1a463a2bbc3ab1b950d8e683849d1772036c14983630aee130467b80db20ca0e4430082ba8aef16346788fb7189210342228d0319f600ac67b927b19da3bfc3508519840a33ba1b1c49d1d9d0c068e88cec828b05b48a4410f81b63dda06fcf3b207d02668888cf0812f0174001c00303dd016604c80591a120a74678800f01420a4c67a82091bc6312202cc10f013203b4675807101e203bc04b8bb9028a33d4146828f19e633c418080590dd231241068d0701be163c67e40df99e2013c24986c705fa02f46808d4d19d901661808099028a33d41478cf1009e03b4675829119f20a34679831901de0ce40878071012e037c363836319fa15ec3748cf7189202f402c8ced026a23da1b1c099028a33d41478cf1009e043c0768ceb00e2025c18080df0d8e0bf4680829119f20a34679831901de0ce4057801d081613bc21f8d051a0e1a342bb8ace860303b46758099028a33d41488cf9051a33cc18c828f19e206bc04b8f5f044d05168888cf1028a312400d80ef01e22ee410a8d0719ee0bdc0fe859128f5051604c80a1001e378a087c099015e) (ReplayFast.packedGroup 6 0x14aa6ecd18d077e4b443d594330f511d7e155875e9b9717cc2f682990c2d0ede30283b68def01cc37b4d6fa04614ba6a6d50b20dd34ce07293a09a1308dc0e24d07a5d249e2682c1d125d23522681c2b11fc91dfe949877e9a03132c86484df008e0fac00e83b1075613d40c28131023a421c8c44cff8692472a67ec1ed1c3d1a862fb86a084331bb410c4cfb83aa1e04796888d0aa933e629a862921d217ba67bc22719eb190c4544cf38b7a16ec59e4cf1858e4812677c4cd08be52c427142218a7e089c2fe86a122fa010412d822099db16348ea4ceb891e48fa491c92301f2284a670c69b2315322624883f5190f540427d40958e9a1ad41fa809500b93216341852e99070d141a78ae09893125c2324515891a14525dcc33d046253e49674b398bf64b02599c0cb14ff00fc04548778be609cc25191a6828b49340a247b78bf247ba3d3c01f04720a6491b47778eee1e9c64382051bbd1e9e107820319091dde6ed8c83041237623b7c03b00d11d7e2df86052492496a3a1c5fb04620cf413947319436251c92d8a1c8e5b03b496d46fb8b9235541588fb08dd3198433d46d787c2138a367c18b01f24a6a31fc68329c118462a384070b3918360898a7a8beb19442c8ca2116d6432407b858f252a2e222c7d31f16a115e602d8cd28aeb4dd43114519803a004c080448181f22832238c07d094244e220cc4b508fd104e19d839a88072a642f743fd9ae2109c67043b78b5614dc8b64363a03e0b621aac5ff0add0c0631f90a885fb180ca1d42f985624172178c34926690bb62fd94bb04da180c8b8427b8bf608c42f9426fa2fa0f3412fc0210a9a08dc113c45f20b1088604480cf098d07ae067808883d3191431e8302834b121c0b987588307039c0a6417181861d0a0b3c0c520c1051659c8b32822b185c25185f281bf033412a9134814b116402cc5f9212d015605081f8803306cc88740078032045462480a501ae33b400381271a05001e02a8cf1000e059c06f8019014a035c67680b3022a3124026820519de33dc17a8cf902d60a1c3ac807319e644c40a2836f00b1059e00c93fd0149051602a8cf1022a31241028cef014a094415c405980aa33c400382e301be1ca400c80a501ae33b418b835919f205aca1b4055a2c6001e052800719e21ba43318166800f006405280d719da001c67e84ef1a0a05b406d8d01090e340c08a8c490862493c06f80b3009a01540a2840514b221dc02c414594fe220c02cc1e90eb1015600c80a501ae33b406d8d01000e33f42778d0501be02cc08a8c49009a15cc75e8cff03d60512003c0df0e96006405280d719da036c68080b3022a312402c841b090a452ca218d0919fe17a46798281000e05b402a86d682cf037c3a58019014a036c68080a1022a31245dc86e90ae646842758cfd27fa3f4206fc76b0032029406b8ced01b6340408a8c491a0610c409384fa814b33d40b38059014a037c8b1811c81bf044c67a80190142045406f8c488133125c17c4019803202640b3ccf1022a09ea04cc01902ce0a74684923902ce0a746848019022a31240b8820f19de08546838cf7087e111467e8d0319f63d6404c417182ce0a746848019222e00645dc817119fa164c83483b7030649549af82ef19ed060e08a903f189105c608a8c4902e2059c14e8d090032083c677809919ed05c60b3829d1a1200640f981151892083c6778cf7222633ec7ac8d0282cf006408a8c49041e403a00cccf502ce341c0c1801919e2164c374401982e2340467a80a504be006424484831a1233fc149937c803309bc12f81a519e60a040398115189233dc0b88d0105fa33d400c804d014a3d6c7b68dbf05c6088468482931fda02c43f2837f19a9088667a8019034a33cc14081711a020bf408a8c49009a09bc0398f5b1eda36fc36686fb0d9e1cc40d7822105221844113834f19f109be67b8cf520923a8a12fc1a519e606bc1408115189233dc0b88d0105fa33d40c1804d015e120425284a71a0a3424816822180e61b3437d860c834b04546248205082505c667a80a502ce341c0c18499034a33c40b8874f19e606bc21f84c506c6342494080190572512411d82210dca3d7c35342218572045462482051b7e33bc171825f19ee4aec18741a5851e164c8c7417182ce341c0c18499087e2ee414683631a1202943a78cf3050a4a0400c81af05760a440b88cf908d211c467f8cfb091e0e9c22b875d0ebe3db437d876f1b7e089c1a78610830700640b38d0719fa088413783631a1206940c184c105da124c08a8c4902e211a42388cff19f6105422b8fe107ed0bb61d483a519fe0be467d4183888a33ec1d281151892111467d802b1a06103424983f70eaa1aec0c1428d89823abc26241a585e2059c683826f044233f408a8c4905da33fc17c8cfb082a33f40b38d07044209bc1768cff05f233ec1d283631a12124c00c8115189201341fb8f5707fa069415f8cf919da0a3405e859085f3111497c41a584de045462480a51772081415c8cef034a33da176ccfd02ce09bc1b18d09092600641d482ed07ee1d347af82bf05720a3411d8cf3035e1a9a176c11505d909be11080a504de1d3c679426f99fa006408a8c491a0209bc67f8fd30ea6079417e82f919e20a046df87b705c6414a17cc21f04de08840b38d07014a48bc2c785f485e3)) (q (ReplayFast.packedGroup 6 0x17d42e492109b4322ac5534d9f8c5635526cec72f044a28626cdccc3004215348c44d8f8ca6499268dc5d123e531961a38c6495ff17749294ad181f223aa55cc72f067a089455c4a4b87aa1a82386ceb90bd909a607b82250e5e43245b142258e5e43a41348a4b044a0d143868ad115fe2b4407b90c91a360d141648d8f0e2e1cd43d58f8a9a37285c1a28aff95fe1c8468d831c9adf128c2324d1b82a2346a568c0f721922da2386ca4b21d2089416482690e5e1c3450f82db0e121c548668b8e8e1b292c87482250e5e1a0c38685c915a12bfe34187350f820dd457f91ec95a319541a290ad0cda06243d4852f1d4e144c8f68a208e1b0d1416482db0e121c4c79687150f6a1cd47c5422594961cbc19e8683044a09a48748d9b0e1a442456090c91ade144c1a48f31225a1f0479685c70b762b440f192c713b12b4678c89ce93bb147c297470d95a227743868f1903121c242978ea72739366e19e872f01ee42c2525d0e9044a0cf43978269147229ec52585131386366c78e8a7894971a0c29781891496366e07b90c914d5292e15b89c284d30894397826914f609a4874872f149628841a28d8f0e6a1c7a6c7c2c91e5a0b6c07b90c916d5292e8308269867e1a0c525851304d1292e93987bf21d24ef45254c6b885610446354a4b867a0894874872f14962abc4e18f891e5a35ae39a8694949728dc52589c2844b044c1124c6586ea3e6c7c642258e5e36dc1128b6a8637249c07c8a16844b43a4112831b1b6e3194a688d6b0a260d1c79887c70e7a057c9f24d6b867e1a0c6b54c65844a43a419f872f063636dc3418c650a2635ae08d8d2a98cb35ac63288d29ad73c74492818b056d31961a3818b143e50d4798431b98ca0c6a399c01502010c6e3978b6b0e5e08948748347123a35ac8748683067e09a42898225068e0c6c34ac2b11f550c6e39a87330e423a9c34a86930c0618ac18d821f297535ae6b586cf85621b3a6b5d1cb14250896397833d044a319455742698a5609a42974d57876643b490094ba98cb1efc9394269a4e6413483e42258226089212cc01d00260422112c33f062a046c0898db70d060cfc0898d2b067a1cbc0a786870d1208ec08290891aae01c48918c65009a09a42998da1244603049ec80cb01ae366c0038d9302de09f40128fa91b3e35ac12c8d8f044a3d7c363848509de36726b5cd9304d617a430e8da484d30cf484481050a4e35ac0a9800704d209946bd820f1b25448e082833d0e5e053c8448d57224644c401b800702a635aa898c6830a6644ae06a8062a2471a1c34480d12445445e0898100a1d3445c341833f067a1cbc874907f219203dc57d8a9322462b9481e931f15ae170457b5123858e2bec2fa9210a22f0cfc39789e6a0fb14bc09a907ca223185484b49eda39e27b2884c33d0e5e2aba874c72f067e2ba2858d0c9155d3f7602485671fb9423e089830e8903120448e5089a11e4224466508f81f2274a83ec1771a55418e082901f1e0d4186397833d15813ea624187ba9a5734ac0ce852e9f0703547c14f8782ee488a6dbd01f1e0e432257fc18928151cbe19e90870e5d2a0683090c89497057c0ac8f868f7b27347bf89ba8e5f1cbc5b9833f0e5e432407b907d160228a419e8ac915063e241a287091e5a3d9c39a831d02ab05541ba472f89a642c4285908f067e0cf439787bd15fe144c5638db720fa2a023ded08f16e11cbe19f872f067a42c45758a9509a6142c28990d701ee41f44f482c714960b6c1a787bd0e111cbe26990b10a16144c19f833d0e5e418c3e187ad140a283c81e933d1f191cbe26990b10a16144c39791ed068e0b1c7d487c10f8e3cb439e82db02a20dd2397c33d21621cbc22f8aac9f5347b47d49402a1630cf4846509b868a0c72847c33d210e423c341907f1681424e8498aeaa11f0cf48475093868e2ac2847c4d3211a22a2845c3472395422607c88ee9b6f0d141648db6a10f146c837507f8f7e3cd283ed0d7022603947414283850e0a0c70e5073a0ba4322837d08d21613c7678e91eca0db05449f2506393ae27a48f68a28951751cc0a54531a80a146c83e8530949b29345455061a80a146c83f410b821641f4296505d81fa03fc010481f8c9e207a22dc45b2a0d415e2e194b6a0ab083ca51505380e65282828c209228d31ce2458c72a0931a6c97046e986121ba281dc485207518463318610a07f04bca2e502f8a92521a816c0b528e93e460978f90a05317dc82a4d0f80de343a80fc4cb2939403e06794e8a00f103c9144fff859a4c5a7fcc5ed0be6129c93544bf887212fa7fac0cb01153c8e0228f229d0b0a3c89d4e838202041402390b89ae304f445a4cdf80860eb423683ea99af125c97c438580f205f4259437b86f60e121fec3fd1ae2107c20b841119b10ff61fe8cd70856108c66f4cd79d0610c466b43fd87fa3a1273ad1e91ce93fb634b852a9fd30a6c0ff4fe19a023cd27efc54f0bb13f46300832f25964cda7dcc703049d3ede14481ee9f5b174c8b24f9f81fe0f6c2714f95a2a60cc27c7d25b25e63eba7bcc1f503893dde255946c9eb3181495391ce9e2344ac3364f098a7a226a774c60506cd3b5e0c593e49dab101433184cb09e93b4e30090ae9d7b14dc25b4e8d9ade43221fec3fd1d193abe2e98ee89d474c048144de38b9e477a6efcd2b0982) (ReplayFast.packedGroup 6 0x262c67085f9130e4c744f849f993124c744f9490d82c2093a45ec46304f50d6e3dc92b9105e080416487b10d5617ec45e890d13f20d6c6708b2c921b17ec585869b1df624341ad49f9846202142fd833b2872215c30186130c2a4104954904708ba0a848778fd119652436118833b28720bb430192a906ce0a841a18f7b073a01047fa48bd8f621aac3d587810c0a49e445e92a886b708c419d863b0c6e0cc489e90a706b6185a417cb350f7227e452d82c50ca2484407b90c916311ee69678b3685930804164882f0f7216ec3dc810315b627e498c890d16322c3459184cd21ae42e407f83cd04bd1ee67c687ab1e5a1ee44f08f1915aa03dc86b8ad68f733e343da873d0f521c547538349256e48541b986030f7253041019344905f33cc4ff82c525ea2c7a3dcc7b905e225023dcd43913f51ac6796930721910b261008a6114b620bc91f8a55137a4c8c52b895714a60b24007808704dd0b2641782c906ce53ec1a194fe8593180c302943914b908063dc92e1167a2a945938b2f04021a6c540420194be2b7c18e8709059208040af82db13f90c761a78ea71ece3c8428992e50639080610086b10a264b960a19244a5c32cd43dc92e525d20b2497092f58caa27fc90880f721ae2ca2974d2e514c226f47f1930314ad4b9651a89cf0caa0b149089303153d4b861a782c90caa4ae43d4871505d14b3ea8189fea5970ac49cd52c9a8d24e8a58ec603297d1ee63dc8b1ca58f087c67c47b9953a2c7c52a94d913e60d3c3dc81591fc533ce6798b36a57319b47c6865514c146a630986150161320e4558a431156320c5464da18c2646a424f9096915736841a288ab14c14a6e13881b922713a5674a925a9bb314dc3298dd8a52b17e4a4f5293854248ca945cea109c14a26a4b8e82a0eb028483a419d814602b40ce52818b7e38224c5c9f7295e262a93dd30d216549d62ef8b3518853cc60cd85329baf375c798526d83aa4b947d7526b83160dda8f3c18b01f2479a07ac0f50a1949962a2941aa4ab087c2f7524f8c024b02926c7030ef63a5c2aa821f0a6a17ba91fc5bb14bd48ee0778f68a2970cf48a55239879a48d61f0825ea46308c4988827aa45f0f7c110522d87ca4654271426f84de0f848be4fbda7e63ef281cd039065a22a281cc5f908be089c2f88545207148a685f864324510c96a7b853f1faa0c94110522988be089ca40850c864b089c1f18237064a136a90ec4d928a2008212fc3eb1152052412f5205a04219228f9c2b10ae947be7d7936526b147a62fc918a85fb087c17e51dd8bfa11fa38ecb3302020414075871ca3ab17ec7bd823104f617c43228c59021d474606b9288a38f105472051c5874a0f028d6c5bb295d46ae1018ba0a34f07b42da9230a32f3c7c15d51938bf617ba8c7cd8518c608146bc51778baa43da8b8c48507e945b63c08f2d111a352255cc2c5157145ae3008274a2cb1edc32190bea2c7083c65551518a6e16ac2a9514d846e0cda8a5c23121860cd432282cb030e3c048535149899a3a92884c649065e520a879c6450c82191c2d19369270942162f685f30532520a804c5fd07be48727d1c5d507b219d434090f29e9b1934999929c9ae7193c9e284dd1e4526be2a181b30ad9224e4d7919290f721ec4494d2f9a5e055c0a98d729a5f001c0a88d2e9a1701e4945487b90f605740a88d0a9e7719fc2954de9966a30a26a5cd4b02ba37a2747c69b0a5d2cd62df8b349a3343241f683e90bfa47ca078c3a5159e53bc1e14055807603c40d9805502261dba2d0c06f00ea34622ccc483095a3e8c04045979d42138a0fdd35f282503c607881b30b2e16642d081b3007649540fd810d03c2029c85a946e9d03417427145998b3249540898596878b00cc1e24a9980660e941e245998076166226dc64909b3136c26c80208d973a0430e8e568b4300ec0f0853d28dd16660d98f4c8b2f00ec03180a10f3e03c40d985990b1a165ca3745998d9616842cc46cba8ce00ec03180a10f3e06cc88481e08b3300ec03180a10f3e03c40d9859928dd1676300841881e3112401d81b303c21674078803b013a018c14e81131e7503c61e5859d053a3cec0d98a990b2e00ec6a7917701e2293a2cec03b1a9e06cc365859d03f6029c0f0856127a11b2e0d99255087a00ec0f08561246916763329149087a00ec74790090b3a1b2c30086430a8e42128a4c03b03663e9c04e80e522ee0782804d149007640228a4ce8f087a458283ec69724e6146c83e51478a6605ec29551118a7e44446e5513d84f6128c85351398082078245ec2a1117903760cb80dca26306bc1408222a24717ec2a6822f0bdd3dee19e82311ef544262e88e8e8b43110c9c08593003e168405081fa9eab01ec93648b980e23d52195c17f065622e2798c53703a23cc2880c54b0a9a4172877c33b0661015602a8066a1d307349bd50cd807a0fba858c365266e43ba83fc07304f23d6a262c0db09893e4e7c9821ca0c308c4a1d4f6f9ede4a32826c47b245a11da7d4c1d118b616bc8804f9b88be0162798c5af0aad1cbe9908643113509a6117854d03890896397822504d23cc45c04f8ba4a60f542ee4f31844a1cbc341907f16c53c7629b8d048d630d14358909a9b6f47741704da5a7e641926cec2b125e92ae632a92108cd719ac7c442699b3a09a455c82c70e5e))) (q (q (ReplayFast.packedGroup 6 0x51662fb81fd242626baa29cfdb26e151461558f10a89312c423d4e41846239026adc3e30add345668a8d5b000d50de1179222a86b4e1401f8742a86714d485b542f8a6a483aa16c5370afd358e2548dca9507426c67b8e9a91772a0c45d8d62a6ff4dfc57a4cf7843e050c67b530da61a45e2720c33702fe060a0e2c53f038a3902901d3e527261cd43018721240650eaa13c60322c9508e2a2911b1d6e167a1b5c33106d605fe198817f066d3fe65a38ff915c5506e8768ec30bd94f1e0568da88bc3153481085e100f617c2961c51b24392c0605792c28f4f152c3d38e9295072b2458083451505179e05080a30c2d178681085e70bc2029c779533f846a3a4a911d4e504d9229e45393c7068e0d2451b520f8bf2416474385eca3cb171c9074ff98692298a782c01d08c651c2779c54b0be23bcc30b4e9388ba4162291c4610a45397e99f866c9cbb3b0c3c74e438a3e14b266ec45d206913167ed84c499b7336c2054ca99952390a66cccd919ba10ac2188e5c99bb32fc2118cba99b3397c66048219042312a214c6631e0a34ca212ccdd084a10d4214842f19b13a2629f85f71ff137962a2835ba7c60d6c0104daba1da37948604da9a34a372a6d3cda71b5210546d54ce9a3ca31b2673c545103d339662f820318c133762128cdd0856108c6734cdd99ba10c47444cdb815a3d12212ccdb19ca10942138ce899cb33942168e92904321ec102882098a3314473f520d8bf211f28b1d20d22c5484ea348ced28753a2e7458ca0a41f16f449b51d9a426488a652cca708223292720c6a11a8a40d2654d1d9195210ac72051d98862108c65251639cee483c6684e8b9c62106c71a4115822a17ba743c299047117c62f785f100fa40826f8c1ed1041336e7458e870866336a64ecdf123b232741048e069be3389c8b18df09c37327470d841b1c31397e72f8e629c87390c6554e499c1a106c7084e439c86109c7244cc98ace33227a4c0b71e9139be215841f1cdd39167228ca9082e329a722c41f08623912a0ad4151955391e6558e470836392283bce531ca2105465b4e759cea41da64bc1cd192d505672184151c8d471e05080ab033d41de6548ca5081e329a73ace75084e106c71f4e75a38e39126ddc027004a001a696c0bd031d31466dd8cd2989b31340b08c50999f036c83b4cc99cea33246968ccea41b483466784171995483620f920ca80703540355223a80639ca8f1c601244533268f1840f1991500e66884151ced4846376821ca16b42d496747798ef219b2486cfaf05520724486445b8596116c661510da21a4904527506da80641b47c450dda1ae42e407b83bf21ba4842a09c1c70499502e25c8532a81313e490d889b01fa03fc85a4f1580f601dc78a5401a4360f7ca6a81d90b2d4ff603d807704e54fd67558ca09f3b17447ce53e18d1250ba76cceab1db209d2726c33d1c9a4f8482e50ad868a426c0a890ac996713e4a6a8cb326414f86168822d066e31640c14e798bfa39e4a4c46b18caa1ac433653d9843e4b9a9ebc1d125bd4f5607c93d505c14c6e33887b50e7a1ec437882a91f5e072410e812126354e1e02d9386a7ab083c09553d3838e3c229e8c3d128a54f0e02d8cd08d631ac43d5539d81f223fa9c6c1d1039a24fa974d2e914514e060af8fae9eb3195c7ac4517890e145a8fbc40d23ed4d160629380a177150485d51698ba245a252dc81114b540262fe9008a4630cf491845418a824d122d0c0710b413f86267938c90ef21dc2f74fd18cbe3f82193c3271fa14e3e03b9504a54f16fc9534f598b7e3d6228ac16d0a294e2e26994b0a6cf030c9b3416782da059a28bc16d0a2d4cee24894ac84df204413751f7886647da3fbc7f726754e162fd94e6a7031214a2c537d8bee4f5265accb529fd4d0699c9340a6f723fc27b8ad4a6bb101c9e1492789ee249a9a8cd3926b9135600e840709a943ce1568faa9f3b45a49aa9350858309841604f018d363e726d8c4d30a364b8a6a9c1e3207a2d4a6a1c1990281143e0bf8f008a1b051c287850d0c8e350a287c1470a1d343631d90f29043354c68688211b6131765338c5d14094de600e84d589aa4e828b4c66322d14b96972826c859319a41645179a2f2435a9bac601293d3d3629e86630996407c83383d11e9947d691091f4a6d314f499e44219cee10846685365820a001a9aec4d3271d248627b8920a68b0f3ca84501387a2404a99ec3df2a114cce26c8508a62f3a8459653118ac207ea983c3d1103e0b34809c53d07ca404a97cc11902014bd6326853f279d4ba64eb834713d1100e8a984029f2b1a0c7ca52e5a5b209c2970c3e5259f330c8c452b98ede50742b85009820616a4a0883df201215ac2a1905c94b7435c52d90b8a47f52740805179899a52c2292c09f01461492883c64f099a192282fd49d0041410601c84e2a027193c7508a4e9feb0c0c1b0c36120bd3cc611282729d4752748094cf39966138426f83cd20b932ce2678ea120ba0f842724b2da0ba1382041c47b0a12020c26c4b1984da44e41384adba03e0fac8334aa58c8613aca04482f899a20ba540c4b31e6202c252fd2ad25b5297628d917888270d642094a5b879241724fccf85220e3eaa4c5c1f5281120be3278ea28f730cf4a1642c9966a0b221adc4d5271d0b263dc835b105e0b2410089f90c9e) (ReplayFast.packedGroup 6 0x280c4df86550cda1ea43da873d14160c741a489d1266a384c4a14a459092291432a85c313c63d949eb515d84063c3a797d3291e5e473a52ed08321da297286ecf8d0f561e0486e90e2a223438c85c9399141143aea57899aa1c73e343d5899319f6280a75ec5af1d7934262a68d089e0b13347824e89a9ee3a22809c5f720253a162a48e84a16b152c99f4e938a963a4a267c4cf27210c061808fa28107027404143258c9a0c9243bc5fb10ed1c7601f871ca0d7457490e5039a07248a2809c0af2221042e073810a864f01e41934ff9819a4e3a7dcd28921ad3c5e07b84e49c2708c49c28d5d286a003c00990db1e2e1914a3790c2909321247094f1784f644f4232499584620bb2424c849128a2654a818f169ef319545384413860a104a4cac849140a28044a2c64f275921264ca95031416265442485c91ef121264ca8945109217247c687ab0f02457c1df8f0c928b265450085c9263a25127bcd31d10912d763158f790f3526560f1899516b93de6796932c932b078c4ca8f170b923e343d58f2d140e2d2c0e492669e2f078c5a14f0da172280a4a2d50312893a06a818a009c27384ca818a049c27078c5a9483b90760fd2424d503128512ee5fb8c0b040a2ed206ec4bb00c2037215fcb432a06280a0f1c1e3075e2bfc74082bf0a7a0d54694864d0a7a2f5c1e88f791ff2404a15fce81044a172457f853d1d020d541d782bf109228342ff8877043e2dac5728f1715550afe57f853d1d020d542ff8d1b1e1a384c0838669075e0c544248fb927e60afc04f80d7019a052c54b4fb989a608942ff827521c651c2424caff0a7a3a041aa85ff1a36078c332864d059621248354e8183c62bfc740853d29ee4c1c3504f79902213345274e818cd2384c1d78aff0bee0c543508d1b283a0ae42e48e81274a4dec49382ad0ca244a465b8431160d3a061d786691c262bfc2fb83150d42346ca0e82b924a6078c332853d0b92193471485930b1a4994165918715c6280448e931b1335395e6a293328b3302ec2cc451d8a3a11848594e43a9ee3dd43504aff9cae2bfa6f7c4cb1d011c360898e0a833b067428f852d093a1c3257fcb411c2653dc3508aff07ba078c1e58cc324a6111429f85f7075e19348c38da9033a390a653cdef194e32627bac1191db30f941e890b49caf395c0f14e85859a3de272bce0b1c27044c0f14e0ba1922a2e80f92f8875f078ca7b86a10a7e0ebc1e892e083e307c408a43af96821a840f18e130bee193477d866903c617dc326869b0d42494c67083af0ba23c345458e0a875f193434d853f29ee19a42ee83dd07960ebc66186672699384e29f83e529ee0f449674a8ba80a2a2c2984e0b8a7e17dc2ee934f23fe184c30a91a5047217ca68fcdb314cf0bf49734a6393be276c90a89cc875f111429541e383c6298c0f183af0b92299c32a82c50cda1eac7968d1f0d364cb47ba89909a3f078c5a04a679402078e0f18a671a3e078c2e486550cda1eac7968f1901ee435c5a44ddf9f721c3a68fc1e31409333e331948a871b384c668820f1cad078e0f1838c8ac717fc13a438d871a0ebc78090490936130486480ff28e6027405080db19c60664875839706760db21c6c1e3075e1a6c7ba866906220ebc34d864d1c16347c7ed8ccf1bbe14cc0cd838d1d0a01ac345856318e1382e1d7869b0cd20c447059253242638a22b1c56320cd382ea0e806b230a03449f083a0875f19a41d78e0b1db2089432690c70d3a3f5276cc669075e382c18786a124a617dc1ea82251db2484c29f917306ca501c29f86a10bee0ebc8b98e0b07be229a07ac45f0f6e09ec6e584a9015a03d28b9c33d046221da705c3af24a61a84a7b864d0cd235741b28e0b061e484c8b98449114e501a8b9c30f1aba0d949a78f0d114e0b542ee8de5007a501a705c3af044a1a842fb92530a7e53dc3348bd707a2488c117802107b2382a7fcc22f224640d430984649c17193429f90c9250e4f126aed3851093010c3a143af8d4217dc929853f0c9a51ec1d78849079e0f8c22f87b70b12357426990849abb14fca7b864d266e520426d48498d42494ca3d85d11aba484c15c8669061e38a4424939f1ff2382a6aed47b24a6484c1d782b90cd20c3c2e885f70d4214fca7b83d11c52507486b905d29020d04a4f90870d390ebea3d92530572484c334830f0ba21a8429f94f70c9a0ebc78483cf07c638a4424939f1c1635744534e4f8cc64a72705ce0b1c5a080c7274d5d8cc6520494e43afa8f6494c15c92130cd20c3c2e886a11c52212401e80a3234a0ebc34e8b41218217dc3268d5d0d420f44929853f29ee193499b94811d42160a1d7d25328f61a842e892130cd20c3c15c853f1c52212405191a52182162481a80a1007a50748b985f729ee19340cb83af210a44247a69247152d52061689480a8f72bfc9298669061e484ca3d504d88be1edc6e585e7093a413257fc66915fd3b362c58ecd218146d695691b4a903494c9098d08924f249c58f547ba4a61a842249475857238a2a03d4071c1547fea1d90c1047202bc8d25131845e21da257c4af08fd34a603d8077013a029c6944f619ec244c2653cdef23fe329aa2fc2b128bd4e261239389266909261558248a8df31640a6546d8d0215baa33c3cf1cf10b0602082c0a8bf0aac4c1545d896614ca7c5cf8b0d41)) (q (ReplayFast.packedGroup 6 0x24f63a18f22927748dc88d823700411ef62ef8c428e87007c94c437583ba212218ec45f22f109be0a480ff03d609ba174c4cd1022193c19d85f9207a42fc4548ec70aa6052476e80cf04dd055654181550f6d01662dd805882ab1c9c3018f0481073f8426690db0dae097a02cc08314d201640aa82e9295e0c74a608ab9038e03dc1768fb913490c76534808300b205541748655010619b4a5787b50e7a29a4a608ab9038e03dc176815f22ea25ec86b897885db0cf411892330e863a4c03b8087266e4d045808ff885d3195417489ef05da25440ac8a2085db19b43d886ab0f561e042fc935913623a74301845f09561edca19847685d3195433687b50e7a1ea475385f905da08c4174939b06920a8467c94a924650bb632a866d0f6a1cf43d48ea705d249dc9cd92b70a260ab43019165128d0ba64f289e708be13348598e130a2615144f6415580b229a40aa94af05d2258c0ac8a7a85d329a4041805902aa52bc1748f8d0f561ed4796873d05da0c74385815f038e4a4c1bb431d85b60b8416181c71e550bb6534895b12ba3cbc22f84cd0a121514289896085d325540ac8a4882ab29a48eb89cb0cda1ea47538f0d0a8a3aca02cc08300b2055432a8ab90cda03dc3d587b50e421cf417490ad05da2adc86b8ac085db057c8ba42e98caa19b43d48715157203dc17682e915e6435c57e42e9858a19541a782e885db2a4486b8a9282ab016418e81550f361eac7c692d1151208943858a71038e339c86482ed038203a416a415582aa0dd451c8a7b1eca3e321baca6908be0dd47c6938b0f790dd6796815506ea3d947c480f70f7b435c53843758f0229a45208a37099a33bca198e1282ab020c5288a331f1a3f8c3d587b501ee3cb4390873d148e435c5a94059810629a48eb866d0f561ea43da87211d4e1cf41ba87bd00b205544ea405988be2a0c4ef93a900b2298a3dec9ef139a1ef44f38dd9028633d21bac08323ae19b43d48ea714d226ec4e589b9068e47b41b385130c0645944e1431d810629a44e9866d0f561ea43da8f2d0e423a9c39e831d295e25cc49d8ab9127a057c1ba493d930a25944c085451bb124ee4b1895520da254a18ec08313a619b43da873d0f561c843d48a6912760c744f3893d02ab426c1a28154863b1c8418e8a83127b24f417889de863b27bc4e6831d13c924ee4dd89cb137243cc49d4db38e863cac043933696a72d4c524436b84620daa5a9ca7b20da28e24e9c6510caa274c8eb49b1a95e28822a9c4cd2472131a041c5bb0106154c4d889452a0628a24d8d50316a5154e2a98db3010652bc4d84db38aa6020c51445539b66154c04194af12c619548fd80f71f73435c4d6455394d236cc32780830bf2338453491d70cda1eac5108781099a117c6779471077e006ca1785529b67020c5a994af13492d4e0418a1693a752bc4b14693867e1a6c75884de8a1b3cb49eb44e3818e3b4202cc60300b1068e301943882b3117c13d92310c8640e2042c231214a44f404290468107020c0ac95031431020e5348f8d0f523a9c3d587810ca2117c04181a3099a42cc70985130a6a1a4c5e983430c061ee485b8cee834705647c687ab1e5a29b49eb8a0e8107056453481a308be17e47c687b10d56138c2a28059044e384c30184cd17a629b42898db31562188419d850d046e12ac04191a889c729a422f81590bf23e343d48ea70f561e04328904d0c8614d42a5854d217e144c349834313a6154c1df8cef241a138c19d803f0fed25867c687a91d4e3acca5791cf12c1274e7c687a91d4e473c5b7496b8c6e384a0acca690bf2056477d86370d360cfc7588e13128a3e343d58f2d14d64f5c50641599f1a1eac5348f2d02b215145a98f2f1bb2274c78c94af01ee25aa4e9c9d31daa2752797ca691e1a52bc4ad8ed512b93c364e189c11dab13347094b538d3617e419d8ce1293e18e45a98e138f6e42fc30193cc9bb33e343d587211b664b9c301896d843e446a0accf8d0f5629a434d87211e5a384c6ec8ed51e3252bc07b81591efe25ae4b590d712d93b567c687a91daa3c3450e831d13b53c367c687a91d4e1ec43558f2e9dab284ca2b89d29bb33e343d48ea714d23acca57896112b637644a94eb3938627044e491cf099a4faa709c69b0bf20cec670949f0c6e41345a9d0eb14192d0e11894390c2a0daa534c5bb14d226fc32a810d038e3acc1df8f0d140129a608683eb838e1c2a086c1e3021a2d4c08681e316862d2c70981e3021a2d2c5a18a070cd23ee4833901f2106146c53483ad07d63b545ac4fb981ee43245a14d0985a234227b2c7ab0f6a3cb4390873d20d93c163e392b69c27044c28d8fb894d304340f18ab914d131961658f2a965b2ae453e4a8f844a0d02406c64f099a3ffc52d45c3843e4e5a086c10d2a06282a086c5c30b9219447408849101a384c54790dd0b92438c26688110596193c4a18b2d021a52748869110965b3e343da873d11a2062c7d74a8f93c652bc4bb480d8b923a044248a8f1eca3194a81880d13a2280c1a384cd1e0a0d9c59686032245319642485c91d022a3ca818c649ecb3e343da873d0f561c847968f65128641b44b44f659f1a1ed439e931d055a3eac4e84a8f95ca278c54793031fc53cae8528f2b246531964e888d103163192527c545149d29163028ebc8b87540c52285c31d02) (q (ReplayFast.packedGroup 6 0x7ae5b18b4102b22d045b9924f15d605245b68ab11c36283a0a4cb6303422d042fe8b7321f62bac41381eb0a8218c45b791cb0686424c50782cb0666228c0a48b05133918c62fe86610c96485c29e88bd26ad07ae32581a1168217f43458b7321f62bac33085cf0ce62dbc8e5834321260b2c31892608343283c43781a116de228c0f5491f83920aa45a948a383920aa42da891f16da228c5a9c79b0f4628fe37f8f2d0e7a093c170815d1f5d247e3af8b7291472d045b18a4126b107ae0d08aeb067e0cec5078ab1058e26745b78b4116c64cb4387877b24b62a245b641a183422bac19f833b141e2dcc558899d03d62db46f18b710b9207246b441eb956226745a08b6303aa4c8c7c28b710e1e477c3bd85a922be15541df853503d506860d0886f844a26720d0c6830cca08ec1b78341034208ec1b7834105961a1c5b1853d230d068650781c904760dbc5b681dd2a062dc451f85a9114604140d0886f123d28fe1548cfb0dda1cd49ee837324d6079c1a1891f06124982516c90701f227ca3dcd3f325c9128e5af8b93218e2e2a193c33f214a08c43dc92311d260cd42518ecf064d26ce19f85fb04621ee491884a3132f179c76792e490db0aac99381c91bbd1e7e8c8805929a11cb651f80591499178e2f184f4884b397421245e389ae4092283c58d053a1e7a209d2a113fd0ebe46c83b711bd0e4e4f482ad12910ba6008948c82fb39147234147828e14fc333864d05964b6c324817d230e3a920a3c4130b920cec88282370596051c6d394f325b63c9c2ec81dd1092141c5fb8e151faa0c141c992ad09a642fc174851309de0ebc5a94507882653cc0ee88490bf23c9c0a385d90a0e338444945078826172419d9105046e0b2c0a38da7046a21b4a7992db06b219fc6058f89040612eca298c1a8827051ca798f27082619345ca85d908f707740ca8bf688274b6c95691050596051c396811310da53cc793918709a614fc81085e3172a17640ee8ce1293a3a0ca6888931b05065651689b2828f297c2a28665220a08d4165886d29e64b6c1ac8f27220e05240a3841308be17a493e84610a0e02c46ee864903ba19fc086819529a204145e48bd121d226ca209c4d325b6051c33282cb0a8a441c882823510da53cc1ac833b1e4e14246ee86490d0a19fc0ee9097294e46a40ca810508260e7406f8ff708f60434a688bc9132e26ca209c1050d0a035ca1090a301a211ec08694d117922f341078b98832b06542094f899f9e4a5a4d9d495136528b60e88a2c9e3719a4a3381e299bb180c6de46799e363e22042c53f251e193419e81590462429c13d8cdd26824cdca2590c3010a31645a18ea5149d18c633c86311f2919de32e86769abb17fc29f82310d4245cc1138d5ca09b419c27083d119b634ca825c5cf21ed411e2da82ab03da52d499350418686260270dc1d108ed326e2df936096bb51445ae936099331724a28477d83a24d1c3808f130efa4cb43178d4892ff0ac44bf4c559c36326c2188417193125fe155897e989f313c8fe8c548e4f1cf4389872720d940e64ff8f85154d409e19e823120954016a0689e0a00707640eb80209fff0c3433083149b7736ec02e4fdf881e3f7a7fcc6490abe1b127efc6c10e8a3d5c1d28acf078615cc7ef4fd781ca3d747914fb98d0211fa7b1d38d13d607244bf4f39889250724cfc99f03922842797c07700fa11ea747c4e71de925ce4b991ce93f317e407a904c88ef0ac44fc43d587aa14fc95785fd1b9611dc8604dd78bfa4a42693cdd718b50dae19e853f20c208c49478e9326824cdc14f836a9a4b1a6c81343af9d1e283c7478d2514da2dcc6938b6d0b923e343d48ea709a63cbc5588d69038e433c1d74f2f8c9a3a3c6928a6d0b922dcc7c687a91d4e1ec43c2866709a60b2c8c38ddd0a6a53c45b74d278b92415c98e8ab129e62672692ce8f141e349c0e386551a49349e171805916da349c52588489d1f146c7474f2b89d213c40dc440384a207720f8d15303e2100a786c4830f5d3c1615882ab12f13b7615493889d6747442964e91815e3f5a725c60523dd0eee1dd84649c27105c65f449d893a185a57fd21b15fd376625490029b7b17241b34dad863618144914d6180ca489482046778b9e19da697cbd70c86137a37bc61328750a060d782810ded20ae6978dbd1a5e20ac6b04da7a2a64f9c1984d6389be0f4482e4b05960a00840ec90ba99f304640104cf58bfe07641f292bc97af17fc2a181d70add190e3218bd71d4133a6755847894b743c452d84cd0022070e0dc81c296ef4f4498b4b53820a36b47488e4b06363ce44914b01a292060c2704a898bfa14fc8264a8396ee2e1c8788b5a94e314fc08a4a6988be51c2531d40903c529461ef8e789483180c51bc53f0f6d28ce0d98402917b0f3c1f18cc28a97152c45e8e4093df2e542ec8e0893db0ae459a85df1c11277e0e8939493a707444a649cd83a207344a349cb839a074445f49bb9b4e33a24dcc5191fc10f36340868907410ef62a2840708ba0f341de477f8efe45424d8c1191b3526168aa935893030b2c85249739ec645420e1c1c3244507ae22f84c722fa483c00881ea92cb46a488d4963a9de47124b0ceab200a167606a847e87af021c1eb859c92b748dc01049559ac617b24a9c45d00412546301912488ef17e422c849d08ed) (ReplayFast.packedGroup 6 0x32469f80d107ea3782292c1831b990fd604f815d18e62f52151c0c9194238c46c180b30056017435980d51c6a09e63a5903a82cf035471a80618c3e38ea02fc0d51c6a38e46c1805f1c620fd469f81671bc2034406b8ca11c3e009413c8e3300c20a8c2cc427981a2328406b8e1f0a4a035471a84871b0602cc25687650d7e2dc43ca416780de014406a8e35090e360c059827902ce1f6a13cc52501aa38d42438d8319f232840698e1f04f2387458287671eae17a4a218e3299f3035471a84871b0602cc3a888b9804a360c35b8da68c131d6c22b45259c7a149470f80d301ae014445c80d51c6a121c6c180b30c121d446c18b6f9eae456a45ccca1004a378403780d51c6a360c0b386b31b4d0fd602f8e311c720fd471980c91942035471a8e3916de22e47174b6f9e1a1d943ad927e917338cc1d480cb1bc205b40668e1f00a2035471a84871b0602cc45c8e1d244e41fa45cc043019a0324714825b03be159c9be43f5819637840b680cd1c3e014406a8e35090e02cc1fa86b720fe18745b743f5819637840b680cd1c3e014406a8e35090e02cc30e8e3d0bd2387483f88b91eae0fd245cc0cb1bc203246508d83000a369a1facd8301aa38d424383f480bf22e471c805f19f238cc6ef8ca101a6387c13f827916df2dbc71e4ddf90ea387c06b80d51c6a121c6c180b31bbe37ee35d8de38ed212b26efcde1004a360c6d34cf981aa38d42438d83160a1d9c3b286b70eb61afc67c8e1f019a035c0698d3f1bc232840128da79dfe38da67cc0d51c6a2ff413f82791c7a387467c8d3f243237b40da927f1c5e15dc0249051194203446d38b171bc1369e051809d075610f4010840b1dee16549e24cf9854203246298e3d01aa38d42bb927f1c5d2c166c180d51c6a02cc256405f80be22e669f80cd1c3e21d606a8e350c3a187c71e8e3b0b16179a02fc06f01aa38d471c84870166028c050809d00be37840688ee5194201340308e33076621d445c81a51b9a38b40768ca1004a387c6c180b3013a38a467c902d0d6a1afc5824cf981da2ff408f93ef0cce13ac71b8f23024a361a43acd8301aa38d405987db8ec612b2030cca1004a013470f806f01aa38d42438d83016602842cc84ad047608fc3b18e291c3a22e40d2912f1b9a0cb4716405f9c7205b403780d51c6a121c059809b0312360c06a809d17fa013465080d310ea110c030805f1c6e14b43ed81231aea0ffc27984eb1b0e06e467c8f9090eb14b443a4d8381aa38d471b84310846105c2178ca11c5e38c471d80d30aee33de70f861d1c792f566c38b63972638ca292c0d50c3a38d20b4c61d1c3d035605980db019e035469f8ca1004a05a471e8b630a4a01745ea93e88a4b05a471e80d51942149471b8bd5885610d420f8e2f1c7615dc7184bd189de38c25c9c1531b9a039c90f452581b6387c0678d3f01aa32840b48e3d16c614945c5cd2316e308fc5b7c5e91c3914967198feb1c621ad435f81691c7a035465080cf1a7e036c70f90510aee14947174b6381aa328406c8de116bf049c71b416982d238da292c2ab20f105a60b48e2f01b6387c13f80d5194201340678d3f004a01bc06c8de1016610ac77f86b30a4a38e424a816d0eb1149606a80cf1a7e03646f081691c5e3284012842b1dfe14940a98dcc8a4b1ad435f86b301b6387c06a8ca1009a033c69f802500de03646f080b30a4a4d9c71680ed16092d4ea208e32960b020411f91431c39149604f80a1013a124c2478e311c66466c28284b10a4905a606d8e1f04fe0354650804d019e34fc012806f01b237840598bfd160a38c42498e37083e3bfc359874b26ce1d64716816d02d238e46e68e2901da035406c809d16a6420433382fb1e56443a5a9c0ed013a13c427483f507463c8a58bc15d1b0d2c1627780d5194203646f080db1c3e09fc02680cf1a7e01bc0598e39092a05b404d4aeb9bc232840908f451b0d26be4d7935495631b6c05f8a6d8562063a520cbd50d15170e37f85c30bdd28fe979925a946f07246fd48a3855207243d58a3f0f6921be32d83490c0a4cba413c2ab039a3a52348d16f24b50f5633093c0829305243018b7316822d8c3028f9b16dd05260a483d516da01645b88b7316c629b45a085f90d222ac40ac899d25ba2bac95b87c70e7a2dcc0a482f114d91a4632c834f0d210f560a48a6d16e619645b18b410c9a17f41ea882716e21a648c58ab1069e21bc348c6910f821c849738cf71efd21be5a08a4116c5209e5a08b6314822d045b9814914da21bc1a78ab1104e2d8c8f8851325aa088429f8227046e0f8c835486f829229b45b9865916822d8c4138f210d22144ca134827829229b43e186318f5a36d21eacb73029229b45a08b6315d60d243188b7108be28dc1ea8603162e171c1b3463195d605245368a0f16e60d245a085fd1dfa472c0e3946b16dd0686110853f044e08bc86783e309b105260a4863111462db20a4c14916e2209c0d08b6c904f05245b885c916822d8c32685fd104e14f45b9886f05562674947845b230d228e5a08b630a7e27e2437cb4116c64cac301845f212d18c60a48b710343540c50741498342477c0a48b7316c62bac1588b6d0b7e2d0450781d108ee2ac40ac81eb83ba0ae470441a18c9606845a081eb0ce63f520f5c1eb1e4e2674155814916da073415c81dd1bf9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70471a8417005e00c448584fb025e1b7c8dd8ca0805f07040ef83191c6240f42068e371c6a00c40008a7f1a7e00bc717844902ce3282017d03b005e258a18cc43b20cd077e2068e37038200c400081df207a29fc69f831906521b7c35c902d194210f48334329806213ea18cc12f08a5077e0e0906707b2077c9a987a5172a38ea0efc1df20cd0beea7183a704b7474c35a41c1a0ce0704000825b092e130a12dc25b081a070400084bf1c6238dc71982fb1c72126c26142fb875200c46444279aa0213f212dc4bd038300040e08e3109323ca20e0d0671c6e00c423984671a7e38cc06a812f1d750356650805f883e0ea424591e1205900c60188ca11c6e04946c3811f20c500c606a8e3500be37840e085271c7238dc08f8ebb1c5e09e422584411c7638c4a22874d0d4604e48088d87006237b2075c105020203ac26f41c180be3b9c6f041a7a122478c0e740d581aa047c7f780d500be37840e08d871efa00fc5998ca104b6047c0008177209e069c349819e84b7035402f8de100022ff412d832b1b0d096e08f8b331efa11d47c341df800206f20e0c32b194106966e3893c81ab03547178001023e06f46508e37024a52146c340d5823e000406a840d084e01ac65040d59a7e0efc255805f1bc203540e081a5014e0e0c0ef8fa4834b017c6f080dd1942069411d907b0d861da43d741a580be37841c18e2d01ba328402680bb00de00043d787650ec61d6c15d82770eb206940b78e3924fe2d4c6e641df9c5a01e403d807d19aa373470e8479063220fa0e0c0d51942387c69f81c10d821d743ca861d047e38f40ef8e1c838332841df811f1eae38a41958d87008a070481d8e3109d646c20e0c0e51b0d035669f80d5001a00ec6f681c11c7615446ba802f00be378406e825b0e8a0f1a13cc11f0165096e05d875083c309e43a041c1823e000403584431c6e48ac71840d5823e035206ec489090e38f4a0f8e3881ab0004031405f80be361c0918e3681670004035405f96be3284012cfa7000300946f080dd1a7e03246508001023e04846c3803f1e0d000606e8d3f019232840668e1f000238e40128de101aa38d405981c11c3a017c12d8e28838305b424390530da229b202fc0dd1a7e0324650804d019a387c0008e39004a37840b680d51c6a121c02f86450c82191c05980a117fa070411c910906523734716807106e251f206ec0dd1b0e00946f082fb013e054c29240dd804a05746f040258146027c05090a301ae34fc70f81e11b0e009406e832f82ae3732012c32f0d82027c05080a3214634fc0688ca1004a02cc040432f83c2361c04f80a10146428c69f80d11942360c35b902d0657049471b41e1813e028405190a31a7e0344650802501ae017c32086471b06035471a809d17fa03a4195832f036e3c8c1d18c5303c2076c2a78567047638bc83d874907850cbe06880d71c510cae06b80d1008a38a217dc00100be191c28580d51c6a000471c848700be027c079832b029638b419782cb02e6387417d8d3f019203340658ca11c3e378482983710da234b408f8aea85f7017c1958e2d01e6027c0a5832f1c3a000471c817301aa38d424380b305f6387c06b80d31bc2328402688b926b50bee02f80f3013e052c1978e1d065638b414180011c7205cc059823f07ea32840688de105f60dc40ae818f1b0e047c01c902a87eb035471a80011c72121c059804d004a1eea17dc0011c72035471a84871b0602cc6f186e0854705743ed40dd80be1914320864701422ff411d823f0545000606a8e3501ba38bc00082fb1942538c359874b20762f4217dcbd101ba38bc06a8e3520760fd43a64001823e0374717805f01aa38d42778e31090a03bc82d8e3705f648ac71680011a7d037606a8e3501ba12145e842a3a212387206ece3701ba017c2768ca10546049c0928de105f6408c6c344ed81a237840648d3f00be190432382fb01de13bc9d0812f162d0a8e6c180d51c6a32842778e3102cf51dc8dd40dd8146028404e80dd1bc2034489d8ca11c3e017c8288e29036e444a06ece2d0312059c65080d3007a0e5c71b81671942034c70f837104fa05ac0008d3f00de017c6c180d51c6a027c04e80dd023e048c6c384ef1e8a38c46618051074620ea06ec06f1e92219c42c80dd0f9d059e0b580011a7e01bc02f8d83016601340128e371dfe1acc3ac828302a63734197908c8003360c05980c9019a032c6508e1f1bc20dc40b58e3702ce000443a4167824e3dac77f405f81aa38d402f816717fa122424284831c7a38c471984e709da17920b3c1671a7e38dc2cc8ca10196378406a8e351b0602cc1518dfb1dfd0a8e1518e2f0b32328402f809d17fa009c0148d871bda13c42748fd690eb049c026816b26ce2ac2151ce370b3232840b38d3f0196378409380cd1c3e21d415141679c6e017c06a8e3502ce38bc9158bd083bf17a493f8e3282cf0274051805f01422c146f0913b1c3e16646508d8316c6348c11d8243047e37b470e804903be159c0b34b71890638ca5b1c09d0146017c0508b051bc244ec2cc8ca11c6e2ff40928d8701ca13c42748f5d1e4638a2582c5991942009471b805f1b063bfc35d87691b06035471a80b3013e05742568d8709062d8a3edcb931b0d16662cc8e3109de017a2ccc0d51c6a03446f08e3700be4d143b283f58eb6) (ReplayFast.packedGroup 6 0x146c3815100c1002e0058e3904b234fc71b84551942024c19480bf1c6a387c2358099058238c420f8031201e043471782792889002e0028d8704b234fc71b8031001611ac2368e351c5e00dc65094e30d6a1a8ca1f8bd0806f002c12c8d3f08da38bc2358e351c6e00146c3803703c238c2030d00d1bc100de00582591a7e00dc043846d08d611bc06e8dcd0766018471a80051b0e05446f0817b011e110c7fd920119ed023e0028d8702a237846f68e2f09ca000471d85711dd61544a6140618016096469f846b1c6a00047a38ef100c2387a01bc00504b234fc005846d1c5e00046c380dd1b9a03842358e35011200146c38e370066108c0188037008232846f694e30d6a1a8c36983c703a203ea005c2591a7e000404780051b0e0844717803301ba3734070807104b234fc71b8031000208ec1148037008232846f6804d085605446f0847104ee08ac70e81ad04461be435b800b29c601741d28e35013238c2114c2591a7e0004045421184b2084469f41e183c250fa06ec2591a7e01f400080dd1c7212842828181016249f40a7801b001e03cc0458089214a11bc114833d20860a448bd8b1884cb1d143b3934481bb096469f845504ca38d419480371c6e121c03e80051b0e00c4000909108da38bc019842301ba12b43b38f570e8a1db4a2283c1078e140471883a300b2127c84684f319863fd206ec2651c6a115419480c501ba3782194cca10182024a132c2591a7e11540008bfd08d60ca471c90912332328404980bf017a387c6f085fb072a0994765928286531414a1e431980024562032ce37000a00c4000813300ca00f471784e511610a8e2e484fc84b300140b18d8681bb510477790d11dcd02ce09980b2813311aca7a843f088238ec65080bf1c3e0b0463340939c6e38cc0028d871942009c01880931c6a10c402e86b90dbe0ca2049ce371942000424b80930986125c0028d87004e00c40008bfd08d6119c2348d3f1c5e10ac02e86b302ba055c3948de11b9a342c941827706de0e541be908d1c3e38b418b8b8b02e60d4c3468e3c812712ac71b80051b0e32840138031012612d4235846709ca34fc717842b00ba348c48386b50d7205746a186a30dbe2b541e38501055a16ec7f340939942000412c809919ae314c6388439058238c469f809301ba373212cce37000a361c01380311c5e10ac942421180024aaa0bac4171c6d024e248849700fa0014018800100fe04b46f081751a1638dc13b8211012605cc7168297227e03b470e8e1f047e052c18b8361203a328420f8dbb0d661bd43a590371f65084671b806f092e01f40028001042202d405c8ca11c3e043c3a7913f1c7a38b4346933b1c5e0eb475c846721ae50ec86642118922014404d412d800a2c5a06ec00502ae361a017c1030002187c30c8e1f042238f2012d4e31f9a3c32002c00501ca009471a9067248e328406e82a2804b0014012906701ca00147178e37248e32842158318804b00947188499000a38bc71b80310d721b7c1af825920ce491c650842b09fe00bc2e48e3a805f00147178e37005e00947189067248e328421584ef081603942c28d31020a04b4089852f28da0b2212cc0251c6200141da84df04b10d7e35a86a3004a38c40028e2f005e103422084b5087e328471d867d00560d7c1d184011e060f0a1afc0251c6210fc71d8103088203945fe835f0c8e19047918c7086bf00947188001005e12d453f8d3f087e38ec08186b706be37840a98dcd09de00bc1c28277211a00040128e31087e38ec081835f1bc2110465084b514fe34fc05a806f009a38e4297816d0d061a6c7ad8235092a4c14198850f1c790d7e24c81772016408c09685270a5234ac279835f060510be24c843f1de90c66018902d0547347469f40d580563bfa012c025000a419a012c025063234fa012c0d5000a01fc012920c81ab38dc018800114fe34fc1518e33248e0352151c00114fe34fc012c0251c6a38dc0028e2f082200bc0189247194240b4359874b288a38e4293818505463782012ce37000a48ac7174005804a38d40028e311c6e3b04650841f004a38d47608ca1201e34fc018902d0d721b7c1948e36804b00147188e370062000420b80250ece1adc2178e3308a634fc8168fa71941114e2368a7e804b00147188e37082e12140128ca1018212b2217ce37082e21320b3d25f0a5900160238001000a328421e812f00c90016072802f000a38d421c92731a2e1374217932102cd10be21c849900021302002c0051a7e039406ec0311c6e10c481686bb0ed202d425684870912120c71c8e3d1c6649f403e8b8b1b9a387c0a980dd1bc1001671b8031000229fc807846d1c6a38cc241845319420304218842f0ece1d9435b875b00ba001422b4453808e000421e8066885f403c71a800114fe38dc0608431070507062368e330906103421e843b194238ec06083830ec61d6413b81c127650fd62158e36870711b4195cb7109590c660728d1c83bf3284018902d18a631c47a38d3e83833e5c63841678bbe2cd471d402f829200bc71b81c11c6a00040b38423085e10c47178e3b194213740978d6082cf00bc018890b025e328471b81c11c6a10c406081671c6200bc01884ef1c72242c27d812d02261dac3b686df13ee378452c87730dba1ae40b68517291e3bf469641679c6e)) (q (ReplayFast.packedGroup 6 0x81435980010e9616342c98e5b22b6394a047c18903ba0b8c32a830f0cda37f40a08cb70f621ed47b180f7009a00a405e8eff0d561cf455c86b706e6252c40e816b28a251fc74e408d80ca177c20685d90ae625fc0ee82b90892112c221813700ef37f47288e551ca600d4078406592fe017c15c8e59062a0c3c0328e59026e3312032ce5903ba382417b82051c5501864bf803700be01847b182b900ca177c7324065881a19c43da873d06ee1aa40b587b10d561bc43d586ff24a2188c244828b00ca436403b804f27ba206a03bc0c51da1019606287f30fea3b42030c97f03ba0ae4703405f8b9200dea2f81dd032a27b401b85bf150500de15c81dd28be06544f689ef006e517c15c8dfd1c0e0c3c171840d0ae6017c4a789830ffa1fec4db916d00071bb439a879b043a085c8ed83730c46189c05e828702d6182ca3f808d1eda000a02fd45f057237f418783151c0e0b8c08f840d0ae614043b881e500be28544068a1e80bf33ec3be86ed1b7e085a01bd45f03ba065454189ec806731d46e182091b8900c63238ea5247900be1128562804b14b40a4400b8cbe00167d190f70291000601880331942000420680051b0e009c02f80251c5e10e471a80c100ba1aec3b4800b06550096000840d000a361c0198ca1004e017c0058e3300620bec71a843f004a1ad40ef4025800a361c0198ca1001638cc1d38001004e10348e94001806632840008e2f07ea00140008d871c5e00cc0058e33005e38e424683a71942009c0704001800238d40058e3300be00942bb8e3d091e00cc6508e37086200da017c4ef00bd0006000805f00ca34fc00580051b0e13bc275850900c1009601780251c6901962399132804b017c7628e3b020600cc65080251bc205dc277808f0f4a019403b810f18a501de7168e391c7a4e8c346853d03d22cf402c8b3680cb017c24c8e3b020600cc0128de1227e314a017ce3b00be00946f08177005d00ce02f83191c6e019471a805f001638cc0028d87006238bc01983a708460f043a386df00ee110c1518e3a80ef38bc00580651c6a38dc211807719d22c1a03bc00509c9019602f8441004a02cc6f04061a55a0cba02fc05f1c6a00946f081771c62002c719800117fa018409981a71a7e02eca76840d00c9018602f8e35001638cc718848b19423a2c01b405f9c6200946f0800b1c6600c402f8e3700c204cc650841f190e510a030c00b000a361c86490830901017e0128de1001638cc71883a9000a361c0188ee71942009c71b805f083e34fc04a900f0d4650fc7174037800a361c0188027018237ec02e4025825a34fc0498025009a4fd2012c03700c238d4062800b1c6612340b68075000a361c04c8f5b0d8e3d7c0a88dcd02d2009471783ab000204b469f80251c5e010c044823b00ee03b4956908d004232d418b832d03523ecc70e4099825a34fc0128e2f0086024c03b800500022ff413b80fb02d2045c71e827f0132387a0b4c0611c6a38c40ba800b1c660ea47ab806122e238d208bc3ab1d8615dc25386630b2a02c427586490236045c68c9337036e0b5207dc061025a34fc0128e2f008601dc01b8e35018a05b4289800b000a361c01880010dba063c0a882a70112373470f825504c203b49568e57236e142204cc277025a34fc0128e2f008600045fe828b050a38b470e914504aa11d41bd82bc804b024c030812d1a7e38d40058e33006200949fa4093806e018471a80c5001638cc24680051b0e103404c8e2f00660e9c25680930ecd026604c8e3100c204b469f80371c6a05b40058e3300ea000421e8ca1009a070484f4099881a002c71983a9006e018471a80c5091a12b43b38f5722e101860058e33006e0184717848d074e14543048774811f10d471b4061800a023c6c340379c72002c719803709162f4201bc0611c7a00dc7168e39000203ec0b48099050606147aa41699c7201445e840fb9c72031405b80c31c6a34fc70f8077030a043a04cce3900c238f425480371c5a05ac0058e3300ea00146c3803100021d6436d812d1a7e01dc0a88dcd030202c41498e1f06e2063a046c04d02d10186030812d1a7d01860468e2f1c72026403080fa82d33d0c77f4099811a38bc01b8e2d051638e42778e3100a2026407dd00f1c6902660058e3300ea00040628db90ed20e0c84f408d806e38b4145816b1c6e002c7198075000a361c0468ca102ba34fc04c800b1c660e9c0028d87006603861e0874101bb1cfc22b4099881a3aaa049c74507810236026842b017a3d0c06a40379c6e002c71980051b0e024c7178033074e00dc650842b04b6035201bc0051b0e38e401b8e3d1dda023201bc005012638e40c38001006e126c88f81890132411403c8077152d02660058e331c3a38bc70f80991dc637b488586fd0ec233aa04cce1f0c3638ea049c0051b0e00dc047d00f011b057469f40379c6e38e40058e33000a361c01880011c6a04b40628d3f00ee410c71e80371942009c01284311dfe38bc35986bb0c3a010c37a87691c3e0e0c0469145058208ec70e8ded035a1a9a01bc12d1a7e38dc71a8e39000a361c0478e31006e38bc132943e806f38d40008e39025a34fc03b90431c7a186471d8449025a00da047c00100ee410c71e8187094a02c4148816880c338dc20b8bd0806f3aac69f400b84b234fc00580dd1b9a) (ReplayFast.packedGroup 6 0x27a451485451292180c1c9835f13ee16f49ac81490f321e8c753873d256e27147d5930f03bd0d7e1a982c1050a289c1aec5d306b30e4c51182b91126077494042c1850a289c2e7865d0c9620642fb8da10a8a05a4929902926fa4284499920509a60b041dc435394520a14513865d12921a641a981df06b20c1c4e2834f0556498c1428a270d32224c0ee825906f20e246ff4359850a289c34c89490cee3eb444981dd13ee0aac938808f00b637f44238c9286a70a14513833b0d32096612c8a04865f002c511432d86922612195c40d0b72016c95c8cae865319b43d587b10dfe0c6635582fb9d2e0bf49ac42df9e464352142c2df1446016416f866914460a1400442df85be419c50742df940a0b061ef8148857b281451489c5103215042a38085246e484c0ef858b0b124ec2153ca290a7e0a8e5028a191daa0522141ca250cd20a0c1df8a05143233bc0a44285944e153c2e48a19050a28943328545145205244178ed510910a165118a2711263e02141d18d144d058614181d5055a093c0b0816305c10586796873502c23eba141c1d50e021c0c789873927020b8213cc50329a509de1ac812c84cb02546ae4261a35e01aca0e859c84b70aac0e48f93265907862df81d125ae15620efc1df029240f455641df83be07820f4c5451da907860f081e9158d078655689d715862a840f085bd04c223cc12d896f03aa33ec376938684c349c40f0425b867e1a6412cd295029107864eb8ac315422a540f088f30b8a016c114c1d1056208748b686ec83c32b0c08981e0844707441548cfb242108468a7827283d3275ca818ac283c307a40f041df83be05220f4c1e9158628ec54a88bb1b3a275a0f4ca3b152a173c1588ac924a6071c97b89d683c32b144eb93bf2385077e26593211559072e30285b12655070619f90e4835f226c0f1408f91a2019604788dd00ca236498f88d2811f234c46b81af24e6197c46f88d9011e12ac7f685131eb2236c7998d01099e407c86484cb0c9e1f346738545149e4f148ce902b05a906be469931f11a1002e2ea800a8357190c990408f8a9e132c32f864b09c2419c80f83bf075e236c2a2948a80cb237c46b88d50cd206ac0d788cf011e019446641af8cd206ac2fd88d50b761a6c468833f1df63ac44b54093a2fa133486d8093115106ae46e85c91f1a1eac3c088bf0356496c46d41ab8b92151446888d31daa2352047c8dd119e023c0d541ad838e04320d5c5c91b7a3e3430187a928723a9c94688da8353051c02c41a7a7e640520c7cebd21fa39c2075c3d921a601140754181a8d23cf41364175808a47e20b4d3f10ad904b616591b4822f3e343d58f2d05c2280a087ce6b1cce107c66340fb86ba4702032c5c91f1a1eac3908781068e0194301912d0a26509c0868a01038e49140a193ff063e18bc10f85552876281a078c66727f5038687489b5039228ba062c19517d9009e4e58026817b133c82f40bba9a24d92059c0f9138102663348f8b03c5025e52581e2812b14fc13d81d703b253e42318020812700fc95f408f86860d241a388cb13022332046c6530ef215fa03bc42b08624dca032c3471b7901861a4932e80bf10ac2188e011d8a3812004c2b903ba019403b82ab1bfa0c5415c81dd00ca01dc01b805f00120aac6fe830f05c627b42068e0913de3e0408f80610ab2380492593730f0e10ec22484890de6380c64883fb0182085c3a987550512079435d809680c30aac030853b0aaa1e1c3798707042e06bc9a34061823e37f418782e31c12023431485550f0e1e04379879b2552189c030821c811b047c6fe830f05c63824788912900c204dc648407780ca077415c8077011a0c547828dfc811b00dc02f800900ca1c2c0ee8065057224fc158908f1bf901de0ee803700be00240328f8100ee0234187870b127e253415889ed101a251a046c1dd006e0024032805f057237f4158870b127d01de15c83151bfa0ac449f922105bd01967b182b1006e017c00480651ec643a47c687b51fca062425588930a5a146c4e64065a252194487440618ae61224060909529c6380c35985930dc63edc6f54009806e017c0ee82b912fe018403285d90bbe15cc0048077011e023409a8dda811b00dc02f800912fe3d8c1bb87350e6e1eb47c6866d0c5602344cf90d717110236796808c811f25fc0ee82b91bfa3d8c1bb87350e6e3cb43d68f8d0cda18ac047808d81ee0232047c1dd021a43e45bc407783ba0c546fe8f63004e0ddc39a87371e5a1eb47c6866d0c5601dc65b8125011b0b6c5174077881a11247c1844300ed002603285df00c225fc0ee82b900120c546fe8027024e267c65b844920cd009e46381c911b1002603285df081a17642b9806112fe017c01b81dd057202340478093061e025464880271dfe1acc35a874b0dc61a8c17b813105ea37ac6bc8dff050e07bc00483c51c02111421d8e050f2e380a013c027026235e204ac1cb081a024c2b9809505ee0bd404c80bd1dfe081435a86bb1b0a1a8c3b480b31c4a111421f8e211532388a059c189081a077425580ba8133062420681dd18c6327c65c81ab050e07bc37286eb0d461da404c80b3197e02ee449852d021a144c87c8b791d5212b2059c40d088a10fc65d8a99197902660628cbf088a13944cf4095881a04c4049c57303ba37f465b80291dfe))) (q (q (ReplayFast.packedGroup 6 0x12566be8d81084635fa247d3b726c11236a0a8ca50856107c71f4489832e502a241c3110f3e368a240d18f19ca083c1048d7688f300cc63d820318ed11d605492411bb111be155936288d7132c6994469926a37c447344578a7e464c53885e70f7110068a484e0864f077c47d83fb064e3ccc47b84011e4e23840f684570baa23d41de90fe88af43dc1fd440187f60c9c79988f708ae23d429b808f11d223ec20086051a920ac4924445787f6115634b85d50cea3ffc7704327811e23b447888ef080242e486b83bf07be03dc47a9207064e0fea229c35d0041100620085bf11e910061fd85cb0016000a1fdc8ed11de0fec98f88f487f723e4a81808e87eb1eb46aa43c78b5e0aa40e68690878728fc99a4327864e0f063258697044a4392193c0030b7a272c1e083bf064d0f062ac87870e260b8491088c2864f419c4614003811e000c48883272a060af2193c53f0006244419381c7035e241a193c00312221724a6088e3064a1cdc48986511ad223ac0a388fd06520ac41b9904111810c9678987ad048f367c16c40038006091c79388e2848f000c0478699064a230482381c9264e0aac487870f0cba151438186ab048e087c193926305790c9e64d860322362412192cb39000723f40478003058a244c1a482b11b5e23042fd83490cb221bc0308373121e180c39a8545287217bc39093d911d5000e1e1868311fa0f0446088e30cc2023c3ea87d312260c9c4758003057a24141928908878723f41e088c111c6198404787d50fa6244c19388eb0596000c15e83c3121e0f162da8605123e4d821e1c5f70a7e192c2e7946b02d24df47e091c91211000e0e482b9055a153c2df875f03ba33ec0018e06864f0c9c48943c191c6244c2fd808f11fa0f0c15e8e1b07820cf447543c392261f5c1e181c708ee23ac042832c878717eca358d5d121e422c47543c1a576242a1dec1d1011d0ed61a7934a8767245407c8a00875f071c07b921b03c50eb639781e2874f14fc99e4265a9ee09921d1c65519310e5667689ae87270f64697438589960ef21c1c5bb0c410df63278efa81ab10ac06a437b8a92262a1bcc4f92801029630980a486cf151477940f58bf603d21b0c69b15010d7ea0b84ae86bb17ec89843598cb2480a1a9cd3925850cbe2a285e0865b0b2c04a8bb8864f230451b88fc85cf3e1431981c70a6a06ba141cf8d0f621aac30283672562072c14193288583294c15e8a5507be42e452b414d8d8a053215ecb2b161a431c591428382e6121c13e84e28503089495d4155818609640aa8a2516720a0a0aac28102aa289a140c2810f62363a140c155144e0a044e28283144a0af40ef945714510af60aa8a27050628942d880c30502016451189c50caa1e1412c90610c0607b46c784b70f5218bc38a82e7054f0d0c151c32713650a0e513828100b2288c29f89c504b220642e48db50f561c841418d5d04f644f40428095057a1192141ca2903be01645118d1f13890a0651380c304b253cc2e48281144a15141518a28850317242b98283054e288a0aac2591672030e5028155018628942e585bf13ee4abc511416da07a05220aaca2902da271412c815503be056450c4155818628942a289e902aa28620b6c2c102da180c8f989e882db030c51285450f6e2862061c5b50ae627a412c823b102e28a432b832d144e4d0c3d587a90f6a1c8475387150e7a0cbc4e292b724ee180c307835303be4f947d58e9b286205b4061828086a70964830805914450cbe2b9832d144e4d0c3d48ea7065d0cb60a48a2913d20cb44e292150f861e0c1a989f70602291451143538656288c98f8a04865f28a4160928c865b28a44f482c123950cae29b86050f821f0c3e287810f061aac8a8857d081e1882160c2590686260497442858cb61814196425984b22894142853f144625243af8a28850b09645128a29058227dc1428a2712921d7c19742c1858227a412c8a250b660e4c4a48a290cae18144c2886f25d22714165918902910b0616089f7050a289c34c883904b228942da8285144e1a644a48307138a209c87a8a22858325241558259144a0a14513840d06560b0444985f724a61a84a0d8353060e0c2c4e29213011e50740f6805b193e32ac2628e4486a70cac160889324a617dc12c835303e2484a1a9c00106560b044498259144a07b44e28e4302910cae2068259144a0a1451381dd1e6e17dc6d58a3306a6131476d832b000207b44e28cc923bd0cae20683531db6131412c81dd1e6e36ac2fb8a25050a289c183830b138a023c0f6832b0ace39d21a9c40d12920aac12c8a25050a289c1a9830706162714047876f03da016c64f435384b225241558a25050a289c7938cfd13890b062068259144a16d44a482ab050a289c1ac8e0906a6176c160921286b3103412c8285144e13141af835d23be176c2fb86a12836213c1ac435d881a131412c8a250b6a271489381ed06ba37cc42786a10bb50d7e2068259144a0a14513830706162714893808f108e07b402d8c8c86bb103412c8c710bb617dc2b7941b06b33924649435392920aac12c8a25050a289c6f581ed138a0b061838dfc84b30a145138353058209641ae89f684b30d7c16083530a8a288c2de839313d20a1451389490572224c0ee83591c0e37f403b8673043a096437686890b850d7e1608a2306a6) (ReplayFast.packedGroup 6 0x192ca31803303ba12047e7811d001e4c54410403390860c2c793802f020a032c0258699004a43d4112808b019e3c9c4218699061643d4082864b0cbe518c0198327024603ec55a81ed1e3a28f207dd3af13b500ce4218f270d320c2c87a8105044a022c1bf864b0cbe518c9f780fb011e048c01981568247048c63041579462344c4e440fb90860c2c0828f270d3243d4112808b0c96197ca3193ef01f6074443d82632581022e1ce808b1ed1054662f821d0d8a0a840c240fba7de041462593ef020a11a409180fb16e9048e6c681271acd03ee0f68a6e819f099c96040cb90860c2c082802f004a1a6487a8f27071e40947f8808b80361b140fe8480809700bc012804b10861a6487a830b019e0a8a025cf271086022c18581050d3243d43c681dd00960e041bf84811fde3ce42258443000e4fbc059c8090f963454915882a8097210c793833b0616032c66a88430d3243d40ee830b020a3c9c045833b0f1a197c325804b0165033e1bf84ad2465032e9f783328097191c32282d305a24e84221843b07fe120494e80df009502ce9f7833481173a641778fe921dd00ce0f689c0805f1a64012878d0b5243d432f884306163c9c07b802f00661394491805f2322209c6ac808b063636b452287830f3a4a4c311408b90860c2c793805f21120c6c029c34f234d00ce34c80250f1a16a487a884306163c9c1df92211246017c8c88dad031d00be07b81c70d8a00bc26584a909c900be491805f232207b487f831a804b210c18586991e4e192c32f8675004a03dc07d802f0ede00cc02984e512461f64516805f03da32a424690ed20d235348ea8f3680a7159c2ed4033805e03dc34c865f0cea010401985670e86495a019c8430d32197c33a802f0a160c2c3b780fb01ee3c9c2728923145a017c0f68ca9019e01049608088805f210c325802f0066014c133839080a703dc86480fb10860c2c01780331e4e248c516805300bf02cc47240538d32197c33a884306163fbc64e82250b523c9c32581ed0cb6014c3bb839d02460d0c7b4808f05ca135c07787170e36192428687850a6a46442c0855d07e61232029c225019640941c3800f0116097495d403390860c2c0178fef01f603dc7938053193a432402f87770066356202fd19f001e4092019d3ef0246023c0e481510065014e421830b1e4e0334044800f052d00be0298843005e0dfc1c4865f06163c9c9f7805f066a0ccc32380ef274213fc89a405f908600bc1858f2700a61a6432f8675066e176c421830b0d32197c33a8f270c963f3c08e84d706da1922029c843005e0dfc1c486990cbe19d41858f270c96176c2ff8f3100a60cdc0ab86a100be14fc324800f07c6134c9e3811c82af03ec134405f90861a6432f86750bb63c9c1bf8389095e192c350853f2792061c0104053a7de08b419986470c8a03bc9d0835509fa46fa017c6990cbe19d4029802f0bb5014e02980fb0d32197c421830b1e4e192c02f8157204a3da48e041578c963c9c34c88430616197c33a80fb00a6017c03d801b001e007494e853f0bb5017e07b833700be006c007801d09ae11e411c80691ab228b40578c9d08161924653853f083e10448c89259192d017e9f784be80a703ec07b86990cbe19d4421830b1e4e4fbc02f815700a612fe812811d013e01ac410405381ee003c0348c9d08f23564516851100a60494047447989ae13820abd3ef01ee0c9c25f800f00d23274092847902ae313a25fd025023a027c03584e30eed0cde32380ef2a1613ec9d0405f86760cdc91d833480a7072469d85a9058e0aac12d8d3700a6017c6fb40fb90860c2c79380fa804b210c1858f27004a03ee0fe81ff00365182045c0890116089480d40258d32197c33a884306163c9c32584bf004a03ec2858503274203bc284450380823c9c421830b09ae43ec19f80890717027c08e41859ed20e7207dc0251e4e210c185865f09e613c424080fb0902210c1c486990cea0c2c793811d015603348cb85da81f7033434c864b001e536c044860120e1009632f86990cea176c79388430616197c07d838f0c960e2c15a85032742047426580ad051a061401245038a7e061a1c5cf2710860c2c32f80fb0d3219d43258fcf023a061c1b6c55b07210a5e7e7811c830f135c9dd40fb9e4e210c185865f09e613c434c86750c961204281850b0716061c27a864701f5061e42186990cbe19d42858f270616143c0c390a120b5061e34c865f0cea157c2b3884306163c9c9bc864b044a379c5eb81d904e20e7494e8297030e0db2287c6990cbe46021c5c65f10860c2c793864b0716178a285c5650bb50e2e1c58ec881f7192c32f86990cea3c9c421830b0a12135c08e90251ed202ac07d839d0d120cfc7858a7103b914267fc93a08a0713cc240809f023a135c0778ff889e301ac034809f001e047225fc84306163c9c28084f1097d140628c8cda897f197c4218f27097e089479388430d3219d425f86991e3e176a25fc30b0d32192c280811d204a02b420584bf1a99140600e90a108163f6c24044ff813e028c80c811c89fb003c00984fba7960472279c46b020913c603580690146351a276cd8b1b1a108c6c444e3993a048c24044dda04a131607793e2897f3f3c07d44afa6721f92256c6c51ed112a621d93a0894b419c26584e1087611aa250c6c52241)) (q (ReplayFast.packedGroup 6 0x22540cfc5fb019a192c0be819f10d21a5c857885f063a216a0cfc5fb019a067c19e8159257622020cfc0cd02fa067c83e81de833f01c4039831f0e4235aa066c89d115a431c44240c98346220a058c06d016201c40398d0f1ba2032406682f318f106760c28824831f20dc93788068307426c400417d801e208c0c787fd00de01cc0ce81830676214493787250e0649a4459889102fa504c350419d8bf222120c1c19d1d8e060a0cec64f1121063e0c189451121061e93492fd0e010616862926e8307003c456417d80de01cc93488b307be2212087c669021d055e00b814882a30efc67741438cd2002208ec54f001103a62e494af02a902a6023930904be117ca58404b80f601f405380a910090056327822520ce432480f80150bfe4c7c1e8853f009653e407480fd27c6421c0ce8da8809753dc2ff9003286e008200ac11d00fa043c26790c7203e4324833870d044a132c32780150cc61514673814300950056833810f023a119c00b8cdf00fa133c8638601203e43243868225099643b42eb814502ce14840c190b1229608043c7801502a233cc0808edb06b90546189872d1cd9005631e91010029047608790c7203e432483380170e1a089426592590c02047419787e50be608bc05e411d84f61914720410f8e1a0c3c86480170e1a419c984815726160ec408e810f21062d3a087c05904f60af41b28a4d1cce043c735841702a239a20abc3ab2611054609788b4828706e42a6835c82734a6c136412398aa05f41018205193a384c65340fb844a4dd400b8f1f1fa1005e81e870d01f6005c0918059128a2d52091c017128a354a080cfc704e9005e09c812301f6432400b906707b6040407394050e1a016481e8b4e8273048c864801720ce0f6c08080e7280a0f6481e8b4a824703ec08ec2250c9e1a7487240fba0ce005c38684cb001e197c8648d3308760c3433d4017a0ce432407e83c909963e7c81e8017220203ec83940178bf6005c03d80a710220d9c04f40fb8bf60f2481e82250c9e08bc89185f3013e118452d8663132d033e01093371c2d02ce2ff9067016608948c4856127fa3dd2065c5db0f4902ee04e80b3859e432480f9116814701f44a9409f8bde35bc2f9409da192046433391890a7e17ec11284cb0c9e06949fe949b2409022e8f2800280d3193445e931080c70f741e58cc30c9a10142e8853d06f60d6a02fcfbb074100c601880cf0196022c8de805f00aa003ca348fef2036018c03492af016606f479c809d0142027c05183610906172405d40b380be3fc47f791bd072e0f3488c847f002244aa034cfef283a500c9b78fb90741018e27283d3283900c60458069006207e405380b28063022c86b91bd28d2033c02f801103e6018c04f80d1072e00c42704069a37a0154a348fef04d6003c02f8849019e022c07d8011002e07cc0318069013e028c06883cd06c2346c05d40fba37a017c065911907321a6c5a040bb8f3e02ec6c98d7b04862672077cbcf0d15038e33184d48197032c067c1fd03fe0044a3240cb8196004400d838b00c5032e19f81cf0ff21a2404591bd00be015400780b303f2446405080ab072e01ac0de819f1a3610643cf8849032a35ea059c4e5007a4a2a045c05f237a04e41cb82e92231017e007831080af3f7c83d4033836644e2017c3bf19e100968bb85fd04c1005628084f2801f0094007854502aa210c18586991e4e192c00a84dd098a047482d8f691f9e32141ce40158d32197433a85d310860c2c793864b09ba131408e905b013e02b4146852c801f009434c865d0cea173c2e9884306163c9c01782bd0066003c423941d00d64614034876f28060284008849503f213b41018d991b2a108c6cb400f80661a6432e86750b9e210c1858f270c96015c082805f0116493c0ee80b30a5e416c00d8015001e03bc6f240b3871e13742c384808117015c0a4405f8b9e174c15e83e71682197426a85cf0ba6192c045805f09ba16142f1408b89de416c28f818713761b14260858701b6120202fc64b0a5a51cc08e84d701de10bc95140578f7e210a019c6990cba19d42e78843061603dc8649190805f3c9c421830b004a197434c86750b52192c017803300ae017c162825b01163562021c3e707da010c8b5408ba49e0eca02bc84306163c9c012865d0d3219d42e984f1004a015c421830b0c963c9c32e86990cea173c0178033020a074462f924f03b9015e01788430616192c793865d0d3219d42e985cf0066041426a81d118be4bc463481dd044a31bc2d485a50dda2c1c2118c6b18da102439581508067132c864803308d5012e9e2933705a900be79388430616197434c86750ba6192c017804b2192210c1858003145a022c0e882dd0e1e1dec6a485390a7618b438881e100ae0134439869f01c6050c58a94050291022e3178d048097041423584cb006716149e2923e805f1a6432e867510860c2c793864b005e132c864842901ee0b0c85e81e0805f1a6432e867510860c2c793805b03a216a401785590f0e1c4c96f88e4805f016c2e78415085624542fc802f07820522017c54503a207744618e190efa162c92a4025804a210c18586991e4e197c3c684a5005e009434c878d10860c2c793810501964fbc0198fef1e72112c22180b3000d00ce421830b1e4e4fbc0658105005e009434c90f50cbe) (q (ReplayFast.packedGroup 6 0x1bc7cc806d00e201cc03a88250192078c0e3832d03fd01d606680070f563e643ff406f819a001c3d585c91b6a3e3441a400780de001c06680b100ea3e64165809d112901d603a81c700de02c4066810d012a0dbc17640b18e42025403880b10186060c40140c38162001c39080cd24de36d441440b180de001c39080cd1f3202c49378854816302ec4074075800e3cb40668f991aaa3a7c412406f8dfe0254037807300ea02c43f681c9101d02c605880070e421bfc06681f30fbe1fd493785bb25a21f8c33688830caa151498787e081631bfc04a80cd00de01cc29f81af038e01d685580071e5a033412387de800f01d4003817d012a0dbc061809506de0334334801480eb001c37f809500de01cc85587de800f1c8437f809500de01cc937800700ea42ac3f1407580ea001c0be87210162071c073872f0349039e00381d101631c8493780cd1e5a0b8416c80f70c5e18ac0fe85c91d6a069203ac0070e4249bc0be8f2d00ea1f8c05892df017620a2058c721000e03340e381e303a2069203ac7210dfe0334037807324d205940d2803f838e0eb2003c6ff00de01cc0878007007e071c12687ea807f061c003c10f02fa001c01f83df03b900fe0be8f2d000e071c78b82e0800f05f4087800707c21a8401f845f0dfe01bc0398074807f0f8437f806f00e6483401f90db00eb226493487ee800f05f4267806d1e5a05f404a80cd029a043c37f878100de01cc0ce862f016208dc073921b0b2e0efc2e48075000e0b5c2ab818480eb01b405882370b2e01c403a817f08da357c16b8dc881cf01b40a680b1046e0084162807100ea03dc07382e10402073c7a8824918fe083c6ea42498c9e03342f581af278a199c125420180da08dc01080e720ba02541b780cd0cd201c403785a11a2217ac987831281630b1431780cd00da092412c80b11a1e039c8108021035e0804125425980da01c403a80731ba641640739020816301b422c846d0d42092c100802101ce02247a08339014202c2125c25901990926162862f019a01b490d8249049611b42cb820104b30164419424b80ea01cc6fc82d71b21092603780731a6a0b5c0034201819a1724036801b1a121534742893b03ce220c301808c833b043c04a80cd02fa3cb41b7866905b603dc90d800882ff01b411b80ed0041053632382c305b603dc7f086d7266d043e04a817d0f6a1cf4796806d0462043c7498db3067a05640ce8231038e0b6416190c302fe0532087cf2d02fa0254066819d06de043a0cecd5d038e0b8416c80f705860de40c7c265177105f6390806d031e21f40be8841033a0214447419d819a17240c787b50e7a203c06683eb019a02540ce8c6500b1063e0c787ec830b42ac3fa40c9a63e225204ac0cd012a35540668651104a03343288655106a061410080c8848b1c340a44201819a19440a38854830b061406680f70ca2432444a41ff864221520d2c81d24de212a0cec721108205f6937880e812b03240be819d019a016404a888f128a229204ac19d0f523a9c03681a50c0602544008825076a200c042880a812b14fc0ce87ab03fe3cb403680851aba02540e39331177107fe390926f1e5a033441492df038e06bc42041bd8462021422b41a5833a1eac39081bd10a606920fec83d06f221020dec07100e6200441290610646200a0d2c7ab0e4249bc83081de833b033402c819d0fea1f8429f81a5035e1fb20d2c7ab1e5a071c96f87de830f0434066417d8f561bfc0378073037a03243d5817d0e42061c0d28155128a203a0d2d5030199068e082864f2915061e06681a90fc649bc3ef417d8f5605f437f806f00e6061c0d181bd0fbd068e4298154830f1eac0a38186833b1eac0c7c6ff03e5061e390926f0e1a21020bec721103a49bc0a3884a82cb01bc03982488193201c06487e700de01cc0be87ab0dfe0fc2064c165019a05f43d48ea710e2061c4c083431b7a4a34064418782fa1eac390818e82fb03347cc887082cb201c41680cd00de01cc0be87e702ca21ac29f86310e0209340e381af10bd05f641680cd00da05f443586310e46063c1b5885a82fb0164066416580de01cc0c340cd82fa068c0d287d1019a03e440340cd834605f442f80cd00da01c403788690d2e067438286d902ca0624431885b2172133486b915703f34c8426780a8833b05f40d1819d0fce07ce0378073037b0aac12541a5834605f440381a5105a06743f3806f10d90696066817d03464ddc43441a3833a068c3ef819d03461fc40d1819d00e201bc0d287c9031603e40b286d90e76476a0d2c0cd0d2e068c0ce93770fc21ffc15881a3033a033477e886f03a2220ca1487f48347068c0e48155019a1a5c0d281a3038e072440081cd24ba2074a3590df110616a414288248347068c154806f00e609143818739034a20041788824834b0674066806f00e60ab485587030e720ddc0c581a50346067a0d2c19d019a07240cf41a3855a01bc03990ab0e061ce41bb87011e26057c170419f84b24ddc047419d833a067c45040fb8d2e03ea0cfc19d112e06740be8863033e17ec0ce80cd0d2e192c8579429108a422c441419f833a05f4038807310c622640cf833d1026211418f87231e26316a0cfc0cd0d2e439a0cec19f019a22bc34b819d033e2154066864b1da6221a0cec19f0346435c07b819c8347) (ReplayFast.packedGroup 6 0x862005caf304362bc4523865500162b542e3866d0f523a9c430822913ca53040e381e303422ba2114c9e512f2086c5788a470caa002c56a85c70cda1eac79693268437086c0a44221a70623fa10dd07d15d108068258148812f1974a26400b812e2bc40058200812f080404b81c7148e1724a6089e484032bb4100821980b22bc2100c20115de3ccc0a4420195da291c9b689e483ff3cb49ed89e483fb3e144f241f3a82241742a1856b1ae615b20f0cd5b03c500f67968aaf13364f6c50640198cd2006401e41d9867a1934118913d04f602148e483ba83631dbca0e856e834b1c340d881a4839f076494781e2837b1e4408986c5196106c62e48f8d02922dac2e486711f1a044c6d88926834b355432985c91f1a2dea031c06322c10676996898e83131b9c03c418383ba04320b8c5fd27d9039e2e48b5d064a180c38080e6800f001c141411d800e05c204dc007013501e600386cc807b199416583030686172429e8147057201e42e88e590b3e337401e407985963774552811d0cca051c1658303068614f46ee807903c639e40ce84eb05723ab401e8e53196e107c20d932480f30474332814705720b2c18183431bba14f42b384eb1d5a00f47298e5120ee103c2088ee31cc500f61558f728033177c08e8019059600f403c807b05fe0ce201ec5df007a078c73c83e30b0e3c6ca7e81f51c9d00662c994fd0cca0b2c850883100aa00648ec403d8bbe060c0a3945f0572177c165858d0cca303c29e859303ea53dc8608189230e0d6c3508eb9007a458a0cec1131e7106268508055003241da08ec11d030727f44c68665028e0ae423781c91bfa06240c185cf15be067430181a5043e50ea0d2c1c91d2e3b7438083430dde49840f393dc833b15d472d83430a0e49820c4c14708de0b2c6ee853d0c9a16a40c4856b2a121a0433b8b108313199408185a9057207246fe90a1221e061e275837a823b047415e818713e227cc91789f4830f047415e85c9028e060c2378187131e2b840e483250e021cdc4864187828e3e643d587b10f6a1bfc378873d030e0d0c38f8dbd12ea180c073c0e72875061e29e864d0b920b2c33292610f42079c2c6821727ba071c3f481e30d420f8c49d411d8cd2051c08e4185928240e46b4896683070ae42378e5882ff0a7c24e407183a214dc682927902be01c20bec6431ac613820b2c51b2091053679a800f0619043e9ba8b6481cf087c97d40cd8b6a4d82064cb851e662df2058c2ab056225ea012cb830b222e3c0128b291e662e342c88b8f004a2ca45b5830117122884002936d14f500162c88b8f000a003c57e4005944216445c78025165202c45c68005171214dc5b585bf1a920ac468287870f0203dc39e879b21f20ddc3138b5703123dda002c591171e19840128b290baa0012058c025165216445c78f33170500960128b8f0b9a02c45c494ab144102c60128b8f0b9a02c433887ab1e5a032406681c725be2882066c0c9004a2e3c2e680b10ce21eac79681e31442373c5b59409125d03260128b8f14f6032406681e316d62bfca048a8a819b288453d8025171e173405886710f563cb40e38f851582051c0128b8f0b9a02c433887b10de2071c306892f00b608741588afc819329ec0648a21125e016c0128b8f0b9a02c433887b10de21eac79680cd038e08747c28ac105620aac57e82771359033629e8025171e06bc5b540c994f615cc0128b8f019a032407340cd95fa28841588025171e173405886710f6a1cf43d886f10f563cb48ed871f02d603340e380e794c62daa066c2171f0a06c41438357073e07ba064c1c7004a2e3c2e680b10ce21eac7968a211f0a297c56040778b96096a012c02500ee173c87b8149004a01dc2e7936916a101de03b892f00b62e242e2800f01cd01de012864b001e2bf415880c914f62e0c34b94291712288403b81d1276a2b047698b5081934ddc5c14025881a0094064805b125e033453d83090195033601280cc819300945c48b8d0b7210342ed80c91712477c073cafd04522882064ca7b144207b42dc850d03a20862012c5f7001e2bf415880c9125e016c32580b117061a5c5a880250d16330415c945b04a650ea064cb8d01622e0c34b9377001e29ec57e81ed056217dc29f94591c4e00046d293f3241102c6058811314f60324066cb8916d6288416290c920ce03dc1df81e08193163c5b540c3844a06f2058c92f09ee2dac5c78b83001e49cc386830c80ef2884162836f0a9e26b40ea82b903ba16f4155825b00ee381a035c06b0482090c606406b97d208fc5f540678142185420584c1216a1e9a01cc03901a23aac035918500cd01ae01c80d11d5604bc033cd4b1b4500e6033803900d63aac6d181331a95027653c9047135502566eb81e280eb2bb45798f5915dd01c66818786805f249448d802f126e0f7c110892c805f0ef448d854f00e2240c0478931124a24b434d864f23d240f40498327011600ba039c5af25a501c64968939124a246c03883fb011e01cc49b816111920cf41b79375218e1a72039c925263e246a038c347011e246c23b91cb1c36071c25189371e122492037c545044d01b68e386c8809b013c026821a800f01bc03680cd000e1eac6aa862b1f3203240f181c702ca0d8c412406d80da01be06680070f563e6445b9503104901b606680070f56))))) (q (q (q (ReplayFast.packedGroup 6 0xaa41708219057a0beca1d87010e06087c37787391dba04847d7416383920aa43cd879d0f463cb4377873d1f5e4cd4090c3430241026e026898f13fe0b1c0ce81c91f521c3c15e85b5013501ce026807314c1026e381831880e701344ff9047131d013603a800f009a01cc4de8163128227848e5834313024012039c053009a058c4a0809b139d01360268053009a0b140b181a900ea01cc4b392dd12ea0d2490a8f6f0f823cb40af82da80e70134039809b835201d419e92bb25ba33fc56c4073953e2a6c18e8a9c809b058c03a8073009a003c4ba404d82c60134039908b12cd01ce026809b035201d43258073031a28d40d08efb148506362b9908700ea2c2458a918301cf535427c81aa813701d434b807381ce0522026c163035201d432592dd009a25d452190af0d2e0912026c6050cae01d42da91cb0562188c1a1834d06961e6c3ce87990f461e0479686ef0f063a9c39e8073009a473c8ed82c10596057c16d862f0afa15fc24881e707aa000c0c6809a824301d41708217024208720b1c1a900ea07a496e819f0c0a08ec23780cd0b6a07243cd848f0dfe058c12741e9833e07a4111860500ea1d7c06682ab0b6a0724160879b0f3a1e6479686ef1d4e4f6c16c93dd251a2a3416181e706864baa111c3c5033f067c302865700ea273c111800f13c1088e1569418833f06a403a92dd13c207a4302823b00ea26f42da91ef0316067a10cd25b0f0e1c4c99682c30b5e01d41e182231f1e0f1c1a181218242079c1ea800283d3195c0f68605019a16d43ce87190f0612dc31782ea835306a42fc89f0835306a42fb82bc835303c40d485f915a506a62fd81610bf2261a0d0d3b90e4e1f1a078c00f00e9039e3868a58815353041d78ab880eb091c03a82bd0152540c4fb40a9848e01d416481a50f621aac15e85c9015206a42ef950313fe02344fd866501ce25041ba93610c06508a073c94513e502a6054824700ea0b2407389f313e20c744fa40e7834a1ed40738a9f004a1c9c56b40e7857a172438581c7021a117c078808d01ce01e40f48adc81e345e458f40e7834a17240468f65154607a454e40a980ea0af412380e701522c1c58a8159131246b44f940e78bf617e44c391ad13e102a6025824705920b2c004823121860cf462c8b012292435c85c854b0151021611b833080eb091c03a8085034a1ec435587ab0dfe172407380f1038e06169b082fd268d03c629f824a81cf07240734085848e14fc0d08085038e06bc4c44085848e068403a8085131e19440d287b50e7a1eac79685c905b20614161814712ea1bec38f81e701e10686042824700ea06943d58f2d0a7e068410c81c7035e2c7a10cd4f705b2086481c41a180ea0214123853f039e06943d48ea70f563cb4a7b864d044a4bd40d081c703ae08a20d0c53f039e53dc0d04085810a25020d0c6a103c63c6c0d08452810b01d405d89f280eb14fc123807504b21954042825b035e071c126425b80ea021412382590b920ab432a866d0f6a1cf49cd8b1e810b091c03a82590caa172433687ab0f521ed43908ea7010a096c0c4898e84b7091c03a825904b6172432a866d0f6a1cf41b78d5d19061c7a12dc36f038e17246da94c10f6a104c17c42598a9e0b02126c5c9065101d6123854f058214fc2e48db5049a09644f094c1038e078c0d7807484b31ea475387ab0e42091c2fb853f010a53040e38849257a06bc4c482470a7e06bc3d48ea70f561c84a7b833f1aba2c7c0d08877043e4b9c54e4085928227fc04289cf04a7299c1da4085a9ee02144f8424d8a7e0e8c6da86030f5650ec37f8f2d043e4c9c9a381c7049706bc4f9424986923672123cb27165e431c58840f1868603c2120c07b00fa416211fc2d1229908a616c82c303f508864cd8a0d295e2d9210cc2c3031f02140c7403d807a1eaa0cdcfc1013d064e0cd81930962512423890d08403451c1b04043a5e2010a087c10f169507fe864892083fb004c79b94110a82503a0f5c1a51cbd07667c28ab683973d846df418986920b1439e87130d5e0dcc8ae92de80f32b8c03ac07903122bb4005864d00ea2bbc29e93cf251e2184574845b26a106264f2821b2a062bc203cc18900f22bb44bc807515de002c15c82ab0b7e07344f281dd03d633ec6fe85d30dda0c241108ad4831301e4576897927562bc203cc97900ea2bbc005853d00f22bc40d285c90f561ec437f86ab26c2180c4f28ae312da4bea03cc07504022bba03ac0750c0a2bca03ac07515da01e457881890bfe0a040a4418992f2062454885b526c207fc3cd4189801601e45788af300ea2bb42b982cb031225e42fb853f03e216d49b087991d4e4a341a183d513ca07249ce848e8313002c165807915e2198403a8aed10c214fc0ec407995e6002c171885d034a36f43d883430d5601e418b82cb031242944bc4189a56205cc0e5932904fa0abc243818906a101e65488af300ea2bb42e489e51ad2071c2b9809880eb2bcc2a7857303fa01e403a41fd8cae1814953914080f318142d5807903fa188203cc6050b5601e431181fd84521e6a03cc48702e6002c32b86050b560b8c42e827d018e01e4373835104321c3c0fe942d0f1608a63c0807313c907f610181fc8433195c30285ab0a6e1dec3c292a524f1023630285ab0a6e02340e582031f01002e0058aed0436) (ReplayFast.packedGroup 6 0x134343867f0c961a14187839d03021e4407040d5809a0bdc06a80e19812082460c40d585ee0b8c09a804d01c22f845fd80d50d661b8c6df815d181a3f0c5e040e1826a193c18282f705ea082403c8bff06e22f7a06fcbb10c9a1b1432787911a622e6204dd4fd0006035c5da80ad0135035e326864b166901d603a80c51841034e326864f08723f2a062c049009a1934343864f0d0a07743a1909907de11cc0804075809a19343258c0f174a031461485df0bb210fc2b98c23184e01d41048000819b1acc3a583f880eb013460780bf0d0e19fc342850700ea30ac0778493024a4252062c04d042a303a056c435085630ca04dcc31085a310a015c02b00522fba03ac0451a9d013e2d18b94809b0334062809b009a18ec03a8635015a0c0c1c781190236044c027864d0c6e192c32786850c72034c95992b5052637642ef80d701be1e440708bdd1792049c9b58107005e03a61af884881c31e443278205020a2f2a06fcc09040a2fd206bc64d1b8e50940ee40d3819a013c326864b2979033604d804d0c7601d431a80ad06060e3c089804f0c6e19fc325864f22ce168c277852f1ada033462140c58136013431d80750c6a02b4181838f0226013c33f864b0c9e031420284ef108e14bc6b68bb0818b013431d80750c6a02b4181811b009e18dc31c92b3256a0a4c6ec80c501a63cfc0069370818b0134089864f17621e440828b98815b013404d837f0226193c056407580ea047c026864f05ee04640628bed2242328a062c0c50c9a192c0e385df009a0bfc343809b0cfe0bdc1cd80d7023601d408f828f0d0a0aec9fe942529ae3be203ac0c50b5201340f382a10c96044c17b808f01be074403a40df805e3ec40d240c5809a0bdc326864b0c9e531461440b78c9a192c0ee80c4809b0384326804d03ba192c32780df016e2fb2070c64d009a0774325864f06222fb406fc19500b2267a056c1051945013606f809b056a0acca66864f009a02b4a6b8148809b026ca66864b284a0444188864d0d0e19fc325864f0d0a041402640df81365334326864b0bbe2cd4614831101be0444a1240df809e18d43428da0819b193431b864b0b52459c59a40b7826234f204dc09b019a3a4434286871e2a3f2431b867f0c9e4fcc6d29371202a3e9412b814928ba02da066cfc90c960c3c32681dd17da3d8ca49911501c20d2460f409b8c6a18ec325809b05220a3c9fd409b9f4a013c326864b0012419480a920b0476033406f94fd166a026a06fc64b0c9e1014089831517862f8c6128c23200e308408c810702ba32b2066c64b0c9a193c0898315190200041028d21037a309a05bc64b0c9a000c2ef8b35187e2ed48fb84ba809f193432585d9009d01f633f817729bd01ee326864f16da03a44ce40758c9a1a1c33f864f0d0a464408280ee809f19343258b9500fa30a41c78be506fe30b40b5864b00f6128c31b868501e208ec1598075015a3b3c08a8c4722a6037c0668c0b178a2fdc027802d016e181c14587ba80eb01f403d80f1056630a41c78be506fe01d431b863b0d0a509408a90a50a46037c5e2814f02a62f6a078c64d0c9611ea03ec64b0c9a2e5463e8fc900f600dc31b86350c761a14a2d81f1214e3ed49fd407b80f6532431b868527e6045403e864f16f6284c99189a104a207445fb40c38c9e052203ec07b0c9e19345ba407b8c9a192c5ca807b0c6e1a149f9811500ea01f42f48c470186454c60585e9188e193407881ed0c0a2a1a078c0cd17ee08145da811b26e1033632684028187127c61c857b18163a6404dc2f7185101f631b86850c6a18e44aa8dcb1fe617b203dc6370d0a4fcc31a86390b5a01ec623861722063fca03dc5ad0ca618dc327868527e6045415092d10f561e04302912922a2285c5a384ab077e33ec23f8255134901d631b868500f601f42f94073832a2f22026c79f01dd000e03a800f024203c40268075019a030c03986970352026c7c2870f0e121dec7538f6700064ddca148c83057a40cc9638d488007013409080c301363e14796873501e201d406680031dae2b4c10d831d15ad048607880c3009a01cc03a8a8d013604849bb800315a2062c6db41218186013404d8a8d019a3bf451a40f181e2030c026807300ea026c09092df05c2290c07c93770005048607880c300ea013432e80730d2e06a4325870f0ef642bc10d8ad712ea513485c94290b520efc8f582bc81e3030c026807500e603c49bb800301f2062c04d8db681e303340268075018601cc34b81a90c9603c415e90af049205844ab40f180e6412c03a404d809a2c6c0268879164a2c3c86b84cd03f242e2066c04d167601cc03a904b00ea030c06680730d2e06a432582bd14c2003c5708d9d115642bc0b0898e819b01d4039927300e601d4183907d0049030e4ff8075018626f400789e113e601d403986971d1a144c9de40c393e601d403993771c1501ce039811300e6382c0a4409b835201d40e3946b013501ce0788ad900e62cc204dc1d1057901ce52c834902aa05245908b0b099a4c846ce82bc8097012c061404d80ea003c0268073004a27fc0d480750c962cc434b90af154e2c4c58f84cd21724c841df8d27057901ce039804d15c2013404d8aa70596263c4ff81a9039216d40b180cd0c0604843878703249a0bec15e41218b6a058c06686030392)) (q (ReplayFast.packedGroup 6 0xb433f8533004603446a8402d8046193431b86350c9600ac22584411852013c011802b089630a4081829d00fa12ca015c64d0c96177c325864d1bd100a62e481a50eae10da011c023006600a4015802d006a037c342804d0d0e19340ee8b19002209c4362864b0c9e2f6410a8209180e302c2ef8045023e12845e58125181101162068c0b0ae6011460094e30d661d2c5678405180501163278fdd199a300c6028fd302121d540248bca806b008c342804d0d0e1934014802d03ba2c6400882710d8a00cc2b9802b0c96193c60b8ba3181a2fec6078bd90136306c2ef840d008a3044a678ccd1832305401a8fd302121d545e680498d764f7a022c573009a192c2028c13090a2b3c84a8753023e079418882e31b7d00d6026864d0c9e047c09284a11799008e015804d0c9a00d40ee81b51f8608ec84c8049008a008c60b8ba3178230445e684271a46049460c4023806a06d484c80450092008c32681dd04763f0c01980290056192c02882150412301c5de8c011796302c83d84271fbe348c60181250c3a162c6224051805600d47e181b521320124011864d03ba08ec01980290c962ebc5d08b971752026c30e907b176a2edc7ef858b175500d6014802d805a00d402e8b9e806b083c8d5402d809a2e8c0168bea806700a4026864d0c9617645ca8bb501c2306a014c04d0c9a192c01485d9172a454c5da8c1b018a013432686870d0a06cc03a4029805200d40158051006a017c0198029005619340ee80570b1a031202bc64d03ba015a02fc029006a00ac2c9859b187e18746234033805200d4015803300a32ed42c68bb70c3a2eba019c029006a00ac0198c371872163430e8c3a806700a401a802b006616348d98003089e01440624033847600a42b9802b0c9a017c035806d186a2b3c3a686bf20f6083c5e3803317f101b630e802880d701345ec864b188230bc2499095023e02d4612405f80a2015e02b820f17e5015e30e820f17f100a6026802b0ae600d45d18c1b0b26304c2c68c1d182e00a45e08e610c6e1a146078057182233342f640578182192c84a811f016900a60268c1b182e030402b8beb0052106c32686870cfe192c327868500fe09d4004819510923cbc036806b052a51a40a4819300bd01b60408b6f0d81015e026864d0c9601446a7803303ba30440118bc10476015a01ac04d006a2e8c0158c170866000c2d48619183a166c227804d00a202e201ac215006901460248d4e806b00ac30f8bae80570144036802b0b521144202803480db02b4036802b009a085405cc21317d502b603680ad175a333423380b8815b00ac02884390b52532c056806d01732e7c0268ba3172e090c342868704ea193c325810d134502b6028843917560ea4245806d173e01345d18473172e486406e86bc80a3035c0154047809a01ac5e08bbb047a2efa01ad4c9005718d431c802b09320142015c06d005602e45fa402b808e01b4026802b006a01345f5805d84122f9a01ac20f005b08145fd402b80da00d40168047017e02b406684450056103402e81bb1e9e034c06a86b30e96308c1fc8c2081ab013477f8be1041e2f72069c0d922fd017614d8445081a0134343868504da034c359805d081a3bfc026864d0c961a141078be102f2428c0ca80e90011034e222874b01a610345f883f917dd034e3a5840d009a083c60983f9182103365fb804d01a502fe023806d009a03542b98dc080a3126c27a4047805a322c7e28ba4806b01b4326864b0bbe2ed45fb8c43008e0452016c0350ae601b4056802d081a01445cf8bf717e211140158bef019a01760268beb017e192c104805d17ce047c5f680b585ee0c42028c02d081a02b401a8573009a18d431c80b517462ed45d38bab088a01445d483a504062e842c68bb709260fdc7ab84f5009a2e8c24d80e5023a468c5ce8b9702f6428c64581f72045039624d864f0d0a05ac0b78b9d1736036475f852701da14142618c8b1a3a11f205ac0ad009a041c016804d016a1114069c20f183502d601a80ad005a02e40268451016a083c60840b5805210342b9804d074a083c1028c0f17f6163460e849307ee1d5435d8eff17c2034c05a80ef02761c72069c493009a42540928bcd01ca1e2205cc04d1762083c60c402d815a01b4326864b0006034c3de8003009a1934327811517462e9c5d5827d00a210445d483e708ce11cc5d68b97091600b405c82430f7605ac0b98b9d1dbe2eca08ac003009a107c083c20f1825034e5cf8bf1083e2fd2056c035015a19343259478815b2ed46218405008f1a1c33f8685000602b4069804701e31e4452040ef8f222f3205ac04d017e02d45e0403580da01346e080ee805700ac5d48035173d03be5da80d5983603161078bf680db0314036409b809a08341058ba280db01b4326864b172a01b404d84050b521142036c09b009a1934343867f0d0a01b421f8bb518360354520909d01c3082460540d5813601b421f8c9480db026c06f806d08a101d658c81dc80db1934362864f1a62192c326807503ba1b1402686870cfe1a140368bcd01aa0c3c812839d041206045e540d5809a2f3417b8209179501b6325864d00ea17643628dc701360134343867f0c72035418a8f69073a4b8c293806c81ab192c32680750bb215cc32681dd009a04d407082f701aa30041048c1081c3) (ReplayFast.packedGroup 6 0x176039805d00fa013c02e89e701f201ec4bd803f000600140398f3315f20754683405d80ba01fc040854f007e062c03d8003000a01cc799804f0cc251344e680b10b520ddc39a87811e5a15544468730810300fc012818b00f601cc0018005010243da02ec18b007e000c00280731e66009498c834900b902062d485d50192392c4d4407f807e000c535903d14c901ee039804f000a00fc0018f33004a01ec4f38a1d0316195c3028f6f27260d0c1a489d5025a270a03dc04f000a047c01f800300f6115407c80250d2e01f40c582b715760cf4087407d807e000c0278af706022ba203dc00501f200fc0018f33004a01ec03e818b056e01c455e407d809e3c7457c407b800a1a5c027807515ca001434b8075007e000c7998071169901ce5a7803f000640f45b4403f800a013c039807b002a01cc01f807f170e013c57d818b00fa03e493689aa80ff01cc027803f15f6062c03e80f900fe071c6db407f80e600fc03d8b4f081a294201fc07d01f201ec2fa84f700fe00fc0c58fbf0cde1eac3d98f2d0d5a4f5201fc5f5009e2bdc01f92c480ff13dc2fa807d01f2013c02c85c1034a19ac3d587b10f6633ec2d286ab0d5a071c094818b152625ec19e8025011a265457c407d80f648840398a1f0bea13dc02789e70cde1ecc356818b00b604aa03dca0d009e01ec27b80251e4a1eac3d987b51e5a1ab439e807903164f541bb407b96d201ce00280730d2e047c03d8a8b029901ee864807380e603e40028697009e01e40c586cf23b62abc39a8f2d167e0b8403a81c9133501ce08f8005009e49cc186811f1c16283202ecf6f1439001602e804f15ea05540ef800516fa386c012400582aa013c02e81df15ea01cc539800500e629cc1a381a11eca479c5bf81a512522e042e786e880e70d14012872703421f1c5bf92b7169214f4301911b06b2087c0af867880bb091402e8155009e2bd40398b7d26fe3672039c15500e64b7c99381c71aba269a039c04f15ea3cb439a937f0e3d01761228a7280ab19541fa873705624e6c2c8404f809e017402a81a5004a1eac3d486511e5a01cc03d807d134e4c8c5be8b4902920f7c26482e714be077a03ec07b00ba0154012804f0b9201f408681c71ad2051c555407d8046013c03e85fd19c21c34039805d00aa013c01e81a480fb013c0a3807b00e6013c02e8055034a1eac796807d13524f6c55d407d80f601cc02e80550b922734385407b809e01de3868a0c80eb008c7694073809e1c340a4806d80464eb2035c1d122d9017ea7b92f50a7e132c9168d9a80bb3c9c027405596d21c34027c055001e013c02e894517010156011800f009e01545c389ab169e287c0ea8a79004a2e0434d85f923162afc1a78f4b02b621b202ec04f001e2da202ac00f009e287c53c82c500aa26ac04e932710da0aac251870f00fe14f438186ab169e4bec957821f000601dc2e5805b005e2da402bc5fd07be50240b8847d1e6e12ac24b89510c490156007804f10a62e02028c5ff06f9013e011804d004a1944027814914d62cfc2fe83f519c21c8c3e18253155d013e026802500a2013c00140518b92434c81e80f7075a071c08b404f809a013c98f8a64809f171c02680a9263e280a026c05914ea172450d86b116c9012634d8200806b264c81e899a80670b8c02c8033006a2b9a023c54d003608dc168823f044e4b32022c54d00360044891893b068100d61718059006601e481e80030b8e1ac44f540338b9200d41718ab901ee016401990c916f100d6171803300b228ba019c5c90caa19b43da873d259500c62d88ee8805b1514964911a805751a4a5c40238056008c33f8033089600b40998533018500b60118637005a00ac01984430c6a192c326804d0d0a112c2ec85a700aa00d43438fef08fe09d4004803106ea0bdc05b40338056011401680230c9a1a1c33f864b0c9e1a140238105006611049778b9501e100ce016804d0c9a192c019802d191e00aa023c02d0056008c32686370c6a192c09b81331852030c5ca8f53298d00d6015802d00460134326864b089210f422392ef00672e5401a402b8c9a192ca7e8b350056008c0198d71008a1a1c33f868501e100ce00180450c9a192c023803329fa2cd46198423187d011e0168003008a193432594fd25de051461c8417187d0116326864b24ea00b4622804d1832008c022844b0c3a30f2022c02d188a013460c861b188500d66238c1b0c3a30fa016c0230d0a1a1c01680350c9a077401d9099009a3dc40804035808a1e4401a802d0046013432686870c961a145fa81951ee209d2022c035005a008c09b8023009a1934343864b0c9e1a147f7810504ea01ca01ac045005a008c01a813f00923cec0239402809301140168023006a3ff402686350d0e1a1431c807b02ee13d413a826d094e0a648514047804618d431c86a51e7501163018513008a17245e94045809a1a1c342802d004600d47fe80d102f63d54136864f134a400402340358c9e180c01a8513008a17245e980490635011601680230c9a1a1c33f864b0d0a0114001804f027a171c2ef8a40809f008c342876f04c20432022c0350a26193c016860300461a1c33f8685008a17245208bd3089614cc5b94049805a04dc01140458046193c09e8104806b030c33f852e805b00b406140338046193432794dc805b))) (q (q (ReplayFast.packedGroup 6 0x2d6a060c60100a902fe13f8289042d02e683e8004816f0ff42268002816b12c42994023804604e2058c023038502b601182788153008c0e0409d80463a3a04dc023149d025e0118ec68123008c6f2408b80463f52044c0232109021601181fa8103008c670407f80464c4a03ec023239101ee011948880f3008ca23407580464f3a039c02326bd01c6011918680d7008c9fb406780464f12030c023248501560118efa80a7008c0df405180464682027c0230c91011601e8edb009e19a40018e7f0ace3b8c73985dd1cf6103c73b858b0d9500fe0118003009e00f42b391d90932157c00a8d43028206440cb8ecb1fb21caca7b917d151e12c47448225046a019c88e4015808a00f43348311000600fc047805b002900fe334800d0006011401e876f0622071c9e185cd007d0116001803d0b8e00340e384f7274e00fea6088e4802b1dbc668400d807a00343b7803d001a00ec00a804f0006171ca7b8ea1007e00e42b3903f0b2d00fe09e84e0802b00f40da804f0a86007c00685f72876005404f83df12c10056006803d036e19a426680450046160c2ee400d807a013c006803f002a01440ba90c8802b432401e8015001a05d200ac669002a00fe01f800d007a071c0298c5c807f003401e804f0cd2008c1ef90290a7e177401f8cf5199e0de201fc0a507be26e4850806100a90036027931f0f7e013c01e90670ace00342e484bd0006334c73e84311cfd0036011804f007a419c2b383d10ac215a4006866900e253dc0358b77099a14740dc830f1dee00fa038c023009e00f483385670ad20034028869b03323c04670809113ba1f942608b7701b606cc626406ba9ee027c0da8b76801b013c008800d00260f946f74061804613e477b84cb05bd015e7c68f790cd900f6011804f0b9214fc0d781e30d420f3c2fe81e124a653dc01e933700ae2dac0a48f8d19c21ed40058a6b0312283202bc02313f201bc3db823709b2160a01ec04f0a7e06bc0f18149218e013c29f81af00ae17245b5803d1f19015e027853f03c61a841e785fd03c2494ca7b8005004627e403787b7045e162401084d909b603cc454405580060c448ec403f8006011401f4053800613dc48c404f80b200b6027802d0285013e016804f006619a400a8a7c809f00b40198a6e805b000c02a802d00b2248402b87ab1e5a4644027402d80aa00b402c86690006014c27b81ff11ce03dc0458ab880a7014c01691f500b229d202bcf251ac9015602a805700a70164029802d21ae03dc2e490c71659015e02a81650291015602c8b6500b200b486480f700e629d2029c375000600b4036814900b229f42e686b0805b016450880590cd2177c0298a2f000617340aa90490a262f4c9588603145618440168ada80a7000c2e686690622023c01c8578809f284478c8a6e808f0c3c01c4045808a19a401c8137062101162e38002807f3144210841d086a332a01bc15904c900ae2fb8395005500be04287f6804b0cac8e74007903e0522002c03f00a62da4029803f000e29e4022802f000a2e1c01b872f038e3bf4012403780a6006e01f8b4e800b014c01f8045005e05844d58053000a013c00a4007807e014c5a7803f00a62da401f8053004a227c003804f19e60b3402a8abf0036402401b8683008d006e00d8008806f00fc029889f000e00146798011005e0ac40278045091201d404489ab006e1cbc2a18fc1123e015a02ac03f00a6011401781a11c3611dc25193d3170d014e0128007000a4ddc02a8a65000e00149bb8055005e1a5c022805314ee50a453a8e1b02c228e403a895c80a7001c002937700aa014c01780450c0a01c42da862314ea247c5358cb312b9015601780250692011416280050d2e014c8188373239a1cdc39c85130e321aac2958f0f0956081c3134053856200ba022c023005e0ac40038005007e287c9bb89c30d2e205402780250cb201845018a0d0c0633cc0228fd4805f013c4f38007000a00fc57d937714920b1401780031e662be403c830123862bda017c04f13ce001c002803f15f64ddc52482c500a62bdc8e1802f012e2be2029c0250046013c0038005007e2bec9bb8a4913ce1a5ca148af9208e25ec2ff8053215e2a4a017c04f081a279c0038005007e2bec9bb8a490d2e21942a7802500d6176c32c8ae50f8217e403c92bb19e61224022860323521a3c2898c56800f001c017892b123a245c990872f07be13447d084e4805f001c0278901007e001401780250d2e023c0b08e1b118a0c9c03a8916807f00fc02a805d96ca540c02e405580aa01ec0d2805d007e00947b2888b155e0b2c0c788a3133501ee01f804f15d1015601f804f00aa002a039c5c91571015601f805514d50176506803f807e0014334804f002a013c026c54f028500fe2fa804f000e00fc4f38a1b011e298c0e385c90cda1eac3d886ff0d56013465982fb128d0136501803f807e0134073804d021a075c003891710fe05f2026c04f263e04340e3804d034a1eac3da8f2d0e7a0b844c9938115c9013698f85c90152299201fc70d0099006e679801b0022133c726822d019e31642004007823e00fc001805d00e6001c81e810d038e03ac0268a1b25da0692003cb3f00e6017401f802500062d9444492af0b92001c5b34073807e000c039807b207a283203dca0300e7017401280f9253d) (ReplayFast.packedGroup 6 0x26444c984cd25fe3f04a1d86030c460ac44bb400b8b6e07b47d88d8e800f001c0098010800f008c0058001000e00b405285f90a8a090400986690cc610149328615003212d402480088047004c0058669001217e4040801980160004003816d0059004e00c94390c0608c42a2827b227a0cf42fd800b0002001c0168663002e10140158013294a343401185a905424cac5bc402b8a8a006413d833d10ae002c0008007005a117401583d701824cdc5a140198bf6006419f80970057002c000800702ae00b200cc00b000e000452680190c0636f40008b030b9247ca00cc6630a8a001c8c994690016000401684050b4d001e00580190306002c1228007059617ec00c82c3034a1ed439e87ab1e5a015401481ad05b100a60008a2f13d61a544ec4019800e0b3c165864714d2002c02e85450482001c16782cd0c8e02f200ac001136a4cb45174013809e44f413d83b9067a09ec118807c800f004c00a80290032151400340298a8a090405080ab0456259200cc013002a08942a28665018217e4120881f00e601d4005866900324fec0fa808507ae021c2ef811b0962512423f944f008601642a2804f2372139c75940198a8a01c403a80c10032046c1b440198462316481340158026151440f814900160132009c54500e2207c00582be8023060c005c5450cd253dc2fb800b0cca4bd4031801503c6004c40f8073009e01c480190cb013e3b347e0803f002200640a393f88027005400581a50f563cb42fb94f700c6151416580130226078c0e380030bee19a40d8808d062a13dc9e1401380160b3400a81e30a8a19942fb94f700c600ac009885303b5004e16582c30c8e078c0e381a50f6a1cf43d58f2d25ea17dc009901f039e0224014803b0d3614c416c8a0c8077078c0e382d9019900a61658c4928e6052ca024015801600ac2fb94f700c6151400a803b07c6073c0f08041038e4774255803d0586046c258803f07e6044c00181a50f563cb416c8065274e016c014403d8cca17dca7b8545007a013a01fc5450c2a07dc959403d897219942a2811b09d612c44b291a9046a499201dc00b005600ec2fb94f700c64bd401f803d0d423c6c45e809b0042071427594f70d4222f413482330bee018c001854500fe17a4089811b09d206c4258944921a23ef4091403d80764bd4a7b85450ace00f41668cc301464d7201ec5f729ee018c01d856712c202440da902f2876162c05b811b096100ee2fb94f70a8a494c81481690a8201a40c3809a805753dc00592f5005640a476c8148805700f40f1802b00764c040a4403b807a078c015803b0ace17dca7b800b00c63b3425e80b6805700f40f185f729ee002c0318545011600ac035819a807f16340fa895a807b002c00a814880573cdc78d40158bee0e1402f400b811e00340a4800b0d3602a42fb803d0a8a00ac047800b0072159c00a90a11e6e00fc0da8fc3008a029423e80810bd20b54a15809d209101162fb803d036a00540cc869b008a4304040912f015e14bc28d8464808b0204743403f8bee00f479b808f00160054a1d90350dee185401f816508c900fe0cc869b29ee349431f80b4807300540cc869b001a17dc814816900da07f49be83e908ce14ca005c08f0006173401585f70a8a19a41878045001600e46298cd31b4a10c473e400b811e003400185f70b9a011402b87b50e7a1ec43788669061e00f40e385450ace025401f943b0b1639bc8ec821d1d56002c782403f8ace003400185f70b9a015c3da873d0cd20c3c0da8fc300163f043c98f05007600fc66c400b801a002c7bd88a70e3d02562b380030bee0ae412880951aae40d2022c669061e023c00185cd0bee00f401585451cfe159c02291371b4a4fa204ad3f32416476201ecd1b0079023e29e80951f3a06cc8b4408d8cd20fec7c2808e811702cc0a4406b8abe20c479b806a80b317ec13681a704e5000602c870d000101de02a814880033a04a8180010cd2023403b82250d3a022a05fcdc71a5101de02c90c700ed0236000806f81820552026c70d218e0322000c04d00b217240d287ab0f0200042ac83bf0aaa14d42a783750f621aac00287b7098e180c25583828003153c026805906ea033c874808d028e274c0008eb700dd0006067804d00b243a404689d30a9e0dd400083050cd2074406987dd017e177c81e89de817f074c0d287a91d4e1ec435585c928aa180c1c192a91b7a47c413e9055018e05cc2438fef0f763502000c0cf017e43a404689d301a20004069c0cf00b243a404689d30a8a153c0d287b10d5619a41018b1d255103460268059028e3adc2a7837500df01bc00240bf8a9e013402c837503ba06943d587810b9219a42aa8e150a6a17640a380bf00023adc2c6911a817f01642a786690b92077470a85d9034a1eac3c085550a7614d42ac9279019e1ec435582e303ce072c05f8df50dca1d6c06886030bd20e0c93f8e0e81a319a4a5f40bf834a1eac3c092790f621aac37885c905c607bc15280bf2551033e0678603009a01642e481a50f561bfc3c0854f06ea07342aa85352236087c9a340cf80b217240d287b10d564d82008c011002608e404f40cd9286278c4e890f31415024e4dc903d099a48d404940c98b920882062cb790ca22dd46c785b728ae1ea4a608ab30e2a267c15386d4818700145c8908308be)) (q (ReplayFast.packedGroup 5 0x2c833800107be006c84388111e990006006800b0022006c40884cd2192407ca0290830a36001c75189b11d1a1a0c00090a920de43b499b823702ce00bc0bf943a8003007400080110012006c006800b0032005426680130686204426f949d077e0f2499b8973076e144c255852b0d0600ba00cc0110002003400d84cd0012007400584e109be0efc4b983b70a2612ac0859244800b431c002401596b2000400e8003004a144c93d4013a17a1dfa008c005218e002a006c0110016431c009400b802a0034005922f029100560058149001a005481e84cd1022056445480830aa609bc04940158002002c0a4800d002a006481e80030b8a07440a88cf080030004061401d8002128a00cc001144d00560008ac6802700045b4401180022d12006c0011701002e0008b54801300045b04007803e00748354001800e00240008013002a002c00680bb0011002e00580150006173400485fb000214fc00380110cd217740a490e1007243048098047093a1092005c015002204340e3800b000e06943d58f2d1f0a052452e8aae802b002400094f7072617ec00880070096002c00a87130f6a17240f54015821a071c0ec8651021a071c6aa87ab1e5a3e145544011802a00060008009002200b400b8a6f0066001c062800a8023002405d85c90bf6001c0008669022604148c885d91b4601dc18a400b8002004451780071456002c0d287b50e7a00240188343130200a40378a068023004400480070132075c29f81cf00164bd41a980048023002400580bb0291002e00580111415004e2fd804a801700445018011000e002c5049457137d002e004800b006e00444e8400b802204340e380090bf6001c0008a2b138e1b140059457054227647bd823125b201042f385f0802300240038001000a004451589c7145e0564a2b89d880230024003853f01e9002600380010022002400c894b269228aa004c0130022002400080190046009c016903d133d009e00081c90b92051c4b88fe301f2044c01340238b92001c0008d692982008c9a4895f028e25c2011ca85028e2b2a00cc013002b001c29f89f90009004e08681c70306172400381eb0f621aac3d586ff002606144a14013821a071c00885c91ad2060c004800703d61ec435587ab0dfe0614a608969028e2562008c0090b92001c0f587b10d561eac79686ff002600440868183038e06144cc40138b92001c0f587b10d561eac37f80130132071c0c289a4802700045bc4011800e0004334903d001a17740a383a7002a28bc1638acc8013172400381eb0f561bfc33480090f621aac04c81c7030a14fc0088a89133600d42ee933c8023) (q (ReplayFast.packedGroup 4 0x3ec001822501fa03fc2658009000e197c007870d001602fc00692b519c6044441c868100f600148338011202e351466f821080234904112865f099642340568061099e488a006c00f000e000c00580bf080e417407f84cb0cbe338c41c87a50d02453c2c594b8801703fc004800719c6032a002c0af00a211d2001c003026249ca001c005000e224c0018131000e07741558dfc800b003c15c4003825e001c0ee80fd0012197c38684cb0006002c002805100a6029c05e9074800b04c47144003800e0774004800f00063274002897d1921000e07f84cb0012197c386807900a2014c053905d080e338c70680030719002e0988e108013419c00b80070cbe077400782b909961c340048eaf0f4a01e42248e28801304c432f800f0e1a11ac833843b061a1e92003c009000e0c0432f870d09964132004c0070cbe1c34a1485cf0a7a038c34090c9232a15ac2b687331ae5001e32f800f000e50a42e7853d0d021a0c86481f30ada3c54418400789964c7c32f9067219252741e880fd19c620e43d286810d06159c003800f0e1a419c26590c9293a197c67187a500f2159c0979474800f4ff405880208007105c00140058862000a000c00b000a001c0008663001a002c83384cb203e432400d88111b62420c231854500ce01849864007801a) (ReplayFast.packedGroup 1 0x6052400080b9001e0002001c00121921c3432f800308d60024003800f0996527418687a50bb616140d140038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31393 : (runProg 6 (evenMask 217) (s31393,get4 s31393 0) p31393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h46 h56 h64 h75 h78 h84 h90 h107 h108 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u45 := (R u62 (R u46 (R u14 Z2358 14) 46) 62)
  have u48 := (R u62 (R u46 (R u14 Z2364 14) 46) 62)
  have u42 := (R u62 (R u46 (R u14 Z2367 14) 46) 62)
  have u38 := (R u62 (R u46 (R u14 Z2368 14) 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31393 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4255 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z969 u67 67),(R (R (R Z5363 u38 38) u42 42) u90 90),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1794,Z6418,Z1794,Z1794⟩,⟨(R u126 Z2818 126),Z7514,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4527 u38 38) u48 48),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1141 7),(R Z5492 u48 48),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,(R Z6775 u108 108),Z1977,Z1977⟩,⟨(R u126 Z3201 126),(R (R Z7765 u28 28) u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4830 u45 45),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u75 Z1386 75),(R (R Z5637 u48 48) u127 127),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6896,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,Z3530⟩,⟨⟨(R u71 Z746 71),Z5242,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1638,(R (R Z5821 u45 45) u48 48),Z1638,Z1638⟩,⟨Z2637,(R Z7091 u108 108),Z2637,Z2637⟩,Z3776⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4296 u90 90),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1044,(R (R (R Z5396 u45 45) u90 90) u127 127),Z1044,Z1044⟩,⟨Z1828,(R Z6538 u28 28),Z1828,Z1828⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z7580,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4647 u45 45) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R Z5525 u48 48),Z1182,Z1182⟩,⟨(R u71 Z2018 71),(R Z6808 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3319⟩,⟨⟨Z557,(R Z4862 u42 42),Z557,Z557⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5680 u45 45) u48 48),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u107 Z2434 107),Z6932,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3591⟩,⟨⟨(R Z807 u78 78),(R Z5272 u42 42),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1658,Z5978,Z1658,Z1658⟩,⟨Z2662,(R Z7132 u28 28),Z2662,Z2662⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4383 u42 42),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,(R Z5430 u127 127),Z1082,Z1082⟩,⟨Z1851,Z6686,Z1851,Z1851⟩,⟨(R u121 Z2957 121),Z7607,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4772,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5565 u45 45) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2079 u120 120),(R Z6835 u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3375⟩,⟨⟨(R Z598 u108 108),(R Z5196 u90 90),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R (R Z5710 u38 38) u42 42) u48 48),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u121 Z2541 121),Z6969,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3632⟩,⟨⟨(R u65 Z854 65),(R (R Z5317 u42 42) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6058,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2680,Z7305,Z2680,Z2680⟩,Z3882⟩⟩,⟨⟨⟨Z185,(R Z4432 u42 42),Z185,Z185⟩,⟨Z1114,(R Z5453 u127 127),Z1114,Z1114⟩,⟨(R u117 Z1911 117),Z6735,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z3048 121),Z7717,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4799,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5597 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z6865 u108 108),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,Z3475⟩,⟨⟨(R u46 (R u14 Z667 14) 46),Z5217,(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨Z1590,(R (R Z5752 u38 38) u127 127),Z1590,Z1590⟩,⟨Z2596,Z7063,Z2596,Z2596⟩,Z3670⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5340 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1756,Z6306,Z1756,Z1756⟩,⟨(R u117 Z2746 117),(R Z7413 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z4195⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4264 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z976 20),(R (R Z5368 u38 38) u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u107 Z1808 107),(R Z6434 u108 108),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u56 Z2832 56),Z7520,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4557 u42 42) u45 45),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1148 7),(R Z5502 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),(R Z6789 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3208 126),Z7810,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4841 u45 45),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1430,(R (R Z5655 u38 38) u45 45),Z1430,Z1430⟩,⟨(R (R Z2342 u110 110) u125 125),Z6900,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3563⟩,⟨⟨Z758,(R Z5248 u42 42),Z758,Z758⟩,⟨Z1643,(R (R Z5827 u45 45) u127 127),Z1643,Z1643⟩,⟨Z2644,Z7099,Z2644,Z2644⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4315,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1051,(R (R (R Z5402 u48 48) u90 90) u127 127),Z1051,Z1051⟩,⟨Z1832,(R Z6562 u28 28),Z1832,Z1832⟩,⟨(R u57 Z2939 57),Z7585,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4655 u48 48),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u20 Z1193 20),(R (R Z5532 u38 38) u42 42),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u71 Z2023 71),Z6813,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3333⟩,⟨⟨(R (R Z569 u11 11) u28 28),(R (R Z4876 u45 45) u48 48),(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨Z1484,(R (R Z5686 u45 45) u127 127),Z1484,Z1484⟩,⟨Z2500,Z6937,Z2500,Z2500⟩,Z3606⟩,⟨⟨Z811,(R Z5286 u45 45),Z811,Z811⟩,⟨(R u1 Z1672 1),Z5998,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2666,Z7147,Z2666,Z2666⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4396 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1099 u54 54),(R Z5435 u45 45),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1860,Z6713,Z1860,Z1860⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7623 u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4782,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),(R (R Z5571 u48 48) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,(R Z6840 u28 28),Z2083,Z2083⟩,Z3385⟩,⟨⟨Z644,(R (R Z5201 u48 48) u90 90),Z644,Z644⟩,⟨Z1560,(R (R (R Z5725 u38 38) u45 45) u48 48),Z1560,Z1560⟩,⟨(R u121 Z2548 121),(R Z6992 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3641⟩,⟨⟨(R u20 Z875 20),(R Z5322 u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1740,Z6114,Z1740,Z1740⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7314,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3983⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R Z4443 u48 48),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨Z1119,(R Z5458 u38 38),Z1119,Z1119⟩,⟨Z1953,Z6740,Z1953,Z1953⟩,⟨Z3071,(R Z7736 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),Z4813,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1364 u11 11) u28 28),(R (R Z5609 u42 42) u45 45),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u107 (R u75 Z2228 75) 107),(R Z6879 u108 108),(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,Z3505⟩,⟨⟨(R u7 Z707 7),(R Z5224 u38 38),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1603 u127 127),(R (R Z5766 u42 42) u45 45),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2605,Z7070,Z2605,Z2605⟩,Z3696⟩,⟨⟨(R u20 Z922 20),(R (R Z5345 u48 48) u90 90),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1760,Z6354,Z1760,Z1760⟩,⟨(R u117 Z2761 117),(R Z7451 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4276 u42 42) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z983 20),(R (R Z5376 u42 42) u90 90),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1820,Z6502,Z1820,Z1820⟩,⟨(R Z2851 u53 53),(R Z7526 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4583 u42 42),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1163 71),(R Z5511 u42 42),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1995 7),Z6795,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7828 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u107 (R u75 Z526 75) 107),Z4847,(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5661 u38 38),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2347 u125 125),(R Z6922 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3569⟩,⟨⟨Z791,(R (R Z5258 u38 38) u42 42),Z791,Z791⟩,⟨Z1650,(R Z5841 u48 48),Z1650,Z1650⟩,⟨Z2648,Z7112,Z2648,Z2648⟩,Z3792⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4340 u45 45),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u117 Z1058 117),(R (R Z5411 u90 90) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1836,(R Z6614 u108 108),Z1836,Z1836⟩,⟨(R u57 Z2947 57),(R Z7590 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4676,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5544 u42 42) u48 48),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2058,Z6817,Z2058,Z2058⟩,Z3341⟩,⟨⟨(R u75 Z575 75),(R Z4887 u48 48),(R u75 Z575 75),(R u75 Z575 75)⟩,⟨(R Z1495 u125 125),(R (R Z5692 u48 48) u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2504 u110 110),(R Z6942 u108 108),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3613⟩,⟨⟨(R u1 Z825 1),(R (R Z5297 u48 48) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1695 65),(R Z6014 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2671 56),Z7294,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4415,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R Z5442 u127 127),Z1103,Z1103⟩,⟨(R Z1868 u108 108),Z6718,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z3019 57),(R Z7689 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4788 u38 38) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1279 121),(R Z5586 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),(R (R Z6844 u28 28) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3408⟩,⟨⟨(R u14 Z653 14),(R (R Z5207 u90 90) u127 127),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1574,(R (R (R Z5731 u38 38) u45 45) u127 127),Z1574,Z1574⟩,⟨Z2576,Z7054,Z2576,Z2576⟩,Z3647⟩,⟨⟨(R u20 Z879 20),(R (R Z5329 u38 38) u90 90),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1746,Z6134,Z1746,Z1746⟩,⟨Z2695,(R Z7333 u28 28),Z2695,Z2695⟩,Z3999⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4467 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1126,(R (R Z5472 u42 42) u127 127),Z1126,Z1126⟩,⟨Z1962,Z6747,Z1962,Z1962⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7743 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z4818 u45 45),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u75 Z1370 75),(R Z5615 u42 42),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R u107 (R u75 Z2234 75) 107),Z6888,(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,Z3512⟩,⟨⟨(R u7 Z720 7),Z5229,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1614,(R (R Z5772 u42 42) u48 48),Z1614,Z1614⟩,⟨Z2612,Z7075,Z2612,Z2612⟩,Z3730⟩,⟨⟨Z954,(R (R Z5352 u38 38) u90 90),Z954,Z954⟩,⟨Z1764,Z6374,Z1764,Z1764⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7497 u108 108),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,(R Z4227 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4288 u48 48) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R (R Z5390 u45 45) u48 48) u90 90),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1824,(R Z6518 u108 108),Z1824,Z1824⟩,⟨(R u56 Z2884 56),(R Z7548 u108 108),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4627 u45 45),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),Z5519,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2010 71),Z6799,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u107 (R u75 Z535 75) 107),(R (R Z4852 u38 38) u48 48),(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨Z1461,(R Z5666 u42 42),Z1461,Z1461⟩,⟨(R (R Z2427 u43 43) u45 45),Z6926,(R (R Z2427 u43 43) u45 45),(R (R Z2427 u43 43) u45 45)⟩,Z3575⟩,⟨⟨Z803,(R (R Z5267 u38 38) u127 127),Z803,Z803⟩,⟨Z1654,Z5958,Z1654,Z1654⟩,⟨Z2655,(R Z7124 u108 108),Z2655,Z2655⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4372,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1070,(R Z5423 u45 45),Z1070,Z1070⟩,⟨Z1845,Z6646,Z1845,Z1845⟩,⟨(R u121 Z2952 121),(R Z7594 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4692 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5559 u45 45) u48 48),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2071,Z6830,Z2071,Z2071⟩,Z3355⟩,⟨⟨Z583,(R Z4903 u127 127),Z583,Z583⟩,⟨(R Z1499 u125 125),Z5700,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2515 57),(R Z6949 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3617⟩,⟨⟨(R u65 Z847 65),(R Z5313 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),Z6030,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u20 Z2676 20),Z7299,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3868⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4421,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1107,(R Z5447 u48 48),Z1107,Z1107⟩,⟨(R u117 Z1900 117),Z6729,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z3031 57),(R Z7695 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4793 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5591 u48 48),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z6858,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3456⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R Z5211 u38 38),(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨Z1580,(R Z5738 u38 38),Z1580,Z1580⟩,⟨(R (R Z2586 u54 54) u58 58),Z7059,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3661⟩,⟨⟨Z909,(R Z5334 u90 90),Z909,Z909⟩,⟨Z1752,(R Z6254 u28 28),Z1752,Z1752⟩,⟨(R (R Z2714 u84 84) u120 120),Z7398,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z4012 u42 42)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4496,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5486 u45 45),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1972 u110 110),Z6767,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z3120 u108 108),(R Z7752 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u14 Z452 14),Z4824,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1376,(R Z5627 u45 45),Z1376,Z1376⟩,⟨(R (R (R Z2263 u42 42) u43 43) u48 48),Z6892,(R (R (R Z2263 u42 42) u43 43) u48 48),(R (R (R Z2263 u42 42) u43 43) u48 48)⟩,Z3521⟩,⟨⟨(R u71 Z739 71),(R Z5237 u42 42),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1633,(R (R Z5778 u42 42) u127 127),Z1633,Z1633⟩,⟨Z2623,Z7084,Z2623,Z2623⟩,Z3756⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5357 u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z1789 u43 43),Z6398,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7506,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4259 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z971 20),(R (R (R Z5365 u38 38) u45 45) u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u107 Z1796 107),Z6422,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2825,Z7515,Z2825,Z2825⟩⟩,⟨⟨Z286,(R Z4535 u38 38),Z286,Z286⟩,⟨(R u7 Z1143 7),(R (R Z5493 u48 48) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),Z6779,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3203 126),Z7798,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z488 u78 78),Z4836,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1389,(R Z5642 u127 127),Z1389,Z1389⟩,⟨Z2334,(R Z6897 u108 108),Z2334,Z2334⟩,Z3531⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z5245,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1640,(R (R (R Z5822 u45 45) u48 48) u127 127),Z1640,Z1640⟩,⟨Z2640,Z7093,Z2640,Z2640⟩,Z3778⟩⟩,⟨⟨⟨Z35,(R Z4307 u90 90),Z35,Z35⟩,⟨(R Z1046 u53 53),(R (R Z5397 u48 48) u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1829,(R Z6542 u28 28),Z1829,Z1829⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z7581,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4648 u45 45) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u20 Z1183 20),Z5527,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u71 Z2019 71),Z6809,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3321⟩,⟨⟨Z559,(R Z4863 u42 42),Z559,Z559⟩,⟨(R Z1473 u61 61),(R Z5681 u45 45),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u107 Z2438 107),Z6933,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3593⟩,⟨⟨(R Z808 u78 78),(R Z5275 u42 42),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1659,Z5986,Z1659,Z1659⟩,⟨Z2663,(R Z7135 u28 28),Z2663,Z2663⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4384 u42 42),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,Z5431,Z1088,Z1088⟩,⟨Z1854,(R Z6694 u108 108),Z1854,Z1854⟩,⟨(R u121 Z2961 121),(R Z7608 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4774 u42 42),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,(R Z5566 u48 48),Z1235,Z1235⟩,⟨(R Z2080 u120 120),Z6836,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3380⟩,⟨⟨Z599,(R (R Z5197 u38 38) u90 90),Z599,Z599⟩,⟨Z1553,(R (R Z5711 u38 38) u42 42),Z1553,Z1553⟩,⟨(R u121 Z2542 121),(R Z6978 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3633⟩,⟨⟨(R u65 Z856 65),(R (R Z5319 u45 45) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1735 u38 38),(R Z6062 u28 28),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u20 Z2681 20),Z7307,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R Z4439 u45 45),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨Z1115,(R (R Z5454 u38 38) u42 42),Z1115,Z1115⟩,⟨(R u117 Z1914 117),Z6737,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7723 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z410 u11 11),Z4801,(R Z410 u11 11),(R Z410 u11 11)⟩,⟨Z1341,(R (R Z5598 u38 38) u42 42),Z1341,Z1341⟩,⟨(R Z2187 u110 110),Z6867,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3498⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R Z5221 u127 127),(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨Z1600,(R (R (R Z5761 u42 42) u45 45) u48 48),Z1600,Z1600⟩,⟨Z2598,(R Z7064 u108 108),Z2598,Z2598⟩,Z3689⟩,⟨⟨(R Z915 u90 90),(R (R Z5341 u38 38) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1757,(R Z6310 u28 28),Z1757,Z1757⟩,⟨(R u117 Z2752 117),Z7421,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z4199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4271 u38 38) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z977 20),(R (R (R Z5372 u38 38) u90 90) u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1814 u67 67),Z6442,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u56 Z2833 56),(R Z7522 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4560 u42 42) u45 45),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1149 7),(R Z5508 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),Z6791,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7813 u108 108),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4842 u48 48),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1439,(R (R Z5656 u38 38) u48 48),Z1439,Z1439⟩,⟨(R (R Z2344 u110 110) u125 125),Z6918,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3564⟩,⟨⟨(R u14 Z770 14),(R Z5251 u48 48),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1644,(R Z5830 u45 45),Z1644,Z1644⟩,⟨Z2645,Z7102,Z2645,Z2645⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4316,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u117 Z1053 117),(R Z5403 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1833,(R Z6566 u28 28),Z1833,Z1833⟩,⟨(R u57 Z2941 57),Z7586,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4656 u48 48),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5534 u38 38) u45 45),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2030,(R Z6814 u108 108),Z2030,Z2030⟩,Z3335⟩,⟨⟨(R Z572 u28 28),(R Z4877 u45 45),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1485,(R Z5687 u48 48),Z1485,Z1485⟩,⟨(R (R Z2501 u108 108) u110 110),Z6938,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3609⟩,⟨⟨(R u1 Z814 1),(R Z5290 u45 45),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z6002,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2667 56),Z7153,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3859⟩⟩,⟨⟨⟨Z87,Z4399,Z87,Z87⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5436 u48 48),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1863,Z6715,Z1863,Z1863⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7628 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4784 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1274 121),Z5572,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6841 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3386⟩,⟨⟨(R Z646 u78 78),(R Z5202 u90 90),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1562,(R (R Z5726 u38 38) u45 45),Z1562,Z1562⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6999 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3642⟩,⟨⟨(R u20 Z876 20),(R (R Z5326 u90 90) u127 127),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1741,Z6118,Z1741,Z1741⟩,⟨(R u56 (R u20 Z2685 20) 56),Z7320,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,Z3984⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z4447,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨Z1123,(R (R Z5465 u42 42) u45 45),Z1123,Z1123⟩,⟨Z1954,Z6741,Z1954,Z1954⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7737 u28 28) u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4814,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1365 u11 11) u28 28),(R (R Z5610 u42 42) u48 48),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R u107 (R u75 Z2230 75) 107),Z6885,(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,Z3506⟩,⟨⟨(R u7 Z713 7),(R Z5225 u42 42),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1604 u127 127),(R (R (R Z5767 u42 42) u45 45) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2607,(R Z7072 u28 28),Z2607,Z2607⟩,Z3725⟩,⟨⟨(R u20 Z924 20),(R Z5346 u90 90),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1761,Z6358,Z1761,Z1761⟩,⟨(R u117 Z2764 117),Z7490,(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R Z4211 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4283 u45 45) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z986 20),(R (R Z5377 u42 42) u90 90),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1821,Z6506,Z1821,Z1821⟩,⟨(R u117 Z2863 117),(R (R Z7527 u28 28) u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4584 u42 42),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R Z5513 u45 45),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1996 7),(R Z6796 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7844 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u107 (R u75 Z529 75) 107),(R Z4848 u127 127),(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨(R Z1445 u84 84),(R (R Z5662 u38 38) u127 127),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2401,Z6923,Z2401,Z2401⟩,Z3570⟩,⟨⟨Z794,(R (R Z5260 u38 38) u45 45),Z794,Z794⟩,⟨Z1651,(R Z5845 u48 48),Z1651,Z1651⟩,⟨Z2649,(R Z7118 u28 28),Z2649,Z2649⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4347,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u117 Z1062 117),Z5418,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1837,Z6622,Z1837,Z1837⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7591 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z334,Z4687,Z334,Z334⟩,⟨Z1210,(R Z5545 u42 42),Z1210,Z1210⟩,⟨Z2061,Z6818,Z2061,Z2061⟩,Z3351⟩,⟨⟨(R u75 Z577 75),(R (R Z4888 u48 48) u127 127),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨(R Z1496 u125 125),Z5693,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2506 u108 108) u110 110),Z6944,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3614⟩,⟨⟨(R u65 Z840 65),Z5301,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),Z6018,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2672 56),Z7295,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3863⟩⟩,⟨⟨⟨Z141,Z4416,Z141,Z141⟩,⟨Z1104,(R Z5443 u38 38),Z1104,Z1104⟩,⟨(R Z1869 u108 108),Z6719,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u57 Z3020 57),(R Z7690 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4789 u42 42) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),(R Z5587 u38 38),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6846 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3413⟩,⟨⟨(R u14 Z654 14),Z5208,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1577,(R (R Z5732 u38 38) u48 48),Z1577,Z1577⟩,⟨(R (R Z2581 u54 54) u58 58),Z7055,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3649⟩,⟨⟨(R u20 Z880 20),(R (R Z5330 u42 42) u90 90),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1749,Z6158,Z1749,Z1749⟩,⟨Z2700,Z7337,Z2700,Z2700⟩,Z4001⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4475 u42 42),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1127,(R (R Z5481 u45 45) u48 48),Z1127,Z1127⟩,⟨Z1963,Z6764,Z1963,Z1963⟩,⟨Z3115,(R (R Z7744 u28 28) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z430 65),(R Z4819 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1372,(R (R Z5616 u42 42) u127 127),Z1372,Z1372⟩,⟨(R u107 (R u75 Z2235 75) 107),Z6889,(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,Z3515⟩,⟨⟨(R u7 Z725 7),(R Z5234 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5773 u42 42) u48 48) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z7077,Z2613,Z2613⟩,Z3750⟩,⟨⟨Z956,(R (R Z5353 u42 42) u90 90),Z956,Z956⟩,⟨Z1765,Z6382,Z1765,Z1765⟩,⟨(R (R u117 Z2770 117) u125 125),Z7499,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z4229⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4289 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u20 Z995 20) u28 28),(R (R Z5391 u45 45) u90 90),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1825,Z6526,Z1825,Z1825⟩,⟨(R u56 Z2885 56),(R Z7557 u108 108),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4631 u45 45),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R Z5521 u38 38),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2012 71),Z6801,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R Z4857 u38 38),(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5667 u42 42),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u107 Z2428 107),Z6927,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3577⟩,⟨⟨Z804,(R (R Z5269 u42 42) u45 45),Z804,Z804⟩,⟨Z1655,Z5966,Z1655,Z1655⟩,⟨Z2658,(R Z7128 u28 28),Z2658,Z2658⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4376,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,(R Z5424 u48 48),Z1076,Z1076⟩,⟨Z1847,Z6650,Z1847,Z1847⟩,⟨(R u121 Z2953 121),(R Z7595 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4704,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5560 u45 45),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2074,Z6831,Z2074,Z2074⟩,Z3359⟩,⟨⟨Z584,(R Z5193 u90 90),Z584,Z584⟩,⟨(R u126 Z1530 126),(R Z5701 u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2516 57),(R Z6955 u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3618⟩,⟨⟨(R u65 Z849 65),(R Z5314 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),Z6046,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2677 56),Z7300,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3875⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4427 u38 38),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1108,Z5448,Z1108,Z1108⟩,⟨Z1902,Z6732,Z1902,Z1902⟩,⟨(R u57 Z3033 57),(R Z7696 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4794 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5592,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2128 121),(R Z6859 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3469⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R Z5212 u42 42),(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1581,(R Z5741 u38 38),Z1581,Z1581⟩,⟨Z2587,Z7060,Z2587,Z2587⟩,Z3663⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5335 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1753,Z6286,Z1753,Z1753⟩,⟨(R (R Z2715 u84 84) u120 120),Z7400,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z4021 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4508,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5487 u45 45) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1974 u110 110),Z6768,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z3121 u108 108),(R (R Z7759 u28 28) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4825 u127 127),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u75 Z1379 75),(R Z5630 u45 45),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R (R (R Z2264 u42 42) u43 43) u48 48),Z6893,(R (R (R Z2264 u42 42) u43 43) u48 48),(R (R (R Z2264 u42 42) u43 43) u48 48)⟩,Z3524⟩,⟨⟨(R u71 Z740 71),(R Z5239 u45 45),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1634,(R (R Z5782 u42 42) u127 127),Z1634,Z1634⟩,⟨Z2632,(R Z7085 u28 28),Z2632,Z2632⟩,Z3757⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5358 u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1790 u43 43),Z6406,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7508 u108 108),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z4245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4260 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z973 20),(R (R (R Z5366 u38 38) u48 48) u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u107 Z1799 107),Z6426,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u56 Z2830 56),Z7517,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z289,(R Z4547 u38 38),Z289,Z289⟩,⟨(R u7 Z1145 7),Z5494,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1984 7),Z6780,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3204 126),(R Z7799 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4838 u38 38),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1426,(R Z5652 u127 127),Z1426,Z1426⟩,⟨Z2336,Z6898,Z2336,Z2336⟩,Z3533⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z5246 u127 127),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1641,(R Z5823 u45 45),Z1641,Z1641⟩,⟨Z2642,Z7096,Z2642,Z2642⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4311 u90 90) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1047 u53 53),(R (R Z5398 u48 48) u90 90),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1830,(R Z6550 u28 28),Z1830,Z1830⟩,⟨(R (R u56 Z2903 56) u64 64),Z7583,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4651 u48 48),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5530,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u71 Z2021 71),Z6810,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3326⟩,⟨⟨Z561,(R Z4866 u42 42),Z561,Z561⟩,⟨Z1478,(R Z5682 u45 45),Z1478,Z1478⟩,⟨(R Z2451 u127 127),Z6934,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3594⟩,⟨⟨Z809,(R (R Z5276 u42 42) u127 127),Z809,Z809⟩,⟨(R u1 Z1663 1),(R Z5990 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2664,(R Z7136 u28 28),Z2664,Z2664⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4391 u45 45),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1097 u30 30),(R Z5432 u38 38),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1856,(R Z6698 u108 108),Z1856,Z1856⟩,⟨(R u121 Z2962 121),Z7613,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4776 u45 45),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1239 57),(R Z5567 u48 48),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2081 u120 120),Z6837,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3382⟩,⟨⟨(R Z625 u45 45),(R (R Z5198 u42 42) u90 90),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1554,(R (R Z5715 u38 38) u42 42),Z1554,Z1554⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6988 u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3635⟩,⟨⟨Z859,(R (R Z5320 u48 48) u90 90),Z859,Z859⟩,⟨(R Z1736 u42 42),Z6094,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u20 Z2682 20),Z7309,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3884⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4440 u45 45),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1116,(R (R Z5456 u38 38) u45 45),Z1116,Z1116⟩,⟨Z1919,(R Z6738 u28 28),Z1919,Z1919⟩,⟨(R u121 Z3059 121),(R Z7728 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4803 u42 42),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R (R Z1362 u11 11) u28 28),(R (R Z5600 u38 38) u45 45),(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z6874 u108 108),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3500⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z5222,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨(R Z1601 u127 127),(R (R Z5762 u42 42) u45 45),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2599,Z7068,Z2599,Z2599⟩,Z3690⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5342 u42 42) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1758,Z6342,Z1758,Z1758⟩,⟨(R u117 Z2757 117),Z7442,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4272 u38 38) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z980 20),(R (R (R Z5374 u42 42) u45 45) u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1818,Z6450,Z1818,Z1818⟩,⟨(R u56 Z2834 56),(R Z7524 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z296,(R (R Z4564 u42 42) u48 48),Z296,Z296⟩,⟨(R u71 Z1158 71),Z5509,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),Z6793,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3231,(R Z7823 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u75 Z522 75),Z4843,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5657 u38 38),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6919,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3566⟩,⟨⟨Z775,Z5256,Z775,Z775⟩,⟨Z1646,(R (R Z5831 u45 45) u127 127),Z1646,Z1646⟩,⟨Z2646,(R Z7103 u108 108),Z2646,Z2646⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4319,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1054,(R Z5406 u90 90),Z1054,Z1054⟩,⟨Z1834,Z6594,Z1834,Z1834⟩,⟨(R u57 Z2945 57),(R Z7588 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4667 u48 48),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 Z1197 56),(R (R Z5535 u38 38) u48 48),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2052 u38 38) u48 48),Z6815,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,Z3337⟩,⟨⟨(R u75 Z573 75),(R Z4881 u45 45),(R u75 Z573 75),(R u75 Z573 75)⟩,⟨Z1487,(R Z5688 u48 48),Z1487,Z1487⟩,⟨(R (R Z2502 u108 108) u110 110),Z6939,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3610⟩,⟨⟨(R u1 Z817 1),(R (R Z5291 u45 45) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),Z6006,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2668,(R Z7168 u108 108),Z2668,Z2668⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4400,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5437,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1866 u108 108),Z6716,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7639 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4785 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R Z5576 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2115 121),(R Z6842 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3388⟩,⟨⟨(R Z647 u78 78),(R Z5203 u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1563,(R (R Z5727 u38 38) u45 45),Z1563,Z1563⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7017,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3644⟩,⟨⟨(R u20 Z877 20),(R Z5327 u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1743,Z6126,Z1743,Z1743⟩,⟨(R u20 Z2686 20),(R Z7322 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,(R Z3988 u90 90)⟩⟩,⟨⟨⟨Z194,Z4448,Z194,Z194⟩,⟨Z1124,(R (R Z5466 u42 42) u48 48),Z1124,Z1124⟩,⟨Z1957,Z6743,Z1957,Z1957⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7739 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4815 u38 38),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R (R Z1366 u11 11) u28 28),(R Z5611 u42 42),(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨(R u107 Z2232 107),Z6886,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3509⟩,⟨⟨(R u7 Z714 7),(R Z5227 u45 45),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1605 u127 127),(R (R Z5768 u42 42) u48 48),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2608,Z7073,Z2608,Z2608⟩,Z3727⟩,⟨⟨(R u20 Z926 20),(R Z5347 u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1762,(R Z6362 u28 28),Z1762,Z1762⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7491 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,(R Z4215 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4284 u45 45) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z989 20),(R (R Z5380 u42 42) u90 90),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1822,Z6510,Z1822,Z1822⟩,⟨(R u117 Z2864 117),(R Z7529 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4587 u42 42) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),(R Z5514 u48 48),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1997 7),Z6797,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u75 Z531 75),(R (R Z4849 u38 38) u42 42),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5664 u42 42) u45 45),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R (R Z2423 u43 43) u45 45) u48 48),Z6924,(R (R (R Z2423 u43 43) u45 45) u48 48),(R (R (R Z2423 u43 43) u45 45) u48 48)⟩,Z3572⟩,⟨⟨Z801,(R Z5262 u38 38),Z801,Z801⟩,⟨Z1652,Z5855,Z1652,Z1652⟩,⟨Z2651,Z7120,Z2651,Z2651⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4367 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u117 Z1064 117),Z5419,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1838,Z6626,Z1838,Z1838⟩,⟨(R u121 Z2949 121),(R Z7592 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4688,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1222,(R Z5546 u42 42),Z1222,Z1222⟩,⟨Z2067,Z6822,Z2067,Z2067⟩,Z3352⟩,⟨⟨(R u75 Z578 75),Z4889,(R u75 Z578 75),(R u75 Z578 75)⟩,⟨(R Z1497 u125 125),Z5696,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2507,Z6947,Z2507,Z2507⟩,Z3615⟩,⟨⟨(R u65 Z843 65),(R Z5302 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),Z6022,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z7297 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3864⟩⟩,⟨⟨⟨(R u20 Z153 20),(R Z4419 u127 127),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1105,(R Z5444 u42 42),Z1105,Z1105⟩,⟨Z1871,Z6720,Z1871,Z1871⟩,⟨(R u57 Z3022 57),(R Z7692 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4791 u45 45) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1282 u90 90),(R Z5588 u42 42),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6849,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3437⟩,⟨⟨(R u46 (R u14 Z656 14) 46),Z5209,(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨Z1578,(R (R Z5736 u38 38) u48 48),Z1578,Z1578⟩,⟨(R (R Z2582 u54 54) u58 58),Z7056,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3651⟩,⟨⟨Z882,(R (R Z5332 u45 45) u90 90),Z882,Z882⟩,⟨Z1750,Z6162,Z1750,Z1750⟩,⟨Z2706,Z7347,Z2706,Z2706⟩,Z4003⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4485 u48 48),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1128,(R Z5482 u45 45),Z1128,Z1128⟩,⟨Z1969,Z6765,Z1969,Z1969⟩,⟨(R Z3118 u108 108),(R Z7749 u28 28),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z431 65),Z4820,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u75 Z1373 75),(R (R Z5625 u45 45) u48 48),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6890,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3517⟩,⟨⟨(R u71 Z733 71),Z5235,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5774 u42 42),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2619,(R Z7078 u108 108),Z2619,Z2619⟩,Z3752⟩,⟨⟨Z958,(R (R Z5355 u45 45) u90 90),Z958,Z958⟩,⟨(R Z1787 u43 43),(R Z6386 u108 108),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7502 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4291 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z5392 u45 45) u90 90),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1826,Z6530,Z1826,Z1826⟩,⟨(R u56 Z2888 56),(R Z7568 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4643 u45 45),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R Z5522 u42 42),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2013 71),(R Z6802 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R (R Z4860 u42 42) u45 45),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5670 u42 42),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2429,(R Z6928 u108 108),Z2429,Z2429⟩,Z3579⟩,⟨⟨(R Z805 u78 78),(R (R Z5270 u42 42) u48 48),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1656,Z5970,Z1656,Z1656⟩,⟨Z2660,(R Z7130 u28 28),Z2660,Z2660⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4379 u38 38),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,Z5425,Z1077,Z1077⟩,⟨Z1848,(R Z6674 u108 108),Z1848,Z1848⟩,⟨(R u121 Z2955 121),(R Z7596 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4708 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1232 u120 120),(R Z5561 u45 45),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2077 u120 120),Z6832,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3372⟩,⟨⟨Z586,(R Z5194 u90 90),Z586,Z586⟩,⟨(R u126 Z1535 126),(R Z5707 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2535 121),Z6960,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3619⟩,⟨⟨(R u65 Z851 65),(R Z5315 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,Z6050,Z1706,Z1706⟩,⟨(R u56 Z2678 56),Z7302,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3880⟩⟩,⟨⟨⟨Z163,(R Z4429 u42 42),Z163,Z163⟩,⟨Z1112,Z5449,Z1112,Z1112⟩,⟨(R u117 Z1903 117),Z6733,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z3046 121),Z7707,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z386,(R Z4797 u90 90),Z386,Z386⟩,⟨(R (R Z1312 u28 28) u58 58),Z5593,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2171,Z6861,Z2171,Z2171⟩,Z3471⟩,⟨⟨(R u14 Z663 14),(R Z5214 u45 45),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1582,(R (R Z5742 u38 38) u127 127),Z1582,Z1582⟩,⟨Z2589,Z7061,Z2589,Z2589⟩,Z3665⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5338 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1754,Z6294,Z1754,Z1754⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7401 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4189 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4515 u38 38) u42 42),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5488 u48 48),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1975 u110 110),Z6772,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z3123 u108 108),(R Z7761 u28 28),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z470,Z4826,Z470,Z470⟩,⟨(R u75 Z1381 75),(R (R Z5631 u45 45) u127 127),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R (R Z2266 u42 42) u43 43),Z6894,(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,Z3525⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z5240 u48 48),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1635,(R (R Z5817 u45 45) u48 48),Z1635,Z1635⟩,⟨Z2634,Z7087,Z2634,Z2634⟩,Z3763⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5361 u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1791 u43 43),(R Z6410 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 Z2815 126),(R Z7512 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4263 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z974 20),(R (R Z5367 u38 38) u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u107 Z1805 107),Z6430,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u56 Z2831 56),(R Z7518 u108 108),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z292,(R (R Z4551 u38 38) u127 127),Z292,Z292⟩,⟨(R u7 Z1146 7),(R Z5498 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),Z6782,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3206 126),(R Z7808 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4839 u42 42),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1427,(R (R Z5653 u38 38) u42 42),Z1427,Z1427⟩,⟨Z2339,Z6899,Z2339,Z2339⟩,Z3534⟩,⟨⟨(R u71 Z751 71),(R Z5247 u38 38),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1642,(R Z5826 u45 45),Z1642,Z1642⟩,⟨Z2643,(R Z7097 u28 28),Z2643,Z2643⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4312 u90 90) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1049 u53 53),(R (R Z5401 u48 48) u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1831,(R (R Z6554 u28 28) u108 108),Z1831,Z1831⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),(R Z7584 u108 108),(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4652 u48 48),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u56 Z1191 56),(R Z5531 u127 127),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2022 71),Z6811,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3328⟩,⟨⟨Z564,(R (R Z4867 u42 42) u127 127),Z564,Z564⟩,⟨Z1479,(R Z5685 u45 45),Z1479,Z1479⟩,⟨Z2489,(R Z6936 u28 28),Z2489,Z2489⟩,Z3596⟩,⟨⟨(R Z810 u78 78),(R (R Z5285 u45 45) u48 48),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u1 Z1666 1),Z5994,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,Z7145,Z2665,Z2665⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4392 u45 45),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5433 u42 42),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1857,Z6710,Z1857,Z1857⟩,⟨(R u121 Z2963 121),(R Z7614 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4778,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),(R Z5570 u48 48),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2082 u120 120),(R Z6839 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3384⟩,⟨⟨Z641,(R (R Z5200 u45 45) u90 90),Z641,Z641⟩,⟨Z1557,(R (R (R Z5716 u38 38) u42 42) u127 127),Z1557,Z1557⟩,⟨(R u121 Z2547 121),Z6990,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3637⟩,⟨⟨Z864,(R Z5321 u90 90),Z864,Z864⟩,⟨(R (R Z1738 u38 38) u42 42),Z6098,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u56 Z2683 56),(R Z7310 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3886⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4441 u48 48),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1118,(R (R Z5457 u38 38) u48 48),Z1118,Z1118⟩,⟨Z1951,Z6739,Z1951,Z1951⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7734 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4807,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),(R Z5602 u38 38),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2226 107),Z6876,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3501⟩,⟨⟨Z705,Z5223,Z705,Z705⟩,⟨(R Z1602 u127 127),(R (R Z5763 u42 42) u45 45),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2602,Z7069,Z2602,Z2602⟩,Z3691⟩,⟨⟨Z917,(R (R Z5344 u45 45) u90 90),Z917,Z917⟩,⟨Z1759,Z6350,Z1759,Z1759⟩,⟨(R u117 Z2758 117),(R Z7444 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4275 u42 42) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z982 20),(R (R (R Z5375 u42 42) u48 48) u90 90),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1819,(R Z6494 u28 28),Z1819,Z1819⟩,⟨Z2842,(R Z7525 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R Z297 u78 78),(R Z4567 u42 42),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1161 71),(R Z5510 u38 38),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1993 7),Z6794,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7825,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u107 (R u75 Z523 75) 107),Z4844,(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5658 u38 38),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6920,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3568⟩,⟨⟨(R Z783 u48 48),(R Z5257 u127 127),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1649,(R (R Z5837 u45 45) u127 127),Z1649,Z1649⟩,⟨Z2647,(R Z7108 u28 28),Z2647,Z2647⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4324,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u117 Z1056 117),(R (R Z5407 u90 90) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1835,Z6610,Z1835,Z1835⟩,⟨(R u57 Z2946 57),(R Z7589 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4671 u48 48) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 Z1198 56),(R (R Z5543 u42 42) u45 45),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2057,Z6816,Z2057,Z2057⟩,Z3339⟩,⟨⟨(R u75 Z574 75),(R (R Z4882 u45 45) u127 127),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1490,(R Z5691 u48 48),Z1490,Z1490⟩,⟨(R (R Z2503 u108 108) u110 110),Z6941,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3611⟩,⟨⟨(R u1 Z823 1),(R Z5292 u48 48),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),Z6010,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u20 Z2670 20),Z7293,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4404,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5441,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1867,Z6717,Z1867,Z1867⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7688 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4786 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),(R Z5580 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),(R Z6843 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3390⟩,⟨⟨Z651,(R Z5206 u90 90),Z651,Z651⟩,⟨Z1566,(R (R Z5730 u38 38) u45 45),Z1566,Z1566⟩,⟨Z2560,Z7053,Z2560,Z2560⟩,Z3645⟩,⟨⟨(R u20 Z878 20),(R Z5328 u90 90),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1744,(R Z6130 u28 28),Z1744,Z1744⟩,⟨Z2694,Z7332,Z2694,Z2694⟩,Z3997⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4452,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1125,(R Z5467 u42 42),Z1125,Z1125⟩,⟨Z1960,(R Z6744 u108 108),Z1960,Z1960⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7741 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z4816 u42 42),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1369,(R Z5612 u42 42),Z1369,Z1369⟩,⟨(R u107 (R u75 Z2233 75) 107),Z6887,(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,Z3510⟩,⟨⟨(R u7 Z719 7),(R Z5228 u48 48),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1606,(R (R Z5769 u42 42) u48 48),Z1606,Z1606⟩,⟨Z2611,Z7074,Z2611,Z2611⟩,Z3729⟩,⟨⟨Z943,(R (R Z5351 u90 90) u127 127),Z943,Z943⟩,⟨Z1763,Z6370,Z1763,Z1763⟩,⟨(R (R u117 Z2767 117) u125 125),Z7494,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,(R Z4223 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4285 u48 48) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R (R Z5381 u42 42) u90 90) u127 127),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1823,Z6514,Z1823,Z1823⟩,⟨(R (R Z2876 u120 120) u127 127),Z7547,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4623 u45 45) u48 48),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1169 71),Z5515,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2007 71),Z6798,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u107 (R u75 Z532 75) 107),(R (R Z4851 u38 38) u45 45),(R u107 (R u75 Z532 75) 107),(R u107 (R u75 Z532 75) 107)⟩,⟨Z1447,(R (R Z5665 u42 42) u48 48),Z1447,Z1447⟩,⟨(R (R Z2426 u43 43) u48 48),Z6925,(R (R Z2426 u43 43) u48 48),(R (R Z2426 u43 43) u48 48)⟩,Z3574⟩,⟨⟨Z802,(R Z5266 u38 38),Z802,Z802⟩,⟨Z1653,Z5954,Z1653,Z1653⟩,⟨Z2652,Z7123,Z2652,Z2652⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4371,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u117 Z1067 117),(R Z5421 u42 42),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1843,Z6634,Z1843,Z1843⟩,⟨(R u121 Z2951 121),(R (R Z7593 u28 28) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4691 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1229 u84 84),(R (R Z5550 u42 42) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2069,(R Z6829 u28 28),Z2069,Z2069⟩,Z3353⟩,⟨⟨(R u75 Z580 75),Z4892,(R u75 Z580 75),(R u75 Z580 75)⟩,⟨(R Z1498 u125 125),(R Z5697 u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 Z2509 57),Z6948,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3616⟩,⟨⟨(R u65 Z845 65),(R Z5312 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),Z6026,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u20 Z2675 20),Z7298,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3866⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4420 u127 127),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1106,(R Z5446 u45 45),Z1106,Z1106⟩,⟨(R (R Z1897 u45 45) u53 53),(R Z6727 u108 108),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨(R u57 Z3029 57),(R (R Z7693 u28 28) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4792 u48 48) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1296,(R Z5590 u45 45),Z1296,Z1296⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6856,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3449⟩,⟨⟨(R u14 Z657 14),Z5210,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1579,(R (R (R Z5737 u38 38) u48 48) u127 127),Z1579,Z1579⟩,⟨(R Z2584 u58 58),(R Z7058 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3658⟩,⟨⟨Z897,(R (R Z5333 u48 48) u90 90),Z897,Z897⟩,⟨Z1751,Z6166,Z1751,Z1751⟩,⟨(R Z2713 u120 120),(R Z7353 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z4004⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4487 u48 48),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,(R Z5483 u45 45),Z1129,Z1129⟩,⟨(R Z1971 u110 110),Z6766,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3119,(R (R Z7750 u28 28) u108 108),Z3119,Z3119⟩⟩,⟨⟨Z440,Z4821,Z440,Z440⟩,⟨(R u75 Z1375 75),(R Z5626 u45 45),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨Z2262,(R Z6891 u28 28),Z2262,Z2262⟩,Z3519⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R Z5236 u38 38),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5777 u42 42),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2620,Z7082,Z2620,Z2620⟩,Z3754⟩,⟨⟨Z961,(R (R Z5356 u48 48) u90 90),Z961,Z961⟩,⟨Z1788,Z6394,Z1788,Z1788⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7505,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4292 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R (R Z5395 u45 45) u90 90),Z1023,Z1023⟩,⟨Z1827,(R Z6534 u28 28),Z1827,Z1827⟩,⟨(R u56 Z2897 56),(R Z7578 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4644 u45 45),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R Z5524 u45 45),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),Z6807,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3317⟩,⟨⟨Z546,(R (R Z4861 u42 42) u48 48),Z546,Z546⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5671 u42 42) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u107 Z2432 107),Z6930,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3589⟩,⟨⟨(R Z806 u78 78),(R Z5271 u42 42),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1657,Z5974,Z1657,Z1657⟩,⟨Z2661,(R Z7131 u28 28),Z2661,Z2661⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4380 u38 38),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,Z5429,Z1079,Z1079⟩,⟨Z1850,Z6682,Z1850,Z1850⟩,⟨(R u121 Z2956 121),Z7605,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4768 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5564 u45 45),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2078,Z6834,Z2078,Z2078⟩,Z3373⟩,⟨⟨Z589,(R Z5195 u90 90),Z589,Z589⟩,⟨(R u126 Z1541 126),(R (R (R Z5709 u38 38) u42 42) u45 45),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6961 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3620⟩,⟨⟨(R u65 Z853 65),(R (R Z5316 u38 38) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1712,Z6054,Z1712,Z1712⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z7303 u108 108),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,Z3881⟩⟩,⟨⟨⟨Z180,(R Z4431 u42 42),Z180,Z180⟩,⟨Z1113,Z5452,Z1113,Z1113⟩,⟨(R u117 Z1905 117),Z6734,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7708 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z387,(R (R Z4798 u90 90) u127 127),Z387,Z387⟩,⟨(R (R Z1313 u30 30) u58 58),Z5596,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6864,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3472⟩,⟨⟨(R u46 (R u14 Z665 14) 46),Z5216,(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨Z1584,(R Z5745 u38 38),Z1584,Z1584⟩,⟨Z2590,Z7062,Z2590,Z2590⟩,Z3668⟩,⟨⟨(R Z913 u84 84),(R (R Z5339 u90 90) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1755,Z6298,Z1755,Z1755⟩,⟨(R (R Z2718 u84 84) u120 120),Z7412,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z4524 u38 38) u45 45),Z247,Z247⟩,⟨(R u7 Z1139 7),(R Z5489 u48 48),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1976 u110 110),Z6773,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 Z3200 126),(R (R Z7764 u28 28) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z481,(R Z4828 u42 42),Z481,Z481⟩,⟨(R u75 Z1384 75),(R Z5636 u48 48),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R (R Z2267 u43 43) u48 48),Z6895,(R (R Z2267 u43 43) u48 48),(R (R Z2267 u43 43) u48 48)⟩,Z3528⟩,⟨⟨(R u71 Z745 71),Z5241,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1637,(R (R Z5818 u45 45) u48 48),Z1637,Z1637⟩,⟨Z2635,Z7090,Z2635,Z2635⟩,Z3775⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5362 u90 90) u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u107 Z1793 107),Z6414,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u126 Z2816 126),Z7513,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4251 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31393 ok31393)
