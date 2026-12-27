import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s40823 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326271) (lf 909815091565248544) (lf 90117)) (node (lf 125355869642914) (lf 126456722931776) (lf 125355869642914) (lf 125355869642914)) (node (lf 12027736542807803314182) (lf 9150593983432754987092) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407143526567) (lf 1103512763743715396) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 110511187370117) (lf 3506547) (lf 107764488273988) (lf 110511187370117)) (node (lf 130304007577741) (lf 1116994970222805032) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793800333) (lf 1103463281961631756) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718443) (lf 882806691161735176) (lf 17114718443) (lf 17114718443))) (node (node (lf 5570256915) (lf 1053944576446644282) (lf 5570256915) (lf 5570256915)) (node (lf 12349489318) (lf 9150638997438796218412) (lf 12349489318) (lf 12349489318)) (node (lf 1098999269653250196) (lf 134706147213334) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2089211) (lf 891789697939456012) (lf 2089211) (lf 2089211))) (node (node (lf 2214846487) (lf 8265096191712208519192) (lf 2214846487) (lf 2214846487)) (node (lf 106115288670369) (lf 9371999934020294885434) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321435) (lf 101166210785318) (lf 15101321435) (lf 15101321435)) (node (lf 3244301) (lf 107758045659158) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597573) (lf 3227975) (lf 891802892078989348) (lf 1597573)) (node (lf 22542605918217) (lf 125358016593996) (lf 22542605918217) (lf 22542605918217)) (node (lf 5973286981) (lf 8486529217773582450784) (lf 5973286981) (lf 5973286981)) (node (lf 6778593321) (lf 1130534363252768862) (lf 6778593321) (lf 6778593321))) (node (node (lf 112711552868493) (lf 3539325) (lf 891820484265033796) (lf 112711552868493)) (node (lf 7449468971) (lf 1008918473160097832) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 138001058463756) (lf 14966972615) (lf 14966972615)) (node (lf 1941681) (lf 8781559980984648679432) (lf 1941681) (lf 1941681))) (node (node (lf 954846693886673028) (lf 1117015861950873696) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103916399583387) (lf 981896874993221684) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426767385) (lf 1130514567479771162) (lf 66526426767385) (lf 66526426767385)) (node (lf 2007229) (lf 720657310145576980) (lf 2007229) (lf 2007229))) (node (node (lf 1318945) (lf 13690830888) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 9150639008433912496192) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457348696) (lf 1103512761730449446) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227927) (lf 7453250302382673575962) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483200005) (lf 3342681) (lf 7453340380972290916390) (lf 2483200005)) (node (lf 90068884532267570048622602) (lf 125359358771296) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99739700883462732043010058) (lf 1103458883646619656) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 129207851638955) (lf 909801896485765128) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187975) (lf 14227767303) (lf 1187975) (lf 1187975)) (node (lf 35737416622125) (lf 1035951066443415592) (lf 35737416622125) (lf 35737416622125)) (node (lf 1646737) (lf 1130488178797658132) (lf 1646737) (lf 1646737)) (node (lf 2007267) (lf 8191020978444014092300) (lf 2007267) (lf 2007267))) (node (node (lf 48929945346057) (lf 128653061865496) (lf 48929945346057) (lf 48929945346057)) (node (lf 69823216705567) (lf 1144039658134208564) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610245066907) (lf 1130512368859136032) (lf 122610245066907) (lf 122610245066907)) (node (lf 1148555359906676926) (lf 8191237155624174780436) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1008911880453079184) (lf 125355869110316) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 55531042054213) (lf 8486511190180933402696) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181492323) (lf 1130512369932877872) (lf 7181492323) (lf 7181492323)) (node (lf 3227943) (lf 6493992592248802672672) (lf 3227943) (lf 3227943)))) (node (node (node (lf 188423) (lf 3506533) (lf 999892582073565226) (lf 188423)) (node (lf 26941055131661) (lf 954857684640038952) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551710789) (lf 1103486371437723656) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726061) (lf 6494001586253917896712) (lf 15906726061) (lf 15906726061))) (node (node (lf 3288473609) (lf 112159246352424) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 9150422824656682041388) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 137999715434518) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007269) (lf 7453232280287582666764) (lf 2007269) (lf 2007269))) (node (node (lf 50031738707987) (lf 8633913979596758794264) (lf 50031738707987) (lf 50031738707987)) (node (lf 140200551866543) (lf 8633995063081749282874) (lf 140200551866543) (lf 140200551866543)) (node (lf 14832853205) (lf 138001058660388) (lf 14832853205) (lf 14832853205)) (node (lf 3260675) (lf 90165859352598) (lf 3260675) (lf 3260675))) (node (node (lf 15235080355) (lf 109963645616186) (lf 15235080355) (lf 15235080355)) (node (lf 125908377247941) (lf 8265123241897275113548) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 16845832280) (lf 6778560549) (lf 6778560549)) (node (lf 3375413) (lf 7453277327278972731424) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 155655) (lf 3440961) (lf 828755800930730020) (lf 155655)) (node (lf 125355869642884) (lf 112163608428616) (lf 125355869642884) (lf 125355869642884)) (node (lf 15503794375) (lf 9150611997831264501844) (lf 15503794375) (lf 15503794375)) (node (lf 130857387704486) (lf 138001997561926) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 900799099506311300) (lf 3424633) (lf 1071965575314260038) (lf 900799099506311300)) (node (lf 8707709976289488486564) (lf 1116998268757737512) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989323) (lf 1103466580496564236) (lf 6375989323) (lf 6375989323)) (node (lf 16040911055) (lf 999900281473581064) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 1026930672914726923) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 1008908577555300404) (lf 16711688377) (lf 16711688377)) (node (lf 1720518) (lf 1130493676758532122) (lf 1720518) (lf 1720518)) (node (lf 893021) (lf 101165002047508) (lf 893021) (lf 893021))) (node (node (lf 4228112411) (lf 8634085116382599184408) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595545776) (lf 8412616123096857378880) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101321375) (lf 1130507971215212582) (lf 15101321375) (lf 15101321375)) (node (lf 3211535) (lf 111056580591638) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3162443) (lf 1071946878650351652) (lf 1335443)) (node (lf 2751782921) (lf 123159530176596) (lf 2751782921) (lf 2751782921)) (node (lf 13490512069) (lf 9372063005305799114848) (lf 13490512069) (lf 13490512069)) (node (lf 1925227) (lf 7453115184498247565320) (lf 1925227) (lf 1925227))) (node (node (lf 918828891648401540) (lf 3539327) (lf 909835982286176326) (lf 918828891648401540)) (node (lf 11879702699) (lf 1008922871206674472) (lf 11879702699) (lf 11879702699)) (node (lf 1695949) (lf 1103490769752735756) (lf 1695949) (lf 1695949)) (node (lf 958547) (lf 5682263784414951669772) (lf 958547) (lf 958547))) (node (node (lf 116558434312324) (lf 1117019160485757030) (lf 116558434312324) (lf 116558434312324)) (node (lf 9224227824150620029082) (lf 1008922871206674484) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794139) (lf 1130534358689366042) (lf 1794139) (lf 1794139)) (node (lf 9445858999802391134396) (lf 738671708655091732) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 53330676293649) (lf 15301640232) (lf 53330676293649) (lf 53330676293649)) (node (lf 13624729795) (lf 8412634141893413404744) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401323098144) (lf 1130507971483648042) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3162395) (lf 792718202718519322) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10000343173) (lf 3473755) (lf 909818390100131878) (lf 10000343173)) (node (lf 102815948431523) (lf 126459138850916) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410416455883) (lf 1130488177992351752) (lf 120410416455883) (lf 120410416455883)) (node (lf 9224435015574619766954) (lf 7305604282303086018568) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1302663) (lf 14630469643) (lf 1302663) (lf 1302663)) (node (lf 35737416572945) (lf 1053967664244621352) (lf 35737416572945) (lf 35737416572945)) (node (lf 6107603027) (lf 1130494775867523092) (lf 6107603027) (lf 6107603027)) (node (lf 2056403) (lf 6272586616372495335436) (lf 2056403) (lf 2056403))) (node (node (lf 48930482233353) (lf 900803493189976088) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953575611) (lf 8043645209526441345082) (lf 12953575611) (lf 12953575611)) (node (lf 9224371956933029675162) (lf 134700912541728) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249067201) (lf 1071938082557329428) (lf 17249067201) (lf 17249067201))) (node (node (lf 2617548835) (lf 12885426228) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115941660810297348) (lf 8486529204579442917448) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369789635) (lf 1130514568956166192) (lf 15369789635) (lf 15369789635)) (node (lf 3408169) (lf 7305649331493499338784) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1368199) (lf 3359083) (lf 101166881636400) (lf 1368199)) (node (lf 26941055082509) (lf 105557411659816) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551661581) (lf 1103490769484300296) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676941) (lf 747672310840082440) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456909) (lf 126450682626059) (lf 11879456909) (lf 11879456909)) (node (lf 1466515) (lf 8265042159511796252716) (lf 1466515) (lf 1466515)) (node (lf 102762974726248130400632900) (lf 16443179030) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523800679) (lf 7453277316283856453644) (lf 8523800679) (lf 8523800679))) (node (node (lf 85232590957989897410068490) (lf 7822320290746845429784) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 8412697184591615311930) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 1103490771363348516) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 909820588183601174) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 123157785346106) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 9371954907919625748556) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1099008066820260036) (lf 1130512370872401982) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3506485) (lf 909828290536620064) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548875) (lf 3457347) (lf 7453277329477995986980) (lf 548875)) (node (lf 10847144904496058220550) (lf 125357748158536) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486430125394151096454) (lf 9372062998708729348180) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121016421) (lf 134703731114058) (lf 8121016421) (lf 8121016421))) (node (node (lf 221195) (lf 3187075) (lf 130854232637528) (lf 221195)) (node (lf 8707709976289488437388) (lf 981894675969933352) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449862223) (lf 1103472078054785036) (lf 7449862223) (lf 7449862223)) (node (lf 140203773485287) (lf 7453340364479616499720) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 46732801122323) (lf 1008922873824018516) (lf 46732801122323) (lf 46732801122323)) (node (lf 1531963) (lf 1008911876090232884) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 134702523695130) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056413) (lf 999880487445118996) (lf 2056413) (lf 2056413))) (node (node (lf 6375858207) (lf 8634112137980363456536) (lf 6375858207) (lf 6375858207)) (node (lf 9445602263833815416992) (lf 8633995066380284166208) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 14967070879) (lf 1130512369261789222) (lf 14967070879) (lf 14967070879)) (node (lf 3326223) (lf 828750302701420570) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1089541) (lf 3490125) (lf 7453277330577507614758) (lf 1089541)) (node (lf 3288670217) (lf 136353669906516) (lf 3288670217) (lf 3288670217)) (node (lf 110514207752328) (lf 9371999957110039068772) (lf 110514207752328) (lf 110514207752328)) (node (lf 61030076604459) (lf 7453151213295266594824) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 139271) (lf 1053925882802143243) (lf 999910174259609674) (lf 139271)) (node (lf 11745452199) (lf 1117009263874179112) (lf 11745452199) (lf 11745452199)) (node (lf 15101173961) (lf 134699570364428) (lf 15101173961) (lf 15101173961)) (node (lf 1007715) (lf 6272559594774731063308) (lf 1007715) (lf 1007715))) (node (node (lf 1252017190694215686) (lf 94568200896536) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 12953559227) (lf 1026940568519524404) (lf 12953559227) (lf 12953559227)) (node (lf 52232909840411) (lf 1103475377931894816) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902529118) (lf 7453250299084138692628) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 106113677910169) (lf 17046683688) (lf 106113677910169) (lf 106113677910169)) (node (lf 15235375299) (lf 8486457146985404858440) (lf 15235375299) (lf 15235375299)) (node (lf 15101321377) (lf 1103492970789290026) (lf 15101321377) (lf 15101321377)) (node (lf 3293467) (lf 855768597501820954) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 7453277332776530870314) (lf 11074117765)) (node (lf 129205167022243) (lf 136354877866086) (lf 129205167022243) (lf 129205167022243)) (node (lf 129207314800843) (lf 1130493675550572552) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742797) (lf 7453205256490795139080) (lf 7315742797) (lf 7315742797))) (node (node (lf 1695903) (lf 15435874315) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681310224) (lf 1144042956669141032) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14295916739) (lf 138001058529300) (lf 14295916739) (lf 14295916739)) (node (lf 1728691) (lf 7305631306099873546252) (lf 1728691) (lf 1728691))) (node (node (lf 101715631349897) (lf 1035911484024356888) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953575599) (lf 7822320309438543102010) (lf 12953575599) (lf 12953575599)) (node (lf 1810525) (lf 1130534359092019232) (lf 1810525) (lf 1810525)) (node (lf 2105569) (lf 999883785980035094) (lf 2105569) (lf 2105569))) (node (node (lf 3422904355) (lf 14630469684) (lf 3422904355) (lf 3422904355)) (node (lf 125907840311491) (lf 9150620998433449492552) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 1130534360165761072) (lf 15504007331) (lf 15504007331)) (node (lf 3260715) (lf 8781388857392947822624) (lf 3260715) (lf 3260715)))) (node (node (node (lf 22541666230281) (lf 3162479) (lf 7453367408067613327408) (lf 22541666230281)) (node (lf 97318390292621) (lf 136347495333928) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980237) (lf 909801899774525448) (lf 13758980237) (lf 13758980237)) (node (lf 69826438324327) (lf 7453250292487068925960) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187977) (lf 837764092583575559) (lf 1187977) (lf 1187977)) (node (lf 1387172460461703188) (lf 9150503889449974857772) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 102762974726248130400518164) (lf 134703328296982) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17181909236) (lf 909828289194442764) (lf 17181909236) (lf 17181909236))) (node (node (lf 120409073868947) (lf 8633977029991542095896) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926222913568) (lf 9371927876426256826426) (lf 175926222913568) (lf 175926222913568)) (node (lf 69825498701915) (lf 134701180977188) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178761) (lf 96762929217558) (lf 3178761) (lf 3178761))) (node (node (lf 29140078370853) (lf 136351925076026) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172895966150788) (lf 9150639015030982262860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099008066820014244) (lf 1130525565012131902) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3440955) (lf 855771896036704288) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 909828290805055524) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 139651399532616) (lf 15503515811) (lf 15503515811)) (node (lf 40136939708425) (lf 8634112174264247173210) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121016361) (lf 1103512764146368586) (lf 8121016361) (lf 8121016361))) (node (node (lf 9887797105876965343236) (lf 3416479) (lf 7453376422963449479230) (lf 9887797105876965343236)) (node (lf 4228259887) (lf 1053952271081603112) (lf 4228259887) (lf 4228259887)) (node (lf 1958095) (lf 1103475376589717516) (lf 1958095) (lf 1958095)) (node (lf 9372022478413690945710) (lf 891787498916200456) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10182981044251920580612) (lf 1117012563415990362) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11585104751532957909018) (lf 1026930672914726964) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66526426865689) (lf 1130511268944838682) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105565) (lf 828750302298767380) (lf 2105565) (lf 2105565))) (node (node (lf 12819095707) (lf 426024) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 9150539929242110165056) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 1130514568285077542) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 738675007189975066) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3490133) (lf 909828290939273254) (lf 4630585349)) (node (lf 58827831877675) (lf 126458467762266) (lf 58827831877675) (lf 58827831877675)) (node (lf 50032947060803) (lf 137998105485324) (lf 50032947060803) (lf 50032947060803)) (node (lf 130307900137643) (lf 792708304429301768) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 385055) (lf 12483354682) (lf 385055) (lf 385055)) (node (lf 16040452263) (lf 1035947767908483112) (lf 16040452263) (lf 16040452263)) (node (lf 15101173905) (lf 1130534357749841932) (lf 15101173905) (lf 15101173905)) (node (lf 811059) (lf 7231790286609372577804) (lf 811059) (lf 811059))) (node (node (lf 13745439023113) (lf 109961363914776) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 1144037459110920244) (lf 1564735) (lf 1564735)) (node (lf 104576584816600607743361050) (lf 138001058627616) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140203773386943) (lf 909828289731313684) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 123708011454617) (lf 112161729380396) (lf 123708011454617) (lf 123708011454617)) (node (lf 46734412128323) (lf 8412697192288196706376) (lf 46734412128323) (lf 46734412128323)) (node (lf 1153045214564941984) (lf 1130525563669954602) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3277089) (lf 8191264180520473935898) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 7453340383171314171946) (lf 13221798021)) (node (lf 1053944578930204834) (lf 139654620758136) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1053962173398221003) (lf 1130496974085505032) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 7315497005) (lf 828752500516749320) (lf 7315497005) (lf 7315497005))) (node (node (lf 1140957193) (lf 17046757502) (lf 1140957193) (lf 1140957193)) (node (lf 12953460909) (lf 1116987273641361452) (lf 12953460909) (lf 12953460909)) (node (lf 1728659) (lf 1130534358286712852) (lf 1728659) (lf 1728659)) (node (lf 958565) (lf 7010501415318493364236) (lf 958565) (lf 958565))) (node (node (lf 101165338624136) (lf 7822194189957278826520) (lf 101165338624136) (lf 101165338624136)) (node (lf 140200686117023) (lf 9150485882748046737466) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321749) (lf 1130496975964553252) (lf 6510321749) (lf 6510321749)) (node (lf 3195139) (lf 909815090625380374) (lf 3195139) (lf 3195139))) (node (node (lf 12013838499) (lf 15704342580) (lf 12013838499) (lf 12013838499)) (node (lf 112713432342661) (lf 8043735291414593568844) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 134703731900490) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 747685504979615776) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79791760605864921497911300) (lf 3342703) (lf 999895880608448560) (lf 79791760605864921497911300)) (node (lf 103915728511141) (lf 1008908577555300392) (lf 103915728511141) (lf 103915728511141)) (node (lf 15906480325) (lf 1103503963624030216) (lf 15906480325) (lf 15906480325)) (node (lf 13503516619794991923246) (lf 7453277314084833198088) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1204243) (lf 981886982408585274) (lf 1204243) (lf 1204243)) (node (lf 12416606375) (lf 8634058105779951190060) (lf 12416606375) (lf 12416606375)) (node (lf 1098999269653364932) (lf 16442392598) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1040507) (lf 855760900920426508) (lf 1040507) (lf 1040507))) (node (node (lf 119859250946194) (lf 8412634115505134338072) (lf 119859250946194) (lf 119859250946194)) (node (lf 106115691323553) (lf 9371972912422530613306) (lf 106115691323553) (lf 106115691323553)) (node (lf 12913153249393756454942) (lf 1130534359360454692) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293449) (lf 12348751894) (lf 3293449) (lf 3293449))) (node (node (lf 88255274378863047984037892) (lf 116561118134336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630151028807) (lf 9150566961834990714964) (lf 56630151028807) (lf 56630151028807)) (node (lf 6912794663) (lf 1130514570298343492) (lf 6912794663) (lf 6912794663)) (node (lf 3211583) (lf 8191237162221244547104) (lf 3211583) (lf 3211583)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 6494001601647080685604) (lf 155653)) (node (lf 1026915284114751620) (lf 128655746220096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736546106405347334) (lf 9371954912317672259668) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 127008828350631) (lf 1130534361507938372) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 110511187435657) (lf 3252619) (lf 1071964475802632260) (lf 110511187435657)) (node (lf 103915460010125) (lf 1144016568389681192) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 1130484879725854732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943823) (lf 891813890416492552) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403094675) (lf 1144016568994218042) (lf 10403094675) (lf 10403094675)) (node (lf 12752191654) (lf 9372062976718496792620) (lf 12752191654) (lf 12752191654)) (node (lf 14967005383) (lf 138004682096662) (lf 14967005383) (lf 14967005383)) (node (lf 2056427) (lf 909804096448970764) (lf 2056427) (lf 2056427))) (node (node (lf 4228128799) (lf 8634031073187070640152) (lf 4228128799) (lf 4228128799)) (node (lf 141300197695649) (lf 9372062984415078187066) (lf 141300197695649) (lf 141300197695649)) (node (lf 123710025195727) (lf 134702523793446) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260685) (lf 999906875724562454) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204359) (lf 3260743) (lf 8191246171619522560036) (lf 1204359)) (node (lf 2751782949) (lf 128656551526476) (lf 2751782949) (lf 2751782949)) (node (lf 48933166948361) (lf 9150612004428334268512) (lf 48933166948361) (lf 48933166948361)) (node (lf 8120770601) (lf 5460866824533992112136) (lf 8120770601) (lf 8120770601))) (node (node (lf 112711552835717) (lf 3359103) (lf 8191246189211708604484) (lf 112711552835717)) (node (lf 4228243495) (lf 1026932871938015272) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 1103486371706159116) (lf 16040714439) (lf 16040714439)) (node (lf 2105521) (lf 999873890375893000) (lf 2105521) (lf 2105521))) (node (node (lf 116558434312338) (lf 1035953267681312868) (lf 116558434312338) (lf 116558434312338)) (node (lf 105015911276715) (lf 1008918473160097844) (lf 105015911276715) (lf 105015911276715)) (node (lf 12691792317210304249880) (lf 134700509888538) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1941725) (lf 6493992585651732906004) (lf 1941725) (lf 1941725))) (node (node (lf 53330676293663) (lf 14227767336) (lf 53330676293663) (lf 53330676293663)) (node (lf 13624713411) (lf 9372062987713613070400) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738600517664) (lf 1130534359494672422) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3277079) (lf 765696604954247194) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 7453367402570055188518) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 126458870415456) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291179273090748661770) (lf 1130480481410842632) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444023324234498250) (lf 74772696449032) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1302673) (lf 14228185172) (lf 1302673) (lf 1302673)) (node (lf 35737416622121) (lf 1053965465221333032) (lf 35737416622121) (lf 35737416622121)) (node (lf 1843345) (lf 1130491477332590612) (lf 1843345) (lf 1843345)) (node (lf 2007251) (lf 8781316788803793485836) (lf 2007251) (lf 2007251))) (node (node (lf 18143619751945) (lf 136349643374616) (lf 18143619751945) (lf 18143619751945)) (node (lf 11732417495893935505438) (lf 1117021358502264884) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610245001371) (lf 1103492970118201376) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249067257) (lf 7453376399873705295892) (lf 17249067257) (lf 17249067257))) (node (node (lf 8265006124671624741008) (lf 136350985551916) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 55531042086981) (lf 8634085142770878251080) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913024067) (lf 909823889604427824) (lf 6913024067) (lf 6913024067)) (node (lf 3260711) (lf 828752502127362080) (lf 3260711) (lf 3260711)))) (node (node (node (lf 319495) (lf 3539301) (lf 882806693846089776) (lf 319495)) (node (lf 59926672416811) (lf 1026915279751708712) (lf 59926672416811) (lf 59926672416811)) (node (lf 42336231399437) (lf 1130507969201946632) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941733) (lf 828753600028393480) (lf 1941733) (lf 1941733))) (node (node (lf 3288604689) (lf 116557292929064) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 9371783753541599313964) (lf 3959857203) (lf 3959857203)) (node (lf 51133264076869) (lf 137999849668630) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007253) (lf 747674509863337996) (lf 2007253) (lf 2007253))) (node (node (lf 10404224882845061103626) (lf 7379562404179991855128) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 17114325167) (lf 9150503897146556252218) (lf 17114325167) (lf 17114325167)) (node (lf 14832853197) (lf 1103486373316771876) (lf 14832853197) (lf 14832853197)) (node (lf 3285391) (lf 999889283538255894) (lf 3285391) (lf 3285391))) (node (node (lf 12013887651) (lf 112162668904506) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289221) (lf 9150566957436944203852) (lf 117111747289221) (lf 117111747289221)) (node (lf 107598678076771388835266596) (lf 138003608961118) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391797) (lf 792721501253402656) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286727) (lf 3506497) (lf 7453250307880231714852) (lf 286727)) (node (lf 1368103) (lf 116561655005256) (lf 1368103) (lf 1368103)) (node (lf 13893165251) (lf 9371972926716181774420) (lf 13893165251) (lf 13893165251)) (node (lf 127008761233574) (lf 1130525565549002822) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 900803497552822404) (lf 3449251) (lf 111063023157322) (lf 900803497552822404)) (node (lf 8707655931444491223180) (lf 1144019866924613672) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731147) (lf 1130488178260787212) (lf 7449731147) (lf 7449731147)) (node (lf 16040911023) (lf 1071957875511640072) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161240211) (lf 1035937874518523976) (lf 14161240211) (lf 14161240211)) (node (lf 16711622809) (lf 1026922976333217844) (lf 16711622809) (lf 16711622809)) (node (lf 1818822) (lf 1130494776270176282) (lf 1818822) (lf 1818822)) (node (lf 1711434936395595868) (lf 855765297221779476) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 6375596059) (lf 9150593950447406153752) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933595545760) (lf 8633977051981774651456) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 140202833862863) (lf 1103489671985922086) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244303) (lf 999910174259494934) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3195211) (lf 828755801064947750) (lf 1597587)) (node (lf 26940786647049) (lf 125358553464916) (lf 26940786647049) (lf 26940786647049)) (node (lf 110514274869385) (lf 8634112179761805312100) (lf 110514274869385) (lf 110514274869385)) (node (lf 61030211084387) (lf 630578720528236552) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 112161729937549) (lf 10201653272) (lf 8781560015069509140550) (lf 112161729937549)) (node (lf 11879702695) (lf 1026937269984591912) (lf 11879702695) (lf 11879702695)) (node (lf 15101190345) (lf 1130512367516958732) (lf 15101190345) (lf 15101190345)) (node (lf 1007735) (lf 5903624713299868942348) (lf 1007735) (lf 1007735))) (node (node (lf 10256524826167014998022) (lf 1117021359509012586) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9224227824150619963546) (lf 1026937269984591924) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52233044189211) (lf 1103472079396962336) (lf 52233044189211) (lf 52233044189211)) (node (lf 2089087) (lf 8781388850795878055956) (lf 2089087) (lf 2089087))) (node (node (lf 10625612834976808763408) (lf 15435874344) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 14161600707) (lf 8633995070778330677320) (lf 14161600707) (lf 14161600707)) (node (lf 15101321437) (lf 1103489672254357546) (lf 15101321437) (lf 15101321437)) (node (lf 3195163) (lf 909828290133966874) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074084997) (lf 3490139) (lf 8191264187117543702566) (lf 11074084997)) (node (lf 129205167038635) (lf 128658162139236) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206509478091) (lf 1103469878763061256) (lf 129206509478091) (lf 129206509478091)) (node (lf 9224444022773874507946) (lf 7453178234893030866952) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1433735) (lf 15033171975) (lf 1433735) (lf 1433735)) (node (lf 91880723694654925561987088) (lf 1117018059967332392) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5704933443) (lf 1103475377126588436) (lf 5704933443) (lf 5704933443)) (node (lf 2056371) (lf 7453178237092054122508) (lf 2056371) (lf 2056371))) (node (node (lf 88520954912905) (lf 918817891967893528) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115691405487) (lf 8633941019886220738618) (lf 106115691405487) (lf 106115691405487)) (node (lf 9224371956933029609626) (lf 137999447425056) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105593) (lf 855768595756695574) (lf 2105593) (lf 2105593))) (node (node (lf 2885984291) (lf 13422362676) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853827) (lf 8634103157169387765832) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789603) (lf 134701986283568) (lf 15369789603) (lf 15369789603)) (node (lf 3162411) (lf 7453223284083444187168) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1630343) (lf 3391851) (lf 1071957878195994672) (lf 1630343)) (node (lf 11068532859376786292772) (lf 109955995041832) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12249124504285601153092) (lf 1130512367248523272) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906676909) (lf 6494019600652427411464) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187981) (lf 128651921014824) (lf 1187981) (lf 1187981)) (node (lf 12550824099) (lf 9150485875051465343020) (lf 12550824099) (lf 12550824099)) (node (lf 102762974726248130400632852) (lf 16845832214) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 792710506137124876) (lf 2039929) (lf 2039929))) (node (node (lf 102815008776339) (lf 8265042148516679974936) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738356162593) (lf 8486484160886587736122) (lf 35738356162593) (lf 35738356162593)) (node (lf 1008927827197329612) (lf 1130512369127571492) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3449251) (lf 93464394285078) (lf 3449251) (lf 3449251))) (node (node (lf 29139809902627) (lf 125356808634426) (lf 29139809902627) (lf 29139809902627)) (node (lf 7822338331541218279556) (lf 8634103159368411021388) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1099008066820260004) (lf 1130514569895690302) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3522869) (lf 101165807894560) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286739) (lf 3178821) (lf 792723700276658212) (lf 286739)) (node (lf 10847144907794660253702) (lf 126457259802696) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1646665) (lf 9150593986731289870426) (lf 1646665) (lf 1646665)) (node (lf 6913040457) (lf 138002265997386) (lf 6913040457) (lf 6913040457))) (node (node (lf 352267) (lf 3219847) (lf 7305793463174249873470) (lf 352267)) (node (lf 1433647) (lf 1008916274136809512) (lf 1433647) (lf 1433647)) (node (lf 1695947) (lf 1130493675819008012) (lf 1695947) (lf 1695947)) (node (lf 131407411994831) (lf 855758701897170952) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 46732801155093) (lf 1035944471588290644) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576050203) (lf 1053947873035026484) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332377) (lf 138001058578458) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056381) (lf 1071938082556788756) (lf 2056381) (lf 2056381))) (node (node (lf 10805829787) (lf 9150638986443679940632) (lf 10805829787) (lf 10805829787)) (node (lf 1597507) (lf 9150503900445091135552) (lf 1597507) (lf 1597507)) (node (lf 17114587343) (lf 909818392046288934) (lf 17114587343) (lf 17114587343)) (node (lf 3178773) (lf 7453205266386399789082) (lf 3178773) (lf 3178773)))) (node (node (node (lf 872488965) (lf 3391829) (lf 855785095410728998) (lf 872488965)) (node (lf 10920688686960707141640) (lf 139652204838996) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1663051) (lf 9371999958209550696550) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261609034) (lf 666607517547266056) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 253969) (lf 1105960) (lf 1071967769371279434) (lf 253969)) (node (lf 12819226795) (lf 1144030862041055272) (lf 12819226795) (lf 12819226795)) (node (lf 1679561) (lf 1103503963892465676) (lf 1679561) (lf 1679561)) (node (lf 1007699) (lf 6493920523659648335884) (lf 1007699) (lf 1007699))) (node (node (lf 1252017190627065862) (lf 10200973336) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12685107373) (lf 1117012562409111604) (lf 12685107373) (lf 12685107373)) (node (lf 50033349713947) (lf 1130496975696117792) (lf 50033349713947) (lf 50033349713947)) (node (lf 14093884496544902529086) (lf 765693306419363860) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 123705863954585) (lf 11543150636) (lf 123705863954585) (lf 123705863954585)) (node (lf 8338874188302428700867) (lf 8634031099575349706824) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345490593) (lf 1130514568553513002) (lf 141302345490593) (lf 141302345490593)) (node (lf 3178785) (lf 8191210137324945391642) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221601413) (lf 3342687) (lf 882806693443436586) (lf 13221601413)) (node (lf 837765199746654370) (lf 139653412798566) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 129207314768067) (lf 1103473177297993736) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315742765) (lf 720650713075810312) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695919) (lf 15704580202) (lf 1695919) (lf 1695919)) (node (lf 11879702701) (lf 1144050653250650152) (lf 11879702701) (lf 11879702701)) (node (lf 14295916691) (lf 1103486372243030036) (lf 14295916691) (lf 14295916691)) (node (lf 1126034062429536434) (lf 7453205258689818394636) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 828750302635262088) (lf 1053925882802274328) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953575583) (lf 8265042167208377647162) (lf 12953575583) (lf 12953575583)) (node (lf 6510321755) (lf 1103473179177041956) (lf 6510321755) (lf 6510321755)) (node (lf 2105537) (lf 101165807435798) (lf 2105537) (lf 2105537))) (node (node (lf 6644129827) (lf 15033172020) (lf 6644129827) (lf 6644129827)) (node (lf 125908377182403) (lf 9150639012831959007304) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442819) (lf 138001461477438) (lf 15772442819) (lf 15772442819)) (node (lf 3309867) (lf 828753601639006240) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40134926082057) (lf 3211631) (lf 7453376415266868084784) (lf 40134926082057)) (node (lf 103915460059301) (lf 864793387331960872) (lf 103915460059301) (lf 103915460059301)) (node (lf 112713566560397) (lf 1130514566271811592) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030076833871) (lf 765686709349597192) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 11879587985) (lf 125353386082356) (lf 11879587985) (lf 11879587985)) (node (lf 11363716796102272647188) (lf 8412670155297269645356) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 121510330785989) (lf 138001863180310) (lf 121510330785989) (lf 121510330785989)) (node (lf 140754200461496) (lf 101164465717260) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 102265185853586) (lf 9150485864056349065240) (lf 102265185853586) (lf 102265185853586)) (node (lf 106115691421857) (lf 8412724206189379584058) (lf 106115691421857) (lf 106115691421857)) (node (lf 69825498701903) (lf 1103503965503078436) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211529) (lf 107764488110102) (lf 3211529) (lf 3211529))) (node (node (lf 55528357437477) (lf 139650460008506) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670172896167501956) (lf 9372062994310682837068) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892455) (lf 1130534361105285182) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 7305793446681575456800) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 7453340379872779288612) (lf 1106053)) (node (lf 15503581351) (lf 116561923440716) (lf 15503581351) (lf 15503581351)) (node (lf 5973286983) (lf 9371981937213971415130) (lf 5973286983) (lf 5973286983)) (node (lf 6912811049) (lf 1130534361910591562) (lf 6912811049) (lf 6912811049))) (node (node (lf 81000834017446539126980612) (lf 3441021) (lf 891817185730150462) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 1117002666804314152) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 1130496974353940492) (lf 13893198023) (lf 13893198023)) (node (lf 1958125) (lf 8781541966586139164680) (lf 1958125) (lf 1958125))) (node (node (lf 117108257235091) (lf 1144034161180262490) (lf 117108257235091) (lf 117108257235091)) (node (lf 105016045559979) (lf 1053952271081603124) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526963769417) (lf 1130512368456482842) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105533) (lf 7231844334202947633172) (lf 2105533) (lf 2105533))) (node (node (lf 14966579355) (lf 12482723880) (lf 14966579355) (lf 14966579355)) (node (lf 5570650179) (lf 8634058116775067467840) (lf 5570650179) (lf 5570650179)) (node (lf 53332690051105) (lf 134701315194918) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326229) (lf 828753601236353050) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409392645) (lf 3539285) (lf 101166210547750) (lf 1409392645)) (node (lf 58827831894059) (lf 128657491050586) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979623499) (lf 16845283350) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962059) (lf 101164196741128) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647199) (lf 12482723851) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 1053962166686400552) (lf 16040583343) (lf 16040583343)) (node (lf 1679505) (lf 134700106694676) (lf 1679505) (lf 1679505)) (node (lf 679987) (lf 7305577262904345001996) (lf 679987) (lf 679987))) (node (node (lf 48929945346069) (lf 116558433779736) (lf 48929945346069) (lf 48929945346069)) (node (lf 69823350956091) (lf 1035953265466703924) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610379350171) (lf 1130507970812559392) (lf 122610379350171) (lf 122610379350171)) (node (lf 1153061709118554334) (lf 7453340371076686266388) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 864779649745617040) (lf 116559775957036) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 55530505150531) (lf 8486484168583169130568) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859683) (lf 1130534359763107882) (lf 1859683) (lf 1859683)) (node (lf 3227941) (lf 8781559990880253329434) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 7453367404769078444074) (lf 7231862348606289805445)) (node (lf 1053944579064422562) (lf 837764092583575592) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1053962173263995074) (lf 1130500272620437512) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1941739) (lf 7453223270889304653832) (lf 1941739) (lf 1941739))) (node (node (lf 2214731789) (lf 9060122664) (lf 2214731789) (lf 2214731789)) (node (lf 11879686289) (lf 7084387488397454164012) (lf 11879686289) (lf 11879686289)) (node (lf 14698569923) (lf 137999044263958) (lf 14698569923) (lf 14698569923)) (node (lf 958549) (lf 7453223273088327909388) (lf 958549) (lf 958549))) (node (node (lf 101165808427144) (lf 918817891967991832) (lf 101165808427144) (lf 101165808427144)) (node (lf 12819325103) (lf 9371846811632964010042) (lf 12819325103) (lf 12819325103)) (node (lf 6510321741) (lf 1103478676735262756) (lf 6510321741) (lf 6510321741)) (node (lf 3219847) (lf 87966836064278) (lf 3219847) (lf 3219847))) (node (node (lf 15235063971) (lf 16643981364) (lf 15235063971) (lf 15235063971)) (node (lf 125908377215173) (lf 8265096220299510841420) (lf 125908377215173) (lf 125908377215173)) (node (lf 59930162520101) (lf 138002266783818) (lf 59930162520101) (lf 59930162520101)) (node (lf 3244337) (lf 7453250305681208459296) (lf 3244337) (lf 3244337)))) (node (node (node (lf 79791760605869319544422404) (lf 3482023) (lf 909831590682116158) (lf 79791760605869319544422404)) (node (lf 97318390243469) (lf 1026922976333217832) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758931085) (lf 1130525561388253192) (lf 13758931085) (lf 13758931085)) (node (lf 13503584176538449985582) (lf 792708307113869320) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1543675923) (lf 1026922976333217799) (lf 1543675923) (lf 1543675923)) (node (lf 12819308711) (lf 9150593961442522431532) (lf 12819308711) (lf 12819308711)) (node (lf 1098999269653364884) (lf 16845045782) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1007723) (lf 882782498684698636) (lf 1007723) (lf 1007723))) (node (node (lf 981886983952621714) (lf 9150503878454858579992) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 141300197744801) (lf 8634112156672061128762) (lf 141300197744801) (lf 141300197744801)) (node (lf 105785658228184424664121374) (lf 1103475378334548006) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326217) (lf 909831583300042774) (lf 3326217) (lf 3326217))) (node (node (lf 125905692565667) (lf 119859653066816) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630151012419) (lf 9371927890719907987540) (lf 56630151012419) (lf 56630151012419)) (node (lf 61029808136231) (lf 134703328460868) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244351) (lf 8781532972581023940640) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 286725) (lf 3375425) (lf 828753601907441700) (lf 286725)) (node (lf 125355399856260) (lf 136352327729216) (lf 125355399856260) (lf 125355399856260)) (node (lf 12027736546106338197510) (lf 8486529211176512684116) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143297191) (lf 1130514570432561222) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 684626317392527492) (lf 3375481) (lf 108863999901766) (lf 684626317392527492)) (node (lf 130303739076749) (lf 981890277923356712) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 134699569823756) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 909828288926007304) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013707411) (lf 900825487650652224) (lf 12013707411) (lf 12013707411)) (node (lf 12752142502) (lf 900822184887795764) (lf 12752142502) (lf 12752142502)) (node (lf 14899888326) (lf 1130491477735243802) (lf 14899888326) (lf 14899888326)) (node (lf 2056411) (lf 999876089399148556) (lf 2056411) (lf 2056411))) (node (node (lf 6375612447) (lf 9150539907251877609496) (lf 6375612447) (lf 6375612447)) (node (lf 141300197630113) (lf 7822320312737077985344) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101321423) (lf 101166210834470) (lf 15101321423) (lf 15101321423)) (node (lf 3293453) (lf 909835981346619414) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335431) (lf 3293511) (lf 909817290588504100) (lf 1335431)) (node (lf 26940786663433) (lf 136353133035596) (lf 26940786663433) (lf 26940786663433)) (node (lf 4899512329) (lf 9371972933313251541088) (lf 4899512329) (lf 4899512329)) (node (lf 1621351947657871400) (lf 828739306377019400) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 94567664820356) (lf 3383707) (lf 999906875724726340) (lf 94567664820356)) (node (lf 7449468967) (lf 1035940071326973992) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 1130507969470382092) (lf 16040845519) (lf 16040845519)) (node (lf 140753462198448) (lf 1071931485487562760) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 954846693886673028) (lf 1117018060974129252) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911211163) (lf 1117004865827602484) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900403601361141784) (lf 137999044771866) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 1941693) (lf 7010501419716539875348) (lf 1941693) (lf 1941693))) (node (node (lf 35736342700049) (lf 14630469672) (lf 35736342700049) (lf 35736342700049)) (node (lf 14161584323) (lf 7822338331533634011208) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457348640) (lf 1130500274902138922) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3293463) (lf 828759098794573850) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 7453376409769309945894) (lf 4630814725)) (node (lf 102816082665643) (lf 136354475212896) (lf 102816082665643) (lf 102816082665643)) (node (lf 99740291233317385855918090) (lf 134699301388296) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9224444023324234498218) (lf 5903651732698609958920) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1433745) (lf 14630469639) (lf 1433745) (lf 1433745)) (node (lf 35737416605737) (lf 1117015860944044072) (lf 35737416605737) (lf 35737416605737)) (node (lf 1008919579920498832) (lf 1103472078591655956) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2007219) (lf 909804095509020684) (lf 2007219) (lf 2007219))) (node (node (lf 48930482233365) (lf 139648178307096) (lf 48930482233365) (lf 48930482233365)) (node (lf 11732696719620923834398) (lf 1144042956669141044) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 120410684874907) (lf 1130514567882424352) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105599) (lf 891794095985967124) (lf 2105599) (lf 2105599))) (node (node (lf 1008911880453030032) (lf 139649520484396) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 97926090784102505085681668) (lf 9150593976835685220424) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504023779) (lf 1103492971191943216) (lf 15504023779) (lf 15504023779)) (node (lf 3309863) (lf 7010501426313609642016) (lf 3309863) (lf 3309863)))) (node (node (node (lf 581639) (lf 3309929) (lf 891813893100847152) (lf 581639)) (node (lf 24741897609229) (lf 1035922479140667432) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132458688525) (lf 1103489669972656136) (lf 51132458688525) (lf 51132458688525)) (node (lf 1941709) (lf 7305658325498614562824) (lf 1941709) (lf 1941709))) (node (node (lf 9731940489) (lf 125353386082344) (lf 9731940489) (lf 9731940489)) (node (lf 1532083) (lf 7379562415175108132908) (lf 1532083) (lf 1532083)) (node (lf 51133264076821) (lf 138000118136854) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523817079) (lf 7453250294686092181516) (lf 8523817079) (lf 8523817079))) (node (node (lf 10404368998033136959498) (lf 8412580072309605793816) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 17114325151) (lf 9371864826031473524794) (lf 17114325151) (lf 17114325151)) (node (lf 15101305045) (lf 1130507971080994852) (lf 15101305045) (lf 15101305045)) (node (lf 3293443) (lf 101166210138134) (lf 3293443) (lf 3293443))) (node (node (lf 15235113123) (lf 116560715481146) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311429) (lf 9371927886321861476428) (lf 125907840311429) (lf 125907840311429)) (node (lf 125909316706469) (lf 138004682702958) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424565) (lf 882806692772347936) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155659) (lf 3522881) (lf 828759099465662500) (lf 155659)) (node (lf 10846892702916925472774) (lf 119860189937736) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15503777987) (lf 9150621005030519259220) (lf 15503777987) (lf 15503777987)) (node (lf 130857387475110) (lf 1103512763877933126) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 900803498022609030) (lf 3506553) (lf 999910180299456586) (lf 900803498022609030)) (node (lf 8707709976289488486540) (lf 918844280247222312) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989319) (lf 1103469879031496716) (lf 6375989319) (lf 6375989319)) (node (lf 17114718415) (lf 7231979435594699227144) (lf 17114718415) (lf 17114718415))) (node (node (lf 945853788618653843) (lf 1035940073541779532) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 136902151184537) (lf 1053944574500094004) (lf 136902151184537) (lf 136902151184537)) (node (lf 14899888326) (lf 1130496975293464602) (lf 14899888326) (lf 14899888326)) (node (lf 2105595) (lf 909808493555531796) (lf 2105595) (lf 2105595))) (node (node (lf 4228112407) (lf 8634103130781108699160) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933595480224) (lf 9150485886046581620800) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 14967070927) (lf 1130511269750145062) (lf 14967070927) (lf 14967070927)) (node (lf 3260687) (lf 1071967769371164694) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597603) (lf 3293515) (lf 7453250308979743342630) (lf 1597603)) (node (lf 3288670245) (lf 126458065109076) (lf 3288670245) (lf 3288670245)) (node (lf 13490512009) (lf 9150621013826612281444) (lf 13490512009) (lf 13490512009)) (node (lf 59930565173291) (lf 828743704423596040) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 112161729912964) (lf 83565568262155) (lf 999907975236354118) (lf 112161729912964)) (node (lf 12819243183) (lf 1035944469373550632) (lf 12819243183) (lf 12819243183)) (node (lf 1695945) (lf 1103492968776024076) (lf 1695945) (lf 1695945)) (node (lf 974931) (lf 6051198665889813790732) (lf 974931) (lf 974931))) (node (node (lf 10256524826167014998022) (lf 1144042957273284714) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9224218816401005428890) (lf 1117009263874179124) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 51133398212635) (lf 1130493677161185312) (lf 51133398212635) (lf 51133398212635)) (node (lf 69826975227967) (lf 828753600833699860) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10625756950164884619280) (lf 15704342568) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15235342531) (lf 8265096218100487585864) (lf 15235342531) (lf 15235342531)) (node (lf 123710025212065) (lf 1130511270018580522) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244315) (lf 101165405241370) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221568645) (lf 3244383) (lf 8781559997477323096102) (lf 13221568645)) (node (lf 102816082649251) (lf 136354743648356) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410282221763) (lf 1130491476527284232) (lf 120410282221763) (lf 120410282221763)) (node (lf 1941613) (lf 693629115311538184) (lf 1941613) (lf 1941613))) (node (node (lf 1695879) (lf 15033491552) (lf 1695879) (lf 1695879)) (node (lf 11215841098488869093392) (lf 1053968763756265512) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1745107) (lf 1103478675661520916) (lf 1745107) (lf 1745107)) (node (lf 1859795) (lf 693631314334793740) (lf 1859795) (lf 1859795))) (node (node (lf 101715631349909) (lf 981868287690604568) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115691405471) (lf 9150449853951027707962) (lf 106115691405471) (lf 106115691405471)) (node (lf 9224362949183415074970) (lf 1130525562998865952) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17249018081) (lf 909811792090447894) (lf 17249018081) (lf 17249018081))) (node (node (lf 6644080675) (lf 13690830900) (lf 6644080675) (lf 6644080675)) (node (lf 125907571876035) (lf 9150611991234194735176) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772475619) (lf 138000521166896) (lf 15772475619) (lf 15772475619)) (node (lf 3195179) (lf 738678305724858400) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122313) (lf 3441003) (lf 7453340386469849055280) (lf 1122313)) (node (lf 97318390292645) (lf 125351036878888) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980293) (lf 909801899371872264) (lf 13758980293) (lf 13758980293)) (node (lf 15906480301) (lf 828755799051681800) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715081) (lf 136348502523944) (lf 10805715081) (lf 10805715081)) (node (lf 12550824083) (lf 8412634126500250615852) (lf 12550824083) (lf 12550824083)) (node (lf 102762974708232082422267924) (lf 134702925594646) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121147481) (lf 882806691430170636) (lf 8121147481) (lf 8121147481))) (node (node (lf 120407194820755) (lf 8412616101106624823320) (lf 120407194820755) (lf 120407194820755)) (node (lf 175926223028272) (lf 8634058113476532584506) (lf 175926223028272) (lf 175926223028272)) (node (lf 1826911) (lf 1103492970386636836) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 101166881308694) (lf 3514795) (lf 3514795))) (node (node (lf 29140078338083) (lf 126456320278586) (lf 29140078338083) (lf 29140078338083)) (node (lf 8412634141899923931268) (lf 9150611993433217990732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099004218327990436) (lf 134702925807678) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3359035) (lf 7231979448788838760480) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548883) (lf 3195205) (lf 8191147092427720228900) (lf 548883)) (node (lf 10847144907794593103878) (lf 128656283091016) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166964805) (lf 9150612001129799385178) (lf 48933166964805) (lf 48933166964805)) (node (lf 6913040425) (lf 1103503968053215306) (lf 6913040425) (lf 6913040425))) (node (node (lf 614411) (lf 3375485) (lf 7453367415764194721854) (lf 614411)) (node (lf 3288719403) (lf 1026930672914726952) (lf 3288719403) (lf 3288719403)) (node (lf 1695943) (lf 1103473177566429196) (lf 1695943) (lf 1695943)) (node (lf 131407411994799) (lf 7305793433487435923464) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 46732801122309) (lf 1117009264881107028) (lf 46732801122309) (lf 46732801122309)) (node (lf 32439015923739) (lf 954873077803057204) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426865737) (lf 1130507970409906202) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105589) (lf 7453178241490100633620) (lf 2105589) (lf 2105589))) (node (node (lf 12819112095) (lf 9371999915328597213208) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 8265096213702441074752) (lf 4765294659) (lf 4765294659)) (node (lf 17114587295) (lf 1103492970520854566) (lf 17114587295) (lf 17114587295)) (node (lf 3195157) (lf 720660608680460314) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409359877) (lf 3424597) (lf 882806693175001126) (lf 1409359877)) (node (lf 1400875) (lf 123159932829786) (lf 1400875) (lf 1400875)) (node (lf 50033081294923) (lf 9372063008604333998182) (lf 50033081294923) (lf 50033081294923)) (node (lf 109412288176133265261609002) (lf 693629111150755848) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 385041) (lf 1105972) (lf 1071978764487606360) (lf 385041)) (node (lf 16040452267) (lf 1008926169741606952) (lf 16040452267) (lf 16040452267)) (node (lf 13758963857) (lf 1130525561656688652) (lf 13758963857) (lf 13758963857)) (node (lf 1007667) (lf 828743704692031500) (lf 1007667) (lf 1007667))) (node (node (lf 1253401) (lf 102264782405656) (lf 1253401) (lf 1253401)) (node (lf 12953559213) (lf 1026943867054456884) (lf 12953559213) (lf 12953559213)) (node (lf 104576584825608357357961290) (lf 1130500274231050272) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14093884496544902398014) (lf 7453277320681902964756) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 123708011454623) (lf 102266124582956) (lf 123708011454623) (lf 123708011454623)) (node (lf 1613893) (lf 9150539933640156676168) (lf 1613893) (lf 1613893)) (node (lf 15101304993) (lf 134701583630378) (lf 15101304993) (lf 15101304993)) (node (lf 3211553) (lf 7453376403172240179226) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 909828291207708714) (lf 11074183301)) (node (lf 1053937981860438178) (lf 136355146301546) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 981897982156300482) (lf 1130494775062216712) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7315693645) (lf 6125057697579801018376) (lf 7315693645) (lf 7315693645))) (node (node (lf 927837191354318982) (lf 16643981319) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12953460911) (lf 900814488306352172) (lf 12953460911) (lf 12953460911)) (node (lf 1794259) (lf 1103489670777962516) (lf 1794259) (lf 1794259)) (node (lf 2007157) (lf 720652912099065868) (lf 2007157) (lf 2007157))) (node (node (lf 87971199090824) (lf 1143997876691861528) (lf 87971199090824) (lf 87971199090824)) (node (lf 17114341567) (lf 8412616119798322495546) (lf 17114341567) (lf 17114341567)) (node (lf 6241869909) (lf 1130494776941264932) (lf 6241869909) (lf 6241869909)) (node (lf 17248821441) (lf 882793492458504214) (lf 17248821441) (lf 17248821441))) (node (node (lf 11208532131) (lf 15301640244) (lf 11208532131) (lf 11208532131)) (node (lf 117111747322053) (lf 9371999941716876279880) (lf 117111747322053) (lf 117111747322053)) (node (lf 15772442787) (lf 134703329247300) (lf 15772442787) (lf 15772442787)) (node (lf 3457325) (lf 7305658338692754096160) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79790579942186610048679940) (lf 3285391) (lf 891809489148756016) (lf 79790579942186610048679940)) (node (lf 95119232770189) (lf 900822184887795752) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849485) (lf 134699301928968) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826438324303) (lf 828759097586614280) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1319057) (lf 126452897726516) (lf 1319057) (lf 1319057)) (node (lf 1387172460461588500) (lf 9150539918246993887276) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 117112149942421) (lf 138001997414422) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712106168) (lf 7231979437793722482700) (lf 16712106168) (lf 16712106168))) (node (node (lf 119857371898002) (lf 9371846792941266337816) (lf 119857371898002) (lf 119857371898002)) (node (lf 106115691389105) (lf 8486529196882861523002) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825364451407) (lf 1130525563267301412) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227913) (lf 108863999754262) (lf 3227913) (lf 3227913))) (node (node (lf 55528894308389) (lf 109964048269376) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 8265123246295321624660) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 1103490773510832196) (lf 7449927751) (lf 7449927751)) (node (lf 3522875) (lf 7453367399271520305184) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 855774095059959844) (lf 1204357)) (node (lf 1035923583015338118) (lf 119860458373196) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964745) (lf 9371999951612480929882) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121000009) (lf 134706147213400) (lf 8121000009) (lf 8121000009))) (node (node (lf 9887797121270329483274) (lf 3473789) (lf 909831584239665214) (lf 9887797121270329483274)) (node (lf 3154468903) (lf 1144024264971190312) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 1130500272888872972) (lf 14966972619) (lf 14966972619)) (node (lf 2105583) (lf 909801897425715208) (lf 2105583) (lf 2105583))) (node (node (lf 117108257235077) (lf 1026943869403299936) (lf 117108257235077) (lf 117108257235077)) (node (lf 105016045559963) (lf 1117002666804314164) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287234073) (lf 909811794976522266) (lf 53332287234073) (lf 53332287234073)) (node (lf 2007277) (lf 7305631310497920057364) (lf 2007277) (lf 2007277))) (node (node (lf 14966841503) (lf 12885426216) (lf 14966841503) (lf 14966841503)) (node (lf 6644392003) (lf 9150566950839874437184) (lf 6644392003) (lf 6644392003)) (node (lf 53332690018337) (lf 137999850078246) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162391) (lf 7453232287984164061210) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483134469) (lf 3178841) (lf 999900283486847014) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 136354072559706) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979639883) (lf 134700912828448) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411962027) (lf 882780298318888968) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647215) (lf 12886007872) (lf 647215) (lf 647215)) (node (lf 8781505959783715651750) (lf 1144034160575987752) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1843401) (lf 137998641578004) (lf 1843401) (lf 1843401)) (node (lf 111830139851395718072385586) (lf 7453151215494289850380) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18143619768329) (lf 125354526933016) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823350956063) (lf 1053967664244621364) (lf 69823350956063) (lf 69823350956063)) (node (lf 121510733373595) (lf 1103489671583268896) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153061709118554302) (lf 7453367392674450538516) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1008894837821472912) (lf 119858310889516) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 46734412161093) (lf 9371927884122838220872) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913040483) (lf 138001058758704) (lf 6913040483) (lf 6913040483)) (node (lf 3162407) (lf 999883785980543002) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3424613) (lf 7453376411968333201450) (lf 1105927)) (node (lf 1417261) (lf 864785690750451752) (lf 1417261) (lf 1417261)) (node (lf 1053962173398212802) (lf 134702523547656) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906726117) (lf 738665111585325064) (lf 15906726117) (lf 15906726117))) (node (node (lf 3288473613) (lf 102258474024967) (lf 3288473613) (lf 3288473613)) (node (lf 12953460881) (lf 7379535393577343860780) (lf 12953460881) (lf 12953460881)) (node (lf 14698569875) (lf 137999446966294) (lf 14698569875) (lf 14698569875)) (node (lf 958517) (lf 738667310608580620) (lf 958517) (lf 958517))) (node (node (lf 1269787) (lf 1053925882802372632) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 8043699252721969889338) (lf 12819325087) (lf 12819325087)) (node (lf 6241820749) (lf 1130500274499485732) (lf 6241820749) (lf 6241820749)) (node (lf 3227907) (lf 792723697592205334) (lf 3227907) (lf 3227907))) (node (node (lf 11476983971) (lf 17046683700) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853765) (lf 8412670172889455689804) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 16443179096) (lf 7315693637) (lf 7315693637)) (node (lf 3260721) (lf 765699903489130528) (lf 3260721) (lf 3260721)))) (node (node (node (lf 79791760605869320014209030) (lf 3359091) (lf 104465953390654) (lf 79791760605869320014209030)) (node (lf 130304007577765) (lf 1035930175722176552) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832738445) (lf 1103512759717183496) (lf 14832738445) (lf 14832738445)) (node (lf 13503584176538181550126) (lf 8781442887394336833544) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1812111379) (lf 1035930177937129530) (lf 1812111379) (lf 1812111379)) (node (lf 104465954128038) (lf 8634103141776224976940) (lf 104465954128038) (lf 104465954128038)) (node (lf 1098995421161226388) (lf 134705073340438) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1007707) (lf 8191237151226128269324) (lf 1007707) (lf 1007707))) (node (node (lf 1302559) (lf 9371864807339775852568) (lf 1302559) (lf 1302559)) (node (lf 106115557171361) (lf 9371981919621785370682) (lf 106115557171361) (lf 106115557171361)) (node (lf 12913288357932668928030) (lf 1130496976098770982) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3178765) (lf 104459510726678) (lf 3178765) (lf 3178765))) (node (node (lf 125905692565637) (lf 123158187999296) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027628456416746422278) (lf 8412724220483030745172) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 65427854647335) (lf 1103503967650562116) (lf 65427854647335) (lf 65427854647335)) (node (lf 3277119) (lf 7453376406470775062560) (lf 3277119) (lf 3277119)))))) (node (node (node (node (node (lf 548869) (lf 3408193) (lf 7453232293481722200100) (lf 548869)) (node (lf 1026915284114751620) (lf 139650862661696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512067) (lf 8634103163766457532500) (lf 13490512067) (lf 13490512067)) (node (lf 130857387704518) (lf 134703462678598) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 7379382255801213173892) (lf 3408249) (lf 999907981276201030) (lf 7379382255801213173892)) (node (lf 6936768500368374268044) (lf 1053947873035026472) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302214727) (lf 137998104707084) (lf 5302214727) (lf 5302214727)) (node (lf 17114718439) (lf 101164197281800) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161191059) (lf 954873081225707592) (lf 14161191059) (lf 14161191059)) (node (lf 12953526425) (lf 918836583665713204) (lf 12953526425) (lf 12953526425)) (node (lf 1818834) (lf 1103472078994309146) (lf 1818834) (lf 1818834)) (node (lf 2056379) (lf 1071933684510818316) (lf 2056379) (lf 2056379))) (node (node (lf 2080595991) (lf 8634058094784834912280) (lf 2080595991) (lf 2080595991)) (node (lf 7121298999747529801888) (lf 8265042170506912530496) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 17114603743) (lf 138001058676774) (lf 17114603743) (lf 17114603743)) (node (lf 3162383) (lf 108857557303318) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597575) (lf 3342663) (lf 999889283538681892) (lf 1597575)) (node (lf 3288670247) (lf 119860995244116) (lf 3288670247) (lf 3288670247)) (node (lf 5973286921) (lf 9150639026026098540640) (lf 5973286921) (lf 5973286921)) (node (lf 1621361843262521384) (lf 7305541231908302716936) (lf 1621361843262521384) (lf 1621361843262521384))) (node (node (lf 112159850864772) (lf 3408255) (lf 1071964470836396100) (lf 112159850864772)) (node (lf 7449600047) (lf 1117004865827602472) (lf 7449600047) (lf 7449600047)) (node (lf 15101190349) (lf 1103489670241091596) (lf 15101190349) (lf 15101190349)) (node (lf 958563) (lf 666609712141336588) (lf 958563) (lf 958563))) (node (node (lf 116558232961156) (lf 1053968765702455398) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224227824150620029098) (lf 1144026463994478644) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12691900407449987383320) (lf 1130525562596212762) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1810621) (lf 7453223277486374420500) (lf 1810621) (lf 1810621))) (node (node (lf 53330676293657) (lf 15033172008) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235326147) (lf 8043699260418551283784) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457315872) (lf 138001058709546) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326231) (lf 7453277323980437848090) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9463472261) (lf 3440987) (lf 891803991590617126) (lf 9463472261)) (node (lf 129204361732267) (lf 139653010145376) (lf 129204361732267) (lf 129204361732267)) (node (lf 99740291233317385788735498) (lf 137997836271624) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234301610) (lf 828747002958528520) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1695889) (lf 14630838362) (lf 1695889) (lf 1695889)) (node (lf 35737416605713) (lf 1035953265466703912) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728595) (lf 1130493676355878932) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 76971719704588) (lf 2056419) (lf 2056419))) (node (node (lf 48929945329673) (lf 837753097467265048) (lf 48929945329673) (lf 48929945329673)) (node (lf 11732696719070832476190) (lf 1144050653250650164) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 9224371956933029675210) (lf 87968782680096) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249067233) (lf 909808494495481876) (lf 17249067233) (lf 17249067233))) (node (node (lf 1335331) (lf 12482723892) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 9371954905720602493000) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772459235) (lf 909823890007081008) (lf 15772459235) (lf 15772459235)) (node (lf 3326247) (lf 7231862355198526914592) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122439) (lf 3342697) (lf 909828291610361904) (lf 1122439)) (node (lf 59926403964941) (lf 1116987273641295912) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551710733) (lf 1130511267736879112) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941677) (lf 7453232278088559411208) (lf 1941677) (lf 1941677))) (node (node (lf 10805715085) (lf 126452897726504) (lf 10805715085) (lf 10805715085)) (node (lf 1466531) (lf 7822320301741961707564) (lf 1466531) (lf 1466531)) (node (lf 48933972254741) (lf 138000520839190) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147495) (lf 765688908372852748) (lf 8121147495) (lf 8121147495))) (node (node (lf 10404369013426501148682) (lf 8633941001194523066392) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 9371810785588751483038) (lf 8412670162993851039802) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15101305037) (lf 1103489671851704356) (lf 15101305037) (lf 15101305037)) (node (lf 3318163) (lf 909818389160312854) (lf 3318163) (lf 3318163))) (node (node (lf 8338730055520019054755) (lf 119859250413626) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182341) (lf 9150593979034708475980) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307497435301) (lf 1130511271360757822) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473717) (lf 891813892027105312) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286731) (lf 3547567) (lf 7231916400593078714404) (lf 286731)) (node (lf 88859811084653856798556166) (lf 123158724870216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503843527) (lf 9150639019429028773972) (lf 15503843527) (lf 15503843527)) (node (lf 1071983720075411622) (lf 1130534361642156102) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 106507) (lf 3539321) (lf 122058139484248) (lf 106507)) (node (lf 8707709974640019669132) (lf 954873077803057192) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731143) (lf 1130491476795719692) (lf 7449731143) (lf 7449731143)) (node (lf 17114718383) (lf 7305766411889671651336) (lf 17114718383) (lf 17114718383))) (node (node (lf 1220629) (lf 1117004866834595916) (lf 1220629) (lf 1220629)) (node (lf 136352328261784) (lf 918839882200645684) (lf 136352328261784) (lf 136352328261784)) (node (lf 53332287332425) (lf 1130500273828397082) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056429) (lf 81369766215700) (lf 2056429) (lf 2056429))) (node (node (lf 6375596055) (lf 9371972893730832941080) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933327044768) (lf 8486421113790339317824) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 17114587355) (lf 1103490771497566246) (lf 17114587355) (lf 17114587355)) (node (lf 3293455) (lf 122052099637270) (lf 3293455) (lf 3293455)))) (node (node (node (lf 873787397950718084) (lf 3457357) (lf 828759099599880230) (lf 873787397950718084)) (node (lf 2751766537) (lf 128657088397396) (lf 2751766537) (lf 2751766537)) (node (lf 13490495625) (lf 9150639028225121796196) (lf 13490495625) (lf 13490495625)) (node (lf 59930564976683) (lf 7305577260705321746440) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 139275) (lf 1053925882802143239) (lf 1071965570348023878) (lf 139275)) (node (lf 16040468655) (lf 1053958868151468072) (lf 16040468655) (lf 16040468655)) (node (lf 1843407) (lf 1130514566540247052) (lf 1843407) (lf 1843407)) (node (lf 974899) (lf 6124985642184786214924) (lf 974899) (lf 974899))) (node (node (lf 1252013892092182534) (lf 10200875032) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 9224227823600260169882) (lf 1008926169741606964) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232909905947) (lf 1130494776672829472) (lf 52232909905947) (lf 52232909905947)) (node (lf 69826438225983) (lf 7453232284685629177876) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 87046201075363972919787536) (lf 16643981352) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161633475) (lf 8412670170690432434248) (lf 14161633475) (lf 14161633475)) (node (lf 17248821471) (lf 1130512369530224682) (lf 17248821471) (lf 17248821471)) (node (lf 3277083) (lf 7453340374375221149722) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000375941) (lf 3277151) (lf 999890383050309670) (lf 10000375941)) (node (lf 129205167055019) (lf 139653278580836) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314784459) (lf 1103472077786349576) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742821) (lf 828750301493461000) (lf 7315742821) (lf 7315742821))) (node (node (lf 1433759) (lf 15436144742) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681342992) (lf 1117019159478976552) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698586323) (lf 134702523645972) (lf 14698586323) (lf 14698586323)) (node (lf 1859763) (lf 828750301761896460) (lf 1859763) (lf 1859763))) (node (node (lf 101715094446217) (lf 1008889885857480728) (lf 101715094446217) (lf 101715094446217)) (node (lf 140200686117051) (lf 9371810782835944980538) (lf 140200686117051) (lf 140200686117051)) (node (lf 9224371956382669815962) (lf 1103512761327796256) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018049) (lf 84668301131798) (lf 17249018049) (lf 17249018049))) (node (node (lf 2886000675) (lf 14227767348) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289283) (lf 9371972920119112007752) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 1130525564072607792) (lf 15504007363) (lf 15504007363)) (node (lf 3244331) (lf 8191093047033168429088) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13745036271621) (lf 3457387) (lf 855780692129726512) (lf 13745036271621)) (node (lf 103915728511147) (lf 126450682724392) (lf 103915728511147) (lf 103915728511147)) (node (lf 14832738507) (lf 1103492968507588616) (lf 14832738507) (lf 14832738507)) (node (lf 1957999) (lf 7305676339897124077576) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 139646432772107) (lf 11879456905) (lf 11879456905)) (node (lf 1387172460461703204) (lf 8633995055385167888428) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 102762974726246480931749908) (lf 138001460477974) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1693419988264583256) (lf 891813890684928012) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 120409073901723) (lf 8486403077401597247512) (lf 120409073901723) (lf 120409073901723)) (node (lf 175926223028256) (lf 9150566947541339553850) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690034767) (lf 1130514568150859812) (lf 53332690034767) (lf 53332690034767)) (node (lf 3383707) (lf 909823886718533654) (lf 3383707) (lf 3383707))) (node (node (lf 55528894275619) (lf 128655343566906) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412670170696942895236) (lf 8634112166567665778764) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074083391570215076) (lf 138001460691006) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391803) (lf 7453340377673756033056) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548899) (lf 3227973) (lf 8781442902787499622436) (lf 548899)) (node (lf 11745419427) (lf 136352864600136) (lf 11745419427) (lf 11745419427)) (node (lf 4899528773) (lf 9371972930014716657754) (lf 4899528773) (lf 4899528773)) (node (lf 8121016393) (lf 1130525565817438282) (lf 8121016393) (lf 8121016393))) (node (node (lf 9887652990688889487364) (lf 3391869) (lf 882809986475393086) (lf 9887652990688889487364)) (node (lf 3288719399) (lf 1035937872303685672) (lf 3288719399) (lf 3288719399)) (node (lf 1827023) (lf 1130494775330652172) (lf 1827023) (lf 1827023)) (node (lf 140203773485263) (lf 882780299661443080) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10182836929063844724740) (lf 1035947770123173978) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11585104751532957909034) (lf 1008916274136809524) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 48933972287513) (lf 1103489671180615706) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105581) (lf 693635712381304852) (lf 2105581) (lf 2105581))) (node (node (lf 14966595743) (lf 11543085096) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 8412670166292385923136) (lf 5033730115) (lf 5033730115)) (node (lf 9371954918371161129118) (lf 909818392448942118) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3227925) (lf 7453223280784909303834) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483101701) (lf 3473749) (lf 891813892429758502) (lf 2483101701)) (node (lf 25841543503907) (lf 125358956118106) (lf 25841543503907) (lf 25841543503907)) (node (lf 58829174317131) (lf 9372063010803357253738) (lf 58829174317131) (lf 58829174317131)) (node (lf 109412288167125515646877738) (lf 720650709317632008) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 647185) (lf 12482723847) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 1026940568519524392) (lf 12819226791) (lf 12819226791)) (node (lf 1843405) (lf 1103512759985618956) (lf 1843405) (lf 1843405)) (node (lf 811091) (lf 7010429357724455305228) (lf 811091) (lf 811091))) (node (node (lf 18143619768341) (lf 105563317338136) (lf 18143619768341) (lf 18143619768341)) (node (lf 105565801365676) (lf 1117015860944044084) (lf 105565801365676) (lf 105565801365676)) (node (lf 104576584825608357357961242) (lf 134702523744288) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14093884496544365527102) (lf 792714904183635988) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 123705863905425) (lf 109962706092076) (lf 123705863905425) (lf 123705863905425)) (node (lf 42336097181763) (lf 9371900862525073948744) (lf 42336097181763) (lf 42336097181763)) (node (lf 17248821409) (lf 138000118513706) (lf 17248821409) (lf 17248821409)) (node (lf 3244321) (lf 909811793030365210) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 101166478983210) (lf 13221666949)) (node (lf 1053944579064430763) (lf 139653681234026) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1053955576194228418) (lf 1103475376321282056) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 7315693613) (lf 6493992579054663139336) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187857) (lf 16644104312) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 1026915279751774252) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728707) (lf 134700107235348) (lf 1728707) (lf 1728707)) (node (lf 991349) (lf 6493992581253686394892) (lf 991349) (lf 991349))) (node (node (lf 101165808427156) (lf 7379472332187444281368) (lf 101165808427156) (lf 101165808427156)) (node (lf 140200686117039) (lf 8633977048683239768122) (lf 140200686117039) (lf 140200686117039)) (node (lf 6241869901) (lf 1103475378200330276) (lf 6241869901) (lf 6241869901)) (node (lf 3187075) (lf 891800691847462934) (lf 3187075) (lf 3187075))) (node (node (lf 11476967587) (lf 15435874356) (lf 11476967587) (lf 11476967587)) (node (lf 125907840344261) (lf 9372062992111659581512) (lf 125907840344261) (lf 125907840344261)) (node (lf 8634112179769926238370) (lf 138001998348358) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3178801) (lf 7453232291282698944544) (lf 3178801) (lf 3178801)))) (node (node (node (lf 79791760533807327459983364) (lf 3309935) (lf 909823887658270768) (lf 79791760533807327459983364)) (node (lf 103915460059277) (lf 981886979388424232) (lf 103915460059277) (lf 103915460059277)) (node (lf 14832738501) (lf 137997836812296) (lf 14832738501) (lf 14832738501)) (node (lf 69826438291535) (lf 7305703361494888349704) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1450129) (lf 136348502523956) (lf 1450129) (lf 1450129)) (node (lf 12819308723) (lf 8486484153190006341676) (lf 12819308723) (lf 12819308723)) (node (lf 121510330671253) (lf 138002265882646) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056315) (lf 7453340366678639755276) (lf 2056315) (lf 2056315))) (node (node (lf 119859250970779) (lf 7822338305145354944536) (lf 119859250970779) (lf 119859250970779)) (node (lf 106115691389089) (lf 8634103149472806371386) (lf 106115691389089) (lf 106115691389089)) (node (lf 69825364451359) (lf 1103512761596231716) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260681) (lf 111063023042582) (lf 3260681) (lf 3260681))) (node (node (lf 55528894341157) (lf 112163071557696) (lf 55528894341157) (lf 55528894341157)) (node (lf 56629748359235) (lf 8412697198885266473044) (lf 56629748359235) (lf 56629748359235)) (node (lf 7449927719) (lf 1130512371275055172) (lf 7449927719) (lf 7449927719)) (node (lf 3162431) (lf 882793493800976416) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 8191210142822503530532) (lf 1335429)) (node (lf 26940786663461) (lf 123158993305676) (lf 26940786663461) (lf 26940786663461)) (node (lf 4899528713) (lf 9372063002007264231514) (lf 4899528713) (lf 4899528713)) (node (lf 8120999977) (lf 138004682096728) (lf 8120999977) (lf 8120999977))) (node (node (lf 9887797121270128132100) (lf 3506557) (lf 999903577189843006) (lf 9887797121270128132100)) (node (lf 4228243499) (lf 954875276826345512) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 134702523580428) (lf 16040714443) (lf 16040714443)) (node (lf 1958065) (lf 8191264170624869285896) (lf 1958065) (lf 1958065))) (node (node (lf 83572884127876) (lf 1035951068658057312) (lf 83572884127876) (lf 83572884127876)) (node (lf 103916399648923) (lf 1144024264971190324) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526963769369) (lf 909811795379175450) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007261) (lf 7453205263087864905748) (lf 2007261) (lf 2007261))) (node (node (lf 999903581619609754) (lf 13422362664) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 97322144410151951708749891) (lf 9150593972437638709312) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 53332555800609) (lf 1130525563401519142) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211543) (lf 747682206444732442) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630618117) (lf 3277145) (lf 1071957877524906022) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 139652607492186) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979607107) (lf 138000521404464) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407411765419) (lf 891787497707847688) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81605370723245044590002182) (lf 13422878792) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 1026943867054456872) (lf 1450033) (lf 1450033)) (node (lf 15101141137) (lf 1103466581033435156) (lf 15101141137) (lf 15101141137)) (node (lf 2056437) (lf 666609716570521612) (lf 2056437) (lf 2056437))) (node (node (lf 48930482233367) (lf 126454038577176) (lf 48930482233367) (lf 48930482233367)) (node (lf 69823216705583) (lf 1117018059967332404) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610245066955) (lf 1130511269347491872) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153061709118423230) (lf 882786896731209748) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1008911880453079192) (lf 123156845821996) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 55530505183301) (lf 8412724213885960978504) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181475939) (lf 1130507971886301232) (lf 7181475939) (lf 7181475939)) (node (lf 3211559) (lf 1071941381092212762) (lf 3211559) (lf 3211559)))) (node (node (node (lf 73735) (lf 3457381) (lf 909820589123387434) (lf 73735)) (node (lf 26941055131685) (lf 900814488306286632) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 138001058430984) (lf 1679437) (lf 1679437)) (node (lf 15906726093) (lf 8781388844198808289288) (lf 15906726093) (lf 15906726093))) (node (node (lf 2214731785) (lf 102263641554984) (lf 2214731785) (lf 2214731785)) (node (lf 864788446912544912) (lf 8043618180232095678508) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 134701180551190) (lf 1744981) (lf 1744981)) (node (lf 2040053) (lf 828753600296828940) (lf 2040053) (lf 2040053))) (node (node (lf 50031738740763) (lf 7527109335172172431384) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325179) (lf 8265060181606887161914) (lf 17114325179) (lf 17114325179)) (node (lf 15101305051) (lf 134702523777060) (lf 15101305051) (lf 15101305051)) (node (lf 3252619) (lf 909817289648668694) (lf 3252619) (lf 3252619))) (node (node (lf 12013854883) (lf 105565599039546) (lf 12013854883) (lf 12013854883)) (node (lf 125907571875973) (lf 9371900864724097204300) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693605) (lf 12349038680) (lf 7315693605) (lf 7315693605)) (node (lf 3309873) (lf 828759099197227040) (lf 3309873) (lf 3309873)))) (node (node (node (lf 84122371432581) (lf 3391859) (lf 909834889216999492) (lf 84122371432581)) (node (lf 103915728511117) (lf 1053944574500093992) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906480269) (lf 1130534357481406472) (lf 15906480269) (lf 15906480269)) (node (lf 16040943847) (lf 855785093397463048) (lf 16040943847) (lf 16040943847))) (node (node (lf 1812127763) (lf 1053944574500093959) (lf 1812127763) (lf 1812127763)) (node (lf 12752191666) (lf 9150611975841031946284) (lf 12752191666) (lf 12752191666)) (node (lf 9003002017000365523092) (lf 138003608223766) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007675) (lf 8781532961585907662860) (lf 1007675) (lf 1007675))) (node (node (lf 2214846491) (lf 8043735262827291246616) (lf 2214846491) (lf 2214846491)) (node (lf 106115557105825) (lf 9150639005135377612858) (lf 106115557105825) (lf 106115557105825)) (node (lf 12913288357382577569822) (lf 1130500274633703462) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3195149) (lf 999903577189629974) (lf 3195149) (lf 3195149))) (node (node (lf 94569074278532) (lf 125357211287616) (lf 94569074278532) (lf 94569074278532)) (node (lf 98531217785703672605851654) (lf 8634085149367948017748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 1130525565414785092) (lf 131407143526599) (lf 131407143526599)) (node (lf 3309887) (lf 891800693055733792) (lf 3309887) (lf 3309887)))))))
set_option maxRecDepth 524288 in
private def p40823 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x340c6948d5122be018407180bf0f161d7c3e091411b4645ac1128c7f010a04d48d1514da2f61ef23eec23b137a09ec6e8916918fe1f7411291411b451f768c2813522de34a48b48c7f00be1f743ab879d1a0645348dec18702551f768c28135047626f413d8dd122d231fc070805f0fba354413a8dbb052a097438387010d961dc43eb8075059600d41b48cd906ce05348c8c2b7060146163ee8d5105ae06ec3ee9184a2d31f746a8823b00a243946f247dd847626f413d8dd10e0a1c048b680e30fba032c06982b71b46018c8c88c7f237a04d46818e1f229a04ac3ce87570f6606b42cc859d22d146463ee82b71b4608ec4de827b1ba2089413a8dbb039e0a548c88d02a37b08ec02882d7010946ee1659101041946d644887bc8fbb068411d89bd04f6374413a8dbb00a20b5c389870d0e0e1c041b38391060e1f7463f918380ce021211dccb9137a46cc8d48d5101b6023c389870f236a36ec1479183033a06647108d031a5208ec09a813d026e46ea11dc0ff00c2457c8b687030e02468c05f812b0f3a1e7c3ab875b0f661eac0d6816502c615c411d8a56a30726f48d982ad0e0e1c048c151bb99b231fc02a910ca307460c1b351b991261eaa8daccb9137a46cc8d48d5101b645b4156808f04ba1c1c38287030e0209b412d8d79005200b401e91971a52025c3be87570f5246d41b380d1033a11747108d031c3646de07f853102c946d64de918323671c4c38787070e060a3414882b3235d0b5e4de87130e1e1c1c3818701018603141b382d701d60a348d8c291235f075c12d51ad912220728d5c8930f1146a60ca87070e020ab48d3c37906cd26f64de8de4a34b1ecc0d651a381fe01848ce51598e261c34383870122b146563658069060126f63838701232a46344de8dd106ea0d9c8ccc0c305bd46363838701032a0ddc1b349bda30236ec4de825f1af2098465c8051052a1c1c3828d5122da466463f80a5018605dc17d8d291a06368c07f81cf23191f7602f80e322da0a5404987dd033a06647108d031a52457c09e91a181fe467e05f919d8f16466e3af87a102591f7614a87070e020d9c17d83691a06368c09e87dca333014407280a4a32f06648a25195937a46046dd80c5055a374412f82611af232e48c9c05101491f7611280e322da06ac3dc87630fba0b428c8c063041a1ef43ab877101c245b48c6813d000601d28c7c14f01094636031813d044a04ac106918b8f4621d43e15189825601d48c3c79d22f722443b8514391261e524dec9bd1bca0dd46e88997228608046bc821f05f6368a4dec9bd0e0e1c041b3899722860adc1568da31ba2087c1008d78937b1c1438186c9033a066471089bd22f546166a883771bc9460e1ba8de4a3031c1c3818208a2ff11c422c514d81f203fc8a6517d8ece1f128bdce1b22f3441c286517782a245d60238084a2e7229c44c886aa2e31f1405f87670f1d082615982568403080400f8208a2df1c1c3828176a2db0604681516b839e08328b4c5971c41459e1659165817e1f5c8b1c8910f0d26f669487050a6226f28b0c04f0149457e3828703091a12248aece0f220e386a8adc2ad0d49022e033808aa2b30314077915787220d9a8aac70f0d8e1afc025804d0bdd454e2b885a0a2a3008401681fea29f013486a514da28a34a28a5c7332293228c3b78895912a1c2a8a3c0ed01094516383870502f5450e8a0870f0d921b1c35f85e90c12435c284514185f6379289fc0d106cd1cf63a286870e7944f618382e705fd44b637183d50ad213e23b6d12d0fd907860ef81e10da51bbe27588390dde1db444651318dca1f923f1c8990fc51d3e15f836c8b4b1c2c2d29131112d1bce36f874f06121bca89dc6df0e961bc289cd0ed005d44de3b78804a26b069c1b751338b4220cc898c89910a91f9637c87348ed71f941b7876b101144be451912d914a1f82895c2f121df1c2c87787e4a2531b5c3774835911620d2893c7010e79210e4528842a24b1c941c651238dbe1bc2890c88b0fc90b5616e82d501a9447e014802b0bad44760f282b504a9446e1598252a2330ac412a51178b4222244458856a22b1b842f4872309f1444e00e802b07d544460ec81d721f9443e0eb827304a54436033910b81de0212884c105023d436e1d490daa20f126c1d4845ca20b047c0148204a2070b34880c7bd21ff22443eb432d8e0e0ccc19650fd8e0e0cb23fbc8910fed43ee19a8728a1f3019c076814b010d43de41190f590ea1e8a879c0cd005d43c6385885d21df222c44d50ed83b2076c36950eb893a1172874c4a501a9439e3668506a1cb03b403381510109438e06081c5819207020dfc1c5018606fa870c6df0de5437e38087030e0e2e0286ec06701de022286dc49b08a916de2db85b50e5116be2d785ab0e514366639853118f516b60cb81bb037a1d542d68728a19b0e8c86650d7892a01ac21483a10821435603380f1085e0222869c1970b62125c2cb50d180ce12542168410a19f019c078842f010d433623690cb89261152864c70b06da225c44c8806a18f155c37e843b0ca2431629a870b1086430e4528894a1830ad412b47d583ba094a135c26b0e161f5443d889ca17f159c39444bf8dfa155c21d8538895712ac25f80d4a17b221485dc8a5114542e6085817489a71344269802ea16f1b5c37786af05dd) (ReplayFast.packedGroup 6 0x48c4626822524aa3514883860f1a82123c2fd88e9159a495c699916d22c94956031829b012a122c05f878b0ebe1f0492a8d3324af0acc383870304b6071c8bd525580c60a6c8b55253832a46341bb80c5037549460e785fb0429493e44187c0a49b03fc8f4524b843e08946284d5984d209846ac5245a48a0654924c37701da06ea922c067248a491e0788084a48b011c02591b3191e34b4134821f132d490e4418774a483018c14d87030e021e1c3de80bf0916123c9158225240e19cc33b8ad0a4571c143818c73220e31aa900c063044a48aa8bbcaf9240245dc382870119c649040c0818f1a5e434c6cf52018e0e1c0c04880931a1635f40cc9200a2ef035c07180e11a5e31540339176a4832be467192351bca48f414d91e8a47f0184096523d8e0a1c0c245848f247736648838d90a3d301848f4517781c2037462a9177192d48d607c80ff246948e6177876d063148de45287eca46b465c68552338e0a1c0c883845908e232aa918c0e301c23132917c181030e34128abc7cd22ae0b32916c25f192543e602490f8a45700d403a52298d96463418051eda3da026a3bfc8930efd45968b282cca1871c143818d0b1a4217ec8838d1a90fb1af438590c310f945268a48734a44f1b5c8a491308edf1dbc45187e4a44b062c911c0bf0f161d7c3e082128eb7025403187890f161d6c3af87ab0f82083c0098164a443024c03181cf240e08fc3df921f91261f3290ec063240d486e6cc8c73240e0384881521982fe02fc04c92178f0e22443be517f892645fa90ac48b091e38123b4c827017e1da43c847678f7a1f143ab87670ee220948e552138f1602fa908c0bf0f0e1e2c3ab875f0ee220848e5d1cb00f1483e4418820a41b1f144288824a41747841665209838e096a903c1cf041d45fe382870322fd48163658300a4070e642025201a28a0acc8ffc02904b547e638287030916123c8f8cdc9220e3702650d1071c152be657c91b323020bec6508da6a3a31c14380849121a636e2668c0f901fe465c6864ca19bca0bec15b80690e261c343838701012636f4650839106ce030c0be819d033233ac69c91d123e204d409b808500923342650cdbd1bca2be417d82b7032a47e465051fd80ea47ee001812aa3f333ac03491f9030e03fc03080dd0542024c07a80d5090a47a28fcd16f1a2547de04b82cb23db1dfc8abc8930fb136f617d8dbca283124c06a4af985f62be415b8de522ae47b40be819d033206548a051f5a3ea02fa8f9c8830f4145068a091671b7a47cc0288069010a04d48e8c29b19d634e4689806101fe038c09591d123eb1e84441878aa3e7459c67591f198be018414d80e11a72344c8e8813d01fe46728f7c23118bd47b615b915715f2075403480d5043a47ae36384950c0d47a605f878b23cf1d7c3d08132a3cb02fc3c791e3859e47863b387dea3bf4774693818f19b547760c3818b19fd472e00383fea38718c467b51678122024c68650f383aa358602881fe95f30adc8a080691bca1c4c38787070e021b2c364828923962be41b3836905f6455c06a916f238645840868d611b4e33ac6de8d130542061c04884850d921b1c030916701c2317c0238493092a02a4879847b07654766686818719c935866de8d6104be369a8e3d18702554716448879ca3870bec8e3804723892be6389870f056e45041448de5018605f40ce8199032a473404982a123b22be417d91c323b7011c05251d980d235746708d091a5a35d4071849123ae04d409b813d198e3144027808495f3379415b9141239a0a840498195033206740be80c30e261c3c14487050e062be469a8d0f19ce373c24891d318b6011c05484711b9218c42988abaa3af01848d051d5826a02128e9c061006e037c09e91cf80ea458e05f91630ee12be66f282b7228247340e58195033206740be80d10e261c3c144825f05f6473c38287030162038c57c917f1a89473e1508093239e1f5c3ab878723a333ac6f18061092202fa8e7c2a10599473617d8da6a397007c8e351c990ea1eba57cc2a101261c14381848b0c622be411f87cd0eb61e2405f80e31a0a14c46a651c78e261c3c15b914105120bec8ab80a4a38b35848e1cdbd0456317a8abc7130e1a1c1c38080c301ce455a8b6c7070e0208e4541867114f94506383870303ba096a6f2d141047526f621483ec8fbb17cc202476386d206aa11dc7dd1af2368c11187dd1af2368c0e48063137a0974389870f0e0e1c0411d80b3017205f48b68d512352374414482b306ce0b5e1b491ba84771f746bc8da30392018c11d82d7137a1c1c3808de51ba20ab41388dbb01260a743b191c306ce0dd410687c1110646543c580d5090a02fa8e1c9bd047609c46dd829d0126018c0ce8e2122be470605f878b237f1d7c3e0916a8ec7368c4de823b1bca37441388dbb053a1f748d48d511af2072416b80df18fe011c8df81991a0634a407f806700c608343e180850ec604d43d1812aa37f0ab438387010d96468e1b3918586ea0c026f2c7dd1af2368c0e489bd0e261c3c3838703057e0a24159825b0052465c6948091230a45ec0718d51231a37928c2c70705661c0c12d802505ae12148af80d5033a38828bdc29700c602fc8b4c78b0ebe1f0410647dd84760b5c4de827504f601446dd8dd101260a543ee80c902fa06740cc81951c42)) (q (ReplayFast.packedGroup 6 0x3e40bc498d8e061c044ca8d3b1a9a1cbc94a8d50931345bc19f4987914e1fbe44c87ee92cf017c06f8181035604ac4b0d1f30f6d257643a87d09283050c66e4735867e4a143818cc31282259c39a836d045626344ae47358e0a1c0c4c3870712c21c044ca87110dee1c34403880d1132203c3f788a906321abc39a856d0ae216e44c44cc39982050c09e92711979330666e81390f9749c4661433fa50a1c4c38687cb1a1e4a448a38d05067e31241128d131a160bec68a838d19b604f44a0433fa5220cfc92f8cc0a28f4a4419f8cc1254a31240338049228d4a963e58d0f04624a12948d285067e33043e58d0f252208c46245291829e344a3e5c33f19821b243e58067009203bc044922f885a14223e5cc490f9649f43e5833f19824a143658305045e342402a81d505b207fa4a0c7010e061c1c4a047cb9a4a109c3e551378fa621443c2510b9a122cf6074827b05bd1f2e02f833f19824a1435f870d045e08a43788d131a12342c02a81d505f60c3c0ff8cdb1a2a04d40a6825d04f609b49178d05191634348b380df00660a7c03b877111221e743e5812b002608fa19fd285021e0cfc09a8d13060e2cf40a88cdb1892349403080352216345493f818d1ab21e7444887710462343c07982ab05be109c03b80d9191609ec1178d08a2170bec8d492a4967b2cf4689833f060e1bdc38087030e0e27645018a5713de0b8c19d9136967b341419f8d13060e4a1437b87030e0e276450189ef06d6486c68a821f05f6342a589c25d059d264e3818a54916303a413d9192915f46a4687433f915e342419f87010e061c1c4588c4900ce012c04280c50186280c52b89ef06ce0cec68a499191122022458c8b10e064a9c4ae498d8dee1c043818707132a25844b3833b243522be45888ae928326544b0833b12cd22c608787110d7e1c0c36484fb128122be19f92850e021c0c3838b0d168a2c4c689833b1a2a0bec1118d0a867f4a143818d1306120cfc4ae8b43115e2cf219fc99118924a1419f88af1a1207d4458822d1a1d22c6033870301de02148aa8a4a915f26446248d13021e4a444c9433f9322312468986f70e061c1c4b0833f1a1622bc684921b0672264a457c067250a1c0c0fa821f131a343c8aa910a867f1c0c458870712c222bc380899513223124689810f250a0bec66d8d15031a356419f87a310ea1f444c98d0903d607c411f8d0d25470774158825a93271c4c38692a321ca44341c649919a260c249428703254e264c30c8231045e08a44c88d0f1a12342c10c82d9254607fa953c13919b54a9668582251a1d4a8e08787110d7e1c0c364805909fe27644a0c941022628ba950c4191a314a7e3e98019253b21443b2529b8e16221c44c8896a5331b242865297803a05e26a5cd4b19ba05246234d4b828204fc6264cfb99f6352c09e8c76a52b1c4c386869f07194a4e204850c8ddf1b5c26485190aaa1bba8bbd1771afd211644c8844967b1afc363870f0e06187c2f58b3ca52333041bb8d05026e336a947c6c90a0d4a362b68506a51704ac944d1f30f9d22264458888a50f1e3c05f52858e0626b2419c89910654a0e36e82e305e14a0612d8da8a1ff1f2c87f82caa4ff1b2c182527d86ea344a89bc3190fdb0db489b87eca4f7090c8df87cea4f30b8c17752779bd6122c6f95275884a00e403c5273832645ba938c7050e0e49be0818178a4db039c8b0526b88f602a2451c8a5114644c23cac79511261dca498c931132d498e68686311a4124c615f926315f224c41138d86a2b3030c0769158a4c724c436592630601436686c8c48a4d3057c2bb8d26a4c71c1c15d870124c60d9c498870324d2126434c52698e1a1c4c15f83910d921814933c50d24cb1c1438090d2a4c70aec49887010e061b24068819d0d324974902526189320352924c295052e35f2922c4a50b2d33460308db919a2063c09949c580c231646d7813d083e01f2498c2bf249245dc15d89c5231a491417d8ce31a5e497c62a813d1261497e0249246a4771234244923aa48b0aec8c682fb24894976302850ca48b338c69792451991496e07291daa4b3040c8cb49c5857e49248bb833906162712929c1d503fd271633786f70e021c1c4cb89b3138a26d44e186dd05c61b941168733225e0bba925c0c322c1490638087072481486e36e921aa493089c4cb524780ce491a922c137126149061838366a4730544924522d82a2451a90dc2e3247146ae9178cdb02fe33728bdc60f220e486a6acc12b01fe03ec6604955847e254e05f91ab0f9922b644887ca8ebf35649168c9a8eaf49146f291770eae1d7c245848f24551d7e6f29177248a1d5c071875f18b2024c11391c08ebf1c1c38182b304ae096c8d982750052071c925919722f60244624475781c61c1c38182250eae0acc12b825b23660094014802d232e1d7c92b8091115a04f466d475f8e0a1c0c242848b0922117470b80eb033a03523abc22501c6018c381870124a61d7c242848b091e495492087570ee2496467b813d12aa19d44a952598e0a1c0c883923319ea00cc09e8074a4ab1c143818db3220e36ba929c093115a04f4672475f844a038c031829b0e061c0405f87870f161d5c3af87710f824704672813d00ea25544a980050ce2083a8e0c06305364702922d17700c6379414d8af90e0a1c0c363924524a6) (q (ReplayFast.packedGroup 6 0xb7c64b910b84ba330e01980968ce71b2c91d8d9f033a0c12108c13d01be1f2c0be89950ce6343c1088d09252e343414e898d84524622108c13d01be1f2c0be80d1019e017c3808703044207248c491fd054a214469487c5042119ce0be8995131a04f406f805f012233043ce87a3112221d43b8878d0f8619cc64e8cc30066088403a4995827a037c1128297231119ce02f813d02fa33043d188750f861e74448877101be034406787010e0619cc114918900ea0a940028037132a084610885f30d3126566dd92971af119ce02f813d02fa33043d188750fa21f0c3c6809101be034406180cf0e021c0c0e7829d017e08542f982df0d32097411f823d257e19cc189819d1be5263609e817d00be2634660879d0f46224443a87710f8608a44ca4cc382fa034406787010e0635740e7829d017e08548fc85f315cb1a646e84995827a037c0be80d1019e017c3808703231201d414b829d054a001401b8d5d04224abc2f986991b75263609e80df0f9605f4067898d23120a5c14e8d0f255e34324c6c7cb019e0894110910b1a1d1f2e06787050e061c1c0cd92d10f9626546cf47cb8326066c0cc80d1019e1c4c38287010e1a1c3c3818b4524e626343e58489092212348af92550d3218146a08de91c0a1a7c22c923322fe11b41c6828d1b8212cc6fb836b04c21094572498d8e0a1c0c3648093012a25068bc8db28f972d140c9819b033205f402f87cb1b5234cc06f898d128202fa4c6cb4501a2033c38087030d920a9c4c68dba92834b140c98b45198634ca3e5d2c503264b544a0813d0f954b5696a92c5033205f406880cf0192017c38287030e0e05e4014802b01f2117409587a310ea1e3441180bf053e0a8410e8deb1be617cc30292031bd14b560c9806d01be48c406c92d51a694b8614f82951b7d4b560ae87350326037c647917f25c23512939cb45258a064c0cd819902fa017c6f88d4d1b72037c049829f24e602fc661c78b11061e8466152738336034438287030e0e49c496a8e16a4e3034406787010e06121c2458e0b1c4233263028698932b33244ca8d7c99934b44664923b258a064c697813d03323624939815d0e6a05f402f8093053e02fc3c3878b1122220c3b8882125ca36643188da300ea08c434f8d7e999300d49388cc8a5cf017c01c842500ed4b96968923b01a2017c3828703220e11746c8839307460ff420c8d8ca4771c14381923aa5c70a9c6dd52e18c624b3a96fcb450e1a1c3c35286051b5e37046a08de9053e038496ec36b05a14b6e20c83fea58b066c67f92c1033233bc9688ce3168a339414f819319ba037c0be805f012602fc3c7885110ee1e2c44188210f0e22443b8815d0e6a034406780c90e0a1c0c96291cb1a0618c467b845d005a4b5c96cc5f30439472e06880cf00be1c0438186990c0a17cc67a841f23954b16962823119cd4b160cd8cff2582066467792d119c62d14672829f0326337406f817d00be024c05f878f10a221dc06780c9045e33840ea821d0be64b1496bc72f0cf94b5622e802b02f1482606787030e0e45ac10692091a65462602f91fd10a21f141068013000a46228fec05f0ef21e948fe52d38922457a968c1990d96082c18252cf8d3e3542966cd45220e3502965c05f027a04c2964c8750ff9330e0be805f0e0a1c1c09e8cc2a58f02fc3c388910fae0b42962c69f1a054b0e9578c86a5831c143818489091a33dc8838cf4932b265412d52bf853a073c04987010e061e343e180bf042a17cc339869922be388295ec0ff030e024c18992bb82c6330495cd1f30f594ade42887d29abb1c0c3838d5d235e369295ad2b51a514a5e0eb9296a56b0c4c6dd52b388ba372240bc883102d4ac60eb828c904f200c41352af8e061c1c1388256a42f485c05f52ad80a209d4955c1d703fd4aa63c480bea4e7037c9398d2e9ab31c143838d591987330c09552a79b4a0c4c6df52a593220dc294bc7030e0e09b412c49418272250294ac2fb071933ee6a58cfaa52303fc942c13d12cd49be34f8608a4bb0c4c0b1519780be036404b8077228f490c3c04cc181fe04aa5c5c31304792d5e38087071687066458dc2ad06cd26560148178931345bc496c19b251d1fb6049823c8e6b1b2c19f8735060a06644c44735a50a24b419f8cc1232e49cc5a1806d0e6a26541839147040a1afc38786c70bd21bdc381870700d2188c0aa8103005e0f345ab8b8b0fda2c6a8f5c10f02a9331e34491ea99830cfc9398cc1067e3384942805f0e6a2d0c696813501be06049388cc7006a03ec095879d11221dc43118076a32f1b2c01481d5232e0c128a3c7050e0e4a5a496c33f24e624b2660c22f250930ce19d836c98630aa412d4b43867e01b43818735186226541858b42986324b439a833f00da26541858307250a1bdc381870717422dfc3f6c33b0fd92d163818707254524b6942833f00da1cd44ca87010e061c1c5c08b45061630dc3658cc1060a24b435f86c70e1e188c30c861f17aa30cc61882190bd617a402c83cd005e040c0aa47ed85c6486c18c822b0fd9330637b833905f6066490d9241045608841568d7e932b1b2c0a9925905fd1cd619f87050e0e1cd46608143027a49bc65e498da4ba1a6239ac33f1312066c0cc873506d21c043818995131a451c6778cff0e5e4a5468151478e0e0cfc38289671987) (ReplayFast.packedGroup 6 0x5f4068805f0e0a1c0c8cd89411a52354495a81971a06388407f915f017e1e243c5889311061eac41081690a62386c883845d1c1e0e4c1d183fd0832380a4a0c05f0f9608441678af9168a4bb48cd916702fa03443828703187225043188ca1017e1e2c441882125aa4854690910708ba346c1c983a325420ff296acca101a2017c38287030e5e19c492681971a8a441c22e8d4107260e8c1ff84191a7d4936068805f0e0a1c0c70b910708ba382c1c983a325a93286382870322021244650521586261f2c1088b4522ce05f402f91d1817e1e3443a87fd068d472e07f81629283459c0be87050e061b246998d0d23a2065c05f8db90f1a21d4427857f128130e68b3817d067e30e469991d121bf49346724c3982fa030c38287030626437c396872f1872472c3e688930f1202fc8808ca1891e065c65051efa20e385a8e5c7030e0e09041628a7e98731c14381870716da1bdc245852d0a6602fc3c488930f9a20ac1218241002e074c0e8825d04c2098c221887d08be02ac61c519b968a459c670d2091a2a37c467780ff02fa4b948f449c581fe466a167c70d0e1e0b3c35249b7827a33023bad2151c1e121c70d42cf936e06843e58211168a459c0be80d1019e017c38087030d321814167825d138a0a5412f826119c21dd40ce91ef196a472c8bf87711c2e224493891e58f0e02fa670cce104211dd611882cf138a098412e821101a2033c38087030d3218148e582cf138a098414a821101a2033c38087030d3206843e58b4522ce05f402f87710eea224444187870fb602fc96f92dd090e3294879d17f1bd5338609e8c8721e633828e5c0c300be01f49738075083e37dc018926b1955271610880d1019e1c0438186990c0a26dc5a2806d1b72067411892ed1b52339496e92c513890b3e387821101a2033c38087030d3218144db87cb168a459c0be805f0e264bbc146917f059e36e46d78db3033a08c424392ed22c90b3e38782110e262d14977828d22fe034406787010e061a6430289b703421f2c8b3817d00be0a54978819d23960b3c1b58d1b1a42121c8f252f18422034406787010e061a6430287cb168a459c0be805f23de382c70b848722c90b3e14a870d0e1e08443898b4525de0a348bf80d1019e1c0438186990c0a06843e5916702fa017c3828707071a472c1b5831323ca0b3c5a48b4b0fb61f6421e8883112638143ba87cd0462107c11e800500f14bbe10881a1168a1c4c3868931071a4bb48e5836b046229728e5c21101a2033c38087030d32181402f8de90462107c67782cd027a1f7c03e88510ef12b6e1b5831315b526de1088b4501a2033c38987050e021c3c38191cb09221224246915f24aa1a643028e0508b245fc866923309660a346fb8261084a26da8e5c70d0e1e1a942b681a10f96472c0cf52eda5c20a646d451cb84220bec108856d034247bc5a291cb052a369a8e5c7cb04222d148b3817d00be02fc3c3878b1122220c3b888210f42472c09e8cc11a2547be10887cb00da47bc17d819ea5d7459c68681cf22e14ba6070869f1a694b963828703091212346f591071bd1362697282a5054e3622972cda3054637ca96dd17f197132866508e16a5ab4b6c6ff52cf84ba0b322bfc72f0a6215fa966c03901314b0e3978313068d4b063188b6c997b0c4c318853116d9084696682110f9605f4067805f0e061c1c66d8ce319fe024494092c1197a339412d81d719c208849678d03054a17dc8b880e101b24b0c67352cf84221f2c66d92cd19fe03443818707019e32f4672825b19c6075c670822125824a04048817d00be1c0434c85f325aa45c414b92cea2e345c41074cbd84224b3467f92c119c64a043e58cdb012205f406880cf00be1c04381829d197a340c34c85f30452083c3e288510f1e02fc96ac0e1259f1a7c6734cbd8422338c14e92cd19fe4b043e58cdb012205f4067805f0e0a1c043818cbd19ee14c43188c1d0e5e33bc9148cdd01be02fc3c488930f5620ac223801502c932f694087cb19b602440be80d100be1c14381910708b2117467a845f005600841c983a30bf633cc01c841907fe207440f88211122224c44188130eb21e2c1e28019017e137c07e80df197a3374675814d02414b360ce927ea503033c3818707038e073c12d8ce4a2031c14381848b091e4b32161d10105a1084610887cb019e34bc1618d1524523412904c197033a34ea161c2c3045234bc161920925014a4644c887f0d794a0694080ff02fa017c9489235a46a0832948c297054a36fc34f8df2a4130b0c10880cf2452482414b82a5259e34d2904c05f01fe05f490492358f8a21443d281329a5f1b2c19c830492cf349c0cb8d048587084406786cb1a5e48a418242118586259c1089235250908463e5817d132a4a446878d1306ea08424c6c05f044200dc03a4967858604f43e5898d12ce34524c6c17d25aa04f406f82a313194b563e582c3027a342c4b3c0ff12cd4b461898342a58b490c3ed52bf81fe024495d5281819e1c0c38381c7039e4a02939c47b014d19ce8cd87ac85870da409e80df0f9605f402f82111a160244660879d0f46224443a877d0ee21e3433980bf0586355401b822f00e945e604b8c968587037c061805f058601d40188033192e22c40528d7f04ea4922161c7cb1a1602441b480df0186033c1618d7f1162)))) (q (q (ReplayFast.packedGroup 6 0x74c2bf87cb033e45746f282a103a230fc8b3817d0e0a1c0c2989209220e35148f78cf6a413074c3e58211168a459c0be8d4119ea47be09e91d6a2bb08443e5819f05f6074c06880cf15ba375a61fc7050e061a7c9698e0b24e247ba4b3c7050e0645723b4c7050e0637a46f891070a6237aa2bfd2550a6236e20e9c7cb04222d148b3817d00be21f44b381d31a52343496a82a1017d074e2bf887d04222d1438287030e0e1da40e98c3f16da33240ce8da91be64b8c3188dea987f1da40e9857f02fa017c61f819d241225046774c3f8ed2259c43e87cb04222d148b3817d00be067c6f28c3f017e0a8497892ef81fe339261fc769187d074e2bf896710fa1f2c1088b4522ce05f402f92ef03a602fc97a8cc883a715fc3e58211168a459c0be878911261eac0b280ff03a633ba977c57f12ce21f43e58211168a459c0be805f02c24bbc05f92f125eb0674979cda9054237ca978c211168a1f2c0be80d100be1c14381819f1bca0a846998ce51b7214c495f8db30f46117443a83930746208c1fe84191b594bbe2bf817d0f16220c3d08c3f033a4824679d2bf19dd30fe3c588830f4208443e5817d00be067c17d8d39136e259c10880d1019e0324382870319fe14c467b845d187e0e8c67952e38f9608445a2916712ce05f402f857f10fa37cc6d482a1017e034406780c90e0a1c0c22e8c3f0746379a675d2bf19d54b663978346a5ab259c43e82110f96034406780c90e0a1c0c959845d187e0e8c68c52cd88be116295fc05f027a04b2572c0d101861c143818459014e32bc2988cb48aff1f2c1088b4522ce259c0be805f10fa338405f878d10ea213c3c588830f422b9495992bf1b7636cc2bf919aa57f21f457292b30f9608445a2916712ce05f402f8ce1017e1e2444987cd06264b3411e825d257d4b3643e821107ea033c06481c70d8e181c10e52bf90fa2b9495983130f9608445a2916712ce05f402f8ce1017e1e3443a87fd03a2030c06782df06d20d0a95ad1cb19fd4ace1088b450f964a8639a924da4c634a290ac631088d48460619272a33708445a28d330f9634340be805f136e33928afc7050e021cbc2988a3e8aff05f40cb857f1b71338614f92e295cb259c43e87cb04222d148b3817d01a2033c064805f0e0a1c0c219845908ba11b48bf845f15ca36ec6d682a7187e02fa572c02d15ca15b4664c3f5253130fe3c5888310420e4c016805f08324b641ff4ae58f9608445a2916712ce05f402f829f017e1e2c4418821019e0324572819725b24932572c7cb04222d148b3896702fa017c14f80bf0f0e22443be8ae51a7e4b346474ae5853e259c3e58211168a459c02f8ae519e6321c66d803924312b963e58211168a459c4b3817d00be0a7c05f878b11061e843c388910ee204f46608d190072106403b496790fa08445a287cb02fa017c247848d1a5236ec6f28e211be6065c1898d511282340a43ec69f03a11cb622e8db28a6748246f881951a990b3e17d8de283a70bec67541d184221f2c0be80d1019e017c3808703059e343c0e88dbf032a067457c8d3519ce373c34c8add027a03fc2f98dc1083e123409690f7080507461088b45059e36943e58d0f01a2033c38287030e0e0c4c0e891f91ba22b746e0841f090e372422c84b313c107461088b45059e369414f87cb1a1e0c4c61f916702fa0344067805f0e0a1bdc38087030e0e02fc3c488930f561f3441589671b82441c6e4843f15ba37443188b8116da090c12084430e5a14b429981d303a2196443e4add8e021c0c664443f853e0c4c00a801702d210fc12149678f9608445a29167059e369414f817d00be02fc3c58883104203443828703083e259c1ff839307324aca4b3c0d1019e1c0438185f30bea2b924a0c13d257d1da61fa86c9032e1432167c7cb04222d148b3817d01a2033c3808703059e250434c85f30c0a1da414c8ce1032e259c56e8c398462107c5a74add8f9608445a29167053205f402f80bf0f12224c3d580d11a36382c6d78cf5062603fc118816922ca14c413092331c09259e3878211168a1f2c06887130e0a1c0c38389671a36382c6d784890626381422c923322fe43342598261051a37dc2128adc92cf1c3c1088b450f96034438987050e061c1c246848712ce36e470b8313083e11648bf84b3196a0a3461c4ce18ed20a6406887030e02033c4a0870f04221a6430285f3059e1f2c5a2916702fa1c4c38287071a0a34cc6a083130462107c5a784871a8a11648bf84b3051a323c61cc26115b92d3e02f92108ed3250410880d1019e1c0438186990c0a17cc16787cb168a459c0be805f24122d3c6998d411a9a0a543b44b4f859e48244a0821101a2033c38087030d3218142f987cb168a459c0be805f032a4bb46f48df10ed3107c24687690805250616787cb04222d148b38af925da33844a08211168a2be497682cf0f96459c0be805f0e261c0438687030e0e30e465080bf22be1e2c6828d33071a220c1898b4f1696208431892d49943122c650515f832e0b3c1088af9168a4bb44a08c390f96459c0be805f017e1e3443a87fd22be1cbc4b392d11b71457e3e58211168a459c57c92ed02fa017c05f878d10ea1ff44a0834498731f2c1088b4522ce05f402f8d51256a065c710915f017e1e3443a87fd068525061088b4515f24bb416787cb22ce) (q (ReplayFast.packedGroup 6 0x96c6cc81c703ae0a946b780bf044245a20b0c09103a2017c382870302c21f7c6f19107093e328422e8e0b1b720e8c6ff8039083245fc65a80d919ba0a4c15782b91b9e367c13081cf044a08f403c90f3a4861f3a66ec49f19b9378e3ef81610122017c70b8de305260abc15c82bb056a373c6cf8df11b7203840e78225031243cc705919b087a49ea8cdc05f017e45c43c385f31122435c3b892751bfd43ce24385f922e1378e24c87df1c2e058404881d10d3e373c2bf8db923ba0a5411880e10e021c0c34c85f300be375c7058add1b3e073c90391710f8210f444187cf0485375e070848718710b0e11282c322d52d6e1ba8de28fbf1f7c06985310316058404887050e06375c883845908da12dc2598b5b083e10946fb4c9d81c2036464e4dd7856a0ae4157829300be36cc6e48d9901c2073c112868b1a5a381486b8df90072109403c877111221ef41064d2d81c212342fc8c388fbf14c40c5809103a2017c38087030e0e34b424c86990d3e17cc2bf8cdd1bd636cc6e4836701c20a54118836905a21f6c3ef888310a21f043c79207017e36642468add1c093376382870319b92d6e380870716b615c45a94d61a3523722696c53102c207443828703093233cc66ec45d004e3372679c1d109321a7c2bf87071b922b6c11888df01a915fe381870704b600942bf4adb9b9236cc19c87130e1a1c3c38380f501d635141c68caf051a098456d4cdd8e0a1c0c61f84588aff1c4c38787030e0e095c12d80d503ae33722bdc01507f905860b0857b0afe032c15d8cf31be115fe67f81d10e021c1c2bf8df106ce0da49428d4d231a378a2bfc7030e0e0c4c6798db9004a096a2bdc15f0122017c2bf8d2d05260abc15d82b50af636a49728dbf01b200cc1309217012d34b624c81d10e0a1c0c696845908ba12ec69fc02701a934b624c87010e061a642f9869f0afe14c40b0815f0122074438392711bd637241b380e106d24a146a29229168a2b746d98e05052a123461c472d84be24c22bfc5310e0a1c0c38383130afe009401380cb019a096c3964cf383a21c4c38787030e0e0c4c6dc82b504ae096c0eb849919e530fe25d80d48aff14c40e887130e1e1c0c3838313187e15fc15a825704b6075c6508e05092a33ce06a869f19bb03ac1484ca18e0e1c0c15a825b005a1c1424f845c987f0c4c298815f0122074402f87050e060fd42468c3f01ea12643e58db30872116406c803301aa117c04c8293242d30fe24683f50a62024402f87050e0612643e58db31a6610e422c80df0066117c90c8211853208423e5c4990d8e1c043818b45056a074e305869883a31f2c0e880e101b2074c6878c8b22fe1a7c959494195ba1a7c6e041d383a6065c947487da2fe32d22bdcdf1194a14c487944399b72326c298917f1b65084634f8da483a7074406f821103a60bec69c41d383a2037c06c8c8f22fe35141088b451a66074c6a886310e0a1c0c3838d3b0af60c4c1cb8b6d1a7e10e423d8b608af7074406f80d9191e45fc6a28211168a34cc0e98d510c62038469a80b50f96459c69d831319ba03fc2bd8d2d03aa09ec6b0457b80be00dc0e5929f0485074e0e880df25d1074610887cb01a2033c382870303a6074468d910715ba4aca0e8c1d303a21f2c1088b4522ce05f406880cf00be32842bd8195032e470c61f80bf0f12224c3d581651bae4bba339ccf51b5e37a407f831302d115ee65081d30f9608445a2916702fa0344067805f0e0a1c0438187070af606748e1887d0ce6441c6798dd70f56224c3c480bf24ba49dc1898b7116da250433a8d509baf05940b380ff062633ba679c0cf01a208440e9819d23861f2c5a2916702fa017c904919b017d33ae6778cf7087e485243ec0cf01a208442bd8add0ce515ee1088b450af621f406780d103a6470c6f282a1239915ee43e821103a2074c61f8ca10f962d148b3817d00be02fc2bd82fb1bca1f2c1088b4522ce05f402f80bf0f12224c4158ca10e0a1c0c6798dd7220e33ac00a80ff242a33da675cd390f9608445a2916702fa017c05f878b11061e846754dd783a6375a679c211168a369a2bdc789112620ac3d5916702fa1c14381816702ca00542bd83131bd237cc88392151bd515ee3c68875109e36a46998db91b761cbc2bd859d1b6d1e463c880be9943074c0e887cb04222d148b3817d01a2033c02f87050e0632840ca81970ed2470c2bf8c3f062602fc3c4878d112621d43d587fd10fa33cc88391cb24e333fc2988cf6a2bb3884298896699e72d142bf83131c1e4b647054ca183a608440be80d1019e1c14381915d033a470c67992710ce6441c56e9277062649744a08ca0a4bb340c2458cf69283017c4a04673833a074c3e58211168a459c0be805f1a8233d492e80ff027a19ca938cb451b5e2b7490451c3a3860a7c1508de915ba37ca8e1cb451b5236bc56e8ce099e745740ce81d30f9608445a2916702fa0344067805f0e0a1c0c05f878911261eac3e6925d220e2b748cd8cf302c6004c07f82432386340a679d15d23361e2c44187a1033a05f40b0831319e634ea8cdc78b11061e848cd525d99ea36bc6f480ff24b932866508d50a41349542458dbaa3df3384979515d83a607443e58211168a459c0be805f0afe30fc0cf915d1bca0a8405f878b11061e848f78cff136e35328f7c211168a) (ReplayFast.packedGroup 6 0x35164b3829f0122062402f80bf0f16220c410878911261f343d58161087e2b441578b5b87fa107470f4ad180be1c04381849707fa101420e85f30d32387a4b3c18902c2024438287030e0e2b442199107093a116422e845f005a0e8c5ad8b7b168a328412d8259055209746a289671b2237046fb8225007248cc8f68d549a8b1c0c3829107091e380c96d8ddb0072451c04d4b7b8e0a1c0c24e845d07461c040e8859708b210cc19c87130e1a49546d6848f083236ec66e90d309620abc699838d1b4a0dac4fa4b5b8e0a1274381845d07460e4c01691070672017c3838b5b168a328412d8d89055202fc3c3878b1122220c3b888211bb62dec8858d9096f7017c1fe8405083217ec6c64b5b8e0a074424e870308ba0e4c219805f24aa2dec41088830f1602fc1498cdd19c12b460c4816103a21c14380821115a22d6c2478775091648240358b4524ba434c91e8d45132a37241548dfe96b72b4415381890122017c05f878b11061e845ad8b4519ca03fc09681411b6d2dee02f83fd083a36da5adcad1054e06245ad8b7b03120a9c048805f017e1e2c44187a122f2017c67180ff025a05046ce5179854e017c05f878b11061e843c388910fae1c0c3838dcd044a45e49678258a2f31e2c44187c100be470a6e6c05f1b9a339c0a08130a2171e2c44187c10f0e22443eb82a700be1c0c3838dc1044a472c6aac2a7059932d63c388910ee2017c381870704b6075c6aa8037045601e420e8d9c96f7024402f80bf02c20744381870705524a5c6ba825704b6097401281c716f632d46ffc4a1198703dc06a4cb58f0e22443be80911ad632ac01b809696f7024402f80bf0f0e22443be8b7b006e45e4649c05f0bf608848b84b7b8f0e22443be80911986324a5adc2a70122062486f4ad182c2084419c86cb1b7610e65a2830484230624048805f094a2b445a282b915ba36bc3e584391042220c3c58211017d2b460e884a503121a7c43e87df1afa36dc6d28ce5028208948c447cb859e1f2c6d742cf87ea121c167487d85320a8c6bf47df856a15fa21cc701094a017c3818439073210141fe85f3083a1a6415a8db688730fd4167c7cb1b650586382870302c21f7c56891071c1610e443e8b7b1be2477471082cf0542123c048805f039e2d6c2fd910b22e12dee43e809103122dea43ec0d910f92dee71082a10e061c148838e0b091e017c05f878711221df45bd8dcf22fe124c8b48cb496f71c0c38291071bfe3884705848f0542017c05f878b110620848cd8e211c16123c02f8d9f0bf6100a21cc1610fbe3884381870515a2441c705848f012236e45a28d9f054a17ec21c878f1be206245bd44398fbe36e456880e108720aa46e74b7b968a367c6ff87030e0a441c7058b7b169e442e1128dce9bff1c0c38291071c1610648668dfe96f707441548d3e95a305843ef8e2103a21b1c38187071c2e2b4406b80df01c203646a68dcf196a46a46f88d751b7218c4189890122160aac06a84951c16181c2fa8b7aa21738846cf85f70d8e1c0c383860916f535d615492ae95a305843ef8e211c2e122c8858df10f1e36e43188ad1059f0b3c6cf4ad182c21f7c710878f1b7202440ae87010e061c1c5ad8dcf044a2b448e0926914fd2d6e0e887010e0e0ab45ad83668f1f02440e8805f0e021c0c3838b45056646046cf825b06ce097415281c703ae0da46ba8221041a1f143de885111221e3c3eb80bf059605fc6e791a91a99442e0b087df1c42122c048805f03120a9c05f878911261eac3e6910b168a36e4318831323a3090c0098162a21705843ef8e21091602440c4805f054e02fc3c488930f9a367c8858db90c620c4c0e78242a2171f7c6cf81611c42122c048818900be0a9c05f910b1b9e089415391cd817e1e2c44187c10e061c1c8b291cb84ba09648e1c1c70419442e3c388910efa1f7c04887030e0e0aa49578257221632d28b4c26122d1466e0e882ab1a7d45a69668cc69be745dc6c34d3f8e0a1c0c24980f71a7e11723efc7030e0a1f7c88392989bc737946f94cd18f4233446724ddb80be368c7078dd11c06089401c841900f110e60e887030e0e035c06c843904b600948a04d6189261172663c03301351f7e298816125a6062c0488e1b0fbe331c6d98d611bd60adc1568adb233535862988cc71b661f7c14981611c364b4c0c5809100be0c4c3978d2f0556372407091d0998f0584969809103161f7c149805f0a620aa46e480e1168a366470d82b31bd61cbc2fb80bf0f1e214443b867c8fbf05842988e1b25a6062c04881d100be1f7c6d982a1198e240c6f58adb017e1e2c3c6888310ea1e843e087fd22d2378a56dc0df01c235846a249039b661c0438383130e5e240c06a80f715b5331e0b085311c361f7c6d982a125a6062c048805f1bb602fc06f80e11a8a37248d48deb06261cbc5bec4951c0a1c043838cc70bea2df26edc1610a62386c3ef8db30542062c0e8805f0e021c1c3c588830f421f048e18deb06ce376c6cc9169a2d22be28e1c78f10a221dc70d82a125a61cbc24a8e051c3617d433e47df8a621f7c07080d91b924abc657519b9b32372411291c0a2d346a493889b71a89378e15081d10e021c1c6cc8de31bd6376c1b34de38542062c9614ddb80be45ac1128ddb06ea37223efc1610a62386c969818b0122017c3818707168a))) (q (ReplayFast.packedGroup 6 0x30e44a0809100be15ec4db927f168a4bb405f878b110620843c488930f9a1eac09687050e021c0c383831316da2dc40b48015002603f411e825d04c2097c66c86710809336666c8cb91af2015465a4caba4fe2d144a0857b136e4bb45a2809121bd30e64a0809100be15ec4db927f168a4bb405f878911261f343d587010e060ae469d8cab09321a640e985f3187237a2655c2b900d204b404881d10e021c0c1898169002608f4130849919ba1a6406a8cf30be603ac0e98dd7195534ee15c8b450e021c0c24c869903a617cc61c8dae996b03ac0524c1981a632d24a0c18902fe34ec8ca457b936e04b40e887050e0615ec4a08dd115f235fc57b8dc123762dae24a857f1b4a18c41148aba8aff0acc2bf4af795f235fc6e887130e0a1b1c38787030e0e0fd42fd860f18322dac55c82211aba08d431882391b922bdc8bf828c9abb36941598d5c928315ec19c89b70122074402f87010e0619bc24c82bb0afe1a646d285f31b7a25046bf8def04520a749128dce9b7b0aec24c87010e061a6436383f51b7a182a2bdc9b70122017c6df81890af6374415380bf0f16220c3d08dbf031237322bdc9b71b7e062424c91cb168a0ae44a08da5083e15ea8e5c9b7093236fc0c4812d0122074402f887d017e1e2444987ab0fbe4a9c0b351bb8e0a1c0c8f84df3844a37ca2bdc09100be26dc97080bf0f16220c410878911261eac11a812d254e15ea6aacdbf1c1e37425adcd8916b608ea6a2c0d30e061c1c12d8257038e09748dd49b783a2384c03482ab136e121466149b7936e35148d49265232926de70982ab168a01a40e88d55238646a4661809100be350470582a1017e1e2c44187a1092a26da8e1cd551c260aac5a28069025a07448e0ccc319eb125c24c8d411c1647047078cf4a38312546f44e0f8e0a1c0438383130e5e2dc2705c499092a383a6a0c4951b5d33d638287030e0e382c6dc8e21220e0c4c9608e16936f33d44db8d40a34725840d7519b873248528cac189031637c2709c1d10d961c043838e1324fd45e600280748f1f1e3c6dc4d3983a21c04156870706ce0dd48d48d389c130a748b54df78e0a121438081d10b2e04b4381877508b243342588df71c12108c506517781ee3672885c72f220333bc6dc4e1f903e380e449882a9b3b0aa406a457b8af605a264bc0f3192d246e38287010e0e382c707872f16e2246c1898daf19df0aa46774cfb80be02fc3c388910ee201e4002917099df1c0c383825719cf0b6c06a4c97870206ea541c12d0e0a1c043838e0b1b22383c3978b71062636bc94b8d6b04422af23abcd7d1aea325a0b0cca51aea36a2096c1d10e021c1c0b0812d0eae035c06f80e11a7621ac156836706ea125c5b0475782c2074438987010e1a1c1c3ab8a8319de0adc1b382fb24ca0e42541c75703a22a0c69747578e0a058438081d11506165c2cc815d00da1c0c701866f1b3a387c5ad90d319ee441c8d5920519f645dc3ab910123f2265492e47578cde024402f80bf0f0e1e2c44888830ee21ecc3d087570566339c11291c100ea47ec6724ce790d6339c07f92be8eaf074403687010e0e0d9c92083690eae06bc4354e1f9b3a1c040e886cb0e0e384e15691a29b3b380c3378d55025a1c143818de91b3a441c93b4e0382c22a0c0968cef1bdf378c380870305761a640e887050b2e1b1c261860b1a9701ac06a4cef82c204b454187050e0207442cb859900da37bc69d90d31a9605fc6778ddb81fe4afc3ce8891234936766c4812d0122017c6778def01fe061c0a0919e9b1b02fc3c3878b1122220c3b8882100ee001c1fe4d3b8e0a1c048698d3a9aab0fd467b4d4582ba46aa697c0f712cd33de3648508991f1c14381845c96c3465406a4b5b85360a946bf412d82c207443658339025a035c06f80e110d6125c568c30512cf01a415580d490d71c1438090d31a6917f6382870121a634cc6ba8c8e887b36ec6ba8cb8886b1eac3e6886a825b058409687050e06127438081d10b2e12dc22c412d92ce0c4c0c4809100be04b467b8e1301fe050495d41d385722b72096c16112ce04b4382870103a212142cb83130e061c1c21a843d096e2d82096c967053e0624048805f017e1e243c5889311061eac3e687a103a621ac67b80ff025a050470941d383a6259c14f80910312017c05f878b11061e843c388910fae0ce40b085fd16b634bc380870305722b7434c8ad11b82499411892de96b7017c68180ff025a050470f4ad185560afc4a045fd8942129470741d392ce0a7c048818900be02fc3c5888310421e2444987cd0f560c4c0e9886b15a217f41fe4ad1883a384a2fec7ab0bf92a0e24b81608bfb02442fe486b86260a7c0c480910c6247422fec01502c5074e4b3831303a617f470d82b919e517f64b3829f0122062402f80bf0f16220c410878911261f343d5843f15a20ae45ad41d383a6259c14f80910312017c05f878b11061f043c488930f9a0c4c0b0856d0dee1c043838d451b3237240e78225048608f490386530b8218cc2fe886b1132229c3988a829a8b259c14f80910312017c05f878b110620843c488930f9a1eac21f841f07f9074e4b3831303a60aac5688cf31c352b464b3829f0122062402f80bf0f16220c410878911261f343d58161087e2b420e9c3f502c21b1c38087031a8a386c25282af03a5) (q (ReplayFast.packedGroup 6 0x46145ab475b81c2037c0b0812d115e34123abc1d10eae45bc383816103a21c041498367025a342c14b927d1a1d1d5e2fe8e1302c20ce40968d0f1a42342c3ab84850912122c6f78d268eaf08940968d21012a058402f80bf24ae1e2c8df8d0c8aff017c05f805f2339058609681610bfa34520b0c7030e0a05848838cf684231c0c3829107025a074402f849f1942323c01583a3228a34646878d1b1a16343401c841901c2089403c877111221ef42fc920682c305842bf81611b1208442fe812d1a5211146878d211a1602542458757031a336a3abc22501c2017c8e6457f968a17f4222443786d606aa167c4371a05058609681d109320584167821103a245bc43e812d1a1e342c070822519b634940c68141231105860e8916f0932084409687050e021c0c6878d21053202542bf82b90d3217cc6eb818302c2434c682457f8732121c108812d1a1e038468582250afe34943828701025a017c20e83fd103a22443b890d300fa0524682457f825a342c04a829902c234b4693443d88762a4221cd2e125da3692108c12d0e6a074438287030e0e1a7c21c8d151bc605ec01582110c6235846f54211887208441548da888731a7c0e88439168a0aac8b7843c887310e409681d10e0a1c0c383857f0eae441c22e8d1b005605ea3abc57f0d3e10e40e8916f025a074468d844500d633ba2bfc69f1b1210e409681d100be1c1438187070afe10cc22e802d00560e4c8a28d291a16430c2478405104a21443e28c31025a017c9288d0c8aff074434f8d8922de15fa2fec1d122dd15fe1fa8775025a017c6948d0b1a4211142fd8399252e101468488250392088442887c5041d111609692a0887304b439a81d101a610e45a2857f088a382a2bfc0d3019a1a7c5a2843d0e0a1c1c0e8817b0052087436383f50c0d15ee04991e8887b04b439a81d11a5234fc9314439825a125c069873503a21c1438187070872382c21e817b0052096c222cd410c6234fc24a8e04887b125468d443981a6074469f81610d3e36240e8916f090a034c09687350e061c1c6948d0b1a42498c04a92971aea096c6848c8b038e036464944378c623392167c1d322de346a161d1ad0ee1084609681d10e0a1c0c3838d151b5247fc0bd4161831a064467f412d83a21c14381812d0422035c06f80e102c20b0c64e8d3522fe2b6c1678de515f22bdc6bf8b6b1b810b3e15d8499231a2d82161c1610422037c69c41618422038406f812d058605848e1886b1aaa373a0b0c12d0422038416180df0e0a1c040b0886b1b7e37446d28dcf168a1cbc21c8d7e82c3074410880d901be17f40b082cf00d20aac661849525310b3e10880d90eae037c2fe82c3087a074409687050e020b3c21b891b00d64404397843984522af221bc7050d8e1c041fa85fb0c1e245c8858c1a859f04b416186c7092a183c54185fb083e1c142568bba8587084407080d7025a0744382870709321a7c2bd8dbf062623e406a82b91afe08a453b4211825a07444db8445090a02f410882c31bca2be4167848f247a15fc90482250f1d0b0e1088445090a26dc0e887130e021c34383866f05760d9c1b4843719ba2b7419c80bd090a37bc21c82c32476367a21ccdc90912373a21bc2bb0cde0ce424281d10eb633743e58db303a612246f78db8842311144db812d0e261c14380870d0e061c1c108843725a60b3c21c831316da2dc433a8e2121a60e346a8836b169110e6222843725a61c1438192771bc637c4883848f1bed10de1088445090a074493f806903a60ae466e84371bd2121c6f544378e0612140e88cdd025a1c14383831319e62db421b80d509762d72108c445136e04b4365821125a60b3c3c3848f087248223c3c7130e0a1c043868de31b7638845a290d31b460e346a8822506d62a12167d1f91ba1084622289b703a21d6c6d482cf24aa10cc24482111b710b3e24682cf16f636e23adc4850fbd15ee3ef8da4888b26dc096857b088a1e1c6f28af916b61d6c6f9878f80be01b438286c70e021c0c3838a77157a2aec33882390c6245ec55c475b936e11143c38af916b637942bd812d012205740e8805f0e0a1b1c38087030f1e15fc6be8225157a2aec3388ab90c1e0fd492a91d90eb602fa3c7c445136e1e1c57c8b5b1bca024402f8497183202fc0c5878e9833074438084450e0e034c1b383690af6125424b89b70f0e2be45ad878b1106334461c8c191b2130e602f82251a891e1e22289b703a21c4c380870d0e0e0aec1b384990f0e2b7603482fb072203d406a47878e02111415d81d10e0e15ec3c3829515ba12641b383690cde0ce4048805f1bde367c118818b258d2b762bd8787052a0744380844512831c1c415c2bb06ce0da4161c05f05851e1e22282bb09321e1c56e8cf68f0f15ec0e889b7088a0aec24c857f04621c0438186990be619bc19c809102ba017c6be8def2492477c91144458af626dc096809100be1c14381894124fe2d1497680bf0f12224c3d587cd105630e4655878719b2378c6f491071bd618c490a8445002e117c11f825d04c23294675c0eb0155336667a92ed128202441898169002603f407f823d04ba098412f923319d633623c3ccab18722504048805f0af626dc93f8b4525da02fc3c4889310561e1c448877d025a1c143818d3b1bc6466c6f5917f092645a46524d3b9956) (ReplayFast.packedGroup 6 0x8ec94b8d752302074412e801f073a10fc0428135029e35643ce87a11122220c3be87ad0ce634148db85328ce7097404a86f119161e3c33946f1812a03fc0b28ae5087619ce06d809c873b04b46248c4d21b2314462180ff007a036c04b81650efa0e6e44887a884771c1c05882ad0e020dd41b391a9033a0e6c318869f04750e6e38887050e1a34346998db90a6216e46db859d14690b3e0588707055a1c041ba8367033a030c05f82bf012a0ce438286f70e06338c66d8c3b250233fc938848905be09743398ce5059e0a745cd823f183a2db43e787d3062a0db44418851100e1f044168899042a111c43f86e907360e7435e4673825a02c46238707055a1c041ba8367033a336c9388c3b057e0ce438286f71aea0744643801f087e27ec50e846708ca4322167c69f059d10fe388870f21aa120a21cc08f01ba09a401e8096886b006494e87c4816302c4496916f016104ae07d8137025508f601583f083a7066c2fe41d18e061c1c6184161825a317a05fc06100c6338a058d27f168a02c4690816103a6346c03284870732074405f8d0f1a2a344c0968c4901da2d14686829f22ce01a40a887cb010a34240188047009a097c6458d1919b60374231818d042102fe5a291671a2a34140c181d31a360194686829f1a1e038c05f878b110620841b5870d0e260e3415c8069047a07543ee821c847b343c5a28d0d0e261c3c684828904be08b452e41d1816249fc5a2869f02c102c60e88dd303a249fc058823d1b7e04b463180ed168a36a46f580690e261c4438781510f9602146b28289008e013412f8ca511f6379a11ec12d18c603b45a280690e261c3c46e8873051e011c04281511ba50746058887d03a21da435f870d02a21bc418741d1816221f407688ff062649fc5a288f10872062403487130e1a1c3c3838369071205443e580850512011c0e892d10ff2224c11e8dc90ebe26d211ec4351ba235e40e5823c83a321f493f8069016203b438688f10e260e240a8808522aa011c00f808d08261c3c5a287cb05120da447f8313087206248b382b903a608740e885f324ca4b443fd87ff0ffa220c428887510421ec43e892b5087e35bc0e58788887f062421f84890a620ffc339487d816249fc5a2887d03a61b2493348ff816249fc5a288f100d2369c0968c5901da36cc6d287130e221c3c0a887cb010a0a24023804d19361d7c6d688fb8906118c4dc48f1816249fc5a280690e261b2c38780f30d3e23c446e8873051e011c042815105fd21ce07982ab10e60b7a478cb4510fb04b4382870118fe434c43e48dd8f961da2439c3810ed121ae01683f08ed31b2c17f40b18e1a02c493f870f0d4a074c67b40b1a4fe2d14034812d0d7e1b1c3878703055602c434f876918c637ac6d48de30c6221ac6f48607043a17d400f81d521aa35942f58de70bc230aa3b4c69f016249fc1558b4500d204b435f86c70e1e1c1c3b48c731b66386c189886b1c0a181c10e85f5003e075486a8d6f0bd637e42f08b748ed31a7c058927f055601a436487690a1221ae24b80ef0e221c3c2168089008e01346ff84830b1213123c6c4090a111da65a291ef055601a409686bf0d8e1c3c381870718fe31642458631062610d444988730ed231ac33c85f3043a435c0ea8c670bd231442f08b768ed3122c2fa867883a31c1c03288dd11f623c40f98d6a816349fc5a280b11bd636a434f8de30c6207446648de88eb702fc3c68875109e15e2058d27f05562d140588e171b660c4c34f8e1b0e5e2df40cf89028163465493f82ab168a459c34f8ce10eb603bc3b482df04ba246c47f80b1122e38846a68db90c620c4c120886b0f9e06944e28cfe92831254286491b8912122c71048ff968a33848ca91670e061c1c48b8e211b7218c418988ff12a6090248bc531033e0aac5a28069199247023b4c0ef05562d1403487130d8e1c341c5876907ea181c10e801f060e02120e9c4a303a523e602690ce91d30ad434c48af80ce012c044487d825a316486c8e0f18f521ae38287030e0e2d245a585310c623882415c7130e1e1c0c38391b104ad08f618980910f9a10d411e826119711e266d98dc90e261c14380870f0e0e0a34657826101ba2b7c11e8ae30f9a224c3c480bf0aea434c70b481d808e43923efc78d017d1f2e02590e48f3309748ed478f825a312423190d51a311e1e03192bc8ed31c1438387690626279c381870722ba18c44f747699b76457c6dc475b825a31fc8af8c7a8eaf03dc39ac49501a917f607b82d7892e0352108d217013507461fa87050e061da451d4161a49a0cfa096c5fd02c21e1c2fe82d71c26084405980b902c204b40e887050e021c0c3838d0b1a1e1cd468682b306ce096c1b4802d1872117239ace13025a343c68582250e061c1416b91070866058439a86c70eae379430790c322da29948bf91b28eaf084405980b902c20744380894085af17f416b444590ea1e6216bce13042202cc05c8161025a074402f87010e061c1c6858d0f044a11148c082b304b609741b381c705ad11160968211016602e40b081d10e021c1c222882b1a1908460e8916f02c21d6c3c385fd0eae384c3818705220e0584096805f0d8e342c68d8d0f044a0a5c1088de50c1e123c2fd92eb11d2495a3abc1d122de05843ab878785f604b468947578eae1d6e2fe875a8eeb))))) (q (q (q (ReplayFast.packedGroup 6 0x17c03d407780be01da03ec05f00f918de37d86368c6b1bec31a46338df618ca29ac6fd0a69178e36c85e282c702440b1420d80c6083204dc08f0135027e047809e847f024c11f4165812205920b4c09102d11006032840087ff01941ff4097811e025a221c09508850ff603283fc880b0194202440380ca100a0b3c09102cd08560318214841f018c107421380c6084a099c061026504be030812e826301840984441812a110204cc08f01310276047809c85e71b7417942f18dba0bc217ac6dd05e913b636d84ec89e31b6c27844ef8db613ba275c6db09d50bbe36e82ee8487024c1214447812a111a398c6f90e610c5e37f83168a731bf429c45378dfa14da18cc6ff063113a636d84e88e671be439947378df21cda120c09304812176445885c90e32264440475d91061d723ddc8830f751e5e441879690b722448f24829912221c2407c89110512036407880c8feb203c3fa47eb901e1faa42cc85b10b1212e42d884a9073216c41c483190b620c21cfc87b073d21be43d886e905f21ec417485f90f6217a434c8a510d1200e401887890cf200c43348539006214a420c8031081206e401881a90a3214443b486590a22192427c875109d20fe43a883e8f7321d43dc475991261d6240ac89310291c2e450870a912f227c3854881912e1c2a408c89d0e151d9644d870a8d7b220435e439f90220e7a00cc76500311d863b080188ebb1d7400c47598eb200625a4c31303120a7c1a14b1380c6382257cc0ff15ef01848de495382fe254a572c0e5008e460a571c05324212b7e36e927895bb065491c473d8e021cf256dc055221117ae37085ea8c8b1c0c322421d80d208723a0c7010e810ca638383288e771c0439d473f8e021cfa27dc6e309f5152638285488c931c0c324454b8e0a152a2a6c7050a99151e3828546882301ac208408780ce021a046c067011917a637085e88be31b842f845ed8dc217b22f7c6e10bdd1406371850089fb1b8c27e44f98dc613e227fc6e309fd191e38186468c971c0c32546438e06190a044c06701111bd636f86f4865f1c1c197432b8e0e0caa193c707064d153e382854e810b10cc0424abd825a48aa55dc04b21b92ae60968c7a950b04b463b4a83825a31ca53bc12d18d529960968c5a94bb04b462c4a3b825a3152517c12d18a128760968c46938b04b462149b9825a31224dbc7470e511e76033848501aa0aec826848f0f3926d687f823e8f7b0894071829700c6050c900877111221ef48b549938cd21ca24aec25d03fd1ff60498ee11e5e098407e87fc92a7024407e8162925b174c017491b8f5606aa48bc0e1240111fe23f85b69207039c05380a5037623ec33688ff866a0a2247dc0e7014e02940de81bb0cda0a0c3aa90be8fb300c4025900b043e09a48fb47d381260c4c12187d310a21e1421f8003012d1f3611f87cd11261f64165836903752376130825f1db510fe0498189062610fc0b147ab81261ee43da887511261f443d591d08f3303943cc487f90fe3bdc46e88f1a036012c872907a91bb0a5c04881cf04c208fc3e688930fb2037410f82cc90ff019c023922d20f51afe0488189062603fc03182a3039e1afa43ec82110e704d4923482183121ebc4b081aa8fff018c0e4821f24691f060e7809300c60a643788ecb04c208fc3e788830f8245ac10f87c58f8a012c7cb46f1831a073c049806305320c4c37847fd84821f4c42887b102c51e86246879d885a4112164c06701ca011c3c482c91f423da48ea804701ca0a643d7879d11221f5c3d08fdb01c60dac58991da8f43439482a42c985921e847a647fb808e039403391d48f4306340e7804701ca0a643ee8f930ff6220c3d08faa8ff7024c07287cf0f3208fa3d0c06300ce1e84095918f1e291f7602387c580ce48b47d542c9839e024c031829903120c4c12187cf0f9a220c44987a10f821ed43fc87c522d60b2496847c5808e039403391d503121ebc7bb881d086e3d623d7c18900c633023c4c7891f391ea6030928a8f13011c072806723aa3d9c07f8061031240b418980e505324a2c3c447a381fe061c3b888910f3a4afa3c7c0ff030e1e2e0708063238e4802296c0910a591e2604982430482072c12e9193200d1dd63b4818901c2017c1898093053233043ce87a30f42224443a88830ee21dd43e887fb04820b14968477580be024c8fe88510fa645e41214769828241223afd1e9026615d43d2833f068d1bde027811e8de303fc35fc24323ce1f3a299d1f30ff514b60b4843f871e090a1cec59709aa15321c7c95d0f5d0e1e8fe833f90a21ffa167d067044a3a1211dc38f0e360e1a042c0b10d961dd43658085060102fe025910c810b02c48d482ad012a0ce438286f70e021c0c383837506ce46ac06480c3033a0b3c05f833f04764a5c6ba918103a2097400f839d010a10fc1858a3b14ae295451185310a5a2b942339226847702fc38380b1055a1c041ba83670186032411d8533008e0224339c4b3014d14ce38380b1055a1c041ba836701860b7c19f819d057e0ce438987110d7e1c1437b870f0e061b24147804b221a10fc185814f132613ec36b8a2f140628ec511855515ca119c864423b817e02c438382ad0e020dd41b3819d025a43643828703147502fe16780b10e0e0ab4380837506ce067406180c9235246ac05f80950672) (q (ReplayFast.packedGroup 6 0x73c14a823f0f9e47cc0598ae502a23ce47bb8cf581fa48fa4dac6610511098e00581cf052a26d41318cef99de3b4a131c1cf052a098c679ce2919df0984672c23f19c71f3c927820c99c303fc91f426398562bdc3e58ef104c2073c14a826299bb0aec66dc4a301a92bde0e788dd195d098e11f87cf23e6098a145c03b012d0a1e1458725050d26d600582c915ee26d47288ae5029e3fa24dac1cf01260654073926d04ba26d41b481bb029605347424af78016073c57b8e510f3232ba66ccffd19a310b44574cc7839e0a5412f8c5a95ef002c57b8cc69993014407382830149331e0738cb904ba097c661d1931cb5330687a923e9973073c657c29518b52bde3cc8af698b343c42f14c319626462c57c4af78016073c14a823f0f9e47cc40e82639e723ddc07e8af680170b246188fd704c6002c62c4caba38a2be2005c00b2071318e04b8005047d002e071829518c63b841308c87200e012c439829501c6318c7708261190e401c025800b194b053c92347fd81fe05fc63b400b852a038c7708261190e05fc0498f2f0ffa03f401d80970f021df43c18797073622b43dc8119022e059411f81ad0992155456f800b0fc2216c3cec8430ade14d2131cc311fae038c3ce8e6704c63b841308033012e1e049218075027a3d9a628c29501260b2c4da87db000a490c03a426384c63cbc6288f66910747144414c51827a013c0718c5104ba1e8c03a8039208603ac9354c9d87420fba64dc04f1969314614a817f01c604f46284c93839600dc635c23f21e601d2131c05f01c605fc6cb8d93052a024c0a180fd006a01d43b887730eee1de41cd885b22861ee48f08165023206b426485550ade14d4421889504c60b323cecc311fae0b246358c9301e21e72649c2951fae038c7708261190e401c0259246991719841464c87807a072c63fc097226e08fa635cfd718c70394572879d826a038c0bf829501263d9c03080ff18c6401c457879d233d318e14a825f03961e863d4823e8f3b1e740ce87a1209530c614a8c311dc2098406e8c6318d6316263dc09718ef1e04639d1f3247d31ae6158f2f0076025c3be88ad047e072c80387cb2071318e631903898cf03d40de4c639dc2318c80380dd0f963d9c73380330ed23132631c0dd04c2317e14a81cb18b7455c11f4c598462399a62ac3a7074a1b4a628d1fd15f24adc87a823f0eee001403a4c4d80ea31268c38af898631bc473382311861311e33280a8986340e43788e6701c20b240ca8d991b2a30c47978903829a240a618cc311ecd310e1bb80e7187706540dd4c398e8e161c39d4c31806a03f40c3813915b701d43ddc7710eeb471491f46f1903a40e2167c7bb0f9d0b263ba806305921bc48368fa720a2370c6e38ee9053e0c4c0c48091039e090c3e787d1243e4adc92791c925921e1410a83470dd20b3c7f080db02ce10fc3e992a90aea000c13386770e620264453855710e10b3e83681cf16ee3cd414f831304861f3c927820d18560b3c73c814d0442404456d8304985703b43ecc14b0f8301248c146f185921dd437887c10fb241625bac89710fb21642d047d99fb61f645dd8e708fb33b947ed8fa11ed20a5c04880dd06d61f6443e47c18eea073c14b82c90f821f3c927822704191f0611f8b7504c23b2a378c7750de23e8416487c11dc9306e07a84c48f8341640c483031ed203fc3e08e71044a037414b818901fe1f0473891891833050482f47ff8f8643d409947c1852e1f2c3ff900a8de31dd40e7829705920c0c3788faf1d963d3413087c1047e392c3e7822510ff493c58946f1839e0a5c5ba87cf23e6493c10682250de221fc74846f1844a087c0c486f10f123902378c7cb0de23d7a5bac243047e0c4c1308ef685931dd41648b7496fb04f457c4b75a0da3e9c0c4905106260a7c0e782430f9e47cc3c48f6e85930b243ba8b751f422df47384bbb91023da25bec0e1044a0a5c5be4b9b80a223ea481c04f12052df682c81891ed2462409a81391e621bdc174830496eb1dd41648b7516fa3a447f788811ef52df60e7829716fa08947288e4b06d60c4c5a48b8b8486487c3fc4b7d839e0a5c58987bf243e090c1898e4b1f2622047a64b75839e0a5c5ba8e91044a2c4c3df917d243e1de411f825d24da3cec48b81391ef52dd60e7829716ea08947258e410626062407f8b7b84861f3c8f9813296eb073c14b8b130f7e45f490f8243047e0c4c12e8e4b1e9a49b4070818d23fa04e478a42c98eea2dd4164906d1fc23e9c828829f0626073c12187d12392254c79a8ae5029e419a5bbc0fd087d0b263ba82c91ef641647d7822716261f0c87a87fb15f12dd602390e506052dae90683fe8eeb3e74820902d20620c4c14f81890eea3b8413082410f9e47cc7b3878981fe04ca3bad041205a40c43c48e671f3a1dd47b34789a0821e24818475f83221d7a5b0c49125ad26d614a89b48fa70a7c3e94211811e08425aec06322e12d6e37c914896af02546eb4b4b852e34b23b3c0650ecd26560c091d2887f0a7c21f48a581262e2a450c29925b9227e04a9214913b02548cd489b8912480a44cc6f9244d224e047919691230154882412b830204aa445c0ef22e91d5e03587569107060495f48818302265243dc08f198d21e614e922090ef1bfc90d487580aa07fa03cc05f00f101d602f807480f7) (ReplayFast.packedGroup 6 0x2b7c3b683169ab331ac7728e71125e053c798905f1ab2402c6ae80f1115d357607f817f1a3135660f48269050e265a635cc6b1ab200c46ae88731c8135766ac813f1d3a00c44394d59839e0a5c6578ec5052e073c657813f1e0531ae1138c6a9a2715a427d4c6b839e30c46898e4118d6053c4974c6b98d600ec7624d139862073c14b8caf1d8931ae0718c6b1d7932be071826118fd1e3e005826305921e3c7d08ecb1f26073c13080dd15ba392c1128cae8f1f002c13182c919923b947ed8add1ce21e3c60c8f688f1f2b74738822501ba3da41fcc0331899002e7ce800b2059098e1648d131506098c8188fa720a239e43c78fe104520fe23bac7751aab1e4c3d9811703560bbc3f1880706d90fe668280df02fe02441fc8d5199de01d269dd1b5162534ce07f8ada87f303ac14e81cf00c600c401c907108f602a412e823f10f21f3c90f85f324864aa486b807d07f241ca682c13d1edd1e8612e87a0920743b4102478f9f4e37140ca80e706ee240c7b78f35027200d468282210f1e4042682c18701fe3414684c7bb00f5341668480531a09342607380a708f6341683b842320e11e2e24a84c484c7344c54182c904c640b46d88fa11ce21e2c7988f69030e03fc4818fdb027a3da407082250f7601f4213905e99b31eec4c64903832a240a3c5cfa101fa3da40c381390f15098e699822704c50a1614282830e5132e60758c5b88fa029a2b7d1f315f1098e0758d331a26098c2b78e4b1a123c543fdc04f197115be07582631a6615bc3fd804f18b51fee3fd8143027a3c323fdc7fb00a2316e0758c5a84c7098c66c488391061dc264dc3a107d5324e01683ec84c704d46998d1304c6392c7c98c93029a3e5c64d80511a0934260e782950286245c64987711f2e22b40288d0899b30b241318cd91f25344e07280471a7640c47d3905100c6073c0488ae5026a053c79a907701fa453c0449071085a010c2738d1320e534ee02380e5059234ec7d08add1fb605fc8c18135029e3cc482f8f6901fa34640444d4d8b3a06b44b0c961247d351614b85f72206083a68cc42f1a32416a6a0c20f1a7f1f1c41384009a77011c07282951a66073c69c881d1f26460c09a814f1e2a1e647a680fb047e06043d44d399a6601b4113856e9a6b139c0218d129a67002c7ce4d2d90b6469265ccd051971349e27381189973038c65c4d2581c632ba2b7c0eb0592002c664856f052a013c0e780a519cb09746724cc3829e460a2b7ccc3026a15bc0728ce28adf330c09a8ce3026a073c14a80470ade342268cc04309ce046468ac7750f2515be071817f00c60a5404987cf0fa2487c8f9924f23921ee4954921d090a345407e81ad02ca15bc68c819d247e3e2a68cc06701aa0aec91f85f71f1934566708f0c998703ac6614ce398623902661c1cf052a338c11f825f1985344e1ca8119088a1d82661c25d15ca330a671c1cf052a338a664c00b044e098a663c14d03751efe01281fe8f1f3324028847e84c7002c0e7826301c21efc3c78c6b1da51e3e07a878e98d7098465748dd80ea00cc77847cd839e23723c7c7bf04c6038400581cf052a0b243c787cd026a05347788261006631aa3e6c195039e1f346638d039d8a05047814cc7839e06543e68c311d892e6e2138f028f1f1efc131800b173604d464d82611d7a1e3c7624c9b839e0a5443c823f0be61f3c9218d0297370b240ca87bf04c6002c0e787cd1d7a2c4c8be8779122e04e476247cd81c20a5404982610f991efe13180e100161efc5cd8cc71e3e32e412e8c9a99ef47841684c5b81c2073c14a80a504ba316a663c1391eb12e6e3df82630016324c7e5805101c20a547ac818701fe2e6c12e80eb1eb202a407f818708f63fd401c8ada9737073c3d0438f82c60e3c12147bf84c6002c16487bf19ee04d40ca80e1025a37646638b9b203133ce876820699df45345894c51894623ee1d084108f7f065407088fb19de014466487bf19e649b412e8c5106d2343e073812d1bb211fa679c8fb0f7e33bc02880e7039e0a5479c8d0f122d1efe677805101ce073c14a814d1a261efc8be921f0ef208fc679825d24d5344e07381cf052a48742f98d031a1f1dc44568d099a0a08fa681c0e1122e01f46798f47083a435c7a14cef99264064649814d1e4e1e3c7af4c43830e1eea47dc195188623ec6774cf381c2245c03a80391e7923ee028812d1bb223ea677cc432032324e070829504be324a66cc19519b11fee0e782950ff6097c793891715ef1dc446ed1b504191fee07081cf052a324c11f8f270f9e490c48b42638016073c14a82630ff633bc57b80dd1c523bc40e782950f9623746724af7839e0a54679813501da2bdc67fc04b23051fee1318cff0ff6394243fc87f0f9d33fe13182c90ff63a1467bc0e7032a04d466cc3770375098e164826301ba33647698e2901ba2b747784cd984c602cc06b800b052a33dc7288cff1f96336490e87c321ea33847ac4cd98bf2336267fc1cf052a097c11f87cf1fd247cc572814f19eb3c7c67a8f5899ef035c0058cf71a06014467f8d0584ba029267fc2c9001633dc05981cf052a08fc3e791f319fe3a1223fc0a708fe070267fcc6f150606544818e3101fa33fa681c1cf052a396c12f8ce499ff48fc7204cf78592065406b804719ee43e40a580a7096206f267bc7990016))) (q (ReplayFast.packedGroup 6 0x9742e182df0ec63d623e9c5c70bd11f1615683750ce60b7c12e823f256e1e1404b803b007e453c79e47ab95ba0de4156829d039e30ac16f825d047e4adc3c2828b1e711dd632d86810c8d0fee14e81cf07f63b1477882ad04fb0dd413e46738092330a2e1c29d0126018c06a848523410fee02383fb0111132e0bf81871eb10fee0238672873f0de4156829d039e09f657c879f04cf0b7c90f825d047d040600580f70482002c0808faf1c963d343ba8ecb04fa3e4c0c18d1f1a3a0a740e7809300c61eac78a803b025603ec3cf87a521ea1d843bf9143243e45f43ef8c630132046410a82670aba0ee426585c307f60e7c40847ab8eea3b2c13e8f9303061eac7cb80bf029e3eaa3d5c29d039e099411f87cf0f3b47cc098477584fa0e3e1c78f928cef0a740e780630256010407d879f0f4a450c90f917d022e08fc0f88b12871f0a740e7925b04ba08fc3e791f31e9a018c0958f151afe3eaa13ec7dd1d9609f47a6431587023eaa13ec18d04fa30ac78a427d853a073c07d923f0f3e487c11f82650f890406120829d039e024c031800b0ffa19dc13e831518da31c47488e51062610fc3e98ca50f56090c001810104ce1df40d687d1243e02642ad91c9255222543ce8166862b0a7463582bf11e2406c05f829d18d609f40e78f7b01fe0e3c18a8d7d1ef603fc7f7827d1e7600ec3ba48f1853a31ac0e78b770f0e3c347af80bf029e3dda33bc29d039e024c03188f11d220c4c0c487d3048609743e787d1243e493c96492a9042a35941a386771d420abc16f48f1853a31ac47881cf16ee1e1c6158f0c8ffb09043fe8d970482364c120800b1b323dec14e81cf01fe09f43ccc7a90f3208fa6ccc1cf087e1e1c07e8f0d1afe3dda3fec2410ffa365e74887871c81364e77b87871d89364683d81cf087e03f479c4d898d3e3a826bfc067029e222a6bec14f20f51ff6120829d039e1ff477b895d8626090c3e791f30f5e3b123fec29d039e496c023825d047e1f3c8f990e520f61ebc7bb47f98312061c7bd427d831205fc7f742638f9e47cc3d74241801603dc0058f9d0482399c1318ee10ff209f47eb895d055a036401982df04ba025c3fe8f6692bb0dd481c427d801640b44ae800b205a09041318ee10ff209f47334d798d461a843944d758b7a178a13ec0f3032a0de40e082ad01b231ac80380f31b32365416f827d04f216da48dc2a124251fe61208e6704c63b8406c8033205a3e740059041053e0c4c0c48ca50f561df43b88097013201dc12e845f08261fe407b8fd7123606b41b4859905be35be06984c49aab03cc26286a10b6d1fe600580f31f3a40b41318ee10482399c0199041053e0364652877d012e09740c4831300be02443fc82df06fe359419592c9117224d43ef81b1090a03523fcc0f320820624189829f00be033c157904d0ff235940e083470e5e16c482547f9a0820624189829f01221fe496491b9243e1f7c1218d55002614a40b44d6b8b6207026b2c3691691355607980cf055e4134248904b0b62434c0e08749224d098e1208e6704c6002c458822f200d34e62b48728994b0c4c14f839b115a1bc400982428de30c4c0c4816284c7002c7ce82411cce22c480380371ece061c07f8d09084e4122120cf9d0016098c3788fd720723b8406d80ef205a09048208375055a0b7c12e8ca5200e02fc0a78f2f1ece00ec3fe8096994b3b8406d902d18d62576150869f2099090614f824118d63cbc803814f017d1bc63789038848303f414f831303122ddc0b181c703961ec480392b70096257412046f198563cbc81687cb200e072c5bb8add2081098e0058f9d205a1bc47eb903904c632948204d33869a0352643c2ad190d0b3e0ce87bc83f3072c11f82cf03f13416266912c923705fc48d4cc9872a0ff2657c68301a932961ba80ef055a0b7c12e80670122222c0238b3d029e02248038f2f1ece072c02080fd00c2329405a823f0f9e10b4217875d208a0e548214ca59ece3cbc07e9049055a05fc0338d4d2096321e0ce85fc84c70c4c14f817f00ce222c023814f1e5e03f41c781c70396401c13d81fe8017098c005906698ff01641f54bbb835a02643dac77f0f69002e131800b20a921ce62a83ee8ff70a5c2fb86788f7b0aec87447a38b8e19223c7c7970f01027632d86488017098c7d5809d026a002c0e782970f1e09841318cc9195e1e8c01f8e8511f241fa04ec2631f56002c0e782970f1e098411f92b70f0a1f443dc80dd0126018c1318cc902fe32bc0d692870f46027401f8599090a117c83f8e8501e210bc262478f84c63eac1318ef11992002c1318d391d0a1e3c07582250ff51e3e3de8f38859342cc24890b084c70b24131878f20623e9c8288ee917763f840bf80db10e639e468280331ede03fc1148ada90e73ba4818829d1fc2036c6359011009632947749031053a3e9c7f080db18d640440258f35007621cc818829d02fe073c07e838f062a0ce46aa91c5247e3dba635c265190d2eee7d38ee915ba39e406c80331ede061c1148d33028241da3d1c03301b231fa3c7c26300161e3c3d182971f423b2c0e78261047e1f3c927822716251e8e63587a31775356617183168f470a5c0e787a3006632ba3d1c0e3044a3b1409e87a3173601f2635cc6b1ce235647b48135026e497c7984d5998d63da41138d589ac3) (q (ReplayFast.packedGroup 6 0x1a5a057c24100320e140578add20a90e1682a87cb0446402a057c0191f42040405a82411ed241643d787a522fa08340e4900b0f960c0a00cc101016602d4120800b039e006406f80d9015e3e4c7658cef07ee0e1478a43f799de3d3407d8b13231648fa057c1010032036406f80b501ae090400580af1da60fdc33b8ef71de206541bc8cc68cef073c4ae43f784523af401a87cd0ee22e6c03d40af8202006406f80b501ae090400580af045219dc3c38fe9055a0dd459e8fcb006e0fda3c3c04f06f2065493689ad04fe343a33bc0af0202006406f8241039e02d41fd8fef0626090c3e791f30f5e3d621fdc1cf070b339493640af82020064120800b015e08a406f80b5070a3c7c01a83f7855a0fdc3d4807a87ef109420f8ff51ffa2b8c3ab438581ae0e121c7cc5507d50e16156819506f2070434f86a1095e191c47580d4815f00641208101016a002c057822107f6073c18982430f9e47cc3d788b11ebd02be0808019048202bc005437f870a0dfc394427d839e0c4c13e40af816a02bc1c780fd006a0fdc7bd83fb016619dc0299095084a342233bc0b501ae0294053825d08f607e42f0909487ef073c031831304861f3c92191f3249e1d7403d87af243a0e4c20983f70be63e141fcc49508210e3e6188f0c80330404120800b0032392c06b838f1d96036c7c98fab073f1f2c0a8808d1f2e10b41328fb50bf2088c43c438f8fba0e3a00cc10101ae090400583f9003219dc1cf867318561e1a3c2c4cd09f119de00c86771d0a0ab41ba8b3d1cb6088c6714677816a02cc6bf81cf1eee03fc3cc42818502311a00cc0d70cee00641cfce2901b639441cf8e40803300643c287879de2036c7f447858032035c1cf8f7680330ab40e780b501ae018c1ba8add05be2bdc12e80fd047e1f3c95b879723e6006406d8af91d8900663c280af1da600ec04f811900320ee48a78ff48cef1e1c7188e8501ae02d405987a11ca20ab41ba8b3d1c8219dc72d47a186f203f415681cf1c821e8416f478781ae1e1c3fe815715c91ff602382ad039e02cc05a80d706ea2cf416f825d050208fc3e791f30ffa33841118f5e8ffb073c05a82ad01ae0b7c12e823f0f9e022405987fd097a1a7c3238a8703522b0a3fed1f319e91e1e03382ad032a03541bc80470382129c05343f98202090400587fd07f223c463d87871c52036c72847878ce61e1a478c7fd0482040405a800b11e2073c748831304861f4496487cf249e336410a8b4906d2088c2fb8e5b1d420abc59e4cd9a43a17dc6c448f19afe41ec3c3c7871eed0fe63fe800b048204041fc887f98563a121fcc0b50ce60fe23fec241039e0404478887f0ffa330e57b80fd087e31ee77b80db1fdd2bde78f80db1d791ff60e780af01ae018c02380890ffa3cec84e80fd229e10b484a8d35213121fe1208d91048221fc08048f19d222ddc718487f816a0fe43e58151125e1ff4111901a8ffb073c3c388f087f3073c7488e4106261ebc944824284fb21fc12141018482002c080827d0ffa0fe482a48dd8d1a1cea1fcc2291f423da446e83f91dc926b60ca8cc691bb3da407f818706ea0ab459e8cd920151ff6080824104fa08a482c82a31f4206248c48f688f57072457b898c84fb04047d0800b1ce209f482a82ad01de0dd433987ab05be3da47988ee504ba061c07f803b18f51eae3398f3101de2b747ed8f69008e02246ae905e84fb002c0808e71048241643d590551f4219cc79880fd0312088c805827d15751eae0809059001639c4120905501de3e843398f310f563b9401d87fd11ba0b7c12e80970f0247cc3d78f6891bb0abc4d688218cb6191a3fecfa106d20e047ed88211ed11eae3398f3101fa06240778697808e022413ecf691a32417a080c2410016040413e86970ffa1a5c15687ab04423e5c7d5837516791eae34b8fab055a0dd459e87ab1f2d1a5e1148cc30d2e2372661c6970f56330a3d4c7cd0ee11a5e34b8187053a1f343b8898d00ea00cc7628375055a2cf47af469784521a5c3d448dd853a1f343b888dc8f530a743e6877100ea30c40198ec48d2f08a414e87a90ee2073c456823f04ba347468f86971e71347e07491609a3b1ea43b8829d039e22b411f825d01d20ab41ba82de8f5308a44c680750006330c07482ad053a073c1ba8b3d05be097411f87a91ebd330e458901884fb040413e800b0482330c3fec2290ffa3b2a661ccef1a761dc44c68cc299df0884661c8b11f2d32963a385870e7d31c603b8c6da28e026213ec101048208a413e4c6396ee3c9a478cb771e191ff60198d5084fb002c120827d02011fe632f86488f5733bc4c64697806a354213ec29d039e1a5c7bd831304861f3c921898d00ea3d7c019827c8d2f1fe414e918887f722c480d427d91623b12080c2410016040413e8e4b07f63d32265c6970e750fee26580ef055a0a740e7809300c60fec16f825d047e1f3c90f91f3255212143d587631f2604ac78a47c589221a7c7dd47ab81de019c15687a3832a0352265c18109963e4a3b1cfab0ce703bc33944cb95ba3eaa1fdc3751f5509f607b83fb1c823a14156829d039e09f2133c26725510fee26583fa8b87196c3d144cb8f560a740e784cb0f8a170c0ce8f7701fe3fa48458d4d2119170e3d5806709960ab414e81cf0126018c06a848510b64aa43d9921f047e) (ReplayFast.packedGroup 6 0x378e37487329baf03cc3d14dd381e637460cb80d49b9f0aa41368dcd83ae094a67fc0ed19fd372602580869147228c4424dc78b7e178a1cfc39f07f9371675f81411d4d370e035850a9b83128c39d475f8ebe100a6dec2611b7936fe02a81249b7b025c89b87ec9b77061c07f81629b730ab416f4db790b2225a693c0431a4d36ce318867a9b5f0acc06a4dada20e436c6d4c65f0c89369e8668ebc9b4b108c27385228f2b108c273879500ed368e07d80ff1d511e563ca81189b3f0e5c3ac87729b3301848cf4d9781f6061c63987ad02c5364e02c802e9b23072c13287ec9b13173c3694d7f891e17d41ff4d09893634226bec18123ea04c26b5c325223535962ac85a110aa20cc20b84f09abb18d419c8235064d02a607480a89aa344844044d3b86920b941934d358aca1ca268fc56509f104a60818172824704a400e81229a3b133c27c4d19856a443a687c65b0e5134261d484109a070bcc35c85e287e7198c39443e987d200841f94cf58e961ca2677c3a307d5339e41c889699cb15c42a985a299c7158426784fa99c3133c27f4cd98cde1cc2663c3e109fd330e1ed8c7b899a13f2635c81110de18da1d2c6cd0bd617a402c83a507d5318e26684fa97372e6c2754c5f8b8e190a623c339065130ee2b1844f0a8d30c642a85a09833172c0174b9b907222348944b8b906a13aa5bdc6e522512dde159836695c72b8c1784af78b9617240174ae38d5e44a256ec4cf0a8d2b0e26a8548950f0b4c6734a2386661ca24aec68f01a924b6437881091e3092c322489b8e161aac894488b84960c9a43fc1d704a921e694d9128908f211c40ec88922511ff624b87dd898603523e6c063104a483c8be9213001e083a3e2c0950916216a3dac01d03fd1ebe2b1854c8f53014c05347a180aa08123bec7a1030e1df23d0c7a11e96063c7d947a1831a06240c88f508f3303d46b5477d831606247bf476987fe1d7e16180788d43065c07a82d68d2f018444d90f7026519de01d806101b6025c0958541a38a1df2296c29906d60d0a21fc6e1040910d601c80e10462109403c43fb8b9a190a1ddc0dd08c600fc04d43ab807210641ff839f858601da1c2c047014d0c56011817484fb163426a854684cf150485c4241812e1ed40d640af831a48fa052c4d50abe16042a340718206064c0b9406f81ba482c3d2401984be317a005c00b003201bc8168f6900e23064738407180e23f6c82a86731e62051482f4071826a3e8482a80bf201623e482d804501de0e140e4809100c619cc56e8f31011a416407e842d054641742fc8395086a083a037c019001602bc12080d704ce01c406f806f01b20e7c7698fe91f260c54027829d04fa3fbc1568375167a3f2c05280a704ba11ec0fc85e11fe909f614e827c873f1d7c681829d07f5099e1208019026a002c133839f1c963e4c03380db11163b2a1cfc267048202bc00c800b073e0eac742824101ae1a5c00c43ab8ce639447208673027e3a721cfc29d039e018c29683ab026a23e405f806701ae024c4458af72306023466180fd00620ab41ba82df04ba1a7c35084b3047e191c2f887cf1496288c501875d077606947fa426784ce0e7c43f4267873e099c00c439f848202bc21f80d71c9620741cf8eca887f090405980d7015e073c00c813500160e0421f8c2b1c8230ec07f8676887f10fc7208f0d15ba2ddc7bd443f81fe10fc3b48add1d3a04ec71847699e7604ec84e4677853a073c748831316f5099e8458f3902763dda120c2670482006433b8f590282400235fc5d5125919de0a4813d1f110de62ff86d2862b0c547ac81431e190c5609c813d1e3d099e0578019026a002c1bc83150d7e03cc0678195032e3ebc7a68fb90f8a0a740e78063012606341334379801603cc0578019026a0de461d8019015e090433b8f7b0282427233bc1cf053a0c4c12187cf249e08a45894379853a073c1bc86768ec7175c3694677870219dc83d475f8ebe04e40a38f888ebf3c340a08f468d7f03cc0dd447f819e06ea120c0af001611fc1208e851c9603dc14e81cf0d7e3a44156837505be1a7c12e8ea1047e17dc3e7924f04291afe35f8e408a5b394471881371c8109060578019001609043b1852c848304d407787c1053a073c12043ab9e723fa40a2908a848304d405f80ef00ce222c046842d04820eac643850a8d2f04d43e0452d9f263c5409b8f4c88ff02bc14e81cf003204d400580f308fe30ac725869703760a740e78063012605f40ca81971d22390474f831301fe1d7c296447f88fe38c4720813b1d3911fe23f81350ed23eaa23fc13501e611fc3b4c0f3070206fc25e808c8d2f0de4748867786262e2c6b2447f9b220de461d43ab9dee31ac80d4241887e318c07e8c6b1d7904061d683ab0da502be00c80af1cce1da47b340af801602bc3399038815f006479780af1fae04dc7b340af8016006409a80bf200e3cbc7ce81cb16ee410456e90388033002c120810101ae02d400c8db11b663e840578e7101be03647ed8ee50d2e013c114926d19720a0413f827b06fe11fc80581950ced1a5e7d086971162402a34bcf31006a07241108697055a06543ab905d083e17e403d8787a29a083a34bc2210cef072482c8f6907ef1ebc8c5820c815f006408080b301ae002c0578fdb01b63b941fb867320a90fde7d08f3101fa)))) (q (q (ReplayFast.packedGroup 6 0x389c060801b014e430c4614d1580ce01ac71f813b021e433a18ac06700d638fc07d83151c92061c68a9136a29301ac671850b0b0244ec488c9110a36245289bc03b023144b63cb87aca2170324011910aa21b019c0358e3f0192008c0c681871d1e3924885c31d02e539de013801b0aca39da3c7c03b01b61e3a884c06b00d2182a735c297053a39aa879c269013542be2bc88530f4d428e00991e8a1431b3428650878ada1432810c7eb05e9233e467856d1b8538be2128427214123ce0e78b5c919f233c20f8e2f11e6233c8438751025a104c03580690b5616c48518f87208e3ffc70380df027a1094850908d0e5240844409074a04301ac01290f3204200dc0358069208e08a403a8771236a1a7c85785f71f5543fe14e921ca1e709e443a50a3884e233a3d5c2210f55421e3a8841300d642b48438423214643cc87f85b8a20b06348c450ff829a41ca73bc56707d5233e035806900ce43fc882841b1cca39dc34f860d1d3617dc4674e7780ce01ac0348e651cee089c459510580d6019c74c9105082e3a5a882c413004e006c1f6806700d239a40358e990bf23f8446751038182006c0534fbb843e3eea880c4cd1a3d39de03580671cee106c73d50e980ce43a453250ff896e23ca87dc02700361b8c37083eea1e7009c00d847709ee0faa396c72d14b943a6066806900ce009c6478085810a2a0a738c5551ce13b167629282923b009c00d83ef0cd20faa479c8f312393a0620b8e80a1b315a43c250cf82aa22aa717d0d900ce01ac8678e2e923b44ec49086171239436620f90d8a1bb1d34891491d8c3a247286cc41b00ce38ca6b2c823241e43d4909800d247d23ce86c859911e601ac0338d651d31436689d90dc9acb44ec86e88f3082644ec06680c100d2019c7518e69098a105c2fc845f1d2e11b474e84411252359486c83e11225437e2e285eaa1b3185c30e8922a1ab1b3428450858f8a1dc2780c2a3231123ce86a908500d6107c21388f321b23ffa479c0df084a109c20980cd018201ac0348f87208e428409e8229098a117c23d8f01006601d43b9877f10f6008c00d812704ba01ac00d802507c2081c4799020a1bb146c46b4f4b8ea63d2a86cc14d2035435620f90d488830e6424380cd019217cc72b85970a52110420250d580d6433e2138f44a18715a4631508580d6109c8424f739ee604f47f25085883e42121f9c6e107e53c760358f5702723c7284cc4cd198f15a466350958dca1cc2846c0270036199433183ec8883387c220507b867644c2839c0230036047a838c399088141b60c391d6862b032418a478f81321e3c08c50678cca196c22b4769802e00143b4505d8cc617a21e3c3c7205b20543b94125824a06f4033902ca0b71dc48d683fca0b319ac39443ab872a0eaa82ac06b0a11410e06680c900d6410c2cb505180d6412e2668508a087135428450419d0e04fc71d502d9e1240b47168067206304dc71d502d9e12019c7274f09a05a04f40a18f08a05b3c6409c8f528fff1ffc10a501b819203040de4857a242215a72bc06b00d21a1c306491f844e395a48ec91f1fc2247280cc34f20230cc41c64f4d9e9a22aa805ce512505401e0348ffd86be3fd617283049fdf0894110900c9fc301ac0348fdb8b8a182a720c7211c813f5e31f86410c0d14b60c1852c9f9704048684fbb852e2d723b3c767041d3ee612d82551f6b0b947d9c33306513ebe1ca841507f93eae0e48fa7854a083a7d0c04701ca021a46ec74511b93e763498f978b9a181a7c9c4731f1b0e8c22a4dbd81fa0592416c4430cf2214441647b1862609843d881630006004c6de47b18f62472495b8783114a001404b4f8b8a6205a27c2c191054e4b626dec2951b791e260c387889eff135c1d886d29ef7007c08f4f778a86436a7b7c29d04293da60c681329ecf158c224827c9ebf03940444e9f9d3e19e2424c86f10913d6643487e09a770cc469d493d93aa24f40898a2a9ea312dc1f64f4d916a044c46148f39e9a23940f888f29e9b07dc0f988da9e971c1c19887289e871a1c39d4f3d899a1b4a3aac75521f5340e024808a89db0f0468184ed0d6e1aec2f187e705e1340e41b883b10be1fac6814e5b8d5a1abc72d4f3b89aa151c684850c9e7306546d744e18d6e13842f14d198b8e170c68c86429e6b113c2414f318b8a17a2677c5eb0bd201646774f2f8aa615c429a4f27879a0f7c017423d803a08f278ac05301593bde8418e8b08324222748c6dd1d213bc643886b309d53ba61ed84308f0f1e1c03c4e678ca2399a772cdb70b453b8635e8edb907213a2769c67f0d493b2e1788ec58fd6223c89447e790be1f9a750c56518c53a7e42892869d2343bc56f4e79910e1f8c56f4e71899213aa733c5bf047210ec31b4e5b89d60bc4728c7eb1075392e01980748e871d0c8914e41887e0a3a714c86f0c6938862e286d2925b24b431a4e1b8b0e16e270bc5710a6d384e26a854c9c1f00cc03b914710f5382e19a82d907212e2e5c587649c13339c2744e058562077410e4dff884a08bc2f08a948f771eec9734df9855637ca54fcaab153e0efc54741e383c607943694df78da6079487e4df383aa0872223c4870732101470f84469be303cc1c082de9bdf122c1cc85fb080937ae22b845d0ac62b0a6f4c0950912216a6f3c2a30322484a6f2c1410261) (q (ReplayFast.packedGroup 6 0x3cf636c8f3ca08f0ad43524f8b8206049a7c0c19303813cf637d864f1e7913ae27586bb05e13cf62df8c6a9e6b1be43728878961b1bfc37d8b0c9cdf143c2888b1c905b122c41647b185321ec2120c0db048135360c28d4c9383037c4e04e6d81c639ba48ec0db1239390638e8e409c3713542834de780c6379a34bc18f0d2d0fde15183f69a8b089c6a240f381e63e02705c64f1cd91d5633087549baf03f489b4dc7807a43ca68cc7251a3134a60c58f8a9a43158c79a4d1b8dc63cf2686c2ad1bad1d1e3a38e1a935b039c4d648a5853e2292450c0e31141227e245889e913b121c44e48938066224a4d9c19b1365110e0cd84429a171d4c7054ca18c9e371a62dc0eb014d1e660cb8798850303ac1404a8381ce316a095c061025521ee06c887a8c1f02443818705012a34848838d1b012634345a28d0b194234a4363860e94ef1c1c01287030196096c01180c9228a459c0338a1d137203fc0358a77004e1c14066845d1506121c874806914760a5c0c380b12452406e91891e89f0f1d247c34c5f8cba317a18dc2b306351d363a690e09e871d147a14f5f808e3d7a133c19b04cd32e60278cb89fe718f488e47d585621f527eac5fb0ecd3f2635b85389f77129415a80d48c1f17ec30788d09f4f0b9417e4f8786aa449a6c6c029003a08121cfcd8d000200441cf4f81870207027b7c6cf0c153d5e2e3865d0bd53c7609e8f009d3703843b34e998da20c0274ad18700ed1da61ca84008ecf1da43b34e89894a067439c85969d0b073c7b74e8189aa163c2824e7f8b1e2b0a73bc055024d39b61e18dc6927724ec49c85151285392679f8e3d9fee3e0433b8efa9c770f0c1e08a8c8f7b019c07287bc9c5f462c098438581ca0e12101c1d70405389e26785489bd3066c0944ddb8da631546dbc5d1005d35560ee91189383061c09e8dda936712742a18596932f265c6aa89b303ea27026aac1f103e627524cbc997135207dc4cc4c778cce0b7a467c021023d1d561258288838706f43aa81ba813317ec7d3405d919e026402e841f00ce043c72184151c7a070c6e180671c86043c2d881551c6e05144554c698ad213fa4b0c555099213a2490c731217a44a248ec03b177524460e48fba8b6736dc2d444438a8605d2220c6c30a190c6e18d910e838b06040e243b783fe17ba18ac1ad030203ec4b0405d8132107c02e41c38826009c00d831520a20faa02ec8cf00ba043c0e18e490826033406084c5062b430c89d89110a1e145449041c3827631a202ec1c300ce233c087805d219d07160718d9880bb017472481c5060e406a0e2c0c11c9207120e1c067119e03240608135026e394c18a83b71c92070a1dbc10f203616d42808e26862b019c46781371ca604d406480c1062a06f21c1c6d106090c5620988cf021e017403381371ca631d45428e77076e0e0c1be83150e510ede03388cf026a04dc72980c9018206ea18acc6312390176467806700ba0c5409c813b1d0d0c5604c80671c7610747bc405d8132019c02e83b71d0101764678067076e38ec07d80691cc631740b080991d2a389401d8d5508be11b423b8e85090e0e6418a805d0f3e02bc63b8e7f031e061c7448e47221635e42208e750bf2089c473405d811e01a40338e63019601740128e030efe1d642d98443039239b43148e5904aa0974136809b01ba39d263bc3b700ce233c1868e3a862b355422f88cf00ce0edc74a8e25007638ec07d8e491c9e060463b83149aab233c0878413019a0304013801b1d350ede20f8098861b03ec91f4099919e0c3404c8067021e0564724901a861b026418688cf00d60edc6aa842720e935567178099119e0c3474c810f08263c74213813901c20324035806900ba411c6aa90a9052e245c1bb87710f3237a48564f1d804e006c768c46d219a338c1f54e9b898a3a841f54de9831e37a274cc06b084e3e1a74ac0c1003649ca737c269012d39960c7923e9c5f0c340358e2e9c9316c46e14e2783723d326aac0e100d601a47c3904721361efe112829722090ede6aa83b70f7d3556209806b211a38ba3dfc06b00ce29dc0878413019a0304013801b1c4e38bc2628d5507d60fb42da84fb0d9a17ac13c87be9c4f0e0406480c1096e070268ac18d1e010ede209806b21f6389a04cc30d119e345404c910300d6392204cc06b1eae03ec0348fd5021e3c7401a841300ba009c00d8ed1011e03647328781012e026412e845f0f7e3f244c681c90ee61d648a183b702323fcc26f83ea9ccb01ac76880d900d23f540878f1d006a490c11480749c93109423d8ff29c7f137c08c4e27884a37d26cbc06b0036009421f8d689a2b0c34467814318d3043c03390ce8f7f006c3df430d80ce01ac467830d1d0516ce04981cf0eb10d1e01d831581b60262186c06b00ce3a64033806b1c7e104c06480c1004e006c09d831509be143c27385151d2a0fac68a83470ace07040de830d12410d1e48e806700d631a453b83470e520e0c87185b31b850d1e033806b1c7e03ec0348e65019a032c064802306fa443491f879f0f4a487c19f917d1b2e39240b9910b06220c847478e6f05460d1c0e78243042a1cac33886290be61a6474d4d9780ce01ac71f80fb247e1e7c3bf802700360fac22f8d9708f6389a6cbc03b1b2e027c188825d066d0c56033806b1c7e04ec0879149062a) (ReplayFast.packedGroup 6 0x1b4c6dbc5cf1b6d311e32b92788a6f44a44438885108a42ec623853691471b9445152798db207dc3b2885d90ba448417a82ef021e1ae493c84fe9603195c3278b00a4ff14442ac86d90d6a17848e8527d8e8a1a1c7a19219990e1a927d3c745224d2ad617292191f4d2a865508557156949ee1769216a4f30ed42f14cf58cca33d26fbc7071bee485a93bc50f07822582714c8110b7e38a293ad13521e335441784cdb80d6336a235c43b08d52bbe3108ae695db2bb45774e0b8df61b6c8788e0aa4e3141c28484a10b2d49b62f4805903fd42f689490bd0e6549ae28e8bb4a4d30344262526789ae101c1d94f358dae3cd2618c553186214d2932c49d08b1498e26b86d2a4bf0ef42879133a266258292ecf270bd1496e18586f4858f355417d832685830b1c16087de8e6321c44538730a4af1be437d8c369de315642d0885510663bc239bc871114e1cda92ac4d50da5494624e8456a48315b42d05231876a417288bc1d7248139be28c91c28bdb17142f64e218812181a70bc56d0e7d2f8633190de97b3198c2f5483797c22f62417c4c90876143c1de84e908d620bc41b4bf5a22e44a25edc01f005a0faa5eccbdb0ab6154c5ec4bdb97b6155c5fa489b8dc2388243cc6fb24611ad644d87eb05de1ad435788789827132470b4bb19762185c30c8a8e978b2f144b94c038a22145428c896a97632ec43118aac978b144c28b8bc4972b300c28d8bb6970b15642aa8c12930b26145ca4b37858a0db24c5c98b163a2cdc2878b2c9317262c737851b1629262e58b85151651261628d8b8492e7262c4b9850f13094936923832697f3154c5fc52498652491e17582ed005d404e7e6836b202544ae36e912a9137223c44d46378c6e120a920c2a904a948f644a8843097d378e3728eca9abb17043388d5d1bc548ee91d86510ca62bc291dcb010cb22fc291cc1f105dd48d615c860aa46743b40ff52318df21bf460e51d18dfa4742916c871100e0dc2915c707005e0bac6ed51ab9a760d248d550ad8746116a355d0ad0d561ad476552298ad213e2913c4cd0a09288e3338a22a44b198c2f852098e0e482268ec5611a392f9e15586a497c72f8c2ab855317cd2f8e609855b17c5488e2e886d2a44307dc0fa8a66a43b29142a98a3ca437187c53752199aaa0c9a90bd0fd06520acc12a50ad8dae42b290ac6e30cca15a47a552118dae21e2906c9fb0aa627f2905c6cf064d48261728d1aa40f293c902c61f1361480e2b084cf09f2338c1d1805707d945a68b486110c3a284a8b4d169142148061d19184a15b339c3b286af215947fe3318f30a3f7339c3738a52a3f3069c4a14ca18fce32828fbd1f70ab6187450751f78c3a28228fac2e506b60c9a8f8ca250ab629128f7ca410ab628828f6c55b13ed479e520861f134d27364e9855b139947962b084cf23bb016402a84fe988f44c40ae8c46876f198c1db4bfb858a43225efcbfb0aae2f7a5eec6510c9e2f72879d0f304a945ce8b98a269db7194476d51d385ca0cba8b9c55314513b6e319917323a5218676d8860964315542ae8b20a3b7214441250f38b9643ca8ecc50f078213a25f2c5550aba2f928ebc05907dd47563738ce6a3a719c43748730a3a3132470451cd9c36441c28551cb8aaa156451a4b2f8aaa156459751c7892611625f0c5550aba15645f051c3822613aa432c86510492b5e327865315ad30662f885eb07ca30623f3c7e705e9470637c86e519cd46fe17283008e9f1d3c3524e098db638228ded123148946ee2598a16a36f03ec0e251b18ab2274a8d5cd551f4d4696368832ea34314446735021a0421c2a437c81110de18ca576c64f15d90ede0168021076d18ce2e086710c65467e35282ab233b03dc16f4beb893e035257ec33105ca0d241944aef95fa195c32a8aee95fb2bf432c8bea95db194c3288aeca08f411c12a43b787620e8c1db519ba336286c2ad8a28a33715742ac8a1ea32f0144053519381d60a32431c86110c61fac41c919305e5396e28884eb9cb613aa8cac289051a014462d51938d7613ba8c7c6510c9e2fb28c6c49322aa115a881c34f220546162498456a2ff13542824ce78dba21e2278cce709e145ee1d4849b08ad45e637d8651219145d63388de2a2e30d74193516fa23a05d28b6c56908da124c27c84d1099e1172511c707144545ae38086d2a2d3188c30b8ac68b671be42d9481d8d5a1f923f8c7f10dca20728b3c6d70db22cfa8b0c0710b71241602e890491ef1b5c36e88f6a2bf06641b34c31908a30c28aec0f101113f2626b802e90934a9489446ef82261bba3b6c30f1abd1aa63b68d588d4f20e443046378952117229ccfc90d4e1aa431b88490a713f2644a8c6b10863f228abc45d22ab0ec41d185e8a08f0aa48234f2f83ca075c2f548478dca14444238f2ea29b13640174bc38a2214545e1512fa25e1cca275d129110e1f8c41984ea9eff127c7bf845ca2930d7417f514582262512797c4c91e5d44de26c86d2a23b136428651198d9a0432886c4d90219442e02c820499eb1b7c67a510580420812881c7450e7d228e451912897371b945cd50f383ae17ba874c3e5219f07f42f750ada2420bc2854c6d70db62cb284dc19301a935f60308d7c98d71bec635508d8a1e144450b50758a1e14445e648bf80ba22fa728c4f11ca20bd2483c05d120d))) (q (ReplayFast.packedGroup 6 0x4dde01583eca34706048d1923ea6eb0a541685373809608140ff93718cd617a29b7ca19141e15c45064c21984230142888c2ca6db03dc9b5c42d01114da62fb8fab0f8e219c31253678f9a0ffc9b2c011002e2d729b1ca07148e069c4a251dba3b619e29b0c4910b414cce32e933291ff199c47f41f98c5a07e29afc44f0f5d160e2c184930a8d4d763438606840f01644358206a6b701641035253881217148ff8be107be494c30553598b9e103430553578d9a15242a683b124a14d5624e8454a6a71b4428353518b9a18229a7c4930d06190a9a6c1b106a608ea9a5c4d90a110cae198832b071a064c3465285866a0b64942534980b24b4a714c6d91c513a6e14b8e9aa68f19348c7864317e330bc32a8bf092831a844a05345832603d48a05343872e01143b051a7832a469a981c03501fa037c0b2930300ed4d060c7830ca67f12347d7533d81e2019c0ce82d6a6770ac406a5339890e0e641fe4c7181fa05fc0b247958846118c63841e584ae094c0f2864286f700d43ca437386f60dcc3945337831e04ca2a0c3470a8204aa99ac0eb092611c4053802108a94cce2e38644a6631a043525325a64a201a997c6810c89389e2b08e269c2f385c2d1532d8672385a74ac0e100f1176e06f812b006a3a520fcc5db03f14cae2e688f0a653156472d5327a64e0c126f1c2e31bc5169e44688590352169a993c33911454c963f7932292031bfc37d8900a6470b8c18c532187b6417298fc6cf06014c7673185fb1d054c6e333875305b21a9297dc6cf0609222e199888a91e3198447852ef8cc60f6c79851cb8c0a2eb2736c03b1cd945ce32d92ee86c31d141b050e9a39645ca6e3c66d21d11ef60ce87bc8eab0ccc3aa4d2181ba371a4d6c65f1a410a2e06d828a86ef0ddc4d64f098abe3c228b3c66b25f52dc637c8b7097031be45c04d658dba459a639c13b18e52d861538b6096d701846b240998bf62dac04c506d812241b2278c6db09e148667a1868724321cf298cd27d0e79257602b83ea8d1b03d4930458b8d1a25721acc58b11b90d5e1ac835701a943c687892ba978716045e18bb30a362ffa98bcfcd1e523b7433b8f60a62b01340454f019c9a3e647d88f9f1e9e088478053138a124af42835311a51e44da987c507261b1b4417f530b881e1a2430353098b920f4c2f447b181ba1ec2983c5f10bd617241f551d18aaa47428d4d1a901614c1636782fea60746e43b95301899213ba97fc56d0b714bf600d802707d540a60ce8366945f40745179028a5f7172c0fd85eaa5f34a8c30492f78cfe1a2c12d417b832605ea97acd6f04b54abe22c80b0a25f49a42cb5031851e0a44169825a9eb30cec8978ade9e1316045614e2d9e12393c8188e2c938b08e49578f590c6924c6532893113894bce17192e0a56f07c495b4b818dfe1bec5c04b718dfa1bfc5b852f187a6134427f52ef8cfe1912976c6af0fc94bae11a8d58a5d30cec95b50a586722cda84bd0a5212d4b960ce8328a5c71c6c35252df8e0a4b7a970c33b063128be3979026841329940588209145d429e22b85c919dd4296852872f214d4b7e9479254a5bb0edc22b52db85520abc322529f8b8e198c86f867f1b9e1912934c0c324d149b62e385eb253e466602c85e8a303198c7694bc19762144428a8bc10c322a4a52ec0cf233124c68c0893104c229720ecc6cf03b249b26b7c0c51add4b660cc817a8f6b00a43da52d7a22617a296ad0491d3a089483b52d3874600ba959c3a3219530a628892b2905f30444178c28986f30dc7908e33027a3c3a968c67b10062002967c00d10b54b3616c8290986f30dc72181431eb530de09b81391ca520be61b8bd717e620bc60f472d8566096a104c70304121cb2964cc8f01610ebe1d784548ed71dac177452f8fde4a442978318a1531b7485452c786020bfc961c2b704394b0615d8698a57f3ea41b58f94a57b128420852bb86760dba95bcb371aa22b7a952c5c70cc6317c32481d72549251e1898946a0fb41f495ad08f0e5e42428dbc095091646da950d2a10d493fbe94786d2905b18c4416421f843e39647f79004a567146c5a852af83e22b7a953c0c501860d9a952c6490d0a094a94fc5c70c924aac2f5528f85ce4a7a699c069019634ca57dcaeb15f6143c57a421f843e4a3a950c49909894a7e174802ea53b125c2624bad857208724b5c96b12d2147c5d6496b8a3214444b550bd8dca42f2490c6e5124149ae36d90ef8ab22b7c32890ee978b0c3c0b04973978a25cc9358c00905f1944417421f8456087c731529b8d42142a94ccf27173f136417486d2972b4a6c94c8b949733141c28584d708212e1e7448304930b26145c68b990a1e2e7a4c2c9850a2a14445c3529b97ae30442878c28a53314542888bc6a52f41f4834836b1fd54a3e8178fef1ce90e7e032839ea517041408386d297bf2f7c81782291ce93bc636d8ef08767135c1d946a995be0cec3544c318ae230c2699c0c906ce0c0a5f2c5890a192f7e11382311cc50d2e1a58d3295cf2f945ef49598036009c033806b07e210c24abc9590a2a14644ab495995ce14844ac49839306145428c897093072ecc2908982a5130c3c18047dd895e1f7225cc5871e850d861b0868f224d129e25c84a701a94a163a9838c8a6f1b942b88536a5031d4c16a8390a47b1bec2ab923ca4f3) (q (ReplayFast.packedGroup 6 0x312c0c0923f0f4a45f402281eb043a314c2fb82231f5507ae3608e20808b03e416c82db003a43ec622813505a6026c1df8c4b030248fc87a869f00c21b846c68c4f00561b0436f86e307de319402285e116322f345d78a95121207ac30c876126862f241dc8c6f0c0e2ea43ab8471285631021dfc69f18fa1b846c68c4f003a43ec01580230e2a1b7c37186a118f21cec1df83ef18ca17845e78bcd152a1cbc30c8c6108822f221dfc0230d8a12b468682ff029a0efa9e5cc0518e943ee8c18c569beb1b7c03b8079026a08bc3b643bf8d8a1b0c1df819302190efe25e81c08137026c1df90fb1bea106c6fd50fb8d820efc34f860708261b8439086e30cce43ec1f4847b15921b143618305190e143262ec6e10e421b8c1478e4123ad2b267028df9051d0efe1698757279e026c20982d9077e319462b8c9d00ae4f2a1dfc2d30eae109c0be809b05b20efa04dc4250842105c70382d305b2199c9e7869f0eae2b2404d8c578dbe0c3c62e4ac998fa1b8436086df04e209ec62b8645189e1784a168c6f0c622b243118c2ea85b11c48bd43bf981233e41df81309c8300b40108e4098131b7c09a830f1bb90efe209825d084e0efc65894291bf50efe3cf877f01b24e1a04dc13502fa4f3c1df81310136109462043bf884a311204dc03f076a4f3c20986e10dbe1b8c16d825d0f3e1dfca15809b077a0efc6048623153d026e04d887b01b6312c0d9878aa8571e94428879f0efe0344035871f05a6199c12e845f0906026c43d869f1a120ea405a80b701b631f42f98679189618a435081931bd54f3e20982db011201349e78c051bf54f3e12e82d308260b6c210808900923d7c3ab8cb119ae4f3c67c86771a9150a60298c9c9b670a846d954278cfe4d4272cd4270452088c72c5427a00a08bc7315425865a06641935423836616e229dc19b0a7605da8a2d14513b907660ec8200a84303ac23e929ca83f15644d15003860a0b9419b4e61821205ca48fce612006247aa0ec5e1175d3986116822f0446398296dc65b25b61a14352541b81de50660268088a82f33bc1f4523d8ca248f2a0ac4290bd14d76366935ca82710ec79e5411861e0bfa9c9c3db0f09189e01986272726219c3bd50f185c643c2a07c71b2245400e1148231045e400aa06d14f26e5502e33186a49cab3ab42f08eb8923f247c72a54098d3e1832778c4d50a9d30663348c1898533bc4614850f22462d62a03c9e90ab2279226dc02b09b61ebc9bc8546a80b28c42ac8a44a8071564515540193ce15544f249b78e0226da9ffc9e70aa627a29fec02f02e24922478c5c70056092c17688f10b860cb424f817108a9433e33583e7219d1d5612583330eaa03a614780e9014d4fee2c7873aa64b0cec99292baa28f451c43d4441832a1b0488493fd01aa103c9fd8440a7fb1b0415b82bb0c114fee1678606a7f31dc48e2812ea7ef1b146868ad0a7eb259c30453f381f604ba9f8ca4f03ea26c29f7c4730f514fb60fa89aea7d71ae417753e9855e17f29bed37d00ed4f9e2158508a7cb1b84025820503ae0804390871d1ebe2aec146483da35a20f29f1d1db08050b0e1619338a7c3092c69d53df8b22141a9eec77f068d4f6e07593d988f61ea29ebc18d06194f5638f871527a706cc2c485b8a0eb47342a348dd8b2623724a0d3cf27921b0c4a080d49847302483a8c22a7a31b8436f86e3177f2efc83a8bae993b1b843718c9ca79f1b0c0cb8506a79b28c408989daa7971b0c283819702a94f263619054980b2ed460293cb0a2a267c37089a90c224f244d553cb980a1b7c4d74c05980a185430f8621278e1b7c52893c98d861e329e3c6df142d4f16345868c98431a2c3524c05976a1b8436f8c050a2a2932602c6e10dbe293430c8c0d184210246024c218dc22842606c6c30a11301637086df0dc612f46104bb58dc21b7c37186c3278a2ed460486190c4630142844bb58dbe1b8c36186150c3e1884606878d17694f1637086df0dc61b0c5558ab10c3a1844547878d1559301637086e3175e102460253c3881e142a9e0c6610b9a1912881c19722054efe08184429ac30b8c6b053bd9bd2151a91ad2350c0d324e00f8c92a73f4e7c63153bb8cd645429dcc66b0bd54ede2b483e109f14c46988802ea4331d1433192188b2b165439f52e583364b929dac6910c114ece26a83aea763158c2a34e37830e05fc71b53af80be03843d0c2950fbd0b2e0ea87a084574e0411582caa75b1b8c38285610e514eae2b89094a7531b744ed53a78e461c9c14653a5a5920e8c05853a3899a141a9d0cea10aca4e7e02b84f8a2e717348b9539d8cd217c29cdc103020e15229ccc67f07f54e5e15a868ca72b0a8c1094fd5891e3f521e3c039072e118c1e3939381b201e2855c2b504b54036806822d044640ba806d00d044e4012826c0f50b71411685590450bea4132855c5f90bee42aa9c8c02101114e3e5658a7103ee299a59fc1f103e62cfa919c04b24654e0601b9380a71b08c403e538b806e01da820d041029204f47bc4e399c72052409e8f709c7338e409f8e7aa713078410e53878066025a9c2d0ed0f414e0e0f18252a58b078c88d42cba58a0b2a780c1e11e014e061158074a6fb4df43bb537fa40615329bec83f0a454dee0198076a6ef00749bb5379833605ca764c09301223b229adc5e526b5) (ReplayFast.packedGroup 6 0x26c36f82d904ba0fc4187823c87e3026c0f580450dc609741f8812700ae224c3708ca7045e15de2f089a887e301b40aa82db05a6250211ec893193d084602c83f083d708f43b6826d1c821b84371866703d6317402c84b307e107ae11e821105a6026c0f585770d3e32dc248848f1966365c3504577813607ac05b82d9008a08443b6882d047a09b4720825d0fda383c22f91850d3e1e642bb8e19092238522bbc48b08c638020f5c23d0eda09b472082110e3e1b0436182db05a6199c2bb869f0c8a21ac6568493230a117425981eb0326065c2a441eb8d821d5c4b3860703d521ae34f8cb704da199c360864519320b4c318886b0eae32a430385f51bf2249c0f584ad150d21ae65b871f0e2a1b0c0c98195032e32242a49127194632cc3978531183915de16c80450eda20b412e80d90aee383a416c6df0dc604d41878dbf188115de11e876d04da390402f86c105a60b64333845f0aee3264653869f012600e43228cb7230a0a846568397105a04d403b8771235a216c6bf817d0eae32a2416c6df061e327a2bbc45f047a1db41368e4104221b7c16d82d904ba1fb48c2882d08c636ac34f8e010aee04d41878dd48aef18c41508033011e017c03b8771115a203c414885b0f3208fc6d98dfd002e15dc44f482d8066023c02f8db10d3e3864150882d026a01dc3b8885b02fa070425e87aa905b1b7c1878dd88fdb09b436086670d3e19123b6c23d1922026c16c876d026a0974449476d8dbe1db23d5c6e1278e1106508861f133d08f63f6827b04e2355c10886c105a6199c12e869f047a026c3228d7705421eac6b4848f08811eae13d82711aae1c7c36287210d861eaa3f6c27b04e2355c108871f0d821b1439086c305b60b4c333825d016a02dc34f809b0c8a35dc9ec84410f5701ac24a8757285a1a846868193284a35b42a38d731ac632f468344419ace1a7c6bb86c10e2a35a430383951afe17d4220881f104a01a410e921f10a21a840e387ed0cfa1cec6b983110e5e469c6b1421185a60b6410880df01b234ac59e8c8c8dab015c09344e3809e049a108c05f0d820b4c16c86670d3e08f43d58d2b1a7a2cf413680391c8234c43228d490d3e353c1508c8d1a7a30f404d86df0dc61b5416c82bf042220b425b898527a22ed42ee84e3245920b68c28d4308c618c45d542118d3e353c37086e304ba12cc256918512b22a1c6a1817d0916118c10847ab847a026c34f86c105a60b643d586090c0e01a424a882d150d1e5601c8794905b05f412e882d167a075421f803100aa220c03b8771238a04c44358cf091070524604486ba5ce1dc43b991c50efe04c465d828b190920b60be8d6719be04f4098918725cd1eae04d869f00be1b8436086df05a6199c3d580691bf208747028d77005a071c6ab864510d60fe46b485f5105921ae34f8d770542024c12e84b3095a46145438d6d02fa18c424589548f5708f404d869f05a60b642208b3d04da390443587ab004a006c21f486b87f207ae37086df03d620b65e88a970c3e2f223d5c69f0cce1b0404d823d088209b432282d905a62cf472086c50e4212f425984ad08ae2a1c0be94250dbe20b47008da1196e386411483c708c61eac3088aa6905b21ac3d582291b1632546bd8d9505420e5c231882c90d7017c2fb8d9b192a35ec6ca814926f60a8484247ab8dc61b545568a6f159a2b045528a7d0df643ba220c6e10dc635dc6a98d670bee08a45638a97155a12cc1e18aa4847b026c34f86e10d821b8c169823d07d210a43038441043a442c6bb8d691aa60a941148fd488831b84371801f10d50efe152822919f508f604d82d90cce097422f84b308f631741368c91006621ec3c092431be9011637086df05b60b6400e80f91b1a01141df810308820c3c0a68135047a337c6838d2b030e2be406f90f50eee026c9bd87bb192249cc6b3423d8056007437086e30f5608f425983ee8f57011401b82d90dbe11041df830f026a053408186e11b1a007416d87ab188608bc44147ab81be036464680a709661eaa621c6df008a1b843718c43188a12f411785e115562b2c2888abe988b1b846ff4c4385b21b7c220830f026a0efc08180451a46026c67c8c49271524be54785111525220e68b8c4d19e11eae3708d2b1bfe34f2220c045003a008c16d8441150e1eac06c8c9f0952029a3d5cce9008a0b6416d86e11b1a357c2208023150e24bc69b813d01f2220c3d5492f895e0702220c3bf0dc6110409a8122888303440228023077e1b846c68d5f020634442208d0d1a6e037c67480f918861eaa220c6c505fd0efe62286df05b2110418786e11b1a357c1df86e10dc624f449981f5125d311602282d90dbe11041878c41877e04e46744441808a1b846c680f90d8a1b0c16c8135088205f408681931882331466f8d2b006a48fc06f90f50eee026c6fa4c4185a600a422086c50d8604340cc8045060a08742f9819b026a03e401b869f013631043b8822f00f531060be91c5105248fc6808ced16c233f2220c2d3088124260fa8b1c8f57026c9c5444180461b0c3ab85fd0a1902e605c80b3031a1eac6f682fb1b350efe36f830f199d0ee60fa8ac4808b0b6c022801d01121b0c91741eb83d617dc2fc8e0c83d736842fa8d8e808b0b6416d801d21f604d43708d8d01f200a41698c4f188a1a7c04d8c7d077e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x300c75d841f179201f47608771033647145be8ea88f0f388c06f8eb702fa3acc14c836b046233dc8fe457f9c46037c75b817d0f0e15fc754819b1d821cbc47783871d6523be71180df0afe3aa40cd8ec109221e1c75b817d0192017c6418c8111de08bc7568eb503aa2f246fc82f91d76180c369810b15823ae497387bb259e1dc2477ceb71d821cbc248866f01be05f48fe885116c217cc3a08df911de2654756438781be0dac11883870689300e06786051be52f2606f817d083e12341cf82a705323b0c3fdc69f1d6515fe3c38e230ff63aec247857e8ff706840ae819f1906320441680ff0f0e388c2bf848b1d7a1fec1d4817d0192388c6418c810f763ae402c90d725a64a3c30191368aff03fc048817d0afd1e1e06880c30192388c05a82a1054e0a6c7588eb71d663ce40cc8eab1d4e3aa409e87870ff73ab401b822f18991e1e1ae8dce842b01ac06a8daf05260adc1568eb11d5e3acc0e78215041e03843e388030ff618c43c38ebc976b12b44b3498190ca25664b98eb690cb0a641538eb31d8603dc24c89668fff3a9c155821d0ffe03bc0448413230604d40098eab229e4db434f8eb91d763b0c1ca83f121ee35fa3ffcea7055601a475a82fb05f2013475c85f300263aac0778ebf084204fc3ff808d085a3aec1f890f70ed11ffe0268eb91d7e108475b804b0bda3954077830701020b7c63b8b890d3e4c647618bcf0e5e0cec7608b5503a63eca3e5ceb9072a2192009c9590ffe3aec0098067229e3ae41ca8eb50f96439400f8981175a2194761498184364a6a4acceb50ffe004c03387cb1d5a08b475982ab25351ffe75a80ed02a210b404640bf885a4e4486840139d5e03b40098ec30ffe3acc4c080bf011a460c7568413009a088c4ac47ff93021ffc75d822701da023467f841308563ab44acce5526d1004e75780ed0d3e3acc3ff8ebb002626040468cff085639549128a7c8fff26041138ebf229e3ae41ca841b0bf20a5c67f8ead039235023c4c413084a10441d08eb88027128c07680671e720ad475b80d50546064c7538ea90f121e948be80130392088c10642158bf217dc75d8cdd1d85004e4ac8eac801f0634030800d242647a4927801304290036006800f0ffd2e5e761848f0922122c75d8ec11d7a3afc8b9840922f6441c86185810b1e44ec5ca867517862db65e98c270a1e303a5b3c29504be0b325aed1872595026607880991c5e17dc7d588af1d590266209842d085e3aec75c8395091e22cc04c8823002633025a9cea70302453c75c8b3d085a3aec4598b319662208a59ec0f1115e088c7564b31a1ea04c2566c06701de0352564c1830532216a563c093053e484a14ec297053a3acc8bb8eb0958331546c94aad83ba0754143801f26d92a96078801f26d529f67588ead1d660a1c12f822d14c529be7d7914f1d7126060a88eb490cb17d475c8e55082e35fc432862492e70bec75a496b88565062479c09311e525663e58eb4922311b4900425781c6061412b43bf80ce03c416743238a86441a18dc1811d4d095e2fb8227052e0c6c0498091001e3ac47548d45041e0c94159825d0f8e095c40186290cf10c6e14b806316ba4a1c4889165038e073c4288ead04ba3ac433c831b1ad6446c3148323242d00062fb8001077d1e1e24d806b0bee089c14b8daf1d62073c87f8d450f8e46d412f88030ee23ab433c862922f611b475c843519a2388a000c001001e1e1a4a0cea71b8a4622459c5fb072a123c20248838f124ae46dd4847966e354491c409b8df6026a290c97312d6300c290851b130107ce0f98b3f03e22cc45a08b35108e2caa435cb9706762d9a416c50303c11d667f58e4f02823d4a38fc179033d160e199942486b314444fe432da51e0bfa05cc7450b29026e37e86ff16d9010605c93cb00821b7c16c876d061e05446028d48808b0e546bf404185b2160c0d0804101360114371815704e30124093409b834202e416c815b18ad01061ac81a10172011437087210dbe0b64333830f05f601040aa8c61059609c4564873d013509c637184e2813702e404d869f189e06840aa810f18ea1b0439082d305b2199c56486070eae1b1439087150dbe1b8c36193d50a0e2ed4204898527a22e542b692e50bbe0cec6148b5280830b6436f830f06b21b0439082d30cce19cc0208cd70d3e453c04d8cd504e22b243038219085a1d5c9b993d5198a17849e842718d86011c9b68508808319cc1ac82fb04ba301467c832d1bda018407d812b04e209ec7af879f1b6a35c490f809303960a7c11f80410eb20e4c314869f0966461470e86311c21160e36f830f0ed90d6660686c5060a01ac3618c870a0d0cb66588cf90cee335a11ec04926d507ae6028d70817302e416c86df0eda0c3c11e806d008a1b8c271815481e701b48f540b985b21b7c3b6830f047a09c40f580450d8a0b6c16980b9036603cc1968359060a12bc4b34359a34e08bc45983591a1903ce38f86c302ea160c9e493f681731db436f82d9061e053411e827103d60b6c12e80b919ae332c65d81cb01e63e040be8195197e379466987ed8f3e487c45240b98eda1b7c16c830f026a08f413881eb05b609746028db519f2072c07d80b9247e1e7c90f80f31f02065469188a51bd91db66028ddc87e30604098423d8dbe1b8c16c823d026a0c3c0918c40847b) (q (ReplayFast.packedGroup 6 0x45f421687a51c4637140574947882217cc7b48867a3163a12432c0010ead1fde14e80f923d11f2e174910c8f77008c00080d724c11e7612d8fb304a9189630186d2853b0a744ac82e90c4a320c64082a7053e3b0c758863d226d189614e86251d860a9c4ac4625853a0a4c014862504b63ac414f89588c4b0a4c011829d005600740148c831902491c26c821d0c03180436944dd9f663554197429d80463abc1528ec30002126414e43878e563aac0c08eb3000204f475a82fb1d6e21941c343f7844a3a521f8c4a300020abc56643bf855e498212fc0df029201da0efcebf01e2125c0038ebb00263aac0338001083603540ef8eb301c6097c1df82b9056a3adc7578eb106d62cf42fc90ff249e1f6c9ba425f9d6603c475d8ec3229e22bc756822d0f95077e033849701e2000406a8ebb12ce0abc75785f90c1a2cf454b4007800e03c49c8400789424af400381df1d5d02f60008293053602f20efc067000203c48a788af2676259c2f68e5514f902f65668eb2813338bc9ca400780263aac2508ea703024af42f98067000203c40038ec301aa04c415a87a51d6201f68be8e84800f004c7558ea703022d4c04c4001800e3abc06180011c46004c755807d04463ab44578ebf017a3a9c41190f5039101f60008e2300263aac75f807d0f4e3a9c0e4c13f07e101f641380bd0002388c0038eaf0186453c044807d0042072203ec0011c4601f47598827017a2aec4338eb91caa108431240bd8002388c0038eaf082610b42178ebb1d7217e43b4407d8002388c0098eab000e3abc0be8227052e038c03e8413085a10bc75d8eb90bf20e549b38d3f017907262f985f921a23aea03ec0071d5e0a5c11380011c4605f4061914f011a02244578eb91caa04d40108ead0392489454a84171d76434475385f31c5e083a000c0071d5e08a400080df1d56064c0ca8ea71d523adc6e281df07ee1e9487a800522fa1ddc12f85f3272900063dd80071d5e08a40be80011d7617e420f936705463adc4a384dd230e01f2000c0071d5e08a43fb8ec10f7605f40008ebd012a1e744a38eb71bce493c75382a3214608324a3c1951d5623be09e8ea68f3b000475e80950f763afc0038eaf04521fdc760842700fa1dc492191c51bce137475b4001800e3abc11487bb02fa23bc20980011d861e7414b87fa800308a4152800091df0ea40038eaf04521fdc06880cf1906320468485f311de3ae401c842500f21dc48da90ff1d62251c8838deb09aa05bc4cac1e304b5251e2e6863f0c1123be68483a901a211b4934917b1d42419c2e694168f77001c75782290f7521463b887ff9b8a01f23fbc0071d5e05f40ce81971d4e1fdc75b40bd817a001c75785f904251fde78e8eaa8f7702dc05e879d800e3abc0be89408aff038c0708eab0026388a26ec17d03321e74753440185360b421a2c0e12701097e03d8425083e3ae486b8eba83bf064c7538af91d51001e0ef80071d761eec12f4007800e033c552821d0ffe180c7598eb51d860a6c0098eab080205f46418c8105f60be475b86d306d622843eb87f7068a1cbc2818ec084bf004c75580071d863a9c12f87ff1d66038c2bf895884bf030c00f825e83bf3a9c200817d1c46371426e80df1d7e379487a8777084e01f2003cea70802033c0ef80070f76388c09e8eab1d6a064c0cb81951d52368c7608eb710a24cda3ddcea700263aac378c13f1d7d077e061801f03be097e378918283bf077c7118ea7034204f40aa87ba83bf07540ee8eb103be10047558193032a3aa41978eb706261a7c7588ead1d660a1c12f8a5a90a31e7c3d3921f104e21440e381d503ba3ab475888a504ba097c6f88eb290a308748e585f31d76123420f840289bb3aac0ca8eb7032e3b040c98ea90802033c26e821d000e17cc7618af90f4a21445b044dd9d56065475b81931d5210040ef81dd09ba3ac23cecda3247d1bc609a8ea700263aac200817d02ae0bec75b86f1154a001c76187ff054e3acc071836b05a21e743ed46f18026055c09a8ea71d560fc43cf91b90a160bec20080cf0336368c37881dd1c0a3ee40038f968de3066c7548eb70de23ac226ec32f0626266a200cea709ba388c6e2840089bb137410c87ff1d6608b4756804b040a1714a0644dd80263aac06180cf1be60874756801f230604d41168eb51d660c1c16f8ebf155a3aec1f887a7104e29bc34f848f1d851006711817d019e320c6408401045e08c47608ead1d6a3acc6f982fb05f23a9c75b84dd1d56064c6f88ea91b4609b457c91731d621e7c3d2831323720cfc69481691f0a3af42948f7f1d8510060ce81971d4e13747554007819e08748e58ebb0be605f475f841b1d4e04c43d390f5104e1ddc2008769000e3ae403d914f1c451eee711817d03aa3ab401b87bb11de3adc0ca81991d563a9c6d180df15b523be71181d50f76077475881df067223bc75581931d520cbc4a348ef8672137475347bb845e3ab23c3c7a7104e100a2bfc17d054e123c5b58d7d012600460088eb1080a17cc70244dd9c46037c75b817d0192320c640857f1d861e1c477822f1d5a3ad40ea8df918060be42f986011d761b4c20f8bc91d82066c7548da316fa1eec3d390f51d72209c3bb8ac100ee137400383ff090e369a477ce2301be05f44778ead006e2d7403a48ef8afe3b0c71180df1d6e) (ReplayFast.packedGroup 6 0x2cc711420f800e388c20f8037090a1d7a0efc0111d86001c7118001054a02f46ce80d51d62026487f91b50ee2077c75d848f017d077e0038e230f12001c3ff8e22817b0a940038e230002034c24280bd017e04ce3ab8eba817f107c3b340bd800e388c099882522fa084a008c0010021004e0038e23045208bc7578df91d59001e07881df000e3b0c03380010026004475940139d5e001c76180670002498411380bf1d7617e40038ec300263aac15a82bb1d623adc05e90fe83bf001c761806700020ae40789260817f03c405f41c780964aaa05fc0071d860fc475984a300263aac033800101aa0a4c15c82b505763abc7588eb7044e073c03185f3041e02f692787db1141001e00385f30bea3aec031c0f1017d001e0038ebb091e453c75c8417072a0ffc412917d00c602f475782a501e2019c00082131d0a089c7588eb3095a367205ec0bd11a2018c0038ebb091e453c75c8417072a0ffc41380f100ca004c75580011c0a3ac4150831b0f2215fc5da8eb2817b001c3378067001a183405e804b03aa00bc2e78606817b19bc003860d00c6453c0788067000217b405e84ad267502f68a78e5500c603c40008bb514f9018e00380f1011a04d40ef850a800f1254033800d000e018c7598227045a3abc756804b03aa00bc1d083ad26e5018e003800101de259c757842d1679001e00080631d5e001c75980ef12cd001e0318eaf017a001c76040bd817a004c755895909221cbc450867d10521f5a031c0bd00263aac0038ec1030a071c75b82571d6615fc03188a084af001c76081c71d6e1cbc24880bd00ce00040778d9d1d6243fc3e388030cf9071e24880131d56000412b8eb3055a2b32003cea71d7e10b4003406380c6019c00687db0fae493c3e2820f1f563af40e38ead0752012c017433f831e3a9a14ec0011a5d05a6753818d128102de2e385ee81673714753857f1d66000403680990eae3aec20f80b701662cc4099840300d217e475740999c463a9c6e2857f1d660aac75782ad1d6e08a41578ec30bee02cc04c41338002035c2bf8eb3077e3b0c3ab80d51d76124c05783991d7904be8d69338815f107c6bf407d800201a499d8eb10ef247843b8882900be03544b382b9056e3acc7618eb70afe08c424587c508020cf46d9401181ee0efa007ceab1c46004400787fa802300049f48010801f01a400740119d56388c75980110002220475780af1d6e0e1c3fe8eab06d6388c00880bb090a00046418c810b2e01f429484d51b463aa496581e10f3e1e948dc833f02d22d241888eb104b618f492a82f91d6901f66418c8100f902be7558e23110225cc757407d93663af42438ebb0c0a20b410e40118572003e4408eae801b320c640802b015e3aec0978ea90212042c0068485091e12342438ec31d823af42a1845d0c761b4a006c12f1d523a9c14e80f9004600040068ec1001e004476186f1094a035407a81d301e23aac7598e23027a0712008c00d1d82003c0978ea9004600440e98eb2802302bc75d839f1d5e17ec0068ec1001e0044753829d0046089c20281810d423aaa007c39f1d5e02bc75d8ea7053a111c03e852d1d8617ec0078eb7055a0acc7598eb1044e43fc3e388271bde22cc75e90cd1d7101f61cf8eaf015e3aec75380f9016615fc75982af055204cc7618eb10f4a17ec03e452d9d4e0a7407c82bb056a3adc758818d0af5111e0068ec1025e3aa4753829d01f2150c75e80950a5a111c76182bb1d6e06348f444478a5a04bc754800d1d82150c75e8529073e3abc0578ebb1d4e0a742fd800f088e3adc31882b31d6114b60068ec11d4e03e4059857f1d660abc15481331d863ac43cf8e03025e3aa40578ebb0a52150c44e8ebc873f0e7c1558eb30afe3a9c15b8eb7031a0ac475880930fed0e7e0068ec100223a9c01180010d42125c75580d5030203c4711813d001a3b040978ea9015e3aec753829d01f236641cf809508323af475c854321990046011800101ae0b5a006c00d1d5e004415b8ea7031e04bc754810b02120a7407c8c83190214b48f48093012a3ac475e832525461904369452d80521a5c2f9821c80233adc0578ebb01f23a9c99b87a7104e47cc0068eaf031e018414e852d23d22b1c008452d825e3aa40858c83190215fc75982ab271217cc34b400d8a5a3acc0578ebb0f763b0c2fd87cb1d4e063c14e80f90d2e00348f447cb9d4e03e41548eb110ce4cda3ddc52d1d663a9c0c7829d01f20abc3dd91e90de304bc754802b0052024c04a8eb10f963af2296cea7031e0a7407c857f0f9a388c0098eab10ca3b0c29686f11b3114b60148093012a3ac475e852d0c7e42aa432c57f1d4e063c0578ebb053a14ce2fd8227080914b60978ea91d4e03e418883251d6e4cdc299852c8f9b15fc753818f015e3aec14e82250bf210123e5c49f0c7e096c0b8845c880b1f349b284048d2f02bc75d8ea701f2008c00080d701aa125c2498ec10d2e3af2097c15d0f9502be24a801d10ca02bc8ae8e22815f02bc759857f1d7e371409790f50eee109c9c640078026001c09f8eaa90cb104c43290f50eee10b471180af1d6637144a34a5b886a3ae24a3c57f27192196753886503023aac0098e23025f3a9c07c8dc5025d219675380f9026502be75380f90056219415782ab055a0aa47618eaf1d6e3ac44a385f71d0a))) (q (ReplayFast.packedGroup 6 0x219e3da8e7690cb0bfc18082b7271121467e98f65027a398a416c3a10a1120a60f08bac904b163c70d40b78cba02da158c33905611dbe26a8c3a8ed71b941718adf0fee1dac3f0859d0edd1ffe01386cd26bd166e19d8f3516f6228c447859b0ffd167e17186f90e4e13ec08790f10b3e44aa407c51f16f51fee19d86e50ff61f9445188a90b3e1ffe40692ba8ff715b42cd8ac302ba4c923fbce7916f51f5e45487e48f9b15648d047cb8a362dea3e3c0110c111f1610082050cce4ac204ec6bf01391f0e0c081ac828b051469347bb82864c0a3c8c22f084a178431347898d9e0ba41738f2720b91de608989f88ecf2b7c17a811313c91d7e11385d7223e3dea3acc5c7004e19a405b92ad13591cd61eb939c8de305cc0bc819b0a8d19f633e83bd154511fe062847e877b2a7c33e83bd15291a5e02b88728cfb38ec54f467b8d023e1a0e3c26d038d192e246859d07fa20f42914461845e178403d902d07910dee2308b7484c703f41bd41cf839e098c452463d820e3f2231dc585092a142a2e7c3350cce4eb22bfd3bd1c2515ee0278c5a8a67040c0c981748a5b013c05344a38c3e2f3a24fc751073d121696486d288bb1a047d344478c920a3c24f8f92886b012c0454405833a1cf2201c66104960ccc14744018ad233d21ffc6650ea242fa1fbc7511a690fc63278e28877f3f1480f859d20390eae36e90c8874f196c9cc917321b63f5a1cfc7031a1d0e1e1729148868319fc995433f8d0a32ba18dc5f10bd610ac86a42fd87c631a216bc70105a31334631904b09f2047408d840d251e376a158c235062d0a962068508853b1c6c39393d284af173c206860684870be410c82fb274a44dc56042299aaa0c12113c02b119d0856513811313a1083e03482b917d5077e24e8dd083230cc41c54169975a1912099c2d9071104be7518ea50e5e3a4a05fc33102e502f60c981bc800701a400140b3a0821d6204cc4cd276d01f633585ee80f319841258648804f113c3fc4019970a2fe460040178e321c5c65a848280231b3c17e400f85761e8a006c10302e9001e02992d28003000400680071c4603d475f8dc502aa109c2608948801b001c711800d04623aca006c0f70001000e0ea8ac08003003c0018ebb00d600440068eaf052e001c71182250afe017c0008495002e035415a8eb10126006490988f3248617cc21a90d71d71006600b80031d7601ac24a800101aa0aec75b818d1d4d005e7618011001a3abc14b80071c4608942bf801702d23ada00bc0031d76125400780071c4600440068eaf044a000410a400f80063aec0358011001a3abc14b80071c4608942bf8001090a05a46e28eb71b5e3ac400780171d86435c75c803900ea1dc48da85f721fd005e00080031d7601ac00784850022003475782970afe001c711822502d23adc6d78b96801f003c7608011001a3abc14b857f000e388c11281691d6e000c75d806b059d003e008800d1d5e0a5c2bf80071c4608940b48eb700063aec0358001092212247618ebd05764502001c00f0176000a007c0071c4600442bf800d1d5e0a5c11285f9017d000e1fa8011001a3abc14b80071c4608942bf8ea7001e17cc00b8ec3083e02fc2468ec100063adc16790d52211000e11293950f8646d487a87711ed2000c1fb40178022003475782970afe005a007c011001a3abc14b857f001e3b0c00bc48f0a65003e7538011001a3abc14b80071c4608942bf80010bf2107c4688e9b16ae2d2c75e8ec1001e005c75890ff236a214200bd3970c7e009c48584b324a1003604c8011000e388c006823105260ae476182b11d620adc75b80190826034c2bf80071c4601e442880930afe001c711805f000222b4407882910b62b2433d819103123aac39583411d823aa42d88597048626cc2948017113e3af203cc29305723b0c15b8eb7000e388c2bf848f09223aec76084291d7210d43bc91e111420b4475583690f3100660038e230afe104c049805f0c5218c475e89111d7200e403c87711d4e063442d848f1d7612cc8bd400d81320ac475882b91d8600442bf80071c4608c40068ead00322d9c31486310fb63af4921891114b50036008809905723b0c0038e2304620adc75b82b100d215fc00681d500fa4d2475c8425086a02cc3bc91e1080222841b48eab0f324732059d1731a122a5c2fa8eba80fb075400880071c4608c404c82b11d620ae4761829301a601a40068ebd0c6201f421a8eb900b200bc1d083a71d76192c20f8a98813301a400091411d7a02cc04c8eba816701a40008734813301a4000809905ae3b0204cc0690022001c711800101aa126476185f505360cfc5ab401180223aca009c2c300f100460038e23002217cc00980991d5e0a746fc82271d5a00dc24a8ebb0bea107c7618079093e1dc40978ebc8133004400085f70bf23b0c75d82af19b500460038e23002201a4757822911ce00440358069281100460038e23001a00046418c81002208a41178eaf1d5a3ad44b381d5090a0be40598ac11d72125475d83ab026a23bc64b8eaa8023004476180071c4600040998eaf017a367406a8eb1013243fc8da87710ffe001c71184271d7d04ce099800112ce12142078ebb0926125c4c08ebd1d82001c7118095083e0cfc0598b4e826700040ef8eaf053a0aac6fc8ead044e083c0994227800e) (q (ReplayFast.packedGroup 6 0x142439383350666386c53f8e131a1220942c090430b221634587871b0e4a2a1c7694b0f866a0ccc70d85810b221354284872714fe384c68483a90e362094821858d0e4a115c54386a509761a2c06a4b07a2b60d9a53fc591104a135439087130e361c947308101257a25ec1bc8b430d4929ee8bd850892e325b4327897094432ff43278bfe93ef2a1c352497d9362188c50c47f18fe24bca4bdc7210e261894182497994f6193c53f48ef91de2dea4afc1a713d1256e275880f93ca044c49a458fa276209419a833312b634cc38987210e4e163c26d880f09aa257c4bc82fd005e4a3c1968301021a086c8af497992be256c38987210e4e0ccc2c78d0509b6215c58884d50afe22444bc8a7d020a189418049798b1e113c19a833312b634cc7b384d50a1a1644543897908e20a1a4bccb7725460c0a4afc3350666256c69987130e421c9c2c78d0509b63d9c407871b09aa1c9479d88650b224a3c73080a323ca4d7c5438c5292b71c4c39087270666163c68284db10ae0cd4187485789aa318c5e1904b0afe2b24684480f89aa0b9c0f083008b1f1354199872712b6338c2bf871b188a1e141ee83cb22462c443eb83350b1e2f0c3eb8a250fae28843eb84d50c9e1844407925125262fba407c0250e42175496f458f99c6043c53e939b0ada163c5128857164e2c3c4078b0690af1c2442b897912be4a0c3f090bb20f627da4afc95f0a3e2d7a4bcc70910ae1b9476289e290af25f45f4936316ca147c2d188572505256e58883330e4e480c61e480f9646203c4ad494b861e38b44bc897b0c3e252a61ec4d50afe1bc49bb84fe96231c9c68e83d31622459c5e142a385460a7c8154b118e4e0ccc68e83e107a61354390871319c629f42bf939b24a2234e2e38b9e8faf135419987270e4a117c3eb88d322ce4c245e18b1109fe2df42bf917b24a214325e1cc63167341446094b118fae234c1f3872526121c6c39383332246117c9c98c43066a1c84389830f09aa34cc96f928f0b8a219252bc93913ea069c50748d3a276234c3eb865108be2c4470d8a570b022db42c687270b1e16048218591150e0ccc39087130e36171c8c084d5173e142437883a925792c461998e1b14ae30f45e14a579c3616342c785812086164454387250e361a9426080d505720b3c97d872117b241740fe83cd25bd234e4698b110fae194422f84d506661c9c3928b3923fe319463485f103d230f42f485c9230a1fdc2a3858f14ad31a64cd861913d9319619989f116722c443288335140a29543eb91ff0e36310405b81e904e64ccc630c66f14b229443748f589673234c3eb845f09aa0ccc393911317b64bf4378934907463d5c8c248d38fae459c328845f09aa1c9c38d8725167241745be91ff244a1b3c2e4827909821a944699185175a151c167830496731f5c59c87d7079a0f7c328872118c2179446992de98c31c942f58c5d97c2315e86b90d498a722843524b118fae19444ec8b1116731c6c39087270666171c59c8e1b0b0216342c892db0982313682180d498970cec4514b3989aa163c73f873f22d606647304b118fae19444ec845f066630f2584cb09162241ec59c4c3d8b8e1c942f58cef1a3130a683d8a4e8faf19543288a4b187a386c2c684d50e4e1f5c70984530a1210448b9827304ee30a261ece1b0b1a16442c0858f20862a1c32a865114961c6c3928c4b0d491f5e70d858f0b0215b432a8333066a05744d989eb0caa194461e89d5149627fc5ba833b25e629243fa86e90fad312e260833e988b3c242c09160988713542c793fb15ba143479d869122f5310634093fa987b19545274c298cfe193461480f725c60a42614d173048e117c2078b7521b6102403580d50f1616443a88f090abe4d142dc49958d8a1b2c36889948b27164c6e04c278d9e1b2c36881e325f11bc6378854c983b04240bc4c13823604740174a9f82fe2a7a4a0c5611281003e07a800e901f069c40747bb82fe1eea607c55923b1136e22684da981b024c9d74c098cb64d3a5a4cb490e791ec60c487b0980f121c83845cf8ea6173a601c5ab284124c68d98930980317349da41db83b64d6a5fcc0d926f523fe16c88fe97d70ab48d34bc982764d025dac65b265d2e5e034933a970b0c1c9a64adb8cce2b6a56ec56115b92df632e87d296eb196c9cc4b6b811e3b225b3c4cd27412d8607a8a77001d14be37f852e96bb075c97a4b578db63b8229cc6fd0a712d4e07d8c72969f199c81846b58dba1ad25a5c6551c152d2672b927c967b156492f42098e0e0822598c70524a92b6e19a92cc959b15546094ac985ce488a557c4290f152ab66de912d1bad2a9602a9138953f036c0d64a978556374a53ec11f0246015c68e4a6f84c24e1a239c053074611cc1f64a5b833236ba4dec54321d526de15a863f10fd04fe09f8d4c808b105c02249ad874226f21bdc6d70a220dea4c8caaf0c3e301a1bdc4c9112e4744425837b0a69203e95d8991101d260626386cd246213a24b9c21d1bf2172c2f549598d0e3e1a3e2c66705b21f1496649558432079a4a3c567136d250668e891115b9242e3709058801f126400748f3994a003c61c43f78dc60fda477c991257523461f091fe82670cd43a98132919f453c0aa48b3892a019c1558d0d0d424c3a450c291050e0ccc855489f87ae417244ec09312a9) (ReplayFast.packedGroup 6 0x46da0afc333066a1c9c38d815f116a070c2cf89dc8387271c4e481c321ba276a0e1c7270e3608520d2d04d037616e20afc16706660cd439387130e36169c0e1856d02be0ce40d288a321ba27c20d2c7270e36070c19a83330e26059c2d3856d0b36312c33a8ea1034919d6393871b0386162419a83330e261c840b385a70e56057c1b382ad01962ddc0918227099a347c5b3928f27b61b4c14385e51121166e393871b0386162419a83330e261c840b385a70e56057c1b382bb055a2ddc2cd87250db6133468f8b671d420ed486693db021e047c3238287173e280c0f485e5194227fa0afc33302ce070c2c481770e361c4c39383350b4e166c2cc825d0cea057c2668d1f16ce3a8447c810f20e6047c082873725061f843f587e3246e223c4038b7b0ece4374502476786764bcc95d8e9313823df239bc9df0e6e3e544418f5a8e6f1cdc749813d1ef91cde1b58e390bfa18b6155830482bf16240bb81230c5a1b7436d815f034919d62d881c38e361c4c39383350666059c2d3859b038616e40d093a3024618b433a86db93f627e43bc85488ceb23bc0d2d0dd034918b64078f0f11063c5a2d3c62d0b4e27cc45c859e8c5b231c2cf8a3e8b4f0b8c31685870b4e28cc2668b671d42043c08f81052096448c52c8ecb0dce294c204889b16d918b682685b9037606542ca85a7274628ca2d3d1450a91166e49a88ab0b3625142cfc5870e761cfc00787468b37437449b8943042b23bc62581a125fd069651e84e5146215244f8415f8dca44a444387e30ece057ca00895b13c9057e3729129111e203444387ef0fc60b8c19d92830fe223bc6258c33062e42f4089821502be06942ba852b0536072c460852f238218b444e458f86de201c40487e311122b8a2a4d00b1ce1070e39387210e261c6c392904d0b72064c0e144e5a79a250a0b3ca7f02cd136e6228ea082e714444e74167a81e0cd419988250b1e135439381730a9215b40b384db14b242a4412872513ba291c4f98a0714661bfc2ac85110f9a21c474891d50d5a229c0f48a531c12437c5af44db82ce503c19a833309b6139441284d519c6043c53e81050a12281c52389dd13e62514171851f24ea3b2c19c86e712f6294a272c3330e4e05cc70984d50a922094821859a89b7209452c416782e6503c19a83330b1e059c26d8a0509ca291426a89f10b3e276a2cdcce309aa1c9c27c805707461c8496f87131786215c2ea8d0514f5139626d872709aa15242b68e13281e0ccc2c787210e2627c419d93a909f20e8c2cd84e516b62f0c3748ac914a1166e3938e1309aa136c38987210666503c4f884f90746338c087833b23e2341452289db05c649d442b894289cb1be452291f91dc9136e39384d50a92503c19a8a05281e28c419a833309aa163ca07856d0a52136c52289f12152501419d8b5b0dd229443c6908c89b742a437c9405112a48dc4f88a05164e0cec39b8b5b0d5a1abc18b82a1148a024443888551dca4d840d181a911aa28c43ef8b8b239231c20b3c72709aa05cc2a4856d0b1e1b5c19a88250df2059c26d87d710e2229c84a866f0b22163482189f689b7059c19a833313be136c0878ce289b7136c0b3833509ca146c4e482e30b3647b468289f48b371be42c7912a89cb059c19a8de31391136e0b3833513f9059e36b86f90e4e13540b985490ada384c19a8333104a163c0b384db1612229c43886db139a2ca4227916c89b7059c37c872709aa05cc2a4856d0666163c4e3907b0676229c44c86db139a273c68289cb0a36166a19ec1e10609059e39384d502e615242b68e13281e0cd419985290e421c4c4c384e50ab615643fd89e5116e22ec4f184db089e34144f789e10a361f2c49088a30b4e0a9c33a833d0fbe215c8e481bf126a059c0d3830f1f2113964c3872709aa05cc2a4856d164641ec1718c4b114e1f8c178810f09ca338c5144b23866627a24c3c6d70df21c9c26a81730a9216442c6856d104a163c43888a7212a410c5f441738666163c0ae8e1b0ada16342c88de902e6008c59186d716861be44c38871114e42545f4c66f13ed261e19a83330e4e2fa44e989e913fa41ec4c392f297d32fa467187d697df18744ff4be98ab22fa467189ce97d31fec671940696870ccc70d8de9104a2d0c523855919c628ca5b6ca1916cb18745274b43866620944f98825168627725afc5e118512d0e37f858f0666209459186d7112a48dc0ae93230672386c2c88e611bd213542848ce3148e28cc288897b23f52c8ea07882514b20ccc70d8de90ada0574a0783350b1e2c8a593c33b0df222545ad92370d5e4b82591cce30df242a4a028871112a229c91b89f1140a0cec97692e0962321dc5ac49f78e361c944fb4a7f89aa160428346db8db646c4438494b8fae0ceca0347d793f215644fe458fa2762c8c53f8e1b0b221604199882509aa1c9c19a87210e261c942c791670fae410c4a58b310b8e2c449ab494b8d9e0ba492e47d78e261c94798889b1fc20ba4793458f94fe13543c68b2314fe386c2c8858d0b020ccc41284d50e4e0cd438d87250b1e410c2848a87080e1a943cc84c121a2055419f917b0afd163e19a8e1b0b0206fc2c78123164629fc3eb84d50a12101c868894a96231e646f48e6116220c3c0aa8fcb0a112c8e2598a7e962339844324b0f9846193c5b64a7f89aa)))) (q (q (ReplayFast.packedGroup 6 0x9c60ab827102b5073e68d81cf251d0a0e30f8623171109de311899c84572fbc4fa420fa57a43520e7c3a12095070e390871317c217141e9928b154906be57b81fd0be1057e8b3925c829b15bc3db40f3a1b60ebc28440dd80d201ac065850906ce0e0a01ed28f0b3d002e199816702be0a740bb800b1f5a03cc199816702be0a740bb827f001609e412e803d035e037201ecf4f1d9a3e6401e81350b323e540c0824081bb002c0af833302ce0a740bb80f304de3e8c7d8829f04fe2dac76680f7026a0cd43cc814d02a2370c7de8f171e9e142c873877d1c9a4f5c03081cf01b247cc06e8fb6836f049c0ac40f38666059c0af829d02ee002c7a78fa9026a166419a825d1f5a06dc07981c31c9a0384115820f031a04c48f187a4841f3eb47d882fb1f3e0894539887714d1070e09a8151029e3e5478b80e301f6468a0dbc299052e3ec417d8f9e81e70ccc0b3815f053a05dc0058f4f0e4e1c6c12e80f31c9a05440a785b91f2a4afc78b86771f623b3499a87bd038503ce199816702be0a740bb800b1e9e3ea409a833501c203cc7d882fb1f3e22041128f9523121e640c78fbc81e70ccc0b3815f053a05dc0058f4f00c204d419a8339031a4afc09881b70f3247cc6e18fbd0a164d4c8738495060a073c5cb8fb71f46122456340dd8912484a005c20f0016057c38d872701e6508c6e1904d026a16640b3850b21ce073c06e850b092a4d4c568420f8016057c38d872701e6508c6e185b9209a04d42cc81670666142c87381cf01ba06be5f5869f1871037683c9077041e3dc2005c15f0e361c9c07994231b8616e4826815d026a16640b38333066a037428590e7035e12540e790b11f123ce40c58af920be1e943d3917d10a609dc1b382b70576412400582c921663a14338857c84ef125447941af9b8604d428584951e7209dc1418f8f031612240d7884f181a15e2141c1351b86142c24a8f3904ee061c57c87a721ea214c0d78283181a3a8c0a8908e8507122c00790b484ef41847b5820f831614c206ec15f0e4e1c6c07985b9026a16640b3825d01ba4cd413b8283041e0624258859b068a41842988f6a8b37409c7b085318a6212248578af8868b04d40e588a50f9e490c8f9834515f215e672181511ef112c682f90251f12072c3f68af8841f427c84e818b0a6212242bc884d23e62be47be40dd82be1c6c39380f32846370c82681350b32059c06e909f03163df428590e715f2073c3d3909d10a606be29884890af103760af871b0e4e03cca1185b9209a06bc06e930e839f1c9425840dd81ba0a640c482bf02be1c6c39380f32846370c2dc904d026a16640b3872502a2142c8738495039e166c10785a7096345041d490db220e12c412386450d2a0fe22d3d2d51f123a7468a90488b373e3c75187bf209d073e06e829903120afc5cb828703aa472c6d681cf041e1ec4830420f812214c4244875b20da017c72141cf9f120b2483641af853204d47828ef3029a05440008ec71c562be407090f520da1ddc2448491122e3c0c783820f1dc503ce2cd80f31de6057c2d880f30e56056a079c59b0b6202440e7815f026a059c2d3805f01e606bc76a8f21266a09dc141827f09c64f6c8008fdd1f9a3f8c07c8ff7039600dc6cf8344835f16640af85890b0e166c2d3813506660cd412e817f01be1cdc7638af90f3e1e948f990f5243e45f43db8777035e1d9c775826f04f23b9c76e81cb131a22947718ef905560d9a3b3c34506d63b7477c827305f63b9c771822516251cde2d8815f0b4e01b40aa84b70af5169e2cd85b102be04d42cc87370b4e43d457c87668e6f057c2cd81350f6e47cc57c8e430e563b1a2d3c59902be16c42cd85a7026a1cdc3b3cf5b02fe06b40718ec704fe3dc239bc7d1021e166c2d885870b12057c09a8599030e055439b872b06660cd412e8ed5035a038c775826f1dce229458d8ef88e6f061c09a85990e6e3b540d680e31dd609bc13c8ee703963b7239bc10f02aa1cae1c284b11ebd169e09a81670db62be48f990f50f6e169c395814f1c5609dc1418e7303963972395c00104ee0a0c79981cb1e51169e2d386db030e03fc0308091026a1cac0a78f2101c606b2395ce2b266a0a0c9ed8e9d1cba4d0c74b45a78b4e053c000827f1e6d169e715827f1cf5166e2d881cf02be04d42cc8167066609742cd85a702fe2a7c12087b7007600cc8f98af90db73c3c0a78e428b4f161c5b885b10ada04d47ad8af90f3e43d48dc877f22861ddc2d3814f1ca621ec5fc845f082619d47fb84630832400486d8ffe8ceb444c36a45a79eb6061c07f8d47026a3c8446781651bae00ec7fb85550992027c23484632189166e09a859a8b3f464419641cf82be0ccc12e9101274616c47508de916ce16640e7814f1f5a44042cc8b671d424e8c2d881cf029e4f6c7798ea1029e4e8c2d881350b32166e7bc8af923e61edc54f8fea839f4f6c39087130b36073c825421581b2392a0e7c11b099a01ac86b83a124f2056c09a82f7182607840f182151d8e3be477381cf1dc5085610a859f1c863d6c01982408b3f2be48f987b7153e3fc47ee81cf1fb1166e0ad93db1bd2046c2668f4f1f2a3b340c080db2096435c1d0806b0b360bdc08d81350e421c4c6098aa51e01166e26687210e2649e210ac189030e3df20e1cf951e9e3edc7d48fbf026e) (q (ReplayFast.packedGroup 6 0x1c6c45c80cb0a3e146c63184f9126a27849c983cb13d6304c3088ac913d9032e45c89e7099a4ffc137895f126a318c08d811d09f20ac444387e305e20b8493c80ca856322e48948b7b0dce27cc16b89ec84df163c19c826f1d960bc437287e90c7627ca137c6af2252223442c85a319ca15b439f89f2839b0474266904b039e0e84367833d1825066600587270e421c4c4e988b50332147c28d85111266272c4e78c630f0a4e4c1e589d5182613343088ac913ad066619989c7066a272400589d302ce27444cc873713ba22d439286230c32272c158826e82e705e4085802b0331045608a81731396188c4cc4173839a043c005833502e6019c87181551e9905ce0e6800b022a0b240b989d28593002c08a89d3022a059c1ac89d1066a04544e482c9022a1cdc4ee4359822a2664392826f0c320ac618d89d6852b449c5d6830484df2d2413786110c3229b2137d21b16750736393810f18c5066660e817701a2066c286819912f610420d1d28f005e175468d4115821e059c19983350e4e1c4c08a81a3039a133427f939325e20f9c48284cd251e346c44d8af7053e05dc068819b082214320e6c335022a27e419a8167022a27ec264800b06b2068c90682c905c61bfc39281cd03d217c486f85eb076a28042dd86e716ad073619a8167022a27ec264800b06b2068c2ec920d05920b8c37f8adf1d221fdc3f087e90fd6281c42192371072223c4b09129076a1b9c0e68a008347045419a89ff066a045430f899c822b1c9c087859b18c604544d181a30c3228b20d1c8c30636187c51541158346002c3928115134e18645a48a428353215440381a70e5644d208ac33302ce068c38d8115067216540bb851105921bac00581a906720cd40df830f252e3eb4137831320ad06a62cd81a3022a1c6c19c91270b2a1cfc0878335035207e63cc81548353019c041858a822b0454288855903460b240b3872504ba06a44d284c90ece0b8c37f86d70dce47548948887111e1f8c3f79291101a2b7c18b836d052a07e20d4c59b0352059c463861f0c3228dc18d8a38835314442ac81a305920b8c37f84c903522b7c74887e10fd2187c30c8843246e20e442c8961076a16842b681cd1492260428341cd8e4a3cc415841a98a2215642cd81f5035208b41b6887d101506a62b681e90e4a142c87384090c3217ac52441a3821e002c39381a318c606a45238511146506a6087872718c60b240b3833b035214443b589a3039a15c451341cda0f622a4406822d186506a6005859b119a269c30f8a410c320c6c52141a385920b8c37f86d70016059c12e81a30352232c523833b0dca23bc6258b7b217a15d43fb87f102fe221c447852b0fde21c4297880d062e07343158c33052a038c44e41a982ce002c16481a30b361cdc46c81a922521b9c529920706371c84389872522ce3cc42e2929883530b240b3800b03461cdc2a9859b021e221c44687e310b22b7c2d481e900160cd439281a126c6055418d93f083470b8c46288c9146a28fc19d88ef18962dec2b987f1034606a4443888f01fa18bc0b2459b85920b8c0b3859b0b4e1d1c088877912fa0cec4778c4b16f615cc3f88737034606a4443888f01220594462862f8fde20348e483170f4230ca158c2b114961cf47a183390ada0c5c317853485631c6c348912705624f023bcc7250ef22d243beca130c32267a3bcc6170c461c943b3cb4913551d1e2d3859b0e4e043c63182c902ce241c5138a0b0e6e28cc30e86171456486451647378ae2312a395d32d0b4518ee42c8e168b4f002c507859f8c46269a2cdc727021e318c005859b141e1454514459b8e4e043c63185110a36282a164c727021e318c19989c70666166c0b389e7099222e400589e905924ffc2d389e10c760ed48e884e9107620e43f5888d22522dec85b86e70bbe167a31dc6fd06661c9425989e30c7627ac32a927e8c773cc45be89ed13de19448ea45a78666188c4cd459f93e627b490c89ea8b370ccc4f242c98e4e0ccc005810f18c6279428889e8834b4f6c45040dda1ae4282005c333066a002c25c81a5019203720d2c00b098612bc0d2853105920352298c5890a0d069600584c3095e44ec19a87270e36166c0d285890a6216e20d2c6cd034a035428192348b3712bc00584c3053a1b3406a857d84361a2c304457984360c12298c53103750b2634589f680c72acc56985151539002e031858900164404065d0d72095018e2bc850a80171c6c39383350016018c3cc81a480170ccc19a87270e361d1c2dc863b0b12002c2be83670a121b4439b83048017002c31d87270e36130c2dc858900c60cd406582c90b3614243688305059e27da2cdc71b098612f4390871307f2008408080870b3e0bdc2cd459f8b4e0c0a164c0cb0c761c9c38d85b90b12167a031c063095e12f45cc829d00d2167c39b4063866a018c16487990af10b2619a87990a15018e14e8333066a1c9c3a384bd00c6142436887670e560c12031c3f900c60b240aa47678e4e0cd4199829d0e8e1c6c39286d1160e0c1239bc0690ff91cae15d83668b4f4374187459ba1c2166a2cfc2b913ed166e059893a8afb130c6a545798a0e12f426b83f88adf453c0ad41af835e17a2298c19526a65042258c61d14e90d1607884bd115d0b260158021024d0a7e3679118836f006c0118067036d) (ReplayFast.packedGroup 6 0x3d7c2ba86a3052116ee24d93b288871b24361872908861f5433092a288871b2436187291446110a2d4cefd1f063fe433b8f408887196c6aa428588860a145a285a8850b110c142870f0b510a168ae86030c0a19142dd849b220e141c2c882848b77110c17d80b10b530be431244439ebe15d42cf85ed0e3a1c84221828f132e359c6b884210f55110e7af87210d8a1c748ae82fb003a18142d487d51aaa0ca41fd84430a0d16a6390871d0aea0104148459f8aea013421583a10b3e022404580c7029e168c20845a789f61c4431245a38b42318c861872321be0fb22d0c3ef07d619a486f459f809a10ac04483a10856013464e8067018e4a3c20882ff0432180c2cf4575809615d48ae459fa2b2163a2cdc29b054e41ba295c52b026114fe29f849d075d165619983268b27142486a86c90da2163e93193108b173bac7f186771e6d15d68a781d5085a43549b94573982613f2189c31316990f262738043079114be3c684d7229914ae2478786820f041c73b451f89021ea2235c05104090dbe37c86ff17050d6671b8e45030238d219ec175065d0c6e38d919e85e3439c30442d194c629841e08a5e85631b8c69c429f853e26bc30889aa853f185430f8a50841f083c87342878a2a1444574428580ce01fc10d80d482db05b42c88ac284e7157450541cf9462157451241cd980e387c99c41af8e8a4cc20d4c66b035e459c79341998d9e18220b3c16717da196457f41678cae1954578407d96022bfc3298c2e80171c9c02e81992276002c0e78a30801744ec02e819914a2002c5268615135d002e0e6913b066601744f886ff0016059c90e81a900fa07a4748407da2760ccc02e89f10dfe002c0b3921d03521b740e68897106228f41398a2500fa0ed4235829e80fb44ec02e8273144a059c51e84c903521b7405b807d14aa1b3494690c684e706a436e913b00ba002c19989f10dfe059c90e81cd0eca20d417841cd850e216441c913b00ba059c51e81a9066627c40e6800b148a066490e87270e421c4c38d872505a2293415881e9050a09cc18d8a550ca22894259908d12c20ed424186370b42441c26b90868637171c9998bb518c10ac689d805d05a22934143883905620bc602e913b02ce28f40058a450e4a12cc8468961076a17c2168c2871072059c89d805d147a13240058a450caa303c8dd8a24850f059c89d805d147a13240d4833313e20b8c37f819914a21b7414382f114990a1e3f487f3035244ec199805d13e20b8c17781e9050e0ac65128651053f3d5c52a428785a2043c89d805d11ae059c19987270e4a12cc0b98287016e01f42e4829f0c6e028c57b4287a27601740058a45096642340d48167147a132446b833313e248740cc871b076a0f941e884e9251e20cc42a82b114b223741439127060a1a3c8b3821c850f0ce41b183651ab20354543823501420a1a168d13b00ba0ccc4f881a905a21fa494142f191ae16f432786550d7a295451286e914b2237422e836306ca30fa168c00b00ba059c89d921d147a132441c84ef076a2914738908d03520ccc4f882e30dfe1c9489584b3144a19543288a4d0fa62952164c6e904ef15c43f241cf899a032c16b84f8839b017419a940f140906a6a07805d13b506660b3819900ba503c51e419980ba002c38d91bd0e360ccc02e81a90aa61bf40cc912313e2235c18d8a4d039a4fb474841cd8caa12cc5124199a2761c6c199805d066a06640d481cd117e154c4f88943142e073c51884c9211a09dc42a82b114b249047a142b18aa6454a13bc7e310662b7c60781e917c229320e7c7270e421c4c16841cd839a147489d8a16839b069c0e6836f06721cf489d89f1257629620e6c5531016216467285a30ada3d0c89d8a588353448c4ed4199a246281202ec335039a017413b40cb899a032a08ac3a10b261042065c4f920960ac49d1405d833204540e6800b02ce0174874859f0c46396c4d1405d839a002c2cf84cd0332045406592830fd6223c3f181cd00ba059c393871b0e4a146c3e586170c3a073c1648a4914a6459c13781a9127d0b2639282c91692293a164c7210e261c9498490df0b8a07f47f741cf8aa628fc5a48a38839b066406581150016059c19a87270e421c4c38d82c9039e0bc40e6878505af10a482541cd899a4a0c3f18807117e28342a981cd226a0cf449c41cd917e4a0c3f4885906720cec50c873f0ada073476285a30dce295c16b8a12839b133428f8c6309f2073449c42f1822a06641648167001643a472d80cb05c61bfc89588c314160bc4515831b145a18644d142f18caa12cc50d41cf8592066408a800b02ce0cd490682f11cb627d44fc8199022a032c0058167066a483417186ff22561c9c389878507ba341482889ff0caa193c3088b91171e17340e7433da0964e8c13784f907422b2495e427182ae09c401484d9020a1e3496342f18016059c19a920d0592066408a872705e24e4c4fa42f19cb627e2164c2c900162334507831b148618644d342c98016290416486550016283c2598a1e8593066406582e30dfe045400581670c3e44ac8748a0f1a0a2a82065c00b066627a40b3833300164ffc0cc811501960b2428889e485930ccc27589e485630e8495e40cb86660cd406589de84df1334631904b18260e8427c40cb899a059c199800b0332045439387210e26))) (q (ReplayFast.packedGroup 6 0x6c0f947cb80363eea3e4c01b2135164e00d85928483006c120458f8036163a2b9c01b0ae514be00d852e84df006c13741a38036068a3dfc01b15491ef600d8a968f63006c4fb41c38036070a0d4c01b035100f600d803c82bf006c0af400f8036003a3d5c01b14b5027600d809c8f13006c3c441df8036077a121c01b048518f600d863c8f4b006c6db47a3803649e219fc01b067d1e8600d9140800f006c003479780362b023c3c01b26910cb600d832c8f03006c7f7477980364ff23bac01b15ed1dae00d92188ecf006c9e2474780364e5a3a0c01b24990d5e00d83568d1b006c346473780364d12195c01b06551cd600d92d28e57006c96f434b80360d2a253c01b094d1c7e00d87dc8dcf006c94746db80364a0235fc01b248d1af600d92488d43006c91546918036306233bc01b1bb518ee00d8f268c5f006c79c462b803636722fec01b1ba516f600d8dae8b53006c686459f80362a1a2cdc01b0d410b3e00d82ce8aef006c64341d38036074a2b3c01b0bf90b5600d82d481ab006c06a44ab803612aa017c01b005d134e00d84d2887b10f454c45458aaa15745d345418caa193c5d5453f8aba282229bc559141d132e12d90ab0566449a25fc01b0ff90796159870103ca0efc96240cd8eea03345da449f80361a043a280c90e76321c22e43bf875e14fc26543bd80364d7c0b7844f0cb612ec120833f049e191a1b2c01b26be30ec227865b064a191c25d82ce8613092c9058078824b049437c8a18850f0e942a34125850e0494168c74518810a1e37d8a14836f1b4c0d7c01b0d7d049637e8a0c819b174c9aa40c98cb606ba060c2190c11006e00d80cd05a1009633282b08047044c762401b917e008c00d83070049008e82884bd050d006e25e80c90182008c00d81b7026a414409241b7a0a206dc4554287919a235c7a688c30ab2396c45a42238cc21912066c309004901ae2af849e80d31584670402585a2009489d830e80cf11f43944025804a12fc168830b00ce23b4472861111cd019e01282d10616019c01284bf05a20c2c491861f1251019e30c86151249009625f88bf05a20c2c1de802511da239c47186e700ce07a439a8f5711c223ac2ae86fb0ca20a1c908406785a20c2c47684bf11ce1b9c45f83bd11c612f446d88cd06ca144480391291cf2237a012c06904460efc1828339004a22f4168830b117e0ef448a88f700d2019c39a8f57123e243c49582bf0aba45e2012c01b004a07fc03586cd20a901ae335806904460efc18282d1061622fc37088f714ee033403586d30bd2131c1eb890f0a16135400593b30ada24642d78e890c86431c495422380d2088c19c83bf0609088e25f82230c3223d2111c8bf077a12fc03480670036009411182bf045a247c0ff866b077a12cc25e88cd06ca401c0d786191202244c48688fd24d6249a111c8bd097e22fc034806706da201c40487e3111218644898287216e088c1178e68897f22fc72b84bd06c90efe3689054877b01ac0338ee886cb01ac821850a863731245fc42d180d601a474c8508850f144425e88cc850b0a141438c2d0c422f42143c61b0c2a2f32142ca9b1596184c56742838c86192415a9382848312a461f42338e123942105c6a51ade4672098c5cb03aa17aa05cc365017100060788001013f012404440018002027c207813101e2019c0f9c21b0f464c3a098c8b301e218140cb85b1253a199435287530381044635287230cca16e43c5409f8002055a03fd403148101be89286a480030a14368915d05f601fc00e81510c0a019c10d8307000201bc193849509aa140c38f80d480030c1c302800100df1c94005831a80030c2c183821b050a131c8ae82fb00fe00c400e8f5f02a2053c30186050aea167c2f6820b00da01bc3918719224e0a0c0f98291057e1d5c63d84d50a0605f40cf815d046600045558a8f0c3a2ac2000c30b000229ac536861d14e100062a8830b0da2131c09a8001022204c41438241013d0a1e143806309ce16a477f872f1de90a1e98b85771df504c60bc89af134a423429b89b0813f04d4098809f0f021e5c8f993f31eb6349c7aa413188be0ef42d48fc71ff63fb439793f080030c2c09a8001050e04c43cf877f012e027c06d845f077a3c6a143c6db1e263c44785872f00c508ce63d85510bda0a1c86583a710f2359416887c904660efc311861f17722f2c221d23d17510efe6b283bf0c4224221dfcc2f17da48f460a42d19aca2114168934710e10b46311861f17722f2c25f8ba8850f15443918d6508de159c3218879050e4c5c11987c910e20b445874287850e0b4452685e11c910b46311861f14210a1e4c581f51846188c5df41f38c0a1c6439181f28507181438c872304ba07ce16f86a480df0c2c183821b0da20bec7af8151029e04d430285750b3e17b428084430e2e16f43ea8d5505be0ca41fd82670866126c2a285bb0e822e5c22f817d00de1d4414381f305a20b141418a0485a33c8c76b8f5d0a823f02143c997050e26145ca82d1077e3b647e2891d1e490b462cd836b05a2403c2108a928b373f3c3978fd085a316741b59014850f28bc80e9013151501be3a8830b1ebe05440a7813500da162c143931705a21b6c0008f371e92166c098822d00dd0a1e1438afa8b1729845778af285a34c5c71e82d1045a162c7b845bd8e2e) (q (ReplayFast.packedGroup 6 0x95c04d81252745026e5b38f512201006e00d856d0022026c337868712422db204dc01b0ada0d9c375809b16da1d145a481e527f61994311861d157e2aac5518b3d156d026e04d801b0ada0d9c008822b0dca2dec4518c4b110e1f8c08882e105ca0be443b894b13d606543fd41118022006c2b688a306720b7c088809a85bf1b3428186068223095c284840f0c060444242409b803615b41b380110dd6509c0cc8881060a2db44128b4903ca0d7c04d864d0cca188c30e8837157e2aac551837b156d006e7a18b6d0df20d9c008801b05be19bc33f82e105ca08ac3728b7b217a221c19d886b0fc621dc17782f10f9a29e430f8b7285e325e42ef82f085bf006c33f866f1e860d9c00882df0c0a143426384d506e22dec44290bb110e20cc49088790dae43a443884a31322288432793ab17ed128e27485dd26de188c4d4437190a621544278b65177a2f545e7864f24fd0bc63118b5485bf006c3378f430022128a0cac5df05dd04be17d816082231c7438a86a51a5e010452e405b95ae276200dd35305e2095c08893c30a16000402d82fb02b603d400d405b8222095c178850b000200441b38f430a0e1b0c364821921ce163c0ca81550342086c9e184b90976016c38d87c906522db411586e5025e23bc42489eb046212c20cac6970329016e25d866504ae142c00086c90d863d0c11586a5057e0b7c00580a30e5211dc0ca815500b606840f483711092201c35786e50fc60bbc42a44b99e860fa40ca8c1b02a9065608782cb087a214c42a9329109d0446178821904363d0c1b3801104561bac1878111212237846ee908f092212e45bd907d256a223c40693c321ce3de42c7818f006213ac28a819508e2023c77945158062422c04a81959ef2018435184bb20d2023406a829b1d0e065411880e10166473a275c6650e9d12e64298855109a1ff4427436786ce1a2c008888d0a16181433784b926a6128e1828339217a2db221ed097025e37fc5174367896e12e4008811114fe0d9c42b8855164210f42c484bf04360664440443d84ae130c283850b27860bc4263821b000203540d98155021e2e6a1b3ca7f096e12e43a883670b1212fc10d8199094622041568ae70d4a193433389970d690d9e25b8a7f074e095c3a884c30a164f0c178821b000203540d9942302aa154408784eb0d562f744c8411187d21bac18790810cfa187c311896d17522ebc4448b18802300441b388590a3604421b3c4b706ce220c206904a86cf0044221811194d6187c58c40118dd6004403184cd02220494343868b087a4d641b3904b0bfe14549228b87032e0b9c3738573167201340aa45158dc6338c08e872a86cf133421e830f06cd10f6302850886cf0c0c0ce91bf06cd049612b81252096103c21e821b043200041378b3902aa17f444e443d899a128c304819d0ba209bc3918561169249c2092c257099a0c3c0928509081e180c21e87230ad215845a4912e887b1b8c27d939f1a0605843c0412583320c02088c0112746018e3758443177e187c4974011896e00442b28ea116ce44041f68c9304de089a008c22b00221624031868b097d018e2c4856d14fe110c09284b900c612fc10d84a3067210f48984011896e004453f83a70886049425c80630ea21bb436b93c30222130c28593530cde1a2c06a860528460c142a883390e66229c438854114210046375830f00221a2c446868b0d12130c06a85310a16181474c44a383320c12031c4430dd6128c031443d8672110c25b87510dae22a485d880d06da0afc352864d0cce12fc44a835b0a8a2d4454792b70b15044622184b714fe0e9c12b87510a0e0bc428593c3098e136410d80010986035414e81b32846056c0aa81110e46154417d82cb09c60b7c0cf828f02ba08d421e44438c46187428a8aaa887b10f45e5861f153110f636b84430c3e10f479e444388862ee2008c6eb061e004410d880f111b162425f480f8dd60c3c008821b09721d4425b84c3095e023406a853114fe142c98683a710f20ce40ca8983022202cc15f888d114a0eac5ee851512e1004612b94270c1218344c186cd0022103c29888a1096e0fa4261808d01aa16f44078bdf0cfa414c83f8631210522962a2897f0aae25da2a2c5150a89228625b84568aa71b942a9857117e9227639187190d4922364b2861d12c522262ae8e6e90d721ac30e8b5091072d9c1f69100910315b4993487d8f7e13fa43dc5890b222e1a43bcb050c3a2c2a42ccb170c3a2cd242bcb150c3a2caa42acb1f0c3a2d02429cc250c3a2f1a427cbb70c3a302a426c98f0c3a25d2422c19d01a9068e38181a2907716048bf44ab8f1a1024366850b0c16162410d84aa83230d240c8483186a2086c407823a80472d04605898f00462de2407c2ad055e1f1a405cadf1aa230ca377c0230dde2da2404c2190c151ff62ac91c28ff7377c67347f786a603523f8c409209514fe26b87a28243040c09045378a6e282a139c53f04e62e923f6c34b0e81136e2b284da8d2b0cd41cf4519899e4dfa011c51900451a4e349869501a90fee3498f9d09360fea26ec2e50336137418240cd8e8a1a0432d80cd08b91b6e89d81e4888303d436d41e58882285a066c1e501991f8626687a28fbb043417e802e8fa742ac14641bb818e03440dd443d887a2a323e8d0ed221507ce25d80d48037) (ReplayFast.packedGroup 6 0x1cac9858663173e163c0018f2f01822e1c69d868b033207ca01ec6e7060e0bfc01e835303e501be328843b10dd016e2ba84308023157c3944001800200444d48619149100967028df30511008e3a984990d3e13043e4838c80231bac14f40018022008c1838753004a000426184af037220c406a8353053a0e2a012c30706920e1c099816d00490006008895900460c1c36b8541170201bc000866f09321a7c3458b85017e1a3406a8b6d1a1608ec25d86e506722bb48cd914a800300442a0875300460c1c98d800106a20d4c02d860d0136193457686a5095234ba04dc01100460c1c000835106a6016c30386cd12b212c45b683390ea6026c286412582ae056c024915c813715b42b3819500c71994352405b8ea61d5c24a86a501aa1c94220400180224c6c03789590a822e0401183070f8e086c04d819f16da049425d80d503624c1417f860705c210340008153021e016c03186e524223b2c8d8885680b71b940318ecb00b5067e18387c704360bbc0d8846a8137004498d806f0a82256425684a916da018c576919b1e6901be00889590a822e0401183070dae026c19c835309622db4372806f0cde1a6c24c800f0e6602f468588a7097608aa037c01101360d4c1a8875300460c1c03780d505aa03d427d8390832b065444c409b80460044183806f01361a7c345823b170a1a3204dc3070f8e08643f8809b04dd04962628c1b01ee08ea037c497274500961988ab4804700940918022804b009401184b7097a089c44140258046048c008802515fa0d2490a806f24d2064c942812480df0044011802515fa040c53e800c804b008c091806f002212a433284bb017a0d4c011819f0ad215043a9924b044e4b2401284cd03ce18dc02b85090dce25ea0f3c0110a8216444a0419f86a61d4c19a8025044e4b22037c023024601bc3f892688253133c2b0857e80df008c09184cd002202fc0118959025201bc93840bf895a130428a8667017901be2b08518804700444ac8753017e008c33284b3096e12a425d8b6d00c602340378201017a033c1a9819f05ca2bf4198816f25ca1f241c684d10d3e2dd4866843c833f00440118665095212ec05e895909662db4372808d096e02fc0318199032e164461b84f3129a154c4a7419986a619943a985071c364d4c28584d9261a0c140bc8605033e0e0435240bd8ea60b5461080d480df008c25b80bf0966018c008895916da12ec254866505b24c6c19a866f0d1619fc85e80d506724a140c984b915fa13a2011c01100462bf469d806f098612bc13980bd284e1342037c023017e00444ac806f024a2db403192690df21b941bd816d8ea6196c1fd867f05aa1a92092cd3b15fa0d2417284ad09820c1405ecb971aaa05bc1d3406f866234ec1a482e50cce0d040b68249098202f2011c0bf002225643a985411702008c25e84c3095e2db41398201033204942c484bf05aa0d440374199898612bc1398541036a035416a876706a2086c15e819903ce0962092caed0dca12f43a986d70b7204942a8855f112a110c4c1895709e621a453a8a951522399c54644f38c3e188c4b68b190dde2eba139d31b0d1603541a984f2824b3cd41398623024913ce0da9284804700444ac8541170202fc0118b6d00c605b4372837b95da146a011c01112b215045c080bf0dae10242798aed0a2a0b5c86a850b106e181c2b6866f0046479c4388511114e42541bd451ba33648420b6d2690ea605b228ac4b10a82146c28a4541a2e619fca13931b0fa9146e25884ad05de0b543b3821b057a18242e882588a2b12b43a982ef05aa01be345806e89f71c9435244f38962130416c83350cce12e4274c6c505ce309c00d42d789aa1644286402395da20dc16b861f0046268c1e189a085af24f479a837b182e2de42a48b4082e7030c0638596804721e401186ad02e5008e79a9205004505ce3728e0906f505b627482d9066a199c00f87c501d64a8205fcc7b05ae00443a980bf242a15a425483e3079e11b423d86e716ea13ac10081e704b2134c01784f302e605b412082d506a2086c34582bc83cf17440f344f38dce1f720b9c98902e60092275c3350f8902fe00882d712b202fc750849724d2338c2cb40bf9d4202fa268c2e50692134205fc2d726ee00444ac9269017e318c279927089d30b6498d83350cce006c345868d25ee0d2494240bf8dc61d4c2b08e2715ba02fc1cf891085af0b5c63d44d1845234ea0f3c219018243040f344b9817a086418244b186a60d4417740bd85b24c6c00d92850d1602f43ce44ab8dc61b4c38884fa84af1b8c38284cf0da5004612b87f10021128e0428930890b1b8c269878088d74c14303842d02b50bbe25682ee84af004416f825686f72acc30f8c0a85bf1024255850b0f1a435426c84d505be4d7430592450432065c297808102aa1b542184257802212b4008840904ae1b44284425780220dec10d82570dd6130406a819d28210dee12b8011081218347b7868b10f60bba1b8c72525c50d9e1ad835d01a9095e12b801085e3002c14742ef8982035212bc4090a1508ae5768871032b47dc8f7412584e61874551855d155504462b4811109f613e41e78b38822315a426884d316720f8c280409b8ad222749348d2e80370a24235828c8023006c04d866f00221a1c5b689210ada4e8a04dc01b0dd6))))) (q (q (q (ReplayFast.packedGroup 6 0xfba2c5c5b718cd09968028edf04ca40aa2c1d06520c6106473a41bd818a033c0de457f84da445a2bed2c3060109ce3ba82728aa73d7c14845498d6e13ba2a2d1cd09aa4ec2175c33305d6092487e85830019150602a82028a63171468d451b8cce031416d89950511146606c8794833f17140cf44dd86ba1372142d1690509145606c8a6e8613079c34840c18ba20302147c3330611079e2e481e683a31c4c387829103a20a3a00cc019105d144637d892c888f111c322446180be473a1f8c6d7275100de01b846085570aac4b942638df60fc20a3c14704c5142e330875489f71bfc74844f38cba49b2274c55d169513463a88a2289731b4c62a84f512b909ee38b871b051102a613d80a8896313542c09292894728b42ac8a42893f15849c9448587b6489223bc16f08d6152c36892e488d705bc2a6416b866600ac00e87410d7a09140b580d4888747342a54441a14241721efc17124f50f3619887ec852b0a54a0f8aa886af0d5c96043a7a7b60a42073c0e705190e2e8c992a086c704a467143418dc61f8215ec4cd0ac2151c2a682570b22398214ec7b502e90a562ac89a6847724c49d2422b853a0a220f9c7510d4906c63d2860880bb1d4c1c4838b03620b5202dc35f067900f670283408027016c7ed4001807a02e415282ef000200f4380801300ba0af2083c3db0579017626686e10b8a2b245cf822a802708ec14a803d03e60d7c1aa83a7093e1d140008bb100261c043708363076a04542f2805913b22c3402e86d316620e3c2c784c7079a459c5e08b2f1c12194c0838ad480bb00f438080010bca1b845cf86d105ce01742864295807a0e9c000874517b2489408a90d483e700f41d387450e020004370873f052a07cc2f28b9f00ba0b9c0ea830483e700f43a280010cc607cc2f44295807a0e9c3a2800117b21b3c2e582948027004c11dc03d041702e415282ee80631364989401380020e9c15e803d11ba02e415280d509860e9c01e874507be04545d888dd01720a9406a80d7093e00043318bc108822f6c1d290a72226143402e8bd9260e1b3c0188057009a082c11d81131e8e38cc7a28f29045e107c009405d807a0a9446e80b9093e1d1438080010dc201640ff879700ba242c2cf82e5132a300c9d34441807a0fee15280b904810f7e00083a706c7067c82e420b8e8a020c46e80b9258e0c1418387390416167c35242a586c61a3c7d3422b854a0f4c11542a58b8a17b42f493bb05490f363708669128e017419b43a7807a1dac00042bd81960af43919308873b0b946ae4387814a45ec41d437b871615dc2dc415f8cd6057a1b8c5e50b1d0d0610e82ab05110a9637085e90e1e1c8c43e422b8b8a0f9c242403d807a12f401e800104560a9425784c30b8a15f406a84cd0a6106968b385f11eae0692121c4a3016108ae000803d045612dc1bd422b8b8a15f49858663096e130c1d2834101aa10345f2416d8f0a15840b6850683f31b8438188d2833306742cb41699c0a05a205ec6831f19020e10e8bad17cd00f605e80830dd6000401e87890cc607e4187819883f302f4000803d09661e24331838703f2459c1b884b1060907e6000803d017a0e1c8a884b10455020e01e80010cc6020c1ed8242810700f425680bd000200f425987890cc61b841c3808307be0f342f2872b074e06a48b3837109b2141c182816d833a49c2041c001007a12cc05e816d070e198c3c486e10bd22df436686c70b92172c873845703f206a402e81fd07f6020c1828103258206741ce859f113907e6433923303f10e1e33183870be10dc66f98e05175a37e40628371053910f626c84290a110fee9c483fb018a029a1fdd3891c0a2eb46fc80cf0f620a32041c507021a07e40cd8083070a15d4182859f0f560a321d3c3cd07be198c37083a710ce17943959415085e142c8698154874f198c1c3cc570bd507e60fc850685bf0d74181416d800202f401e83070cc61e240cc40bd85be000401e86631e622f841c387890dd602f4187816102d902f600085c50afa00f43318f31095a12cc3c484c1017a1ea41a992530cc64c6c16c833522ce19fc011879d05190b7e01e800125de0b7a1c3c42b0aea3f6a1bdc663074a067c284905d07420d06331905d18fe17aa15ec4cd262500f601e82a5820e1df214ed197051909ce3738d1a84b31334255422b8ea607cc82e80590dce08ac18241f38cc61b3c0f94243a61217a436685cb0ae508ee11d86190c4625ba11dc9490c2e254205fc753017d08ae3318131175a4c6c0ff41f38b960c145d68df90d49079e1e8905c8383342c98d800f0265067e2e4820e83334b1c0988300832b0aac9c441078c46185c4d5409b818e03440e0403d8dd6000401e91ff17c201642e286630dc24c2c083809b261213349048781274a4a9c26241078b8a4c2c01e91ff17c201641f083d10dce041c290816d0e0e4e9454292a71b9105b62e286e1173e000c94441078dc247fc5f085c5261601641e886e702da0f84236914f08f604bc44d858f020e03040078154825f24c4097808482db0bfc1218304817f0cd423b83f2807b47fc5f080590b8a198c370930b007a026c98484cd0f024e941a982d5017a03c4075893081370fac1d282a4807b171498591ff17c201641f083d1007a148404d84351509026e8ff8be100b20f4437386e10b8a) (q (ReplayFast.packedGroup 6 0x3d47e9821f05e706047b2421f843e40dc24780f7205e0a6c0788e6301d63b7c019808f01ea035c179885108c10bce0788e6301ee08c4817421fa1ae03dc817829b0cde03c473180eb1dbe00cc04780f51fa6360c6c3903b02920bcc7b2821f091640e49a88910843f06041d080d708c2071410f80f907de1eaa179c0f11cc603d47e9903b029203dc817829b00be03ac76f808f01ae40f42ce8491030a34b214ac1f125d106ee15280d480ff43a4382919b0aa201fc67a81ba80ff01fc2518295233612cc30d853680ff01fc3eb86f303770004a02407f80fe002c2ac407f852a1c6c0dd807f0c3e448ca0241bb84ba0da419b82e50e4243a42e28b30821b06ec23f87c9021904e609c850a85bb1b1c6e3866b0bd20f5c23d871305ba0224a0d80c510560a3216ec46d025f04bc05842c1873e4abc394426b848a0a32128c2f310c61fa42f188390a9108de37085ef0e1e1b4a119c113046613b20f6c54326a906463c1846508ce122404a80db05161f7c0d581ed046e0b04135418d892e2112049c0931235031e0008753088e34ec1278afd06620d2432d83b70c7e0d0c16e87c903220b9433d844b0c824f84063820104a21bcc3818369080611440c68d1b0246139479544518ea6358c394853d08de0ebc86d850c86871d4c39b838c831b0c4431483430319112e19892e50d5a26ca1a1c2a709223e1439792d0831b0a9c18887030c5235cc394853d1ec606341a188011006112c247902308de436a225c2a705ca19e42f987cd0609111e1db8afd01a2126c24e845122dd0ede1988d3b04a20b945ba87cd0dd9031e9f084f327c20edc381875306620fcc57e853d088e031c25d8454888f1c0c3a9833107e62bf429e93e1076e111c068846f08a9111e2e3844b0de1100e9c78403167e488456c440395962cfc57f40278cd6171c12580b7088e009c20148338ca62712418c5af225d20be5eb8b8d06762d62197c1fd03f600ba0cac6cf0329076619b81d9065d1bc6331918d09262df47c68b7d1eae016437083a30de11e1e36990ed02121e1a412ca8915020cec5694811a50a0cd4073406f8aae01ba407c5c7113d1ff60fb8d748ff71b7481047f9801635e414843ef8a0643b2059c15b01662522046c667011903be00e83ee811b2b94077808c89a7134c27e47ed9dde389420c8eec80cb017c0328e828fc33dcc09e84191ee9123681b848d20791f765bb8b1b05191f5633580b720611f3670292c3064d1f1637086cd0d8e17243e247c7a2ce00bc0fe83088f8b1b9c43247bf8cd6172c0fd85ee8ce31b3486784d281cf039c11541b9a096101c59c41258372049231bc6710ca618da3d8ccd918bd1eae02c802e84af1b841b7825724ae0b943d4c5c7166105a60ea816887a317a42f580590b1d09c61e883e50dcd049613881248f4b2b4c30a8c348ab315644df44e18db213823cac4cd159209ba3bec2e906011dd6146829103ae1bfa3b3cd1307da13f2359c2e511151ac62e9820e89c3138435886b310c2178a3b1c1e301d1112e3328645067e093c22586428eaf3e1c1aa913d06064c348e585088ab315644dd46938d2636a22b7c7030add03b607681588da31b442c747558f7e00b601691048d0b1b6432b81f704d50d963428240851f113c03c828f0d9a0d923a7c00b066d1ad635a90308e4b0f0c277435f86be11722b7c5cd0f0109c62b79100824b06e413881248c3b133c30e4031805600c21bdc5d10e490dd63828703220e46a405887010942066438687110e261c1c156902906ea0dea037c6fb00dd05b6266816c85071c0c14141c3838647fa0d2c66b0349169e37185a6806f109401b4195832a0c123a0c307038104ce183834902651cfe33f931a83230c1c0c843898ea60e7a16ac33105aa0d2c1c4473b8e061cea35ac04f0d691cee05b81f90e61197626685728c93159406540bd8b8e197432480bd26650efe36983bf0c851cce069913e84e30c1c0dc82708e630f9c1e9827280bb0d4c02e472b97b617f2392c2e712a91c5e266871718c5162e0c9858a8e2f089c98946ff86921cb2378c5c70e551bbe17286ed86920c12375c3b5244903be07782908dcb1a0499946d78d02317c16892b28d7b19ac14844478666092c223450ba28e0852201c50b00a6100a35bc19b01a903b6a0c80ed02ad1ad6074852d018a096a008c751002106de38181b68d5b130c06a46ab96c610ec5b7444b88960352351cb93174210ec5ce469ba1da1d8a054c05101511a5e8c78bf08d23199c06282d3056608ac23e828c8d1f28f42ab8a248d1306f41c646838db2316229cc43b0a7119f637f86fb16fd18f631e85068c8b0cfc32240cd8e8a1a0416880cd0e7519a632a870a8cbf19fc2e68e2086c7480c1b141a7940a069c52242578df21bf460f41af835e095a12ac0cf04aa45c2311cd0918a2190a20bc4171d1a107c8494417884a105c74744f19c9e188c7f244e1902213c4704885f09c118de37c873081d303a414442538cbe1fe4129864280231c14008462388323f9a30ec02b0ac2114c37846198da24a4a30bc1010a1118362c4858505a9181e38185cd0a7f44dc29f802e8c0b1c0c2e68d1a87df00ac1f745ff89f21c8c2f745fd8cc6172c2f74141a07605047b245f78bfa17dc2fc90888bfb40dc2fa903e84a70ad412945df91fe42ac98d45dd80ae) (ReplayFast.packedGroup 6 0xfac94e8393207a06443b0414982563d92081d03501f30e8c026842f1da101c60bf800d1e5a03f47b280711cc6037c5a981470f5a40d40b2809f8a524332038c1a1001a055c7b28f2d01fa04d447c90351a4e01b66558792807f038c21b4039a6823d92006cf6501f240d409a806d02063e6c038800d1cc600e4624807a801b00fc0368071020a00ac00e8029001a40dc6c18d87085a43443a6853f0b8a0792038c0f9206a108481d406d81f240d481d803300da104c211809e80db03e401f80711f3605240368e6300924404093406d9fa603e481a903b007e166409a806d0282056c3bb87b9153e1bdc76f414980e23e6c81d803f0b3204d40198af90f4e43d442087770a46137c0a487d91cc5052609a828a80e301840a6903d031e06c403880f90a663474091814b1cc60c44294800d206e00cc24a87c9024e0a4c01f8599026a013c02a8edf200a023c5fc80d90ee21d6c45684911b22052481f41b1a076003481b80f9206a00fc2cc813500663f4c11e8e6302b605043bb883f0a46137c091414d801a40dc07c803f0066099c68f8123029a08f40ad414d8b6200fa0a0c03904bd003600684b7007d00367b281412072121c019852d1dbe03e481a84632076105409a8cc9039a208c29490f515f23e6c081800d05be05e20a0c0330a5a3b7c1fa803f0b3204d47b28141091a16c47e9814d277e3e6a0a6c14d153d050681d80f9206a105401f8599026a3324411883f0002149a07cc03f0362157c07c9037038605048669038838703e481b903b083a072207cc1b109ee03e436a4141806606c428f8edf007e166409a84870386398c3e08f6502963f4c06d8140838700cc0d8851f1dbe40ec09a82028363070c81b903b229e398c20e914f1cc64f6c76f8057026a2fe43b88777238a20fc15884df024e040c0d88f64856340ec01f8599026a148a0e1c03f096e03e436a84f521ae015c01f8d87135a1d440e183f281f30da47b281031f3604d407c841308560c6c73140f99eca040c7cd818701f240ec01f8599026a48fc8f990f50f6e1ddc54f8fd321f2398c2138bf88393453c73141aba0561454817414183021f0c19f87b282432fe406c8c6c807f0484019803f08e214b201fc1ab007e398c2168121092612cc9d98508807f3b7c01f81031f3606ac209813517f21dc48e28140807f01b401f81c91cee39620e4c2c3206a06ac01f8e7708263b7c80285e10002189a090d039058640d40d5841320760484027804900aa3b7c73190051cb217841e341219eca40e415881350356104c21690372672208c87a8af91f3600fc090814b03923f4a170c45f08c60e1476f42b19eca0b0c81a81ab082600fc09a8e63007201ec3b891c515f20ac203dce63026a01ec5fc82e086d34f6c76f4343894a035219fd1ad238a0ff400a923e85c33b7c5ef88b11cb106ae81d82c3206a06ac73184230db600fc37a903b1316043c01f8d8505c21934161833f033e17ba19fc03f0efa39da170c07f22560b84180409f813e398a161c77d007e1b52158cf8b1f350a2e5fc84e31dbd06ae019809e82832be47b2403f8066050401f878b253a489a01fc1ab051640e42099035072e137c09a878519723b7c01f8463078a204c40d91ad0ef64ce45fc9037085a398a145d03b028200cc24984c50356137c68e8455075e471c86d8393076213e438c9037082604d421892db18563f4c325903d267a0c0a0d5c141006613d455781ab08260a2c866891109264f7c31490370066035419f8293207e17dc24793e2851706ac2178e63028200cc55790372076015c81c81350406087e62d8ede842b20f429241ab828200cc55790372076015c09a92691ade1e8481c8c5b1dbe080c0448e62828300cc6c18d87035640ec86c83d500ae13d423c83e1056244ec0058cf30112398c72c814083632be47cd41aba1b206ac08d811d09ea142486b869d0361080e20e8399090e416c5fc41ab8e3615a46c18d872076436447c83d51cc644ec6bc8bdf0283109c0008a9a826b04d40a08e6282771a7c8174135826a3f4c09d8c2b1e59052615a902a827740ec09d8f64826b04d401981491cc63d9409b87c11e5905260d0806d10a100ce07b80eb01e240bc76f8e63040600cc1188214806703c473180330167109c81d403381ea3f4c17987770f721dcc3bf87710736080c0788e6301ea3f4c0758edf01ee40bc06b80c500663cb4736828b03561454802825d06d640ac6e681d720660c446b589531f3500ce3b9877f029240fc0788e6301d63b7c01980f7205e035c05980970872145412e9005136e40aa059c7730efe03c473180eb1dbe03dc8179039058640dc059842917be40d423183bb078e348412e82610bb240142a0902a816703c473180f7205e08c407880f5016505260a4903a840703c407a88508293087c81a80f7205e0a6c0788e6300be03ac76f8033011e03d47e980d70846097c3b88149207a12440c2885a8293035c07b80f101d63b7c07a8fd3043e40d473180330846097c1a187730efe052481780c506d23e6c28c8515012e051c81c902b04ba3cb443f80550c8218e42f4820286d31dc407b902f053603c4731805f01d63b7c04780f51fa6035c1b480c3018a123c245903720723ddc1918543094e12d40b98c011a110d0e1a1877286d30bcc42d43438efe40bc21c9004843f))) (q (ReplayFast.packedGroup 6 0x54819903b207a068401c9039001a3cb4019804500be00ec14c82a3205e1f2c0e3819b200a3e6c0ab80fd11f240d42f08397028a0f2440d879a80bf01847b2404581c604ea01dc009207e00548198183007240e404a885b0f6600ea01fc183007704d401f813a801300548198183207600e481c8095001a3cb41538009206a011476f803b01b6021c0e4805f00ed021e0068f2d008a3b7c06d801520660a9c0c1903b007240e404a80871cc6017c9098b531ec9021e209800d001240d40d08033009a055c0434077a2c6097a022c00927b640d2004c01520660a9c0c1903b007240e404a800d1e5a04d427380711cc6011400480931dbe011c03b803920720e5c0068f2d008604d41e28819088a0462049c4630f1d011601c9039012a40ec00a903303060a9c0388e63001a3cb402280471dbe036c23193dd2551011e2098f5e808b00e481c8095207600548198183054e01c4731800d1e5a139c1da903d0126036c0718edf205e011c1408097102646b40229037085a2aec60190050be21404a0e4097807240e41cb800d1e5a139c02183c9078a178422f80a92009024e01c9039012a060c15380711cc60e5c0068f2d09ce010c909881705c20f12038c05f0846037c8b18140802b40ec81e8033033a125c2de902b002a40d40388e6300be108c06f814124860b3c81f82f3012501c681e803300e20b3c81f4071802a40f40ce8033092e16f42bb807080ef117c1c24071a0560a8401c90390c6219bc0068f2d207640d4273842100e240dc216889d0a0220845d94071808a17d48ed4015839240ec21380df001a3cb401a903d033a00cc24b85bd2076097c3b9877f27b63b7c04b801504c901b673287a7104e332201cc06d1dbe00e4023803308e2029a01cc071207a01b476f903b0866398c01c80af206e10740068f2d026a4f6c000903509ce085499f407180e201b42388ede80e301b476f803301560034796809f206a010c24e80711f3603f4048806d1dbe40ec09a803304ba02ec010804700a211549288e63200a14a4314805f08461eec7e981df0526091c81581cb047e1f3c921875d00ee0e540579036817701b410f409f80da059476f407180da3b7c21980331b06361c249847100e240f404f853d070a029c6758e630072008407080df08ae40bc7e9866106fe09fc2db8f80813f01b499a8ede80e3150c99a406da0760034796813500da3f4c07c903d092601c47cd8543219a40d42738f6501f61e3c22f80f280e301b47e98071207501b681d800d1e5a04d40368e6301b202ec81b841d17f2040c7cd8147029a027c81a410380da398c09a903b017640dc20e8bf90eee20fc3b988150ee246b4219817d207a00347968543219a40d42738395031e1da205dc43300da05f481e81970066077c24e8e63207600341d480bb1f36150c19190b902ea05dc00e8109049e05641e6810c81770ea406c800d1e5a051c0c4815b206901b681d800d1e5a04d40198d8301760ea4081903509ce10b4868812102c63d940858f9b00da375a085d1070b9a064c39b810b0d26093c0bd410b9a1200a400e810b0212141c3038322820700cc4b540bb801a040c81b903b1eca105481b8395001a3cb427381a1026a36046c2818703163ebc3b480bb061a1e7c3d388151082063e1e486110a49062e273803b103e208c40a883f078a148c2ad84690b49061e5e490f7267d03e6219817d001a3cb401d903b026a00cc06d81850b3a2eec0d6845f01f21edc81a920f267e40dc216812082c70034796903b00660484236903509ce13540b1850682fb398c06c803882c714a40068f2d026a150c7b28f9b030e2ab2090c49b21b629fc26240afa076003479680331b0611c4a1690db19c602bc214842d206a2df473184e701c240bc05490051cb2178455540af88e2436c1d4849b098a419c008800b19d500e681c903b001a3cb47318035026a00cc2498039015e131420980770ee247145e48f64815f00347968035026a117c238846d1dbe40d42118120807312dc2cc903b001a3cb47318035026a00e403a8777107e02bc6d29034815f124c00683a3219a244467184bd20ce505c2e383e88073124c731800d015e43346718038815f166481d800d1e5a00d409a90350846139c9be4039874612f4833941707d2179472c401583920034796803b026a04845fc889308be1dc43b9825d235a47141cd9143031640bc00a8f9b1bae137c0ed82070d3e179c0068f2d01fa00cc0c78dcf0afe0aa418886430f4205f40b14015a05e01640068f2d026a00e434f903f031e26b481b80af0726005471f8210831f40fc2f29333122240e40c790370c12435a0c7c399015d00e6817800d1e5a04d415481d3007240f20c5c25d00b20984955902a83130034796803b026a2fe4090845f21b607b4294814d1f3506060068f2d026a00e20b2c03327dd056e0ad84130936342400680331b06361c236917b0b7617343c384c517c23a841f4415b82b6104c2368d090746126c6f585cd21b6389c56183e90e4633ba0adc4130066433423685431e124a720a6c00d1e5a03f43b8877307361dfc0b280330316062481e9033093a18bc2d481aa82973d9408bc181001a3cb407d806101b600ec04a8135006636046c2812b062a1e7c8f990f50b321dfc8a187b7068e046408b845f08c6137c81a804d085e) (q (ReplayFast.packedGroup 6 0x276c0368a550b82024c31a886d2242011430d8a80808b2b7c0f48044812727c411c89c280df12f40cf84c3096e01c42c384bd015616240309265001a161433186e10ea217ac457812f0b5e024c3528db900dd024e33185eb258201ba006c5850b12198c3a885c5097e1a2c00686a480e3130c2c285890b3e12dc33186e10ea216ac038407780ee024c04b86e1095e130c2d58d790aee027c4b3859f2005027e2d586e11af2297413c93b917c21b340ca40978c1a01da049c4b700c249942bb80b080ef19bc33181f280e3002c16085bd045501b65ac8bd315d62c7454d85c11065003e2d880610cc612dc8c6806d00ee003c33185b50dc212dc030918d00da1c4c03b837300e2130c3a886a504f236e2036c6630dc21d442db806d16c246a4352407780ee4c3a043c6ab16fd01be037829d03b101de86e837d061e0df4038866300c212dc3938751097a01dc0d9800b0e9e4d4c87393a300de4b5c19e4077928201da03cc3f921ae0eb42f74077a31a0a1a023cb25168e011c599407197c2198c2d885eb01ba4892036c6e10cc600443a884b7095e16d41604061896e0182035c48f0bf63a7a030c66300c2171c604806d098601ac8aa845480d7171c33186e100d63c240b783210c8901b603085c700f213ca031c34d202101862e386630bd2171c33185eb097a1d442e380630b02136c26a806080c71d442e392db00c6198c25e86230e061b8405e910f07ee16bc1d2850480c74a7c8c0401780e2005c00f80630e3601b4172825500ee12a41208367045247d203bc0c50186090200bc07700da018c043801680ef018c3a8874500ee0f8c1e7806d0e36133c1de8093005e1afc4a092e51ece12ec626824d23e90256374863680e3158c031871b089e01c423b824f0481024e01483de810f018c38d871500da021c8e6407780c61d2c03b809307ca0f6417282851ece164425d824104360d9c182409385ca018c38a870518aa018c036871b00ee1c54043806309aa1ebc0b8802f0e2a1c1459885cb096621ca043c4d5089e11344de86bf1bed01de26a8563187641d2037c1d7208d018e031807100de473422689bd0892474c25d836680df018c2b180770976033c0b7806f031a152a03bc563048201dc0438e13063e0c742bc408780c647d203dc4031abd01de38285630cca384c03b86c5063e1ca203bc665097612a41208367060a085c04140718cca113c3ff864702de0d92037c16f234a11aa031c06d00c6113c33291cd208e093404340638cca158c38280630e520c8470940638d86158c2a3846b095212ec31587cb00c501b603886650ac60ccc382806d0e5211dc0378245048101be02086c5066619941468595014212a41b3406d8ac60ccc3a8874500ee1c54038806d014211dc037807b23ea313203dc56300e209f203bc0710ac61c54036833308ee0284122827d01a901c603783330cca158c3828543089201c403b872880e30ccc36292e500e23eca03bc44900de01dc2c8859e80ef01dc226806f0a860ccc332807b22220cbc00d8245010f1644120407b86660a4413d80a3049200ba03bc06f089a11242a1833300520074176877925ca01c687e84bb0b7901be147854480db158c19984770cca1c146bc826b048101862af85470cc641742368cee80bf0c1c092404780de2762022cbe100021bcc4ed89c314a2170441989ae80874c74745403b85ba02fa01ccbd918ba489201bc91f105200dc118822d1cbd00de73e822f202d00d600586bc806700a42c94015885e417421690d4801b031415793f48013005401d8009085240d2004c0150826003479680091cc600d4019877300f500ce0068f2d2076139c09a80091cc600e481c8397002a00d42098037200a00cc40a83c508be118c8cb8ede802b00247318015206a1094021903d001a3cb40048e63006a060487a877700f5010e00a90350012398c01d800d1e5a04d42818159207613f4273842312d100560048e6300663d949ec8edf0166003479680fb0012398c09a93f917f100268a78f65001a3cb481d903509ce00e481c8397008600ec216849500123f4c09a803308423d7c76f8463078a204c40c91c5088a2f246eb903d1f36065c3cc80150cca1d4c16a853b090500ee7b28039207240dc01d9339083640ea01fc4a50e724b0201dc00d1e5a04d441190f527e500562d8929c801300ec01c9039002a40d40048489030a025481d80711cc600fc01c9039012a005481a80090912061401d80711cc6003479684e7072e04d4209842d0c9640da01dcf65007240e400a9035001a3cb4004812b0076398c08b8edf1ebe003479680fb007240e42448135082610b40369036807743d43bb80b5002a40d409a92e6802b00240068f2d1eca03ec00a80b5027e40ea00ac0091eca003479680fb002a104c01c90390912061404a81351b32071406f902f2836398a00ac00d1e5a04d47b280150bb6398a00ac0392072052c1b4400983420034796903b00760024731803504be1dc48e281488013068401c90390012121c81b800d085a005481a803f801a3cb481d84e7034200e481c81351eca055c07d8fa101263b7a01dd03b001a109c7318015084240d200ac15711f1002681d8009084e398c01c9039008e052c76f4009801240fc00a903320760034796803b1cc600d412f87770f7200fa01dc009207e) (ReplayFast.packedGroup 6 0x1c140048007099a096427c90ad016214242838375011f15ec8d9408982c2456404440778012133437180af00ee448c18583010e1a07841374077815e318c266939f00ee022e01b811e80d3175c34d802d803e1d8a004c6cf00124dc4016405b97262e845d186a31db500b600482e905ce0b9436580070016133437190d918f613e43aa87230d69002600482e705d2016c01786cb0e6200b41e782e5000e002c28d80a680b7002c00482e705ca001c5a7820500b30ba4365873080130b9c17280070016016404b400780120b9c174805b000e00bc1d4904a800f002417382e900b61334017882d0116198400486cf00b60b9c174802f24ce1b8c00382e501be4e8c1d9840b0c8601a4381800b0d0220c2045c00905d2001c02d811e80d300bc088822680b7001c02b8077000e01540008057009e04745b3804915b60c3c0df80431f863f9476787911c9d001e00482e905ce0b9436786610e061b8c02d808b0ac20af403491e5000e1fe2045d04b0012016c36784cd05fa198486d8c7b07ba2dd4311405b80120b9c174800b0cc2016c04586cf0e6a190c330869f074d022e00482e709a501d61e58c7a80b7002417384d300120b9c17487030e620812004c009099a31ec3818d1b0dc6036c21e83dd036d002603a87031a3617542e9805b0b8e1814330800b099a1b8c3aa803d167206dc02b8049009e4e7c5b3922905e21c643209123000206fc187804300123f947e18e4f1fd23b3c1108463154d01d602d87031a36171c38184cd0dc61d540db804f15b5016e3818d1b0b8e17543028661001600dc03a805b06aa02d203ac7031a36171c015405b860a0b2c01e402b805600a4266805b087a15cc3c6913b0089016e03a805b00ef02bc3c2405b803a00a401580750cba022c88081bf1b1a1b8c022830f00b600040218fe509e23f0c2f08a1080eb00ac00e84cd006e1d9a035c4e51e3100de21e8036808b0ba401480772821010e0d38942806f010c26c82e9003a00a49a5863d0062327401b8375008900de021803100560074014863d2696128464e806b09b215bc01b8d8d0f6a179c00593db0ee901ae26c82e900564b24022c89b270900de01b8043269600c400e8c9d024613640358fa100b63634022830e80d7010c01b812300d6007401584d926963274018856f05d245ec1f68531086a04ba035c01d00520f841024043806e1364015801d0052022c02185dd26ee1b8c2b4934b0c7a1c5c2b784a100d61c1c387871306ea4b24647872d00360822035c01d01161b8c9a585690e2e016c014863d09b20ba43128305033a09041ad83510e9e1004187405b89b20ba43be81610c49010e0fc86e1006e007404582e90052048c1f0934b0c7a067c8bd84b927720dd41044037805600a459c843d222603bc01b801d005200d416e87b4806f00ac00e85a1006100d6370827106e1001605f8e8107f6082c00287450cc61b5c07980f701d600d402d800101e21dac05c87010dc21a943378bd90d9a1b3c7f98037020e010c37989ae80b71c0402c91510f6a1cc41f540358e021b840058035121607ec9d385e507a20b9426540438e8a1c04889856b07e6016c19b40058ed60a94002821d1be617f2002c043060a082c1fd80bf000a1b943b5806b007e1102035c0f301ee198c032c7450d49010e367905c800b03cc07a80eb01ee03c406b876b0cc60a943a286e11c0a0454314845d06be07e416880a10d024b6417b80cd00120974032899f09e23bdc2c1829b059a1f6c921924f041a084c00280430fc201d2032c08f00ca39d47d28fdf20ca3db4835817f0bf604f4295406580ca089414b8e4706b23a0c745809100d5023e03287ed1dee160c047829b044a0d640358e82822b43cc3df8ffd099502fe3b588dd0e8a082c08a84110b924172019c5c503fa0c3c3e240138dc210240098033017e18ea08cd2950721045e0cb8342821b0d2c194410b86fa16b2084c55d03ea19541e18250820719bc11140fd878208ca07dc70b0d0603e63f593ea81e7237405c81ba81c71cb418240e18dba0eac27d870b057e07a43fa92eb051103763f380dc81bf047408d861d0dce06ba019c01d0065037632b87fc81b7173435840d98aba1c92061c0c7235502fe2e88808817b155498040bb89ae185a05ad10102d9004e00985ec81671c1c2e286e10cd6459c03882e50a7d02be38c91228157007424c82d9066a4a140b58a830fa5023621a808c81531bc45ba40a18dc21d1438085c70d020efa04fc1e70f8d025e0298b4e81270cd416c838a80ef0c3c2be406f96222c72036c5c7264101863a49018808b1b8c2e29123222a1c341f383d30f010046199839c801b12dc3708663001a004403080a5001612bc96e400f8e5a08aa006d0dd0002018425b80770cc612dc030918d000201bc036800d001e1d4404980450246139471840938cc612dc030918d000201bc006800f0ea2024c022812309ca3c7a049c75100c212dc006806f0002198c8c68943001e050c09e804502463c3203bca55147a10ec5124071a33217aa037c4b7097a198c3a8800d001e16e42b2806d00de17a433a815480df12f400685c90b8a0fe4850406d897a003425b800f0cc61b843a883450bd6489436386cf009a0e3c022c5650b71003600090dd00de12f43708663096e0184038800d0b563d2c03b8a512476)))) (q (q (ReplayFast.packedGroup 6 0x45545ae8fdb00a608ac15f82d30032167c34c82d700290066854856d0b1a129400ac00114a2016c00c9045008e202c043400f80d219ac367807126e217ac365806722ce0024006801505d2027c398812716ba01ac181819d1636003a035c57502a6026c3de80e6802b06a400a810502b101a689d8009001a001c000806a80cf019c1999167016638148fa821c80cf019c38391670cd61b8417284dd060a0f441ad82ef033d019e38391670cd61b8417290e707a1014e16d93db051900ee512865114a9003e953800e805f1ba47ac8235020500ae11590ab003e029c016400980121d4c19a866b0dc2459c0e0931b060e126401581a9098212cc0178069011500ae0e0805326360c1c8b3800905b21d4c19a800d0cd61b8403381a5005607f438185c707122df401d856b261219c43c040678cd60cd416c828d0ea6003437080670125022e05582c080131d4c19a866b0dc21c1439480090d22022c1a982ee81171d4c33586e1066a1c14045800d012607043a9866b0dc20cd4382872900121a4404585cf00a60bdc3d480d680131d4c19a87050dc2022c00680091ade00243a983350e0a1b840459285001a49a405d40098ea60cd438286e10116002494284c10de24c6c15a8023022e3bc206bc72d235e1caa033c2dd00cd033633585c711e2092c2e1815f19dd02fe000861b14a102f626b83a90a1102ee346931a8173180c1fc40b593a635844f440af878607d432a81090d721aec2f186a701b1028626a889a812f10147a140918a2e03f2047d10300c1022e2b18992810b125c35b4077876a02f2034c7530b8e4b6c17781c126361b8434a83351eae196c038807709821c0c0b48353250a1bc41c180230216153c0344077a2e61cfc955406b861e048c0df804300d501d6006800480db0be41634069801a171c036889f0ad5014e3708afd0692198c1988707250a04cc2c5404f8db219a2026c19d189900ce1838756805f0d443fb402da5620a42015c26d0e5a1a2412d40098cce0b644084007899a0024019802b005a001c36388910955001e01586e3000e0024019802d003a00bc26687d0805f1e1463d87111a361fc43af401d80660284016802b006601dc004800700161334371802f1a3643b4026804f003a2d9c8f291dd00a21c8c02986ef02f20b643ba801b250a06f47dc4053861e4c7a027c4cd0dc600bc0198903005501362668007006600bc00486e31a3601343918601012e086c5a4931b0aca00b403b830f0ac200249138173031a0bfa026c02f0dc600ac26690ed00664774102402fa09604b438887050e0200b40158007099a0fd4206840f220e4b24017910109fe066492c860f086a477c50e8abd02c22ae44dc82fb091203fc1218a3b010a09d41bb8e6b20362992017c4cd00561c448ee803307da4b240038705220e00b421a816105f611ec121402d805600cc00484cd20964e8c250802d005e103402687010e0a1c441ba92c9033213e48d9847b11050136825840d099a1b8c8768d8d0f2e1972017d3a32096128437180cb08221c44080402da746412c250802b0066002400384cd0dc634143c684070d361b1c1ba92c9011e12aa015d04b005610a4017402b805a00ac004800b099a1b8c63d84f9023a1c8c38880e90176078c59c402f805a00ac9d1904b094200cc004800b099a324c9bb83a104de2ce401792bd0e46169c029804d060a0a442d48154805b1334682866d21b2344c1f18090805700ac02784cd005a13e49cf808a805b00ac0278d0500660024003800b099a1b8c39187110ac2346c01682eb0fe202ec2eb404f9a0a00cc0048007001613343718c6300ea31ec12c87230e220f7421e834100d100ae0048007099a1b8c02780af005602d427f8711159202fc37785de816b00ac0578009000e133437180b5043202e405fc601263502e638385de816b02bc0158033009e13349ac80b505fa11ec27540b587da014c56d402b8cce013c63d80af0012013c7508077099a1b8c01587111b1206fc00085a3008601341878feb142e109c727402b801602bc004803300ee133437180b505223e8402980b90e1a00ac33b40b9978a1ca205ac00b00661b8c05a8fa108e602e43948161010a0bec05840b9815e00cc0298009099a1b8c3868d8908f60fb205ac0af0dc602d40058d78816b0bc43638b4524dd02be01980a180ee0a12027c667009d025e08081e10c4a175a027c03300ee0024003800b099a1b8c04b801f0042013c178903103a248242eb80a10c4a4c7c18286ff061d028604b801f000e002c027903105220bc4122922709ba159a04bc0330012001c26686e3012e346c05080af03c2175c3128508815f028400480971a3600cc03b8007099a1b8c98f904b015e175c1bc931b061d02be00480971a3602842e8820e8143002404b86e30175025e04884cd0e2213e2048c00b0066002426685090a0e0e8425092bd07da0244380870506ea4b2414482b3033206742534091899a1b8c01b87a280af015c045402d805a1ad2019c033001202440cf8d1a806700240488d1b0b96133444d807700161b8c66183db1a3e4e4c105849f0e32025c93880b50a0e065c0ca838d037200ca04bccc31a0a025c00480911a36172c266889b0cd601dc003800b007a1ad40dc8ff506920c3a04bc0090122133444d86e310c9024638886c705ba) (q (ReplayFast.packedGroup 6 0x1cf401382ad012e0902013c6650d0e019200ec0070033007400c9173024e018c0138023825a185407a40198666199c00e806305120afc0118019067200e4033811700a1018e011801d00c603340969173053d018e0f480230072019c012c12d01e613a4055402389661c1c011812d00ce079c7ab85c700e20cba011c03b003a009401c91730045009600c8629004900761258067003a00ac01d401d89660072030c0e501be036405780dc803b092c0338117003a0afc01c80190672014600486fb1aca03e486480d6805704cc096401d849600e4192823500320074033812d0056010407c82631e7a19bc219889d1c2500ae125801d00ce04b400c8039046a14a407f941301e5007600c801d0076092c012c017008203f401c86fb00ce001c0968d650c9e1d9441a80f1025a49dc055401d8966092c01c8067025a16fc3278d65064a0acc11a801901f200e42888c6b0cde2274260818d0886010421d80f280330d7419980870d221c7a004c667066a007400c803b001204b416c8753263612dc8ca84af09860ad406a81b500c600ac33f80238c26049a00ec741003a006401d8009025a0cd43a98667025614840468a8500c204240918e3300e602d40598091078207a479f8adb09020fa200ec01d0033014456d8335003200e4045847d070a008c123873f05b2199c012891f01e9014625e80070012006401c873f03d212cc0938741025a04ac30a805080a71954079405181d20314059865500a5008e260801900720cd404582d90012199c64589b50456014423a8d8d01390066259931b0c52008c19a82d90cce12b42608357250a039c0158245003223a2011c7530cce130498d868b095a035416c84b30c520cd4015834b00c6008c2cd8619021904ce31080f4813f003409640018002027a096c001149904ae000894280870004021412780022942092c0010805048600087a4823b000412b41198002488208bc0010d2d0456000868e80fb000403e411380020dba088c001039d042e00081668213000427241038002495a080c001247503fe0008be281fb000490e40f9800247c207bc00115e103d600089ae81e7000451240f180022912077c001138503ae0008b2c81d3000456240e580022b4a071c00115e903860008b0281bf00045f940dd8002304206dc00115c103660008b4681af000450240d3800227c2068c0011501033e0008a58818b000455340bf80022b6205dc00114cd02e600089da816b000453840b380022ac2055c0011461014e2ad851300a5016e38382e500b5029e2b680a38ede0102050c5470081027e05a83b913a5026e00f83e501461f52049c1f701b9006e00d8794811f006c1e8408b80360e22043c01b09a1021600d828280f7006c1ff40038036000a038c01b173d01be00d928a80d7006c3504069803643b2030c01b0e51016e00d86d2809f006c36686d0809b158c020404b8a3a00ea023c6550df21a0c07c804e8083000489d8a3c805b188401d40118c9e004200dc06b0d86141c00d871d0e42011c3708201009610fc020802d01ca15d436282cf0609011e02380010eda006c02086df0dc601846028dcb1ae2016c1168ab114e2044c4a182fb02a20c1c0268a8880c30184216801a80b7366c36086df1c0e182c02d40478dc601a4091871d00821c84037829100021b8436f804680df01a4572801a80d30184000876d0036010437086df0d86053c6628ccd045a2b2c2f093e719a9018600d80410e421c74034855300c101a69f2801a80c307ac00086e10dbe100a026c0411bda372c1b58d488037006c034806100821c5438e86a5092e12f4260804c80371b1400d830480d7010438a871d0d49006e020871d0e2a1a9403484bd0982018424b86c50572013400d81dd1c0a021433f879c8037018424b8069097a130402682b900821b8436287210e2a1b7c38e801b064e0a24000859b010a100c08c8d2b1a0e356c6ab8d6306d60c4a026c73905760132034cc0518ea010437086e300de01ac6e58dfb07d250a41d0845f196217748eb8cf919ae08c40348d7080df381c20f803a80d7109401d406984d204e2030c6c30a0d006e02086e10e421c740ea801a80b717e4528401b80360802029c3c309c1010602d8053060e0e0437086df0002250c0208201080634ac66f813d026e313c3398cc480b7000402086e10dbe080403d40538d8a014c156862c80a701048ce40478806331201fc6d90cae2fea01dd13b0002285a01cc00114a900663a4834f065601840478746800b000401d8067000e276c4f880670cfa003403f80090cd600640028a588033281400ac33b00160382007d1670cd6003c00a80cf01a206742c8915701621b841e883050b8a087200ac075001e003400a85c52616165c38280a0802b00e403a800900ce003c33591670032005495180e280331d2c0418305163600fc352401583fa07a403a800b001e019c8b38009001a19ac3708015258615d4041821d05561c3406280d3051a163c115859727b611c425986cd0b9202e43d7815d0002006441780bf1049006620b806e802b0034004807503d2002c00780670cd60c1419c8733254e2c6c01f87dd033208ac44e84710966384c0ae800100de02fc4d7400f801601d433586cf0bd607a403893710ada019c004800d2276003c3c480070dce09c417c90a91936) (ReplayFast.packedGroup 6 0x45cc5ba8235086601cc00083170ae21fcc3fa884b1152207429a400f8022003c004833b01ad006637480b9001e002425b80110622002c096864f0072195c00c801b0fca229c45487e30fde20340138d5901ae0db495d81ef03ea349200dc15d0ada01042b880f080331ba400880b905c612dc005812d0c9e00e418c87f5115203c416480a70fc90046005812d0cae004400180da8023008c00380d2801f0084005c0110016203c44f800f21cd002e00891670016006403282dd003600e45be80351ead006e008916703ce002c05c802300320194004864d0c52003c00d88a70fc6009c0f48be106124e7401e86e7223a23ec39983048037004400c80d300220024011801922ce079c005806505ba033c06b833b0dce013c44d9175024d0046001801b002200c200dc02b000612cc07786530072003405580f10122006a00ec0d3052a03d2008c5c70021006e2e387090c9a15c42648c31226610cc1da92a50bdd00460378028800f001c037801b003e040c0678017025a00e432786d9112a21a485d8011024e1e3401680f4800f001c06780ab003a005c00d812d003e00e4327802502ba1c1c199807b0db2040c44a8843159a03c200ec01d05ca165411a802502ba006c096801f007203cc3278062804b00747da401f803a1aca00dc01300330064359806680070b940018331018e030c1a4806d0609000e05c801b003e005c0098023023a009401b82f50fd220e40558003006202dc03b8096800702e400d801f002e008c08e8025006602e43da801b006e0bd43f188070fd220e400f866305ca005c383801300b617a426383b5000613bc18280b301c642944fc4037817203bc0f880f48067171c018c0390ca603ba012c6dd0026225c89587fb10721aec0f4809b0dd613ba00fc017003d0086012812c803f04940968013003e1fec32b807d01761854016865f024d007e01186f90dfa040c030812100e62dd200dc0b9002e004c077810901ae03d401181f1058a033c37c801b025a080430a86570d0a049c026802d046a0dec2978409076a020200dc2e5017203bc06b80f50046033c00d8339060a0bfc3838663003e01b438d813101061714047401f8172198c17280ef01ae03d401180cf00360ce418287070b8e04c4047401b8df21b7400b884717f62cdc01f86af0ca6196404e8805025a00e407980f1217609dc05180730ada1ec2009d13b00364e8c82584a100260c1c02f8033003e1e14393807100ba023200fc01b0026011c18383db07ce03b427b80508037011c003801b003e00841ed83e107a64c5478a803100d6021c0974031808e133402c889b020d00860238663099a001c023801b004217bc2e28c7b0036011c08f8485006100863da81ff023e01a438884fe803f011c00384cd0e061cec03481fe8037011c00d804707ce001c00f887518f5006e1f392248027011c009801f00420f9c5b3865d0036012402a8037008e004c00d8055090900de02181bf07ce198c8ff830f1fca393c03c803b1fcd006e009804707ce31ea009c047006e4264750801b0256004c00380170086008c07780f301e2033c32c804b07e216ca01bc047000e133402b8105006e01142e287b5046d011602b801b0089015e08f801b80ae046c00d40578026011c0cf8c7b00b2096200dc023099a004c023819f00b6412c9d184a1000e0264056801b0e061c440358375011613e4058823b254e506200dc013008e067c266811d021e016c00b8099000e09cc398801b017a17fc391808503d2040403a4013808e330c9c987110026412c08d840704e5004e02380131986011408f4047808e1c6489180470ad2001c085812d017203bc0fb80710dfa15443fd804d021e0282023cc63008e1e1492d805680a31e1482583a1065a022400d4047808e001c266805101dd011e00380171aca04b4631810f099a008c04f8d050f0a4e7c1da83cb006e1fc49d181270ada025404980e101ee04640234095800e005c05f80d90346025401c409f8172001c1728d6501de008c00b812d099a195c0fb828510ba181404f4051802e02e4011811300a102861da8c7a81030204218409f82061d9204ec657013d022e24e808a813703ac07181f1016501d63fd80b8809b1b6407d402980e601341298075014200a49bc40978b8e01bc02d4041809a01cc020403b883200ea048c50f007502362948596811714a422c40878a52116a020c54b008101d62a6804080e7113c02040718ac20102037c4d5008101ae382804080cb07f404d404f8d92013a00dc01b0195018e2ab8538800b001408b4051988e04b200bc017096e01940318051002e44042668b671d4204541c387050962029422985cd00de01ac1b1406580a2005c88083e100c9018e00b806300cb29fc08a406380a23414324801680a3044425b801780a203f407c807f07c21d6401c84cf198e043c0158709002e23440698129024e10cc319886d22424a0c05c4051825a03e403f80f51a0a00b2015c023019d009e56f80d2804b195c077402380ea1d0c0128023024d009639e83550e8a1a1c028940b004a199c352402580a21cf404b8201004a1bd4092802705de0d8415b82b3019240348048039017608e40684027804a00ec37a802a804b0144013873d0d0e032444e913b024a00e418780c105f64d645e1802480a31cf42bb8f42804f))) (q (ReplayFast.packedGroup 2 0x160118007022602e433380170002034c00a80ce80030014000865901dd000600080f2800b00040028023000e034c00480d70002003c7ab800a801f000401181e901e6033c32a812d0172171c05486a9005e049a005c0530259000601180cf002202e417184b70622002c096864f00721c240078019024e) (q (ReplayFast.packedGroup 1 0x4c05c80f5000a002400081f101dd000600380050012000c03f800109f6034a003c0f5001a04b425e802c800b035c00280b901de008c06780030039) (ReplayFast.packedGroup 0 0x2276)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40823 : (runProg 6 (evenMask 217) (s40823,get4 s40823 0) p40823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h52 h64 h69 h75 h78 h84 h90 h91 h104 h107 h108 h116 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s40823 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3612,(R Z7475 u108 108),(R u1 Z4 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4986 u14 14) u78 78),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1789 u43 43),Z5772,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2652,Z6626,Z2652,Z2652⟩⟩,⟨⟨Z182,Z3840,(R (R Z7744 u28 28) u108 108),Z182⟩,⟨Z1118,(R Z5113 u84 84),Z1118,Z1118⟩,⟨Z1968,Z6030,Z1968,Z1968⟩,⟨(R u120 Z2853 120),(R Z6840 u28 28),(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u1 Z405 1),Z4406,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),Z5308,(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨(R Z2188 u108 108),(R Z6230 u75 75),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7018 u108 108),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4861,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1649,Z5583,Z1649,Z1649⟩,⟨(R u107 Z2428 107),(R Z6409 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3375,(R (R Z7268 u75 75) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3645,(R Z7548 u108 108),(R u65 Z23 65)⟩,⟨Z973,(R (R Z5006 u14 14) u78 78),Z973,Z973⟩,⟨(R u52 Z1832 52),Z5838,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2682 52),Z6708,(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨Z289,Z3879,(R Z7799 u108 108),Z289⟩,⟨(R u7 Z1145 7),(R Z5141 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),(R Z6064 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6873,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨(R Z488 u78 78),Z4666,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1481,(R Z5365 u90 90),Z1481,Z1481⟩,⟨Z2262,Z6272,Z2262,Z2262⟩,⟨(R u126 Z3206 126),(R Z7078 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z758,(R (R (R Z4910 u14 14) u78 78) u84 84),Z758,Z758⟩,⟨(R u65 Z1689 65),Z5648,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6446,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3425,Z7337,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3732,Z7599,(R u1 Z43 1)⟩,⟨Z1047,(R (R Z5036 u14 14) u78 78),Z1047,Z1047⟩,⟨Z1893,Z5954,Z1893,Z1893⟩,⟨Z2764,(R Z6758 u75 75),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4081 u14 14) u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1184,(R Z5173 u84 84),Z1184,Z1184⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6108,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u121 Z2951 121),Z6898,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z555,(R (R Z4747 u14 14) u78 78),Z555,Z555⟩,⟨Z1569,(R Z5407 u90 90),Z1569,Z1569⟩,⟨Z2334,Z6324,Z2334,Z2334⟩,⟨(R Z3263 u123 123),Z7149,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z4931 u14 14) u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1726,Z5688,Z1726,Z1726⟩,⟨(R u57 Z2518 57),Z6508,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3501,Z7400,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3782,(R Z7682 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R Z5063 u84 84),Z1079,Z1079⟩,⟨Z1930,Z5994,Z1930,Z1930⟩,⟨(R u126 Z2807 126),Z6807,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4146 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,Z5233,Z1235,Z1235⟩,⟨Z2145,(R Z6180 u75 75),Z2145,Z2145⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6965,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z618,Z4822,Z618,Z618⟩,⟨Z1594,Z5538,Z1594,Z1594⟩,⟨(R u126 Z2380 126),(R Z6364 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3323,(R (R Z7211 u75 75) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4967 u14 14) u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1755,Z5725,Z1755,Z1755⟩,⟨(R u52 Z2576 52),(R (R Z6556 u28 28) u108 108),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3563,Z7438,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3616,(R Z7502 u28 28),(R u1 Z9 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4991 u14 14) u78 78),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u107 Z1799 107),Z5777,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z6640 u108 108),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R Z190 u84 84),Z3860,(R Z7753 u28 28),(R Z190 u84 84)⟩,⟨Z1124,(R Z5125 u84 84),Z1124,Z1124⟩,⟨(R u7 Z1992 7),Z6038,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2857 120),(R Z6845 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4491,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1427 91),(R Z5333 u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),Z6240,(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123)⟩,⟨(R u62 Z3191 62),(R (R Z7043 u28 28) u75 75),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z719 7),Z4885,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1654,Z5592,Z1654,Z1654⟩,⟨(R u107 Z2434 107),Z6416,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3384,(R (R Z7279 u75 75) u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,(R Z7563 u108 108),(R u65 Z31 65)⟩,⟨(R u52 Z980 52),(R (R Z5014 u14 14) u78 78),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u104 Z1845 104),Z5852,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2719,Z6725,Z2719,Z2719⟩⟩,⟨⟨(R Z296 u69 69),Z3886,(R Z7819 u108 108),(R Z296 u69 69)⟩,⟨(R u71 Z1158 71),(R Z5150 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6074,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u57 Z2936 57),Z6885,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4702,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1496,(R Z5375 u90 90),Z1496,Z1496⟩,⟨Z2295,Z6292,Z2295,Z2295⟩,⟨(R u126 Z3210 126),(R Z7091 u108 108),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z778,(R (R (R Z4915 u14 14) u78 78) u84 84),Z778,Z778⟩,⟨(R u65 Z1698 65),Z5657,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6460,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3441,(R Z7349 u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3738,(R Z7619 u108 108),(R u65 Z63 65)⟩,⟨Z1054,(R (R Z5042 u14 14) u78 78),Z1054,Z1054⟩,⟨Z1899,Z5968,Z1899,Z1899⟩,⟨Z2770,Z6772,Z2770,Z2770⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4091 u14 14) u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1199,(R Z5179 u84 84),Z1199,Z1199⟩,⟨(R u57 Z2089 57),Z6120,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2959 121),Z6920,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z564,(R Z4756 u84 84),Z564,Z564⟩,⟨(R u91 Z1580 91),Z5513,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2344,(R Z6334 u108 108),Z2344,Z2344⟩,⟨(R u126 Z3294 126),(R Z7169 u108 108),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4939 u14 14) u78 78) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1736,Z5693,Z1736,Z1736⟩,⟨(R u121 Z2541 121),Z6512,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3509,Z7404,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3801,(R (R Z7693 u28 28) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,(R (R Z5075 u84 84) u90 90),Z1088,Z1088⟩,⟨Z1943,Z6002,Z1943,Z1943⟩,⟨(R u126 Z2815 126),(R Z6814 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4171 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5251,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2157,(R (R Z6194 u28 28) u75 75),Z2157,Z2157⟩,⟨(R u57 Z3029 57),Z6986,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z625,Z4839,Z625,Z625⟩,⟨Z1606,Z5560,Z1606,Z1606⟩,⟨(R u126 Z2391 126),Z6374,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3328,(R Z7232 u75 75),Z3328,Z3328⟩⟩,⟨⟨Z864,(R (R Z4972 u14 14) u78 78),Z864,Z864⟩,⟨Z1759,Z5737,Z1759,Z1759⟩,⟨(R Z2607 u116 116),Z6576,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3569,(R Z7447 u28 28),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3627,Z7516,(R u1 Z14 1)⟩,⟨(R Z941 u27 27),(R (R Z4996 u14 14) u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1814,Z5788,Z1814,Z1814⟩,⟨(R u52 Z2668 52),(R Z6658 u108 108),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3866,(R (R Z7765 u28 28) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1128,(R Z5130 u84 84),Z1128,Z1128⟩,⟨(R u7 Z1997 7),Z6046,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2862,Z6850,Z2862,Z2862⟩⟩,⟨⟨Z450,Z4562,Z450,Z450⟩,⟨Z1447,(R Z5345 u90 90),Z1447,Z1447⟩,⟨Z2254,(R Z6254 u28 28),Z2254,Z2254⟩,⟨(R u126 Z3198 126),(R Z7050 u75 75),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4894,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1658,Z5604,Z1658,Z1658⟩,⟨(R u107 Z2440 107),Z6424,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3390,(R Z7297 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z35,Z3677,Z7582,Z35⟩,⟨(R u52 Z989 52),(R (R Z5019 u14 14) u78 78),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5859,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2735,Z6742,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z303 7),Z4035,(R Z7837 u108 108),(R u7 Z303 7)⟩,⟨(R u71 Z1167 71),(R Z5155 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z2067 104),(R Z6086 u108 108),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u57 Z2942 57),Z6889,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R (R Z4734 u14 14) u78 78),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R u126 Z1530 126),(R Z5391 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2310,Z6302,Z2310,Z2310⟩,⟨(R Z3232 u64 64),Z7112,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z790,(R (R (R Z4920 u14 14) u78 78) u84 84),Z790,Z790⟩,⟨(R u65 Z1704 65),Z5667,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u104 Z2489 104),Z6470,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3447,(R Z7366 u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,Z7637,(R u65 Z67 65)⟩,⟨Z1067,(R (R Z5049 u14 14) u78 78),Z1067,Z1067⟩,⟨Z1911,Z5976,Z1911,Z1911⟩,⟨(R u62 Z2780 62),Z6787,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4103 u14 14) u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1207 u56 56),(R Z5189 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2117 121),(R Z6132 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2963 121),Z6939,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z589,(R Z4763 u84 84),Z589,Z589⟩,⟨(R u91 Z1584 91),Z5522,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2348,Z6348,Z2348,Z2348⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7185 u75 75),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z4944 u14 14) u78 78) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1744,Z5700,Z1744,Z1744⟩,⟨(R u121 Z2548 121),Z6532,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3522,Z7410,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z158,Z3818,Z7706,Z158⟩,⟨Z1105,(R (R Z5086 u84 84) u90 90),Z1105,Z1105⟩,⟨(R u104 Z1954 104),Z6007,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2836,Z6823,Z2836,Z2836⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4197,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5266,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2162,(R Z6202 u75 75),Z2162,Z2162⟩,⟨(R (R (R Z3118 u108 108) u116 116) u123 123),(R Z6995 u28 28),(R (R (R Z3118 u108 108) u116 116) u123 123),(R (R (R Z3118 u108 108) u116 116) u123 123)⟩⟩,⟨⟨Z644,Z4845,Z644,Z644⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5565,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2404,(R Z6386 u108 108),Z2404,Z2404⟩,⟨Z3351,(R (R Z7244 u75 75) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z875,(R (R Z4977 u14 14) u78 78),Z875,Z875⟩,⟨Z1763,Z5748,Z1763,Z1763⟩,⟨(R Z2612 u116 116),Z6592,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3593,(R Z7457 u108 108),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R Z7525 u28 28),(R u1 Z18 1)⟩,⟨(R u91 Z958 91),(R (R Z5001 u14 14) u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1822,Z5828,Z1822,Z1822⟩,⟨(R u52 Z2675 52),Z6670,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R Z269 u14 14),Z3875,Z7776,(R Z269 u14 14)⟩,⟨(R u7 Z1137 7),(R Z5134 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6054,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2877,(R Z6865 u108 108),Z2877,Z2877⟩⟩,⟨⟨(R Z462 u14 14),Z4642,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1470 u30 30),(R Z5357 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2258,Z6264,Z2258,Z2258⟩,⟨(R u126 Z3202 126),(R Z7072 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),Z5615,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,Z6428,Z2454,Z2454⟩,⟨Z3417,(R Z7316 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3713,(R Z7591 u28 28),(R u1 Z39 1)⟩,⟨Z1032,(R (R Z5031 u14 14) u78 78),Z1032,Z1032⟩,⟨Z1876,Z5878,Z1876,Z1876⟩,⟨Z2755,(R Z6753 u75 75),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4066 u14 14) u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),(R Z5167 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 Z2071 104),Z6100,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z2946 57),Z6893,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z548,(R (R Z4739 u14 14) u78 78),Z548,Z548⟩,⟨Z1553,(R Z5402 u90 90),Z1553,Z1553⟩,⟨Z2320,(R Z6312 u28 28),Z2320,Z2320⟩,⟨Z3257,(R Z7131 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z803,(R (R Z4926 u14 14) u78 78),Z803,Z803⟩,⟨Z1717,Z5681,Z1717,Z1717⟩,⟨(R Z2503 u108 108),Z6484,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3472,Z7385,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,Z7654,(R u65 Z71 65)⟩,⟨(R Z1074 u69 69),(R (R Z5056 u14 14) u78 78),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z1921 u69 69),Z5984,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u62 Z2792 62),(R Z6796 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4118 u14 14) u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1223 120),(R Z5206 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6168,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6950,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z4774,(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1589,Z5530,Z1589,Z1589⟩,⟨(R u62 Z2360 62),Z6356,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3319,(R Z7196 u75 75),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4948 u14 14) u78 78) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1751,Z5709,Z1751,Z1751⟩,⟨Z2560,(R Z6546 u28 28),Z2560,Z2560⟩,⟨Z3546,(R Z7419 u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z164,Z3825,(R Z7727 u108 108),Z164⟩,⟨Z1113,(R Z5108 u84 84),Z1113,Z1113⟩,⟨(R u104 Z1962 104),Z6018,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z2848 u56 56),Z6833,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z387,Z4390,Z387,Z387⟩,⟨(R u91 Z1369 91),Z5288,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2183 u108 108),(R (R Z6218 u75 75) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7005 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z4853,(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1640,Z5576,Z1640,Z1640⟩,⟨(R Z2423 u43 43),Z6400,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3357,(R (R (R Z7253 u28 28) u75 75) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z887,(R (R Z4981 u14 14) u78 78),Z887,Z887⟩,⟨Z1771,Z5766,Z1771,Z1771⟩,⟨(R u52 Z2623 52),Z6608,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3608,Z7465,Z3608,Z3608⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,Z7490,(R u1 Z5 1)⟩,⟨(R Z913 u84 84),(R (R Z4987 u14 14) u78 78),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1790 u43 43),Z5773,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2655,Z6628,Z2655,Z2655⟩⟩,⟨⟨Z185,Z3854,(R Z7747 u28 28),Z185⟩,⟨Z1119,(R Z5114 u84 84),Z1119,Z1119⟩,⟨Z1975,Z6032,Z1975,Z1975⟩,⟨(R u120 Z2854 120),(R Z6841 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4418,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),Z5312,(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩,⟨(R u107 Z2226 107),(R Z6232 u75 75),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7023 u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4864,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1651,Z5586,Z1651,Z1651⟩,⟨Z2429,(R Z6410 u28 28),Z2429,Z2429⟩,⟨Z3376,(R Z7269 u75 75),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3647,Z7549,(R u65 Z25 65)⟩,⟨(R u52 Z974 52),(R (R Z5008 u14 14) u78 78),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1833,Z5841,Z1833,Z1833⟩,⟨(R u52 Z2686 52),Z6713,(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨Z292,Z3880,Z7800,Z292⟩,⟨(R u7 Z1146 7),(R Z5142 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),Z6066,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 (R u104 Z2924 104) 120),(R Z6878 u108 108),(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4674,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1484,(R Z5366 u90 90),Z1484,Z1484⟩,⟨(R Z2264 u43 43),(R Z6278 u108 108),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u126 Z3207 126),Z7084,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z768,(R (R (R Z4911 u14 14) u78 78) u84 84),Z768,Z768⟩,⟨(R u65 Z1692 65),Z5652,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2477 u64 64),Z6448,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3427,(R Z7339 u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,Z7606,(R u1 Z44 1)⟩,⟨Z1049,(R (R Z5037 u14 14) u78 78),Z1049,Z1049⟩,⟨Z1894,Z5956,Z1894,Z1894⟩,⟨Z2766,(R (R Z6760 u75 75) u108 108),Z2766,Z2766⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4082 u14 14) u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1187,(R Z5174 u84 84),Z1187,Z1187⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6112,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u121 Z2952 121),Z6900,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z557,(R (R Z4749 u14 14) u78 78),Z557,Z557⟩,⟨(R Z1574 u27 27),(R Z5413 u90 90),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2336,Z6326,Z2336,Z2336⟩,⟨(R u126 Z3291 126),Z7152,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z809,(R (R Z4935 u14 14) u78 78),Z809,Z809⟩,⟨Z1729,Z5689,Z1729,Z1729⟩,⟨(R u57 Z2521 57),Z6509,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3503,(R Z7401 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3783,(R Z7689 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1080,(R Z5067 u84 84),Z1080,Z1080⟩,⟨Z1931,Z5996,Z1931,Z1931⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6808 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4150 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),Z5234,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2147,(R Z6184 u75 75),Z2147,Z2147⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6967 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z620 u14 14),Z4826,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u91 Z1597 91),Z5540,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u126 Z2382 126),Z6366,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3324,(R Z7212 u75 75),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4968 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1756,Z5730,Z1756,Z1756⟩,⟨Z2585,(R Z6560 u28 28),Z2585,Z2585⟩,⟨Z3564,(R Z7440 u108 108),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3618,Z7506,(R u1 Z10 1)⟩,⟨Z917,(R (R Z4992 u14 14) u78 78),Z917,Z917⟩,⟨(R u107 Z1802 107),Z5778,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R Z2663 u116 116) u123 123),Z6644,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R Z191 u84 84),Z3861,(R (R Z7755 u28 28) u108 108),(R Z191 u84 84)⟩,⟨Z1125,(R Z5126 u84 84),Z1125,Z1125⟩,⟨(R u7 Z1993 7),Z6040,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2858 120),(R Z6847 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4494,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1430 91),(R Z5334 u90 90),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),Z6244,(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7044 u75 75),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4887,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1655,Z5594,Z1655,Z1655⟩,⟨Z2435,Z6418,Z2435,Z2435⟩,⟨Z3385,(R Z7280 u75 75),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R Z7568 u28 28),(R u65 Z32 65)⟩,⟨Z982,(R (R Z5015 u14 14) u78 78),Z982,Z982⟩,⟨Z1848,Z5853,Z1848,Z1848⟩,⟨Z2720,(R Z6727 u108 108),Z2720,Z2720⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R (R Z3974 u14 14) u78 78),Z7822,(R (R Z297 u69 69) u78 78)⟩,⟨(R u71 Z1161 71),(R Z5151 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2061 104),Z6076,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z2938 57),Z6886,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z514 u27 27),Z4714,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1497,(R Z5376 u90 90),Z1497,Z1497⟩,⟨Z2299,Z6294,Z2299,Z2299⟩,⟨Z3211,Z7094,Z3211,Z3211⟩⟩,⟨⟨(R Z779 u14 14),(R (R (R Z4916 u14 14) u78 78) u84 84),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1700 65),Z5659,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u104 Z2482 104),Z6462,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3443,(R Z7356 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3739,Z7620,(R u65 Z64 65)⟩,⟨Z1058,(R (R Z5043 u14 14) u78 78),Z1058,Z1058⟩,⟨Z1900,Z5970,Z1900,Z1900⟩,⟨Z2771,Z6773,Z2771,Z2771⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4093 u14 14) u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1203,(R Z5181 u84 84),Z1203,Z1203⟩,⟨(R u57 Z2091 57),Z6122,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2960 121),Z6926,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z583,(R Z4757 u84 84),Z583,Z583⟩,⟨Z1581,Z5517,Z1581,Z1581⟩,⟨Z2345,(R Z6336 u108 108),Z2345,Z2345⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7179 u75 75),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4940 u14 14) u78 78) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1740,Z5694,Z1740,Z1740⟩,⟨(R u121 Z2542 121),(R Z6518 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3517,Z7405,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3803,(R Z7696 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1098 u30 30),(R (R Z5076 u84 84) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1945 u40 40),Z6004,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u126 Z2816 126),Z6818,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4174 u84 84),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1279 121),Z5256,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2159,(R (R Z6196 u28 28) u75 75),Z2159,Z2159⟩,⟨Z3071,(R Z6988 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z637,Z4842,Z637,Z637⟩,⟨Z1614,Z5561,Z1614,Z1614⟩,⟨(R Z2396 u78 78),Z6376,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3333,(R (R Z7234 u75 75) u108 108),Z3333,Z3333⟩⟩,⟨⟨Z866,(R (R Z4973 u14 14) u78 78),Z866,Z866⟩,⟨Z1760,Z5739,Z1760,Z1760⟩,⟨(R Z2608 u116 116),Z6580,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3570,(R (R Z7449 u28 28) u108 108),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3632,(R Z7518 u108 108),(R u1 Z15 1)⟩,⟨(R Z942 u27 27),(R (R Z4997 u14 14) u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1818,Z5821,Z1818,Z1818⟩,⟨(R u52 Z2669 52),(R Z6660 u108 108),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3868,Z7769,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R Z5131 u84 84),Z1129,Z1129⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6048,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2863,(R Z6852 u108 108),Z2863,Z2863⟩⟩,⟨⟨Z456,Z4570,Z456,Z456⟩,⟨Z1461,(R Z5348 u90 90),Z1461,Z1461⟩,⟨Z2255,(R Z6256 u28 28),Z2255,Z2255⟩,⟨(R u126 Z3199 126),(R Z7052 u75 75),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z733 71),Z4899,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1659,Z5606,Z1659,Z1659⟩,⟨(R u107 Z2444 107),Z6425,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3412,Z7301,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,(R Z7588 u28 28),(R u1 Z36 1)⟩,⟨(R Z991 u28 28),(R (R Z5020 u14 14) u78 78),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z1871,Z5865,Z1871,Z1871⟩,⟨Z2740,(R Z6744 u108 108),Z2740,Z2740⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4050 u14 14) u78 78) u84 84),(R Z7839 u108 108),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R Z5156 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6090,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u57 Z2943 57),Z6890,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R (R Z4735 u14 14) u78 78) u90 90),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u126 Z1535 126),(R Z5395 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2313,Z6304,Z2313,Z2313⟩,⟨(R Z3233 u64 64),(R Z7114 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z791,(R (R (R Z4921 u14 14) u78 78) u90 90),Z791,Z791⟩,⟨Z1706,Z5668,Z1706,Z1706⟩,⟨Z2490,Z6472,Z2490,Z2490⟩,⟨Z3469,Z7367,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3757,(R Z7644 u28 28),(R u65 Z68 65)⟩,⟨(R Z1070 u69 69),(R (R Z5050 u14 14) u78 78),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1914,Z5978,Z1914,Z1914⟩,⟨(R u62 Z2781 62),(R Z6789 u108 108),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4106 u14 14) u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1212 120),(R Z5192 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2119 121),Z6134,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u121 Z2964 121) u123 123),Z6940,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R Z593 u75 75),(R Z4764 u84 84),(R Z593 u75 75),(R Z593 u75 75)⟩,⟨(R u91 Z1585 91),Z5525,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u62 Z2351 62),Z6350,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R Z7192 u28 28) u75 75),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1746,Z5703,Z1746,Z1746⟩,⟨(R u121 Z2550 121),(R Z6536 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3524,(R Z7413 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z161,Z3820,Z7712,Z161⟩,⟨Z1107,(R Z5102 u84 84),Z1107,Z1107⟩,⟨Z1957,Z6008,Z1957,Z1957⟩,⟨Z2837,(R Z6825 u108 108),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z368 71),(R Z4290 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1312 u28 28),Z5271,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2167,(R Z6204 u75 75),Z2167,Z2167⟩,⟨(R (R Z3120 u108 108) u123 123),(R (R Z6997 u28 28) u108 108),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z4847,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨Z1635,Z5566,Z1635,Z1635⟩,⟨Z2409,Z6390,Z2409,Z2409⟩,⟨Z3352,(R (R Z7249 u28 28) u75 75),Z3352,Z3352⟩⟩,⟨⟨Z877,(R (R Z4978 u14 14) u78 78),Z877,Z877⟩,⟨Z1764,Z5752,Z1764,Z1764⟩,⟨Z2613,Z6600,Z2613,Z2613⟩,⟨Z3595,Z7461,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,Z7533,(R u65 Z19 65)⟩,⟨(R u91 Z961 91),(R (R Z5002 u14 14) u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u52 Z1826 52),Z5831,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2676 52),Z6672,(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨Z270,Z3876,(R Z7778 u108 108),Z270⟩,⟨(R u7 Z1139 7),(R Z5136 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),Z6056,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 (R u104 Z2907 104) 120),Z6868,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩⟩,⟨⟨Z470,Z4646,Z470,Z470⟩,⟨Z1475,(R Z5359 u90 90),Z1475,Z1475⟩,⟨Z2259,Z6268,Z2259,Z2259⟩,⟨(R u126 Z3203 126),Z7074,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4907 u14 14) u78 78) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1677 1),Z5628,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2458,(R Z6434 u108 108),Z2458,Z2458⟩,⟨Z3420,(R Z7322 u28 28),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3715,(R (R Z7593 u28 28) u108 108),(R u1 Z40 1)⟩,⟨Z1038,(R (R Z5032 u14 14) u78 78),Z1038,Z1038⟩,⟨Z1879,(R Z5886 u75 75),Z1879,Z1879⟩,⟨Z2757,(R (R Z6754 u28 28) u75 75),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4067 u14 14) u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),(R Z5168 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z6102 u75 75),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u57 Z2947 57),Z6894,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z550,(R (R Z4741 u14 14) u78 78),Z550,Z550⟩,⟨Z1557,(R Z5403 u90 90),Z1557,Z1557⟩,⟨Z2325,Z6316,Z2325,Z2325⟩,⟨(R Z3258 u123 123),Z7139,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R Z805 u78 78),(R (R Z4927 u14 14) u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1718,Z5682,Z1718,Z1718⟩,⟨Z2507,Z6492,Z2507,Z2507⟩,⟨Z3491,Z7387,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z87,Z3763,Z7661,Z87⟩,⟨(R Z1075 u69 69),(R Z5059 u84 84),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R Z1922 u69 69),Z5988,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6800,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4126 u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1224 120),Z5222,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2126 121),(R Z6172 u75 75),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6953,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z597 u75 75) u108 108),(R Z4788 u90 90),(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨(R u91 Z1590 91),Z5531,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u62 Z2362 62),Z6358,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3320,(R (R Z7198 u75 75) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1752,Z5710,Z1752,Z1752⟩,⟨Z2567,(R Z6548 u28 28),Z2567,Z2567⟩,⟨Z3547,Z7428,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z165,Z3830,(R Z7735 u28 28),Z165⟩,⟨Z1114,(R Z5109 u84 84),Z1114,Z1114⟩,⟨(R u104 Z1963 104),Z6020,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2849 u56 56),(R Z6835 u108 108),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u1 Z389 1),Z4397,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1372 91),Z5296,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2185 u108 108),(R (R Z6220 u75 75) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7012 u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z651 u69 69),Z4857,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1642,Z5577,Z1642,Z1642⟩,⟨Z2425,Z6402,Z2425,Z2425⟩,⟨Z3359,(R Z7259 u75 75),Z3359,Z3359⟩⟩,⟨⟨Z897,(R (R Z4983 u14 14) u78 78),Z897,Z897⟩,⟨Z1777,Z5767,Z1777,Z1777⟩,⟨Z2632,(R Z6614 u108 108),Z2632,Z2632⟩,⟨Z3609,Z7467,Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3614,(R Z7491 u28 28),(R u1 Z6 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4989 u14 14) u78 78),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1791 u43 43),Z5774,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2658,Z6632,Z2658,Z2658⟩⟩,⟨⟨(R Z188 u84 84),Z3858,(R (R Z7750 u28 28) u108 108),(R Z188 u84 84)⟩,⟨Z1121,(R Z5119 u84 84),Z1121,Z1121⟩,⟨Z1977,(R Z6034 u75 75),Z1977,Z1977⟩,⟨(R u120 Z2855 120),(R Z6842 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4422,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),(R Z5328 u90 90),(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6236,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7031 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4866,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1652,Z5588,Z1652,Z1652⟩,⟨(R u107 Z2432 107),(R Z6411 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3378,(R Z7272 u75 75),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3649,(R Z7553 u108 108),(R u65 Z26 65)⟩,⟨Z976,(R (R Z5010 u14 14) u78 78),Z976,Z976⟩,⟨(R u52 Z1834 52),Z5842,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R u52 Z2689 52) u56 56),(R Z6721 u28 28),(R (R u52 Z2689 52) u56 56),(R (R u52 Z2689 52) u56 56)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z3881,(R Z7812 u108 108),(R (R Z294 u69 69) u78 78)⟩,⟨(R u7 Z1148 7),(R Z5143 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),Z6068,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z6880 u108 108),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R Z490 u90 90),Z4686,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1487,(R Z5371 u90 90),Z1487,Z1487⟩,⟨(R Z2266 u43 43),(R Z6280 u108 108),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u126 Z3208 126),Z7086,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z775,(R (R (R Z4913 u14 14) u78 78) u84 84),Z775,Z775⟩,⟨(R u65 Z1694 65),Z5653,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6452,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3428,(R Z7343 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,Z7612,(R u1 Z45 1)⟩,⟨Z1051,(R (R Z5040 u14 14) u78 78),Z1051,Z1051⟩,⟨Z1895,(R Z5962 u75 75),Z1895,Z1895⟩,⟨Z2767,Z6764,Z2767,Z2767⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4089 u14 14) u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1193,(R Z5176 u84 84),Z1193,Z1193⟩,⟨(R u104 Z2078 104),Z6114,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u121 Z2953 121),(R Z6911 u75 75),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z559,(R (R Z4750 u14 14) u78 78),Z559,Z559⟩,⟨(R Z1578 u27 27),(R Z5414 u90 90),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2339,Z6328,Z2339,Z2339⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7154 u108 108),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R Z810 u78 78),(R (R Z4936 u14 14) u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1734,Z5691,Z1734,Z1734⟩,⟨(R u121 Z2535 121),Z6510,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3505,Z7402,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3799,(R Z7690 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R Z5068 u84 84),Z1082,Z1082⟩,⟨Z1933,Z5998,Z1933,Z1933⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6811,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4166 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5235,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2149,(R Z6188 u75 75),Z2149,Z2149⟩,⟨(R u57 Z3019 57),Z6976,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z621 u14 14),Z4832,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u91 Z1598 91),Z5541,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u126 Z2386 126),Z6368,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3325,(R (R Z7217 u28 28) u75 75),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4969 u14 14) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1757,Z5731,Z1757,Z1757⟩,⟨Z2596,(R Z6568 u28 28),Z2596,Z2596⟩,⟨Z3566,(R Z7445 u28 28),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R Z7512 u28 28),(R u1 Z12 1)⟩,⟨(R Z938 u27 27),(R (R Z4994 u14 14) u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u107 Z1805 107),Z5781,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2664 u116 116) u123 123),Z6650,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R Z192 u84 84),Z3863,(R Z7756 u28 28),(R Z192 u84 84)⟩,⟨Z1126,(R Z5127 u84 84),Z1126,Z1126⟩,⟨(R u7 Z1995 7),Z6042,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2859 120),Z6848,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R Z436 u75 75),Z4534,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1439,(R Z5336 u90 90),Z1439,Z1439⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),Z6248,(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,⟨(R u126 Z3195 126),(R Z7047 u75 75),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4890,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1656,Z5596,Z1656,Z1656⟩,⟨(R u107 Z2438 107),Z6420,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3386,(R Z7282 u75 75),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3668,Z7572,(R u65 Z33 65)⟩,⟨(R u52 Z983 52),(R (R Z5016 u14 14) u78 78),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u104 Z1851 104),Z5855,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2726,(R Z6738 u28 28),Z2726,Z2726⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z3979 u84 84),(R Z7827 u108 108),(R (R Z298 u69 69) u78 78)⟩,⟨(R u71 Z1163 71),(R Z5152 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6078,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u57 Z2940 57),Z6887,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z515 u43 43),Z4718,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1498,(R Z5380 u90 90),Z1498,Z1498⟩,⟨Z2304,Z6296,Z2304,Z2304⟩,⟨Z3229,(R Z7097 u28 28),Z3229,Z3229⟩⟩,⟨⟨(R Z780 u14 14),(R (R (R Z4917 u14 14) u78 78) u84 84),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u65 Z1701 65),Z5665,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2484,Z6464,Z2484,Z2484⟩,⟨Z3445,(R (R Z7358 u28 28) u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3753,Z7622,(R u65 Z65 65)⟩,⟨Z1060,(R (R Z5045 u14 14) u78 78),Z1060,Z1060⟩,⟨Z1902,Z5972,Z1902,Z1902⟩,⟨Z2772,(R Z6775 u108 108),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4094 u14 14) u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1205 u56 56),(R Z5183 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6126,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2961 121),(R Z6928 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z584,(R Z4760 u84 84),Z584,Z584⟩,⟨Z1582,Z5519,Z1582,Z1582⟩,⟨Z2346,Z6340,Z2346,Z2346⟩,⟨(R u126 Z3302 126),(R Z7182 u75 75),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z4941 u14 14) u78 78) u90 90),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1741,Z5696,Z1741,Z1741⟩,⟨(R u121 Z2544 121),(R Z6520 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3519,(R Z7407 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z141,Z3805,Z7699,Z141⟩,⟨Z1103,(R (R Z5082 u84 84) u90 90),Z1103,Z1103⟩,⟨(R u104 Z1951 104),Z6005,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z2818 126),(R Z6819 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4182 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1280 121),Z5262,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2160,(R Z6198 u75 75),Z2160,Z2160⟩,⟨(R u52 Z3079 52),(R Z6993 u28 28),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨Z638,Z4843,Z638,Z638⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5562,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2401,Z6378,Z2401,Z2401⟩,⟨Z3337,(R (R Z7238 u28 28) u75 75),Z3337,Z3337⟩⟩,⟨⟨Z869,(R (R Z4974 u14 14) u78 78),Z869,Z869⟩,⟨Z1761,Z5741,Z1761,Z1761⟩,⟨(R Z2610 u116 116),(R Z6586 u108 108),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3589,Z7453,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3633,Z7519,(R u1 Z16 1)⟩,⟨(R Z943 u27 27),(R (R Z4998 u14 14) u78 78),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1820,Z5826,Z1820,Z1820⟩,⟨(R u52 Z2670 52),Z6662,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3873,Z7770,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5132 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6050,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2864,Z6856,Z2864,Z2864⟩⟩,⟨⟨Z460,Z4582,Z460,Z460⟩,⟨Z1464,(R Z5353 u90 90),Z1464,Z1464⟩,⟨Z2256,Z6260,Z2256,Z2256⟩,⟨(R u126 Z3200 126),Z7062,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z739 71),Z4900,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),Z5610,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2446 107),Z6426,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3413,(R Z7303 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,(R Z7589 u28 28),(R u1 Z37 1)⟩,⟨Z1023,(R (R Z5029 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1873,Z5868,Z1873,Z1873⟩,⟨Z2741,(R Z6748 u75 75),Z2741,Z2741⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4058 u14 14) u78 78) u90 90),(R Z7850 u108 108),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),(R Z5165 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 Z2069 104),Z6092,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u57 Z2944 57),(R Z6891 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z546,(R (R Z4737 u14 14) u78 78),Z546,Z546⟩,⟨(R u126 Z1541 126),(R Z5397 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2316,Z6308,Z2316,Z2316⟩,⟨(R Z3234 u64 64),Z7122,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z794,(R (R Z4923 u14 14) u78 78),Z794,Z794⟩,⟨Z1712,Z5670,Z1712,Z1712⟩,⟨(R u104 Z2495 104),(R Z6478 u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3470,Z7377,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R Z7646 u28 28),(R u65 Z69 65)⟩,⟨(R Z1072 u69 69),(R (R Z5052 u14 14) u78 78),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R Z1919 u69 69),Z5980,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u62 Z2789 62),Z6793,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4113 u14 14) u78 78),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u120 Z1217 120),(R Z5196 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6138,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z2965,(R Z6942 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R (R Z594 u75 75) u108 108),(R Z4767 u84 84),(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨(R u91 Z1586 91),Z5526,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u62 Z2354 62),Z6352,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3306 126),(R Z7194 u75 75),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1749,Z5704,Z1749,Z1749⟩,⟨(R u121 Z2551 121),(R Z6538 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3531,Z7416,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z162,Z3823,(R Z7714 u108 108),Z162⟩,⟨Z1108,(R Z5103 u84 84),Z1108,Z1108⟩,⟨Z1959,(R Z6014 u108 108),Z1959,Z1959⟩,⟨Z2839,(R Z6829 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4294 u90 90),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5275,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2171,(R Z6208 u75 75),Z2171,Z2171⟩,⟨(R (R (R Z3121 u108 108) u116 116) u123 123),Z7001,(R (R (R Z3121 u108 108) u116 116) u123 123),(R (R (R Z3121 u108 108) u116 116) u123 123)⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z4848,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨Z1637,Z5572,Z1637,Z1637⟩,⟨Z2415,Z6392,Z2415,Z2415⟩,⟨Z3353,(R (R Z7250 u28 28) u75 75),Z3353,Z3353⟩⟩,⟨⟨Z879,(R (R Z4979 u14 14) u78 78),Z879,Z879⟩,⟨Z1765,Z5761,Z1765,Z1765⟩,⟨(R u52 Z2619 52),Z6602,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3596,Z7462,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R Z7535 u108 108),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R (R Z5004 u14 14) u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1827,Z5834,Z1827,Z1827⟩,⟨(R u52 Z2680 52),(R Z6698 u108 108),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R Z271 u14 14),Z3877,(R Z7783 u108 108),(R Z271 u14 14)⟩,⟨(R u7 Z1141 7),(R Z5137 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),Z6060,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 (R u104 Z2912 104) 120),(R Z6870 u108 108),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨Z481,Z4650,Z481,Z481⟩,⟨Z1476,(R Z5361 u90 90),Z1476,Z1476⟩,⟨Z2260,Z6269,Z2260,Z2260⟩,⟨(R u126 Z3204 126),Z7075,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4908 u14 14) u78 78) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1678 1),Z5630,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2461,(R Z6436 u108 108),Z2461,Z2461⟩,⟨Z3422,Z7326,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3725,(R Z7594 u28 28),(R u1 Z41 1)⟩,⟨Z1044,(R (R Z5034 u14 14) u78 78),Z1044,Z1044⟩,⟨Z1885,Z5895,Z1885,Z1885⟩,⟨Z2758,(R Z6756 u75 75),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4070 u14 14) u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1177,(R Z5171 u84 84),Z1177,Z1177⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z6104 u75 75),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u57 Z2948 57),Z6895,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z551,(R (R Z4745 u14 14) u78 78),Z551,Z551⟩,⟨Z1563,(R Z5404 u90 90),Z1563,Z1563⟩,⟨Z2330,Z6318,Z2330,Z2330⟩,⟨(R Z3259 u123 123),Z7146,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z4929 u14 14) u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1723,Z5686,Z1723,Z1723⟩,⟨(R u57 Z2509 57),(R Z6496 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3498,(R Z7392 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3778,Z7667,Z88⟩,⟨Z1076,(R Z5060 u84 84),Z1076,Z1076⟩,⟨(R Z1923 u69 69),(R Z5990 u28 28),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u126 Z2803 126),(R Z6802 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4133 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1228 120),Z5223,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2128 121),(R Z6176 u75 75),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6955 u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z599,(R Z4795 u90 90),Z599,Z599⟩,⟨(R u91 Z1591 91),Z5534,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u62 Z2365 62),Z6360,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3321,(R Z7204 u75 75),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4951 u14 14) u78 78) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1753,Z5711,Z1753,Z1753⟩,⟨(R u52 Z2572 52),(R (R Z6554 u28 28) u108 108),(R u52 Z2572 52),(R u52 Z2572 52)⟩,⟨Z3548,(R Z7430 u108 108),Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z166,Z3833,(R (R Z7737 u28 28) u108 108),Z166⟩,⟨Z1115,(R Z5110 u84 84),Z1115,Z1115⟩,⟨(R u104 Z1965 104),Z6026,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R Z2850 u56 56),Z6838,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u1 Z392 1),Z4402,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5299,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R Z2186 u108 108),(R Z6222 u75 75),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7013,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z705,Z4858,Z705,Z705⟩,⟨Z1644,Z5580,Z1644,Z1644⟩,⟨(R Z2426 u43 43),Z6404,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3372,(R (R Z7261 u75 75) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z909,(R (R Z4984 u14 14) u78 78),Z909,Z909⟩,⟨(R Z1787 u43 43),Z5768,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2633,Z6618,Z2633,Z2633⟩,⟨Z3610,Z7468,Z3610,Z3610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3615,Z7495,(R u1 Z7 1)⟩,⟨(R Z915 u90 90),(R (R Z4990 u14 14) u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u107 Z1793 107),Z5775,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z6638 u108 108),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨Z189,Z3859,(R Z7751 u28 28),Z189⟩,⟨Z1123,(R Z5123 u84 84),Z1123,Z1123⟩,⟨(R u7 Z1990 7),(R Z6036 u75 75),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2856 120),(R (R Z6844 u28 28) u108 108),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4474,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1426 91),(R Z5329 u90 90),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),Z6238,(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7033 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4879,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1653,Z5591,Z1653,Z1653⟩,⟨(R u107 Z2433 107),(R Z6412 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3382,(R (R Z7274 u75 75) u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,(R Z7561 u108 108),(R u65 Z27 65)⟩,⟨(R u52 Z977 52),(R (R Z5013 u14 14) u78 78),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u52 Z1838 52),Z5848,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R (R u52 Z2692 52) u56 56),Z6724,(R (R u52 Z2692 52) u56 56),(R (R u52 Z2692 52) u56 56)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z3882,(R Z7814 u108 108),(R (R Z295 u69 69) u78 78)⟩,⟨(R u7 Z1149 7),(R Z5146 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2058 104),Z6070,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u57 Z2935 57),(R Z6884 u75 75),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4694,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1495,(R Z5372 u90 90),Z1495,Z1495⟩,⟨(R Z2267 u43 43),Z6284,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u126 Z3209 126),Z7089,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z777,(R (R (R Z4914 u14 14) u78 78) u84 84),Z777,Z777⟩,⟨(R u65 Z1695 65),Z5655,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z6456 u28 28),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3430,Z7347,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3737,(R Z7614 u108 108),(R u65 Z62 65)⟩,⟨Z1053,(R (R Z5041 u14 14) u78 78),Z1053,Z1053⟩,⟨Z1897,(R Z5964 u75 75),Z1897,Z1897⟩,⟨Z2769,(R Z6769 u28 28),Z2769,Z2769⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4090 u14 14) u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1196,(R Z5178 u84 84),Z1196,Z1196⟩,⟨Z2083,Z6116,Z2083,Z2083⟩,⟨(R u121 Z2958 121),(R (R Z6913 u75 75) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z561,(R Z4754 u84 84),Z561,Z561⟩,⟨(R Z1579 u27 27),(R Z5417 u90 90),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2342,(R Z6333 u108 108),Z2342,Z2342⟩,⟨(R u126 Z3293 126),(R Z7159 u108 108),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z811,(R (R (R Z4938 u14 14) u78 78) u90 90),Z811,Z811⟩,⟨Z1735,Z5692,Z1735,Z1735⟩,⟨(R u121 Z2538 121),Z6511,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3506,Z7403,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3800,(R Z7691 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1086,(R Z5071 u84 84),Z1086,Z1086⟩,⟨Z1934,Z6000,Z1934,Z1934⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6812,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4170 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5248,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2151,(R Z6192 u75 75),Z2151,Z2151⟩,⟨(R u57 Z3020 57),(R Z6978 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z623 u14 14),Z4834,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1603,Z5545,Z1603,Z1603⟩,⟨(R u126 Z2388 126),Z6370,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3326,(R Z7221 u75 75),Z3326,Z3326⟩⟩,⟨⟨Z859,(R (R Z4971 u14 14) u78 78),Z859,Z859⟩,⟨Z1758,Z5736,Z1758,Z1758⟩,⟨Z2605,Z6572,Z2605,Z2605⟩,⟨Z3568,(R Z7446 u28 28),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3620,Z7514,(R u1 Z13 1)⟩,⟨Z940,(R (R Z4995 u14 14) u78 78),Z940,Z940⟩,⟨(R u107 Z1808 107),Z5784,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2665 u123 123),Z6652,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3864,(R (R Z7763 u28 28) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1127,(R Z5128 u84 84),Z1127,Z1127⟩,⟨(R u7 Z1996 7),Z6044,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2860 120),Z6849,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z440,Z4546,Z440,Z440⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5341 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2253,Z6252,Z2253,Z2253⟩,⟨(R u126 Z3197 126),(R (R Z7049 u75 75) u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4893,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1657,Z5603,Z1657,Z1657⟩,⟨(R u107 Z2439 107),Z6422,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3388,(R (R Z7287 u75 75) u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3675,(R Z7578 u28 28),(R (R u65 Z34 65) u69 69)⟩,⟨(R u52 Z986 52),(R (R Z5017 u14 14) u78 78),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u104 Z1857 104),Z5858,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2729,Z6741,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z302 7),Z4033,(R Z7829 u108 108),(R u7 Z302 7)⟩,⟨(R u71 Z1165 71),(R Z5153 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6080,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u57 Z2941 57),Z6888,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R (R (R Z4733 u14 14) u78 78) u84 84),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1499,(R Z5390 u90 90),Z1499,Z1499⟩,⟨Z2308,Z6300,Z2308,Z2308⟩,⟨Z3231,Z7101,Z3231,Z3231⟩⟩,⟨⟨Z783,(R (R (R Z4919 u14 14) u78 78) u84 84),Z783,Z783⟩,⟨(R u65 Z1703 65),Z5666,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u104 Z2488 104),Z6468,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3446,Z7364,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3754,(R Z7627 u108 108),(R u65 Z66 65)⟩,⟨Z1064,(R (R Z5046 u14 14) u78 78),Z1064,Z1064⟩,⟨Z1905,Z5974,Z1905,Z1905⟩,⟨(R u62 Z2777 62),(R Z6783 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4102 u14 14) u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1206 u56 56),(R Z5185 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2115 121),(R Z6130 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2962 121),(R Z6936 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z586,(R Z4761 u84 84),Z586,Z586⟩,⟨Z1583,Z5520,Z1583,Z1583⟩,⟨Z2347,Z6346,Z2347,Z2347⟩,⟨(R u126 Z3303 126),(R (R Z7184 u75 75) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1743,Z5697,Z1743,Z1743⟩,⟨(R u121 Z2547 121),Z6524,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3521,Z7408,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z152,Z3806,(R Z7701 u108 108),Z152⟩,⟨Z1104,(R (R Z5083 u84 84) u90 90),Z1104,Z1104⟩,⟨(R u104 Z1952 104),Z6006,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2825,Z6822,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z366 71),(R Z4187 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5264,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2161,(R Z6200 u75 75),Z2161,Z2161⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6994 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z641,Z4844,Z641,Z641⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5564,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2403,Z6380,Z2403,Z2403⟩,⟨Z3341,(R Z7242 u75 75),Z3341,Z3341⟩⟩,⟨⟨Z873,(R (R Z4975 u14 14) u78 78),Z873,Z873⟩,⟨Z1762,Z5743,Z1762,Z1762⟩,⟨Z2611,(R Z6588 u108 108),Z2611,Z2611⟩,⟨Z3591,Z7455,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3635,Z7521,(R u1 Z17 1)⟩,⟨(R u91 Z954 91),(R (R Z5000 u14 14) u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u52 Z1821 52),Z5827,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2674 52),Z6664,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R Z268 u14 14),Z3874,(R Z7772 u108 108),(R Z268 u14 14)⟩,⟨(R u7 Z1135 7),(R Z5133 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6052,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2865,(R Z6859 u108 108),Z2865,Z2865⟩⟩,⟨⟨(R Z461 u14 14),Z4630,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1469 u30 30),(R Z5356 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2257,Z6262,Z2257,Z2257⟩,⟨(R u126 Z3201 126),(R Z7064 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4904 u14 14) u78 78) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),Z5611,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2451,Z6427,Z2451,Z2451⟩,⟨Z3415,Z7314,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3712,(R Z7590 u28 28),(R u1 Z38 1)⟩,⟨Z1024,(R (R Z5030 u14 14) u78 78),Z1024,Z1024⟩,⟨Z1874,Z5871,Z1874,Z1874⟩,⟨Z2744,(R Z6749 u75 75),Z2744,Z2744⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4065 u14 14) u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),(R Z5166 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6098,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u57 Z2945 57),Z6892,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z547,(R (R Z4738 u14 14) u78 78),Z547,Z547⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5401 u90 90),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2318,(R Z6310 u28 28),Z2318,Z2318⟩,⟨(R Z3235 u64 64),(R Z7124 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z802,(R (R Z4925 u14 14) u78 78),Z802,Z802⟩,⟨Z1713,Z5671,Z1713,Z1713⟩,⟨(R u104 Z2500 104),(R Z6480 u108 108),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3471,(R Z7384 u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R (R Z7648 u28 28) u108 108),(R u65 Z70 65)⟩,⟨(R Z1073 u69 69),(R (R Z5053 u14 14) u78 78),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R Z1920 u69 69),Z5982,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u62 Z2790 62),Z6795,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z334,(R (R Z4114 u14 14) u78 78),Z334,Z334⟩,⟨Z1222,(R Z5202 u90 90),Z1222,Z1222⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6154 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6948,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),Z4772,(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨Z1588,Z5528,Z1588,Z1588⟩,⟨(R u62 Z2356 62),Z6354,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3318,(R Z7195 u75 75),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1750,Z5707,Z1750,Z1750⟩,⟨Z2556,(R Z6544 u28 28),Z2556,Z2556⟩,⟨Z3545,Z7417,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z163,Z3824,(R Z7719 u108 108),Z163⟩,⟨Z1110,(R Z5107 u84 84),Z1110,Z1110⟩,⟨(R u104 Z1961 104),(R Z6016 u108 108),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2842,Z6832,Z2842,Z2842⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4306 u90 90),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u91 Z1368 91),Z5287,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2180,(R Z6212 u75 75),Z2180,Z2180⟩,⟨Z3124,Z7003,Z3124,Z3124⟩⟩,⟨⟨(R (R Z649 u69 69) u78 78),Z4849,(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨Z1638,Z5573,Z1638,Z1638⟩,⟨Z2417,Z6398,Z2417,Z2417⟩,⟨Z3355,(R (R Z7251 u28 28) u75 75),Z3355,Z3355⟩⟩,⟨⟨Z882,(R (R Z4980 u14 14) u78 78),Z882,Z882⟩,⟨Z1768,Z5762,Z1768,Z1768⟩,⟨(R u52 Z2620 52),Z6604,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3606,(R Z7464 u108 108),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,Z7536,(R u65 Z22 65)⟩,⟨Z971,(R (R Z5005 u14 14) u78 78),Z971,Z971⟩,⟨(R u52 Z1828 52),Z5837,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2681 52),(R Z6700 u108 108),(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R Z272 u14 14),Z3878,(R Z7791 u108 108),(R Z272 u14 14)⟩,⟨(R u7 Z1143 7),(R Z5138 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),(R Z6062 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6871,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4654,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1479,(R Z5362 u90 90),Z1479,Z1479⟩,⟨Z2261,Z6271,Z2261,Z2261⟩,⟨(R u126 Z3205 126),Z7076,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z754 u75 75),(R (R (R Z4909 u14 14) u78 78) u84 84),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1680,Z5636,Z1680,Z1680⟩,⟨Z2467,Z6440,Z2467,Z2467⟩,⟨Z3424,(R Z7328 u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3729,(R Z7596 u28 28),(R u1 Z42 1)⟩,⟨Z1046,(R (R Z5035 u14 14) u78 78),Z1046,Z1046⟩,⟨Z1888,Z5910,Z1888,Z1888⟩,⟨Z2761,(R Z6757 u75 75),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4074 u14 14) u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,(R Z5172 u84 84),Z1182,Z1182⟩,⟨(R u104 Z2074 104),Z6106,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 Z2950 121),(R Z6897 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z553,(R (R Z4746 u14 14) u78 78),Z553,Z553⟩,⟨Z1568,(R Z5406 u90 90),Z1568,Z1568⟩,⟨Z2332,Z6320,Z2332,Z2332⟩,⟨(R Z3260 u123 123),(R Z7148 u108 108),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R Z807 u78 78),(R (R Z4930 u14 14) u78 78),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1724,Z5687,Z1724,Z1724⟩,⟨(R u57 Z2512 57),Z6500,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3500,(R Z7394 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3780,(R Z7674 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,(R Z5061 u84 84),Z1077,Z1077⟩,⟨Z1924,(R Z5992 u28 28),Z1924,Z1924⟩,⟨(R u126 Z2806 126),Z6805,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4134 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1229 u84 84),Z5227,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2136,(R Z6178 u75 75),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6961 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z615,Z4815,Z615,Z615⟩,⟨(R u91 Z1592 91),Z5535,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u126 Z2377 126),(R Z6362 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3322,(R Z7209 u75 75),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4966 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1754,Z5716,Z1754,Z1754⟩,⟨(R u52 Z2573 52),(R (R Z6555 u28 28) u108 108),(R u52 Z2573 52),(R u52 Z2573 52)⟩,⟨Z3550,(R Z7434 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z178,Z3835,(R Z7742 u28 28),Z178⟩,⟨Z1116,(R Z5111 u84 84),Z1116,Z1116⟩,⟨(R u104 Z1966 104),Z6028,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u120 Z2852 120),(R Z6839 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4405,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),Z5301,(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩,⟨Z2187,(R Z6224 u75 75),Z2187,Z2187⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7015,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z707 7),Z4860,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1646,Z5582,Z1646,Z1646⟩,⟨(R Z2427 u43 43),Z6408,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3373,(R Z7262 u75 75),Z3373,Z3373⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4985 u14 14) u78 78),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1788,Z5770,Z1788,Z1788⟩,⟨Z2651,Z6620,Z2651,Z2651⟩,⟨Z3611,(R Z7470 u108 108),Z3611,Z3611⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40823 ok40823)
