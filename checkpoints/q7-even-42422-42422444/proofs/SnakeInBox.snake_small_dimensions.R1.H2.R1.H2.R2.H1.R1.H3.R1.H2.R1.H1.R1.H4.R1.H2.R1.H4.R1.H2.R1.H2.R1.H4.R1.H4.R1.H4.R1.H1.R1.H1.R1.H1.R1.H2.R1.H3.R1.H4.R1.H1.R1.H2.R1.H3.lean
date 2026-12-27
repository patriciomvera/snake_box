import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s38388 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 57349) (lf 57349)) (node (lf 125355869642914) (lf 1144050653250650152) (lf 125355869642914) (lf 125355869642914)) (node (lf 8486430125394151096454) (lf 9150621011627589025888) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15973564586) (lf 7453340366678639755276) (lf 15973564586) (lf 15973564586))) (node (node (lf 79791760605869319544422404) (lf 1105960) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 792728653582860428) (lf 112162668904506) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731143) (lf 1103472078994309146) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 6272586621870053474326) (lf 8523800631) (lf 8523800631))) (node (node (lf 1450129) (lf 954865384644313146) (lf 1450129) (lf 1450129)) (node (lf 135802505322663) (lf 1008906378532094006) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769417) (lf 7305541231908302716936) (lf 66526963769417) (lf 66526963769417)) (node (lf 3547567) (lf 828753601907441700) (lf 3547567) (lf 3547567))) (node (node (lf 3959676955) (lf 9150485864056349065240) (lf 3959676955) (lf 3959676955)) (node (lf 1144019320927797406) (lf 1008922871206674496) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 9371954918371161129118) (lf 7305766411889671651336) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244337) (lf 792726998274670634) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597573) (lf 3244397) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652230) (lf 8043600165833586163756) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490495625) (lf 1103489669972656136) (lf 13490495625) (lf 13490495625)) (node (lf 1958063) (lf 675621313334919188) (lf 1958063) (lf 1958063))) (node (node (lf 1663115) (lf 1008900880973791243) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 17046683712) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 1103503965503078436) (lf 1728595) (lf 1728595)) (node (lf 16712130745) (lf 765694405930991638) (lf 16712130745) (lf 16712130745))) (node (node (lf 1677893651) (lf 1144026463994478603) (lf 1677893651) (lf 1677893651)) (node (lf 34638576115739) (lf 9371927874227233570870) (lf 34638576115739) (lf 34638576115739)) (node (lf 121510733373595) (lf 828744803935240200) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260687) (lf 792723700276658212) (lf 3260687) (lf 3260687))) (node (node (lf 156136825323532) (lf 1026915279751708712) (lf 156136825323532) (lf 156136825323532)) (node (lf 15235342531) (lf 9150503904843137646664) (lf 15235342531) (lf 15235342531)) (node (lf 1892579) (lf 999873890375893000) (lf 1892579) (lf 1892579)) (node (lf 3408193) (lf 7453376415266868084784) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 3473785) (lf 1409392645) (lf 1409392645)) (node (lf 11745468587) (lf 8412616112101741101100) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 101164465954828) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 738671708655091732) (lf 974931) (lf 974931))) (node (node (lf 253963) (lf 13691347020) (lf 253963) (lf 253963)) (node (lf 11215908654132681310224) (lf 119860995244116) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51133264076821) (lf 1103489672657010736) (lf 51133264076821) (lf 51133264076821)) (node (lf 2089087) (lf 909809593470238742) (lf 2089087) (lf 2089087))) (node (node (lf 10256524826167014998022) (lf 83567179005976) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 855787295844221098) (lf 1116994970222854202) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 794717) (lf 7305649318299359805448) (lf 794717) (lf 794717)) (node (lf 3244315) (lf 891802892078989348) (lf 3244315) (lf 3244315))) (node (node (lf 14966579351) (lf 100059853537320) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 9371981927318366765128) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 8781316788803793485836) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457353) (lf 107764488208452) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1105927) (lf 3473791) (lf 1105927) (lf 1105927)) (node (lf 11068262641749675245580) (lf 9371972904725949218860) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121509793849485) (lf 134700107169812) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859795) (lf 101165002588180) (lf 1859795) (lf 1859795))) (node (node (lf 1433759) (lf 15435874315) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578662) (lf 136354743648356) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577716423) (lf 134702925807678) (lf 16577716423) (lf 16577716423)) (node (lf 17249067257) (lf 909828290133966874) (lf 17249067257) (lf 17249067257))) (node (node (lf 48929945329673) (lf 123155503644696) (lf 48929945329673) (lf 48929945329673)) (node (lf 34638576148511) (lf 9150620990736868098106) (lf 34638576148511) (lf 34638576148511)) (node (lf 12913153249393756454942) (lf 765686709349597192) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326247) (lf 101166210547750) (lf 3326247) (lf 3326247))) (node (node (lf 12013838499) (lf 1117002666804314152) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167501956) (lf 8265123246295321624660) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16711999717) (lf 828753600296828940) (lf 16711999717) (lf 16711999717)) (node (lf 3490133) (lf 891817185193279550) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548869) (lf 3539297) (lf 548869) (lf 548869)) (node (lf 125355869642884) (lf 109962706092076) (lf 125355869642884) (lf 125355869642884)) (node (lf 40136939708425) (lf 9372063007504822370404) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693613) (lf 7453376395475658784780) (lf 7315693613) (lf 7315693613))) (node (node (lf 7379382255801213173892) (lf 100059182333963) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1433647) (lf 125356808634426) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 134700509823002) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 8191048005539336503318) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812127763) (lf 119856096297024) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 7527172402059630149686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691792317210304249880) (lf 5534689829625983565832) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3227913) (lf 6494019616045590200356) (lf 3227913) (lf 3227913))) (node (node (lf 120407194820755) (lf 8412634115505134338072) (lf 120407194820755) (lf 120407194820755)) (node (lf 175926223028272) (lf 1117015860944044096) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457348696) (lf 7305793433487435923464) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3424567) (lf 855777393594843178) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204363) (lf 3260783) (lf 1204363) (lf 1204363)) (node (lf 26940786663433) (lf 9371765739143089799212) (lf 26940786663433) (lf 26940786663433)) (node (lf 12175202411205714526218) (lf 134699301928968) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 17114718439) (lf 6493947549655459119124) (lf 17114718439) (lf 17114718439))) (node (node (lf 112709673787525) (lf 12214255627) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819226795) (lf 123158724870216) (lf 12819226795) (lf 12819226795)) (node (lf 6107586579) (lf 134702523793446) (lf 6107586579) (lf 6107586579)) (node (lf 1007707) (lf 792716003158392854) (lf 1007707) (lf 1007707))) (node (node (lf 10182981044251920580612) (lf 1026937269984591883) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11585104751532957843482) (lf 8486529194683838267446) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 120410684874907) (lf 675614716802023432) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195157) (lf 101166076264484) (lf 3195157) (lf 3195157))) (node (node (lf 6375596059) (lf 12482723880) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 8486457146985404858440) (lf 1613893) (lf 1613893)) (node (lf 1859747) (lf 6051198665889813790732) (lf 1859747) (lf 1859747)) (node (lf 3547567) (lf 909823887658270768) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 11745452195) (lf 7822338316140471222316) (lf 11745452195) (lf 11745452195)) (node (lf 59928551710789) (lf 1103492968776024076) (lf 59928551710789) (lf 59928551710789)) (node (lf 1007667) (lf 747678907909849108) (lf 1007667) (lf 1007667))) (node (node (lf 81605370723245044590002182) (lf 14630838362) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 136353669906516) (lf 1466419) (lf 1466419)) (node (lf 102762974726246480931749908) (lf 134701986283568) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14093884496544902529086) (lf 999881586957287446) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 100615582834835) (lf 7527046284777389129752) (lf 100615582834835) (lf 100615582834835)) (node (lf 855786745484361882) (lf 8486403096093294919738) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305051) (lf 828753600028393480) (lf 15101305051) (lf 15101305051)) (node (lf 3391773) (lf 828755801064947750) (lf 3391773) (lf 3391773))) (node (node (lf 10604445840) (lf 1144014369366392872) (lf 10604445840) (lf 10604445840)) (node (lf 112713432342661) (lf 8486457149184428113996) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504007367) (lf 7453160222693544607756) (lf 15504007367) (lf 15504007367)) (node (lf 3342667) (lf 108863999901766) (lf 3342667) (lf 3342667)))) (node (node (node (lf 581639) (lf 83571943735320) (lf 581639) (lf 581639)) (node (lf 11068532859376786243596) (lf 12214337590) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 120960038027404) (lf 1103466581167652886) (lf 120960038027404) (lf 120960038027404)) (node (lf 2007157) (lf 855765298966937620) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 16644137080) (lf 1187857) (lf 1187857)) (node (lf 105015777091763) (lf 139654620758136) (lf 105015777091763) (lf 105015777091763)) (node (lf 135254830104774) (lf 134703462613062) (lf 135254830104774) (lf 135254830104774)) (node (lf 17249018081) (lf 855768596964950042) (lf 17249018081) (lf 17249018081))) (node (node (lf 10268893333) (lf 139648178307096) (lf 10268893333) (lf 10268893333)) (node (lf 96114251522628260181950494) (lf 954873077803057216) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025195727) (lf 7231916385199915925512) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522857) (lf 855775194034716710) (lf 3522857) (lf 3522857))) (node (node (lf 15235080355) (lf 1008918473160097832) (lf 15235080355) (lf 15235080355)) (node (lf 56630151028807) (lf 9150593983432754987092) (lf 56630151028807) (lf 56630151028807)) (node (lf 16711999689) (lf 765688907835981836) (lf 16711999689) (lf 16711999689)) (node (lf 3277145) (lf 8191264200311683235902) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 286739) (lf 3457381) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 123156845821996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933703852101) (lf 630578722877046792) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826438291535) (lf 909804096448970764) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1138699) (lf 126452897726504) (lf 1138699) (lf 1138699)) (node (lf 7449485359) (lf 13422362688) (lf 7449485359) (lf 7449485359)) (node (lf 1071978770998051014) (lf 1103478676735262756) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023655) (lf 7453223278585886048278) (lf 2023655) (lf 2023655))) (node (node (lf 14161191059) (lf 1008916274136809483) (lf 14161191059) (lf 14161191059)) (node (lf 136901614297241) (lf 9150485880549023481910) (lf 136901614297241) (lf 136901614297241)) (node (lf 52232909840411) (lf 828743704423596040) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 7453250307880231714852) (lf 3178765) (lf 3178765))) (node (node (lf 981871590588432522) (lf 9150539907251877609496) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033730115) (lf 1117019159478976576) (lf 5033730115) (lf 5033730115)) (node (lf 17248821471) (lf 7453376393276635529224) (lf 17248821471) (lf 17248821471)) (node (lf 3391803) (lf 93464394596394) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 1333091880732508168) (lf 9371783753541599313964) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 13893214411) (lf 666609718919331852) (lf 13893214411) (lf 13893214411)) (node (lf 2105583) (lf 7453178241490100633620) (lf 2105583) (lf 2105583))) (node (node (lf 918813498284261508) (lf 1105984) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040583343) (lf 139651399532616) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 1103492970520854566) (lf 14295916691) (lf 14295916691)) (node (lf 1711434936395595868) (lf 101165136805910) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 954846693886673028) (lf 1008926169741606923) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105016045559963) (lf 9372062982216054931510) (lf 105016045559963) (lf 105016045559963)) (node (lf 990912328639266970) (lf 7305604282303086018568) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277079) (lf 7453340379872779288612) (lf 3277079) (lf 3277079))) (node (node (lf 1302683) (lf 14227767336) (lf 1302683) (lf 1302683)) (node (lf 55531042086981) (lf 8412697192288196706376) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134604253569890156580) (lf 828743704692031500) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3342661) (lf 882809992917844030) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074084997) (lf 3441021) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 8412670155297269645356) (lf 1417261) (lf 1417261)) (node (lf 51132727140365) (lf 1103464382010146836) (lf 51132727140365) (lf 51132727140365)) (node (lf 111830139851395718072385586) (lf 828759098391920660) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1433745) (lf 15033491552) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 126458467762266) (lf 12282388643) (lf 12282388643)) (node (lf 1098999269653364932) (lf 104465953677374) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310388959) (lf 7010510430214329516058) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12282175639) (lf 9371720692151699734552) (lf 12282175639) (lf 12282175639)) (node (lf 35738356244535) (lf 9371864826031473524794) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305037) (lf 7453232278088559411208) (lf 15101305037) (lf 15101305037)) (node (lf 3195173) (lf 7305703377987562766374) (lf 3195173) (lf 3195173))) (node (node (lf 123155906756752) (lf 981886979388424232) (lf 123155906756752) (lf 123155906756752)) (node (lf 117111747289221) (lf 9371927886321861476428) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781959) (lf 6272586616372495335436) (lf 16577781959) (lf 16577781959)) (node (lf 3178833) (lf 1071967774337515594) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1630343) (lf 10200743947) (lf 1630343) (lf 1630343)) (node (lf 103915460059301) (lf 119858981978166) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465227) (lf 1103478675795738646) (lf 5436465227) (lf 5436465227)) (node (lf 2040053) (lf 7453376399873705295892) (lf 2040053) (lf 2040053))) (node (node (lf 3288473609) (lf 17046790270) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091735) (lf 8264979114614571089974) (lf 105015777091735) (lf 105015777091735)) (node (lf 135254830006422) (lf 16442392656) (lf 135254830006422) (lf 135254830006422)) (node (lf 3195139) (lf 7453376403172240179226) (lf 3195139) (lf 3195139))) (node (node (lf 12416393367) (lf 837753097870065688) (lf 12416393367) (lf 12416393367)) (node (lf 140200551866543) (lf 1035937872303685696) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101321375) (lf 792708307113869320) (lf 15101321375) (lf 15101321375)) (node (lf 3260715) (lf 882796792335859750) (lf 3260715) (lf 3260715))) (node (node (lf 1351717) (lf 981901273039798312) (lf 1351717) (lf 1351717)) (node (lf 12027736546106405347334) (lf 9372062998708729348180) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2040009) (lf 792710505600253964) (lf 2040009) (lf 2040009)) (node (lf 3440987) (lf 891820483728162884) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1106053) (lf 3408231) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 139649520484396) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101460473106039095364) (lf 1103473177297993736) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 13503584176538181550126) (lf 5682272796012252938260) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 614411) (lf 11543085067) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 15033172032) (lf 4228243495) (lf 4228243495)) (node (lf 12396576851988690042896) (lf 1103490771363348516) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1693419988264583256) (lf 6494019608349008805910) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12013756563) (lf 1144024264971190283) (lf 12013756563) (lf 12013756563)) (node (lf 136351858475160) (lf 8486457137089800208438) (lf 136351858475160) (lf 136351858475160)) (node (lf 104576584816600607743361050) (lf 666607517010395144) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326221) (lf 7010555471708161441828) (lf 3326221) (lf 3326221))) (node (node (lf 1812111373) (lf 9150593950447406153752) (lf 1812111373) (lf 1812111373)) (node (lf 14161584323) (lf 8043699260418551283784) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 909801897425715208) (lf 15504023779) (lf 15504023779)) (node (lf 3244351) (lf 7453340386469849055280) (lf 3244351) (lf 3244351)))) (node (node (node (lf 872488965) (lf 3375481) (lf 872488965) (lf 872488965)) (node (lf 10994466657705893576714) (lf 7527172396562072010796) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893198019) (lf 747674511809495052) (lf 13893198019) (lf 13893198019)) (node (lf 974965) (lf 828752501322055700) (lf 974965) (lf 974965))) (node (node (lf 139271) (lf 13422878792) (lf 139271) (lf 139271)) (node (lf 35737416605737) (lf 125358016593996) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569923) (lf 1103492970789290026) (lf 14698569923) (lf 14698569923)) (node (lf 2007261) (lf 7453367393773962166294) (lf 2007261) (lf 2007261))) (node (node (lf 116558434312324) (lf 1117015861950873696) (lf 116558434312324) (lf 116558434312324)) (node (lf 105015911276715) (lf 981886979388473402) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241869901) (lf 6125057697579801018376) (lf 6241869901) (lf 6241869901)) (node (lf 3424537) (lf 882795692287361060) (lf 3424537) (lf 3424537))) (node (node (lf 10671579287) (lf 15435874344) (lf 10671579287) (lf 10671579287)) (node (lf 112713432342723) (lf 8486511190180933402696) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789605) (lf 7453151215494289850380) (lf 15369789605) (lf 15369789605)) (node (lf 3260743) (lf 104465953390654) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964965) (lf 9371927868729675431980) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939107644646129676) (lf 134702523645972) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007219) (lf 882806691967041556) (lf 2007219) (lf 2007219))) (node (node (lf 1695883) (lf 15301640203) (lf 1695883) (lf 1695883)) (node (lf 837769598262853778) (lf 126458870415456) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1098999269653250196) (lf 16443179088) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1153061708850118846) (lf 7010555466210603302938) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1253401) (lf 109961363914776) (lf 1253401) (lf 1253401)) (node (lf 35738356211743) (lf 8265123232001670463546) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690034767) (lf 7010528434717234380808) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211559) (lf 882806693175001126) (lf 3211559) (lf 3211559))) (node (node (lf 2885984291) (lf 136347495432232) (lf 2885984291) (lf 2885984291)) (node (lf 7822338331541218279556) (lf 8486529206778466173004) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143297191) (lf 7010501415318493364236) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375445) (lf 7305793463174249873470) (lf 3375445) (lf 3375445)))) (node (node (node (lf 40134926082057) (lf 1026904286984699928) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390243469) (lf 136351656640566) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 1103492969447112726) (lf 5302214727) (lf 5302214727)) (node (lf 8523817079) (lf 909808494495481876) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187981) (lf 1026920777309929483) (lf 1187981) (lf 1187981)) (node (lf 135802102669463) (lf 9371783759039157452854) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332377) (lf 6051162634893771505672) (lf 53332287332377) (lf 53332287332377)) (node (lf 3318163) (lf 8781559990880253329434) (lf 3318163) (lf 3318163))) (node (node (lf 101715094446217) (lf 7527172385566955733016) (lf 101715094446217) (lf 101715094446217)) (node (lf 860289795624386718) (lf 981896874993221696) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 17114587355) (lf 909828288926007304) (lf 17114587355) (lf 17114587355)) (node (lf 3457325) (lf 909818390100131878) (lf 3457325) (lf 3457325))) (node (node (lf 88255274378863047984037892) (lf 1144034160575987752) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893181639) (lf 9150621008329054142554) (lf 13893181639) (lf 13893181639)) (node (lf 16040681643) (lf 891813890684928012) (lf 16040681643) (lf 16040681643)) (node (lf 3277151) (lf 111056580640842) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 90117) (lf 3440993) (lf 90117) (lf 90117)) (node (lf 1026915284114751620) (lf 100067101294636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 9371981940512506298464) (lf 1646665) (lf 1646665)) (node (lf 15168258218) (lf 855760900383555596) (lf 15168258218) (lf 15168258218))) (node (node (lf 79791760605869320014209030) (lf 327691) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 846773498580123788) (lf 116560715481146) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449862223) (lf 134702523695130) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 7010456384819777716246) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 1026922976333217803) (lf 1204243) (lf 1204243)) (node (lf 135802505322647) (lf 1026920777310011446) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287234073) (lf 7453115184498247565320) (lf 53332287234073) (lf 53332287234073)) (node (lf 3383707) (lf 7305658340891777351716) (lf 3383707) (lf 3383707))) (node (node (lf 6107389979) (lf 9371846792941266337816) (lf 6107389979) (lf 6107389979)) (node (lf 9371806279240076607646) (lf 1117009263874179136) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1843297) (lf 7453340364479616499720) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 792726998811541546) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204359) (lf 3309933) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 8264961094718503436332) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 110514207752328) (lf 1103490769484300296) (lf 110514207752328) (lf 110514207752328)) (node (lf 17114718439) (lf 675621313871790100) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155085) (lf 1026915279751708683) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 112163608428616) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 1103512761596231716) (lf 6107603027) (lf 6107603027)) (node (lf 17249018041) (lf 8191120063133374562326) (lf 17249018041) (lf 17249018041))) (node (node (lf 5704425491) (lf 981901276059746388) (lf 5704425491) (lf 5704425491)) (node (lf 34638576050203) (lf 8486511180285328752694) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066955) (lf 7305586267904576503816) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293455) (lf 855785095276511268) (lf 3293455) (lf 3293455))) (node (node (lf 1302559) (lf 1116987273641295912) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 9371864833728054919240) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 1071931485487562760) (lf 15504007363) (lf 15504007363)) (node (lf 3440961) (lf 891809488611885104) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431523) (lf 8486403088396713525292) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921925) (lf 134702523580428) (lf 44535388921925) (lf 44535388921925)) (node (lf 974899) (lf 8191093040436098662420) (lf 974899) (lf 974899))) (node (node (lf 385055) (lf 14228185172) (lf 385055) (lf 385055)) (node (lf 11879702701) (lf 123159530176596) (lf 11879702701) (lf 11879702701)) (node (lf 48933972254741) (lf 1103490772168654896) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975227999) (lf 909809594007109654) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10256632912558071889926) (lf 1026904284635398168) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 855787295844221082) (lf 1144016568389730362) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6241820749) (lf 7453223270889304653832) (lf 6241820749) (lf 6241820749)) (node (lf 3277083) (lf 909817290051633188) (lf 3277083) (lf 3277083))) (node (node (lf 14966841503) (lf 954863182198259752) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 9372062992111659581512) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400242012121219142) (lf 6051207673089068548108) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3162443) (lf 107764488273988) (lf 3162443) (lf 3162443)))) (node (node (node (lf 73735) (lf 3506559) (lf 73735) (lf 73735)) (node (lf 11068532859376786292772) (lf 9371981911925203976236) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121509793800333) (lf 134700107235348) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859763) (lf 1071957876316946452) (lf 1859763) (lf 1859763))) (node (node (lf 1695903) (lf 15436177510) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578646) (lf 139653278580836) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14966907031) (lf 1103490773510832196) (lf 14966907031) (lf 14966907031)) (node (lf 2105599) (lf 101165405241370) (lf 2105599) (lf 2105599))) (node (node (lf 1261056275853262868) (lf 125354526933016) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 69823216705591) (lf 9371981919621785370682) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913288357932668928030) (lf 8191120055436793167880) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3408169) (lf 999900283486847014) (lf 3408169) (lf 3408169))) (node (node (lf 15235063971) (lf 1144024264971190312) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 9150566961834990714964) (lf 1630279) (lf 1630279)) (node (lf 15504023753) (lf 7453232280287582666764) (lf 15504023753) (lf 15504023753)) (node (lf 3539285) (lf 891817185730150462) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 155659) (lf 3375461) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 112161729380396) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 134701181263908) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315497005) (lf 891789697402585100) (lf 7315497005) (lf 7315497005))) (node (node (lf 900799099506311300) (lf 109960223064104) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719403) (lf 126456320278586) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 134700509888538) (lf 14966972615) (lf 14966972615)) (node (lf 17114783975) (lf 6493992586751244533782) (lf 17114783975) (lf 17114783975))) (node (node (lf 10134659219) (lf 136348770959424) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 8043681236124437119030) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691900407449987383320) (lf 5682263782215928414216) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3260681) (lf 7010528450110397169700) (lf 3260681) (lf 3260681))) (node (node (lf 120409073901723) (lf 9150503878454858579992) (lf 120409073901723) (lf 120409073901723)) (node (lf 21475369008) (lf 1144037459110920256) (lf 21475369008) (lf 21475369008)) (node (lf 1585320401457348688) (lf 7453367386077380771848) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473719) (lf 891806190613872682) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 26940786647049) (lf 837764092986343468) (lf 26940786647049) (lf 26940786647049)) (node (lf 12175256455500821782538) (lf 1103512759717183496) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16040911055) (lf 828747003763834900) (lf 16040911055) (lf 16040911055))) (node (node (lf 112711552868493) (lf 12483354682) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452267) (lf 125357748158536) (lf 16040452267) (lf 16040452267)) (node (lf 1745107) (lf 101166210834470) (lf 1745107) (lf 1745107)) (node (lf 1007675) (lf 792716003695263766) (lf 1007675) (lf 1007675))) (node (node (lf 117108257235091) (lf 1117009264881107028) (lf 117108257235091) (lf 117108257235091)) (node (lf 11585104749883086422042) (lf 9150611981338590085174) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 999920078253867210) (lf 8191029983444245594120) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162391) (lf 101166076330020) (lf 3162391) (lf 3162391))) (node (node (lf 4228112407) (lf 524328) (lf 4228112407) (lf 4228112407)) (node (lf 46734412161093) (lf 9150539933640156676168) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 6124985642184786214924) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 8191264192615101841456) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 4630814725) (lf 4630814725)) (node (lf 12550791339) (lf 9150503889449974857772) (lf 12550791339) (lf 12550791339)) (node (lf 42336231399437) (lf 134699570298892) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 828755799856988180) (lf 811091) (lf 811091))) (node (node (lf 1187979) (lf 14630469643) (lf 1187979) (lf 1187979)) (node (lf 3959873587) (lf 139652204838996) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400518164) (lf 1103503966308384816) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 14093884496544902398014) (lf 7305649328194964455450) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10268893331) (lf 7822194189957278826520) (lf 10268893331) (lf 10268893331)) (node (lf 12685107373) (lf 9150485882748046737466) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 7010510420318724866056) (lf 14832853205) (lf 14832853205)) (node (lf 3440925) (lf 7453250308979743342630) (lf 3440925) (lf 3440925))) (node (node (lf 123155906756752) (lf 102258876825640) (lf 123155906756752) (lf 123155906756752)) (node (lf 125908377215173) (lf 9150539935839179931724) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007335) (lf 675616915288408076) (lf 15504007335) (lf 15504007335)) (node (lf 3391821) (lf 111063023091786) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1122439) (lf 774702701744422923) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 109963377180726) (lf 97318390292645) (lf 97318390292645)) (node (lf 990904631520952460) (lf 1103472078725873686) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 991349) (lf 7453367392674450538516) (lf 991349) (lf 991349))) (node (node (lf 1140957193) (lf 17046683655) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 7379535399074901999670) (lf 101717107957927) (lf 101717107957927)) (node (lf 122059885166742) (lf 134703462678598) (lf 122059885166742) (lf 122059885166742)) (node (lf 2105569) (lf 855768597501820954) (lf 2105569) (lf 2105569))) (node (node (lf 84122774184073) (lf 6863008534118911098904) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911309487) (lf 981894675969933376) (lf 105015911309487) (lf 105015911309487)) (node (lf 140202833862875) (lf 7305703361494888349704) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162411) (lf 855775194571587622) (lf 3162411) (lf 3162411))) (node (node (lf 12013887651) (lf 1026932871938015272) (lf 12013887651) (lf 12013887651)) (node (lf 56630151012419) (lf 9371954912317672259668) (lf 56630151012419) (lf 56630151012419)) (node (lf 2040037) (lf 765688908372852748) (lf 2040037) (lf 2040037)) (node (lf 3342681) (lf 8781560010671462629438) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 548883) (lf 3506533) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 125355869110316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120437257) (lf 1103463281693196296) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438291503) (lf 8781559983183671934988) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 106507) (lf 126453166161960) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 13690830912) (lf 3154468903) (lf 3154468903)) (node (lf 44535523156041) (lf 134702523777060) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577781943) (lf 828753600967917590) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403111059) (lf 1026930675532202056) (lf 10403111059) (lf 10403111059)) (node (lf 12416630936) (lf 9371846809433940754486) (lf 12416630936) (lf 12416630936)) (node (lf 104576584825608357357961290) (lf 7010429355525432049672) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195149) (lf 765702101975515172) (lf 3195149) (lf 3195149))) (node (node (lf 981886983952621706) (lf 9371900836136794882072) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 5033746499) (lf 1144040757645852736) (lf 5033746499) (lf 5033746499)) (node (lf 140752589668572) (lf 891787498379329544) (lf 140752589668572) (lf 140752589668572)) (node (lf 3440955) (lf 855785096081817648) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597603) (lf 3391859) (lf 1597603) (lf 1597603)) (node (lf 1333091880732491784) (lf 900814488306450476) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 120410282221763) (lf 1103464381473275916) (lf 120410282221763) (lf 120410282221763)) (node (lf 1958065) (lf 693635711844433940) (lf 1958065) (lf 1958065))) (node (node (lf 918828891648401546) (lf 524299) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1450033) (lf 116561923440716) (lf 1450033) (lf 1450033)) (node (lf 1794259) (lf 134701315129382) (lf 1794259) (lf 1794259)) (node (lf 2105589) (lf 7453340372176197894166) (lf 2105589) (lf 2105589))) (node (node (lf 116558434312338) (lf 1026940568519524363) (lf 116558434312338) (lf 116558434312338)) (node (lf 103916399648939) (lf 900822184887844922) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810525) (lf 7453178234893030866952) (lf 1810525) (lf 1810525)) (node (lf 3293463) (lf 855774094523088932) (lf 3293463) (lf 3293463))) (node (node (lf 1302679) (lf 14630469672) (lf 1302679) (lf 1302679)) (node (lf 97926090784102505085681668) (lf 8486484168583169130568) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076771388835266596) (lf 7010429357724455305228) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162439) (lf 891817192172601406) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221568645) (lf 3473789) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 9150539918246993887276) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162573) (lf 1103472078591655956) (lf 59928820162573) (lf 59928820162573)) (node (lf 2023669) (lf 7453277320681902964756) (lf 2023669) (lf 2023669))) (node (node (lf 1695889) (lf 15033171979) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 136354072559706) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364884) (lf 134703329247300) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310388927) (lf 7453232287984164061210) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12282159251) (lf 100065759117336) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244527) (lf 8265096210403906191418) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832804045) (lf 747672310303211528) (lf 14832804045) (lf 14832804045)) (node (lf 3227941) (lf 7453277330577507614758) (lf 3227941) (lf 3227941))) (node (node (lf 15033630864) (lf 1008908577555300392) (lf 15033630864) (lf 15033630864)) (node (lf 125907840311429) (lf 8412724216084984234060) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577781927) (lf 7453178237092054122508) (lf 16577781927) (lf 16577781927)) (node (lf 3211601) (lf 12348751952) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1122313) (lf 10201686040) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 123157516910646) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 134702523662358) (lf 5436465223) (lf 5436465223)) (node (lf 2007269) (lf 891794095449096212) (lf 2007269) (lf 2007269))) (node (node (lf 5435957257) (lf 100064886784054) (lf 5435957257) (lf 5435957257)) (node (lf 135802505339063) (lf 8412553067204515938358) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568218308758) (lf 134706147213392) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3227907) (lf 909811792493494298) (lf 3227907) (lf 3227907))) (node (node (lf 101715094462601) (lf 9150422813661565763608) (lf 101715094462601) (lf 101715094462601)) (node (lf 140200551866527) (lf 1117002666804314176) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202833862863) (lf 855785093397463048) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309867) (lf 891803991053746214) (lf 3309867) (lf 3309867))) (node (node (lf 55528088969251) (lf 1008922871206674472) (lf 55528088969251) (lf 55528088969251)) (node (lf 12027736546106338197510) (lf 9150593986731289870426) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136354878750920) (lf 792710506137124876) (lf 136354878750920) (lf 136354878750920)) (node (lf 3490139) (lf 891820484265033796) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138821) (lf 3424615) (lf 1138821) (lf 1138821)) (node (lf 819750800901554310) (lf 6863008545114027376684) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490512069) (lf 1103478674856214536) (lf 13490512069) (lf 13490512069)) (node (lf 1958119) (lf 828744804740546580) (lf 1958119) (lf 1958119))) (node (node (lf 1155211) (lf 900814488306286599) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 15301640256) (lf 7449468967) (lf 7449468967)) (node (lf 12396644407632502292496) (lf 1103492970386636836) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 206716307161204) (lf 7010528442413815775254) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14161240211) (lf 954875280517398604) (lf 14161240211) (lf 14161240211)) (node (lf 136351858475160) (lf 9371900852629469298742) (lf 136351858475160) (lf 136351858475160)) (node (lf 122610379350219) (lf 666607517547266056) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162383) (lf 7305703376888051138596) (lf 3162383) (lf 3162383))) (node (node (lf 156136825372692) (lf 11543085096) (lf 156136825372692) (lf 156136825372692)) (node (lf 15235326147) (lf 8265060189303468556360) (lf 15235326147) (lf 15235326147)) (node (lf 1876195) (lf 8191264170624869285896) (lf 1876195) (lf 1876195)) (node (lf 3309887) (lf 855780692129726512) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 1409359877) (lf 1409359877)) (node (lf 10994520702001000833034) (lf 7822320301741961707564) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14698537163) (lf 1103473177566429196) (lf 14698537163) (lf 14698537163)) (node (lf 958515) (lf 7305649324896429572116) (lf 958515) (lf 958515))) (node (node (lf 253969) (lf 13422911560) (lf 253969) (lf 253969)) (node (lf 35737416572945) (lf 126457528238156) (lf 35737416572945) (lf 35737416572945)) (node (lf 14698569875) (lf 134701583630378) (lf 14698569875) (lf 14698569875)) (node (lf 2007229) (lf 882787995705966614) (lf 2007229) (lf 2007229))) (node (node (lf 1237015) (lf 1144039658134208523) (lf 1237015) (lf 1237015)) (node (lf 105015911276699) (lf 1008908577555349562) (lf 105015911276699) (lf 105015911276699)) (node (lf 761947) (lf 6493992579054663139336) (lf 761947) (lf 761947)) (node (lf 3490073) (lf 882795692824231972) (lf 3490073) (lf 3490073))) (node (node (lf 12819095707) (lf 16643981352) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853827) (lf 9150593976835685220424) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369543845) (lf 666609716033650700) (lf 15369543845) (lf 15369543845)) (node (lf 3293511) (lf 1071961177267748926) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 9150593961442522431532) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114897932) (lf 1103489670777962516) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2023651) (lf 891813891221798932) (lf 2023651) (lf 2023651))) (node (node (lf 1302663) (lf 15301959780) (lf 1302663) (lf 1302663)) (node (lf 1499191) (lf 136354475212896) (lf 1499191) (lf 1499191)) (node (lf 14967005383) (lf 16443179096) (lf 14967005383) (lf 14967005383)) (node (lf 1153061708849987774) (lf 7453277323980437848090) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 13745439023113) (lf 112160387203096) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823350956087) (lf 9371927876426256826426) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701915) (lf 7305676339897124077576) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227943) (lf 891813892429758502) (lf 3227943) (lf 3227943))) (node (node (lf 2886000675) (lf 139646432968744) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 9150611993433217990732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805189808295) (lf 7453223273088327909388) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391829) (lf 882809985938522174) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79790579942186610048679940) (lf 1026904284635267083) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 103915728511117) (lf 139650191573046) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989323) (lf 134700241387542) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 81369766690836) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456909) (lf 1144014370239397942) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841255) (lf 900819985864589366) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426865737) (lf 6493884492663606050824) (lf 66526426865737) (lf 66526426865737)) (node (lf 3350935) (lf 84668301574170) (lf 3350935) (lf 3350935))) (node (node (lf 12416393353) (lf 7822320290746845429784) (lf 12416393353) (lf 12416393353)) (node (lf 1144019321196298414) (lf 1008918473160097856) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 14967070879) (lf 101164197216264) (lf 14967070879) (lf 14967070879)) (node (lf 3522861) (lf 8781559997477323096102) (lf 3522861) (lf 3522861))) (node (node (lf 125905692565667) (lf 1117015860944044072) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503794375) (lf 9372063002007264231514) (lf 15503794375) (lf 15503794375)) (node (lf 15235375275) (lf 909828289194442764) (lf 15235375275) (lf 15235375275)) (node (lf 3318163) (lf 1071967769371213898) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 155653) (lf 155653)) (node (lf 125355399856260) (lf 102266124582956) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120453701) (lf 9372063005305799114848) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857051963562) (lf 855760900920426508) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 110511187370117) (lf 1138728) (lf 110511187370117) (lf 110511187370117)) (node (lf 846771849111306380) (lf 119859250413626) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13893198023) (lf 1103486372645683226) (lf 13893198023) (lf 13893198023)) (node (lf 17114800375) (lf 7453178242589612261398) (lf 17114800375) (lf 17114800375))) (node (node (lf 1543675923) (lf 112159514787904) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 1035927976698970166) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769369) (lf 630578719991365640) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178761) (lf 7453232293481722200100) (lf 3178761) (lf 3178761))) (node (node (lf 50031738740763) (lf 7822338305145354944536) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926223028272) (lf 1144030862041055296) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690018385) (lf 855758701360300040) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359031) (lf 909828291207708714) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335431) (lf 3162479) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 8412535047308448284716) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 1103492968507588616) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 6051225691885624573972) (lf 16040911023) (lf 16040911023))) (node (node (lf 5167751181) (lf 1144008871808172043) (lf 5167751181) (lf 5167751181)) (node (lf 16040468655) (lf 116561655005256) (lf 16040468655) (lf 16040468655)) (node (lf 5704933443) (lf 1103478676869480486) (lf 5704933443) (lf 5704933443)) (node (lf 1153058410315284664) (lf 7010555464011580047382) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5704458261) (lf 1008922873824018516) (lf 5704458261) (lf 5704458261)) (node (lf 11585104751532957909034) (lf 9150593966940080570422) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610245066907) (lf 7453160220494521352200) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 891813892295540772) (lf 3326223) (lf 3326223))) (node (node (lf 2080595991) (lf 1144008871808172072) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 8265096218100487585864) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 5534689831825006821388) (lf 15504007331) (lf 15504007331)) (node (lf 3506497) (lf 891809489148756016) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 4630618117) (lf 4630618117)) (node (lf 11611234467) (lf 9150485875051465343020) (lf 11611234467) (lf 11611234467)) (node (lf 59928820162635) (lf 101164466003980) (lf 59928820162635) (lf 59928820162635)) (node (lf 1007715) (lf 828753600833699860) (lf 1007715) (lf 1007715))) (node (node (lf 647199) (lf 14227767307) (lf 647199) (lf 647199)) (node (lf 11879686289) (lf 125358553464916) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400632900) (lf 1103492971191943216) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826438225983) (lf 8191264178321450680342) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10256632915856673923078) (lf 1116976278524985368) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 855787295844155546) (lf 8265042167208377647162) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 761941) (lf 738665111048454152) (lf 761941) (lf 761941)) (node (lf 3326235) (lf 8781559996377811468324) (lf 3326235) (lf 3326235))) (node (node (lf 15100797081) (lf 1026920777309929512) (lf 15100797081) (lf 15100797081)) (node (lf 117111747322053) (lf 8265096220299510841420) (lf 117111747322053) (lf 117111747322053)) (node (lf 13208400242012121219110) (lf 6493929530858903093260) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3195211) (lf 909835988728627270) (lf 3195211) (lf 3195211)))) (node (node (node (lf 188423) (lf 3539327) (lf 188423) (lf 188423)) (node (lf 11068532859376786292748) (lf 9372062976718496792620) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 120960038027460) (lf 1103503964429336596) (lf 120960038027460) (lf 120960038027460)) (node (lf 1728691) (lf 7453340371076686266388) (lf 1728691) (lf 1728691))) (node (node (lf 1695919) (lf 16644104312) (lf 1695919) (lf 1695919)) (node (lf 11437512780695877238806) (lf 136354877866086) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16577716375) (lf 134703328395332) (lf 16577716375) (lf 16577716375)) (node (lf 17249067233) (lf 7231979445490303877146) (lf 17249067233) (lf 17249067233))) (node (node (lf 1261056275853262856) (lf 126454038577176) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 69823216705567) (lf 9372062984415078187066) (lf 69823216705567) (lf 69823216705567)) (node (lf 12913288357382577569822) (lf 828759097586614280) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3424553) (lf 1071957877524906022) (lf 3424553) (lf 3424553))) (node (node (lf 11476983971) (lf 954875276826345512) (lf 11476983971) (lf 11476983971)) (node (lf 43435608825923) (lf 9371927890719907987540) (lf 43435608825923) (lf 43435608825923)) (node (lf 2040039) (lf 747674509326467084) (lf 2040039) (lf 2040039)) (node (lf 3178841) (lf 909831583702794302) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286731) (lf 3391845) (lf 286731) (lf 286731)) (node (lf 56628540153895) (lf 116559775957036) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120453641) (lf 134703328747588) (lf 44535120453641) (lf 44535120453641)) (node (lf 1639370194458083372) (lf 891789697939456012) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 900803497552822404) (lf 116557292929064) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3288719399) (lf 136351925076026) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 1103473179177041956) (lf 16040714439) (lf 16040714439)) (node (lf 2089207) (lf 7231862349700968775702) (lf 2089207) (lf 2089207))) (node (node (lf 10403094675) (lf 139647305891904) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 8265042165009354391606) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103972048137830297449857048) (lf 6051198663690790535176) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3293449) (lf 7231889378995314442276) (lf 3293449) (lf 3293449))) (node (node (lf 120409073868947) (lf 8265096191712208519192) (lf 120409073868947) (lf 120409073868947)) (node (lf 1597507) (lf 1117018059967332416) (lf 1597507) (lf 1597507)) (node (lf 1585320401323098192) (lf 882780299124572168) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522871) (lf 909820588586516522) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3309935) (lf 1597579) (lf 1597579)) (node (lf 1333091880732508196) (lf 7379535393577343860780) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 12175256455500754599946) (lf 666609718516678668) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911023) (lf 7010456383720266088468) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552835717) (lf 12482723851) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226791) (lf 126457259802696) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 1103489671985922086) (lf 14698586323) (lf 14698586323)) (node (lf 1007725) (lf 855785094336987158) (lf 1007725) (lf 1007725))) (node (node (lf 117108257235077) (lf 1144030862645379156) (lf 117108257235077) (lf 117108257235077)) (node (lf 105016045559987) (lf 9371972910223507357750) (lf 105016045559987) (lf 105016045559987)) (node (lf 999920078253867162) (lf 6272586614173472079880) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211543) (lf 1071957877390688292) (lf 3211543) (lf 3211543))) (node (node (lf 6375596055) (lf 13422362664) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 9371900862525073948744) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134604257418382426180) (lf 6272559594774731063308) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3195205) (lf 8781560002974881234992) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 9463472261) (lf 9463472261)) (node (lf 12550758563) (lf 9371864818334892130348) (lf 12550758563) (lf 12550758563)) (node (lf 59928551710733) (lf 134699570364428) (lf 59928551710733) (lf 59928551710733)) (node (lf 811059) (lf 7453250299084138692628) (lf 811059) (lf 811059))) (node (node (lf 1187975) (lf 14630871130) (lf 1187975) (lf 1187975)) (node (lf 3691405331) (lf 123159932829786) (lf 3691405331) (lf 3691405331)) (node (lf 117112149942421) (lf 104465953628222) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093884496544365527102) (lf 7453223280784909303834) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 100615985504407) (lf 8264916047727113371672) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685099180) (lf 9371846811632964010042) (lf 12685099180) (lf 12685099180)) (node (lf 14832853197) (lf 7231871349203642138632) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 765703202024013862) (lf 3490077) (lf 3490077))) (node (node (lf 15033680024) (lf 900822184887795752) (lf 15033680024) (lf 15033680024)) (node (lf 117111478853765) (lf 9371900864724097204300) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911047) (lf 675616915825278988) (lf 16040911047) (lf 16040911047)) (node (lf 3457357) (lf 111063023157322) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1237127) (lf 10200743943) (lf 1237127) (lf 1237127)) (node (lf 103915728511147) (lf 112162400469046) (lf 103915728511147) (lf 103915728511147)) (node (lf 120960037978252) (lf 1103473178237517846) (lf 120960037978252) (lf 120960037978252)) (node (lf 958565) (lf 882786896194338836) (lf 958565) (lf 958565))) (node (node (lf 3288473613) (lf 17046757502) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957911) (lf 7527109351664846848054) (lf 101717107957911) (lf 101717107957911)) (node (lf 135254830104726) (lf 134703731048522) (lf 135254830104726) (lf 135254830104726)) (node (lf 3162371) (lf 8191210137324945391642) (lf 3162371) (lf 3162371))) (node (node (lf 101715094462613) (lf 819738699360550936) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015911309471) (lf 1008916274136809536) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321423) (lf 7453277314084833198088) (lf 15101321423) (lf 15101321423)) (node (lf 3195179) (lf 7305793449980110340134) (lf 3195179) (lf 3195179))) (node (node (lf 15235113123) (lf 1117004865827602472) (lf 15235113123) (lf 15235113123)) (node (lf 12027628456416746422278) (lf 9150611997831264501844) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1876169) (lf 7010555458514021908492) (lf 1876169) (lf 1876169)) (node (lf 3359067) (lf 104459510874174) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548899) (lf 3539301) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 126455380754476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 1103464381204840456) (lf 48933166948361) (lf 48933166948361)) (node (lf 1648378493358686254) (lf 76971720179724) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 221195) (lf 139646432772107) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 14227767360) (lf 4228243499) (lf 4228243499)) (node (lf 53331750395977) (lf 1103486373316771876) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023607) (lf 7453232285785140805654) (lf 2023607) (lf 2023607))) (node (node (lf 12013723795) (lf 1035937874518523976) (lf 12013723795) (lf 12013723795)) (node (lf 16644513974) (lf 8043699250522946633782) (lf 16644513974) (lf 16644513974)) (node (lf 104576584825608357357961242) (lf 7305577260705321746440) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244301) (lf 765702102512386084) (lf 3244301) (lf 3244301))) (node (node (lf 981886983751221386) (lf 9371927857734559154200) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13356277955) (lf 1144050653250650176) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 891787498916200456) (lf 1859683) (lf 1859683)) (node (lf 3506491) (lf 909828291610361904) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3539315) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 954857684640202796) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 1103472078054785036) (lf 13758980291) (lf 13758980291)) (node (lf 2105521) (lf 693635712381304852) (lf 2105521) (lf 2105521))) (node (node (lf 918828891447050372) (lf 1138752) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941189365801) (lf 119860458373196) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728707) (lf 134701315194918) (lf 1728707) (lf 1728707)) (node (lf 2105565) (lf 855766398478565398) (lf 2105565) (lf 2105565))) (node (node (lf 954846693886673028) (lf 1144034160575987723) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103916399648923) (lf 918836583665762362) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321755) (lf 693629114774667272) (lf 6510321755) (lf 6510321755)) (node (lf 3326231) (lf 7305793448880598712356) (lf 3326231) (lf 3326231))) (node (node (lf 1564831) (lf 15033172008) (lf 1564831) (lf 1564831)) (node (lf 97926681079912863791333380) (lf 9150566955237920948296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134604257418382180388) (lf 7231790286609372577804) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3211591) (lf 909831590682116158) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 9371900847131911159852) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551661581) (lf 1103473178103300116) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007267) (lf 792714904183635988) (lf 2007267) (lf 2007267))) (node (node (lf 1302667) (lf 15033524320) (lf 1302667) (lf 1302667)) (node (lf 12550824099) (lf 139652607492186) (lf 12550824099) (lf 12550824099)) (node (lf 1098995421161226388) (lf 134703463465030) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140203773386943) (lf 747682206444732442) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12282224791) (lf 102264782405656) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244511) (lf 9150539925943575281722) (lf 35738356244511) (lf 35738356244511)) (node (lf 1008927827197329612) (lf 747672310840082440) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3309861) (lf 792724799788285990) (lf 3309861) (lf 3309861))) (node (node (lf 1335331) (lf 1144016568389681192) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 9150593979034708475980) (lf 125908377182341) (lf 125908377182341)) (node (lf 15503777959) (lf 693631314334793740) (lf 15503777959) (lf 15503777959)) (node (lf 3244369) (lf 130854232637520) (lf 3244369) (lf 3244369)))) (node (node (node (lf 40133852274697) (lf 918817895927611416) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915460059277) (lf 125356540198966) (lf 103915460059277) (lf 103915460059277)) (node (lf 6376005711) (lf 1103486372377247766) (lf 6376005711) (lf 6376005711)) (node (lf 2007253) (lf 891794095985967124) (lf 2007253) (lf 2007253))) (node (node (lf 5436219409) (lf 900819990092513334) (lf 5436219409) (lf 5436219409)) (node (lf 101717107859607) (lf 8486340043499488362550) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332425) (lf 134705073340504) (lf 53332287332425) (lf 53332287332425)) (node (lf 3252619) (lf 909811793030365210) (lf 3252619) (lf 3252619))) (node (node (lf 10268876937) (lf 9371783742546483036184) (lf 10268876937) (lf 10268876937)) (node (lf 140200551833775) (lf 1144024264971190336) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202833862815) (lf 882806691161735176) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326251) (lf 891803991590617126) (lf 3326251) (lf 3326251))) (node (node (lf 55528357437477) (lf 1144030862041055272) (lf 55528357437477) (lf 55528357437477)) (node (lf 113812943986883) (lf 8486529214475047567450) (lf 113812943986883) (lf 113812943986883)) (node (lf 16040878283) (lf 855785093665898508) (lf 16040878283) (lf 16040878283)) (node (lf 3539291) (lf 107758045757508) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 819749694476828716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 110514274869385) (lf 134702523547656) (lf 110514274869385) (lf 110514274869385)) (node (lf 2089199) (lf 7010438369321756573716) (lf 2089199) (lf 2089199))) (node (node (lf 1269899) (lf 900814488306286603) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 15435874368) (lf 7449600047) (lf 7449600047)) (node (lf 12396644407632502259728) (lf 134701180911652) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1693419988264583256) (lf 7453250300183650320406) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7748434236364146507923) (lf 981896878281670732) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644513944) (lf 8412697182392592056374) (lf 16644513944) (lf 16644513944)) (node (lf 122610379350171) (lf 6272568599774962565128) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211535) (lf 7453277329477995986980) (lf 3211535) (lf 3211535))) (node (node (lf 156136825372684) (lf 837764092583575592) (lf 156136825372684) (lf 156136825372684)) (node (lf 13624729795) (lf 8412634141893413404744) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 8781559980984648679432) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 882802289357127728) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 2483101701) (lf 2483101701)) (node (lf 10994520702000933650442) (lf 8043681230626878980140) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698504387) (lf 747674512212148236) (lf 14698504387) (lf 14698504387)) (node (lf 1007735) (lf 7453223277486374420500) (lf 1007735) (lf 1007735))) (node (node (lf 385041) (lf 13691314252) (lf 385041) (lf 385041)) (node (lf 91880723694654925561987088) (lf 136353133035596) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1744981) (lf 134702523875376) (lf 1744981) (lf 1744981)) (node (lf 1810621) (lf 891795194960723990) (lf 1810621) (lf 1810621))) (node (node (lf 30238650343447) (lf 10200875032) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015911211163) (lf 1026922976333267002) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321749) (lf 828752500516749320) (lf 6510321749) (lf 6510321749)) (node (lf 3522841) (lf 7453376408669798318116) (lf 3522841) (lf 3522841))) (node (node (lf 14966579355) (lf 17046683688) (lf 14966579355) (lf 14966579355)) (node (lf 125907571876035) (lf 9371954905720602493000) (lf 125907571876035) (lf 125907571876035)) (node (lf 1099004218327990436) (lf 666609716570521612) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342663) (lf 891820490707484740) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416805) (lf 9371954890327439704108) (lf 59926672416805) (lf 59926672416805)) (node (lf 121509793849541) (lf 1103490770289606676) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023635) (lf 909828289731313684) (lf 2023635) (lf 2023635))) (node (node (lf 1433735) (lf 15435874311) (lf 1433735) (lf 1433735)) (node (lf 34638307581975) (lf 139653010145376) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967005335) (lf 134705074077790) (lf 14967005335) (lf 14967005335)) (node (lf 1153061708313116862) (lf 792718202718519322) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 48929945346069) (lf 116558433779736) (lf 48929945346069) (lf 48929945346069)) (node (lf 69823350956079) (lf 9371954898024021098554) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332690034719) (lf 7453250292487068925960) (lf 53332690034719) (lf 53332690034719)) (node (lf 3260711) (lf 909828290939273254) (lf 3260711) (lf 3260711))) (node (node (lf 11208532131) (lf 918844280247222312) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 9371972922318135263308) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870067985174806694) (lf 738667310071709708) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424597) (lf 882809986475393086) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79791760533807327459983364) (lf 1035911486239457304) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915460010125) (lf 12482773050) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731147) (lf 134700241453078) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 999880487445659668) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187977) (lf 102263910039610) (lf 1187977) (lf 1187977)) (node (lf 105015642841239) (lf 918834384642506806) (lf 105015642841239) (lf 105015642841239)) (node (lf 48933972287513) (lf 828739306377019400) (lf 48933972287513) (lf 48933972287513)) (node (lf 3449251) (lf 999883785980543002) (lf 3449251) (lf 3449251))) (node (node (lf 828746454143238280) (lf 8265042148516679974936) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1144019321196298398) (lf 1117004865827602496) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 17114587343) (lf 101164197281800) (lf 17114587343) (lf 17114587343)) (node (lf 3178801) (lf 91265371340838) (lf 3178801) (lf 3178801))) (node (node (lf 125905692565637) (lf 1144037459110920232) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503777987) (lf 9150612004428334268512) (lf 15503777987) (lf 15503777987)) (node (lf 15973761226) (lf 101164465651724) (lf 15973761226) (lf 15973761226)) (node (lf 3342687) (lf 122052099637328) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 11543248940) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 9371981942711529554020) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693645) (lf 7453367388276404027404) (lf 7315693645) (lf 7315693645))) (node (node (lf 684626317392527492) (lf 100064618266664) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 846773498580074636) (lf 123157785346106) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966972619) (lf 1103492969715548186) (lf 14966972619) (lf 14966972619)) (node (lf 2040055) (lf 693636811892932630) (lf 2040055) (lf 2040055))) (node (node (lf 1812111379) (lf 116557292929088) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 1116992771199598646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426767385) (lf 630578720528236552) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211529) (lf 747687704002871332) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897410068490) (lf 8265060162915189489688) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 21475369022) (lf 1144034160575987776) (lf 21475369022) (lf 21475369022)) (node (lf 12986944728738600517712) (lf 855758701897170952) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408183) (lf 7453340383171314171946) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597575) (lf 3244399) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 9150404810258172526636) (lf 22542605918217) (lf 22542605918217)) (node (lf 99739700883462732043010058) (lf 134699301863432) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114718383) (lf 6125012668180596998164) (lf 17114718383) (lf 17114718383))) (node (node (lf 81000834017446539126980612) (lf 12214919222) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 119860189937736) (lf 11745452199) (lf 11745452199)) (node (lf 6107586627) (lf 101166210785318) (lf 6107586627) (lf 6107586627)) (node (lf 1040507) (lf 7453277321781414592534) (lf 1040507) (lf 1040507))) (node (node (lf 5704425477) (lf 1008922874092453972) (lf 5704425477) (lf 5704425477)) (node (lf 11585104751532957909018) (lf 9371954895824997842998) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610245001371) (lf 675614716265152520) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178773) (lf 909828290805055524) (lf 3178773) (lf 3178773))) (node (node (lf 4228112411) (lf 12214255656) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 8412670170690432434248) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859779) (lf 5682263784414951669772) (lf 1859779) (lf 1859779)) (node (lf 3522881) (lf 909823887121399856) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 12550774955) (lf 9371846803936382615596) (lf 12550774955) (lf 12550774955)) (node (lf 44535388921869) (lf 1103490769752735756) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007699) (lf 7453232284685629177876) (lf 1007699) (lf 1007699))) (node (node (lf 647215) (lf 14228217940) (lf 647215) (lf 647215)) (node (lf 97318457409680) (lf 126458065109076) (lf 97318457409680) (lf 97318457409680)) (node (lf 102762974726248130400632852) (lf 134701986218032) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 14093884496544902529118) (lf 82469278318614) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10256632915856606773254) (lf 94568200896536) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 846779546229620890) (lf 8412616119798322495546) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 761933) (lf 738665111585325064) (lf 761933) (lf 761933)) (node (lf 3375389) (lf 90165859713060) (lf 3375389) (lf 3375389))) (node (node (lf 15100747921) (lf 1116992771199516712) (lf 15100747921) (lf 15100747921)) (node (lf 125907840344261) (lf 8412670172889455689804) (lf 125907840344261) (lf 125907840344261)) (node (lf 13208400238163494748198) (lf 7231799293808627335180) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3244363) (lf 108863999836230) (lf 3244363) (lf 3244363)))) (node (node (node (lf 319495) (lf 9060024331) (lf 319495) (lf 319495)) (node (lf 11068532857727317475340) (lf 102266795671606) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 112713499443340) (lf 1103512760522489876) (lf 112713499443340) (lf 112713499443340)) (node (lf 1108019663920054450) (lf 855765298430066708) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7600842271574581133446) (lf 16643981323) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503480342) (lf 139653412798566) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16577519767) (lf 134703328460868) (lf 16577519767) (lf 16577519767)) (node (lf 2105593) (lf 7453340374375221149722) (lf 2105593) (lf 2105593))) (node (node (lf 1261056275853246472) (lf 136349643374616) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 96111964126363120197550110) (lf 918844280247222336) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321435) (lf 7010555456314998652936) (lf 15101321435) (lf 15101321435)) (node (lf 3457321) (lf 7453340380972290916390) (lf 3457321) (lf 3457321))) (node (node (lf 12013854883) (lf 981896874993221672) (lf 12013854883) (lf 12013854883)) (node (lf 56629748359235) (lf 8412724220483030745172) (lf 56629748359235) (lf 56629748359235)) (node (lf 1892553) (lf 7453250294686092181516) (lf 1892553) (lf 1892553)) (node (lf 3227993) (lf 909831584239665214) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 548875) (lf 3424613) (lf 548875) (lf 548875)) (node (lf 56628540203047) (lf 119858310889516) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964745) (lf 1103458883646619656) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 909804095912099852) (lf 1957999) (lf 1957999))) (node (node (lf 900803498022609030) (lf 125353386082344) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 4228259887) (lf 139650460008506) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 1103475378200330276) (lf 16040845519) (lf 16040845519)) (node (lf 17114783927) (lf 7305649325995941199894) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013707411) (lf 954873077803057163) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 8486403093894271664182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 6124985639985762959368) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 7305676355290286866468) (lf 3326217) (lf 3326217))) (node (node (lf 837756402512576650) (lf 8412670144302153367576) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4765294659) (lf 1144039658134208576) (lf 4765294659) (lf 4765294659)) (node (lf 15101321437) (lf 882780299661443080) (lf 15101321437) (lf 15101321437)) (node (lf 3359035) (lf 909820589123387434) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3342703) (lf 1335443) (lf 1335443)) (node (lf 1333088032240467976) (lf 9150422824656682041388) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 120410416455883) (lf 1103463281961631756) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114718415) (lf 7231817312605183361044) (lf 17114718415) (lf 17114718415))) (node (node (lf 774698310208405636) (lf 12483387450) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040452263) (lf 136352864600136) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 1103490771497566246) (lf 14295916739) (lf 14295916739)) (node (lf 893021) (lf 909828289865531414) (lf 893021) (lf 893021))) (node (node (lf 83572884127876) (lf 1144030862041055243) (lf 83572884127876) (lf 83572884127876)) (node (lf 105016045559979) (lf 9371981917422762115126) (lf 105016045559979) (lf 105016045559979)) (node (lf 999920078253801626) (lf 7010456377123196321800) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227927) (lf 7305766427282834440228) (lf 3227927) (lf 3227927))) (node (node (lf 6375858207) (lf 13690830888) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 8265123239698251857992) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134604257418382426148) (lf 6493920523659648335884) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3227973) (lf 96762929479728) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 8265096202707324796972) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 1103512759985618956) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 765693306419363860) (lf 679987) (lf 679987))) (node (node (lf 1302673) (lf 15033171975) (lf 1302673) (lf 1302673)) (node (lf 12550856883) (lf 125358956118106) (lf 12550856883) (lf 12550856883)) (node (lf 121510330671253) (lf 134702926594110) (lf 121510330671253) (lf 121510330671253)) (node (lf 141304358887615) (lf 828753601236353050) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10671562903) (lf 8412490000317058220056) (lf 10671562903) (lf 10671562903)) (node (lf 1564735) (lf 8043699252721969889338) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 7305658325498614562824) (lf 15101305045) (lf 15101305045)) (node (lf 3522845) (lf 828759099599880230) (lf 3522845) (lf 3522845))) (node (node (lf 15033680016) (lf 954865381221548072) (lf 15033680016) (lf 15033680016)) (node (lf 125908377247941) (lf 9150566957436944203852) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 6051225687487578062860) (lf 16040911015) (lf 16040911015)) (node (lf 3539277) (lf 999910180299456586) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1368199) (lf 10201653272) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 116560447045686) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 1103475377260806166) (lf 1695823) (lf 1695823)) (node (lf 958549) (lf 882786896731209748) (lf 958549) (lf 958549))) (node (node (lf 5435957261) (lf 17046683659) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091751) (lf 7822257256844736544822) (lf 105015777091751) (lf 105015777091751)) (node (lf 135254024700054) (lf 134703731114058) (lf 135254024700054) (lf 135254024700054)) (node (lf 3187075) (lf 882790195266093082) (lf 3187075) (lf 3187075))) (node (node (lf 10268893321) (lf 9371765728147973521432) (lf 10268893321) (lf 10268893321)) (node (lf 140200551866551) (lf 1026930672914726976) (lf 140200551866551) (lf 140200551866551)) (node (lf 17114603743) (lf 792708306576998408) (lf 17114603743) (lf 17114603743)) (node (lf 3244331) (lf 882796791798988838) (lf 3244331) (lf 3244331))) (node (node (lf 8338730055520019054755) (lf 1144026463994478632) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 9371981933915436531796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16711983305) (lf 7453277316283856453644) (lf 16711983305) (lf 16711983305)) (node (lf 3391835) (lf 1071961172301512766) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359079) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 136350985551916) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852041) (lf 1103472077786349576) (lf 48933703852041) (lf 48933703852041)) (node (lf 1648386740299874350) (lf 1071933684510818316) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 352267) (lf 11543085063) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 14630469696) (lf 7449468971) (lf 7449468971)) (node (lf 101553310987325458780586000) (lf 1103489671851704356) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2039929) (lf 747680007421476886) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 1144024265575612488) (lf 14161207443) (lf 14161207443)) (node (lf 136351858475160) (lf 9150503894947532996662) (lf 136351858475160) (lf 136351858475160)) (node (lf 104576584825608357357895706) (lf 7453151213295266594824) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293453) (lf 828759099465662500) (lf 3293453) (lf 3293453))) (node (node (lf 8043618172539877081226) (lf 8412724187497681911832) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13624713411) (lf 7822338331533634011208) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 909801896888844296) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 101166881636400) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 1144008871808335916) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698520779) (lf 738667312957390860) (lf 14698520779) (lf 14698520779)) (node (lf 17181819056) (lf 6493992585651732906004) (lf 17181819056) (lf 17181819056))) (node (node (lf 139275) (lf 13422362631) (lf 139275) (lf 139275)) (node (lf 35737416622121) (lf 123158993305676) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728659) (lf 1103503965637296166) (lf 1728659) (lf 1728659)) (node (lf 2105533) (lf 8191210135125922136086) (lf 2105533) (lf 2105533))) (node (node (lf 116558232961156) (lf 1026943867054456843) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399583387) (lf 954865381221597242) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241869909) (lf 693629115311538184) (lf 6241869909) (lf 6241869909)) (node (lf 3408153) (lf 7453367401470543560740) (lf 3408153) (lf 3408153))) (node (node (lf 1826975) (lf 15301640232) (lf 1826975) (lf 1826975)) (node (lf 97926681115943860034904068) (lf 8412724213885960978504) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15369789637) (lf 7305577262904345001996) (lf 15369789637) (lf 15369789637)) (node (lf 3227975) (lf 104465953325118) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074117765) (lf 3539325) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 9150566939844758159404) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 1103478675661520916) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2007251) (lf 855785094202769428) (lf 2007251) (lf 2007251))) (node (node (lf 1433739) (lf 15301927012) (lf 1433739) (lf 1433739)) (node (lf 12550824083) (lf 125359358771296) (lf 12550824083) (lf 12550824083)) (node (lf 9003002017000365523092) (lf 134703731900490) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153061708850118878) (lf 7453250302382673575962) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 6715326495144419672198) (lf 10201071640) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823350956091) (lf 9371900854828492554298) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826911) (lf 6494019600652427411464) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 855785095410728998) (lf 3162407) (lf 3162407))) (node (node (lf 2617548835) (lf 116553870213160) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167502018) (lf 9371954907919625748556) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 127008828350631) (lf 6272631652368769122316) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342673) (lf 130854232637528) (lf 3342673) (lf 3342673)))) (node (node (node (lf 40134926016521) (lf 954846692946640920) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915728511141) (lf 126456051843126) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449747535) (lf 1103489670912180246) (lf 7449747535) (lf 7449747535)) (node (lf 2023543) (lf 909808493958610964) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 918834384642424843) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669479) (lf 9150422830154240180278) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769429) (lf 5460866824533992112136) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260675) (lf 8191264180520473935898) (lf 3260675) (lf 3260675))) (node (node (lf 12416393365) (lf 1143997876692058136) (lf 12416393365) (lf 12416393365)) (node (lf 140200551833759) (lf 954875276826345536) (lf 140200551833759) (lf 140200551833759)) (node (lf 14967070927) (lf 891813890416492552) (lf 14967070927) (lf 14967070927)) (node (lf 3391789) (lf 909818389563260966) (lf 3391789) (lf 3391789))) (node (node (lf 10773096719422698307588) (lf 1026940568519524392) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13490512067) (lf 9150612001129799385178) (lf 13490512067) (lf 13490512067)) (node (lf 16040878251) (lf 882806691430170636) (lf 16040878251) (lf 16040878251)) (node (lf 3244383) (lf 108857557385286) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1335429) (lf 3539303) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 7822239236948668891180) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490512009) (lf 1103486371437723656) (lf 13490512009) (lf 13490512009)) (node (lf 1958095) (lf 7453160227091591118868) (lf 1958095) (lf 1958095))) (node (node (lf 1400971) (lf 954857684640038923) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 16643981376) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632368042000) (lf 134701180977188) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 206716307144792) (lf 765694405394120726) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1220629) (lf 1026932871938015243) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 9150566945342316298294) (lf 1531963) (lf 1531963)) (node (lf 121510733439179) (lf 6493929528659879837704) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244303) (lf 792723699739787300) (lf 3244303) (lf 3244303))) (node (node (lf 1279072873453092876) (lf 918828887084204072) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 14161600707) (lf 8486421118188385828936) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 74772696924168) (lf 15369789603) (lf 15369789603)) (node (lf 3375425) (lf 882802289893998640) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 102816082665643) (lf 8265042159511796252716) (lf 102816082665643) (lf 102816082665643)) (node (lf 8043708269824413548682) (lf 792710508485935116) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974947) (lf 738671708118220820) (lf 974947) (lf 974947))) (node (node (lf 647185) (lf 13690830859) (lf 647185) (lf 647185)) (node (lf 11215841098488869093392) (lf 139651667968076) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972369429) (lf 1103486374122078256) (lf 48933972369429) (lf 48933972369429)) (node (lf 140753864720572) (lf 891795195497594902) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 84022336846697872777953286) (lf 837753097467265048) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 102816351084699) (lf 1035930175722225722) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321741) (lf 7231862342004387381256) (lf 6510321741) (lf 6510321741)) (node (lf 3195163) (lf 891802891542118436) (lf 3195163) (lf 3195163))) (node (node (lf 12819095703) (lf 837769590141796392) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 9150611991234194735176) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 8191020978444014092300) (lf 1892455) (lf 1892455)) (node (lf 3424585) (lf 909834889216999492) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416781) (lf 9150611975841031946284) (lf 59926672416781) (lf 59926672416781)) (node (lf 112713566560397) (lf 1103492969312894996) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023603) (lf 101165002522644) (lf 2023603) (lf 2023603))) (node (node (lf 1695879) (lf 15436144742) (lf 1695879) (lf 1695879)) (node (lf 11437260579116744491030) (lf 126459138850916) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14161600663) (lf 1103492972131467326) (lf 14161600663) (lf 14161600663)) (node (lf 1148553160883421374) (lf 855785094605422618) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 48929945346057) (lf 119856968712216) (lf 48929945346057) (lf 48929945346057)) (node (lf 69823350956063) (lf 9371972912422530613306) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825498701855) (lf 765686708812726280) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309863) (lf 101166210482214) (lf 3309863) (lf 3309863))) (node (node (lf 11476967587) (lf 981894675969933352) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 9371981929517390020684) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 738667310608580620) (lf 1892581) (lf 1892581)) (node (lf 3473749) (lf 7453376422963449479230) (lf 3473749) (lf 3473749)))) (node (node (node (lf 79791760605864921497911300) (lf 1116976279532273688) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 846773498580123812) (lf 109963645616186) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6375989319) (lf 1103503964563554326) (lf 6375989319) (lf 6375989319)) (node (lf 8523800679) (lf 1071938082557329428) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456905) (lf 918836583665713163) (lf 11879456905) (lf 11879456905)) (node (lf 105015642742935) (lf 954863182198341686) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865689) (lf 7231754255613330292744) (lf 66526426865689) (lf 66526426865689)) (node (lf 3514795) (lf 1071941381092212762) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 8412616101106624823320) (lf 1269787) (lf 1269787)) (node (lf 1144019321196232862) (lf 1144026463994478656) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 17114587295) (lf 7231979435594699227144) (lf 17114587295) (lf 17114587295)) (node (lf 3211569) (lf 7453277332776530870314) (lf 3211569) (lf 3211569))) (node (node (lf 94569074278532) (lf 1117019159478976552) (lf 94569074278532) (lf 94569074278532)) (node (lf 15503843527) (lf 9371972933313251541088) (lf 15503843527) (lf 15503843527)) (node (lf 15973761194) (lf 101164465717260) (lf 15973761194) (lf 15973761194)) (node (lf 3375457) (lf 130849266401360) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p38388 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb74879518b8072029a8c4c17103911c8e06487230ff620b430c5187854218da8c2d1170edd46062388063072646028c1c063230310341f7517ba2f603228bfc8470fa212628bec063081a0fc28bdc71f222e01fa392c725019145e688b87d4a2ef1c6c064517584a20afa104c209042520ce42788330ca11d7e108875f0ff61ccc0a349bf86ae26fa8b9c063044e00f403d436786460d9a3c0d1170f01438e8718704a2e31b1430c50c780c643ec3fd875f0422004400390c6a1f7018c386873321f545be12882c6a2db0e3c23990d7802e032486b86f0a2d71fec3b95169a0ae0c3a3d7c8370f5d40de02d9036a2cf077c1415165821644923dec79d0f7943b687680c8a2c7015c139916183be07fa8afc71d019145768a0838aa1d30774874515b82ee0c728acd1170e29455e084813e846f0c8c11b50b380de42ca8aac2a306fd454e04b82368ecf1d9c89b5151a276210289bc66b226d1d9e3b38840a29f0ae41c5514d86ae0e123b3c8310ece08b28a5c85d0f23213c3c851498fae1e7438c5147836e073a8a2c0fb04f20b1a8a1c09b01f609e48665141907a1e8a89fc69b227b1ac441d884f109944ee41887668d3b19ac25184ff0a6e1a7237fc6ff0fc142ce15090b2a27341942c451378cf21a6a89ac239219f433c3b747ef909e1fba899c55709d9422687b876e8f1f42243c7483d907e20f2898c72301911f6e42787daa217076c88590bca11f0e14847878ea25f0b2c1b18326a25b03e485b485990b6216484b512b81fa05bc0435129891e1602893c0f70df5449603681bf05e2055a891c17b223142ae0bd90aaa24308e488fc0c921ae1db23b5c8470ed5447607b8086a23720dc3ad511981fa072288bc8370e1144460338229222144560328140a1e7019487950f990b61e3a389d0f90e25444e3b690f9a1f20afa824c04f2091444601d807aa21f21243894703a1760afa365c7030d9544363358703212d442e11c91098eb2441e424876ca1e3019c87e50ed8e36211c388475784b60afa37dc09b21d91be63de80c90df61c92377c7570ebe1bbc37c87050f7643c2882c71f019143c6878807ea20720dc3db51018ebe1fec3dd50ff8f060afa87ec1db042543ee03d8005027d43e6424877ea1eb43d406450f7906e1cba87ac721208a04fa879c0c90e3e1bd637a872f028d1e0e37c8782a1e300241f750b7813642da877c8470e5543b602680aea1a7019486950eb82b2021a85cc07b019242e438250e9855a01bc177821a8e8720ac3a150c3a1861d5a873c1a5027d4396156830aa1c71bbc3958140a1c3211c3ab50df80d6021a39fc8490e7d437642387b2a1b7032438f86f50f6e0fb286cc0c90e7e435e424871ca1ab033c16350d382124346064871f219f1bd43978140a19b015c05750cb8216055a864c73110561d72863c13f00f6431639590c3908e1c12394c8490e51430637c875ea17f013404342098ebe032437c87228403080400f8208832702740c950bd83b6084285dc0c90efa42e6423871aa16f015405750b580de0ab4859c1dd04350236035808ca16319e485086c8a15f008401981fea15b1b24381c8590e06212e42586b0a15703f40434197813a065a808c67920210df6245859286f70df4070837aa153038c1bf50a78dc6188c36c478d8cea0f142a984d08e031c043c650a58cea1a92851c1e703d2199a34ec4c70fc21a7437fc6ff1085428642c870310721a6284fc5410b1142760a8830aa13719ec34c50998306066a84bc67920fd1bf641e86fd0f460e1284ac2b307094206358858b21022132849c8050dfe1e941c35091a07200d2847c7030f3d42360ef80570405422e34086caa1131c0c3cf8386a10f0e1c17190858f3e1e1642d8784a1071f6c840c84f100141fe35386caa0fb19ac33e869aa0f7083417050798e961f7641f87dc8fdb1fb442d8746a0ef1a1436c473b8dfe1cea83ac05b040541ce3f988070f2941c642d87eca0df0404163506d8dfa1e24171506b8552093a254c4a309520ecc00b87ab108e1bb2834c54d086e1192833c58720cb20f441f8802a0c71a041ad82e0a0c3007401883d8a0bf07840ef8346a0bb138c26d811ca0b701ac07f8086a0b3043c097501d873a407282bc169021604ba82ac12f005e0812829c757108e1df2828c34b068d413e06780d30b021a34277504da08213ba825c0710d221002824c06b01fa05d4044400180120014000847308160fb40a090478f7241164158730a08701c424285d1880217242e88666a08306dc3468580a07f036406f8034a07b19b42da903b8d62203c41f8850a07307840f1866689d71a442758071090a100281bc177025d40d607e81b302de0722819c48f01cd40c62a88468a05f196c33084eca05b156c2c5502b81fa01ac0bd8086a05305a40858130a04f154423641d3819a036c0e741cd83a6033c0e650258ce21a14352502381c2073a810c06b0842022a80fc4970f66211c3e8501d8142121421f44f189e21974275501b8d620e14426884f0f4140660f2824ea02f19ac34d85af10762036427880c8ef31ac43bc883110a540562a886bea02714d428a50118d361b24807c839201b216c42c500b82360642804c66b0a021a7a803c66b0cfa1a72258c4af096200d2802c6ab05960d44192500383ca0a9c1115001841a08b234cc66b0d31) (ReplayFast.packedGroup 6 0x1c4200415780da055a044c06b0111023e035808e8163026c05840af813602ba059c09b016516f633985bc89b319d426c44d58cea1352268c67509a1135e33a84d6811701ac04546a58ce21a923adc09d2015064604e8190831f02740c74195813a065238ec16d22c91c26037900282833dec23b8f76819305040648ee72196399438481991c011c268ef81711f690d66036804d225503260a0915723c6032476d8def234e3e5415ec06d036605c40ab40c981923b5c6f390cb0243066472640c9a19606cc147806d012e03247188ed31a66374c01d806703b603c4114825504721dbc3b6883710921c243ad877f222242f415e815902420d640ab803123cd032604b90cb03660a3c036832323ee076c11e876f106e03240ab815902e247aa064c28f012e0c8c0ed823d0eda212438e876f106e1d6c38486f300ce069c018810323f203c411480c921fa11bc2df8e71033200ec00b807f07d6100c2008e089ce316fc2378db90072005c03f83eb0806100473851f99a2e066468151f79bc647d60cc8e46a19706cc03681692195478e0a091e31f2a47ce0d991ef82e246da8f1c14123c647ba8f8c5a7006947be8ef91ed82e23e128f1c097051e455c0a091e303b6477c0ac817102d247ac41b876f047a0c8c77051eb8e1235e472e911181e244428f4c6eb0b25479e0ed8067012e1dbc3b6883710921bcc384875b0e3a005c03f90fd01920f9c20185bf08de100477851e58caa180a8f1c14123be47860b88f5ca3bf06cc8db51cd836607228dac06d036605bc0ab51a78216066472951578282447603681b302de469a6edc25504a6376a397cf5d009a01b488e414182821cbc7b38f991dce42ac7c346fb81ee1bea855d0ab1c02455c7988051234340ac7da5157851a02540ed825504721db4424877f01da433e11282bea15701ac02690ab1f691cbe3978edb1ea63dfc7538095034e0c8c08480670532076c16e91e48e5f0a3c397808722ae3b5c74e81a702120b743af8f1100a2433a3afc06703ae08943af5157a2163abc89ac17b0625442e16e81db012e019c14790eb1ba6095411c876f106e1d6c85e82250f331e640288ecca1d70b740d581db012e019c147832323cd021e0358ed31bc6066472380fd009e05d4043472f8dea1cbc871c04d219f40ac7c2472f8e5e42da866c04d01ee01ac87550b7809a1e6603590ab1dc11cbe0ed8097051e0c8c11e876f106e1cbc02680f700d643ac3b991b31d5d1dce0d3806705ba455a37ac6f51da51cae03290ce8deb013407b806b21d63a540848065034e3d2c19180f7051e433c39541418dea05047b38f991dce3e1c6c18eb30ee6057c7f34773821206940ed8095051a019c3b88e6501f242dc12891348ee304240d2873181e2019c871911082831bd48858f531e9635447698e950646069c0848063051e03e4395876f106e1cbc0a0472b812e026c11e823b03b209448668f0486cf47440d380f100c60c8c04b828f22ae1cac398872f108e20ac41b87050ee61dc43cc823b05720d9a3b9c063012e43ec3fd8773234208f2885c6f500ce0a6488591cd05ba3a147538d251d3a02540d3832303b608f43b7876d106e2124384871d236a3b1407880f9036e07240ac81772222387a8dad1b51d81477602a812ea2170a64033910b1a663b6c76b8e8501e208a404b81db035642f4863875b02b620dc718876f225a094411c510b8532019c04a81a722160c8c0ed823d0ede20dc397875b217a473c8ee8ea722ae056418951dd834e019c8f1510b834e0a648ee8f7e8deb477c37a910b1ea63d2c6a88ed31d2a378c14780970646069c084825504761dbc41b872f00c605060a091d182be3de2885c2dd23a23a1237ad1df2216477c04a81a723c23d4c7a58d511d2a378c147832300c6042412a86f5047547860d3809500ce0a648f08f7f1d4e0c8c0ed91e78212479611e86f58dea1dba8f0c29900ce069c04a91e10646076c11e876f106e1cbc3ad90bd23c708a46928109028d478614c81a723bb3a746ae822923b9477e7b38f991dce3e1c6c18e01051a02540ed822901e209548898238a2173b4c6998edb1ba63b5c03382990452024c12a910aa3bb03c48edd0c723b3057c7c751d78b0247562598530a3a7187436ec6e30db9474604a829905ba3a9c6928e9d1b9208a4078832303b60954889823c8f371fec3cd51cf9f2a08a46bc51cd9eba0b7475747c98f3a1f2282dc05120b5469602791a4a39700c41ef51c98be20c528e3c1b70b25471603781b305ea055a8e1c1dd055e470603785cf043946fe0d980e6a37b0fec277472181921c8441587f90ac1447e88f823ca37301ac8dc51bb8b02070427751b980a2022a8dbc0f9039146d607a8475019146ce026902aa363138c18751af8e42032288ec173223946b6028902a8df7094437d51ab836613b28d4c41f011543b687680a6a34f055c00e912aa34b05ac04347b7812e43ca38fc0c90e3e20dc3db917ca2ff4374382471b819245fc38d46f980c6026437c9180a3470e4c21651a1800e01ea8cfc29321791f1642487c4a33b027c14f80e6a337018c064871b108e1c1403f80070411466616280e6a32f032438d871f108e20dc38287b700fa00241f647b38f66211c8cac7d10939464e03782a101cd46462098496a31b069c04a918ca31f0b74863518d8212)) (q (ReplayFast.packedGroup 6 0x461403d50eb8e5608e27bcc28b010e43ac6f1825501da460c6a88f5d1ef205dc8fa4f799bc600e4031809723ee1c7474a8313034a0b6c7bc815f217a1cb4822910f0e1646bc053807d09263dda8c1d03723e91df63be82bea2ef0a2c0ec9113a22608e28b8c6b122cb1e9c1c350eb810e06d487591651c8e3d7416d82f123663a546a8815b01e200ec85e90450e1645a603e8f79082e3dda8b2d1231eb9455e2a881ce87330e6c1cc8666a25f06a440350c580f6431485e50eb810e32c41868d5121d608ac7828f5d0d47015c07c81b5015e02c40e7827d0aa21afc3518314a1d743ac7ae512b88ee1262812c6e1204943ae1868d5101e2021c0da90eb1c8e448e0bb91b6a1d744340b890eb1d29443607c910b836a0722880c6e50d1a15bc36b50eb8076041c0d2815b1f3301ec397c70521de4452186d1b31eb903263a9876e810f0324043830d0e5e3b6c7bf8def1f32076c0cc8e53052a0c8c16d823d0ede446c1089037239e35b40bb82271e3a456c855c68900b6400c8b4503781fa1d7e0ba804f21bd1d5e42688050b0d1cbe043872f0eae08941148f111f0a46b46ae47578192021c3978ed7061a379c3af8f85215640dc07690e10efa0a343ab50ab851a0b6c10881d7206f3c440cc90371c991d7e7c381a705b60c1474e81090ebe357411482db01da0a340d381090ebe476c6ae475d8eba41140a3475f851a46b43af8f108e5f021c146830d01920b6c0ed90ab0e5e374c12a82390ede446c108822504523b3477091ad1a651cbe0ed828d0e5e1dbc88d82110452089481a8d43239e47e481bc10b206d42ae04381db051a0c3406482db060a42ac7738dd31d0a095488582391a661dbc114911b21cd42ae0ed828d0e5e1dbc87b911b042208a487590ab1b0543ae1148225034e43ac37a8d24a1d746b48758e908e5f08f411c832304aa3802186c08701920c3439750fd821643ee0b6812e8e5f0b6c7cc8edb1f2a47cc0d38f7f06460a540ed823d0ede43dc37a8ea6861b0c3404380c90e5e3b5c6ae80f104520a3487d91ed051a08a407891df21f53e3e0b08f8ea1f73e1c0d382db1d3a431c0ac815b1c9a477416990ed8d2a0c3a397c087061a03240ed828d05b61cbc6c1822921ce1d6486091070e1a08e4128912d1cca44440b08fe68e5f0b6c39781b321da47bc8e750ed81f2076c14690e70eb2441c11e8239064609441298ecd217f015c057472f83b60a3439782291a66349419181a7021242c611e908b8ede1dfe87b81468e5f076c14690e70eb24304883823d04720c8c1288d331d0a44b407881ab21f6056c718430d809a0324815906b060b0c1432f830c86cf44041f7408781920b6c7698f671e963d4c1918295034e0d9c6f191f704aa03b411d876f220e43dc3bf8f5d010e354437a8e95021640dc782822b057d1bd6084814686cf3d9c7a58f5301920b6c37a8d511da60d9c74a91e11da60d9c8ef8e948deb3d9c7a9872f0de9415624191708d97024c876420980ce0822254c6a70d95129e25384a88ba301c42e846f988f21be2377c0690ddd13ae27584eca0870e748214237812e08da809c0f32321404604c91a290b70a648c648578d4e443242ac6a72021214e02d905490a301c48d4484f81fe42fa424c4732305211e049918a907f1aac897483780b607fa41ac6a7216120c6353908a80ff018c03f407b80c601ea040c063010101f6031807c8107018c04145178d52145a289c6a90a2516c633685b08b6719b42d9421180ce0842053c093014d08e604b8238830f02540c343ef80d20fba214c09908510fb603483ec87e701a41f943f180d20fc210ac0670429084e0338212828f01940a3414380ca050a0a2c065028904fe032813e884f0264213442b813210aa265c66f0995132633784c8898f19bc263423d812e08f2216c09908591a6e335869a8d8f1a9c36343258d560c9228cc6a90a3114563548514905f1aa4809432b8d560caa194c6ab06510c9e35583268d3f19ac34f44c58cde1312364c6a70d911b3635386cc8477025c11d45b58cda16d22d6c66d0b5916be33685ae905b01b48d2482582e2471240dc83f10351efe41f87be8f1320fc3c44765907e1d9239cc83f0e71203e41f880e903b213c41a47cb909e1f2a3bbc84f0eed1d2642787488de720dc37947e7906e1f9a3a9c8370ea5201e42391768ddb211c37647c3908e20923d4c8470f851e9e3d487a68f2f1ea43cb477b8f521dea3b4c7a90ed11d3e3d4874e8e7b1ea439e4805900e20123f9c8070fe51f8640387e08e9b201c3a64817906220723e6c8310f991f0641887c0902320c440847fd90b6205a3cec79d105d1fee3ce87fc8fd71e743f547d78f3a1f5a3d8c79d0f6118363fd860c90571fec41647558ff61d523fcc82b0ff11fa641587e88de3212437847ad90921eb23a8c8490ea11ac642b86b0909b21543584835909a1ac2411c8530d61208642886b08ca320d4328460d9046183237bc8210c19005e37b80168de71bcc00b46f18de2005a376c6ed002d439e033919ea17b042403290e6a14b03dc02690dea0d701ac8955059836a448a80cc6872149402e04f906aa007016c82c4e7180be408221fc0a1087d02d604d80b4843701bc10d422380de088a10fc06f043d0876037821c844301bc110424f813e093a3b6c09f2031134e33a84d28803) (q (ReplayFast.packedGroup 6 0x6cc7b3c16903913c167828e65009e4682782c29303b60c8c11e876f21ee1dcc81a90371c3d1bee39586fb0471213e0358179109d378e6f181410526076c04b80671e0a360c6818323034e026c11e876f220e43dc8af877308de34947a5c06d237d3c160a0829303b63c147008323047a1dbc87b8773206a3722782c29303b6449c026825104721dbc87b903520563ed43b98eae9da7069c0d28eb29c8f43dc3b94de3810e0a943004141810e3b4c7828de3028206647238101036a07240bb8f5c82833b4c7a5830d1aa23c146f180eb0072021c8b481011ece069c191829501d6018c04a87050ed6201c11d8251058e0a940a04f05861a354404391431e0a3d747a581d901f63b4c7bb80f31f2a3d9c15191b7058e3a543198251034a04247bd829721d53e568a18f0503b20a54191823d0ede445c8a18f05007a45a27bfc1c306f13c762a986be861b3b4c1868f1c9ea70e0416783469e3b40dc8fb473183861cc2064c1d9047203240fc4edb8b42180a753c4ab0f19394e1c783ec85e7187c0734087810e0bcc7ca4def80be0f626b6c5bf08010bce04382f31f091dc61cc83dc8e630ac481946a38b36180a179c0870d463b82043c0870e621dc47a98edb1bde41646b680eb00720664729871d1d4e06941798f7f02be3ea2179c177198a089c78e805b05e53e8638e8db89f1f154c26947718ee21cc40438f8f1dae374c0ed825501da4164699822922253e3e3b88731010e1a8c6f390591aba3e848ec8e9d0e3a3e3c7264fa1a0b2357411480ed1f423a74178817106253e8601c807b1ef31c1487791e08ee33b4c7bc8f4a8e63021c8d987311ea61dc46b64f99806608127bfc1091f31367612890ea8ee33b6c04a8f7f236e448c7538e53034a056c01d8770802f445482280168ee303e4149806701363e9c079877100fa1c144038d9d08e601c47d047719f4e105c7d44731a366021c3b88f4b1aba1cc48918e4c8e5f1cbc8b95123836a448a398ced7020e46dc74e81a502b61cc28dbc0f922db06d48c4477181f21dc27d6c03307b53eae40387250e0a1ef47d647719f5646cc8b687712415469620b80828ee305647d591b30ee234cc8ee81771d9a47b402b91e6a2db08a43518d329f5b01fc00483ec9f573de47694d9d88ea36740e18faa9b3b11bc23b80e705623eb2328c7970ca1366e237847508e611dc6cd8d911b3a070c03891a49bb705e486f4d43a3de0de2351cf79010e1dc4351822903b60a2c6ed9037239e350c0bb871d062608e469282db221b1dbc835c1a502121dfa6edcddb1f8b37ec738c1991cb9376e82c91f89a8709546ed91ad1a051a8e0da80f91a8647ec3514d4381f208940ed80670516025c8e78f27009a40dc835808b1ce23974757841f1f963efc08381a51f8a03d4024916c8d4703e40da82291a861a8c708c1770391350e0da80f5236e05ec6cb46a3845244340bd81711a2e34940838d97034a08941148d43238a30940da80670516025c7088d9d05621a8c16d82e9217a0d1c822837f235e1b5423a8d9a9c23019c145809708ee4342429c54722e11dc68f588531ef2021c3b880d101e2076c9078e11242637ea708ce1101e2076c38e921323f938460ed92151b720584708521581e2484e12a9112a42301ec01c8dfaa41f06d4078828b241a1c1403d80830072383c20b8e10a41b076c870876b2307084411e82db23211dc68f5885301e23de40ed828b010e1dc4885815902ee37ec12a8039230547f66e4815f1c211dc68f588531ef2482c0ac91fd02b205c48f682551b721dc46e451ed83b60a2c11c876f222e47b2905d10b010d47f60ed828b1bf6397412a9111230a08e28f5c8531ef2021c8fe91ea840f40e41035209a22e01fa903c15f1cf148162469203872a10028f5c0f103b60a2c886920323d644b412882390ede445c04191ff9f9a105c7e551eba21a480c8f5805701f247fa895c0f1082e44aa8ffc1db051639748ff9110a40747ac02b817701f2076c14591ed23ff1c143b591e7047147b60789111010639e420b8e76a3d7477479391dd02ee05c471e87711d214776078828b04a6462a429cf7910a647fc0ac91dd01da340c6fd81db051646b46ed82390ede446c8f651dd82b2076c14591dd1a0609548f551dd82b203f48ee920180a2437a8ffc853010e47f607c81b523f705640e451f586f60de434691ef85621b5a8f6c21105b60c4a8f5c2390ede446c10882db062635e28f1c38f07dd214e8f18852a3cf094405751e3a3c603d46cb51e3810e03d482c8fcaa3471a3436b48539ef2021c42981db0516468c681825504721dbc87b911b04220b6c8fc90cb1a4a47860d291df821244528d1d03723ba46b48ef816f1bf609540ed828b2345477e07e910aa3bb076c6ed9112a34708e43b790f72345214e0438853036a03e40e4817502ee35e285fc1ff03c6180a429cf7910a642fa367c2b10d9e0dfa8e2c05701f209f405750bf81f247141288253217e350a8edc6d505620e028e2c1db22270a2c88948538df6214a2d9d03b0b6546a60178206a34f439c86490bca34b0ac407348539ef2076c14582390ede43dc8d9804d1cba041c83588531d5d468e72e8eaf233f041c429c1a522291a862dd83dc85e7214c801812f0b72044433382f30d420c628c8c31f06f146361ca83dca317076401e91838472) (ReplayFast.packedGroup 6 0x43dc3b98ec11c0e3f2a0c0c121030234cc85b83e59ba603bc7794181824203a40a0808703020f9437d90371ef635e23ccc4ab09a11bee1f286fb1af203a424946fb81d220b405e80bb109e076c75781090df50f961f291f920b206d40748fa91bf50f9605d80bd01d20f9468b8d79020e0a8c0ed91b71a4a367416343e581d206d402681cf01621544810846486c340dc6bc41818282048405e80e91e0a0d840c08dfb06b235e20c0c1db03020f921b0c1db1c0e0f948d98e0106c237221f2c1db1b0634941b0c3230ee6422411e41819bf6449c12882390ede3ed47238eae82430504043818107ca04847c2879905460d841138f11228a379c0cc8ed686c30d843ccce4d0202124e0da8e1086c33b5c1b08ed7092646dc74e4493807601ec38290ef233d04860c08f8503023b5c0a083e5010e124c1138f112286379c090879902ee456c80183130d120c3a090cf112286379c0908ed689273b5c7c381a70532463c74e84931bce1e660cc8e4d02da04048e644939f0e0a6476b81a7231e124c74e471783ae45cc8618210892703ec70343e9833240dc72643e58302021c6ae8f851dae376c72691b306c306646f341818282021c0ed82930f320604151836107ca374c01c8101058e09441f48239230a01f21f2c36105460f9411391451d990f961b082a305264514766917307ca1c140d1920c87cb0a8c149809700ce45cc3828807241a43ac0e18ef686c30a8c1b081a303521c5c11383e519ae3c9c7e78101058e09dc31a86bf0b1e073a1f2c361034a1c5c11383e50546040416382511c0e076c14982390ede445c70443e589260f9238bce130e2e0d840d182a305262502709c71706c2384c1f24e31a2863d0a709c1a305460a4c8b9920d0e091c5e1b081a503460a8c149920d0e0a45cc03d80390076124c7d08dc889270a8c8a291b71d210d8614981db00ce0d8424981010e2d35b620d84008e2f0a8c04b8e710c663f2c23b8fd0892704041518097058e094411c876f220e45ac88b915f0e2e35b401c884700fa124c0cc81b5039205dc73b4d6d8c66383c23b8e129283483438292108de301b40df80e686c30a8c14981b50de21c14906822706c11bc6151917306c10f968a18f2686c303ec14981db012e019c8a282c704a218cc11c8f4320663d120c0c79902820a4c0ed808703023b9c79883e503563a1408086f10e0a1dac11e823906aa0d841b282511dc218d40b882c712da25dc15282f90db11bc66e9803907d201f21f2c7990302021c0a08f3107c90fa677984171de90f9677383e91dc2089c7668dd300720a4c04b80671d660f9403e8705100e18cc77984771df10f9677081011ba600e47188ed308060a4c0ed809700ce0b74082813f0e5a1ccc82286f1218246bc1c683e5042a11bc6b68ef087d3374c01c829303b60fa48c7807b047a3a1438290e121ce0d44770817112813cc67738f3d1e6e3ddc38291731e613dde14981db21c21dac873836104793cf67738f370526463c7428293012e019c8a18ecd22e61c144038ef308e611d477884e31ded3cde1138f31a2863b32769ce071d09399634686e50ade1b6a0c0c08702020602397c41700fa0fae38787d7093906063cc81410302089c04383eb0e5e3cc47da8e0103323994759c17722b642ac189472f82820a4c0ed8323047a1dbc87b8773222e021c3cc8181044e0fac3978f771c13372401c807d1d86105c760472f8e5e3f14703c1b323111cbe6e481991c3d0fae769829303b60c8c11e876f21ee1dcc39783ea9bc707040ab4d9b8c6a1afa397c1b32286462479343eba2863a420c0c79902820a4c0ed808707d6069c3978e0100720602397c1a70526076c6cd912d1cca00ec0c0c07b0e0a1dac0c0823c87d7021c0a087990e5e0a4c0ed83eb07d208f41918e01007201ec38290e121ce0b6c0cc90cb1cc90fa6149809700ce1dbc88391172236457c03d808321e211bc01f803908060fa42df8e07240638221f5c08702821e643978de30526366c1f546eda10a0e121f5c09b00da0a4c0ed809700ce06cc8968e65020e00ec03d870521c2201c37690f108de0fac0738fdf054a3fac27184831fd1378e14981db012e019c191823d0ede441c8a191172236457c8b9807b010643c4237803f08060fa42df8f3724063cf2397c29303b61cbc7598323047a1dbc88b917300f63a4401c8de29da7450c798472f85263b4c86382dd1f6a04243978f3105b6450c70081991cca44860bb83129bc7450c6e44d9b84a209e48c58f308f33050404387991b36378c69951138c5e1b5a875c4751de5376e07f8dda9bc741647704d9b8202378c6cd8d2522da35e2819d10708ee457a6cdcd791b363dee0da8e1123f1366e0d282a30526076c04b80671b3639c67bd915e9b37026c6cd8d969bc7378c82c90371ce13ea60cc81c902ea39727d3c61d0c01376e0278dda9bc7378c1ac8dfb02de40ac00e91249f2b0a4c0ed809700ce4414898911b22d6460a6f1c1b505464164757829303b6019c0d28de31bf53dee163910704a208e26f1c06b012e026c89380e704a211bc8904799810e04040a08de31dce34cc85b8dd30f3240d4742479985ba06ac3cc90371c611e6614981db020a04fc39691070472095c3cc4de38282378c782c0a30526076c0cc8f051b0647e4191823d0ede43dc3b98d251eef)))) (q (q (ReplayFast.packedGroup 6 0x1b9c91448fb904620442d648f3915e48e491d924311f60d5c479524386a20d8c4865241803600ac102523f85c648cc34d523d8d56207291cc0d701aa48e41c1923b8142027c7d35239a19600a415e809b013a489291bce69033238123c3c7910f0d48d606a80cb039d41b6836885ea4671c0442252318ab61452917c0a1013a4752916c03900fa4564423522b8cfa0b2c1a89086a4531a1c35250b1a1621312913c61d0c6d489676f8df50332395a911ce611dc606646ff5221854e079410e521f8542485290ec48b0ba1486e0f581ed0ccd48663f788010b11485e04b828b226148560ee821c9adb0e546b652138b820fc2908c22703ae07da907c0f101e63c7a906c15f0289158e2c28562a41706ec19e818ea40f19fc3645201820247fe0da80e6a3fb04048fcc1b701cd3f0e7e184131fa547de14f826b23e7077c12751f181fa480242cc85910710e8625a84e10742199a8ecc06d23b147be22384431b6947ae18d8687036a47aa707ce0f07d947b66de815f1b4947ae0e886e923bb0c4c35251d980e213c2173c0f91b750b7e16f864305cd47462888426a39f016c09a471380861c4a8e6c2a306f146fe15182c6a36f201442651b5803e007416c51b3813e0aa407351a7820a04246d34ea981e63aa28d0c7a1070d434603290d0a333017c2dd8204a317017c01a51898dca1b5a8c2c56f06f5460e2d186930ccd45de14581d904a608e2389c44704b61c4c053516d81ca034c10e801f01150f8624283e0a2d306ec19e82a906f1451619e900aa01f0d8c803900f20fd44f680686c6a25b08347ab51238b2e16ba88fc7fd1015442e4028862a1ff153c35f50eb8a9e134209cc10d031d04ce09c801d0265438e154838087c30e7420043d787ae00841f050cd8dce1afa85bc05908be0e5c1ec50b18fc22132855c55b0a6a1622845c54b095a134a844c7db101a16b432584c4a0b3150c1d88458a06712b426b502186ae0ca27efc54d0cf2166c21b852b1fbe17f2801c3cf09ad3fe60a88feb8d2a13ca7f4c69506113f9625584d49fbf183c7e8c5570d8d3f3e25584d29f8b0f3c2de4fa9886e1bea7d0c69502a20c227c6c24720a13e1e2cd85fc9f0b0d3c1a14f7b8a9a10dc2954f778e9a21327a2c69502a213b27a1d0650d313cf62ad85169e6f19e434c4f3185520dfa793c83b0d313c4640088030fb620f426386410d313c162cf859d00693be6256852a9def12cc2964ef385864662778c34b0d7d3abe29b8eae9ddb45041c34ee78d1a1b6a770c34f070d3b5e87c87469da7091c2ff4ecd848e0d02762c61d0db13b0e89e86989d6f150404a809303393ace3f8883d0d313abe25185189d3b019c3dd91032182441400682129d2b026c07c80e69d2300740ff4e898a9a14c2742c05901613a0e02d82049ce33a0c0d28e709d073a1474181ad1dd93a160d581a7035e3a22738c1a9034e3ada6f8c0f301d603c46f84e4d87de45fc03f4e478ce60812718c5a10bf9387e01f840907de383e8bf807c9c0f01340584de7822646d26edc0230321360e2bb8d79896614aa6aec1b90226063a292c5250eb534ce07f8d2580a64082427c16d02ad1dce0d582dd027d1cae2dd83df0a96134a37dc4b30a92159c2954493821a0fa60d8818e86c303bc022844f014d09e687f8732810f094c8bb4081810e020413c8f8502020d847038e9c86c30d848ec8d5c87cb040470343619dae3e148d983e91bcd09e6040877304f203cc0758e0f1f9647cc760815f1ff109e61f2827906c10f9613c8ee104f202044278d7884f31dcc13c8d3323660f9213cc77301d2381c37d877304f2124c04346fb8ee609e404080870df635e48668d248df71bec07780bb02b238c472381071c3e06d4395829303b6360c19182dd2161124e24983609a4b3f2c0778dfa892702ec074829303b6376c6928d97021203bc681912d092609446c1823905ba422a723cd2523663722718cd17236636e270fc0e923f538062d491f08ee709e40408159010e1dcc704810101c206d40d981b71dce3a1477b90eb0526076c0338097035639c23b9c087010209e4080815922160564080829303b6019c04b8e0901c2068c0d981b71c023f943b98fe89c030a4c0ed80670646050411e876f21ee380408482dd028d384e08091fa9c2338449038e1e9c23056c0b08ec29c1304040e44e019d8211d47624dd381c207226cec27b0d7d354634786d6928315bc2c9484fa19a3f123b9c4751ce11cae08091b320b607240e680e1036e0b1c37582850d7a164a37dcd971de639dc7e591b30332383a17cc2ed05f20e7e1d0839f0ccd09e613c8f5c861b1ef41f64279810e02041868d510202381c8e88e948283025c14a8323223d0486883823c8103048404081411aba03cc7c6418185ba1dcc86482108283020409081411bce03bc7c64141a1c60206090818101e63bcc090818101d603cc7078121030203cc05e80e90282021c37d884f0e560a8c0da912d0926483413c8f270e0a00f48ff8080909f089c89682791e851cae37d8121030203cc0a080bd03b644b412882390ede43dc88d90e705b6432c7f287731d811bee090818101e6050404386fb0e56089c718472b81e602ec05e8fcb1cee041c8db81b50546076c76091a705b60de418f872b04791bee0908181028203a405e80f303b63f94191823d0ede) (q (ReplayFast.packedGroup 6 0x2206201807119c6047c44086330806037c0388027003236441ec83db211616dc21f85fc9b23364420b84151fe136467f984131fed220603880dd1b22366c837827725d222047394d9181b603348ab4ce3a612338a6adc0cd0032479a698c54d08d1348e1138f1a924701c400c80251c8e3262480c86900e201ac6ca806b00e201b4691840301b60334013801902ba240425e84c31b120f648ab806b00e2308c49186bf03a634062c891d8924701ac038806d1a4604140378d4f01b6008c99991150e5a441c4918d31031e4cc418f83371b02356c14c81db0479248e035807100da348c00c806f1a9e033404a81991a0242dc0578d911b2609d413d84711ad64cbc07a90d2920301ac038811f01b6008c4958901032234c2480c06b00e2047c4958ddb1a02308c0668019016202bc99a807100da13c497b8923030624041a586bf0b22074a99ac07100d6118c6c984111b11376e03580711bb60664698492b80e201b484584f10ace221c492c9250a0224aa998c0db00464cc2999c06b00e201b469180db004606ac0d28d811a624cc6198818ea623009c00c854f26214cbe14682931aad4cb616d8144a6571a44279532984b6029a993c5610ff61cd26cec0dd019a0b1c31a8d9ca64b075c10846ff8dfe1a7a991cd111cb6103472f53218cbe13ca98fc0dd01b61b941c0531d81e208a4146880721a21c14002807aa62710347e9530f882e3f1a671cce90826338a68ac5c1257121a69878869081e103468a93131fa54c6e0ed8208a5f74c2467348699a2a4c3c038806d004a4ba498d8415082e3fc47e38ebd25f6057c79f817710d14c6e03893131f9143c614990f0a633089c38b5317846a4012987cd1526264c3a98ac859226d4c4e0bb92d8a62315441ec530f80e201ac6bb8d7d081635ea986c0cd003202c2985c4ab21d54c2601380190cea19cc1ee4d979b2e112c6825307859e0d0a926c53724994c161138f28a607154c3cc52e980e201bc7ba92e91ee539ce7a084171e7d3456981807100d6345473984171ce94c0e981840f081a39ea981c06b260601ac68d530388163462980c7b922064114882800b22294bfe330865b09dd4bf62cb85aca5f716ec74152f98d224b7297bc5531f9d4bd62048fc08d43009c00c86a0a3cf479c15f52c98b764b22801c4ab0aa6400a979c6790d8d21a61138868a5e310dc2fe52ef8d3e210c402909ea5db1a442f952e582ee3f3a96fc357212d4b660118019025d4b5e0d290d29bb7036c6ed4fbd8d1a4b727a8c88f1aed393629e85889b9700540038e4c914f18246e5488f881a104c7de488d8e0a43741f64887a5be4b9444391d90d0e4b7496b8311114e22342f5888f25b201c403580270032100c1d783dd1b1e10347f9420fa2e61c141078806914f01c40378019004a3d44453840d1eea17ac11382051e81229e037806b1aaa179445352eb8bd60f7270fc38f1c3d3d462f888b89e073c0c1158f50a5d301c4037806b0816105c6a74887910e4b96972868725ba230a973c07100da13ba972c5f1117213d446852d98be2222a453c8a7041a237a443d2d925be0c4444391d8912308941138d70910f01bc7be8019004a17ac10285e500d6221c7a382271b3d221e44392e111214b8e3c082bea5c3036c038806d1d8e3fdc16e85c11fda476c7ff52d581be036c038806d25aa160296fc0db019a0742440c22711014b76038806d25b712ac27752d9a3b24b5e06f80db00e201b491486e10b021a1c96ac4b309dd1d763ae8214a27b44f43ff52d386b620c4968c385259f1e9c43252cd84d60b1a78bc229044e3c5a965c01507e54b2600c802504094b1e38587b9081a0fb4004807ca58b01ac045808f0036071407346ef8dde084a961c1a5034e421a960d085070d4afe16792bd86960d0a95dc38f080e0fb295cc1d7256f0a6c10952b5892e482690487d4a07f40fc20052b3891a1002958c5d52429444e3719112a55f117c956c397087d4aae34786d8a553428c10d52a78a22061a37ac1a50de94a9603281ad22614a8e07c80aea5430334065839700ba00d294fc52720394a761498214a53706ac0a3442f8a9a10bc6c1529981ee022a94bc2390eea1e7430a5257a4ae185294ac3d500b616f2949ceed0d3d4a462b786e50b254a3e4b1812515894a36037821d0056039a945c83b101a16b2944c5150fdb1fb40ce5271814a49c2943c6230d161b5a942c4ab25071a54333527d8c0e49f2940c69509d949fe259852b07c213ca93ec3ad0b5949ee21b846aa4f3166c12085fea4ef182c052845b90461f3422d52758d2a13a2939c0350962134c09581c88a2714d42ad8512a4e3068483c84c8a39700748e5526f8c1207d415c8268a4db0d6c1c3526b80b202d276dc0a1013e3b6a853c34f1d771a2c8534dcb83ea16d26e3cebb1b96110c6e34ebb888e112c75d5269a36e1622928c55124a1499e3f084c4a4cb183c3645263903a20ec34f52618142027c351525f8cfa44fe335913e923b151c29d891ca4bb026c00d809f00560814142525b8136027c14151bd8d2246f292cc54f1f9d495e4159130a4ab0acc31b4ded84ae094c6f652538ce61afa6eccdd904aa3c62928c0a1013611a2927c4f9249b128c2635247814202742a59246a49721cc09288c6a49315240e55247895a14c2922c03900f5490e2ab8514a473) (ReplayFast.packedGroup 6 0x16ba9e5c2b10c6d4f260568282a78f1a443335335a66a13c29e2cea70be54f0e31a8286a78309b431b53af8aa64eba9dfc0e307014ef67a18588a77302849dc84d0a7771a3433353b9872e00d408684d2a76f043409753b58cd619b457053b390ca49929d8c35126f14d9e3709366922f009c48b53af879e13429d6c35b26f14eae0dd837ea75300c40108134a74f19c437486bea74b12d401a53a385660e2a9d0c15109e145768ae8698a73f0c74649539d8d020d6c364539b9de618da9ccc6910bb93b8e0c18ee2a6e74dcc42f539783724e560898190a6d71a9c9b55393907a1a7a9c8cf7703414e3e34384e8a71b0db4184538b95220d6c53553898cc2196c27453878946144a9c2c4b70ccd4e0e07a871aa703156c98a537f8cbe13a29bec38b22821a6a7e1cfc31af93ace33c8eb28fff41c43ff50cd8ce2433234ec1250d394dee0108204a0cb419434f485990b21a629bcceed200d4dde1e9937583fa16f29b9c83d226d4dc6335866f15914dbe0d880e6a6db017c143536b903a20ec89b536989ea13dc5df48b9804e22e23b3c20d0ecd4d9e34286daa6cb043409b53638362073a9b0c1df04094d7e1558636a6bb452c364535b8d4e19e476153598cf219f453d5357862a336a9aac4f509ee2aba9a9c4f709f2259a938c54524e14a2629d9288a56b03cc95a52778a8e49da984c5052525403e340900e8e57017c3954141834e0502963c04926114b1607992c69bdb03f49624dd99bda37629a8c4b31e894d3e07a82c08ac711d42b141818532060237cc0f30df14d3608081ce9e3706c478d532980864ca2927c537249d4a9e0d492a6a4f7153493d52858cea4a12908c03d2421484e2409212a4030a8c9004f3d8a6a3cf211bc295046d21563358854a05b14d481652fb83ce4bea8f3c05f23cd428623890a09ffb06f47fe4887837a221a739c0fb1ce54d2e1ad8830a3b7070c8ed534981fe2142423c0eb108d3a3e2e58e8ea68f1ba491453458dc64a1a94cc04d253114960de8524a0ef1b8483b476d854e1db248cc5e712311bbe2e086eea687123c15580e68f9f1dec3e753418d4e208a49ac6a70d5224d299fc65f06814cf641e869aa677077410d5339859e0c1a99bc5670b254cd693a90caa66707d4441532f895a43aa98fc1f50c12448a988c2a104414c360fa8609045e448c3b1c80d0ec54c262618128a32f00bc00e82049c1f465c001800f1c1d4bee175821ea5d7077410f4dcb8cca0c2a377cdcb0ddd4ba624781c30daa160294ec1db25394b8634684b30af213a2964c5791ded4ade02d8136a46f48dc775528b8a9e134a924c1d705320842703c0f71c0d04c6027810b02d604c28f3c26b236f16ec0ef8202a2af12b42965145837a04e2888c0ef08ee1b2a84cc53b2131435e333839921a7169401a492b8cf224aa850c3910886109a781c5cd2565065e08d8529032d348e78182291a453d9e0d980f91ecd35461bf8d5106f13ff624385270b013ef608991249e5f169c21a85fc9e3749240c84f0f804204ba427c10b05da213a765c1dd04453af6123827e9d1f196c32a866121460a8410e4e7384de391e02c80ae9c1b1044227804501de11cc1c792bb0f6a440c3d687d5076613e424b4e0b812a04240d290d69b3b0e3c23983610e2a366e88183ec9b33014c21080889a0f181c2d64ce38cf6165c945869a9283165c34d883b101a20cc35685ac8ee7170495b402780da1dcc0138941081e1034763494180da01ac694840b1a4d1d4e38a875303f124e62a984d6925b14dc25184c49257428436349258dfa1a7a483d1b70b19221e293819090d307fc2de47178dc61b5a350c2db22d1009e43481050ee6100c0378027081e1024206815b25f6074c7be8ff526221a847d780f1222208a4146870521de43849648f470e2e075c16d821311024b847fe46a181ba036c0118d9d1b3641bc70a834b031e066477d40618a821632013c77310d2047c03580610816101c6c686a10806037c06d807100da009c00c84f1110e0f648458fbd0b011a863b98061080e102c0358d8d10d2047c20186a111ca009c00c925925d51a86201877300c2101c205806b1b1a01bc6a9886902ba047c06d807100da008c27d892b09e249642b785570d4224b46a29315226e241c0c881d706ba211469a81810f4e08941c54887a5ee221c49284f509f624e2030cd5b0ee621a4201806b1b3e10142398d8f1c16074c98889411c1a01840d58ce31b0d0186082806b00c243d404980991a0e366422f930c9c1b01ac61480ef01ea341c6ce8d7099c7100c03587731b3e10146c781d32622069469b933119c5250606d82db00d6367c3b980dd00de355416e8d870702074c20184051b1e4c4498f89409c1701bc0358d55051a0a6c6b886331b45376e37186be9b231974332830e9ab70564680c0db019a0722671c06b1852340435f4901820a4452440c1ad22291dce480886900e222043b98fa5082e3e8a3b9cce310d224040788d9102b61dcc9748229051a444438687831ab51dce6c8815b01e200ec201807125d208a488887050e0e43bc8878751259239cc3b98e0b082e38323b9c1d7004e00643b9825b088207e42d583da8ee701c401280a703324ca412882550ee63b2c8a28f0e9b2301c40368ebf082e3af23b9c07100da3a3c79781050ee5338e48080711b21))) (q (ReplayFast.packedGroup 6 0x394a82550d853e0a942ff550b853e093aa84c2b90465435607090d4a37f535c8df55078c663e1aa82c0d3058d06e60dc811302ad3a460178e90aa070e5c01a5501872e4f7c21f54ff887e121c27854fd803e00cc9f954fb8ab650a2a7cc3a3087d53de156821ca9eb122c2004b3196ca0d4459854f386ae0e1aa78c59b1f0e180c0ef931ca9cf10cc23249ef8c1627ba4ffc5c113fd42763498d650ccd2c1ea738b0695d70d5c57549c1807601f24dfd09d137e270269ed31d1f0d30066008d3d1e2e3c02a77c60b157d2e0e5c1835716a953b60e184f093f327d449689f8a9af0344067837ea9270bb427740c9807a089c064535d8d2a4e1298ec6030c42093a51dca3f09ee28ea761c66b28ce3b0a6b2c2d12639294e03780dd29ad29165228a5b09ea294a600cc011ac94c761698034a13b0d6c1b189ca974b0abc10e4b91972225ec2828ba4972313fc27b897c96c31b1c366867f16c20d5c5c84bbb80ce4c725a0c53f17752c1e5a08363160d2eee24a858c93032eec4c0949317d1300611582251a912fae34a84b705a6199a5e1c55728512ef65e18bbd17d52fe6366920717f2156c6004c058d2a42725f8c15106092e261ab935d06512dce27b8aee932326445b98b8309ea2e224c8c99109f613dc5b64bc397862fc427a8c04977b13ec27b8bbca9d70d5c192497586a225d26b2cf4f1e2e3592a74c2d90731383e0348e0e966f017409a4aff966e0d8c57f54e786b60d5c57b54e582aa3faa8a5c357064a452c36654e38f12217aa70c10f0222199aa6fc1b506fd537625a83a6a9b70b2c831c20d20c553660ed814093f727ec1068c00a9af01b406d837f060953562b8815509e54d5634d913726a95076534836314f92f8e5f1941d28534dcc979541da83a50a2a69c5570b2553464ae85071549533e25185372905533606880cf0701532ea338698a9930a8c1c054c786de3aeaa62c35b070952f61d894bca98715bc9a2549f95660eb45525483a906212a134d49f04d1530696786c8a97f1f143e94be397c614dc29c8bca97c72f8c2a18bcea4df4c7ca4f926ea97b0ebc5d046d986e2189c36c50d38d22199c2d1c5a321a552ee1df84d6a973193c28a4f85907620e43f7900d1f0a1452a5bca931d4e2a4242cc67910b152d602f82068637056418d54b38eee1e82a58c0f5093152be37186d8a95b15f436b54ab8dc64aaaa54c0f505221c0aa53c7ef0a29529615c8262a9471904417513da27a1622352c3110d49528633f84a8a93f1dec40a549d83ea24f2a4dc20d0b890fd61fa83a6a9335204a38549781fa023aa4ac4ed09de122c2c054938a062eaaa48c2b92001523e27e8aa8a91b1e848a7548b896a4eeaa44c4b507ee0e9a9adc66b26b5521ea0286b0a90b12d43335483a0e21452a40c7f10fba24b2871c34721c60d0aa3fc2b925a551f627b9268a8f7207442e86c6a8f3207442e86cca8ef155c36d547589ea0eac24a84c508ae1f343ef54738aae4d12833d0670d3151c6251882ea1db0544876546f803e00cc1ec546d8c8242c2918c4a324612eee5dd8980a8d713dc27d84ff12f92eee27c84fd17752fae5f58501175926464c88b80a6ab19ec5734b6985720e124ccc999155e2b6c27a8ac8933326649aa85011549266655484fb158526462808b68930326644c084f5132151a6a2f8340a8cf19e433e867b165d519629f85351569518e1a18345013e517aa30c09d013e0d12a2fc2d505ae00d2a2ec2992631516e1a085f70ccd51663398ddaa6731a5499c52d1a5a21b22a2bd03903fd505e3549416a1af1a2c86b5455806a0b5486b53fd8dc24ff29c7c4ab271d514e303913ea8a315040cd4bf397e614e429a8bd497e72fcc29f8bcea89f1a4ca26c5a50ccd512e55b85391599498e3359262a893150429d8acca88f12542c346fd85721bf2a22c66b1d85510e3318340a8830b3c942543f8a9612b4268908b287b0e5ca1dc05d07b550e6256854b09a12f7e33c867b17bd50de2a08adaa86b151c2a08bd4a86715042a38bd2a8631a4c86b4bd78a82151c5eb542f8a82151c55b542d8a8e2ae2a15c54b095a017c02d84d69f0b425c0bf8f84a8532f9429c8bcca84f19c416786890ccd5096071819097c314ec2a08be08dfb1bf434d54238c122072933d2671025508610d85dca83f13d41d784c4a83b14dc2a18bd0a837203c3d1541980be0f72a0bc4a3216150561d89088a82713dc5d75411824a25a2a07c5510b253d4e0c88f52a3d315448f44f539ea60d12a06c7fd1071502e33d8a76a81313dc56c5095869e4252a03c2cf0d260c2aa02c7a7229d500e8c98636a8031e8c39c8166a4eb12cc93a53ff8202374c16350b18cde42c239ec7e30e7a059a9fec6850dad4fee9f18abaa7eb15149fa43a5806600841d253f98762341a9fbc821101e341a9fac547156521a616393de8ef31de413343a5874a0e5c43453f38b7a17b41ec48f5804e23d29f8c5450a82151c5e253ef8c1e49529f6c05701614fae1ad9170a7d30acc13f53e78c861a6a9f2c74f0f4e0d2c828834102fe0d3c0ce838901460acc14153e38cf61a6a9f0c17f1ded4f7e244863699c7181c67153dd86de4f6e34786daa7b3195c32984e8a7af425c9ead16510c94dfe332937e9ea706447a9533fa67e1b6a9e9d05127a30d040dd8190a79f1d243d053cda076) (q (ReplayFast.packedGroup 6 0x159c66c8473272a03cc7078c8321c6069c1bd8cce8bbb19cc32a86530d6619c433a85f307ae5884a0780e709c61894a0185dcac8f2b844dd81f5142d59164da8ad703ea28427ccc05f1f320f72b21c67502a229bab20c701103d58fe329865709dd0c8619080fd23560722b1ec1f514190c8619081612c7730744a0c67106390c86190867112cd0c8633986590d7619c433a895d26a6258c4b084c3097e130427d963712b225a4b1c86790aae159c4af85e712ca44dc98a894110763e143f7895506421452b1cc6b90d66164a8bfd17f2b0d58de35c9290ac6b194c32b857b02aa13b2b0bc6b90d66585c0735633838646cab18c415082e3392b17c0ab050d58b686e87aaa03f407cac3562b83562402b14c59711f5589e20d8cd2ac4b03ccaad562386b6587ab08c02d2c21588635c86b32c2d54ae32a952aa93f19cc33a949f1589587e33e8eecac3b15f4889561b8ce2586633a8998a31b19cc33a918ca357194c32b81b72355585e2b68592ac2b194c32b814f036e13b2b09c67111d1583e32c86bb2c1d4b9e329865725cd584635c86730cea006c050846907bd583ea8f88f2ac1b0f5c61055818092560285dc0f52175582e349830eac1316842ff549b8d06526ab03c5a10c5217fab02c10d110d4fa61a89005070a08d49f456039d1242268a2852a9e4f422479356019a8a103c79f4fad803e3eb2affc0550169579eaf38fce9f3f104c7cf535da6ba00d2aa9c48f2aa557f6346857f0db557ee1b1867d118648cc89b55f9891e121c718551d837a5472afbc4b329f1230e10688c2abeb12acaf9c69502a213baaf8c6750a961afaaf7c55b25e557b62a48190a1f712ac7e790fb09a157ae2558f44abd349642a795e780ba1342af2c36305960c92a91c247068a0d043318119110e180a5c9c5a12a452cfe30d8e30960b2e4c59f836316091bbe24086eeaacf03ac03f54a38d060834ab3508fa00a0d4484746c78ab6403483894a30d8d578e967926cabc319bc2a2881cabbf29d40fa8a02a8af0144a2b47538086096c3a99328ab8f00f4ae355dd807a01f2aedc221043a0bdc85155d9805e04baaebc02d07b55756a70812e9d0740e474142498c5a09242ff50fb8216017487d55d3a436093aae8c4872559573e0f291c0ab9b143c0c855cba436402aae4c5cb0ccd571e115807aab8b00e403e54e9803a53a2ae1c2cb064d4d3e0de818e9ba3025c04a8dd0a1770a4485d934ea9d300c41ed47b1806600c4a7447198f621c62ae0c0fd2b7f06cc0e855bd83ca0a9c10d4135809e04d2addc00f002a0822adcc4ab09d956de747921f0b790b96032806705c956d621b8e88ab6715242b5852cab630abc11055af8ad2164aad6c54b259156ae07892e300fd56a62388498ab4f150493455a58a8a0494265473d8e7a132aad1c68d0dae15e4ad0c487087d2536332865f09d9252ead0894d09ee252aad0c50509fe293aacfd3df0c3e17f2430c81710c1567625b84eeab3714ec40e55998cd6151c9b5559780be540aacad0730a2934d607880f51a693fee23d847509063fea836c68120da20c28bdc06322f5564e851821eab2317546b6558f835a2402ac6c47f2575562e23992baab13027c15380e6ab0f11e41c983ec83db093c0f685fcab0b044c4435583836605c40e54147835a051aac0c38f080e130c1d9557f8b3617faabec61d0bfd455e2a59156a8ef0d3ca3b557b81e201faabcc70b00f955de2d08ed2aaeb4d2cab9d2cf29e555c629f881caadf10942fe487999c621e2461c2cb05c1037e34388e511861a3434880df01b6237c8ec85812ade50e289cc5012272426aab7c3a911723a9c1e588bd19c6235a461c6870cee23448ec855711ca230cab6c53d09ee4ef2ab5c06f00da198c32d830aaad3447c2e3556785960d4417055658c3a3e1a766c34b1d99558e769824728855586187955f8cca13baaaec5d917494b1623992c4a69f0a449a755298dc61b625f0c54517c13af61a58ebca65303b499455258a9254a2352c6a72a491a2634486e90d49083e033820ea0ab0a7482a49418cda250287ac06521e94c06032930086cf17041b38772aab7104c01f807ca5af025496b54238cda508aaacc587221641faaabc539104155562a79290a94f060c28a50798306529a776ceed0d3515ce2b99112898f14ec2518125098e41e484c5553854a47f2758ce611afa056c75855518ab620c2aa7c05301191db62ff876d0bb9553604e80a10a61552e0a992feaa93054caa3c4ef2a8b53d4276535d9aca4d72aa1c1511e8a51963328fe8a0d7197432f811c8e8341ac3a0544ba8ca512aaa0d5030a61505e29b9416aa7f0d5c53f553d8d2a13baa9dc6630cb60c224b5c35712d554e60e1837e972b0e546b24b3196622e52a9bcf57044e35caa7ec59f29f954d61ad8a66aa67166c2de553184d618daa42c695290954be0b884f0a90306d48715387a9024e1a5e2c505178954b6310950d0c6d54ae31085feaa53159c77b55278d562a3aa92c6a90d562d6aa91c61b0bfd5486321907ea70b1a449c2551f813a027c1a355038142540aa8ec1c3068537cea8e8f831be6095c790551daa3a094c12d8deaaa3b377c12a8f1494370d6c1ab8a1aaa370d5c19355198a7a1632a8bc1790639545618390ed0639544e1a88a7aaa233594941c4b32505543e8eb852eaa0b) (ReplayFast.packedGroup 6 0x33c23acc22725721d643a89210924719c433984030be618cc38880f3082e10344918c3b188e056418e8cda988f19c433985f322e632d42ea8cea9877105c20984030ce619d41288707221e211c22083d719cd248e2df8923189e311c0ac85d51876089c8b990c3257133b602f83de99cb03ac91649238ce20c74621471192461c42651cced08963392491c26b2ca11c4664e9655186a00e438880eb1946056403e870f0fae094491684410ce619d41628447089e326c64b839712460f7c64c805d08e6314c24e81990b064d8c6404ca38ce24e7a491c41b0e22595461a80eb0ce619d412883d70c661104651884708ee593a388d655186a03ac04986bb050a018c35c86730ce219d41628251080617cc3198c9d1946104c2068477192e326449183d70baa11042348c8d108e121414d8711233a068c403566187225982b31d65f0931598622181812cbf1f4cb2ec7c50851596e02e8136acab09bcb28c655263318cc2ff47b980aa04da0c0c4432b5104fe338813f22b604fc3dc82c50ce6465c649803d0302008c0148ef308de4c640ac81cf19b6160c3978cd8a63319d40994181827e19d40c085dd82b204ca0c0c0e3027e042c0868c830ce6465c64987b9004600a401782c3240231cc32986590612333c10d8ca9044e075c0c0413f8ce204fc18e85dd19b505262f3821c827f05642ee87b900e619cc8cb8103193e00f49ab82db029205f463e9319027e4114385965100fa03cc67856518f7200c400e86730cea100c1ee8ce72c2b104c678531985b6030c05d81ab263233841778cb4a6af19c49ab45dd804600a43298657064258fcb0a814b0bba3bcab1fc671063a3162397c0f30e5d30ae1908c588f73007416296510f724d240a5963e8f73309c162801d2ca2594c0a48031005e19cc32986590cea0b0c3dc965b07b91ee6b2a82c50586308400e96512ca6052401786530cb218cc61584770f72596e2f3821d061659660bb965798520c8460947b9803a5944b298149182a0b6c0ac81030ce619c42f985bf2cae308c1c783ef0f7241140a156578292008c01486530cb2175418783ff2401595600e80310ce619d420183dd1842104461456538ce20c5460e5651a1be58eab27d14909315936910921f0509592e18e8fe8a31b01648c65649a1a24c04b21c01307d9414682881bb068125b60de851d032525ae4b5896c95e30d5c1ad8af0ac7b1604a8780e696af04640c74aeb86b62baa58dcb1b16ae0d445c256378c16099a51cc6071471588607f961b80a6022ab0cc0ff011d585e22e851b2ba14f1e00f803307b9249e25593c6923715142a385411236494449355e3abc64d2ab09c3cb0f31543e06c80d501420274a8754c1852a43d2a4fc54122e1518e88195869a770b3ca8f4cfb813e0274167905099f334ec67c825319f534ee12a82571a755136050809f0c05500e35b861d278255f29bac03300620b629a7c12b029605f2973c68b28992d4e2a0854516a546ae01884b91d124d3c2954b818a822e028cfc34b04de0a8c1a381bb01cd2d6629d854116b1090e1a59079048651a283cc035031a518a16bc59b0062091c16b8ed30d464144244818d087d32fe1ea9374990b091c1a58ebd18eb0a1407d80b098df15e48d14c6d86ae31a6a6094f29867488474785fe983f150440e4bcd8cf62592393d159108d0fe61fc8ac88bbb13b424584ee898306d47f443f987622af2190d2e70642047c32986570bba500c1fc817d083e13ba1fcc4c107f246ac9a643f9864205eca0185dd02b2194c3598657235613bc27683f9083630cc31b8c151842041426192c7179a1c9c60f90ef2c552f3661385570d7219c433a834f05621b5474a8c0f08da113c5e59315179930cea0185dd0cae194c27783fb0d6618dc20d84ed2356527c19081590076583c03e87050ed643bc65f961305b631a417782b11d2a41e435c846d0cea31ec6368c77186608a4261844f13c931a619081590ca6196435d830f055e488410e92151d2a0d0401781d5031e31d4b158c6f18d630cc6348257046d31d663a919f1909584e3388314997f0c840ac8c71020a58ac0a18cbf05b6476ab07c0f301e2331aa4fc403280719c42609618a0f304140a14f8589c6108a463d63d15891776190817102de307401d81b3098205643298657039e03a407c8c4319b2105c03e87050e1643743f485dd0986586cb138cd509d2561c66b95850332320a2eec32102e205bc60e841702b206642848c830b0a4e5c66e852709c6335cac38cd489830c840e3811f0ce21774260831502fa1ae4329865709de107c94c808b00a6334c23684c3293d13062ee832125ce071c0e286530cae13b42b785670ca6195c27685570cb21aec3388675118e2a5454f8aa1152e12fc26091371f0a20ec83c8a7c918f194c32b84ed09de122c32a86b3118e584ca9680e6918f194c32b84ed0aae13bc24586590d7619d4a0188c71596039c98a8357069e2a0c1258340a807194c32b84ed0aae13bc24584bf098213eca0183fb26aa21143d386530cb21acc1c5838705660d3c187928d281f0abc31b54038cb21aec5588aa7226e4c547c2953e9c1f117c74245dd86420544190816f02e219c460e92e7038e07140ac86752c6e17742618a951592590cb118aca8bbb583cb1b86590d76334c2ee84032c4e585cb1c8cd50512))))) (q (q (q (ReplayFast.packedGroup 6 0x36f2696c253219d209e68a8dab03ba03d44139103105612040348d290b7e488490a8dad055a485c6d981ab1b4a087c695c2f51b6134a6206848107e11e7699d8da887df0a5c94b40bd8bf237046df8483053e0b1c1358247017a36a46d581d705361854413911b2572085411382db19ee44d46d840bda44236ec2ea80bc874756f40cbc2ef1b6102f614f92210c36370423b85bf058e09b41d18c2f1b6e18d435f851f032e038c21f844108ba36d41c7840507de1eec881882b0faa185405e8498832f488432e8db700d2186c2f28dc108ee16fc0378d29032e36cc6d3829d012a069c30a879d1b621c9418e80f302f633da694d19d1e6257e48894d27883a586a68fc097263534761128da91b7634566798cf7235a36c267cc5c10902440c88d83ef002a1dca679c0f5053608a466bc40d0ddd32ee146806724ad322e415861497f336945f3c4e31b7d2e467de8db0971f36948f6918e818711040618db3034e06ac6d395851b49030e05d80c303461b541bf85f9063e12646d681210fa52dce4148db096c708ac6d44b5f9b7a102c6dd4b3d9b6205ce0b98b3b99ee2cc62078dbc90530af40b881131b4e06a40d38dbf1b6647aca66856f03990d9e24081db06ce08a41f28dae8c330a7423b840109c616fc6df8dbd0d8a06bc30c85630ff220a2597c5c1071e12041f941f783b2094c0fb46cf8d9e1cc42c94b2d88363c0a09cc13909a526364c68d8f081a3fd24c6c4050812367a4c0c981172251ac2838501131905060da8140960b1b2433c8bf8929f253c4c4c60b131129363048607149925263038948960313fc2828be695eb4f8ca06825695e72c145b18351165d28ae5968b8f06a22d7a514ca2916060d8c59e4a2986b60d5c5794a1d960a0d6c1ab8af49437286c50e8a2b06c628da50dca1b14520d44518497789b61384851496f92de25aa4bac5d92b6125be4ba897692d725ac4b74923960e2cc2388cb070e220d5c578835b16e51c4657f84f7093f2c041b18b3a84af165c2e3414180de0354388839d0bb20abc110955d003e17d40a08441203a58d4a884237993a325c2278c348283050412b82af2aba007c0ee80cf04a241bc0578df28283095c03780d50e220e742ec82af04420554aae801f19060b6c0ea8141037a136caed8cbb19c2322c63e910d046d050612b806f01aa1c441ce85d9055e08840aa955d003e320c16d81dd03aa0f842f88403034606c4815831d02b205dc31981411246127c78a8ea11a2a051224fc063012e127c0a28ec71d6a3b247558e6d08ea0a3c38d49239b3e361c6b08da11a5235c407a8475020a248a0a0ce7b1c9e346c73e8e691caa38d407a847500c6050262fc4b309d930ae1a590508eeb11d4397449f8e5a1cd482291070fae1c2c11c80bd018e0a54aee84991e65095e66b8711091a1764157822118be57dc1f0844100de03541ce81552aba007c64182db03ba07542f884030c66564420f81b1063a068c0678159093e0944057825719f2347212bcdf10eea3764615920d19e6095c1298dc499e7370c12a8e8a98570a543969045220e1c2c11e95dd2b8a0c8c6e747759be230ac0a290450e165774ae28dd6893f127c3ba8c2b028a411468a870b241e3c4caad8f0c9857018c7368e9b1d023a7c7518e99051e025423a871a8eeb1dd468a920d1cda5774382876b047245dc14a8ea48eeb30ac907823919e61dba24fcd1d093e359c6158238893f1dbc3ba90f70fae051468f8d271a5603d42c2849e9a3b357c6ac8d1d1aae34b46b180f5051e11d496b4d67847245dc14a8d669cdb03c47544d158e5a4114883870b2bba02f407880f304723e02679d11721ee01f4906803f1d19335e03780d50e220e742ec82af04420554aae801f1906077424680cf0af6136c80e95db0d761ae4319959104fe02bc2364ca389ee2a62644c4e70ccd320e6b28fe898cf053c0be4c5f82aa4a0262ec947024a2832627c6e32bf9312e8f78e6c9887310c73b844b1b75310e22784431b7130ae6158f09051e3c2a615c28b052a3c6260ec0f324120602388d55d03d2180a09fc711027e58ecb2c8711183a04fe338813f02f60c7209fccdb185604fc33a8175026930ee6158cda8eb30c743ac4923812e53023acd63f0642336a388d6550e22310c3ac8c2f064231323acc67122b51c4661d80f30eb21c4401e8c4b00fa1c1c88786bb03e20a1409f8251245a0d842208447189e0b1438886bb03e20a1409f86711246456c625875904a230ec079922d088e1104388803d00fa1c1c88783610e0a438435d81f1050a19cc33a8c5b18be0f5c2fc8c670836179c62e964d18aa089c68a49238332248c1908c8a9247027c90581b126c6248c0c84c4f8ce619d46698cd7072e0f7c123805d18b206641f48c8298970b143388159063a19d48fd81332c7e056c0d98c72987719c461d8159188d30ee3388c3b188f0c7466c4c3b8eb21aec38881f1050a04fc1628251187605dc0b48c4b0cea04dc00c805d188d312e3298659061256f46398c43199e32a407582dd28b9311e35c86b3036a46cc0e78c4b0b2603ac9168487194530ee63086bb0e2207c4142813f058a027c62581991912482c0d8819126c63364491c6b90ca619643598671062a0f9418795af23251d6638886730ce2094420186330be616fc4918cf30eb232cc2ea8ce9081e) (ReplayFast.packedGroup 6 0x44c6d3829d1b56045408b913500ce30bc27286670bee456a3a1c93f165e044c6d38095018e069c14e8dab00ce045408b91350e4a1f2474f8743020630bc6df916d1b72144495383231b5a17dc333842d0726139c6db516d9b4e019c2fc915ba9b236b289acc2f226a36fc23f847b1b6e36e4644c5f519113a7e59781131b4e069c14e8dab00ce02540638e9f235d44d66dd847309c636da59dc6d10ccd24fe49f8b2f9fea36ea49fcdc10226369c0d3829d1b56019c04a80c70bb646bc88287f92206052c49f8db7165e484c6da84032a9e2cea49fc1131b4e069c2718dbf1b7a1b142b18dba8bb704540898483090236fc82e8db6853b34ac14e45d78bae176c3334745985e1a44ae4429d805e086a063c0c7051200bc10d80c70e8a370414e893e8e8b031c144802f2381031e6d582991b660a346d78029018e008c90040c79b560a646d98289226a537c14d8dc1091236e42468db70726123c6df82931b5a0a646d980c702060c7c19e8da70a224a9c3a287c9085944d614d862f1b8144760d7882905e236ca889c4030b0a11d43eb8d58a21b45e46ac4b91835a06a40d78da51b4e36cc88681591721443601f87758b0a1dd2618c0630b0a11d47fa88070fa2404c6188441203a143c39050cf83d207942ff50c388ee36e46218c310722597a85ec4771b75416e23b829d22093c360338dad012e1c144038db107cb36cc0d583e51b493c26114957a98633fd46dc8c4308e2125a38fcdab03ae36dc3b987610f7a12042e08b5f07e10bfe20684810e3e06bc0d68db31b4a0bfc2df8c3085ff103424082ff18633fd46de858518610bfe2e08dab05fe4c4238fc40d1fea12040348297012e46bc4038725208a1c143de8f0d0e3e17046d5921f262236a416d803d00fe3c246d29643028d1c7e04b8297090201a47fa871e9e1b01a47fa87250f7a3c3282ac2970471414e98083eca0a3105c6de4fbdaab636d212ccdbb04b211d40db8dbe84b336ec7fa82591b56068c0a481b3036206d467b8da51b4e469c6d9809505320b747de90f49feb03cc4e54eab9ada36d2729c4051ca530c63d983f0985b0b7492449d381e2272e0a48cf684b306cc12c499d88ea36ea12cc14904b124fe0cb8db28747175410e42599b4a33dc7de81b51b6606dc6df81b11b4e038412c821d04363fd42df82db1b8242f4399882b20a909660da8db30362369c1d18c2d1862079c0ee81e51b5236b41a48323127e07144e989cb0a8206843a7874d0d621e9412c899d27460a021d1c14919ee3ef41d14e77890237021d1c1a301c233dc1d19215043a48841108da91d5636b416d8e771b82025c14b8da51b763a6c07981b1234e43d21d1c3a3036636921d1c5cf1b8217546db848119ee0e8c6d885e506290e8e6db8dc10b7e068c16d81450e6a1ef41f883f300ee003c00990f5053a0a5c1d18db29feb03848e04fe9837e53b2755cda904563aaa7dec1b323d93e060078dad07e616fc9104f33ab7a025c6d64f1985b6086a78ac0f322f53c4e0808dae87470e8c6d64f0d8b7e45f2785c7d70e693c26150921f044239dc6d44ec982023d2a6cfc471072210a20fbc4730faa440c95d41499b3e36dc0a48dc11d5636f40fb8d5f88e636ea0fbc0fd1a4a36d46af8dab029237046ec92bb03ee1eec6d290c1223a05bc16d91f11d9236a26cfc41f1b3d3b260eb8211044a3aae3198dae9b3f03f46cf4ea985623c0c246802d01cd18666e0847701ea16fc14480e507f618646d2806503563a946d582a71b5a322c90b4ea58356019416e875d220a43cc88d801104291d76005800d0eb93a8e07a8289055a0aa46d58dad1a2a34746d490f120a634b230cc3fd0c310afe6d282ff1b65094e1458253057d3a7e6dd847308ea2f9c6db4e9b985e11cc23a8db712ee36fa74cc1571b493a3614582532322454a6f3c1ad035236946d38de71acf359c67b4e8b9b6243a46d44e81883e17548b684009cfb025c14a91049cef089c6d882f51b5539b61cc918a9c1706ac6d882f51b4937ce3198dc09bb30a24145828d052236b46d595cf1b81375e11281d7051a03d424784891b7e36e404c847300d2355cac387bb220643048828211035a06a416d8da51bce369a6b3cd571b5e03d4115803d00fe1c1486e8d671b5633cc6eb4d679aae36bc07a822b007a01fc38687830e0a43746b385bf1b8a375e6e084892b0e36e26e2cdaf045603d41489221057e094c6d64d67a30236e42448d291b811d4607e82e719ee355c115803d1b8507de6af8dab051a03f40348d251b7a36d41c78db1235a40ac6d4803703ae08946dd847301ea562c70587b50f76369c3a890c104220b6c16e8db303ee45a46d64d5f8292370415785cf043a007c6af41498c1e37146d281491b5e359c6eb41499ace34cc6da84811b7a4aec3dd90c101fa416c04790df1b52007c6ec82a1029137666d5829b0b82075c10a82dd1b6606d47044dd781fa437c07e8d991b6a120403580511b52375c6d5808f1b7a100c95d8dbb0f6a440c07a91070faa126424e8c430b0a36fc0db84872b1245dc6d64dd7844a2cbc2e087bb21824ae26e2cdbb02de06cc6e28e091b5d37166e0848101fa05bc6cc8db5071e355c1f691030faa06cc07a849d0b06072a6e1c0f300fd367e0478d6782f636c26b1c7eb0a15357e8158db09ab303d424e4d578816)) (q (ReplayFast.packedGroup 6 0x2fc0038da7023604643a240bf817e0a846d789d3022e36941568db303560a9c6d68097053902fe0038da7023600c400e8023005200bc617821b043a172c84e40bb805e02ec6d580bf055a3c6405d8dab017e0ab408b8da5035a000c6db80071b4e046c08c80c7020600bc61781470e6a1ef459790f3012e02640078dad1b720fcc2df82230bf60c04333431b8b7e087205fcdb3000636dc08181171b4a02fc0a387350f7a43dc05d8dab035a01940638b2f21e639f47c040bf817636ac16d81170006155c0038da7023600bc995821e8177045c6d280bf05ba02ec6d940bf800636dc05f8dc10b82045c6d281ad018e040c597875d21e502ee05d8daf000636dc05f8dc10b821b4c2ab80071b4e045c6d280c70206096416d8db122d20e046d693fd012e2cbc0d6831b21a11b4e08b8da502060a7c1518dad1b660b743698146817f02ec6d781171b4a06b4063810304b22cbc3918e1321a102ee4e589d3022e36940d680031b6e031c11480bb0b82370405f8723812e02646d685f91b7102fe08b8da5018e06b408191ed21a102ee74e95bb07e5001e08b817f20d65674001c14919ee000c2df800705b6045c6d280c70062008c0148c2f0e6636ac16e8db3017e02ec0d681a5027a36fc6d3848b0232046c8b492011b5a36bc0ed8229042643843828743010502fe08b8da5000e1ccc6d582dd1b66052467b80bf000616fc16d8065018e00c400e802300520964617877f1b760e041bc8ff50d821a2ca2f85c90b9a199c6e0811b1b4e0254391477f85460aa46d78dad13a608a468f47338baa000a2b2cdbb08ea36fa05fc0030b9a42f46e040039b7600c405f84010806045c6d28ff50aca36fc3998cf723da000c06281a51b4e106c6da955b0e1e1f5c24c8441253e310a3b9c03f1fea307424c8db908824a7a001c031022e1ccc67b91ed1fea369408191150006411423b870b1b82556c5968db48e6700c405f87728acb3fd408b8da5035a11d44e58003806202fc2008403022e369406381030aca44548689045000655e22b2c11723d9085619e8dac817f045c6d280c7020611bc24584851b7e36e46dd81ad01323fd4868814923da33da003c1171b4a031c081800708de122c2428dbf1b7236ec0d680991fea43ca003cdbb006202fc20085bf022e031c7fa8dbd029233dc3e4877f23da105c6d78733208a1594860870b1b5601f400382148f9336f408b80c70efe1ccc82291ed2182105c38585db105236aa05fc1170f924114385814919ee02fc6d585651b5e36ec8f685db93a6556cac88db48acb00bc2ed82a10ac902fe0a48cf70f92411438587332182100c063882910a236bc05f85da90a3045c20d91ed1f7a36ea3fcc7f900fd20a61148f090ff3001c10847c9829233dc3bfc1171b4a040c8f681428bb7045c6d28065018e040c2ed82a3053e36cc6d681ab012e1dfc59791048da7432494e45db804600a412c810101cd159685e8dc10bb20872215c48b090a36fc2888db8853b031c081802f21e60b6c10f4121855e176411182db0de9045e0638103185e044c08a81171b4e025414e842b0aca370415282b105560abc6d78db31b5a36ac4e9832300ce04846db84e31b7e32246dc92a708f64362090c29d0aca37041578dab054a36bc063806713a610ac0898da7012a04846af915e82430a742b28dc10562044c1558da71b6636b419182af0241159614e85651b5e0a846d580670856044c6d38095018e1b4c2ed8b2f22bd1b4e0898da7053a15946d782a31b660a7c6d68323054204866d581db018e04822b2c5651b5636c408a8117005e0bd43a2821e8acb0a74068801d0aca08a468e8cf710a236da2b2c9d30aca36fc24186d313951dce20f84008da710ac03381131b4e02540639105220644c486086d31b6e170496587728da710ac0898da7012a031c14e80e5022e04540188c2f0da61d0e20185d08da7466c8bd85bf007e3aaa2b2c5db13a6272c21580670226369c04a80c7220a138c6db8b3119f110ae14e80e501a2044c6d380c7004600a405d81a9034e36fc6d98731029248041568dc119ee36bc6d5822909c636dc59886ee853b044c6d386d31b6e0a740d48be6853b00a401182590856039c17385651b823b246d7847701d20a746d581131b4e025465d86d31b6e10ac0898da7012a045406380310b7e100482e84031ada107c6de8dbf1b6a36ec6188cf68da715946e087c90052008c12c842b01ce0a746d580c701d205241738d570dde33da2b2c2590e8636cc2b2815307011596014802304b210ac07380e90e8636cc14e8dab00ce044c6d38095022e04540638c2f0d821b4c36a86671b7e06a42fa8db908f614448d787f90ac91f26014802308561d0c6d9829d1b56045c08a8031185e1f246db85d1083e33dc11488288f9300a4011842b0e8636cc14e8dab0f92370468e8829a40236ba3e4c29d1b5618cc6d78229139510ae59787431b6610ac6d882f1105110ae237829d1b56019c0898da7012a031c898872510561f2449f8dc10856121474f442b8226369c04a80c708de0a746d580670e4a1f2449f8db91b8211bc04a80c700ce1c943e4913110563e1c21585111b7e122c74fcdb70b821852215c46f00620074216842b07260e442208db71b6a106c1ed493f88de123424784891b6e36fc6dc851120211d0e49f8743165e) (q (ReplayFast.packedGroup 6 0x274c0a48cf7040616fc975829f03ba01bc0a48cf7000600dc01f80351b6a0ef410242038412080a152c0bb017a0a241538dad1b76025c1f28db7054a0d9a1f2c14919ee17543de81451b7d0d9e0a483e308450afe01e822b00fe1c343c18252854b052467b822b1b5207748cc429f9c1645ea05ec0bd1b75074614f8db0817b02ec0a48cf7017a36dc23981d10b7e173c6e082910412080c1158da9104e1852101c9d3029233dc3db8037001200fc01e88491b6a36a43dd85bb03ba1e0c8ba82028413052467b870521ba34a20e8c0bd1b6e02ec159814919ee096490a8da9007a08ac3db870d0f06371410e82bf251902f63ae85d504b2123494640bb9b5e02ec05e8dab054217542ed40bd9b7636bc05d807104b20d9c05e847708e237046dc82a50142039a05ecdaf1be636bc0e880bd1b5a0a4c6dd8ff5029233dc0318209017a36b40ed8db11b5e074406283e5054618cc1638dc104a20fba1b3c0bd1b5a0a4c0a48cf71b6236ec7fa8daf01760744031846f091612346df8dc104120a7e88e81ad1b49082604b9256817b052467b8209044e36a405e8dae841336ec7fa8daf017601c40e882591b620d9c8ce829f08de122c242848d1b5236fc6dc8dc103ae026495c829b2182181410443679b6236ec7fa8daf017601c40e8814919ee018c12c8dad012e0a4c878911b2182174c1b380e708de122c8988dbf0c0b44749528da486cf02841b388928ba736b404b8ff5029233dc03182a5054637046d983e520b50d9e2e485cd0c090a7e6dd8daf017601c40a48cf704b246748f384851b6a36e4063c03f0826307205dc0bb1b6e07440a48cf704b236ec7fa840d08e60a7c6dc918122061f540638dad013e464c6d58633093237048f7829b10a2479c1138da885ff0b6c5b98da4818f08d414f8db91b6e36ec05d825905fe36ac74780c70c090bfe0e8814919ee46043da910703b60a4c37c86331b6237041f29055054645ba14fc0bb04b202848c98dab1b6e052467b86331b8236ec14d8851044e36a431a8c2f017a0a7c35f82772afe080214fc14919ee0a6c42882271b5202f46d682ff1b7e36c4239840d1fea0744b0b8db5071e387c1b391ec817b0a7c96640bb9b6e07440a48cf7185e11bc3fc86bd2a0a18cc6e08dbb127e36ac747964d104a174c4e58db9090e36fc17f8dad017a02ec33349cb829233dc2068ff504b2460488187d5093a160c0e7493f84a211bc0a48cf7053621441138da904d636b40ed83ee90a3052467b8ff519ad2096ade90b305091fe6a82825103a211bc61786331b8218d435f826d04ee36b46d481d907dd1ede2068dc283a336ec3198dc10f6e36ac2e08db70b7e07441f08db908fa01c40a48cf704b23fd43fc829f233a0b1c245826b1b7e36a4113803d1b7a0fae20b858507d6370a3fcc6331b821edc6d585c11b6e16fc0e883e10c011f2623e84132cc1074620187b71b5618cc6e0829b04b201c420d8dbb1b6a1f248ce81d11b5a36fc04b87bc83a30964038919d029233dc01f8dbb1fea1edc6d5847703a2028407384e3054647b4786807c83a336ec23b8ff5029233dc12c8db91886430c1c8858308521f1c0e8911702b2556a3e4c48b090a36fc6dc80990f7b106c6da8dbd0806052467b8b9118611d568bf807e83f3089c0eb803d1b8607e43aa870c8f6f36ec2df92211b5a09643198dc105424a343db8db7029233dc74782ff1b7e121c30147b78542176a3bfd0a304391c7e239840523c51b4e6db8dab0da636a43bf871f1b811b4e14680691fea11bc68a8dc10912123c6dc8dbf01320e4c6ab90db000609640d68da5029233dcac387bb0f7a430438780830ff20564369477f8566375c6b342bf856637042448db9091e36fc6ab8393013201a47fa846f03ba07946d48dad0516436c6f381ad035e0afa2edc5db091a1d7686783a28bb7040412c928c828b09642458145054204049464145891630bc6d784e312ee36948f685db0e0a43bc10f821d05b60ab40a281ab1b6502fe00180bf104a369205fc7050ed61d746d990ef03564cb407480d1017e088c74d82e68ebb034490a8da904b20bbc111870903aa3a346d64745807a03a403f874384563c4a399c00302b247b48928db08e4708a414689d30006096488b911b010620a40ac91ed0da70b6c0ab43f393a6127214ecdb5007e105c1148c1d1b721c3c3eb870521de105c1148003090a0f846b68db5222636fc2718da523da0a7488a8887234d0a7606281a50ee6369a0a3cda503562e3a08bcdbd081e43a49758db305ea36948f681ab2c91031e15785cf2519030e1ca8b2c817f018c3848ecb1b5a36a404b8295007a42e205dc2eb1b61001e4bb821c8007000c6db8d5f1b760fcc14e8dc10e4602ec6df8b2f017e36ac0018db7022e369403280c7004600a40a495531aae33dc6d78fab000e1eec3de90c10e1e20a409e8082800f000c6db8d57053a370405d8dbf07e6052467b81171b4a031c0328147165e1c8c7d5848f000e369c018958707da36e400a8527018610fa1f9c29d1b8202fc6d580bb1b7e008c01481492aa633dc1148dae853b36ec05f8dab018e000c6db85c11aae484c64587ba828f02fc6d580031b6e045c6d280c7165e051c6e085c11d4a36cc1518daf1d4636ea0a3c0bf1b56045c6d280c702060ac41558db31b5a06ac16e87b6817f) (ReplayFast.packedGroup 6 0x61605d82e70292414467b408381760b9c074814919ee414404140c1822e36bc05e8da502922eec67b40bf817a369405d80e9029233dc04b8095018236b46d386a1218d004605d814919ee08a4789400b81763c4c005814919ee00441158229040636a40ee8daa802302ec074814919ee018c05e8da51b6606ac05f9105223643dc0c28dab05ba0824008929a83a3077405d80d10435061600580bd1b4a36cc0d5814919ee018c05d80e9017e201c38281d11b6a034499d81851b5102fe0058db3017a369405d80d1019a000c04b8099001a36b46dc80bf1b52077cacb8db50406074438290e104124cec6d5420985ba0842101c0bb01a2052467b8229043636aa0e8c0bb029233dc14f82e6817f002c05e8da51b66052467b822b017e36ac16e8888817f3ccc005cdb3017e36ac0e882031b6a000c04b8dad03ca02646dc80bb019a565c6d4800b05b602f46d281171b5e061438290ef2535061605d80d30309080e05d8f1303a202546d380991b72025c6d680bb05ce082486e81e50176034491083a3040508260a48cf7082602ec0698c2f0fa248846d885cb0d260bac33394b10a521104a7c41d1817a36940d580bb01d203440a48cf700c6201c8828705220636ec08b81d11b5e36d414f822b1b524ac490a82039b6e16fc38f41d1817a36940d5814919ee018c05d80e9100e1c1406980cd0196000c61781171b5e36c417582f702e636a40c2c7512b2236da0b9c1dd1cd9045e08080ba817f02ec05e8da5041636cc074800304b21a5442d830f1b4e0b3c0c740bd817604046de814919ee02f420b8dba817b02fc6db84e31b7e36f40a48cf71b5e02f46d580bb01d21c8c3ea8dbb08ea161424e40bf817e1c1486e8b5f1b5e02f46d5828d029233dc11490e1000636ec23983ed002a084416d82bd1b6102fe0a48cf71b5e02f46d58229017603a40018259017e055c0ac8b3d010502fe0a48cf71b5e02f46d58229017603a406680cb000630bc16d8695017e36fc26e8dbd081e1d1403f80831b5200fc10190391cda36d205fc28d029233dc11480bb08fe0b9c6ab87b7105200241868760817b000c12c80bd1a56055a05ec0bb01a230bc0a880bd1b6e137c27392a8817b05440ac8daf017603a4068814919ee02f438295c70f3902f60a881591b5e02ec07480d1029233dc86e8db102e64cec6d4822b2b8e02fc2df83f10902173c6e040bb822e36dc11e80bb091607446df40bb9b76045c6db8071029233dc05d80bd1b5608a44e98259041236cc8d98dad030a16fc87890e10e0a36f439991a4830b36ec08b8db7029233dc05d80bd1b5608a44e981851b7a47b420b80831ada0a720c2cdbb030a045c6db80bd1b5602ec0a48cf709c636f46df84170b0a1c8c3ea83f2841308f408b82091b6d08f66dd8185022e36dc03880bb017a36ac146814919ee08a44e9800304b208f46d682a51b6a00fc209829f22f61c1404c800d21c236e4108848505b646cc6d982dd1b620af46d242a5847a36b404f8dbb030a045c6db8071017602f46d5828d029233dc4e9806304b20e541529105013236e424291b301ce36cc1558619022e36dc04c8db9090a35b2152c23d1b5a027c6dd81171b6e01c405d8259054a0a9c20091b301ce36cc1558618854f446c0a48cf700c602ec4e98185017a36ac14681171b6e12146dc809922be1cfc11480e5047a36b412c82bf1b660a9c36083811e620b6c18f833d0422369c008842b030d0a9e05d80bd1b560a344e9814919ee018c0c281171b6e12146dc80990e4a1fec6dd848b054e36fa15fc0bb017a36ac14689d3029233dc0318185022e36dc2428db901321c943fd848b1b7e36ec2468dc10d8a0a9e2b18dbc847b36ec0c281171b6e02ec05e8dab051a052467b822913a6018c12c809703b6347c90b91050b7e45ac4159117053e36d41ca82a5256610046e080e5217608f430b83571f2a36ca152c14919ee02ec05e8dab08061c8a14fc03f0826370a104c1ab035e2fe2101c00304b205640ab82ed1b6106166dd899d1b7e02ec05e8dab051a274c0a48cf7045206140a38db3022e36dc038847708e237046dc80a10e61061608b8db709c6159209ec2db000609640ac813d1d31045e6dd83e3017602f46d5828d029233dc11489d304b233cc369840d08e6370408b8dad013e0aac073806d1b4a06144338202830b06ac14f8db2822f02f46d5814919ee02ec114828d08e610346798dc107c61b4c0ed81171b660ac4104829f1b4a1bc404e80a11b4e36e41c987230ede1f1c11e818508590a7e158800304b230bc0d281ad1b4e36fc04e80e70c624cc435f851d0321082605e8dab012e11cc0a48cf7081a02ec146822913a6080e0318faa822f02f46d581db012e11cc0a48cf7081a02ec146822913a6018c7d58473029233dc20680bb017a36ac1468229022e08443b090e10e0a3c24004830c822f06ac17f40bd8176274c0a48cf7017a0a2415782a71b8236b46dd8477040636dc20682bf1b52209c08b85bf0c29045e0a48cf70176274c05e8289055e37041538dad1b76080c6db840d057e36a423b8097022e36c2101c2031b7602f41578dc101ca02ec4e9814919ee56442ea8db507c21f246dc4203817a0abc6e080bb1b760a9c6d68097055a36cc14480d713a6052467b8403057e36a4152820307ca36da101c40308ee)))) (q (q (ReplayFast.packedGroup 6 0x11ec39a87fb0ac216147db4d8d8aae12ac6af84ed0d2213c46c684d501c635b26c6c4ab09aa357c2ab84f109da3f3c9458691269a1ad420d92050c6d362e1ca817d083a03f48258d6781c6073a6afc4ab029e05c40b484d525ee422c9ca8edf1cae06646fa8d5781f23a126a1c66b15a534ae02d90909a530a848fe4d21825e04cc02e9438931b19746e54185830a2634207840b080e36320c2c1851a4210542088d929a433fc420b8d88830b06147f94d1f9ea23f1a68ec2ad04413456355901a99f314fc1d884f71e4d33de28292ee8ee753cc8a0877299af193c1934cbb83824062645c78905c13226885909e98631a0c4614c2f867e4f24a2f4c1d9aba13b25fcc12d079a13525f4d22106812f9e092873c97774c7ca0d914e974f13e47264b91a59e41fa5c7c53b0306520a5bac54328292dce1fd8691095613a25b1c66b26d52d7e2a78592967b165ca4d4b318bd60f5a597c66d0b2e181c81d927c965b016495142f38cea0bca4e9d14129e5272e87d84ee830b06147fb4207a856081a4cec665059e0b440c7954093170f5c1ee80592061261e0c18bfa930b1a44277497182f6023a4b7c66d0cde2e9a4b5c6710d0e57dc333493f8c16307a49cc55309a1224e25692470cea49642b395250df657a408691d9072e13ac8658d5d266a0b3ca1883e091134dd41cf4867a5c231bc061943890a356f411082ad0681213e12681ee909311dc9c1477f86120c2c156877e9067060c1a890991dae570a415c59727f107062558fcf09a201741ed803107360e5427484ef038205b40ab884f2509209e84282e0904b0d3cae1423d869e08f23fcc6ab059620ca3e4c5790f7b12cc7bd47bb9036526a24cc47309311e762ca863f24ca17fa3bcc0c10cc256d20b2c06500c605923b9c5051e6d1d8618892288ebb08048b382048ea3380430147458a7e511a3a1c4ad086e580c26b45cf8b9e56c239fd09710ba1e443f794b9064d1cce0c78195037a14aa392cd8d088e362a391cdc71d711c7e02e93a907b9010e01c8043008a34fa37cc0d11ba51b4e55183b115491b16563812512c91a866a186da8c8b0d441b18b748c3311ec8e8460580c608a414690b88bb706d40e780d106f1176641086450b59174e08893a48b970d2c12382d727a5159646196412935158e37390188a5342248ea451d9eee4262246c10d03620642240c0f908df0154058442d8c825112215c6eb0d7d0fce30e83f18d1a52ba1f2c55b22790ef629a855b243214521b3c603050a1224957431b886e3e9a186c5a901810236028808c84d309a42d7430183863aea17fc24706960a1217dc55321990bde375901485e71bac87f42eb959e26cc507931f15a105360a682cf27190b9e30d9576857f0af42fe85ff0862090407342bd8c420bca153c3d112710a963229016853f1ad4236429d89563f3cafa84d1025a04ac1fe8d6521ad08f611a832484372b3410d823d2201096625a83fd09dd094e02d805102f908f630e821b8cf22b5210ac281050e1af42fc8468842718f4931421180623c3a107c1251581082e050848723f1082675882091c360584690420982be05746884203930a261c27b898a83a32e942ff41979b42368c3628d86830b26342098d9482e712ac9d74149aa220c520a3c60b014a151c3bc414586b62da209ec2470c05045e01a80c58b520934060c4370c0502fe2a2854117d102f6354866f299d02ee23a81af100d020e15891fe802304340c8400d92d625bc1ad836312e1002e02c9502800b10c47184003800602ec0808dd91b5d000e05e80bb01d2052467b8003001a0014173847508ee002c6df8dc11b56051c8ed8db2800b00446d7814919ee08a46d580111b5e000c0a48cf7000a2d8a008c003217a37ca006c0bb0202000c16d800d1b56031405e8da5017603a40a48cf71b5e08a48f690c6801b36ec005cd5f1b6e052467b847508ee36fc6e085d9028900160ee80bb01a2087495885cf1cee36da001c00b001a36ac00181970176052467b90b50e8636a2001c00d1b56002c00181591b620bbc1894003800a020c38687830e0a437405e8da5034a369c005800d1b56045c6d7800300220bec18080bf1b6e03046d48185017603a412940c181760b9c06880cd0196000c61781dd02e636d418d871e817f02ec17380bd1b4a06b46df814919ee30bc0a284db0bad004605d800501061c143b580bd1b4a06946d3800b001a36ac08b8daf01a2000c12c920b1b5a3a2c0ec8e8c800b002c0068dab002202f46d280bb01d2052467b80632172001401e90f51b520b6c0e840118006025c04a8202801b052467b8259018236a40eb80bb01d20344005801104121c14870821105b600343b581171b5e3a346d68213017a369405f9169041e06946d3400d818236a40eb801104121c148708211001602ec074814919ee018c09e800d100d08260608da9029233dc01e8011017a02ec07491ed00f5030605e814919ee47b406042039b4e06169058dac801b025c04a800d1b5a369c35082108183045c6d78011001602f46d280bb01a2052467b8259017e03040d281ad1b4e36fc17380830e0a1c3c87087d7030a36dc6798dc123b61b5416d837f21ce08520c2c0bb017a369417381ad1b7e06946d38011019a032c0a48cf7000630bc26d818504061dcc6da420380be0e5401a84e12071) (q (ReplayFast.packedGroup 6 0x32425989d913962afa4ecc0c913b22a4a500c55727c127660648a6d01921af41a5868106b62a0416595e30aae3bdc0bf8d5d2a3640bc3cb93b31be5272e2bc8c6f1bae28aa433c5d7061500961a580250d7a10dc43349c7882e3392433c4b32c064bda0f7c5792b5a1a3436d81bb0d41079e259954d0aee15ec77940258d6e1af41a580c9004a12cc268908b10ce14a4a1f841b03de25ac55e81e7152525ae34389cb203107be84584b30d2a57d4277810b1a41079e55f8a6d15020d5cb0f402589661af4aa6834b0d7650e41ea83c303ce3f3c0a480250b3e544482b81ee852b0a6414a8f4883df0914abf80c309de261432f81ee83cf0d2c8458ddd03990526259954d1f9e37746df80df81be4b72064c96b211612cc1a586bd0a521adc064896b1bd2584c6ec954d0d7613446ee83d50b7616dc1e181491c9a155c2bb857b1286387ca8894e10cce00d46908dc503d6079c277957f02d6183c7798c01138e50a44de49c793b2271caf18a009c9b12cc77b8d5d09d5387e1a586bd12d6032434a84b30cbe377406f869109a20f0caa681ef1b7e073270dc70904460abcabf41ef8b6e16ec12281ef2b6255fa0a4c4b30d7a13441e185b707aa1adc1a58ddd0a5237a4b098dd92a9a1aec87d84eb12860522705c65f09dd37a6b0984b30d0e1e647e7901907aa0f0c29490fd0bc213aca7a84ee92d703242f580c912d637a42f68567133137a6259834b0d7a3bdc2958d5d09e213b41ce84850bda412a1f7c48307dd375e2fa852a92d70324357834b12d62a7c4dd85ed0d6e1aec35e859b14562ba45468357155e177c572867f1bae155c2b38adb092a55626ebcae5151a0d5c2598ef70a5605fc6ae83e11fd629e4ae1878729b525ae06485ed12d537461ab8858945712cc2bc92c90d1a1b6c9dd81bb16ad25ae1a586bd0d6e1a7c41c8843201a20142598dd312d63bdc2958d5d087a13aa4b5c6af0aae159c2c48733950e2a6496f8adc819337a439985770ace15e44a184b30d7a55342bd86b70696181c77980c923aa155c4b58a89145605445708ae31ba22b5a515c6b71bae382c1a58a29262925ae09d8607245225ac5148ae3151229d4165906c945328a4515496b88820bb44b585f50c6d1cce3998de90aee12cc35e954d0af6159c2bc89431de603248ea86b7087a384c27784010c3618da709c6910d0e17ca705cc09171a578c59547339bd215dc25986bd2a9a15ec2b3857912863bcc2ab86070e65380e35b86368e6717c435b87330c6d250e06f92d48e67183c571942915c103266f4857b0aee15e42b380c90c0e110425986bd06963ff46ae873316ae00c48e58e030696357425991bd0aee15ec5ab86bd0ace15e47fe873300623814011802f2a9a3bcc1a58b571aba451435b936301fa0344a6b8637084608744a184e1061d380e70292ed0d76380a702c6bb0d0e17c4701c5d109dd37a622084b30d7a55341a58ef70a563574278902f129a13b4940839d090a25ac348904b1bd2181c701834b1aba13c48ec81b1128718841a58d5d1de6063c017801d0446081418a841f180205f410489429c070d2c6ae902f1be71adc9e085fe9bd30d2c35e84931ded0326259834b019215e4ad68de78d1a3072064c6bd0696422c22084b30a5250fc2688de70aae03226f3c6bd06963bdc6ae8de5883613c26eec4932a4937662bc8c6f2b5a1a346ae862924fd375e5718dd38c3a31ba6e8ca9b0ee6258a064c607088212cc35e834b211614a4a1f80c91ba217c45704dd186962a2454d8dcb86ae4f5a064c60715c502063058607010211342228de91c0634146f28ddd053203226e2c66300e2540c0f58f030bfd370e39985309b8304640ca4dbf825604b401a4b758c0e2dd229ec53d283d249e33a8926886710cc8d54dbd8696548a6ddc477296136e62a0819c9b6f110c6cf4db588e6394a6d9c6e31d8936c6139908c8b4b154ca5d42498b4a09226d7c0eb2b8936b601c95669b5705bcae04da98546537a0aec15d2b1d369e03795889b4b1a34b0e4da1812637426cec4ab2bd1364e04d96109b1b1a9c9f54b61a5e62d826c5c4051b39357e37391dc920311dca54471381da1c4a3fdc53d28e918162a694e68a6f1a54a6a42438a6e48c20f2c2d1289d04e699389008083155c0ac84ab2bd604e40f282431cd23f3c26a908b25161af43fd8fe7013211ec6ab8e050082066477593970362064c75a84f109da25341a081ad0d22362c7f6870902f64d340778f6b1b0e18147cd47fb8aae4ab480e80d301c613c474293951c0a0664775424382ee3ee20f2c5572bd612ac0ac878d0aa624e497b83d120920efc86593350256361c2758eb509da3f9c29586911fda11ec246903f256603cc7758fef25ae0a6c14b8f6b03ca3e2209cc557095605646af84f109da1a4409c84410f1a154c49c92f707c24124902839502ee14ac7fd904b091a034c0718e71039e35cc7568fb71dbe160c0798417092e3c2c8ef41398aae357c27891d9095605646c68177025a090c87581c70a9e164c0e283950ff65534296813924e61adc6c942439b1a04ac09681770aae357caf581590485364e12694688487155c25584ed0d22253481784f123b248d43fd91572872152c1f49363072a3be412180d1254213ac1e5824d044208040f747fb8aae13c4246901d1ce23b7c7568fb523be) (ReplayFast.packedGroup 6 0x39ba500c44714012d2e0928a82940311c4365499d804a0d2c06485570ae215bc2b6819315422b544788969151e23bc476853b098e060c5658d9d24b21be40e4812f023e415c8fe837f1df603a4081883321323a1c76e8eeb0e8e0a3c1aa907121e611c428b47338b9235b20f3c34f2525052656a84c712d1032635e86b70b2502fe4b381251591009635b86bd266e0092020cddd24b100961a581e7004a02fc34a80c900820524399854116c525ce1ad894386ae299a399c149069600940f380bf0d2a0324020869115b22a1c53995fb136905261a58dc515ba0d2c6e28aa10d7a0d2c01281e71b8a02fc34a80c900820524388d513151d0526335837b1542527c66892e5062d01066e28ae915b62c1c3538dc506f6143c020949f153d01066668a9f14f20c5c02095e2819302fc34a869103ce0d2c01280c9029117a653e883f14d103266e280c90d4e4dc4399949f160e1c442f44733953e17a427b8a9482930d2c01281e71b8a02fc348869501921a9c9b88a9915862bc42a2917081932b7457493712a4e2a842a08ec322e213dc58d40bf83ce0d2c6e2802509661af4500852d0aae02fc0648ae926e2371456e8a8f15961504355947c819302fc35e84b3140214b40f3834b004a03240a48dc50cd6155c56e8a8f12d2150435586398a0a49a20a4c34b004a079c35e8a0123aa12cc29680bf019237144a18149154219ac1a58add151e29ec2a086ab06a245c2064cdc515d102fe35e84b3140214b42ab91d503ce0d2c6e28025019202fc54f863912862b6c399814914f2215e2ab95e28e67422c2598d21021613bc54685410d7a0d5c4b38503155e584c1fd93b529422b920a4d08b09661af4268805d072e553435d95110b52052231cc6bd096614b42ab81e70696009454683570c721ccc0f394368c7318e483f8c8915b51cce3538732817f1af4259852d03ce2a7c1a5802503ce155c9b886a7017e1adc42b8b83133a2d5242bc34b09661af4aa6802503ce37142ab885712862b6c9b886a7017e207442e934b100215ec2bb86b7174e13d460e8af712e62d2c0a891bd16c2183c9cd4c1da6e21a9c05f8357133b51e430780bf26e2495468a4857a6e21a9c05f8733a4d22b6a064c6bd096628042968557004a19ac1a58dc50d4e1ccc42b80c9103a2174979860f0af615dcaa686b712864e6a42bc733069629f44ce87330d7a12cc500852d23aa0d2c6e280250d7630742828943211613441cb805d096614b42ab954d12ae15040a4885706c616a4a888a68983b267401285e8933b2a64399c6bd096628042968557069637144ce93730e65267635e84b3140214b42bd855723aa0d2c6e280250d7626741ab854110ad267633586a709665534455854110ae2074934834f06b6200442e850509ee299c6ec8955150657d4095812d0f320e744ce803516f7428c8764a0186960094500914516f630746eb8b629bb31ccc84f84f721162a0a6ebc5410a8a422c5614c1d8696371460e854115b930761a58dc5151e00945bd866b06963714355881d100228048a2855715ba427c27b908b15952f1605182b305012dee1a581e71b8a2ba41a58a01228a155c0bf81e7004a2dea254c3570d4e212c2548b81a1f2190ca8d4b7ba1161a9c9b880bf103a212c42e90f9151a2d4e54f8af586ae28aea90951a94030d2c6ae8c5e939719ec57a48679e620a0231dc6bb10cd17be1a895c28bd315049ad41e7869617a46e281e68bd31a1c25995250ace30720f3c6b70d7a0d2c0f389cb004a17a45a98a81151e2a0c54386a7145617c453f45e98d6e1af44e5942f0d5617a42f885ef2bc21e84a798abf156228ac56e45ef8d562b2c1ab94f322e21e843cf86390c761e44806907f1402546a2f4ca9315322a543378823102228ac54885ef0bd22a6c4158a9c94575784400849509ea16324e5c68709661e647e790191bd225ac29481c1090a0fec6b645cda01a481a0f3c34b03cd10ce331877e83cf17940f34203896628aa0f3c6bd0be210bc2198687096610042778d5d2b6903262a28b80804b079c2f881e71bae159c2ab834b1396371401280c9096617346ec8abd178a080c0a891bd17be37cc5bb84f716f537ce34d8839201a2a0496f8abe978b13fc5e245cd9bae15ec2bb834b13961a5425986bb2b6a10dc6f98d5d09de1af46b6846483cf375c2b3834b1396371434a84b30d7a1adc4a18e0502a213bc70f91d507c217340f386369c3f15ec2bb869509661aec5ab839f0ba138166eb8567039937ce25985a12b6a2d5c9414de78d2e17ca6ecca9315022afc6e88abc8baf1aec2eb830e9baf272c259834b0d7a3bdc6ae92809b8b1af44ec4483890604e24e9c9d31e6d28ae726852a9397272c6e28fa914e60d2c0128a2b1bae371435e89cb085e10cc2598a6f14ce10dc7bd95b506ae370c2ab8d5d0232381453c84f710b137166eb8a2b139610bc35e834b086612cc21b8f7b2b6a370c59f85571aba371408c934b1c0a217c41e8a8b27c62a326ebca2b13960d2c2598a6914fa56d46e2c681069635740bf86bd086612cc35b8363107e1e5c43288310d92155c307852b1c9a13c431b841b04f611b2515c9cb085e1af41a58433004a276435784b30f7a155c2b3857b2b6a35745ab8e0515d22b2c53d8add09ee19f49de49d9896615e46f392c893971adc35d86bd0696))) (q (ReplayFast.packedGroup 6 0x1a541a586bd0d7607140a881c7086600641568665129a13bc2b7856d15ee039c042817c80330064011806b13390ab67d08c05055a242e948837e8867054434a84ab1b3a496498592dd02561cfc2d184328e7f2fac942812f121a359218bc23517250afea7a92fe817b009454b834b14fa060c29d86b70d761af405e890b153e5554550930b24b2367448e873f025e04345f5831706f60afa39fc8b5116255545508d9d16be155c39f836314d257d45ca9284923b49646ce90570cb64c2c25584ed25fe1cce2b68732921b0e54afa490ba61612ac343934712d643ec20d839509da1794a7a40bd8192048405e8a9512162a7c27f89569217255c27e85f1152124262a281830946243215fc9091dbd02f62b78aa106960afc0ac890b153e4d1c0bb817102f629f4128802502421adc1a58571130a064c2ab858301792436aca95c2817b2a545348363121a12fc54b8183017a4a247748d2f08a6271a486ce2d1cce387468991e1082e358c39a490b8aae0d2ca0e931492130d8c53442bf8d6e0d2c2b78571130e0afa2e4c1830a761cfa15fc5710ade15b40e38af706960a5c0128193116a039c2e480e702a2090416e8435057e2416330866325fe16842d4811d080200d447ec0ad0792409a2e4c1510d2a00942f0824105bb180c300866304a70abc87641218696009409081c50d6e1af42c992910ada071c16e8761052e094c2e4855715422a7c495860f10cf0b0c31b45e1a03a53e427745c983263a54073820b11fa2424485890d206224740c1935b120a3bec2228ef4852f054434a806f00e20374277837f0cca43b2129c121038a1adc35e8593252215b40e382dd069600940c985e1160e2bdc0a8855702b2094c0bd85c906fe039c4788357052e39a22e4c6b70b9209b49af45c98242071435e92910d6e164c2b681c705ba17841a58025160e2bdc12985c905860a2406b86bd02f607140c9815105b6071c0ac8e030d9e2c7c1aa8b4b16aa0c8c7278ea11ac23e444338f4c96ab3a1c69b8ed51a6a08a48634b4b9dba0c8c7c14b1f9dd63fb47348eb51f36361c7b5886781e600ec11490c48b931adc157918684a704840e286b70d7a164c948856d038e0b741a58b0715ee054434a817d163e02142779465055a2632042c08500420fdc045408582a20d2c2e48253010a0134a7a8219060a36a44334b1f82a21a540e3837f01ce51945f8802d1d0213ba583c1510d2a367492c930b25ba57d40bb83950b920dfcac88bf08bc3048416e81510d6e1af40e385930ada4a440e2834b0bc205dc5298af71b3a4c2cafa83950b9222bc07345c981ae35942e44af7869605dc5298af71b520dfc79882ad180a0b4c3dc92b705012bde0bb81510d7654ec5f88beb1b4e04dc3dc92b7003634a414045e182420b740a886b70ec200941a586bd2522164c2ab81c50326056412885e1151e261c583860f15ee3b1c77d8fed23c206641ae872d1c2a441c13a827d1f222c7c7a34b07951e24ac5464af784a2380c136827b04ee368457b8477160e2d2c0cc8dcc969747840cc872d246e37ac6ef910706ba2c7e0ec9152960f3bac7438dd506be0d7408280ef21a12bde70b81991dfd261e6d493cb06fd17860a881591c6a388c73d8095034a478487b90450bc236a41bf8e5505120ac407a92d708ee39fa2f0c1511c4601940ac8e690bc2346c0bd8e608bc31c2c07992c52c4a416c73a8e6f018639fa16ec1210d7a1adc2c9856d0aae4a441a58025038a064c0ac86bb130a261c9a3817702e205ec92c8af705ba2a3caf18a6685bb155c583829714f60d447758fed1d6a361c8f080f30076411438592c500fa58947f184031fba136c6b683950bc217448da83dc852f0d5ca798eeb1fda3ad46c387a10f3e025408382dd01e61e4480686cd20fe11dc32190d1052e0c92583ce351cd20d5c1a8818316412bde0c98a7d154229a41b18eeb1fda361c1b18681059641b483f91e110ba41143c8870b258a0c94b128fe3046a3f7406187330bfd261e35b81c5130a1af42c985572522064c4c38a7d160e2be457b867912564fbc8ae4b07abc62a3a4c3cb07163e0d449bc8eeb2aea261a58fcb0714f637441ab8b1f03063baa583ca691542403c54f499d826e05f24c2d18523e91bd6830965a8b931a548728c82844703ac9224121824249646ce812f021e042c014802f04224b6498584ab133a1b041a586bd0d6e1be42c985570ae215b48fe927306fe03f42e48d6d044625ac96d860f0d2a24ac18b8b071f71172625589270b922612111c5930ada49646ce812f021600bc98584ab1ada25ac96d8695062e088c7e98d7d1f923f5c7b08cf31f2d0b760d381a51d6904864ce86c1004a04cc06485710ada048403684e305ba39d4034834b032638d403682510df2072481a8e9506fe39ec07481011a3648dc00184731caa00e40d3828f14021b2c5aa8e7885bb0d2c0c981330d821be474a8b4b06fe48da13cc20f12bd04861a580c90ae22674360812129ae0722090c34b004a03242b881930ada04cc4ce8251039203a407e80f9020248dc5a58e351c46395468d8121051e392416e822904f21bd25a5c97706ae2a5c4ab84c7152925de5a5895482431aec71a8e231caa39ec68d8003034e01941478039140239e45aa91110d96211c73f84730e2a39d487b897702412d56220844f255a) (q (ReplayFast.packedGroup 6 0xd2c53e8007150e0094542808114ce1a540908b590d6e032454485df151619ec9de929304ef155c2ad834f0db62a3a064c34b004a001c5ac86bd02422a1c5428a8312ee0204533815104ee181c54086b708da09ec06442778d5219aca0b882124d20ebc41e855714fe426c27883fb15150326064863682431af41a58007023e3f3c13b8a828193183c30e94fb151d0206003834b01020484064827789ee2a1a064c34b010229f400386b701922a1a090c6bd0696020408f8fcf1505032616d900726f24eb4421834f151e2014afe868d213e155c35040bd878e54ca040c00704a6047c35e80811f9e328c54a4081804a094c54b81830cfa1a6441d87912b8620fc1a783f31541008e561855b1581001e012834b017a001c01180c90242020413b420f8d7a1adc42b859281030a0435b8081023e49641a8820f15aa060c14cc78f2b85083e1a8858323421e4410795c2852f122421f420f859619f49618183041e31b4af1848324550a0608f925906a21adc35e8ad31592534c48442778192048435b834b000e0204011802504ee2ba45698183107e1e543a685e084ef032405e812104a70d44b0f4121869602f435b80070102008c0648a8f2c462a32064c0bd000e0d2c012802314ce1adc0408a7b06ae03242ab8a710b9229e2042c4250c01020634680848047001c1a586b70d0e008c0408a7b010b15bc36d81b50d4102060118007017a00941a5808106a24d1c35b8313038a26147328ad5137a060cae187930f12528c2f28ae68103008c1a580c90ade2a3a021c40f045d008e35e86b729a6001c9a3802322424962011c0bd2bc6001c05e834b12860d2c00380bd004a299c5388a6f0306128c29d85150fea1fcc3cb88631455001e09080070bca0d2c35e86b70b264a442b889870046010c26080230d7a1adc94880070b260d2c2b888f10ada0a5c0e3808501cd010e34a84ab1b3a496496e905725b60ff42eb88f11ac9008e01180bd0d7a1adc2c98557000e179401294f30f421e7c3c8900d25be1dfc5a9400780461a5405e86bd0d761adc003815102aa054c2c984330aae15bc26e84e324b2010c16286372232183c04093470be217ac17686670bea169c4c5818515620d5cab986cc81031adc02182c50c6e183c35e800702a204842c98153086649642ab8023017a00942608625285202fa021c00702a205540e440078d2a03242b8856d000e4c2c6b692da800f1adc35e834b024209dc37c88fd1cca04cc04080230d2a02f401282510b26094c0e491190aae15b40388007019603a407c8101061e18dc1648663055a35b43078603046a09c48a5828105ba000c021829906aa0d4c1578d191a1e345c684847110b50abe031815f1c22280471042999a26057c70e42818306265213bc0810192155c2b786b70ec2008c05e80250efe060c6e58ad484a71a54278825309dd020634a808109e213bc2b882538ade15b4332834b0d6e261c187825305420b14946425380de1adc31b82af242a3a549108280810302041be8d6d2615020635b89010696009434a80c90ae215bc2ab837d00e2008c05e82990102072492594d702020c3c31b82c90cc60ab43078603046a452c16e408185322404064856f0ae20df4038834b0d6e020431b825305620dfa129c37d1ada071c0ac811f12020d2c01280c90ae2064c2b78071004602f41288bf102f609dc1ab88f104a509de7748ee51a5e3b644828ed081031adc3b09371038e0d2c0128571032615bc2ab8023017a09b413d82771b520b0c7798bf10416006c478891b24a240ac1ab863b0952020455e4299824224041a58025019215c40c9856f06fa01c401182db017a094414c81c715ee35b4717890b1b523bcc716835711e1242e7138e3302b201c435b86371c522414685817b083e3aa41824905851a03d4b12822925c50a661a581c9223204cc07494d70202342c70c8e291c4e38b40af822905320d5486349018d6e001c161940e800f1aec00380c886fb1af435b837c91fb06d4485477f83062b4a367c37f2a8518ee1c39141226d18961ab83870f421e7c3a4900d212e178684c8ad2898315bc4b48acb09fe2ba216ed4111595008e1a586b70d761af409080230ec20b7426085f112aa2a0c27e8a7e89831d849a386950956367492c930b25ba43ec276896b0422106c2b68d650ba110ce0998d9d025d0b761a588ae80470d2c4578022819b0904300406b8062008409b4023819215bc035834b0046033414b81c88047008c16e81c70639094e0e4815101ce0d2c01281930d2a1af412942dd804601ac0e4817702a203242b680e7069600940c986950d7a10cc1a7825384820b742f08435120a17fc31682530cca0ab427742538d9e094a219c0c9017a15bc1c3879f201a01ac2b6855706961adc77986370c1e1b3454742ad8d2a17841ce83e111fa3592042c6b71de6189431b406b8046071418e4023804615c40aa894d0981008e011869506961af435d86b70b2615bc529806b0956367492c930b042204bc39f8d650216552c31d877e80d71adc35e80230242164c2b7834b004a064c128813312ee38ac04a91191a22018c72f81c901e6105ca6b80f90202395c0018e51034e0a3c01c8a011cba01ac1388e4b04761dbc883911722be01f4239820909c6396a035ce5100c6094471c8281045617e44808e628047) (ReplayFast.packedGroup 6 0x60c54f800715b60ef4224d1a1088b1e443f783270c9e20ba219c1bd03250ef65468a9f069e0d5c75d8ae886ab109459f43538d6e0a663b081cc85030d4414c425384ea09f42de90b70c0508f625584d12bea57ac10ac39529e905262558fcf2bea36fc1ca84d08243085431b408195d62d32011c0810cd6001c012834b0d7a1aec35b94490242008c5438a7d11562a1445786a902922a0c2558fcf025613441d4823d0a0229fc753961307762a045448dbf0c0e338c40e86b115161e843a7869107160684695921b178908f611e838726f21e945338805033e57aa11ec8af11560d3c11e8a6706b6401c54788430d1a090e36d8805033f155c84f414989ee0524788909f21561f8c2ab8a8f0f4e1a341404023800e0094a2480810cd61af43558023159a060c1218ac30946094c1a987470fb2212c0cf84c9014611542368ab686a71af40128007010204840118a990486094c5668ac30946060ca24866b20e243e475785150bde10942ab8a7306a620ec3a4923d033e028c226846b156d0d4e1aa835327410d5634b899921363cdc56c934515b90d4e1fd835284a72b3456184a303061aaca24866b075213243ec87e30fc241c43a7884d1d5e067c212844d014611a455b4243800e00940118acd0306235454c88d10242512435e86bb09563f3c09584d1025a090c129883b06aa1cfc83e8a7286ab235446885a306a74f8c56c42538f221fbcae1832714e6193c9218f4484872354468834f06a208f453940238242001c01294490d2e020435e86bb00462a5c1a982530aae189456a868d06aa2a9c280824286ab12ac26883a91f9e233446486ab0cd63a9cb0983bb156a2b3c6df8ce30c0e2b448b881e506a229c2129d5eb04a629c21a9c02500462a5c003944910b6274c1de40238242001c012944901021adc011423d825a12ac34a95f50e7e0e543318b7b1b7d008e0c186ab0cd6426428e874b0e8e1d3c3a6883d0fba41c487c88090f4a05240118a95047a155c2ad95eb154229a434688250db508f62c485170b16140422294b68047060ca798387069e0d4401185570479008e01195eb1dce29ea011ca6f27b6008a11ec56f0a290486003802528920204335834b0d6e04844aa886d10e2257c4b089570d56060ca28851d0e8e1d3c3a6907110121e94a798387071625a41a7835506a61a3436d8557213e145c2c58501088a11c49c14121800e00941a586b7047a2a1c53e8a850a0a04843d18803070e427c855834f0aae3b9c54741218696001c11e8a870a0a29f40128a85010220f439c87dd200e1a640b1924f024219ec09d8a83151612ac8de423d800e0094a2480810d6e08f454c8acd1066060c84c8a730e8e1d3434a907121f21e941c394f3069e2b7436d85570a2a145c3278425065608d47d3423d800e0094a2480810a0a08f454b8773077b1bfc56a423d8a0a42649c9874a829313dc92641438c5238c2094d4710ffe427a064c0fd2371020600381cd02921e4c0a8834b004a050c00386970f1e266434a80c90102512435e86b7048604a47714143832a046c01885d68253060c0ac8e8702f604140a18d370e5a00ec3948129094608f454c83bd0f2a2a8211ec18313a608f43ca8adc847b060c35587950479090ea248a97159a274c2198ad4847b498c34f883b0e921f6c3f7892d1d5e090c1d48449084a2afc6dc80a308d505263c78025047a120c0a482788907001c3c7823d097e1e4c34a80252892032454a895d0ee614142198aca8293001c3c7823d097e1e4c34a80252892032434b9353024a255c2418433029112fe561812512c108f63c9878f000e0094a2480c90d6e20fc42d85c911d62b0c25f818311fa4f8c56c83fb27421a6c2ab86430a2a41cc11e48fd8d2a20ec42087910fde205c28a855727421b6c36b83e307f60d3c3078ad9064e19ec32685c291d713dc54a88eb069e187495548eb83060e1c3d087a30f2220f49f3832690b72b3427b8ac08b93216c27b8a9500472b2c1ab80230b91216e54c84c115b920fe3c780070192009442d8ac315322b3441f89d315b9216e064802510b623ac54b89d315a923ae01280c90f1e23f44758aa103063acc12148eb804a03243c788fd000e5124128848311d6049c0c1869f252620ec421884506a60d543a487ef100a1e9c0ce8eaf0b1a0e2c0768a0091fb2b0454a84831595216e3c986950f1e001c012944910b620fc2198a9490b71e4c34a8007004a51242198a96907f1e4c0a88695000e0094a2480c90d6e060c3cac4a30d3e20ec3c887ef0a2a3abc2ab84250db640bc1a78329046a180a3c9c0810f1e29bc0128a71000e29a453980c9030613dc25183bd14f61a34a2484328f1f047c35e8fce8dff1a3421945d78d2a37040c9939701c606f4a7281bb0bae1002366cd65006a16a494245e18036575a2b7c6410d3513061ab863a89531bfc29e423d8d6e18a4955823d2c11120e2ad8dd088671a7c42188050d6e4a4ca3b858886fb03bc50042af8b36199a156c34f07e5032608f86bd1f9e032213bc803107a4022090c34b004a001c5ac8a8714ce2a144aa8695069604845458cf70aae156c9a28a8e82430d2c53f86b7227209dc98440c982420d2c53e8025000e2d6404086b714ce1a545438a851506128c06483a9098a1f8c3ed87a71002427c8558557151e0a0677086da8193)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29fc5828af7154d2c161d8860725fa2ab257bc4a327fa155c4059071294d23d67d388f52af9297e2f98a5380324d1475d81c30c461a2c37185a1167e2e4cafc901d23661db41628636945718c4af844bb8b3619cc9788a2b0cba18c425d4a2b803210dc2cd8603049a56d44ef9069066e0f4c1e09078822f41a41df83d1022d280633182cf23b617fa4efc0192b6a06347bd8437067a1d443008731015234c24e3c247288604f24cec3d5252a135a05ac0b524d6015ca9946498d4e192455844bb803249842cd88e5097641a2324c649132b1b8c6e944bb81820f4c1268333097526365d594bd177d262e75d832f172524e62a4856b0cc2196c29585f51229045e00c83db2b6a063408b433b922e199a157c0190d0a152c256812d248e19d43c782af0cce14c419d8db2855f00642a584ad09a2491c33a8397086e517c157943e922f006470049158ad64622472c54d0d7d1926371861d0c921e8c92a89148c931aa430e88e50c9218f441e87890d362ed483b85e5069e0dbc4ef8bb320f62c2a48ac6a916d60ab41c248f58b4e5682476c57926cd23963558a7e91bf15e427648d7a126163245ec53b29051e361df893882231204097813302221e3245cc33d03251c963928cfe916335342e08d88911710247b7438f871e0eca43fc6651c1521f61128c1890ef152421540df8a9640ca038c6b50c6d006600c8d0080df43843828f0880db11cc1f6402784ba45c200cc0df00320c44472887701be01c4037806d09e21a5401385570cca0c3c1a7931510f921de43b88de90fb037c45893e3108a1e9c1c3834f11da21e63478db290ef179c45c40df81be22e243ac6a92aad21be1a791d283a7181c67c40dfa392006206ec6070b2e4fda013c07100da54f200cc8b9004e356c06e801910fe21dc06f854f1d4e4c2c97c961310ea0ea443c887c81bf356c06e801901be21da00cc1d310de006445c854f2c263a9c3cc92f911ae22f41d48ce311bd21be01388e481bb356c43784bd003301b400c402780de01b4013898d2ad6509c8128a5281b7262c79240279162037406d85f1204a0e0447a85e5004e0d6c48b4027804e01bc48a912d111523d62f888f49317170479649858dd618da4b5d2f10cc23dea4a1c22b1aa9247612683469237199c19f95d2921b17f430182ab2ba5242e1658a7292130ddc62748c386a2230c91993e29203111c42348fd800e0a1a475c04f0115234604e936e91931dcc52248af890a57da007d649001e414a291c523090e53e2455c34b0681216e34a84ef25fe199442d48718cda19bc5f6486d88e2111c24b9149014d216ea42935c907f36fc26a44bb8cce12e625d84b9006920ce27884b30b011c8e6e387231b92113c760482f836a073a413c4770939209637385e5038120262a486e9266d1ffe09e84891da51fc602b820485271a9c3558b6483b7076c14982388fc716a412285fe8fbb0d2c12382828fb3027c9a147b1812a44ba3cac1bb06762d5a3c9cb9f17920ebc5ec478f8b4e16a46df47878cea3c7215fc2bf205d1dce27d84f7147d1d2e5b18ada8e7f26f439cc1f514311bfe37186368ddb1a9c5974625877218122ebd04723c1172604b828b2209162e123957e84d3182415c81f504d115be2348e4708c914f629e8bdb0c16297a29ec6090c0e292a28ec6332afd145e24492ac89e7165c93e44c7886e38c225fd3af0cc23f12241c67f0ab641fa235c827070d0ef627c84c686a70ef41a9948f15850ef64ac896109ea257208dc6a90d562a12012c1830bdd008e1a886ed2945001e35b86bd077a008c0e0834b004a046c1c4800708d62a1c5428a830be229fc27a84a30bd62a2429e87e30fb61e9c400838721560d3c1f98a8e88d71adc1de80230696009408d838903062b44235876114e226cc1a892c1294507062f885eb038111ae00381cc87132a5c0c18a7c8237008c1de800702361adc2ab86870be21aec0e69229089a54bc4a6902f07c20e7c78185fc86a7140c27c8aa4824317bc3c394a28237008c2f883bd000e00941a586bd0d6e0e2408d85eb159e07045558ac509ea04a208dc34b004a001c1de8023071217c434386bd0d6e16ac0e08121023607343b08efd090613d425f411b832a064c9cb811b0062038c20084f282430ef4011834b004a001c1c480230be21adc35e83bd0b560704343800706961aec914812106a653d41d0829926e90d4e35b868708d613bc2928353090612fc27a83af1ddd12fe5418a95050229ba241ca7f15220a04535446b889a48a222ac76112b104861a586bb024212d43d88399072a524a090c3d7000e1adc1ee80ad00be06dc9a68120889b05c40e641c18d0e12ac3cc896b203243ec22681c087131adc35e85f10d0e512454c8a87159a2aa456c86ab0bd62b5c5978ab7071212ac3cc896b203243ec226c3bf2a890e2656184a3075e14543f887f50fba1e5c26485ef097e1d845394023877a008c35b8025000e2a7c1a58a8d15a6060c2268ad315b6115422287a110ba0e2415986370c1e18745828ae888ab0d3c1ab83f315d1113600385570d6e008c0128ad315b6156c574868d0db60d3c54f9449089a46820b9c173133111361a58a8d03061e443f783270652193c11a8519084a3e9a1dec023000e00942f28adb15a60ef42ab855b268a2ba21dec0230bca0d2c546802515a6) (ReplayFast.packedGroup 6 0x134c26883bf177d13662a984af09622efc1e884d896671534698852b015212e23f8c27f0fe20a0a589c4ff09f6256257dc6790a6a156c8334207895a081a575cb91070d290e2b39274840f19d41034a398d4e42b24c5c3fb2be925fe1a59562922b4e749f794c4922712d45d548f58a8a151c5cb48bd887a04f2222c3632aa2156c0c1844510b919463288aae90a7159c62f465182520204322863b152119160948ab0865b10f42fe42e9a47a20ea157c62b0c5a039a040c08115f602043228b32810302041a88aeb162507be02f8fe483830a0c81c87f08253067c34286e3025219d40f782af06de0b3c83b8ebb0956070435e945a855f067c3428d5f033e04a417481ef055e422a174c1ef033e1b8c09485e52aaa070435e8b49065a2aac55482e9152118e633688fa865b07bc094819f0bca1b8c0e085530d0a22f2174c5410cda192435887a7071626b415c8a0883df067c09481ef0d0a19d42b184ab1b4a36cc17482f1277619442e892fe83df04a437181ef065a04a40cf834d05f618e2196c129033e0cb42f286e311ea2a4433686850c922a8c3038853069e36ca47ac553038118e6342861d1b664ff40e1837908930aa447a43f18c3a48ec57b432d800e067c30e93fd0aae1a146d9834f16de04a43718915176e2d1caf88bb1030611220cfcaaf1522067c51c8b4906960cb430483f11316290a1f8c61d0dc619ec92a937c865b067c51c8b4906961af409486390cea244c4bf8a410c162e7430e8f2f09560fc47e7832d0be64b9c5df4b498dc604a43c395f116922d1422a4b498dc604a4af88787173a182c5208b458d1a22f251cc9150cd628e4324867b15522c2e2a0913e947319245548b6d1559067e54886e302522aac0cf8b0b14721152585c6070dc62324551419f82522c2c5a486e30cea0d345cd866b0c92207441d93e30cd62d140cf854b13b12d2658581290cd619d4324834d19120bdc641881d10764f8c0cf8a7e961704a45858c1d0dc62d2400395f0969319ac324881d10764f8c5a2819f8c92067a5a2c649168a2d245b6d0a7293d2c2e0948c8916da2c2c6414b6d8c9219ac40e883b025232249f18a7f033f2a9c0cf8aac94730d343c348c9800e1e1a31ccaaf122a307431c89150dc604a45d78b6f16da141446486091472001c5194baf8c72245437181290cea1a345558bb91de2152c2a988bc973714cc35f4a398c0e1e1c5b348c98cd61924ad394450aae19ec33e88c8917b1b8c45e4639955e245437181290c72150429d8b9b175e37143c34639922a04a45558a910dc62ee434680070c721e1c51c4bb98d1a18e43048a3f07e60d3c98446398cd61b8c324881d22e220ec1a793e31d761b6c5dc85570c711fb63f68518991312b484584932b65320e29d8547173130bea2d92aa983b15045544b9b8a8e15045cd4c1981a2408a36fc68b0c521b7a602c0d301c607222bec57d01cd112e2258c05088e110c6fb4c059f7e113c6fd47258e4a365c221844f1a05112e6fe8fcb08963f0248ad55502511f66ac284ee82532a9454887d902522aac2f289ad1b4a1a145568bbb12292f660fa931f0572297e40a876920012456a9486e30c3a48ec6d9837314be039a3eccb071332245200cc0190fb1234600c88d090b7006442d44b9803212e241fc019107d1e3e00c878e829300640a446cd80321b325e4c0191a552f1600c8d28977f00646df4bb3803230ba3a8c0190ea10a7600c829c8417006410545d38032174a2d1c0190b452eae00c90d2857b006415e400b8032002a5d3c0192b2d020e00c8082972b00648cf4b8f803242725c1c0191e092dee00c963c96cb0064a344b618032554a5acc0192a052d5600c951096a700646b24b4d8032517a5a5c01928a92c7e00c93b8961f00648fe4b0d80324802582c0191de525be00c8e948e63006439840e78032039a01ac019006912c600c84b0922b2abc00c81290d1a54a46d28b070dc625bc5558545122a182430e923b1b660dcc0738a5f8c6e0b145044a398c0e2a8a45ec61d048e22f249cc34f07e124563248821103a20f44009007213623242ab909f161a531c5dc48c98dc64d149ee8b0e917b23d436b465d824a2562328c5a7291515ae30e843706364bc40f6865b055236ca22ac609147104a64ca8128885b18742b589151272474c32e868f2afa45a4ad943bd885a42c20e9c5430762074c31f864124ce341a094caa50252297c53f8651154e1b8c55483bd08a919460948a7f0bca2a9c54884a312de1924555818314d62ab42cb82cb0d0619442f7419f8a76212c87c8183268a3aec2ab834f19ae22f2094caa512de29fc52f8b1f025223245a68609033e504c5da419f89461a3437186490c3a2c12094cbe112de19240948bb1176a28f45d78609183e20ec5a59268825325bc5a986e3033e18240948a3e833f2abc2518649104220f484d900716aa192442688050c3a067c37193450dae1a3c5874b558c922ee4a398b8e96a71b8c5db8129830604a42ab868d0c3a1b5a5a6d369176d2c7e371861d163e18da5a5c55721364d145d94b1f80320b142f993451d762cfc5c984872c651db62d0876c960f18748804a5f960e297a585c6e30c3a18dc09f85f305ee1684a014b078aa24a42582c6d70aae2e3a52fca5f15452bde00c86e30ae64e6a52fcaa514be2aac2a1861d14a6)) (q (ReplayFast.packedGroup 6 0x55a498f4df38cfa0b2c91f4deb844a0b826f4c5470a762f3a6efc1f51b9503761d880dc83d3087cade81e92af921be84f855710de0e1a6eec6e30c3a166cabf952d23e653f41274dd9848e37425eec3d30b792f1e1588bdc931b2f1c4c64dd381c6064a2d9c66d0b652de6371861d16f236ca1d3c3a7006933fe67f83970d4535961228bca9aa3187437f4c098bfe18042d3843e8ba700d42e9810b09d92ff6642805505fd2de67bf86d68f6f00f43db4b4f969e40145bc4a61857a17fa1d3c4b9074d29365268a6097cb0284065856e97bb4eaca9c852c928700d421e8750865b250c04f8917065a00d236ec6e32b4210fc36e80e31aa12c9e9238dd2960318fc6e549d98b2a371a2e2c5970b89237e5f28dc68d4315146b245798cf619f458041bf8af21a344ec88df0d6a06fc3504af18c0e1ac224fcb2715e2127a5c6d43f16d92cae5fe8b2b18122e345fb855b2bc529865ee860b14c12fee35386a917f5375e41083bd1491375633696289ba7245c26b4dd1868e31d40084c8ba9e631b43d0860f0f224c5cabf43818aae183c4b5434186820e0463ac34103760d1a5f6c3e1240a17f25f2c02f1b852e2eacc8aec966b0f846e4803317c92bf68e381c895db2bb41b1835b16692bb6576835715f92d7607293be8b87165c2e1911f0b5d2c9e5ae8b8b06a22c9a5f2c5a71b8d2e7644780808d931a043648c8b10bd2946353947a94931a9c3548be49483294430386091491115622a8b9d0c1629021d3c43d074d2f2e63a827e978f2f2c6e88bec94a329443058bc6963715145774aff924613ec577cb1b15fe0d5c1ad8aee9ba30eac1d78bda97970eb41d78bca931318244c44dcd9fda361c2068fe29b9719b49e64dc988024acc1f080e503d9371e98e85fc9b8b00c42a5843d1b85360e22e86be8c5f1a3431794ac9ae310d43014d6f890e18024f9c43b1b0527c64f9855b13e135b62dd85f29a9b102479f47819a9a1e026b4cd6d1ad2105420b8f9c9ad335bc2088d689adb35b46b84dc1872a412a489c5a1270a244c01a4c4b87c24acc7c34c439886312c7354dbf8b42249a6dcc03107b936a60db91289b4f27744f0959913c536862a394229af32ee46bc4d97ab7a173cabf4d899ec2057c7494d539e2a45ec0758dfc9a9b35346a984151edd353620b84111a9935e67e493131af9250e2ff86010142245a448c9431122351c1148f2092873d544a18f069aef351c7a3840d1e8135d602e83dc9adb3e7c7d747819aaa3dc42098f7c858316ec447407b85821e0403d4d67a6b627d268fcd411a8a101469f488b9116104c2068f6c9117222c7b9488f9a3e223c97a8d7a97732ee46bd840b1aed2ee6207930e911f223c2028d74861753dc18548238cde208c40883af0b5a192c85848538d2a05444294b8397062ee229cc95b0a72257a6b2c53b17c928ee2a38a3a969f151c29d8b4e96f3151c29d8b789ac714ec56a4d618a8a14ec56045a3a306168c5c74d5b8cf619e459142778a0209dc5a043eb88ea0faa69bc69b0bb320ec41e880d0bb1237e259868d11bd34d627b951897df001c5f78285813e026c1424bef800e1a346d28bef2a522c14b1780e69a5f189c92f48939d4e224c9854d2d81e601f2695d2991a660a1a694c5ed12c534664ae84f712c118161e086049a2f4c44ad8863692730acc31989390709343e1068a9c99c708a46874cbb935607d45034bb799c62b722bfc6e31de115f62bf857c938f04a45d645998b322eda0e9c4f703a5209e07a8826918719ec46142a58c7a0a9245cc1bb11711b961a589c68aeb1b942ba48718cd621c22d2c4af0b490a7633a829c86cf0d9c2ff45d98cda17623bec0ef0ef915963418564976715049f24b958d0e32ea19ac33517650f9629a83e487d703cc1f5484985222122356c09b17290a9635682a48e8715343a14a45896614a2414c28d10511bbe1458d2c85370a6c37747738ee629125b2d46116c9293e3758ef0947714ec55a477394761dcc2808a4e932713ec28389929a2b1adc13f4d13936a13dc4d84d0f851a56aa36dc35b134d06fe0df86da9a1715fc8d14c4f95ae13dc5624b298cfa19ec5944c038316300c29786652a39300e0c5853095e72c141358c2a943b28745794b6f8a8a2dba5f7c373189d17a633e940a87130e242f44b2397de13dc6014b19a8122b1a580cb2309ee2c624c7cb01131d27a62a3854113d127be2a289ee9a13159c5af4d0781f20a0a681c18306552db65b6908a9a032efc7e74b158a8e14ec58a4b578956152c295853109ae15ec5ab43bd877a191e32384c4937f26fc3644ca3994609fa67fd57f0d4618bc21f4cf9815611a2313c5450a822b0a1bac3750c4e52aa67bc5791af133ce2588cf293df151c4f249a593de2692679cbbf25153346668812e96ef19cc2cd8bea946b2ddc3058a3499c72a1c1ab8a9883a348840e84cd7843a2e9493c4cd18d2a5522666c60b1411328e9f6828297d30f545dccb5325092ede2ce82be97630a84aed499781a6359a2bac68f06ee15d436d498f932e13dc4c74baf8c0e55c25d5c2cf17d243b25cdd221242a09fa5b7c547178d07b60f6860096db12b42a58528969319842954b47896615eca724b1f819e034c2c044d78cea12b4333404f809e135a378c36b06da039a183c30706160dac37844d9abce2c7a1dfc55309b2) (q (ReplayFast.packedGroup 6 0xa1c94c8c01137e2722081c1db000e011ca99859b24c232fc1e1854b1796091468082f30399011e34b81db040654cc1de80470dea41840ca83151aae488a023d53303b6166c0038367046a382c0df83bd0d4a1a5c101837b04a2498433985ab0cd632fc1e1803502060c546cb82f30d3e20ec3c88b15103a177c5f684490d7e133c7dc8f2b1ec239847e98fc90102127c50e806703ae011c24a83e70dee2bb449086f2889318c431a8f87050e10fc06980b0865b1af414341bfaa66076c1de81bf06590ef6642805905fd080e12895330b56100c21083151b2e080a196c1db2a6633fc123844884073cac7b08fd303f235f20f5c61d03d60e5c7c341eb8c3a1b747c341db8bbe166c930867303b607ac978854d0c621afc25d834c83d754cc0ed83cf0d2e17b40f589990d2e07aca9981db04060f3c6cb83150752532c41d88390fb640341968f2b1ec227441128d331f2d0cb64fc832d13ae270c4f8934a865b24b44d942038b3619ccabe861d1f0e11746ed834d065e0fca0f5d53303b60f3c2f6859b24c21bac58381eb23d2080c2ab86370c1e279ca14898283d7166c6cb8697062a07ac7958f61040608947cb41eb83b611046cb8697062a54cc2cd85ab1e563d8410181d7165a1d4a0edc59b2a6617b45f68d970d2e0c549308673065a076ca7e906103d64b84193899910ee15241a682030a62014c60043278d2e27bc59c8b631b4e13ec4fa4203aa1a41ba0f5c32d03b617b4a99871314922da46cb8697062a24545a889ef16c626920edd53324c20f0c1de908b121a27941de953307aa0f0c93081eb065a0ef4845802f1a4205644c994670b3654cc1e1890d0d3620e480685ed13c627a42a5884f0406155c1938bd703b50ef64f19533065a365c34b83150bda2da438983bd16a227a634b89e91b4e2d8c28089fc93c754cc1e19261077a245484589e313cb2efc0e649e3922a54cc1ea83c324c2278c0f5cb4d03d60d34515957e93c754cc48a908b1326519c59c802f1a42056434d8839201a152c35783c30bda166c42782030aae076c193c327212d076ea99926b1b2e27ac0ed8a7a932754cc2cd85ed17da4b8248ad5331b2e1a5c18a85ed16d22d4459c47138c3a1b8c51843bdaa660f541e1832d0b3617b45f68d970d2e0c54930867305e60d345a6884f096233cc333954f0cee1a6c41c900d121a1bac2f6953316d228c45dc8b5f1802183c30e8fd113c50cb634b85ed2a660ea438994fd20c2286ca338699107621143ed87a713ca0cb448a8a5927e20ef49ad899294b30c54a9992610ce621dc2a4834d0a62014c52c491593de0ef46b3432d93ca1a5ca9983150e2653f42f68a1b28ce1a6442287a7107240348308d9716b62ce45bf832d00a6300431a891496ff54cc2f68a1b28ce1a645ad88450f4e20e48068631122b2dfc48a860b142209dc5044915952624545364b7fa9de286259ccb39135d296633988771b2e30043198a5896b727945a1c5490dd64cda52cd57f066e5492298c94316b212e419b853093cb1a5ca9983150e26286ca33869910761f6c9358d9707522d0c9f88a5913ca2da4600805316b52da631a863314612d6e34b95330bda4184a7e8d97062a2d647c3863316a12d0ea998697062a1c4c2f68a1b24d6365c93086eb146218cc5a18b5b1802279caa74b5b93de29625a1c7132a661bac51886330d2e0c542f68a1b28ce1a6441d87db1b2e49844f38b4296a32d446004b438752553c60089e593ca2ce6305899a93cf07140e382bc93cb279449689e6943718743718c6f14611c4e34b92612a660f0c1ea8b39062a1c4c5a68a1a8e2749842cd953307862ce4389890d0a962d0c4278b4f9a0207325a1c697168524363758d088e2754cc1ea83c30b364984339890d0e252966761935b0d5231145e880a514b12436332865f169a243421f80e501a6038cae98a608e271a5c389953307aa0f0c18a85ed0b3649845a7884f006a07349a78b5181fa586a5a7c69716722d0e18a8a1a8e2754cc9358d97062a1bac518861f0c664ab47cb8f2b1bfe3d847e98fcd051a08943894b39aa660f0c30e86e32b463e1a524ca4909f6192258acb4f16292c8631e933c8ea737fc3a98f968c8f191c40e4a1b86f654cc9358dff1f72286c19380a5157d2c6e31886351f0e42dc1434affa16e3e1a57ccd731eae3edc7918bb903f1275657f8080939321143d3883b0f2227244ea93e913b5295642287a710761e445908b5b27d22e1a427cd97109d264e5c2914f14a9260e4c98bad09fe260a518cf870c6e541495649d19afa3cac113822b1ec23e5c3198c32939f24b458d836306b6131459c84a11fbd27364e789cd13a21cb627d892c86a3181c304899e864f286c576860b1715076e355867d05961a6c89f883b107221143c887850f4e0d446f98325064e0b848f0872d220e076c5b48a3086a3286c1a88a318c162dfa4d2c9c9134a497a4f5c9d516862be45a88a310572182c052925f186e30f461f82271a66304228ed50b0a3926864d0860b13d53856a9b8f22827306b409c4e11aafe3e1c12780e52559382e12283669c0b2c146a84e03a1ce44240ed4d6b87c24acc3004d4f8eb64e5c27649a393da02944d14d239a46353c1128d6a9c0310c40734dfb84c652cc5b44df798560642224c61d0dc61a341f98b7908921b5a341c683041a) (ReplayFast.packedGroup 6 0x3af4356801d03760644af687ff0ad210ec5a448c1918219ac55f89cd10764f8ca618aba918323044fa43f18d1e15d41f848c19182270c55f49f5960e29324e1c68f0aea270a4c4c11b05d22d8c89b8609108a1e9c32182cf1526282c490cecd212a3af2321c11b15261304540419f8cea0dbc34782cf09561e6435a86bd185d046e08d82e9033e0f1e1b78878833f151c174811b059e26243038b630c7a0ea40cf913f0cf636fc573419f8d5250e456a41438b422e3a08dc9f5023628749fa411b85d227d430380470d2e19ac31e83a907620eb40cf83c702361aac89f86b10c861d3c3cb8a1b0c52581c11a8325069e4aac35a87988237046c89f867b151650e47f2898b16e6050c10895a0878f18f433583c710764f8c2f3892093eb181c4fa89890a8e1aac3358b630c7a1ac41d4874f28723f944fe8ad4943b50bc6448a3a943750e433d8ad11fca27f608f9098823750e408d49898c0e4fd45b189890c7927d6acc8a8e9387187457b42e985d223ea39cca0b10da270a174c5470c0e27f431e83ad076225240fa8b63008e1a5c18a86451436497c17486ab0bce07a4655820d124227d450a42e98c0e0ba439c89a11595286e02395df14de268453386ab227e179c2f44a01846a53aa4fec9af0a8e181c31e83a90762269c4d8925f0d5250e44d946df8aae0d3c36f48fb952629b4b0f834f06b60fcc55f463d8cd634dc31f863d11f527e6aaa8abe93eb268454542e98cd62a3c9ac82e90d3527c64b1850515ad27be1d68ba893d72c4ca6849e9a63e251a4f2c6fb07c2290a25dd26109751a0e2cb868293c712b46e249db8b4e35c23c6c4af0f19275e353917093ab032c59947ed8a761fb2129c59b04a5274619c8a008223015408844a989ee12a219ac09d06691ab607d86ac939f3f3c2559334861f2ec418749cda47a2a024e4c2471b7a4cfa4e1c1f512910ba62a382e8937f252489f81f50d52283a4d2cc29199208ac64f4085846a02124d0c247190a0ef45fe801d0042037c4c986631bee3e324c9c13d0ffe10fa4c4c3b11595253eaa895ef069e183c4bf4949854a2c0489f492195760ec4563491595962afc0e98adc92270ec42da486d8c12181c505435186a22682297c09d014214ba427c94f131225223a9cb6315c51c9e303860b1425011e2ef80468dfb1a540a984b72929191e077886c8a3b183cab7449fa4c254cc5bb86f283d712ac41f4047808e166c0f59261093e54ca1b3c59b0c06145cabf43278cd60c9c41d86990c7a51b2193c7db0c8d07ae0f58327000e011c33995330b3617b45f68b1b0d7e0d9c0e68555096657ca1b3c673000e54cc2f68b1b0d7e34ac34b851d063a2ee45898aa483d71bf41938007064e19cca99859b077a17b40e683a9163610ac43b853306ce54b411a81eb0d3e20ec3c887db0e262a545658ac11506060c8104713899624b413c46fd808e54cc193859b24c2001c2f68b1b17da494c28e855509662d1c7fc85772c2e2c143018287048225ba28ec58f27410c9e28e81cd008e1c4c193836f1bb90c9e2f687130a3a54cc1d4859b008e2fb41a7859b24c219cc34a8151064e19941678feb2b96535c398957e864f1a5c34a92830cce12843938d5b064e264437e87728e4f4fc4335869f107620f43ed8dd7098a4a4c51a4713aa66166c2f694fd17da0744023869502a2557c876451d8bda147237bc0e52151147637b851d0e26011c1b7834f2a6651bc2cd8697063a0744aa7872718022614307885513064a4c4ed451daa6651bc28e4713808e0b3c38995328e4f19cc3198b692afe0cbc43b47138dd6166c93086732506279c51846f7808e1a5c37b953328de166c18e81d12672147237bd53328de1bdc28ec34d0b3619cc28e86eb1b8e21dca8046f78b36011c167953328de074487646f387aa0f0c5c146dd89be582a298c4ab1f9e579c29846a5a4b2367425585318422334224fc3c317d111266668aa287cf2d8c55843c7a47a2a0a16cc0ff050d088e30e957e83f324fc4d741db9e5635f41158f9683af4d6489f41bf956e140455140478b561a5c2cd953303b6094402383cf078e0c546cb80071a5606fc111820303ae0dec4ea8f231eae35cc7db841703f1088e0039533078e0f3c3398b1b11c9075e34b81db008e0c540df9533078e001c6958d970b364ddc1e783a924c219cc10183671c160dec11a81d712260b2434f883b04461e443ed8e15064a27320ebcd970d2e0c54a9983c7079e19cca338b1b0d321afc22e81d71f0d06fea9980070782166c9bb92610ce606fc346820306ce09045bc42238b3654cc0ed82031072403441d87db008e0f3c1d48aef125a29544e78a7084070d2c1238366837f10dc97880c1048a00d425c8e891ef6046459d41038e4e088a023c1db2a66166c93086730b561a5c0df80470206365c2f68315000e0ef41bd825128de1bd483089d505b2080c5f68d2b15f1080e34889130cce016425981952449040e0ed8007008e06fca9983bd04a2166c9308697197e0f2c1e18bcb048a0c546cb82f30bbe519c34d81d71f0e040c2a58b4e8207166ca9985df17da365c1bd85ab255a034cb0d8bb901022be2023c1bf2a66076c1de859b0ce61a5c10180470966001c081946f0dea418416c86670cee1a4470d83150d322c6c35f81d71f0e42dc290922283af20e4806860f0c66)))) (q (q (ReplayFast.packedGroup 6 0x12c625884d493e33474ad89076811337e467e840d1bf9013e0448d99009d27be79891550505277e4b7828693b3488410e95b701a2328a2cfc59f03f616f24e8cd071945273694c84668d5b40e435649c3a156420c92649bfa3e629822fbc5f70bf234f24c4c4952101253e0a4823c9273166c978490983ba0742464c66f158914760ee851c917b169c45e8dd8918319b45d746cf8d12036406b80d5014202743b090250d6a1adc8eb8d3b0d9d219e0fa8a088edb18a43b641e5a162192c31c4149895607940a44859936607d45074727a93a251a2d2d03d1b96165c3934439842216921fac43907760fd241ac3af15651e4e336854301b91dce7c783db09a91d4e3538dca8ea30b3c76642bf8b4e0afa3a1cf351e72103468f47278b561e4c1d889ee8d5b486c5e5424b94c20af41258e010bf91a862a2895c8b470b3c2d142af855e17fa1c7d62d071d190e0db94948af33a9c2a9823c8a3b2e9490f8636886b465c95b442fac12180c31594f887a304044684389855e00121c0c43500690de619a8bc8868b3cbc2ff824d00690d0668c84ff0a0a2b0a19ac03326f50cce21b8b6c85ff18246ef42818a8a2a0a13dc835070221620ebc1831e79045e1a582471d7a0bfc4ed809b015a2d345b28b5d0d5900361408117001a48ec37181d70696091c4e48fa706e610c470241d7801a045c012c6e30c3a0fcc685886706f1003608b82810b5600340eb93590d3620e4422900d0f4e00941a5824724ba276c13d8add15422ecc1c58b4d056602b43ee427b848e276c1a587a704f60ccc31d8bb3069e0e2c1a282b306690cce54b894f14d109ee1998a98804b4d6434d88450f4e20ec3c8827b06822b54547802514f50d06a7995350c750cce539939d298a183c159875283af00341408117019b10dc2a6950f096610bc8ea8f7b037a11a40558b7b057a0332006c281001a045c37588c8801b0a0408b8697062a1bac2a881d706f6494400382f7027e333c9ab863715de13fc4f3800c84f70e2455042758dd6186c5c98637027e09b417b41d78696091c778952b0cb20d020c4d2510dd6154421b874320d211a402c80ab04f609d431b87790ea2062415e411785021a5c2d581170dc6075c3c3834d278a084e37192871d7627446df41d787a2075c2f382130d3e15e434d4213908a1e9c14081170f9218740eb85e704261b8c31b8939140d084e2f4833283af0f4414081170f921a5c2d5812903ae1dcc34f883b0fb628342e68a0e83af2f8434b860903ae266410943d1960e045a199c6090d36358441d9423137e1aa44d941d78c121a6c6b0883b284618f435483af1581045e14093590666075c1e88a190aa61a6c41d880d0b561824484851d2a1e12b4753811687a30a040eb935906661a6c42287a710760f444c48a0287a31a9c2a9880d0c12508ca24950f095a147483495b50c860f440c6891683af4d6414081d70d4241a41d48a190c122b2c2a2863c83af4d64199869b108a1e9c4218805050216ac0eb8727118226269368a068e4f153421b8b3f08d215bc89380d101f61a5c18a8201044230044cd43c58aae25aa0ebc6a70c12075a199c2810e4e0f14199872692131a6c41d8d6313110cce2d582810dd61e1c1a686eb0f0e379c5c983331b7d1c9e140872712121a86350869b107628644c4d42312431aa456a4909a26e21143d3883b0d4e0a043938d6128461bac8f485572852183c31b82b30716281a0ebc62703ad23ee2a6950f0dc91d0e2a6843711ca195c32a852b1d124bc40de8cf9057914762a984ad086e1d0c6e183a9005e27642d643c5878a4c2a289d5ef0a3a144a372c437027a1b9433089de9183288c50f8a2109ee42aa3a9c7e30fe11c9e2a884371a6203e42b74643a5e23dec3078bc28b9b0ebc39644c9a2461734405443b848e2eca140c28111f50fc68d4812e8503151c303811b03e2252208dc281008e046c55c42e9841a2b7a140c72705d20a0408d804728661322140c11b008e1c9c46d82e907e2182c50989a115120a043218da512123812140c047023626845448a7505024ec40c189f108762b3a393c3f12aaa1c9c023811b285a1d4a393c3f1008e046c3058a130ad3001c17943f1808e046c1748b6f07e213264608753055b0ab41c343f1808e046c17484c907e21c9c62792930d3e0d3c42283f30f4e2b8c2b48915a9e62a222b4c2cf12410fc6264860b05d2011c08d83f089930ba408d80470c16132456b8a75189e1a7c9d68843108a2b8c40287a710dd132608d804714ea284c33e80070d3620ec42287910f4e4fa454481bb9d7a06ec09f8876837706ec64286630042264a1f8c4c90ad22a241f8864389822b8a264c0470236284a21dc9a1000e12ac2a5908b28722914af3812b1aca2d62174c04702362a6a0f3c007069906fe09d84ec833f0ec4264411b8c8606fc08d843b03ce0ba4a178b630c7a2afc1d4819e918319ac3d087a316422072321c1e7037e268443641bf8c86046c21d82e915262afc371861d25560d3c1c392930f4606fc41e85e727f510ee08d81e713f2079c08d864313422a4c5059137108a1e9c8a789ae83cf230421d811b05d22a4c48a8ab3156e1a3c27b81e71b65230621d93f113111ce6a798a8088774fd421d4569859e06ea21dc11b05d2011c4c488c1059e06ec39c89ae83770bfc6428f8d1d9a) (q (ReplayFast.packedGroup 6 0x27c00d80a124b642fa2d2c6eb23d2067c08d8b5f02664adc0e281c700520af21ecd1e90dd6067c08d820916be1eca016c6eb041247a40cf811b16be1ecc8f486eb0b26067c104811b01922d7c01681850a9240742d28a590d2e0f642258ab28b4b1a5c27d8fc307b3279c18e402d803600b41ec8f0303090be610488bb0dd62d7c104865c833f08243758b5f23d258e4224819f01920be42f592410b4a197655289e70cb916961048449033e58e437591e916be164c06482f90d7a169455142f985f21ece2dd83d68b4b17ac31983d7232e08044e892b71b6217e462142f985f206120cfc7b304121bac2c985490a662d7c8f48ad3157a2b2455785a50946067c3ef88110c3613cc57247b38892082437585930a921af45af91e915c22b4c55e8ac9155e128c1d585a524e2285c0fd80c9137618cc2dd85df13b235a44e881850f0208a48b1901d0e4916963758b5f11d2279c05f451784521c92224d1e90dd62d7c10484490a2e23a44f3831d106116769c58ab08a2f179410486eb0b2614cc35e8b5f23d258e431982f90a2e48a427881710366072407c828708aa2aac4d6864910ce169228bd6390dd6082417c91e916be0f5c0c280fd011e05ec91442f99e0648a43438031096a13b40b881b305f2055a224c5eb23d21bac5af94fd0bbe2e9410485930d7a18cc55785171aae48141f3828708922af44dd8a171122348c052840b081e341228bc2090b7a1674781938888ff18cc1434209841247a44f0811b0be223a44f34209a3d21bac5af859313c211fc30f81330236152435e85170f660a14319828713a217c42f3841f01f20aac9108f4b063a08244a247b38dd647a45af89e10bda04cc08d85f1017e591c18e8e388a2f187c2f6813302361af42f88423017e03f470390df0c66007401082871e3610fcb238e251886390c71e8511179d11fe8f486eb0b26152428b8d5716be04cc4f0811b08061af42c186330bda0a1c2f88a43018602fcb238e3b1c6e38fc7218d0d1c7a11fc07887b32b0d278631986eb0b26152435e8b5f23d217b49208335040217c42f38ced13a217e46d889e7160e0c742258abd17be2ad4559869d12b5277629395a093871984331811c919319b4464498d803e5762434c417081e3f82418c13307ae046c4c680bf1cb11cfe39f8ae2877b34c48188b1e8407166c1239533040603041de42e18d020b84a71883089d713e44e1436386c630c2244c34f0ea111266bb9601082e102c6a043e781fa349214dc5eb0bda0a6c0238aae85370fcc2f585ed0bbe02842dd829b155e2ac433c83e703fa07ec1a589d91d9a2d3421e819487cf2a8c2a38649089244fa14dc5ed07e62ac42f58aaf14fe1304548424f8d3644dc1f34195849e0a6c4e780a1010207f45a9865f0cca0fcc2f585ed032a16ec2ef83e10ce6122427586370dd646ea275c55707c2183c2fc84eb2852001c6518a35163e57cc2a78211063a1d9e16e89831cc113ae0038283253206145574489a57e199412883e11ff2023418e888f09d62be4558429b810217b42ef83e1090e0a6a1f3c67b17810a6e3328ff91809093e04080a1074a10fc2cd80e501a6038c530824f16020a6c8f9424f81020e94ad0843f01c617b42ef83e1049e0a6c9cb875b1fd5093e1d2843f01a602042cd80a101c62984072824f05a24a14a7e429b90d24c1a040c3f30bd617b42ef83e1053607c42dd8489010242bc21f80d323720c541f3888f14110f9e1f0888f19060f9c15993df0dd6265a1f3c3e713ba2c245cf876717450f9e30583e6810317ac18a8251053616ec1f985ed0bbe0f8404091b927da2c543e789cf8c6609acabf408184a20a6c2dd83f30bda177c1f082c501023ec47db8fb309d6362c7038df48103034406780d3087e00c44d180810192223a4d1c34b048e3d4a3e7cb9d09d5122614d85df0bda0f842f58315091113ae7d88f571f6635cc7c9803f051a102411495aa891317ac2dd85ed019211664478aae85370fcc2f585ed0bbe0f840239533255a034c2448d251d0a11641de8315124627fc7dd8f571f6635cc6fa8e1501de103414d4459aa660fcc2f585ed255a034c6928367046a011c2ef8b130bee1164a7e4089863227844d1808888b357441f08459099e273a22cd2ad072e57441d484ab01a60f84212928b1f9e1ad427593df0566560c6f48a27145e029430584590f9e0992517cd791741289e52b8a65144e296c2228a2e962754cc2f692ad2ba22c4c2ef83e110d24dfc1a1486981a6039435b8868962717b42ef83e1272e0654a9995d109e125166008944832b16e45808b13006206440ca80cf27da2c561a5858b048e18cc1414b13887e264c6e94b01a15e3a44a12843e95f354fc5484af783fa07ec01a430f8cb6198c187953a95db2d540ab4a678cce40e408c8ba693ff3ca46bd8f5f1f8e3f5411389fe94b303e49f64a55851a08949924a4d8d2a5582524ccbb1535291627784f109662c7a521c4212a9d28d631886be8b4734ec2d145f78bee38422e8c4db0ba128c67c68663027928063268a010f39138627084db207128ae50f94bf2141288e41d88390fde40342894a2181da172250fc4710886404a24cc4050931220687790dd08fe590c4404a1d9b02102c6c24a1b882e103c1148fa293fb0ae46fd49f9a9024af24fac01d1b710b6685282d9011d) (ReplayFast.packedGroup 6 0x362205dc0bb1bc1032e07d87aa8177056400a808f083e3d847068f5a814f11dc23a8f6516c23d8a00ac0d3019e03444b781011bc23d3c00a8e45014e02ec0cc8ece814f032c38a80cf01a2034c4b78de101fa352401c81131ebe03a41b08901014e3d647ae84412559032e00a8e45019e0344069896f1bc203f46a48943222e36bc036c1611ec1005606780d101a625bc6f080fd1a9200e4089806d1ec6005432f866512863d7c0658ca9021e123476781a9022a04dc0f08bc9071a08140ff85ab0b7609447ac844f06c21c641da4137819e0344069896f1bc2024c07e8d49007204047a78f5f00da3d8c23a894318023c046d68d5304b61c1c148828b221e3d947a489010bf23d7208ac1011e9e033c06880d312de378407e8d4912863d7c02d805d18023c047ac8dad04b645641b0411380da00543328f5f02263b3c29686bd0a9a03e46f081991c8a03f40808f4f022a016c02e8c011e020a1c7ac825b089e267a08ac01502263b3c07c8de103323914087806d22ae04da089c8bb1172005408c80cf031e0cfc7a480970f2a3d5c14a806d1ec606bc159825511be3d7c0368f6308ea0054331865f0cca250c0748ca900e6018c01c8f1506fa1b2c6008f5d089e299c7ac40bb802a198c32f866501a232a41288255022501b67af806d1eb2045407e8d492c4a1c1486e90ef0f5236d47ad84e31d2602ec8f08f571d9e58ac72281a7891a143c29390a11eb9045607e806d1eb23d7c6a481151eb6034c06780d112de378422781d4822b138c6c4406d9ebe01b423b847310d23d92089c91b1e9101b67b0806d002a03f46a481131b12058417e90cb1c89044e0368d49017700544a180d3019e03444b78de11b5e1c1487780bb1d2647843ca8ece8177005433182fd022a378c0e385db23b60ce42ff406d802a198c32f866512863d7c06980d1019632a47ab80f91bc203f45878d491e9e0a3c7b080bb034e06ac7678e9309c63d6c0dc8daf0e0a43740369587071a3d744ee8a670882044a0dcc15902c206e472282cf092502ee6a48039012600544a180e922f630040f09198802b22ec07e8d491ec200547af80bb1eb208ec6c48e0d10cd08ee05d8f590476032c069801501a22c3c7a780fd1a923d844a18f5f1b5e3394382870f04aa1ea43eb8f4922563d942fc8db71eb902ee11d80cb01a600540688b0f1e9e03f46a48943056a02ec672430388e23d7215ac23b0196034c00a80d1161e03f46a48f611ebe32a46c481611c8a042c27284e309ba0e645e481131eb508ee06580d3002a03445878f4f01fa352404980630aae250c7af80e9194e1104223845108a6113c7ae8f59072e57444ee8ecf04763d9423b8291056a36bc38287c3100e185c30a81a729410ad607e8d491ec2032c65481591b120584722805d0606042c48b423b888200547af84471eba113c7ac839713ba3b3cae885232c2e032c06980d1161e3d3c07e8d49128632a42fc85f51e92199c14582550da20ad411d876f0ed6445c3be8daf180205646c4872b0607033c065805d02162bb215ac31f06462f1c7ab41d59ebe03a424c87d5220636d2089cf4f1e02137c8ac932881f743746da40159ebe3d8c00a85851ec102ee128825b04aa3c047a4805f236d00567af8f6308ea250c07d8f5b01f2378407e81011a923d3c01c80151eba111c19e8647056a4ad200ac0fd1a9204047a780bb1ebe11d44a180e9002a125c3e9910f0df2211a00ac1011e9e03f46a4809300d23d7c23a894301d2034c06780cb1952110422785f90bea3d647a48397255a0a2c00a876f220e45ac88b915f254a36bc26f81a91d26056402f8ecf02262bb200ac255051601a411c917703aa00547808ba71b3628840d481ad1d9e044c74940bb9eca22e404980691ebe11d44a180e901a6033c65482b30522209c3ea87d30fa2445c887880701761ec407e84df035a3d5c7678d49067a3a4c01c8daf1eba044c2d281590882113c0ab8f59060657dc81c8ba689bf352460087b71e0103ee7b184df01f63d7445c8291051619747b240fb9ebe11d407d87d30f8a144445cc1011e9d14467af828f05220a2c7ab8f651e922514850850f0a2222e476740fb92863d7c0748497088e378407d8d591e9d137e26f88bb81f2378226fcf5f1ec611d44a180e90126137c7498065035a22ea26fc0931ebe3d8c23a894301d2034c06880cb01fa3b246a48f4f00c600e419e8f5d073a27643d880bb1d9e3d5c26f910d00fd137e0898d4900723d3c4a18f5f01d2032c60084df1b5e1c1c387910f0fae25c42d244df822632a40ac81b90d2a137c7b08bc902c239124ecc9431ebe03a43e8849712e3209c2278f65128b030c7ac433d9a9200e40318f4f01263d7c23a894301d203442238647092e4ad412882550fa230047a487b1017647cc767833d1ead22ee40387210fa2143c24b8441088e22ea4a1cf5f1ec2105c46fc0fd1a9122ee80e8f5c90d3030c7ad486789c63d6a418cce50df3095432ec5f91e911696053825524163d2208ecc050df223447a5811c8207056c081459382fe4afa1ecc18d12850be62cd854d086e12cc25d88de841303f44b8419f8bd604a2016c9231b9a21a450e401ba3d208240cf811b14b200b417c83d90b4a000c00d8e6f1cf6113c551401b8c661bac2c991e9033e046c1048b5f0036279c4f5401b8d7a))) (q (ReplayFast.packedGroup 6 0x117c7ac80490986104400884970faa440c87b87af0fce56340ae83b3076e14347ad8e93071a00342428d5d09ce2d4c18340119ebe3d840078de1084a013c703845f1eb210440008e4500921104893858508ea05fc02d80b9016e03d47a7903504de450c7498f491e02076409c84a70fd9003e007804f1ec606dc00a80a10002004476785270eb60644ac2811902fa0472008c00103323912007c00f00da121405180011c8a00547af81991d9e06c481a88d11d2600447b1929f0a4e0a7c81390410b021b64219401181de11d4008406d802a349a007cf611eb63d7c2058f5b1ec20004722805b1ebe03bc0cc8ecf206a3a4c00780a71ec6161403640a78a4e121c292904c801f11cc02d80151952160c0368f630a4e082c2c8858f08660a2400781ab0d7e0cc47ab406d88e622048ca404f9ec200047228d490076016c3ba8f5e80270054707401181260004722805b002a04140d690d105122342004d62522f2287a000c0090002004c98580111d26042c0048f591ec204c46a48415009d004e0088e9300123d647b080010b06016c38587e9261604c46a484150a1600240088e930002004c7ad930b09c6042c95b91e9023500467af81131a9200440868ecf00123d6402d8f792c4900460048f591ec200540088403082a02ea008c0111d9e3d84000858300b600548f08735208a1fac3858509097a043c027c05b009d00460048f5900223d8c2469439026605d46a48f5f08ea03ea008c009000206f4443852500223d74875850f026600247ac80010b0605d47af8a2b1a91004e000801300124c2a009c06d1bc2029c0098e92814f04ec1f180091eb2000402d84f10ace15c40088ecf026e3d7a036cf5f1ec200247ac84070002160c239811501de07dc24b40099ebe00247ad8f6100b60054205806d0faa445c0758f5d014e37846d7810f8ebe3522053c45f08dd01b60048f5b014e043c7b0840b08e60174000858300b6044c6a480f300da125c6f084411b5e0f7c38587e90b76046c2854113802a1d7a087cf61081611cc1cb93a91eba03ac3ea810f02ea3522087c0010b0603cc03681a7092d03ae7b0840b28c5029e7ad8f61081611cc0008583002a029c1cb878d1eba3a146f080ef021d029e26684bd1eb63d8420584730002160c02d85090fca1f9c86e87d52b0e3d7499a8567090e568495784411bc203bc24b40098012352420e904880133d7c0048de100723d84000858300b6029c22084471eba407439784750ace3d8a053c05b1ec2105c6d7870f0fae03ac0008583092e11dc2388f651eba028441880a71e9d00267b0805b002a11bc22f84411ebe3d7423881131a9203cc20b806d0faa1f4c88b87c5001201f2089c05d002a1074045406d9ebe00542378f610002160c079841700d903ee000858300b6063a036c44108be0c0c24b4045a03a13a2009c10b0f71000607d8f591ebe044c02280131d260004239841b1eb5004e02e9028800303ec7ac805d008a004c7ad8001034a01b20d3c4471bc1004e07d8f590836044a000cf611ebe044c201805b0002004c38290371a5a3522009d0dd21de0fb4009911480130024214418fac4a1c3c3eb8115202503ee7af80fb1ec611d47b0858500b600540c78e93034e06b4767848d0362143c0e5856102ea1fdc6a491172c49069e7af818f1d26044c02d91e1026e41147ad870b2c4a107c6a4418f802a05a4adf40fba06e005408983a9031e3a4c7af805b1a92589438290ef0f52069c07d418f905a3e1209bc5d71b69045600a8441089e11bc6f04113808a48e44cc8f60817723ac6a4406da6ca3b3a027cdaf0f723782022cf5f1ec2011405d8aa900da3d6c0898395099e13347af81151a9203cc7b08045009e3a4c05d805b002a32a42c28f63091606dca7a904b026e3b3c8f090450e1636bcaee8de11e02026c2708d01039504de02e809d021a2d2c8a24113822a35247af804f1d26016c7ac94392c4a1c148778112822b011400a88ea8177005420884171eb2352402e808a809f01147b08f5f002a02ec20884171eb2352426684cf02d6013a05dcf611ebe01b47ad804500b6138c7b1858502d225f2036cf611ebe005405d806d0b0a3d8c0db8169039502ee05d8f5f008a3a4c08a90491a91045602d92c5208a044e8f0848d1d9d02ee7af847307c6011402d8015248e02ec74984f10af615dc07382892092352407992d726c63b3a05dc0bb287101b67b08f5f0816011425e805b12fa14240b587e9258a3522022c1131eb63a9c2018f611ebe12f402d801508de37840228f59077610846a492c500da41143f48f5d0a1216147b181b713ba072c767816923c23a4a022cdb5008a113c1c741139d4e100c7af84bd00b6005420f841b1a923d64a1c803f2c4a407423787071eba112c3d68391076503ee8f08ece80db103c1c98479111a36ba02dcf5f00b60564852805b00da39147b3811280db01b46a4405b80b603ec089cd891a91016e02d8f5902b200546cc410f888e407a07dc1b302b200540e440bb80ba415a047d24106f1016e0ac801500b6100c209808f1a91016e6f0815900b602ec06a8e088177029c22780ef01760944b278360817705649ff405b817635247a78de100b6113c38a87c70faa211c6dd82551eca3d242fc8d9f1eb9016e6a48159222e36b4600806d1c8a016c0978e450216) (q (ReplayFast.packedGroup 6 0x182c41040838b1e006c31b40418106541c2cd80832a1a01042a4952513e60f42020c0830082166c04487ff2a0902262cd843f255a0e944e785bc81071bac2ef85ed016a0f842cd959f2bee02f402085eb160e020c07c81c701fa345ca6683150fba0224160829a81071bac2ef85ed07c2166cacf92610c6e18842fc808311a2082c7a59321069102d6020859b027a02d437585df017a180c3848f870df6567c2f685eb160e498418a89e7011203242dd90af2616112c200888f08b22e5c4bc8b9928ce1a72044c0b50b36011c2de8bed07ce300404440bd8ce601042f5859b0dd60b3c34a8667290a4a0c4c985df010257dc3018f872442545419780bc81035414acf40418b3601042de80812afe47dc4c240818bda177c3398081166a001c05ec42b0157163c00d40818b360104310861f0bda2c1c2ef808113ca2ddc34a85bd1212498433980ab2bee14dc33380e729ae0652055c59b0b7a4984a7894dd15ed02062cd80410b7a177c4848b070bd617b433981e7062a0dec43b80810c063e1ca7891f704a202f406480aa817b177c3398c4b26ea0e8400d40ab86f61f3a020c04103ce0bca020c59b0dd616ec020952d06ce011c2ef85ed17da2c1c2f592610ce653f42fb80071a5602ac2b8856d2ba22c147c3828700b24fcc062838312460c5405e8d72818b521442d82ed1af22aba055c04106ce16eca7e85f7000e166c2f68d2b160e17ac37a85df2442011c5f680ab0c6639cc7c392ad01c627bc040829b274202fc18e9322815716ec3758047089218da020c5ed0082549483083e881531a54a8a4019a0d202ac373863100320f4c1e484c70be5006605480ab00321bac2a686e32a1e1adc21b8c030ade034c8eb818d0196031401a40cb81561b8c375854d0d6e00643598437180615bc06991d7031a12cc06886310dce00cc302839507720e6c2f98e130b465082054c54d01561bac371950f0d6e10dc054896b180609344ea82bc815712ec05540bd8b9e18cc0008f17137502ae05580a88173577c4d340b78e4e258a054c54d086e48bc3bc830d0636180c30083d90316198415e852b01520ef2059c6bb0cb20d1a055c4370a9a02ac35f833723a902ae69886571d12063400c854d0ce2027c2b780a9167e093405b8034803315341a580b3086e300c05c86bf027e02f4143827f0156006431b40bd886e15341a580b90d7e494c05980bd04e634c205ec13f0cb20d2c92e8283115602ac398863681770efc21c40b98dd61b8c47d40b78c4a17ca059c54d0a5e1b92058c0bd008d02be2cd813d03f607f416b843d006902b62518a22814f4a4c34f834f0486210a02ac055276d02366a8808d12a6029c2f28965127a27c410683130001029e046895312ce00344b185df127a4c4418c896501470834000408d8c660acc371808d01464aac4b0896712ae0d3c492850106823a9c4ac40a3811a258415988730c6617ac83b854112c6255c1a7836f06ee25541c286ab0f42508c4a38da5160902361ba868f10e615d42b9810101cd01b63cc895c80cb0d3c1ad835712a61d444aa405b8bd6258a022d5f70089013e2a893a6809b023416c404986ae215200ac2b906b64b42009c4171e3d00462a8811a801f38e4728822b1a21002606a81bd138600d2000c01300b601246a4800908060004722803b1ebe03cc03e870f0fae003cad48f5c801301246a480091eb2004420a8f60802300247ac800f1eba00442218f5e8023016c00080091fca39147ac8f61098625ec024817d0296319c0078f5d00223d8c23d83911a9200ec1d987ab0f52109c30c850f03223b3a008c0091eb201246a480110002391402d84e309b605f47b084d5098610544bd40099ebe003c7ae801101863d9423e80491a923d8420b80151ec616140044015809201340088001002a06dc271817d039501362c180491a923d7c0078f5d0022030c7b2847d0002391401d805b0e5e3d82024c01100da004420f80011c8a3d640078f5d1ebe110c7b084c3082201244e68b96809300047f24009801e3d740008e4500b600ec079800900fa3d6438787d7092e11042238d571bc100467ad800f1eba004c024958700223d7a024c00f1eba0e4c23c965d0f69004e7af8441001e3d7422384431bc2355c7ac401188163d82007c00f1bc2004c02680111ec63d840008e4500b60054058845f1ebe3d642088585098614240008e450fca43bc0ae8064802700440278f6280230004722800f1bc23d8402d80150026110422f8f5f1eb200446a496250e0e1eb4ac08f5b036e0724271817c8023004c0078de108be3d647af84411ec20004722801100923d6a032c3591d250046009800f1bc2028c056845f00223b3c1ce8f591ec23d7c2088441012a00540db81c902de3a4c03281a5083e4d247818f4f10923d92051c0011c8a003c6f0801308be3d647af80111d9e041c00a80af000239147b0805b009a3524b1287070e524b1a009c00f1bc2005405980131eb2003c6f0805b002a0944051804d00ae3524780820b051209047a481d904721dbc88b96251ebd028e0078de1002a02c2009c00f00263782024c0cb2b0100460078de1014200540088f63090e149c0de80e7110e064c017801d023202bc766823f06961cc415192790fe100460078de11ebe013c0268f610b0a11d405080011c8a016c00a8e070882) (ReplayFast.packedGroup 6 0x156ca3c4195824a26c20c9c3ad1069063e7e786b5203104ae096812b13c62d4c593418da71e030c9fe408da4c2023200ac6810029062e09284ea82fb03641c4416f895e0fd20aec5a1057d04e618886ce826f00642b540058c56001206ec66d01b904c63408c8a82431e644c0411d8d6a253a08cc3571401045616780af0b9501be01e806f14a9044e8cb8190820b27ec59240d3830a1e046b483e10a2d02f637887508087010c56c80db11aa02f430d8b9304824d1437f82c50af902f60218ad9017a179456d85a10c364bc45668b93046a036c1738a8715ba2edc89b883b03061e4419440bd80862b6408280db00862b640698add156e0b9c54386ab172608d43368607017a29cc08995e4817b2adc30380db00862b640698add017a512c2f2874a817b010c56c8693156e181c33680db017a034c56e82e7150e1aac5c982350b422a6426b82c929d6044e3cb942f0d61034e30d82e70dc631bc52940bd956e010c56c86271586177c56b8607076217942f380d315b5010e2df8a9902262b740218adb26aa20e4422900d0f4e02f4539939d0c1e0454a798a86822b036c2c5800d15ad02f6021811315b62b7433f8a99022a3bb2021c5eb15ae010c4da85f115521b9c0898a99022a02f43138ac3075e1d8402d835300f22f9a08ac0db069e1d445db40bd81b60e1c3d0880d09e62adc00382fa808704545618a9902262b74539835b0be22aa406d867f0d4e16fc46788d30bd62b5c4da8597075e08343c98ab700862a1c05e890b0242159415b82bb05c24b0c0c186110e41010e08b824703e20cd4a0c92eb0b6235ac40a8f6d0ed2010c7b841158be22aa40898add0d4e036c2f58ad7000e209417d8533165e2ada089c0db11aa043e6d286e30c3a342c702410d8592199a083d3e30d1e21143d380f281f70ddc58240f39b6642546a840bd817a2a6206dc0fb15b2039456d8a110bd62b5cb22860901b603cc2fe860f0c3a2b7433f85c307c60432079c5a701b6039456d85eb15ae03ec56c8a11136a4c7c40a877b0ed2182410096450be22aa454c82b904c608b411982351ad6041c30040db81ca2b6c2f58ad701f62b6450889b5263e20543b482012c8a17c455483e11532043407982b90bea29cc116823301b601e41888960821b039456d85eb15ae03ec56c8a11136a4c7c40a877b0ed2182410096450be22aa454c82b904c608b411982350bfe041e3198a1b1e4104162ef8ad681f703942f28ada81e728444da82b90b5628444da964514be4c7a077c61d044651647c3845d1aa247dca9940e581ca284454c8ad90cf626d434d9405108903ae445822e81cb177c56b8a11136a591407286091d762a641a7831713f903962ef9645136a284456b860915ba44dc41d8777172608d4a528a9881a7266419340cb8c523cba062c697008e17b425f8998817b008c54340b58b3653c41d2843f01ca034c07189be811b02bc101406d863a0c2a032cfc5008d016e020808d00ab256c02a8963008201944b385e50be22594065895880ab256c00789610bd6259c2f6827712b101064b4805512ba02d40208963001e258407780eb12b2016c4b386790d32166c056895f00da24e202dc05b00832574077895901d601041d7806512ce19c42a88fa912be24f449687df0856204400388a7128d02d602a896912b602f42f580c5016a259205ec05512ba256c4b3806512c6003c4b080ef12b212548048843100a34d202ac05512b603bc05e405592d203f44b380ef00a902f622080bd12c2003c375854f12c601945ca8966817b25a40758959088202f44b180f30bd6259a079c9590cf23d0c5a0405580ca258c4ac80f3001e258433c83cf0d320154421895f010f2014855406d8c1e259c079806512c6003c4b084b30c36259484d892b1086155c4028f7b1682256a020c06512ce021c4b080eb01de256435380410a6615342a9895f12ba156c1d78713293224f49c387df02fe060c212881112aa28c44f440418b2e01944b386e70ce21afc00389470c12010431c8823075201b2075c0ef12b203cc4b385eb12c603ec1a980eb01fb154c41240fb81de25640798967127a17944b285eb12c619c407d85510856001c4ab8bbb128d03ee077895901e6259c2f289650bd61b9c4ad80b50a9e2e52079c0650a02258c007896081df17c44b380651a5103ae4b080bd92b614fc2d586a7017a03164b180650bca259a05ac96300ca259c2f8895912ba150c37640658d2e019405a8969128e18242d5808d018a02dc4a4406581d601944ca896881d7257c354806512d202344ad8539168a181c5298bcd227d01964ab80650c75015693d84ad01be0154ada40cb8c0e13cc407866d10ea26544af40c592b614fc29c842d12c102fe2a88ef0817b2cbc4b240b592ce44dc42287a712ae02d4a798954816b44dc41d86a7128e508c05a895b003214ec4af40b59b42251a043c5e512c901062a086a10a762584449895e801f1bac930859b008215442f6952d016a567c31b92270bd637b430789e7017a03141e78b2d0b7611a42fc91e915fa155c0748087063a04cc05f800e810f50a418e81330ecd003e725800f1ca2021c71c40c58ce601042a886eb0d7e166c2de91c5204d02f637580410ce6154400386be816b02d42cd86eb2a5a41ba05ac6730082154437586bf0b3609b498c40898a8e))))) (q (q (q (ReplayFast.packedGroup 6 0x26c44c88e70bd6220c04980f711c249bc46c409b91ce052c04d813d012a026404988cb118a128c3f6414f8a76232a0a5c14f0086003c09e88cb11ce1ba409e89350ce2025404c815702d6001c35f854f12523abc3fa874f029505ae29d8095012605bc3a7819c82af001c473804f117d053e477813d012a026475b874720e23cf4465413d827a23bc473842d1166010c75b874d0f4a3b84476413d9166053c00386a711ce025404b85411d6e1d1c3a7900d21f240840ab813d02de06340b58902831b17ac473416f8cda2bc20b5c6a70ce21b9c77882e72be2238433f816b0cc60b3c76988c90c1e1ac49ce860711f105ae123816a827b19c447f82470dce3bc417388e10cfe04f4331816b9f1a3b34290834f24ca180209eced3027a183c28f939d284e23da0abc00711ce1534866414f80862024473414b9d6e2364095c00f008503de2f288e681c7070c5bd40d9824a016a06ac60901aa07d4045863d075207c4045811b2606344c93186a90d5626cc00c89a881ab18244a4808b8a82010a022c53d13da2f6c5be8a4b0cda521a010c569001600848658045095601b401684ef0cbe13c4a1e84cf2876001c4cb904d117a14a2022c06d004241240228025001612ac98581cd025a05dca1c81b901aa0034555808b1f86112c2808bd281ab4ed45fd8b2b15d2010c55780d50ab62b4a06ac0d5162e181c4c440d5abc62a7a045d01d111e05ac278904f011500b61ca943a8043496403684ab1fca00b4010899701a5008692c899700160c547f2908b00da53a4255800b008a496401680d502ae06447d685e1004a001c60c8dab1d9200843b9839509d235e432f89f90ca1035607181b301a713c46e084ec805b06dc845802524b21604245800b16ba44a40368fe529d2064425584d32c2e001c06983db00be014c08d85fd0cc6438c016865081a70e6c2fe40458902355c7f24025801600940038675008a154c6ed40458cea1a3425589a1207201142a595ad09b233da022c24700da002c00384ab008a1ad426984d11ba233fca1d8663072e04f2022c2470d1a001c31789c918120dcc8ed8d4f008a28c204dc00b000e1b8404d87870c5e57c406982471392476c60440d38016009205dc1c104fd026e812868d095606349b384ed0e3a3f92010c00700424db40f5408f8efe2a32038c1f10b6501b600382f3039a023ca1c8fe51d4e001c03685ed24ba1e3c0f583f702de522403882c3058a2c140a7820b09e101c60478fe51d4e50e403685ed000e49743c781eb29120fdc03885f9050603dc6514071811e01c43cc406d806601b2047c08f0a96153c005809b013a028406a80d9289a48ec51885810cb623ccadc409b877612ac5fc8ea7011e152c03680350296133c2a7800b132e4ab404d8247004a02ec2fe8da91bc902ee817896d1385026e0038603181227445b0902e80db16a4036408f87760f2c00386750d7e497468086310fc501b6122824280bb547c0f080348063017400e40298e86347c2098d4c803b08ec097400b803a0b44169800b005200c40508035073a57d40974031803a198c16882d3001600a42558603013e00d401883952be604ba018c029003a0b4416986630c06027c01a82350bfa183c005806d059e0b2434a82db095619d498594dd29120ff40f7815902a257ac095811d0aae4ba43b0809b04d609cc0478cd704720c14a4a9517034609043c08d69051a02ec0188abd0e46034c8638724806350a4018883b26a90906557824f285200c441d408f8d2a023a04dc1ef003a198c301809f00520b4416980350d2a002c167812b2bd64c2c2fe80070c3a2c7c04d847e83df0074169800b005204ba036c06d0c06027c01a83bf042101b605083808053002c09680288017007416982d1059e198c34a800700da07bc5ab80df2be250ac00593c283df07bc00e806d0cc612ac153901d1fca0f3459f8bec83df01b40f78240848717fc14b8602848312ac03682a7003a046c12a8fe50d2a12ac1e68053155e13bc1768d7880db007416882d3000e0904142803504860e54afa806c84ab1a542559493031d090e00e82d1000e090414284b084830074331944d003a0b4416982410de60812120c01d05a212c2018c791151e340c56a401d80620074036d259039900c600e92850b3616a434a8007095619d40a88fe502ba08fc1e68205050a0cea00ec695250a16a42d3801d0b36001c2558675011e0a145df833b005336740e6401da50a166c0a98031005200bc255801d047e20fc8de85f100d900760a982d300620074014802f095619d434a959d0ee648742e9406d82a60b4c017869500da592a11dc23f047612dc018801d005209046ba94e90cea154c0a18530848319cc11d801d02a61a542cc95d4847f054c34a841b2b3908ee017802900622efc0a986952b3a106c5bb89f481df03bc11c8da5132a4ab4ab2423981de4984a9989950b360f1cabe8d5104d602d2077c3c703ce03ba053cb19014e2a7207bc0f7084508be2cb82fe845b316435f41e183c2077c6fb905e842b0f8c20c42038bd626da0fbc70925f6347445541d989563f94277821509d9075625988af29fd072e8cb91ce83933fdc7ff85c11ef906e629984d10c4d06c633689b681db4c146bd40bb9be203d40768d048137026c3dc80bb08dd06a62a88824834f153c41241998a6a) (ReplayFast.packedGroup 6 0x581c6d983c7046a0d3c19280f314f908560fe8143108a1e9c4218805160e179c09481d5008621bc54d421190de2a520fec00d160e179c09481d5008629d45628a9b0cfa4de436f956c83f70b5448e41d589f607520d6c6d500350636354959a825741942c440ed811a0842067d49122a24f8a04dc1ad0319023604d80ed025602342c58b1505ae2d1431093ed019e268a095c0ed0256088c1358d508263002c4c8412b8136003c2f581fb286a04ac2f68aaf153e2af45468ae9092a0d5c09888d714f2002c4cc41fb8bd604ac2ef80ed03f6335c04d85bb0b7207f42f693551086211440287a7049e085418a800104a608ca12acb41157d08569aa88450f4e210c40288410f824984339825315262a4455084950a022bec54b800b17d62a541d383ab0429094e12994f31561094e2808b4129e62afa127ca8104ee29fa04dc24f01da16ec129826b04e6026c14f863684a703b42dc86730bfe1a8c3198a3508c20a0a127c0ed0b761af413e846c846708cc4d54245869630644cb88d1039e27e41b68342820b0b14b1740ed820a03b4339800711fa54cc31986351b063e1a00bc1ad002d041607685ed0ce6166ca998fc508c6117c1298a351f0d03ee37192ab01f618da076c0070bbe03b42f6800f039a054412286730b3654cc35f8bed10fe0412122c0ed0bda1adc3188635050e002c57f9532820b002c941855481db17ac18a85df0bda041412280ed2c424a6447e4105a442173c9888d150c6d03b62f6800f008e17ac2ef8001020a26ec0008ae5041a2c4458b849501d909162ef859f043e17ac18a804700022b94120c9bb041a29e211cc0f508ea053a119cd0f14d1084611183f3055241bc6a8420b97ba011a0f7c019015d07860a1883b0cd620745b1892083ab140456141c186d21e6c0a7414383c24d540f081c10dd61a7c89b85e7167e168430d8edb0286260c0a881ef042207548f480050415084676d861b0b421bacaf98f4507fe082e31b952d161d07be25a839d2be5050e33a84ab0a9e49646ce8143029208420f4c2cf06d6086487641e1960e070634f81c103c2002c0f4850101b507a60e081e90d3619ec89b81ef038207a489b85e3156107be2f68bc083d30784005869f0d3619ec89b81e90a0207bc2f38a6301aa301a0f7caab01aa291a0f4cbff01aa29720f0c69f0d3619ec89b8697177a179c59141c18382010c077869f0d3619ec89b84f70a02271c2f38b18838303bc34f869b0cee12ac00581b9008614040948ea7023506e633a8091a07252d483a84d4802f024400b41b3812221220c9c09122f5064604892a4831b0244868416b81221c6a0abc0912209053e048913082970244381413d84ea17ca09bca33148e53cc5164115801e17ca072c1930da5004e07285e510b2004c15980e50d82028c3708ad1141e182489188150ed226cc8008a71046601e4086c76100b5004e07286c1014616ac2f28a97141e080442c82eb1366205415c87690466004c790410786024d12072c6852476039430e8db303864ff2072cda51c09028e56a80a301ca04a407bc5f115a503962f6819f1769028e05180e502522a5c54285e701ee041c56840f7801a2c742f38bf5118627da051c0a301cb17b455340a382521a5c2f383c703d2003418a80a2815f080408d40a3963a2fd405189f6814b3a9c560409b8bf2119a04cc2f512e9025e6318c1302be314204acabd014a285a049c5410abe1622048c09b012220ec34d867b11c2177c04b809b012220ec459869b0c7e44dc0498095127609a444a4095812e026c048883b012a1a6c33d88e10d3e530c06a893709ee1414280892910f6262c09440978136024441d80950d3619ec470869f226e025c04c88a52986228427b85050a02227c435898b11390266057809b012220ec34d867b11c2530c04c85e7025102be04d80911076025434d867b11c21a7c89b800b125e13ec48c40978136024441d9137012e23bc04d809110761a6c33d88e10bc6026c048883b012a1a6c33d88e1015e1a7c00594c3121e13dc48840af8136024441d869b0cf6238431491010133026c04a809110761a7c28084fb00162b0a04bc09b012220ec34d867b11c244dc45294c30bc62284804889c812b024441d809b20fa22a2048c091012a1ddc3a4809b0126025c44c8099001e23640068609078e099c47781f116c6046c00c814e8133026c75b80e4812302443a485691d6e010a048c0af01321fbc45f80f701221b9404ac7911166025404b88ad204217bc19488ef11520d3c43c4099821a026444c81f10eee22cc049809704c20ae4441410d8296043204cc8c50132026c02387ef026e03da04cc8ef012a1e4445980972042026404a87ef1d5e026c0238749001e22b400c8eb7126104363f787911166025404c80971252247c7578933026e006449d9021120502be3bb809b0cd6024c04b8441027a23142a180af021a011c451860b04ca207415986a71aa224ea086c77703e2055c44c40af888202bc08d809a815f110408687ef0f2222cc048809711b222a407b9005015e22b2086c4410fde1e444598091012a025c46c80f70ce6166c0fe81fb022a12e4456902111de0cac347810c82af024c04b9636827b1f2c09e88c482971ddc0498097113218249998266827b0264049860720b103de04a8099118a3abc465409b9166)) (q (ReplayFast.packedGroup 6 0x594a025c41b013100fe36a82b101c500de18a8cce804f026420d802719ce33c401f8037193e0444063807f19dd00de0628cc90132179c20186730d66080428e825119c632d2013c099083619cc33a8321004e00fc025843518b5009e1908099018a106c2f3960f0d6603c43398675006e1c1487780270402465c28e825100f64adc062809718ae31844828c54804f009c037807f818a1acc31b860f0076155c33986bb0ce218742fc827f2c8e01f6a14873e80df009c19080f10076314c635815f23c2581464040378132100c06286730cea01f40ac815f012e31c40e5813f0261009e06286b30c6e183c04c841b01e21ae4232810300de0c8406280992c1e100c3398675004e1f5488b803700fa01fc0ac80970396053a01bc0370095040e01d85570d7219c433a862716864a445f1406f8132179c32a92210c05009e06280992c1e100c33980270402094401b807b00de026420180c5198e0604662407b8132100c062807a806f1ae42328321018a19cc35d8037007e1d742408c5a80f733046718cac80df338c65881811965009e062960f0096053c013815302060264201814f00fe1c343c1870521c243bc63c8c9b1962057c8f0806f0dde30b464382db197245a466f40278132100c062960f0096053c03f870521c219a46608c0d195a325c63b828d19c630b40af802700f5040e04c8403018a583c0a7807f0e1e1f5c38290e10ce619c40a981811966327463d828d19c630b4037815f00f60944b0f964681e3138c01d40998206026402780f1081e105c67441038132013c07880c50d6618dc061963081e3026402780c50d6618dc613840b0822308c0618c20813330a401d80c50ce619d4081848b026e332467383d7231a0e5490184e3088231346ba941918fa318c0788099193d04deb0a804e820733ac027840d19e103c62ea814e80f703c403d409984b6040a01dc099007630a204cc03b018a1acc31b86530cae583c09b818b19e205a40628671009e4f6420d8cc919ea336c67384750632026401f82f1196a33840d7828f0452064a0c5c13702a200ec9ab41698826339c06184e882a703146638c1b018e331209bc6530cae13b2088c0c5134900ee3298657037e0314088803b2c1e03d460d411198f604441908c60822304440b68cd8822319c4623403b8cea00ec60a8321182605a4099403b882e054c08887d5222e446c01d8159138204dc0bb817118a104de35c86bb0d6631cc0b4822c8077105c02780c50ca619d432b84ed09d20c8401d8cbd1876589c08591cf007e04fc649403b818a105c35986370ce20c6404c82db007604dc62b882918a900ee20b804f029e00ec1f54153818a105c35986370ca619c433a8657199631fc0c58cdd09d20c64190809905b6054c6328cb7239e01bc650418b8cb219c466e831505e20bd487641118b0a11d43398675093a126c201841708221104b06403b807600e401e8c53022230d20a7c14f0316305c1148c8c831708ac43e414f818a306c6488227194904fe115957a8263031464880f10ce23c2403e8c8d02b2057c649831905ea31aa088c1770221012e0988c210096305a09bc6730cea05b40e54131807e00f464b412982ea30ea086c923001a28a206ec98f01aa252a062c13f02021954a8682c6808b19d431386730ce2046cb238c0b046e0112044d26d279e5142027c04f018a2ab2027c131152202242f58aab029e013c021810d1546181c336814f026e04a432480dd293e2a94005859c821b001c04486e70ce2239407e8aa7154a156c08695e314d5013e044814f0bd62aac0948649000e013c1798aa301ba2a92086c089031604320a7c0890bd604a43248aab135a08bc504413da182053a09bc19f011104c6044819f156104a60448c1d0a8e151455181a915490456357920709924b4442f822510361712062c5e5011303145558aaf001a03145578089031a19ac0a1883d0c9204f4410812914122abc375811504ea186c5c99531023504a65558607155e19e40a188450f4e210c4028839201a04a4098889b147e28cc09b8455070e4df400c835f147a57bc0d9902c8263010c5578143108a1e9c0988a9129e629fa098caaf028620e48068845059e0b9c123875117660d3c0988b6716e2120c13d8b6a827b30745048533027a23d433a8c83149e2e320c6c0c50c89033e14780f502d502260a1883d10762aac33586090c920224af0818d15462a9455380190665031655780cf0422003c0768251028620e4806883b0fde1f6c2cd866b0c922ac40218c1d127e2a8c10a81d72a66019406283a9154a131449684a11fbe2a9a10acaa3001e010c0768ab1116e050c42287a71086201441c900d00322a4455395ef0c760e2c816835f0365075e007804301da2ac4a788a7f084a10dc0eb8aa684232abc0678143108a1e9c0768a0915622a44a79863b091229fa067c0cf011a2822067caaf01da033c535867d001e166c32485df135a1a6c697860b00862a945588aa3155a02b4afd8aa7003229fa067c59b152201940f88a6b0bbe26b40678aac81e7009405340cd9f520332053c0f3160e1a3402186e30c3a36cc36b834f0aae029c33d869b108a1e9c6a882b3070a55b454a41fd869e02a2079c0ed0bce04a40fe8215028621143d38843100a2c1c0ea868d008608440a188450f4e20ec3c884a90c9e) (q (ReplayFast.packedGroup 6 0x3ae0138ef081d3009c85140e3804e4aa206fc027073d031e0139038818b009c35f40c3804e199a060c6f1201502fe67d8751048e02f43988d6e8013009c0178beb0dfa002481740b3800e33ec3788baa814b009c34a94930ccd028e2a6801280a30274046809d0bbe0294a9990af1896014405381f1009e003c0ea85e90d32210489d8d9701b6028c4de8ae714f6083407540a3813a014405180a520d2004c027800f03aa177c2f486990b3602b404e85df014a014405190690026013c00781d50bd21a64421880501650296027809d001e01440ea85df014e17a434c883b0fb60ea40528013125a2b2c04e8051009e003c0ea85df0bd21a6442188050752029441d87db002624b4059d0ab158502a68558aca814b027417c80a3813a014402387b3013a013c2ef8047011a42bc62580c90309014604e804f0146177c2cd8065215e16ec62580a500a24a548b09439048501462dd90af0b36037c121916100a20612052c09d0b3601942dd93028147023404ec00d007101f630e8716807300e453a4053803242ac009403b8d3e210c402804321562b8a00bc503009d004e00b800f159e005c54b807d00a600ec3368ad30d12004c5388ad506b6025c51d89d6812f009c04e407d812e01f43048ace80fb01f4507409780fa17ac01d801714ae182404b407d804e00ec00b80a500fa2fdc30380a3179d02962f58027002e2b3c3038ab50147001c17b409d841e0bda04cc3af009d00ee00b80990076358454b80a715aa005c006814303c2211430486070f4e283c55a86eb00f653cc542403b813a00ec08d81f114762ad4303894880a7014c02d403b802e014c466805b00760efa02ec34b00b900ee01382f713ce00ea029c053013b005c04cc00f159d014e54b809d00a6028c0278159001a050c41d88450e921e9ca798a85014a3a9c13c8d611582066c0d084ff02fe0262052c09d00a6028c00b858304361a9c51d94531569027602980f7009d025e0078bf680fb003c00b4053812e014c08f9259002d014e00b858300fa2b4c10d85070d32210c39d805302cd026654b80170b06086c34c88450f4e0e1c1a7915d26b64eb412f8a71257e283a04bc07d02b2005c2c18279152e2b4c6b0821b0a0e029c34c8ad51076210c4e993ad0e921cec0cd8163034a04243a0818680ff525c68d407d82b2005c9a38313002e100c0ac89b300f2003c2f28acf0d4a35845608279075e13f439e401780fa025c00b81590d0e357a00bc07d00fe01f42f58acf00262b543539449002e2b042f28ad1165e03f455a401780fa17ac5678013012e29c456a8043152e005c4d9409780fa17ac56780130dce02443b08040812305640e6407f8be2013a03eca9700862b4c03f8a852892350c048807d14e202340768a0f15aa36349d6860b0a0213dc55a80a5009d02460a183c7108a2b543d3863b07160d3c3a88a0f057226ca03fcad300fe01f40a18843108a130440287a715aa028c280886e80ff03b42608ad480fb00e40068b1c80f7009c05f406fa4c22ddc2cd84ab0aa62674366405980b21404035c5ed009d0166305935a80a701e44d9404b83ea5422022c66d0c0e05bc80d8639207a1c043268dea802f13d43408545075e0d6caf1926d0f421e8c40687db0f12132c2628123024e192c32784a50b620b8c17281f3002d00fe1b681128043009c34b811b004212ac34a8090804b0f1c0538039001a2c0c012811b17de28944e282b904262ca49be4025814e0094100403d8b5200bc12682d503f603049e8403b8b5200bc00f87e3068a0d3201cc2db001a2a6c33e80390d3621143d382ac8073588c16d800d15c5009e03d8039004e05ec4a040398072009c32986750cae107c01d84ef1876042c09a403b8252009a01cccd90076335401c8cda80773364027803b080a334a01dc0270d7219cc33a805307ae0f741cb929908d100e601380c3083e334c01bc411009d009e06286b30ce219d404c8027006e18dc2118d9313ce04cc3ac4037818a1acc31b803b006e070c01c86b9091e00fc36a91d70bf202cca6b4037807a012c32c8671015200da01ec03d0ca6012c32c86712a2a196401c86bb068601ba01ec0c51aa100e601d8039004e194c32b87d88073026403e91e50d7219cc33a807f018a1acc04c86370c1e0164025814f004e100c01d85570072330c6578c99051a00f4ad58251008900e6062803b037a479435986370556123c02c960f12de012c0a78099080601ac3aa8039007a30d2035c04b029e026420180c5198a32c464d8c49051a00f412d95aa80b300ec0de809d004e026420186730caa19d46118c2508f20e4c2fe82bd01d2309cb318441088e110c6078c2100b20f7c035965680ff0cd48b1846919d901f6013842280f70314359863680df19cc338810c8097009c04c84030076155c06286730d761acc33a86370bce470c3078ba51a2e488413f801f0066011460b8c9d192232649078c8f1926018c239828b05ea0bbc6358c95035617240b5910308820f7c6da8c96808b19cc33886750095009e04c803b0aae031433986bb0d6619c433a80270bce18dc30780452386488460b827f0097591c053807c808b03143598637009600ec24586b90ce619540db806f0daa0ac44b7944d057a11b403d81c729ae1f74100804480f7009cb1d406f8076194c32c91b1004e) (ReplayFast.packedGroup 6 0x266a033c5ed007d014e01f806b226e210c402803500b214040294059807e016407689bc80b302a402c8ea700a2050c42287a700ce26a202cc0350a8200fc4d780bf137a023402c899a817f03b401f40a99352029c4de8035136213dc79b88450f4e019ea7989aa80931ef4009403f801a26da01ac043001a003c4db401d8bda0142006c00d0152003400e80cf03e2019c55982a5028620ec033866b0c0e050200ec1431076203406781f1014e019c01a8abf028620ec06781f1101a02fc01a80dd0dd6019c00e80491501007600e85ab06960b3c3a88f8d02a600fa06ec067152502fe0a1883b101a033c0f88067017e00d45498067019e07c40a1883b101a02fc01a80a7157e019c06781f1028620ec40680bf006a007442280dd059e10ec02140dd828621143d38738817f050c41d80cf03e202fa067c067023502fe05f82a511822b0a05fc067156502f61a582cf0032091c9e940a980160072034ccfb05ce091c05e80bf13b635ac218861f092100f61a58247007a1fc2024c143108a1e9c8a693ef0091019e00e80670f920332033c0dd001a050c00e8013001602a42f3800d02860374009801d001602a420180a7008621143d38843100a1104033806915422b9c56583870cf613dca8c956d071611d42ae80ce80d3050c42287a710724034220867901aa57bc2ad834f0ea203d40348afb09ee2a54a798a8281eb0d7c1b28a7c80d306ccab6838b1529019e033806913962372054c0a70086210c402883b0fb61a5c02789990b9a02a206ec01d0aa204d409b81e681ab050c41c900d10aa425c9c0860f034102ce83484b3047e370a045c425004b14ac0094021a2ae004a00ec00d028621143d380250b06035441d801d069a022c05986ab118200842a9814f140e53cc50c40b3804a160c06a801d1409022e012858301aa007450280250b0603540538a19001a00942c180d5028621143d394f3140d00960218025003a0d3409a4025801a050c41d880d107a046c0f882a50042181c2da83b1004a4fd4a118a0c804b181c335814c8043003408d81f1054a050c41d880d0b5621b48918a0b1576508c3498a3b040e4fd200ec01d011616ac098801d001a03540a8812b0042004c3038019023602cc5598695040d00860a188450f4e210c402873b05b60c7c01280f521560374280804f1d4e008207aca3701ea2542095c01d01b503d6282858d26120e2c85580f5051e04ac0b281af0ab207020a8c00d028620ec33585d9103a25241d481f10d52004c834811a803b0034098815124b2367400e930a82a30544009853b0d5200340a1883b0262508c00681431076317450687db249a13fc02d4151801a0b3c09881032a4a16540bf8151003200340a1883b0e9220342d5811b03e216bc3578a41109e04940cd4151912612b42d5811b28560fc4945414d875221d4997801282834fd440e41318b560022059c00d0286210c40284bd014e035402184f703a6282c84f81bf031900d63038912802310d408d4009801200d42c785910ada02740e381c502a202cc92880e700ba00441a682bd2a5a1bc40f486370cc2058a059c11b0402017600380c4806b02740d28009038a05449d08f45006a1bac8f4811b130e006c6c8863703ba0a841d14011801208040088130806b02740048853038a1a546a78151205e25340e38f8d0402046c0088be50495002602e81a5013a054434a80090166501c0f4814d042e00d40e740b3801201740c981a5013a054434a8c1929be0c245f8946505a246f402783a31ff2155c0d4400980ba064c0d2809d02a205dc0598695132e189c0a18843100a002462f8557036e067c2c4804280131a5400486650c862532004d2351832537c34a8009003e582c01a81cf036e0e8c278403587462912004c69504b22d4c004960b042e00d2059c09d00ba064c0d280b3059e050c41c900d10761fbc34a81ef0026179c2d0804f018606a425081bf02032b8c28980428167027416781a50202091202ec09d037a265c02e80b3020303e408087dc80bb017460c821d034a3064a6f809d0326189c0a188450f4e210c40281511b224a042ab804303562a0c56594f31529017660c81bd034a027400f802f00660b440a081e303ba040c876805d29bd050604e82d11832265c0e581bd000e05440ea90ed24422e6c5828bc509e205043f141d5836a2c344ef41cb837a001c92e41bd834a02740de855726a2004c0df8ae30ab6010a0dfc0d50086156c50c41bd832602740a18843100a06f402180d50c4e06ac50641bd8c4e050c421880500862b140d5c4f70b1106a631381d50256010a0c9c1a5013a054434a800b2bd612ac0db9495248e064c10385790235069604e8695014e002c2559555037248d408d8553053a15e20d0c3c50025067e05381d5009e46f41fd8832832b0eac02741938a9605220c6c0190025062e3539268830f28644de8a7b15422f6457341859012004a0c0c195127902ee0c28423009d009e01380ba82f7009c356416b804e222208ec027023905a6013904282c7009c187415f804e17420a4c0270291054e0138876829f009c6ed413f804e15fa09bc027149d04d601382f68263009c2154129804e3a0a093c0272b95048e01394568227009cae94111804e564a086c0270ee1042601394848207009c94140f7804e2d52078c02729c1)))) (q (q (ReplayFast.packedGroup 6 0xd5c363801d0b2600d2033c08d276a004404980ab015a010c0338047007e016452840ad815600e404693b50022024c0a9834b00b200d41ab8a3880cf14fc0558039011a4ed400180110d4e024c46080668157004404986410d0219fc00e806f0bce2cfc00380cd0016013c2128153008e00643fd804280cf019c51c40938052004401c8093001a18243058003008e003c2f68043007e05cc84f88050f4a02a68a78008812702a40238607012502a6014801101561bac0c4807b015102ae01c80290022010c01f95e3003a02ac02b8750815700a400880cd0153004c0438035007202a405687f4815300d401c835703ce02a411a8b9300de19fc055860f18d102b63d394f2815755fc3008003084a18247578f3d001a00642b48042815300d41ab86af0d4e0ca43cb8865015602a483f855b0086003c09a800302de011a054c6af0c821b0c05440ab86ae1abc5c492070c8201bc1aa8518815314543fa87f30f2e218c57a403f8aae00fa053c1490479019e42e834f06ae4e7401a87510039016605380670152243402c40a9814e019c449853b0025029e2a2801881032a4c55d8a6d17b2282a020c203001100a630e80290dc601041f98371014e020203ec3ad009d00a605380ef06ea1a3c014861d24760f1c6d9807d03da0d340e18487029e039c29996170a36004c6a880ff015217c459a80ba81531aa4037800300d6165c6e586090019029e91d810e813b01ac2d9405182ee05c40ec40418d1a01f46d981c3239a3542014cd510bce188c3718c6f1b4a48ec2ef85e5276a000c0148b0700a23aec00986a9009e0acc1a78107160a014c035903d075a0102014cebb013a0a8c0838029058a001c2ef925d02fa039a014cebb013a0a8c345934500522e4c197811309b61db2014c5e70bca053c75d809d0546013c3459345058e54142ef80ff040201ac59f8b930196585c01484db02be0ce4089409d8c461bfa04ac495009d010680d8040812702340014069869604145f78069022d00ee020949f00750006049800081070d2c0a986eb00f6003c21f83350375015e0da8083013a015ca6486e3027e4d34055858f2345015e04e834b069e0dbc04a800f0dd601ec0a982f30006016402b8871008e181c8b88038813b020c0da9155239a1a3c04a857300922c1204ac1b5269a020e04181b5012a354460c837e812b020c0da81cf01f21f72041c0830dd606d44c386eb035a18da041c6eb010603aa001c00315c1024e0018240811f000c04a40878006023a037c00315c901ae001964680cf000ca1b406580060fe202cc0031bd1015e0018bfa80ab000c1494053800614f2028c00317e5012600188e8808f000c55e404180062df201dc00317a900e60018a9e806b000c546401d800629e200cc003159100460018ae8801b000c50b4009800626ea002c2cf0185000e00c800d0072050c41d88430fb6201401d8035003a046c00580070d2a2b1400880050966054c0638043040a13dc02b8009158a2ae402a928f00c256942278002800b006401c803b006a003400e800b158a001456f867b00261a740048054803b0034571800b000e03345628135003a004a01fc55b009100ee07980188073027401ac08d0031007602980428033003400e8039003a001434b85f3000a003400e8adf0cf6080408d8ea7014e2b1400c80130d3a00240204019886e153400c80b2803b0074058804f008e54cc2cd800507520194076935510761f6c01a8acb0e5a00ea01ac01d0162014493080472a660f042cd820b16a6003c00280ed26aa036c2cd82f90d2a004c06184a1144500760768005001e4d54421880501b617b4027801d1432225c50386790d4e2c2c28080930a8200345a0909f0c1a3bb48ae858d06ba08e200ec00f01b600742cd8005121203b434b9355108a1e9c01a803f00b20b3c03381fd01a9019e8a78aa080b317b400e90af01da001400793551072403441d87ef01b653c4212843700260164547818300de3abc5654059a9e210dc00980050b361a5caf7860f2afe458c8f98d6d053e54b201fc01d215e00142f68c4b009e03b400793551086201406d859b007e01646f7806700261a5425981230175019e2808843100a02b42ad87451565016600e859b24c20164a2080b480b30074857859b24c250ac07b403f8a02095201dc2f90025001600285df013900162ef8059000a00fc16882cf04ea2e4c30d86eb2a1618da002c06b000a1684a26861b007603ec033403b80d6186c2638013007e2e4c16786650d26177c02181270bce52ac0278501001a00ea035c5df00b302bc01f82cf1726016403380a7029e152c5294067807e0b3c0a188450f4e177c0068ae3122a2a6a02cc271023500fe033805904ea01642d0892702061a4c06184a100d6010c04380050b42513434980c301a203841248219007e0abc06086dc810f186c3758081a0de18da035c5a10026029c0a185df001a288c571405980b2019e2d081030026249c0538693018612840a18839201a20ec3f785df001a040202cc5a10206042434980c300b2264c217811b23ee2cfc37593df29f101662d081030d26030c2d08b3f0dd60204a7c403f8b4218b410c9398806b00fc02c859b00ce00d4053944100a100d64de803f011a00d2029c4f71e6e021c42140358d4e00d4335805300ce01440a1883b03f2) (q (ReplayFast.packedGroup 6 0x6c02b80531fd9016600d80090b06113202bc01b00ae000c2c186c100120c44a66882e80af006c02ac5830399014e00b8051801e0212022c5dd008901262f58a9a808f0c4c0044045801205dc02d40338db626aa00dc043000617c400b80030012006c188805b015a00ca01fc60903c900ce09281331cf5006e00185e5002e006c01a803313722a7404b85451576000c54e86810d4e17ac56f83b1008900ce0018017003600d437486c1007e00cc119837b1a2e3da201fc003002e006c01a86a7012e00fc02385eb0f2626da023c003002e006c01a8097007e1ba410680130006345c2f883d7032a3dba01fc003041e1ba436089af041a17ac55c80811a2e3da41bd94cd16ba091c04180cb0c0100d600186a714d229dc33f85eb14ea1e4c53691e90aae2baa00dc017069e00c401a89a70a8a004453b803b1406006c4bf403b80061a9c11780398bd629d201ac00300620d6c2f28032803736f400d403380062a74119800f135600cc50385eb15360804524930d0d0602cc7a34033800600243748233001e005c03d81f7152606545988f6e806325cca0e402d952a0d6c5374025816a3d0200bc0170043189c29d8020802f005c0098ac4802f005c561800300421aa454a89b1003a17c42f28a0d158e001c0028135156500860c28002802f005c0148aca803b508ca464017802e29bc00186e70b060a6200cc0bd232e01a200bca950cda578c6c68607007e2aca009c5eb000500462f28002801f17c4001400d81e22cda005c00b001a36040578fe2801b02ac05f8d8680173f746bf80b31fb1002691c8002800b181c00240038002000a002c07d1ba9000e01c9371003100060058001000619b40104001800a009400092592006177c0098fcf001a019c35e808d0016003c93583c3075200a425581712a8e197c00e806f0d52002410680590126010c023808f00220254222845b006a214461c400d80023f3c03386a9011a00940059003001e49ac1d49259001a010c023808f012a310493b4013801e0094005800124b2001402d954f0632002403c8d7d002e010a007cfe50003000401685bb0f3100060168025001600142558013001e177c0378799062a265c069914701a2088400040138026177c085812f00160014037816d1b2e0002016c02d000a432a016c0250b32133c2de80670d7a02340168837005e0b5482f81df18ea5732016c4cf0b7a023441b8033131a05d42ef8dc9017500962f685e7001601bc036805900d6000c2cb8ea700a600a43a980108043006401c400b8be200840c7800b0bca1a1c028400b8016008600286871abe0084003812d095617ac3438005104a03f42b1925d099e05ec0b6812903d613bc5e5824702d5008601081a7005900864128021005217ac00286b50a66019c2a986a906a218dc30781b1109640344de89ab273a269a010c1a7000a17ac08f8029004200b401240219492591439f95df0112578c0bf85570ab60082016c02909561a1c86a9505104a158c033816d00e213b2012c02502f248e2012c5eb040200942f58201095617c43438031180222440b68087006e13bc69f80fd005900c609684ab0be21a1c002811101c603a406b8bbf00ae0ff487e8f250182076a012c5f11a8a3d1c0578f39099e2092005c0050626063a002c025000a1a5400584ab093e031c0ff4025800a004c00283d50016007c41b8fe480270f54a994005800a1ad42a7829900161a5425581b9000a154c0058053276a019c3548533002605fc426874d011e0672009c0050aa6002c009926b2bfe3f92009c00b00d600142a9800b00ce153c35e800d00a64ed43548013006a0b3c1a18347069e08d40a3803a8027060c0478dce800b3f3c0028799006204e43b095f508360472002c013000a012405340059f9e00c498580130242016c002802900aa01640058003023e12ac006942301161cdc400804300c202c40b34013800a00a402a80031f9e1e64018898b00de165c1d4800b1d4e014c02c809c800b3f3c255800500264c2c01895eb0e6657d2009cfcf0956004c3cc95e7077608ec02486cc80274ed425580930092010c053805b002e016401480430022062c35389070aae156c04a80250026011a045c0590006182401493b5008600440c5803f005201540018609276a0044023853f012a4d043ab87cd0aae156c0458456819718cc65140a9901a20aa002c695000900660658019001a0164014800f0022000c35394230151032e06586a700520042065c019001a010c0498c1f01531e84054404f8832013a061c405009d0306205804e817f102402740b5881a013a059c40f009d02c6209804e80eb01d4027407780ee013a057c415009d01e603c804e815b13f402740ab880e013a043c417009d021627a804e80e3143c2c04013886e004a033c54b00250196259801280af1a4412c401980520194307801900ae25fa00cc011011a4ed401c80350032010c1ab86a70126527a00cc039002200d41ab80650c1e02349da86a701260164425907121f2001c2b481530032004c04384a30652021428c4065807202349da801100ce02ac0218065006a0d5c353809300b2212c51c808717010196375808d00060044353809306960b9c075807b05e601bc29981bb00ca165c03840ab80ce004c29a8039011a4ed400886a701260664425834f06b6) (ReplayFast.packedGroup 6 0x26403c80ad000e01346c780c51f320f5c231832c808b01e40568da2806f218459e40318002015c62e402fa80253ca00fc5970ac9002e008800915be00244dc8009153a002c3078009003e094436088e3004e003c5458001002e0264017926d0f421e7c4068791201a04642d8402f8012183c0f9802b05664b4c1f7908e805700e431b40258002008200fc009001626e454e800906b62854304814503ea27f43d0879f046a2034806879d0b5d00360fa8a14801700240088a768013003c00980010012002c03980bb07ae01dc00680090016007c03980bb1f3201a405c8053010e009200fc00d0012002c03986c106f600c401b400b8b7e003c307800d00150026007860f0b7e0034004800b808e0f842fe806d02b90026007800903e2003401c80770d82183c0058013017218dc69980830d820dec018802e8017004c00481f1001a01dc36080b90b7e183c3f18083043e0dec02c808c80130024007800d01921b040099241040216fc975860f0fc6009c8cc837b001622c400080488013003400780450012004c2df8d470116350410f80710156007c69f800102190036001805b0c1e16fc02f800f001a018c0098201000602b4015806102c202bc0598e3b1e6a000438f406180be00340078013015a00ac30785bf00c608040328039011630cc31b402b80c20004463400d801e017c00185bf0c1e003400980b7040200ac7a08063966a0b3c031402b8b7e183c2e08f07244201bc0ae85fe801b017c307801300ca0804047800d00f2351c0158a0503ea2a22015c60f00ca01e42df82cf0056018c049400d8c1e019402f85bf012a0b3c031800d1b2a170404e8d5480c700e402280df0c6e5414200400d80ea025402f80130c1e0194001804500ee1844309867f00c600dc035806700fa170405f8e971ee2056c0068e4880fb08047a08f751d7e292499290c1070e06445c8406380c6183c015805f0026080403b86110c2616fc04f8f4114920d7c0ab911b264a01f47ba409f8b7e183c05a81c9013b00ac03e40959352023e02f80130402183c03286c1063e023c1ab8a491a8e01e44d5408f8b7e2cd43078065007200dc8df863680bf000c01c85bf0c1e003c02f83e10c6e17f40ae81551c11017e3078065012a003c3f185bf00be01e404780939b2a170403e8d5480bf0254007805f015a018600089b080bf183c2df800f0126017c2e0806081271f8c03ec06f02ba0742030c065001e355405a81c880bf018418f860f0c26184403b8065012a003c12885bf0d823654031807500fa3dd402f86f71fc60d5c4d5407d80d630cc7f18fa506ca052a02fc06504a200e47018f8b013e004c05d863700be2c147a081a3027a4c92032c00f000600e4b0c863680c3024c00785bf0c1e17f41f08ed30fc607442ff809500061b04000800700fa01840268f3100ca26a45418079015a065a049c60f012a003c00185bf0126180491082470002001c0ae804d00ce26a45418079015a35540cb85c109c6365204dc099002d024e3f185fb01250256001805a8127003c331866102d202840098045000e057427487f102aa121c582405d81460172047c001015a005a046cd810b82352a045cd390b82350203bc00f00ee183c044c013153622d416d867f0b7e1b044d582330112281c3f18027043e0dec0188a7d18621e2c7b5881704ae03047b4408980260b6c2df8251261a1a0c0fa8201017e02cc0008f071e764f1c10f4077801e0224308861305b6011c0ac835b011651fc0a2820d05721e8c3b287890462418c16f8077059a026a045c00100261a9c4db89b10c1202643c98dd5135e025c31340898c1e022433f8041041a0d6c16d86c10026236c509802715120b2c235408986b60b6c33f86c10c1e16ac33685970112022c1c387a10ff222144d480271335022e106835b01160b7c2cb820d06b619fc04685c722ca207a046c13b07c6215c278408b86b64b02044c64f06b619fc84384a1008a04ec89995e2804f25fc769834b048e020c5ae86610cc6196c579802681073af44bf8ed3048e53243318c2a80bf017c9b040098412002203ec0a5001101c697d800880df0bd4004406d82e20022001c003001101ae177800880cf0bc4004406589ba364202bc1cd160e016c033806504a204cc02b8013001e08040368017137a02b4353854500d6390412e825b272101ae2a2806a80db09440098201001e016c033806502660ae403c806d03ea2b140569401229d01b671b96191a1901ae1c587a1284626da033c05b152a019409989ab001e01e4056807e80cb019400886c5002606045dd928e80cb036454a40619fd20554526403780c200dc04380c11b0101866c28fe101663fb202cc0310e222a8201bcd87016a3f8a017c02f1fc63fb40618fdc805f00bc7f080ab1fb500be01b80c11fb100ae017802b003e245c12685fe80af19bc00b40539e8e02cc79f400d80021c7c2db800c809f00a44de404995de026451440038622000a022c687000500e63738002805b0ba453a401b802e000c00d8009005a0c4402d84f9008a049473d402d8036160c313805900a600b402880571002200c3ed87bf0092000c1ad800f009e00e2024c00300a217c40018049009f000c3438099098a128427783e3009d015e001868700360164029802d00a2160c31385870aae156c03284ec80a7))) (q (ReplayFast.packedGroup 5 0x26ba00bc001000a26c400686a7007e266a00ac001001e026a006c04f000b0034002801300222b7a006c00f0002001c00b8043160e0034002801315c6005453a800300b601e4947813300fd005e0098016802b00241068014802f001c2df800500522b8c0048055000629d4016801586b60052006c005002e2c1c0068042802f0004002801315c62b1400b800300b6003c0564017800e001453a835b0022002c56f802d002b4e74364885f0c9a1eea006c001002601445624005800200a4008800f000a2b2c57380990b2e0054006800300b602b400b87df102216b435782dd0e79005e00080292b4a2b2a006c015005200140088ae7007229ec106800d101620543fe8769167a4fbc118400d800200140148a7b001a00445738597001e2b2c04c8007105616c455f81f100d201645478023003e0acc307802a802b00040068029002200145738597001e2b2c04c800700f2016c0018a7b002a20ac2d88abf03e208ac0348023151d00560148011000a2b9c007807900b6000c53d800d11e216ac003880b0f0a1ff4a518b3d151e183c013400d8002003c01480051596026400880071432061c00b800300f2016a002c001001e004400380050006016c03c800d003228345638015263d0066006800f000a000c02d80790022001c04c80ad002e28542cb80190b5a1abc018873c8033000c02d88130fc2569200bc8a7002b1d8c025400d801e0014001805b00f2004400680250002000c02d8ac7013202b400386a70b5607943038abb00321b140178a8a801b000400780050006016c03c8007001a00541a78357002e0004001805b013202b43a889770e790056004800727aa481a006c0090cfe001c00683570229003600080390a6603ac1404005804a00342d5800b000e003c0088005273a21943d3926d000d00162d5800b005200e40008a6f14ee19fc353800514da0054021803500f6016200ac00114de02141f2805c801b00042d5800b00220034313801b000e00549ce80371429006e501803b14ed003600080210002003c008801b01ca21b404086a7001e0044002800d2079006e00386a7012e00745014007801e001c0098a9a800f004454e800700522a82003c0010b2e26ac54a8099000e281c3048cbb0b6a202c3fe8009293629a40018056800f00a40098001007a2a844d58a9b00222a74004800f000e29a41198b3d0112207c31985cf0ed2006c7aa80870461001e00089ab152a000c003805b0c665864022403d9542004c01e8011153900f60008a9b056626ac54a8009000e29a459e8819103e2034380882b06c62a4c01e8a7c800f000c000805b00722a6c4d58a95001e) (q (ReplayFast.packedGroup 2 0x481c04b885d015226ba009c0051371002e0058007001a00144d48011137219fc0048c6c80170004006800f000a001c00c805b000626c44d380130022010400589b9002a4e742cb885d101a2dd497e85b1135e1abc0f88069002d0066000800d0d4e00e40028159002201044d889b90122015c3c9899b00f6) (ReplayFast.packedGroup 1 0x1000a0044009800d0012002c003800f136202b4042804100b6010c0018033134e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38388 : (runProg 6 (evenMask 217) (s38388,get4 s38388 0) p38388).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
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
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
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
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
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
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h64 h78 h80 h84 h90 h96 h104 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38388 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5192 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1814,Z5845,Z1814,Z1814⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7003,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z165,(R (R (R Z4126 u26 26) u84 84) u90 90),Z165,Z165⟩,⟨(R Z1125 u118 118),(R (R Z5329 u26 26) u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1996 7),Z6238,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),Z7176,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4382,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1385,(R Z5436 u96 96),Z1385,Z1385⟩,⟨Z2259,Z6724,Z2259,Z2259⟩,⟨Z3339,(R Z7491 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u14 Z602 14),Z4847,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R Z1604 u96 96),(R Z5610 u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2451,Z6849,Z2451,Z2451⟩,⟨Z3547,(R Z7638 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3813,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z968 u84 84),Z5214,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u116 Z1860 116),Z5998,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7048 u104 104),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4227,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5351 u26 26) u90 90) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z6390,Z2083,Z2083⟩,⟨(R u116 Z3106 116),(R Z7234 u108 108),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u14 Z441 14),Z4551,(R u14 Z441 14),(R u14 Z441 14)⟩,⟨Z1459,Z5487,Z1459,Z1459⟩,⟨Z2330,(R Z6754 u28 28),Z2330,Z2330⟩,⟨Z3386,(R Z7518 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R Z5067 u84 84),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨(R u65 Z1701 65),Z5661,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6878 u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3615,Z7712,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u117 Z1053 117),Z5252,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1924,(R Z6061 u28 28),Z1924,Z1924⟩,⟨(R u57 Z2940 57),(R Z7091 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4272 u26 26) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1207 u56 56),(R (R Z5374 u26 26) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2149,Z6502,Z2149,Z2149⟩,⟨Z3211,(R Z7278 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4755 u84 84) u96 96),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1495 u125 125),(R Z5519 u96 96),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6799,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3445,(R Z7548 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5089 u84 84) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,Z5701,Z1744,Z1744⟩,⟨Z2632,Z6900,Z2632,Z2632⟩,⟨Z3656,(R (R Z7743 u28 28) u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z88,Z3884,Z88,Z88⟩,⟨(R Z1097 u30 30),Z5302,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1959,(R Z6150 u104 104),Z1959,Z1959⟩,⟨(R u121 Z2961 121),(R (R Z7133 u28 28) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4295 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1363 u28 28),(R (R Z5406 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2232 107),(R Z6586 u108 108),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3291 126),(R Z7356 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z561,(R (R Z4792 u26 26) u90 90),Z561,Z561⟩,⟨Z1565,Z5579,Z1565,Z1565⟩,⟨(R Z2423 u43 43),(R Z6825 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3506,(R (R Z7593 u28 28) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z845 65),(R Z5136 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1764,Z5761,Z1764,Z1764⟩,⟨(R u116 Z2694 116),(R Z6961 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3713,(R Z7777 u104 104),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3764,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5196 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1822,Z5862,Z1822,Z1822⟩,⟨(R u62 Z2790 62),Z7016,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z189,(R Z4131 u84 84),Z189,Z189⟩,⟨Z1129,(R (R Z5334 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u71 Z2019 71),(R Z6274 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),Z7185,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4440 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1390,Z5443,Z1390,Z1390⟩,⟨(R Z2264 u43 43),Z6731,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3353,Z7501,Z3353,Z3353⟩⟩,⟨⟨Z638,Z4853,Z638,Z638⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5636 u96 96),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6856,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3575,(R Z7656 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3822,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z976,Z5221,Z976,Z976⟩,⟨(R Z1894 u53 53),(R Z6014 u108 108),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2862 117),Z7057,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z286,(R (R Z4255 u26 26) u90 90),Z286,Z286⟩,⟨(R u71 Z1169 71),(R (R Z5356 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2102 57),(R Z6410 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7243 u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z464 u26 26),Z4567,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R Z1471 u30 30),Z5494,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2339,(R Z6760 u108 108),Z2339,Z2339⟩,⟨Z3413,(R (R Z7526 u28 28) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,Z5667,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6887,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3620,(R Z7719 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u117 Z1062 117),Z5258,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1930,Z6078,Z1930,Z1930⟩,⟨(R u57 Z2944 57),(R Z7103 u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4282 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,(R (R Z5380 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2161,(R Z6518 u108 108),Z2161,Z2161⟩,⟨(R Z3233 u64 64),(R Z7287 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z522,Z4773,Z522,Z522⟩,⟨(R Z1499 u125 125),Z5527,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2377 126),(R Z6808 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3452,(R Z7568 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R (R u80 (R Z805 u78 78) 80) u96 96),(R Z5101 u84 84),(R (R u80 (R Z805 u78 78) 80) u96 96),(R (R u80 (R Z805 u78 78) 80) u96 96)⟩,⟨Z1751,Z5712,Z1751,Z1751⟩,⟨(R u116 Z2642 116),Z6911,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3670,(R (R Z7750 u28 28) u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3978 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1102 u30 30),(R (R (R Z5314 u26 26) u90 90) u96 96),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6170,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2965,(R Z7141 u108 108),Z2965,Z2965⟩⟩,⟨⟨Z334,(R (R Z4308 u26 26) u90 90),Z334,Z334⟩,⟨Z1368,(R (R Z5417 u26 26) u90 90),Z1368,Z1368⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6634 u104 104),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R u126 Z3302 126),(R Z7365 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 Z573 80),(R (R Z4798 u26 26) u90 90),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1579,(R Z5588 u96 96),Z1579,Z1579⟩,⟨Z2429,Z6831,Z2429,Z2429⟩,⟨Z3515,(R Z7600 u104 104),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z853 65),(R Z5141 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1771,Z5772,Z1771,Z1771⟩,⟨(R u116 Z2700 116),(R Z6977 u104 104),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3729,Z7784,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,(R (R Z5201 u26 26) u90 90),Z938,Z938⟩,⟨Z1829,Z5955,Z1829,Z1829⟩,⟨Z2842,(R Z7023 u108 108),Z2842,Z2842⟩⟩,⟨⟨Z194,(R Z4170 u84 84),Z194,Z194⟩,⟨(R u7 Z1139 7),(R (R (R Z5340 u26 26) u90 90) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2024 u104 104),Z6358,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7209,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4487,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1430,Z5452,Z1430,Z1430⟩,⟨Z2310,(R Z6738 u28 28),Z2310,Z2310⟩,⟨Z3372,Z7506,Z3372,Z3372⟩⟩,⟨⟨(R Z647 u78 78),Z4866,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u1 Z1666 1),(R Z5645 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u80 Z2490 80),Z6863,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3591,(R (R Z7678 u104 104) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z995 u28 28) u52 52),Z5234,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u117 Z1900 117),Z6031,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7062,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4262 u26 26) u90 90) u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1175 71),(R (R Z5362 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),Z6426,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z7253 u28 28) u108 108),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z488 u78 78),Z4623,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1476,Z5508,Z1476,Z1476⟩,⟨(R Z2346 u125 125),Z6772,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3427,Z7533,Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1729,Z5681,Z1729,Z1729⟩,⟨(R Z2584 u52 52),(R Z6891 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3641,(R Z7733 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,Z5271,Z1076,Z1076⟩,⟨Z1939,Z6102,Z1939,Z1939⟩,⟨(R u57 Z2948 57),(R Z7118 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4286 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),(R (R Z5392 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2183 u108 108),(R Z6535 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3254,Z7323,Z3254,Z3254⟩⟩,⟨⟨(R u107 Z529 107),Z4783,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1554,Z5541,Z1554,Z1554⟩,⟨(R u126 Z2388 126),Z6812,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3489,Z7581,Z3489,Z3489⟩⟩,⟨⟨(R (R u80 Z809 80) u96 96),(R Z5107 u84 84),(R (R u80 Z809 80) u96 96),(R (R u80 Z809 80) u96 96)⟩,⟨Z1756,Z5731,Z1756,Z1756⟩,⟨(R u116 Z2647 116),Z6920,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3689,(R Z7758 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3987 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1107,(R (R Z5319 u26 26) u90 90),Z1107,Z1107⟩,⟨(R u7 Z1981 7),Z6190,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7152,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4312 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1373,Z5424,Z1373,Z1373⟩,⟨(R (R u107 Z2240 107) u108 108),(R (R Z6674 u104 104) u108 108),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3319,Z7377,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z578 80),(R Z4813 u96 96),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1594,(R Z5593 u96 96),Z1594,Z1594⟩,⟨(R u107 Z2434 107),(R Z6835 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3522,(R Z7608 u108 108),Z3522,Z3522⟩⟩,⟨⟨Z864,(R Z5149 u84 84),Z864,Z864⟩,⟨(R Z1790 u43 43),Z5788,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6987 u104 104),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3737,(R Z7798 u104 104),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z961,(R (R Z5207 u26 26) u90 90),Z961,Z961⟩,⟨(R Z1839 u52 52),Z5978,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2850 u56 56),Z7037,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4191 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5345 u26 26) u90 90) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2053 u56 56),Z6374,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7227,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4511,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5468,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2320,(R Z6743 u104 104),Z2320,Z2320⟩,⟨Z3380,Z7513,Z3380,Z3380⟩⟩,⟨⟨(R u14 Z657 14),Z4887,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1694 65),Z5655,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),(R Z6870 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3609,Z7699,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1046 u53 53),Z5247,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1909 117),Z6049,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2933 57),(R Z7085 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4266 u26 26) u90 90),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1193,(R (R Z5367 u26 26) u90 90),Z1193,Z1193⟩,⟨(R u121 Z2126 121),Z6470,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3205 126),Z7266,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4666,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1484,(R Z5513 u96 96),Z1484,Z1484⟩,⟨(R u62 Z2356 62),Z6793,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3434,(R Z7541 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1739,Z5688,Z1739,Z1739⟩,⟨(R u116 Z2590 116),Z6895,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3647,(R (R Z7737 u28 28) u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1083,Z5291,Z1083,Z1083⟩,⟨Z1949,(R Z6130 u28 28),Z1949,Z1949⟩,⟨(R u121 Z2953 121),(R Z7129 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4291 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1282 u90 90),(R (R Z5398 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2188 u108 108),(R (R Z6550 u28 28) u104 104),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3259 u125 125),Z7344,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z546,(R (R Z4787 u26 26) u90 90),Z546,Z546⟩,⟨Z1559,Z5559,Z1559,Z1559⟩,⟨Z2403,Z6820,Z2403,Z2403⟩,⟨Z3500,(R Z7589 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5125 u84 84) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1760,Z5738,Z1760,Z1760⟩,⟨Z2658,Z6950,Z2658,Z2658⟩,⟨Z3707,Z7769,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z161,Z4026,Z161,Z161⟩,⟨Z1114,(R (R Z5325 u26 26) u90 90),Z1114,Z1114⟩,⟨(R u7 Z1990 7),Z6210,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3019 57),(R Z7159 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4347,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1377,Z5430,Z1377,Z1377⟩,⟨Z2255,Z6717,Z2255,Z2255⟩,⟨Z3326,Z7387,Z3326,Z3326⟩⟩,⟨⟨Z586,Z4838,Z586,Z586⟩,⟨(R Z1600 u96 96),(R Z5600 u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u107 Z2439 107),(R Z6842 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3531,(R Z7619 u108 108),Z3531,Z3531⟩⟩,⟨⟨Z887,(R Z5171 u84 84),Z887,Z887⟩,⟨(R u107 Z1796 107),Z5830,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u117 Z2761 117),(R Z6994 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3754,(R (R Z7833 u104 104) u108 108),Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z913 u84 84),(R (R Z5193 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1818,Z5846,Z1818,Z1818⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7004 u104 104),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z166,(R (R (R Z4127 u26 26) u84 84) u90 90),Z166,Z166⟩,⟨(R Z1126 u118 118),(R (R Z5330 u26 26) u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1997 7),(R Z6254 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),Z7179,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z387,Z4399,Z387,Z387⟩,⟨Z1386,(R Z5437 u96 96),Z1386,Z1386⟩,⟨Z2260,Z6725,Z2260,Z2260⟩,⟨Z3341,Z7494,Z3341,Z3341⟩⟩,⟨⟨(R u14 Z609 14),Z4848,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1605,(R Z5615 u96 96),Z1605,Z1605⟩,⟨Z2454,Z6850,Z2454,Z2454⟩,⟨Z3550,(R Z7639 u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3816,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,Z5215,Z969,Z969⟩,⟨(R (R Z1866 u104 104) u108 108),Z6002,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u120 Z2856 120),(R Z7049 u108 108),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z247,Z4231,Z247,Z247⟩,⟨(R u71 Z1163 71),(R (R Z5352 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),Z6398,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u116 Z3115 116),Z7235,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u14 Z447 14),Z4558,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1461,Z5489,Z1461,Z1461⟩,⟨Z2332,Z6757,Z2332,Z2332⟩,⟨Z3388,(R Z7522 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z705,(R Z5071 u84 84),Z705,Z705⟩,⟨(R u65 Z1703 65),Z5662,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),(R Z6880 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3616,(R Z7713 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1054,Z5253,Z1054,Z1054⟩,⟨Z1925,(R Z6062 u28 28),Z1925,Z1925⟩,⟨(R u57 Z2941 57),Z7092,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4274 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u120 Z1212 120),(R (R Z5375 u26 26) u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2151,Z6506,Z2151,Z2151⟩,⟨Z3228,(R Z7279 u108 108),Z3228,Z3228⟩⟩,⟨⟨(R Z517 u43 43),(R Z4762 u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1496 u125 125),(R Z5520 u96 96),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 Z2365 62),Z6800,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3446,(R Z7552 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z751 71),(R Z5092 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,Z5707,Z1746,Z1746⟩,⟨(R Z2634 u52 52),Z6903,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3661,(R (R Z7744 u28 28) u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3885,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1098 u30 30),Z5306,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1968,(R Z6154 u108 108),Z1968,Z1968⟩,⟨(R u121 Z2962 121),(R Z7136 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4296 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1364 u28 28),(R (R Z5407 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2233 107),Z6602,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R (R Z7358 u28 28) u108 108),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z4793 u26 26) u90 90),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1566,Z5580,Z1566,Z1566⟩,⟨(R Z2426 u43 43),Z6826,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3509,(R Z7594 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z847 65),(R Z5137 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,Z5766,Z1765,Z1765⟩,⟨(R u116 Z2695 116),Z6965,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3715,(R Z7778 u108 108),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3775,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R (R Z5197 u26 26) u90 90),Z917,Z917⟩,⟨Z1823,Z5899,Z1823,Z1823⟩,⟨(R u62 Z2792 62),(R Z7017 u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4142 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1132 7),(R (R Z5335 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),(R Z6278 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3055 121),Z7204,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4464 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1391,Z5446,Z1391,Z1391⟩,⟨(R Z2267 u43 43),Z6732,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3355,Z7503,Z3355,Z3355⟩⟩,⟨⟨Z641,Z4857,Z641,Z641⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5637 u96 96),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6857,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3577,(R Z7669 u108 108),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z982,(R Z5222 u96 96),Z982,Z982⟩,⟨(R Z1895 u53 53),Z6026,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2863 117),(R Z7058 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z289,(R (R Z4258 u26 26) u90 90),Z289,Z289⟩,⟨(R u71 Z1171 71),(R (R Z5357 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6411 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7244 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z470,Z4582,Z470,Z470⟩,⟨(R Z1472 u30 30),Z5497,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2342 u125 125),Z6761,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3422,(R (R Z7527 u28 28) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z5075 u26 26) u84 84) u90 90) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1723,Z5670,Z1723,Z1723⟩,⟨Z2560,Z6888,Z2560,Z2560⟩,⟨Z3632,Z7720,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u117 Z1064 117),Z5266,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1931,(R Z6082 u104 104),Z1931,Z1931⟩,⟨(R u57 Z2945 57),(R Z7108 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4283 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),(R (R Z5381 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2162,Z6522,Z2162,Z2162⟩,⟨(R Z3234 u64 64),Z7313,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u107 Z523 107),Z4774,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u126 Z1535 126),Z5530,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2380 126),Z6809,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3454,Z7572,Z3454,Z3454⟩⟩,⟨⟨(R u80 (R Z806 u78 78) 80),(R (R Z5102 u84 84) u96 96),(R u80 (R Z806 u78 78) 80),(R u80 (R Z806 u78 78) 80)⟩,⟨Z1752,Z5715,Z1752,Z1752⟩,⟨(R u116 Z2643 116),(R Z6912 u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3672,(R (R Z7754 u28 28) u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3983,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,(R (R Z5315 u26 26) u90 90),Z1103,Z1103⟩,⟨(R Z1975 u118 118),Z6178,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7146,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4309 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1369,Z5419,Z1369,Z1369⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6638 u108 108),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7366 u108 108),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z574,Z4799,Z574,Z574⟩,⟨Z1590,(R Z5590 u96 96),Z1590,Z1590⟩,⟨Z2430,Z6832,Z2430,Z2430⟩,⟨Z3517,(R Z7601 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z854 65),(R Z5142 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1777,Z5773,Z1777,Z1777⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6978 u108 108),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3732,Z7786,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3782,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,(R (R Z5202 u26 26) u90 90),Z940,Z940⟩,⟨Z1831,Z5958,Z1831,Z1831⟩,⟨Z2843,Z7026,Z2843,Z2843⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4172 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5341 u26 26) u90 90) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2031,(R Z6362 u28 28),Z2031,Z2031⟩,⟨(R u121 Z3059 121),(R Z7217 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4492,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5453,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2316,Z6739,Z2316,Z2316⟩,⟨Z3373,(R Z7507 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R Z649 u78 78),Z4867,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u1 Z1672 1),(R Z5646 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6864 u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3593,(R Z7688 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5235 u96 96),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1902,Z6034,Z1902,Z1902⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7063 u104 104),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4263 u26 26) u90 90) u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1182,(R (R Z5363 u26 26) u90 90),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6430 u104 104),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3200 126),Z7259,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4627,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1478,(R Z5509 u96 96),Z1478,Z1478⟩,⟨Z2348,Z6773,Z2348,Z2348⟩,⟨Z3428,(R Z7534 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1734,Z5682,Z1734,Z1734⟩,⟨Z2585,Z6892,Z2585,Z2585⟩,⟨Z3642,(R Z7734 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,Z5275,Z1077,Z1077⟩,⟨Z1940,Z6114,Z1940,Z1940⟩,⟨(R u121 Z2949 121),Z7122,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4287 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R (R Z5395 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2185 u108 108),(R Z6538 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3255,Z7326,Z3255,Z3255⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4784 u26 26) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1555,Z5544,Z1555,Z1555⟩,⟨(R u126 Z2391 126),(R Z6813 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3491,Z7582,Z3491,Z3491⟩⟩,⟨⟨(R (R u80 (R Z810 u78 78) 80) u96 96),(R Z5108 u84 84),(R (R u80 (R Z810 u78 78) 80) u96 96),(R (R u80 (R Z810 u78 78) 80) u96 96)⟩,⟨Z1757,Z5732,Z1757,Z1757⟩,⟨(R u116 Z2648 116),Z6926,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3690,(R (R (R Z7759 u28 28) u104 104) u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3988 u26 26) u90 90),Z141,Z141⟩,⟨Z1108,(R (R Z5320 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u7 Z1984 7),(R Z6194 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7153 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4320 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1374,Z5425,Z1374,Z1374⟩,⟨(R u107 Z2241 107),(R Z6686 u104 104),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3321,(R Z7383 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z580,Z4824,Z580,Z580⟩,⟨Z1595,(R Z5596 u96 96),Z1595,Z1595⟩,⟨Z2435,(R Z6839 u28 28),Z2435,Z2435⟩,⟨Z3524,(R Z7613 u104 104),Z3524,Z3524⟩⟩,⟨⟨Z868,(R Z5150 u84 84),Z868,Z868⟩,⟨(R Z1791 u43 43),Z5821,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6988 u108 108),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3739,(R Z7799 u108 108),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3787,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z964 u84 84),Z5208,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u116 Z1847 116),Z5986,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7043 u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4205,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5346 u26 26) u90 90) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2054 u56 56),Z6378,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7229,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4516,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5472,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2323,(R Z6744 u108 108),Z2323,Z2323⟩,⟨Z3382,Z7515,Z3382,Z3382⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R Z5057 u26 26) u84 84) u90 90),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨(R u65 Z1695 65),Z5656,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6871,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3611,(R Z7701 u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1047 u53 53),Z5248,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u117 Z1911 117),Z6050,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2937 57),Z7088,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4268 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1199,(R (R Z5368 u26 26) u90 90),Z1199,Z1199⟩,⟨(R u121 Z2128 121),(R Z6478 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3206 126),(R Z7267 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z493,Z4691,Z493,Z493⟩,⟨Z1485,(R Z5514 u96 96),Z1485,Z1485⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6795,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3437,(R Z7542 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1740,Z5691,Z1740,Z1740⟩,⟨(R u116 Z2602 116),(R Z6896 u104 104),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3649,(R Z7740 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,Z5296,Z1088,Z1088⟩,⟨Z1950,Z6138,Z1950,Z1950⟩,⟨(R u121 Z2955 121),(R Z7130 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4292 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1341,(R (R Z5401 u26 26) u90 90),Z1341,Z1341⟩,⟨(R u107 Z2226 107),(R (R Z6554 u28 28) u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3260 u125 125),Z7347,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z548,(R (R Z4788 u26 26) u90 90),Z548,Z548⟩,⟨Z1560,Z5565,Z1560,Z1560⟩,⟨Z2404,Z6822,Z2404,Z2404⟩,⟨Z3501,(R Z7590 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5126 u84 84) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,Z5741,Z1761,Z1761⟩,⟨Z2659,Z6953,Z2659,Z2659⟩,⟨Z3708,(R Z7771 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z162,Z4027,Z162,Z162⟩,⟨Z1116,(R (R Z5326 u26 26) u90 90),Z1116,Z1116⟩,⟨(R u7 Z1992 7),(R Z6214 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),(R (R Z7163 u104 104) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4368,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1378,(R Z5431 u96 96),Z1378,Z1378⟩,⟨Z2256,Z6720,Z2256,Z2256⟩,⟨Z3328,(R (R Z7388 u104 104) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u80 Z589 80),Z4839,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R Z1601 u96 96),(R Z5601 u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u107 Z2440 107),(R (R Z6843 u28 28) u104 104),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3534,Z7622,Z3534,Z3534⟩⟩,⟨⟨Z897,(R Z5176 u84 84),Z897,Z897⟩,⟨(R u107 Z1799 107),Z5837,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u117 Z2764 117),(R Z6995 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3756,(R Z7836 u104 104),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5194 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1819,Z5852,Z1819,Z1819⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7005 u108 108),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z182,(R (R (R Z4128 u26 26) u84 84) u90 90),Z182,Z182⟩,⟨(R Z1127 u118 118),(R (R Z5332 u26 26) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2016 71),Z6258,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3045 121),Z7182,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4428 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1388,(R Z5438 u96 96),Z1388,Z1388⟩,⟨Z2261,(R Z6726 u104 104),Z2261,Z2261⟩,⟨Z3351,Z7495,Z3351,Z3351⟩⟩,⟨⟨Z615,Z4849,Z615,Z615⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5616 u96 96),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2459,(R Z6851 u104 104),Z2459,Z2459⟩,⟨Z3572,(R Z7646 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3818,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,Z5216,Z971,Z971⟩,⟨Z1871,Z6006,Z1871,Z1871⟩,⟨(R u120 Z2858 120),Z7054,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u14 Z267 14),Z4251,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u71 Z1165 71),(R (R Z5353 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2091 57),Z6406,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3120 u108 108),Z7239,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u14 Z453 14),Z4562,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1469 u30 30),Z5492,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2334,Z6758,Z2334,Z2334⟩,⟨Z3390,(R Z7524 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z716 7),(R Z5072 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z5665,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),Z6884,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3618,(R Z7714 u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u117 Z1056 117),Z5256,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1927,(R Z6063 u28 28),Z1927,Z1927⟩,⟨(R u57 Z2942 57),(R Z7097 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4275 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1224 120),(R (R Z5376 u26 26) u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2157,Z6510,Z2157,Z2157⟩,⟨Z3231,Z7280,Z3231,Z3231⟩⟩,⟨⟨(R Z518 u43 43),(R Z4766 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1497 u125 125),Z5525,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6801 u104 104),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3449,Z7556,Z3449,Z3449⟩⟩,⟨⟨(R u80 Z791 80),(R Z5096 u84 84),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1749,Z5710,Z1749,Z1749⟩,⟨(R Z2635 u52 52),Z6906,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3663,(R Z7748 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3886,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1100 u30 30),Z5312,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6158,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z2963 121),Z7139,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4306 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1365 u28 28),(R (R Z5410 u26 26) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2234 107),(R Z6610 u104 104),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3293 126),Z7362,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z4794 u26 26) u90 90),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1569,Z5586,Z1569,Z1569⟩,⟨(R Z2427 u43 43),(R Z6829 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3510,(R Z7596 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u65 Z849 65),(R Z5138 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1766,Z5767,Z1766,Z1766⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6966 u104 104),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3725,(R Z7782 u104 104),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3776,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z926,(R (R Z5198 u26 26) u90 90),Z926,Z926⟩,⟨Z1825,Z5923,Z1825,Z1825⟩,⟨(R (R Z2795 u53 53) u56 56),(R Z7018 u108 108),(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4150 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u7 Z1135 7),(R (R Z5338 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z6350,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7207,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4468 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1392,Z5447,Z1392,Z1392⟩,⟨Z2268,Z6734,Z2268,Z2268⟩,⟨Z3357,Z7504,Z3357,Z3357⟩⟩,⟨⟨Z644,Z4861,Z644,Z644⟩,⟨Z1659,(R Z5641 u96 96),Z1659,Z1659⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6858 u104 104),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3579,(R Z7673 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3824,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z5223,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1897 u53 53),Z6029,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2864 117),Z7059,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z292,(R (R Z4259 u26 26) u90 90),Z292,Z292⟩,⟨(R u71 Z1172 71),(R (R Z5358 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),Z6418,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z3181 62),(R Z7248 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z481,Z4586,Z481,Z481⟩,⟨Z1474,Z5498,Z1474,Z1474⟩,⟨(R Z2344 u125 125),Z6767,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3424,(R Z7530 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,Z5671,Z1724,Z1724⟩,⟨(R Z2581 u52 52),Z6889,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3633,Z7722,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u117 Z1067 117),Z5267,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1934,(R Z6086 u108 108),Z1934,Z1934⟩,⟨(R u57 Z2946 57),Z7112,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4284 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1251 57),(R (R Z5390 u26 26) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2171,(R Z6533 u28 28),Z2171,Z2171⟩,⟨(R Z3235 u64 64),Z7314,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z525,Z4777,Z525,Z525⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z5531,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u126 Z2382 126),Z6810,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3456,(R Z7574 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R (R u80 (R Z807 u78 78) 80) u96 96),(R Z5103 u84 84),(R (R u80 (R Z807 u78 78) 80) u96 96),(R (R u80 (R Z807 u78 78) 80) u96 96)⟩,⟨Z1753,Z5716,Z1753,Z1753⟩,⟨(R u116 Z2645 116),(R Z6913 u108 108),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3675,(R (R Z7755 u28 28) u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3985 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1104,(R (R Z5316 u26 26) u90 90),Z1104,Z1104⟩,⟨(R (R Z1976 u104 104) u118 118),Z6182,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7147 u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4310 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1370,Z5420,Z1370,Z1370⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6654 u104 104),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3317,Z7367,Z3317,Z3317⟩⟩,⟨⟨Z575,(R Z4800 u96 96),Z575,Z575⟩,⟨Z1591,(R Z5591 u96 96),Z1591,Z1591⟩,⟨(R u107 Z2432 107),Z6833,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3519,Z7605,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z856 65),(R Z5146 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1787 u43 43),Z5777,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6983,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3733,(R (R Z7787 u104 104) u108 108),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3783,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,(R (R Z5203 u26 26) u90 90),Z943,Z943⟩,⟨Z1833,Z5962,Z1833,Z1833⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R Z7027 u104 104) u108 108),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4187 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5342 u26 26) u90 90) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2041,Z6366,Z2041,Z2041⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7221,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4494,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5456,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2318,Z6741,Z2318,Z2318⟩,⟨Z3375,(R Z7508 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R Z650 u78 78),Z4882,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1689 65),(R Z5652 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,(R Z6865 u108 108),Z2507,Z2507⟩,⟨Z3595,(R Z7691 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3841,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R Z5237 u96 96),Z1023,Z1023⟩,⟨(R u117 Z1903 117),Z6046,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z7064 u108 108),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4264 u26 26) u90 90) u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1183,(R (R Z5365 u26 26) u90 90),Z1183,Z1183⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6434 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3202 126),(R Z7261 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z490 u90 90),Z4647,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1479,(R Z5510 u96 96),Z1479,Z1479⟩,⟨(R u62 Z2351 62),(R Z6774 u104 104),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3430,Z7539,Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1735,Z5685,Z1735,Z1735⟩,⟨(R Z2586 u52 52),Z6893,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3644,(R Z7735 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,Z5276,Z1079,Z1079⟩,⟨Z1943,Z6118,Z1943,Z1943⟩,⟨(R u121 Z2951 121),(R Z7124 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4288 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1279 121),(R (R Z5396 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2186 u108 108),(R Z6542 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3257,(R Z7328 u108 108),Z3257,Z3257⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4785 u26 26) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1556,Z5549,Z1556,Z1556⟩,⟨(R Z2396 u78 78),(R Z6814 u108 108),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3495,(R Z7584 u108 108),Z3495,Z3495⟩⟩,⟨⟨Z811,(R Z5114 u84 84),Z811,Z811⟩,⟨Z1758,Z5736,Z1758,Z1758⟩,⟨(R u116 Z2649 116),(R Z6928 u108 108),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3691,(R (R Z7762 u28 28) u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z159,Z4006,Z159,Z159⟩,⟨Z1110,(R (R Z5321 u26 26) u90 90),Z1110,Z1110⟩,⟨(R u7 Z1986 7),Z6198,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7154 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4322,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1375,Z5426,Z1375,Z1375⟩,⟨Z2253,(R Z6690 u108 108),Z2253,Z2253⟩,⟨Z3322,(R Z7384 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u80 Z583 80),Z4825,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1597,(R Z5597 u96 96),Z1597,Z1597⟩,⟨Z2437,(R Z6840 u28 28),Z2437,Z2437⟩,⟨Z3525,(R Z7614 u108 108),Z3525,Z3525⟩⟩,⟨⟨Z877,(R Z5156 u84 84),Z877,Z877⟩,⟨Z1792,Z5823,Z1792,Z1792⟩,⟨(R u117 Z2757 117),(R Z6992 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3741,(R (R Z7808 u104 104) u108 108),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R Z5209 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1848,(R Z5990 u28 28),Z1848,Z1848⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7044,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4207,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5347 u26 26) u90 90) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2055 u56 56),(R Z6382 u104 104),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7232,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z436,Z4524,Z436,Z436⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5482,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2325,Z6752,Z2325,Z2325⟩,⟨Z3384,Z7516,Z3384,Z3384⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R Z5059 u84 84),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨(R u65 Z1698 65),Z5657,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),Z6873,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,(R Z7707 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1049 u53 53),Z5250,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1914 117),Z6051,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2938 57),Z7089,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4270 u26 26) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1203,(R (R Z5371 u26 26) u90 90),Z1203,Z1203⟩,⟨Z2136,(R Z6494 u28 28),Z2136,Z2136⟩,⟨(R u126 Z3209 126),(R Z7273 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z499,(R (R (R Z4752 u26 26) u84 84) u90 90),Z499,Z499⟩,⟨Z1487,(R Z5515 u96 96),Z1487,Z1487⟩,⟨(R u62 Z2360 62),(R Z6796 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3439,Z7546,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1741,Z5692,Z1741,Z1741⟩,⟨(R Z2611 u118 118),(R Z6897 u108 108),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3651,(R Z7741 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1089,Z5297,Z1089,Z1089⟩,⟨Z1955,Z6142,Z1955,Z1955⟩,⟨(R u121 Z2956 121),(R Z7131 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4293 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1358,(R (R Z5402 u26 26) u90 90),Z1358,Z1358⟩,⟨(R u107 Z2228 107),(R Z6558 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3261 u125 125),(R Z7349 u108 108),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z550,(R (R Z4789 u26 26) u90 90),Z550,Z550⟩,⟨Z1562,Z5571,Z1562,Z1562⟩,⟨Z2405,Z6823,Z2405,Z2405⟩,⟨Z3503,(R Z7591 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z840 65),(R Z5127 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,Z5742,Z1762,Z1762⟩,⟨Z2665,(R Z6954 u104 104),Z2665,Z2665⟩,⟨Z3710,(R Z7772 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z163,Z4030,Z163,Z163⟩,⟨Z1119,(R (R (R Z5327 u26 26) u90 90) u96 96),Z1119,Z1119⟩,⟨(R u7 Z1993 7),(R Z6218 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),(R Z7167 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4372 u96 96),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1379,(R Z5432 u96 96),Z1379,Z1379⟩,⟨Z2257,(R Z6721 u28 28),Z2257,Z2257⟩,⟨Z3333,(R Z7392 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R Z596 u108 108),Z4842,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1602 u96 96),(R Z5606 u96 96),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u107 Z2444 107),(R (R Z6844 u28 28) u108 108),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3545,(R (R Z7623 u104 104) u108 108),Z3545,Z3545⟩⟩,⟨⟨Z909,(R Z5177 u84 84),Z909,Z909⟩,⟨(R u107 Z1805 107),Z5841,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z6996 u28 28) u104 104),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨Z3757,(R (R Z7843 u104 104) u108 108),Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z915 u90 90),(R (R (R Z5195 u26 26) u90 90) u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1820,Z5856,Z1820,Z1820⟩,⟨(R u62 Z2789 62),Z7010,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4130 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1128 u118 118),(R (R Z5333 u26 26) u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2018 71),Z6270,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7184 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4430 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1389,(R Z5441 u96 96),Z1389,Z1389⟩,⟨Z2262,(R Z6727 u108 108),Z2262,Z2262⟩,⟨Z3352,(R Z7497 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z625,Z4852,Z625,Z625⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5631 u96 96),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2475 u64 64),(R Z6852 u108 108),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3574,Z7654,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3821,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z973,Z5220,Z973,Z973⟩,⟨Z1893,(R Z6010 u104 104),Z1893,Z1893⟩,⟨(R u120 Z2860 120),Z7055,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z270,(R (R Z4254 u26 26) u90 90),Z270,Z270⟩,⟨(R u71 Z1167 71),(R (R Z5355 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2100 57),(R Z6409 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7242,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u14 Z458 14),Z4564,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R Z1470 u30 30),Z5493,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2336,(R Z6759 u104 104),Z2336,Z2336⟩,⟨Z3412,(R Z7525 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,Z5666,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6885,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3619,(R Z7718 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u117 Z1058 117),Z5257,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1928,Z6074,Z1928,Z1928⟩,⟨(R u57 Z2943 57),Z7101,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4276 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5377 u26 26) u90 90),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2159,(R Z6514 u104 104),Z2159,Z2159⟩,⟨(R Z3232 u64 64),(R (R Z7283 u104 104) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4768 u26 26) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1498 u125 125),Z5526,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6802 u108 108),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3451,(R (R Z7557 u104 104) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u80 Z802 80),(R Z5100 u84 84),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1750,Z5711,Z1750,Z1750⟩,⟨(R Z2637 u52 52),Z6909,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3665,(R (R Z7749 u28 28) u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3903 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z5313 u26 26) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6166,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7140 u104 104),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4307 u26 26) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1366 u28 28),(R (R Z5411 u26 26) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2235 107),(R Z6614 u108 108),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7364,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z4797 u26 26) u90 90),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1574,(R Z5587 u96 96),Z1574,Z1574⟩,⟨(R u107 Z2428 107),Z6830,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3512,Z7599,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z851 65),(R Z5140 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1768,Z5768,Z1768,Z1768⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6976,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3727,(R Z7783 u108 108),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3778,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z935,(R (R Z5200 u26 26) u90 90),Z935,Z935⟩,⟨Z1827,Z5954,Z1827,Z1827⟩,⟨Z2825,(R Z7022 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R Z192 u84 84),(R Z4166 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u7 Z1137 7),(R (R Z5339 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),Z6354,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3057 121),Z7208,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4475,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1393,Z5449,Z1393,Z1393⟩,⟨Z2295,Z6735,Z2295,Z2295⟩,⟨Z3359,Z7505,Z3359,Z3359⟩⟩,⟨⟨(R Z646 u78 78),Z4862,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u1 Z1663 1),(R Z5642 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u80 Z2484 80),(R Z6859 u108 108),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3589,(R Z7674 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3825,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z5233,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1899,Z6030,Z1899,Z1899⟩,⟨(R u117 Z2865 117),Z7060,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4260 u26 26) u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1174 71),(R (R Z5361 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z6422,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3191 62),(R Z7251 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4587,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1475,Z5502,Z1475,Z1475⟩,⟨(R Z2345 u125 125),Z6770,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3425,Z7532,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,Z5680,Z1726,Z1726⟩,⟨(R Z2582 u52 52),Z6890,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3635,(R (R Z7723 u104 104) u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1070,Z5270,Z1070,Z1070⟩,⟨Z1937,Z6098,Z1937,Z1937⟩,⟨(R u57 Z2947 57),(R Z7114 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4285 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1274 121),(R (R Z5391 u26 26) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2180,(R Z6534 u28 28),Z2180,Z2180⟩,⟨Z3246,(R Z7322 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R u107 Z526 107),Z4778,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1553,Z5534,Z1553,Z1553⟩,⟨(R u126 Z2386 126),Z6811,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3458,(R Z7578 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R u80 (R Z808 u78 78) 80) u96 96),(R Z5105 u84 84),(R (R u80 (R Z808 u78 78) 80) u96 96),(R (R u80 (R Z808 u78 78) 80) u96 96)⟩,⟨Z1755,Z5730,Z1755,Z1755⟩,⟨(R u116 Z2646 116),Z6918,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3679,(R Z7756 u28 28),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3986 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R (R Z5317 u26 26) u90 90),Z1105,Z1105⟩,⟨Z1977,Z6186,Z1977,Z1977⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7148 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4311 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1372,Z5421,Z1372,Z1372⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6658 u108 108),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3318,(R Z7373 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z577 80),Z4812,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1592,(R Z5592 u96 96),Z1592,Z1592⟩,⟨(R u107 Z2433 107),(R Z6834 u104 104),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3521,(R Z7607 u104 104),Z3521,Z3521⟩⟩,⟨⟨Z859,(R Z5147 u84 84),Z859,Z859⟩,⟨Z1788,Z5782,Z1788,Z1788⟩,⟨(R u116 Z2706 116),Z6986,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3735,(R Z7793 u108 108),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3784,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,(R (R Z5206 u26 26) u90 90),Z958,Z958⟩,⟨Z1836,Z5974,Z1836,Z1836⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7033 u108 108),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4189 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5344 u26 26) u90 90) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2052,Z6370,Z2052,Z2052⟩,⟨Z3071,(R Z7223 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z428 65),Z4510,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5462,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2319,Z6742,Z2319,Z2319⟩,⟨Z3378,(R Z7512 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z651,Z4883,Z651,Z651⟩,⟨(R u65 Z1692 65),Z5653,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),(R Z6869 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,(R (R Z7693 u28 28) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨Z1044,(R Z5246 u96 96),Z1044,Z1044⟩,⟨(R u117 Z1905 117),Z6047,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z7084,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4265 u26 26) u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1187,(R (R Z5366 u26 26) u90 90),Z1187,Z1187⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6438,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3203 126),Z7262,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4651,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1481,(R Z5511 u96 96),Z1481,Z1481⟩,⟨(R u62 Z2354 62),(R Z6775 u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3433,Z7540,Z3433,Z3433⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1738,Z5687,Z1738,Z1738⟩,⟨(R u116 Z2589 116),Z6894,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3645,(R (R Z7736 u28 28) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,Z5290,Z1082,Z1082⟩,⟨Z1945,Z6126,Z1945,Z1945⟩,⟨(R u121 Z2952 121),(R Z7128 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4290 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1280 121),(R (R Z5397 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2187,(R Z6546 u28 28),Z2187,Z2187⟩,⟨(R Z3258 u125 125),Z7337,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z540,(R (R (R Z4786 u26 26) u90 90) u96 96),Z540,Z540⟩,⟨Z1557,Z5550,Z1557,Z1557⟩,⟨Z2401,Z6818,Z2401,Z2401⟩,⟨Z3498,(R Z7588 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5117 u84 84) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1759,Z5737,Z1759,Z1759⟩,⟨Z2655,Z6947,Z2655,Z2655⟩,⟨Z3696,(R (R Z7765 u28 28) u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z160,Z4010,Z160,Z160⟩,⟨Z1113,(R (R Z5322 u26 26) u90 90),Z1113,Z1113⟩,⟨(R u7 Z1987 7),Z6202,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3018,(R Z7158 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z361 71),Z4327,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1376,Z5429,Z1376,Z1376⟩,⟨Z2254,Z6713,Z2254,Z2254⟩,⟨Z3323,Z7385,Z3323,Z3323⟩⟩,⟨⟨(R u80 Z584 80),(R Z4837 u96 96),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1598,(R Z5598 u96 96),Z1598,Z1598⟩,⟨(R u107 Z2438 107),(R Z6841 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3528,(R Z7618 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R Z885 u26 26),(R Z5166 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u107 Z1793 107),Z5826,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u117 Z2758 117),(R Z6993 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3753,(R (R Z7823 u104 104) u108 108),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3792,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),Z5212,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 Z1854 116),Z5994,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7047,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4215,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5350 u26 26) u90 90) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2056 u56 56),(R Z6386 u108 108),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7233 u104 104),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z440,Z4531,Z440,Z440⟩,⟨Z1447,Z5486,Z1447,Z1447⟩,⟨Z2326,Z6753,Z2326,Z2326⟩,⟨Z3385,(R Z7517 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5062 u84 84),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u65 Z1700 65),Z5658,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),(R (R Z6874 u104 104) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3614,(R Z7708 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1051,Z5251,Z1051,Z1051⟩,⟨Z1919,Z6059,Z1919,Z1919⟩,⟨(R u57 Z2939 57),(R Z7090 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4271 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1205 u56 56),(R (R Z5372 u26 26) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2140,Z6498,Z2140,Z2140⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7274 u108 108),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z514,(R Z4754 u84 84),Z514,Z514⟩,⟨Z1490,(R Z5516 u96 96),Z1490,Z1490⟩,⟨(R u62 Z2362 62),Z6798,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3443,(R Z7547 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z748 71),(R Z5088 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,Z5696,Z1743,Z1743⟩,⟨Z2613,Z6898,Z2613,Z2613⟩,⟨Z3654,(R Z7742 u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1092,Z5301,Z1092,Z1092⟩,⟨Z1957,Z6146,Z1957,Z1957⟩,⟨(R u121 Z2957 121),(R (R Z7132 u28 28) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4294 u26 26) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1362 u28 28),(R (R Z5403 u26 26) u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2230 107),Z6578,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3263 u125 125),(R Z7353 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z555,(R (R Z4791 u26 26) u90 90),Z555,Z555⟩,⟨Z1563,Z5576,Z1563,Z1563⟩,⟨Z2411,(R Z6824 u104 104),Z2411,Z2411⟩,⟨Z3505,(R (R Z7592 u28 28) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z843 65),(R Z5130 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,Z5746,Z1763,Z1763⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6955 u108 108),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3712,Z7776,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z164,Z4042,Z164,Z164⟩,⟨(R Z1124 u118 118),(R (R Z5328 u26 26) u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1995 7),Z6222,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3029 57),(R Z7169 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4379,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1384,(R Z5433 u96 96),Z1384,Z1384⟩,⟨Z2258,Z6723,Z2258,Z2258⟩,⟨Z3337,(R Z7394 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z599,Z4843,Z599,Z599⟩,⟨(R Z1603 u96 96),(R Z5607 u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u107 Z2446 107),Z6848,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3546,Z7637,Z3546,Z3546⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5185 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z1808 107),Z5842,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z6997 u28 28) u108 108),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨Z3758,(R (R Z7845 u104 104) u108 108),Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38388 ok38388)
