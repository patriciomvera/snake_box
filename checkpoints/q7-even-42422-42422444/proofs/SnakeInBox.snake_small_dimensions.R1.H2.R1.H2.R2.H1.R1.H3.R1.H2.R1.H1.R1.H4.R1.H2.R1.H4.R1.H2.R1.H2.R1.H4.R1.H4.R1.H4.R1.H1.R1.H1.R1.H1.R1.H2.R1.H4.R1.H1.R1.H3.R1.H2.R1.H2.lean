import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s20738 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15301640216) (lf 90117) (lf 90117)) (node (lf 24741897609229) (lf 1117009263874277460) (lf 24741897609229) (lf 24741897609229)) (node (lf 14967054535) (lf 909828290939273254) (lf 14967054535) (lf 14967054535)) (lf 3293455)) (node (node (lf 9740205143287027277830) (lf 116560715481146) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1499191) (lf 630578721601978376) (lf 1499191) (lf 1499191)) (lf 6913040483) (lf 3195205)) (node (node (lf 10256524826167014998022) (lf 1026915279751938092) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115691405487) (lf 999873891047030792) (lf 106115691405487) (lf 106115691405487)) (lf 13503584176538181550126) (lf 3383707)) (node (node (lf 14966579355) (lf 1144014369366540342) (lf 14966579355) (lf 14966579355)) (node (lf 12027736546106405347334) (lf 891813891221798932) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 136905775325369) (lf 102263909990452))) (node (node (node (lf 1335429) (lf 105557948629016) (lf 1335429) (lf 1335429)) (node (lf 846773498580074636) (lf 134702523547656) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1108007568218308758) (lf 972878686393663536) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3293467)) (node (node (lf 11610988677) (lf 786504) (lf 11610988677) (lf 11610988677)) (node (lf 100617327796375) (lf 7305586267904576503816) (lf 100617327796375) (lf 100617327796375)) (lf 107598678076773038304280644) (lf 3473749)) (node (node (lf 48929945329673) (lf 1026920777309929524) (lf 48929945329673) (lf 48929945329673)) (node (lf 9371810785588751483038) (lf 666609717644263436) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 974931) (lf 9328721944)) (node (node (lf 2886000675) (lf 1026922976333332538) (lf 2886000675) (lf 2886000675)) (node (lf 12175256455500754599946) (lf 738672809240461334) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2089087) (lf 1026920779927552054))) (node (node (node (lf 2483101701) (lf 136347495694360) (lf 2483101701) (lf 2483101701)) (node (lf 11745452199) (lf 1103472078725873686) (lf 11745452199) (lf 11745452199)) (node (lf 104576584825608357357961290) (lf 111063023288394) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3457325)) (node (node (lf 1433735) (lf 15435874400) (lf 1433735) (lf 1433735)) (node (lf 34638576115739) (lf 720650714149552136) (lf 34638576115739) (lf 34638576115739)) (lf 108203214782563847118798886) (lf 3391845)) (node (node (lf 10805797013) (lf 6443040820) (lf 10805797013) (lf 10805797013)) (node (lf 106115557105825) (lf 7305658327697637818380) (lf 106115557105825) (lf 106115557105825)) (lf 1859763) (lf 425995)) (node (node (lf 94569074278532) (lf 1116998268757803072) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449862223) (lf 999881587628425238) (lf 7449862223) (lf 7449862223)) (lf 2105599) (lf 9060483144))) (node (node (node (lf 13221798021) (lf 589876) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 134702926594110) (lf 1466419) (lf 1466419)) (node (lf 69825498701915) (lf 999907975907491910) (lf 69825498701915) (lf 69825498701915)) (lf 3391803)) (node (node (lf 14161191059) (lf 8412535047308448284716) (lf 14161191059) (lf 14161191059)) (node (lf 855786745484361882) (lf 909828288926007304) (lf 855786745484361882) (lf 855786745484361882)) (lf 66527500738633) (lf 3375481)) (node (node (lf 2214846491) (lf 139646433230900) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 7305586274501646270484) (lf 15235342531) (lf 15235342531)) (lf 7986798647) (lf 15301959780)) (node (node (lf 1035927981531652230) (lf 1026937269984591944) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 102762974726248130400632900) (lf 972865487422292000) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3514795) (lf 126452897726560)))) (node (node (node (node (lf 155655) (lf 94562832187416) (lf 155655) (lf 155655)) (node (lf 11068532857727317475340) (lf 9372062998708729348180) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14564253847) (lf 1071957877524906022) (lf 14564253847) (lf 14564253847)) (lf 3326229)) (node (node (lf 106507) (lf 126456320278586) (lf 106507) (lf 106507)) (node (lf 11437512784544503578646) (lf 828743704423596040) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15369789635) (lf 3227975)) (node (node (lf 100615985488019) (lf 954857685445673004) (lf 100615985488019) (lf 100615985488019)) (node (lf 140200686117039) (lf 5903624713299868942348) (lf 140200686117039) (lf 140200686117039)) (lf 17114718439) (lf 3539327)) (node (node (lf 8191210140627843104918) (lf 1026920777310273590) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 48933166964805) (lf 882786897804951572) (lf 48933166964805) (lf 48933166964805)) (lf 9445854497302812229816) (lf 119852807651339))) (node (node (node (lf 1335431) (lf 6443040792) (lf 1335431) (lf 1335431)) (node (lf 4228259887) (lf 134699302060040) (lf 4228259887) (lf 4228259887)) (node (lf 53332287332377) (lf 7453376415266868084784) (lf 53332287332377) (lf 53332287332377)) (lf 3227941)) (node (node (lf 253969) (lf 17046683720) (lf 253969) (lf 253969)) (node (lf 9076653869361651925142) (lf 828747002958528520) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 107598678076773038304034852) (lf 3391835)) (node (node (lf 10404224882845061103626) (lf 102261024309300) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356162593) (lf 675616916899020812) (lf 35738356162593) (lf 35738356162593)) (lf 811091) (lf 6442647563)) (node (node (lf 12013838499) (lf 8412670162993851039802) (lf 12013838499) (lf 12013838499)) (node (lf 1794251) (lf 747680008495218710) (lf 1794251) (lf 1794251)) (lf 14093884496544902398014) (lf 981886979388424203))) (node (node (node (lf 4630618117) (lf 102266124582956) (lf 4630618117) (lf 4630618117)) (node (lf 16040452263) (lf 134700241584150) (lf 16040452263) (lf 16040452263)) (node (lf 104576584825607806998102042) (lf 882809987549134910) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3309873)) (node (node (lf 2214731789) (lf 136354743648356) (lf 2214731789) (lf 2214731789)) (node (lf 11585104751532957909018) (lf 7231871349203642138632) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 127008828350631) (lf 3359079)) (node (node (lf 12684845205) (lf 139646433034292) (lf 12684845205) (lf 12684845205)) (node (lf 9445602264933595545776) (lf 8781415867995595816972) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 958565) (lf 12482723851)) (node (node (lf 125355869642884) (lf 8412670166292385923136) (lf 125355869642884) (lf 125355869642884)) (node (lf 1745107) (lf 7453250302382673575962) (lf 1745107) (lf 1745107)) (lf 2105537) (lf 139646433034251))) (node (node (node (lf 319495) (lf 15301640244) (lf 319495) (lf 319495)) (node (lf 3959873587) (lf 1103500669115629636) (lf 3959873587) (lf 3959873587)) (node (lf 14967070879) (lf 999917871512141912) (lf 14967070879) (lf 14967070879)) (lf 3522875)) (node (node (lf 12013756563) (lf 837764095133827116) (lf 12013756563) (lf 12013756563)) (node (lf 12953559213) (lf 1071957875511640072) (lf 12953559213) (lf 12953559213)) (lf 16040681643) (lf 3473785)) (node (node (lf 2080595991) (lf 1144050653250650164) (lf 2080595991) (lf 2080595991)) (node (lf 11953868501719538221060) (lf 7453178241490100633620) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16712130743) (lf 16644104312)) (node (node (lf 10994466657705893576714) (lf 119853210615880) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 102762974726248130400518164) (lf 7453250307880231714852) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3211529) (lf 1144039658134208523)))) (node (node (node (node (lf 548875) (lf 4832264216) (lf 548875) (lf 548875)) (node (lf 103915460059301) (lf 1144039658134208608) (lf 103915460059301) (lf 103915460059301)) (node (lf 16577716423) (lf 7305793449980110340134) (lf 16577716423) (lf 16577716423)) (lf 3277079)) (node (node (lf 1155211) (lf 116561118134336) (lf 1155211) (lf 1155211)) (node (lf 101717107957927) (lf 7969660047360073564168) (lf 101717107957927) (lf 101717107957927)) (lf 15504007331) (lf 3457353)) (node (node (lf 18143619768341) (lf 8486484153190006341676) (lf 18143619768341) (lf 18143619768341)) (node (lf 140200551866551) (lf 6493920523659648335884) (lf 140200551866551) (lf 140200551866551)) (lf 17114718383) (lf 1105944)) (node (node (lf 53330676293657) (lf 9371972910223507357750) (lf 53330676293657) (lf 53330676293657)) (node (lf 48933166964745) (lf 909808495569223700) (lf 48933166964745) (lf 48933166964745)) (lf 1007675) (lf 136348770959412))) (node (node (node (lf 1597579) (lf 116554675683352) (lf 1597579) (lf 1597579)) (node (lf 7449468971) (lf 1103500665357533196) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769417) (lf 972881985465417790) (lf 66526963769417) (lf 66526963769417)) (lf 3260711)) (node (node (lf 385035) (lf 126458065109076) (lf 385035) (lf 385035)) (node (lf 136902151184567) (lf 6272613635771236352008) (lf 136902151184567) (lf 136902151184567)) (lf 1099004218327990436) (lf 3211615)) (node (node (lf 12550660251) (lf 105557948629044) (lf 12550660251) (lf 12550660251)) (node (lf 106115691421881) (lf 7453178237092054122508) (lf 106115691421881) (lf 106115691421881)) (lf 2023669) (lf 125351036649483)) (node (node (lf 15235080355) (lf 1116994970223116346) (lf 15235080355) (lf 15235080355)) (node (lf 13624713357) (lf 972878684648833046) (lf 13624713357) (lf 13624713357)) (lf 140204310388959) (lf 1144016568389681163))) (node (node (node (lf 10000343173) (lf 119858310889516) (lf 10000343173) (lf 10000343173)) (node (lf 35737416605713) (lf 1103500666699710496) (lf 35737416605713) (lf 35737416605713)) (node (lf 122060489244874) (lf 7969885260326791331908) (lf 122060489244874) (lf 122060489244874)) (lf 3473717)) (node (node (lf 3288604689) (lf 139654620758136) (lf 3288604689) (lf 3288604689)) (node (lf 103916399648923) (lf 747672311913824264) (lf 103916399648923) (lf 103916399648923)) (lf 1108016365720846534) (lf 3244399)) (node (node (lf 12684894349) (lf 1117009263874179124) (lf 12684894349) (lf 12684894349)) (node (lf 4765294659) (lf 999900281742016524) (lf 4765294659) (lf 4765294659)) (lf 2007269) (lf 1138760)) (node (node (lf 10847144907794593103878) (lf 9150566950839874437184) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1794259) (lf 828753601639006240) (lf 1794259) (lf 1794259)) (lf 3227907) (lf 1035944471588290644))) (node (node (node (lf 1368199) (lf 102266795671606) (lf 1368199) (lf 1368199)) (node (lf 12282388643) (lf 108859503738950) (lf 12282388643) (lf 12282388643)) (lf 53332690051105) (lf 3326271)) (node (node (lf 46732801155093) (lf 7822284272944942678060) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738356244535) (lf 7969876220142187741192) (lf 35738356244535) (lf 35738356244535)) (lf 15973564586) (lf 3219847)) (node (node (lf 6375596055) (lf 864791188845625398) (lf 6375596055) (lf 6375596055)) (node (lf 15369674949) (lf 8191075026037589147668) (lf 15369674949) (lf 15369674949)) (lf 2023655) (lf 837764092583575563)) (node (node (lf 11611234467) (lf 126450683084872) (lf 11611234467) (lf 11611234467)) (node (lf 119311307415701) (lf 972867686445547556) (lf 119311307415701) (lf 119311307415701)) (lf 3326217) (lf 11543085080)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100060390408216) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 846773498580123812) (lf 1103464381204840456) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 999917878626533526) (lf 972868785957175334) (lf 999917878626533526) (lf 999917878626533526)) (lf 3162395)) (node (node (lf 9887652990688889487364) (lf 126456722931776) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 135802505339063) (lf 6124994647185017716744) (lf 135802505339063) (lf 135802505339063)) (lf 59930430971973) (lf 3293515)) (node (node (lf 48930482233367) (lf 1144008871808598060) (lf 48930482233367) (lf 48930482233367)) (node (lf 140200551833759) (lf 7305577262904345001996) (lf 140200551833759) (lf 140200551833759)) (lf 2105521) (lf 100064618266648)) (node (node (lf 12886220958) (lf 9150449853951027707962) (lf 12886220958) (lf 12886220958)) (node (lf 57729259970569) (lf 828750302432985110) (lf 57729259970569) (lf 57729259970569)) (lf 2105589) (lf 954863182198259723))) (node (node (node (lf 7158066364012550996100) (lf 119853210615832) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702699) (lf 1103490770289606676) (lf 11879702699) (lf 11879702699)) (node (lf 16711885013) (lf 909835988728627270) (lf 16711885013) (lf 16711885013)) (lf 3195179)) (node (node (lf 81605370723245044590002182) (lf 125358956118106) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16644513974) (lf 7305631303900850290696) (lf 16644513974) (lf 16644513974)) (lf 61029942616103) (lf 3440993)) (node (node (lf 14698373275) (lf 1026926274868150324) (lf 14698373275) (lf 14698373275)) (node (lf 141300197744825) (lf 7010501415318493364236) (lf 141300197744825) (lf 141300197744825)) (lf 2023651) (lf 139647037456408)) (node (node (lf 1351717) (lf 954868679756546112) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 7969885235038023893014) (lf 6375989323) (lf 6375989323)) (lf 1153061708849987774) (lf 116557292929096))) (node (node (node (lf 11074117765) (lf 139649520484396) (lf 11074117765) (lf 11074117765)) (node (lf 11879702701) (lf 134701181108260) (lf 11879702701) (lf 11879702701)) (node (lf 6510321755) (lf 999906876395864132) (lf 6510321755) (lf 6510321755)) (lf 3408183)) (node (node (lf 1812127763) (lf 1116987273641361452) (lf 1812127763) (lf 1812127763)) (node (lf 855787295844221098) (lf 792708308187611144) (lf 855787295844221098) (lf 855787295844221098)) (lf 9076870067985174806694) (lf 3482023)) (node (node (lf 103364831690892) (lf 1035947767908483124) (lf 103364831690892) (lf 103364831690892)) (node (lf 13624713411) (lf 909804097522712588) (lf 13624713411) (lf 13624713411)) (lf 8121147495) (lf 1106016)) (node (node (lf 127005875364007) (lf 9371972915721065496640) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698569875) (lf 7305793446681575456800) (lf 14698569875) (lf 14698569875)) (lf 3293443) (lf 1026940568519524363))) (node (node (node (lf 9739988966106397196292) (lf 12214599734) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 29140480991253) (lf 5534653800828964536328) (lf 29140480991253) (lf 29140480991253)) (lf 12986944728738600517664) (lf 3440961)) (node (node (lf 116558232961156) (lf 9150449846254446313516) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823216705591) (lf 8191246156226359771144) (lf 69823216705591) (lf 69823216705591)) (lf 1957999) (lf 3441021)) (node (node (lf 12819112095) (lf 981884780365283382) (lf 12819112095) (lf 12819112095)) (node (lf 56629748359235) (lf 8191102047635353419796) (lf 56629748359235) (lf 56629748359235)) (lf 13872496543863466164312) (lf 1116987274916986924)) (node (node (lf 6862972516324592599178) (lf 1144050653250650184) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1098997070629994644) (lf 7305703377987562766374) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3162383) (lf 589848))))) (node (node (node (node (node (lf 155653) (lf 15435874328) (lf 155653) (lf 155653)) (node (lf 26941055082509) (lf 1144030862041153620) (lf 26941055082509) (lf 26941055082509)) (node (lf 16577716441) (lf 972878685722574886) (lf 16577716441) (lf 16577716441)) (lf 3326223)) (node (node (lf 9195012228) (lf 119859250413626) (lf 9195012228) (lf 9195012228)) (node (lf 34638307581975) (lf 5682263782215928414216) (lf 34638307581975) (lf 34638307581975)) (lf 6913024067) (lf 3342661)) (node (node (lf 10256632912558071889926) (lf 1116987273641525292) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 106115691405471) (lf 1071931485487693832) (lf 106115691405471) (lf 106115691405471)) (lf 1958119) (lf 3408255)) (node (node (lf 12819095703) (lf 8412670160794827784246) (lf 12819095703) (lf 12819095703)) (node (lf 12027736546106338197510) (lf 101165002719252) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 141303956054201) (lf 105562444922932))) (node (node (node (lf 1597573) (lf 1026926274868150296) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 1103489669972656136) (lf 1433647) (lf 1433647)) (node (lf 1777753) (lf 101166881767472) (lf 1777753) (lf 1777753)) (lf 3178785)) (node (node (lf 1155205) (lf 15301640264) (lf 1155205) (lf 1155205)) (node (lf 105015642742935) (lf 7453160220494521352200) (lf 105015642742935) (lf 105015642742935)) (lf 107598678076773038304280612) (lf 3490133)) (node (node (lf 48930482233353) (lf 102259413696564) (lf 48930482233353) (lf 48930482233353)) (node (lf 9371810785588483047582) (lf 8781316788803793485836) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 974899) (lf 116557292929048)) (node (node (lf 3422904355) (lf 1116994970222919738) (lf 3422904355) (lf 3422904355)) (node (lf 1486230763019452426) (lf 828753600967917590) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 69826438225983) (lf 1035927978913873974))) (node (node (node (lf 4630585349) (lf 1144039658134208536) (lf 4630585349) (lf 4630585349)) (node (lf 12819226795) (lf 134702523662358) (lf 12819226795) (lf 12819226795)) (node (lf 104576584825608357357961242) (lf 999917876880851032) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3178801)) (node (node (lf 1433759) (lf 16643981408) (lf 1433759) (lf 1433759)) (node (lf 34638576050203) (lf 7305649318299359805448) (lf 34638576050203) (lf 34638576050203)) (lf 108203214755541699262988326) (lf 3424613)) (node (node (lf 10805797005) (lf 125351037042740) (lf 10805797005) (lf 10805797005)) (node (lf 106115288670369) (lf 828755799320117260) (lf 106115288670369) (lf 106115288670369)) (lf 1728691) (lf 12214919222)) (node (node (lf 125355869642914) (lf 1144019866924679232) (lf 125355869642914) (lf 125355869642914)) (node (lf 1728595) (lf 7305649328194964455450) (lf 1728595) (lf 1728595)) (lf 17249067201) (lf 9328918600))) (node (node (node (lf 1105927) (lf 14227767348) (lf 1105927) (lf 1105927)) (node (lf 3691421747) (lf 134704671424600) (lf 3691421747) (lf 3691421747)) (node (lf 12913153249393756454942) (lf 8781650087062056714310) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3440955)) (node (node (lf 10403111059) (lf 837764093523214380) (lf 10403111059) (lf 10403111059)) (node (lf 12953559227) (lf 972878683709308936) (lf 12953559227) (lf 12953559227)) (lf 1621361843598311496) (lf 3408249)) (node (node (lf 2214846487) (lf 1117018059967332404) (lf 2214846487) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 7969669061156398088212) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 17114800375) (lf 15436144742)) (node (node (lf 8486322024707295297670) (lf 1035944469373550664) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102762974726248130400632852) (lf 828753601907441700) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3547567) (lf 136347495694347)))) (node (node (node (node (lf 548871) (lf 954857684640038936) (lf 548871) (lf 548871)) (node (lf 97318390292645) (lf 1026940568519573594) (lf 97318390292645) (lf 97318390292645)) (node (lf 14967005383) (lf 7305766428382346068006) (lf 14967005383) (lf 14967005383)) (lf 3162391)) (node (node (lf 221195) (lf 136351925076026) (lf 221195) (lf 221195)) (node (lf 11437512780695877238806) (lf 7231790284410349322248) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15369789603) (lf 3260743)) (node (node (lf 12282159251) (lf 9150539918246993887276) (lf 12282159251) (lf 12282159251)) (node (lf 140200686117023) (lf 6051198665889813790732) (lf 140200686117023) (lf 140200686117023)) (lf 16040911023) (lf 9059893259)) (node (node (lf 1318945) (lf 1116992771199860790) (lf 1318945) (lf 1318945)) (node (lf 57729259987013) (lf 8191246162823429537812) (lf 57729259987013) (lf 57729259987013)) (lf 1121531563521802424) (lf 125351036878859))) (node (node (node (lf 1597575) (lf 125351037042712) (lf 1597575) (lf 1597575)) (node (lf 7449485359) (lf 1103512759717183496) (lf 7449485359) (lf 7449485359)) (node (lf 66526426865737) (lf 891809490222497840) (lf 66526426865737) (lf 66526426865737)) (lf 3162407)) (node (node (lf 385041) (lf 119860995244116) (lf 385041) (lf 385041)) (node (lf 9076626847213796245654) (lf 7969687068957837836296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 125909316706469) (lf 3440987)) (node (node (lf 10404368998033136959498) (lf 1026922976333217844) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 175926223028272) (lf 6051225687487578062860) (lf 175926223028272) (lf 175926223028272)) (lf 811059) (lf 9328918552)) (node (node (lf 15235063971) (lf 9150539925943575281722) (lf 15235063971) (lf 15235063971)) (node (lf 14698504387) (lf 7305703369191469744150) (lf 14698504387) (lf 14698504387)) (lf 14093884496544365527102) (lf 1026922976333217803))) (node (node (node (lf 2483200005) (lf 105564659515436) (lf 2483200005) (lf 2483200005)) (node (lf 16040583343) (lf 134702523695130) (lf 16040583343) (lf 16040583343)) (node (lf 122610245066907) (lf 891817186803892286) (lf 122610245066907) (lf 122610245066907)) (lf 3375413)) (node (node (lf 3288473613) (lf 139653278580836) (lf 3288473613) (lf 3288473613)) (node (lf 11585104751532957843482) (lf 7305658325498614562824) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 135805726941351) (lf 3457383)) (node (node (lf 12684845197) (lf 981901273039798324) (lf 12684845197) (lf 12684845197)) (node (lf 9445602264933595545760) (lf 855785093665898508) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 958549) (lf 12886007872)) (node (node (lf 1368103) (lf 9150539929242110165056) (lf 1368103) (lf 1368103)) (node (lf 14698586323) (lf 891813891624452122) (lf 14698586323) (lf 14698586323)) (lf 3162371) (lf 981901273039798283))) (node (node (node (lf 581639) (lf 15435874356) (lf 581639) (lf 581639)) (node (lf 3959840803) (lf 107759992111172) (lf 3959840803) (lf 3959840803)) (node (lf 17114587295) (lf 1071975465952804952) (lf 17114587295) (lf 17114587295)) (lf 3244351)) (node (node (lf 14161240211) (lf 8412553061706957799468) (lf 14161240211) (lf 14161240211)) (node (lf 1581245) (lf 7969849198544423469064) (lf 1581245) (lf 1581245)) (lf 15235375275) (lf 3506553)) (node (node (lf 4228112411) (lf 837769591081353270) (lf 4228112411) (lf 4228112411)) (node (lf 97926681115941660810297348) (lf 6125039689778361270292) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 17114783975) (lf 16643981323)) (node (node (lf 10994520702000933650442) (lf 1026940568519524424) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 119311307530437) (lf 7305703376888051138596) (lf 119311307530437) (lf 119311307530437)) (lf 3227913) (lf 1144039659006836836)))) (node (node (node (node (lf 286739) (lf 119852807651352) (lf 286739) (lf 286739)) (node (lf 95119232770189) (lf 1144050653250650208) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966907031) (lf 882796793409601574) (lf 14966907031) (lf 14966907031)) (lf 3293463)) (node (node (lf 1269899) (lf 119859653066816) (lf 1269899) (lf 1269899)) (node (lf 101717107957911) (lf 8191020976244990836744) (lf 101717107957911) (lf 101717107957911)) (lf 1859779) (lf 3162443)) (node (node (lf 13745439023113) (lf 1026915279752134700) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200551866543) (lf 828743704692031500) (lf 140200551866543) (lf 140200551866543)) (lf 2105583) (lf 196619)) (node (node (lf 10625612834976808763408) (lf 9372062982216054931510) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 57729259986953) (lf 972858890352525332) (lf 57729259986953) (lf 57729259986953)) (lf 1007725) (lf 139646432870411))) (node (node (node (lf 1335443) (lf 1026937269984591896) (lf 1335443) (lf 1335443)) (node (lf 4228243495) (lf 1103472078591655956) (lf 4228243495) (lf 4228243495)) (node (lf 53332287234073) (lf 104465953521726) (lf 53332287234073) (lf 53332287234073)) (lf 3309863)) (node (node (lf 647179) (lf 136353669906516) (lf 647179) (lf 647179)) (node (lf 12886417590) (lf 828750301493461000) (lf 12886417590) (lf 12886417590)) (lf 134155788124324) (lf 3277151)) (node (node (lf 14698143899) (lf 954868679756480564) (lf 14698143899) (lf 14698143899)) (node (lf 106115691421857) (lf 6272613637970259607564) (lf 106115691421857) (lf 106115691421857)) (lf 2007267) (lf 126452897726488)) (node (node (lf 12013887651) (lf 9371972912422530613306) (lf 12013887651) (lf 12013887651)) (node (lf 1613965) (lf 7969849206241004863510) (lf 1613965) (lf 1613965)) (lf 140203773386943) (lf 105562176553024))) (node (node (node (lf 11074084997) (lf 11543511084) (lf 11074084997) (lf 11074084997)) (node (lf 11215908654132681342992) (lf 134700912672800) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122060489244826) (lf 8191246189211708604484) (lf 122060489244826) (lf 122060489244826)) (lf 3506485)) (node (node (lf 1204243) (lf 864785690750517292) (lf 1204243) (lf 1204243)) (node (lf 105015911276715) (lf 828759097586614280) (lf 105015911276715) (lf 105015911276715)) (lf 1108016365720846502) (lf 3285391)) (node (node (lf 12684796045) (lf 1144030862041055284) (lf 12684796045) (lf 12684796045)) (node (lf 5033730115) (lf 101164465848332) (lf 5033730115) (lf 5033730115)) (lf 2007253) (lf 14227767307)) (node (node (lf 10847144912193109417990) (lf 1026926274868412480) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1728707) (lf 972878685319921696) (lf 1728707) (lf 1728707)) (lf 3252619) (lf 1117009264881107028))) (node (node (node (lf 1630343) (lf 105565330604086) (lf 1630343) (lf 1630343)) (node (lf 12282388627) (lf 134703462809670) (lf 12282388627) (lf 12282388627)) (lf 53332690018337) (lf 3350935)) (node (node (lf 10182981044251920580612) (lf 8043645201829859950636) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 69823350956091) (lf 882780300735184904) (lf 69823350956091) (lf 69823350956091)) (lf 15168258218) (lf 3375485)) (node (node (lf 6375858207) (lf 8412580088802280210486) (lf 6375858207) (lf 6375858207)) (node (lf 14295801989) (lf 720657311219318804) (lf 14295801989) (lf 14295801989)) (lf 16577781943) (lf 981879282806915079)) (node (node (lf 12550774955) (lf 136347495694408) (lf 12550774955) (lf 12550774955)) (node (lf 1098997070630109380) (lf 828755801064947750) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3178765) (lf 426008)))) (node (node (node (node (lf 1106053) (lf 1026920777309929496) (lf 1106053) (lf 1106053)) (node (lf 792728653582860428) (lf 1103469878763061256) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1108007568621060246) (lf 999890383721447462) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3195163)) (node (node (lf 1206973497100812292) (lf 136352327729216) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 101717107859607) (lf 828744803935240200) (lf 101717107859607) (lf 101717107859607)) (lf 59930430971941) (lf 3375445)) (node (node (lf 48929945346057) (lf 9371972904725949218860) (lf 48929945346057) (lf 48929945346057)) (node (lf 7084410014100092207262) (lf 7453151215494289850380) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 17181819056) (lf 102263641554968)) (node (node (lf 1335331) (lf 954865381221662778) (lf 1335331) (lf 1335331)) (node (lf 57730333745161) (lf 7010483406417541988374) (lf 57730333745161) (lf 57730333745161)) (lf 2105533) (lf 981884780365135883))) (node (node (node (lf 1089541) (lf 1026940568519524376) (lf 1089541) (lf 1089541)) (node (lf 11879702695) (lf 1103500665894404116) (lf 11879702695) (lf 11879702695)) (node (lf 16644776148) (lf 972886383511928902) (lf 16644776148) (lf 16644776148)) (lf 3244331)) (node (node (lf 1302667) (lf 136354072559706) (lf 1302667) (lf 1302667)) (node (lf 136352328261814) (lf 7453205256490795139080) (lf 136352328261814) (lf 136352328261814)) (lf 57731273252903) (lf 3490145)) (node (node (lf 120409073901723) (lf 1116998268757737524) (lf 120409073901723) (lf 120409073901723)) (node (lf 141300197744801) (lf 7453223273088327909388) (lf 141300197744801) (lf 141300197744801)) (lf 2023635) (lf 11543830572)) (node (node (lf 55528894341157) (lf 981890277923422272) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449731147) (lf 8191246163922941165590) (lf 7449731147) (lf 7449731147)) (lf 1153061708313116862) (lf 116557561364552))) (node (node (node (lf 13221601413) (lf 12214255668) (lf 13221601413) (lf 13221601413)) (node (lf 12953460911) (lf 134702523793446) (lf 12953460911) (lf 12953460911)) (node (lf 6241869909) (lf 1071964470836527172) (lf 6241869909) (lf 6241869909)) (lf 3424567)) (node (node (lf 10134659219) (lf 819749695013699628) (lf 10134659219) (lf 10134659219)) (node (lf 855787295844221082) (lf 855785093397463048) (lf 855787295844221082) (lf 855787295844221082)) (lf 66527500755045) (lf 3359091)) (node (node (lf 103364428988556) (lf 1144034160575987764) (lf 103364428988556) (lf 103364428988556)) (node (lf 14161584323) (lf 972854492306014220) (lf 14161584323) (lf 14161584323)) (lf 8121147447) (lf 786443)) (node (node (lf 819750800901554310) (lf 9372062987713613070400) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1744981) (lf 882793494874718240) (lf 1744981) (lf 1744981)) (lf 3318163) (lf 1117012562409111563))) (node (node (node (lf 79791760533807327459983364) (lf 125356540198966) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1387172460461703204) (lf 5903588682303826657288) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 1585320401457315872) (lf 3506497)) (node (node (lf 1237015) (lf 954857684640268332) (lf 1237015) (lf 1237015)) (node (lf 96114251527134608588390430) (lf 7969903241739952013320) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 69826438291535) (lf 3506557)) (node (node (lf 14966595743) (lf 100062001168438) (lf 14966595743) (lf 14966595743)) (node (lf 56630151028807) (lf 747678908983590932) (lf 56630151028807) (lf 56630151028807)) (lf 1693419988264583272) (lf 1144008872681259052)) (node (node (lf 1417261) (lf 8412697198885266473044) (lf 1417261) (lf 1417261)) (node (lf 14967054547) (lf 855785095410728998) (lf 14967054547) (lf 14967054547)) (lf 3211535) (lf 14227767320))))) (node (node (node (node (node (lf 286725) (lf 16643981336) (lf 286725) (lf 286725)) (node (lf 59926672416805) (lf 9150611997831264501844) (lf 59926672416805) (lf 59926672416805)) (node (lf 14967054487) (lf 999900283486847014) (lf 14967054487) (lf 14967054487)) (lf 3195157)) (node (node (lf 1122438) (lf 12483035194) (lf 1122438) (lf 1122438)) (node (lf 11437260579116744491030) (lf 5903624711100845686792) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 15504023779) (lf 3162439)) (node (node (lf 10256632915856673923078) (lf 1144008871808401452) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 140200686117051) (lf 5534689831825006821388) (lf 140200686117051) (lf 140200686117051)) (lf 2089199) (lf 3441023)) (node (node (lf 14966579351) (lf 9150539923744552026166) (lf 14966579351) (lf 14966579351)) (node (lf 15503777987) (lf 7969849205141493235732) (lf 15503777987) (lf 15503777987)) (lf 1153058410315284696) (lf 4832264203))) (node (node (node (lf 1138823) (lf 116553870278680) (lf 1138823) (lf 1138823)) (node (lf 3288719403) (lf 1103490769484300296) (lf 3288719403) (lf 3288719403)) (node (lf 53332287332425) (lf 7305793455477668479024) (lf 53332287332425) (lf 53332287332425)) (lf 3244321)) (node (node (lf 11610988677) (lf 15435874376) (lf 11610988677) (lf 11610988677)) (node (lf 7010591510958326464662) (lf 8191029983444245594120) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 107598678058756990325784612) (lf 3539285)) (node (node (lf 10330573015638421438472) (lf 954865381221548084) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 9371806279240076607646) (lf 6272568601973985820684) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1007699) (lf 119855827861528)) (node (node (lf 11208532131) (lf 1144016568389795898) (lf 11208532131) (lf 11208532131)) (node (lf 12175256455500754599946) (lf 7305658333195195957270) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 14093884496544902529118) (lf 1144014369970962486))) (node (node (node (lf 1409392645) (lf 11543150636) (lf 1409392645) (lf 1409392645)) (node (lf 16040452267) (lf 1103489670912180246) (lf 16040452267) (lf 16040452267)) (node (lf 104576584825608357357895706) (lf 118759604682840) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3211569)) (node (node (lf 95668115947654) (lf 17046683744) (lf 95668115947654) (lf 95668115947654)) (node (lf 32439015923739) (lf 7969732104954111623176) (lf 32439015923739) (lf 32439015923739)) (lf 131407143526599) (lf 3457381)) (node (node (lf 12684894363) (lf 126450682888244) (lf 12684894363) (lf 12684894363)) (node (lf 141300197695649) (lf 7453250294686092181516) (lf 141300197695649) (lf 141300197695649)) (lf 1108019663920054450) (lf 12214255627)) (node (node (lf 125355399856260) (lf 8043735284817523802176) (lf 125355399856260) (lf 125355399856260)) (node (lf 6107603027) (lf 7453223280784909303834) (lf 6107603027) (lf 6107603027)) (lf 2105593) (lf 136348502523976))) (node (node (node (lf 73735) (lf 14630469684) (lf 73735) (lf 73735)) (node (lf 3959857203) (lf 16443179112) (lf 3959857203) (lf 3959857203)) (node (lf 12913288357382577569822) (lf 1071965570348154950) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3473723)) (node (node (lf 12013723795) (lf 7822257251347178405932) (lf 12013723795) (lf 12013723795)) (node (lf 12685107373) (lf 999900281473581064) (lf 12685107373) (lf 12685107373)) (lf 16040878283) (lf 3424633)) (node (node (lf 4228128799) (lf 1144039658134208564) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 8191029990041315360788) (lf 1613893) (lf 1613893)) (lf 16712130791) (lf 15435874315)) (node (node (lf 1400875) (lf 1117009263874179144) (lf 1400875) (lf 1400875)) (node (lf 102762974708232082422267924) (lf 7305658340891777351716) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3383707) (lf 1035953267681312868)))) (node (node (node (node (lf 155659) (lf 981879282806915096) (lf 155659) (lf 155659)) (node (lf 103915728511147) (lf 1117012562409160794) (lf 103915728511147) (lf 103915728511147)) (node (lf 14967005335) (lf 7969849215037097885734) (lf 14967005335) (lf 14967005335)) (lf 3211543)) (node (node (lf 352267) (lf 139650460008506) (lf 352267) (lf 352267)) (node (lf 11437512784544503480342) (lf 7305577260705321746440) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1892579) (lf 3293511)) (node (node (lf 12282224791) (lf 9371900847131911159852) (lf 12282224791) (lf 12282224791)) (node (lf 105015911309487) (lf 6124985642184786214924) (lf 105015911309487) (lf 105015911309487)) (lf 17114718383) (lf 1105931)) (node (node (lf 35736342700049) (lf 1144014369366736950) (lf 35736342700049) (lf 35736342700049)) (node (lf 40136939708425) (lf 891794097059708948) (lf 40136939708425) (lf 40136939708425)) (lf 1040507) (lf 126452897726516))) (node (node (node (lf 1204363) (lf 136347495497752) (lf 1204363) (lf 1204363)) (node (lf 3154468903) (lf 1103463281961631756) (lf 3154468903) (lf 3154468903)) (node (lf 48933972287513) (lf 882809992917844030) (lf 48933972287513) (lf 48933972287513)) (lf 3211559)) (node (node (lf 647185) (lf 14227865684) (lf 647185) (lf 647185)) (node (lf 9076653869361651826838) (lf 693629116385280008) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 134155788370116) (lf 3490139)) (node (node (lf 85232590957989897410068490) (lf 1116994970222805044) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028256) (lf 6272586616372495335436) (lf 175926223028256) (lf 175926223028256)) (lf 679987) (lf 125351036649479)) (node (node (lf 11476983971) (lf 8412697184591615311930) (lf 11476983971) (lf 11476983971)) (node (lf 1663173) (lf 792716004769005590) (lf 1663173) (lf 1663173)) (lf 141304358887647) (lf 1116994970222805003))) (node (node (node (lf 4630683653) (lf 11543314476) (lf 4630683653) (lf 4630683653)) (node (lf 1450033) (lf 1103472079396962336) (lf 1450033) (lf 1450033)) (node (lf 122610245001371) (lf 972881980096708670) (lf 122610245001371) (lf 122610245001371)) (lf 3391797)) (node (node (lf 2214731785) (lf 136354877866086) (lf 2214731785) (lf 2214731785)) (node (lf 11585104749883086422042) (lf 7969741112153366380552) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 131407143297191) (lf 3342697)) (node (node (lf 10805747853) (lf 116554675683380) (lf 10805747853) (lf 10805747853)) (node (lf 9445602264933595480224) (lf 909828289194442764) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 958517) (lf 12885426187)) (node (node (lf 30239724199971) (lf 981890278326222912) (lf 30239724199971) (lf 30239724199971)) (node (lf 14295916739) (lf 909828290133966874) (lf 14295916739) (lf 14295916739)) (lf 3187075) (lf 116557293027412))) (node (node (node (lf 1122439) (lf 16643981364) (lf 1122439) (lf 1122439)) (node (lf 3959840787) (lf 134703328591940) (lf 3959840787) (lf 3959840787)) (node (lf 139652943790238) (lf 1071978764487688286) (lf 139652943790238) (lf 139652943790238)) (lf 3277119)) (node (node (lf 7748434236364146507923) (lf 9150422824656682041388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548461) (lf 8191210127429340741640) (lf 1548461) (lf 1548461)) (lf 15973761226) (lf 3539321)) (node (node (lf 6375596059) (lf 8412553067204515938358) (lf 6375596059) (lf 6375596059)) (node (lf 14295802051) (lf 828750302298767380) (lf 14295802051) (lf 14295802051)) (lf 2089207) (lf 17046683659)) (node (node (lf 11745468587) (lf 1117012562409111624) (lf 11745468587) (lf 11745468587)) (node (lf 119311307530389) (lf 855785095276511268) (lf 119311307530389) (lf 119311307530389)) (lf 3260681) (lf 1117019160485757030)))) (node (node (node (node (lf 548883) (lf 125351036878872) (lf 548883) (lf 548883)) (node (lf 103915728511141) (lf 1103458883646619656) (lf 103915728511141) (lf 103915728511141)) (node (lf 16577519767) (lf 8191246172719034187814) (lf 16577519767) (lf 16577519767)) (lf 3326231)) (node (node (lf 1400971) (lf 12885688384) (lf 1400971) (lf 1400971)) (node (lf 105015777091751) (lf 666607518621007880) (lf 105015777091751) (lf 105015777091751)) (lf 1859747) (lf 3195211)) (node (node (lf 48929945346069) (lf 1035922479141093420) (lf 48929945346069) (lf 48929945346069)) (node (lf 140200551866527) (lf 7010429357724455305228) (lf 140200551866527) (lf 140200551866527)) (lf 17248936113) (lf 1138712)) (node (node (lf 10625756950164884619280) (lf 864793387868880954) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 57730333745221) (lf 999880488116797460) (lf 57730333745221) (lf 57730333745221)) (lf 893021) (lf 837769595309211702))) (node (node (node (lf 1597587) (lf 1117009263874179096) (lf 1597587) (lf 1597587)) (node (lf 7449468967) (lf 134702523645972) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769369) (lf 891820490707484740) (lf 66526963769369) (lf 66526963769369)) (lf 3326247)) (node (node (lf 647199) (lf 139652204838996) (lf 647199) (lf 647199)) (node (lf 136352328261814) (lf 7010483398720960593928) (lf 136352328261814) (lf 136352328261814)) (lf 1892455) (lf 3318163)) (node (node (lf 12550627475) (lf 981890277923356724) (lf 12550627475) (lf 12550627475)) (node (lf 106115691389105) (lf 7305631306099873546252) (lf 106115691389105) (lf 106115691389105)) (lf 2007251) (lf 136348502523928)) (node (node (lf 15235113123) (lf 9371981919621785370682) (lf 15235113123) (lf 15235113123)) (node (lf 13557596300) (lf 7305793441184017317910) (lf 13557596300) (lf 13557596300)) (lf 1153061708850118878) (lf 954868683179196480))) (node (node (node (lf 13221568645) (lf 126455380754476) (lf 13221568645) (lf 13221568645)) (node (lf 1369121227842879504) (lf 134702523777060) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 122060489179290) (lf 8781541999571487998020) (lf 122060489179290) (lf 122060489179290)) (lf 3522869)) (node (node (lf 1543675923) (lf 94562832252972) (lf 1543675923) (lf 1543675923)) (node (lf 105015911211163) (lf 7231916385199915925512) (lf 105015911211163) (lf 105015911211163)) (lf 1108012517094375590) (lf 3309935)) (node (node (lf 87971266199692) (lf 119853210615860) (lf 87971266199692) (lf 87971266199692)) (node (lf 5033746499) (lf 1071957875780075532) (lf 5033746499) (lf 5033746499)) (lf 2023543) (lf 14630838362)) (node (node (lf 88859811120685952352403462) (lf 1035933474257371200) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728659) (lf 999900283084193824) (lf 1728659) (lf 1728659)) (lf 3260675) (lf 1117009263874179083))) (node (node (node (lf 1122313) (lf 12214403126) (lf 1122313) (lf 1122313)) (node (lf 12550824099) (lf 134704670769240) (lf 12550824099) (lf 12550824099)) (lf 53332555800609) (lf 3375425)) (node (node (lf 14295408787) (lf 864785692898099244) (lf 14295408787) (lf 14295408787)) (node (lf 69823350956087) (lf 8781532959386884407304) (lf 69823350956087) (lf 69823350956087)) (lf 130857051963562) (lf 3391869)) (node (node (lf 10805829787) (lf 9150449851752004452406) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182341) (lf 828753600833699860) (lf 125908377182341) (lf 125908377182341)) (lf 2023607) (lf 981879282806915083)) (node (node (lf 12550791339) (lf 139646433230920) (lf 12550791339) (lf 12550791339)) (node (lf 1098997070630109332) (lf 7305676356389798494246) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3195149) (lf 12482723864)))) (node (node (node (node (lf 1138821) (lf 102259413696536) (lf 1138821) (lf 1138821)) (node (lf 846773498580123788) (lf 1103472077786349576) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1108004269683425430) (lf 8781650069469870669862) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3244315)) (node (node (lf 9887652990688889487364) (lf 14227767368) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 135802102669479) (lf 7010438362724686807048) (lf 135802102669479) (lf 135802102669479)) (lf 57731139018789) (lf 3391829)) (node (node (lf 18143619751945) (lf 9372062976718496792620) (lf 18143619751945) (lf 18143619751945)) (node (lf 9371810785588751548590) (lf 7969660049559096819724) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 1007735) (lf 105562176487448)) (node (node (lf 2617548835) (lf 981886979388538938) (lf 2617548835) (lf 2617548835)) (node (lf 12101532535098123517960) (lf 7305631311597431685142) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 2007229) (lf 100062001020939))) (node (node (node (lf 872488965) (lf 1117012562409111576) (lf 872488965) (lf 872488965)) (node (lf 12819243183) (lf 134700107366420) (lf 12819243183) (lf 12819243183)) (node (lf 1794139) (lf 108864000032838) (lf 1794139) (lf 1794139)) (lf 3260715)) (node (node (lf 1433739) (lf 139652607492186) (lf 1433739) (lf 1433739)) (node (lf 16644571321) (lf 7969714090555602108424) (lf 16644571321) (lf 16644571321)) (lf 61029808136231) (lf 3514795)) (node (node (lf 120409073868947) (lf 116553870278708) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115557171377) (lf 8781388846397831544844) (lf 106115557171377) (lf 106115557171377)) (lf 2023603) (lf 11543085067)) (node (node (lf 55528894275589) (lf 105559559307328) (lf 55528894275589) (lf 55528894275589)) (node (lf 6375989319) (lf 891795196571336726) (lf 6375989319) (lf 6375989319)) (lf 1148553160883421374) (lf 119855827861576))) (node (node (node (lf 11074183301) (lf 12482723892) (lf 11074183301) (lf 11074183301)) (node (lf 12953460909) (lf 1103500667773452336) (lf 12953460909) (lf 12953460909)) (node (lf 6510321749) (lf 909835983359918150) (lf 6510321749) (lf 6510321749)) (lf 3522871)) (node (node (lf 10403094675) (lf 7822239236948668891180) (lf 10403094675) (lf 10403094675)) (node (lf 855787295844155546) (lf 882806691161735176) (lf 855787295844155546) (lf 855787295844155546)) (lf 57731273498697) (lf 3506547)) (node (node (lf 103364831641740) (lf 125351037239348) (lf 103364831641740) (lf 103364831641740)) (node (lf 15235326147) (lf 6124994653782087483412) (lf 15235326147) (lf 15235326147)) (lf 8523800679) (lf 15301927012)) (node (node (lf 1035923583015338118) (lf 981901273039798344) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51133264076821) (lf 7969885240535582031904) (lf 51133264076821) (lf 51133264076821)) (lf 3350935) (lf 1144034160575987723))) (node (node (node (lf 9740205138888510980100) (lf 105565599039546) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1387172460461703188) (lf 7305541231908302716936) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1585320401323098144) (lf 3522881)) (node (node (lf 30238247673875) (lf 981879282807144492) (lf 30238247673875) (lf 30238247673875)) (node (lf 96114251522628260181950494) (lf 972852293282758664) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 1648378493358686254) (lf 3539325)) (node (node (lf 10671579287) (lf 1026920777310076982) (lf 10671579287) (lf 10671579287)) (node (lf 12027628456416746422278) (lf 7453250299084138692628) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 1693419988264583256) (lf 100059182432267)) (node (node (lf 26941055131685) (lf 9150566961834990714964) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564352199) (lf 882806693175001126) (lf 14564352199) (lf 14564352199)) (lf 3244303) (lf 14630469656))))) (node (node (node (node (node (lf 548869) (lf 17046683672) (lf 548869) (lf 548869)) (node (lf 11068262641749675245580) (lf 9371972926716181774420) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16577667271) (lf 101166210678822) (lf 16577667271) (lf 16577667271)) (lf 3227925)) (node (node (lf 1138699) (lf 125356808634426) (lf 1138699) (lf 1138699)) (node (lf 11437512784544503578662) (lf 6124985639985762959368) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1876195) (lf 3211591)) (node (node (lf 10256632915856606773254) (lf 8043735273822407524396) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 140200686117047) (lf 5682263784414951669772) (lf 140200686117047) (lf 140200686117047)) (lf 1958063) (lf 3506559)) (node (node (lf 14966841503) (lf 8412697182392592056374) (lf 14966841503) (lf 14966841503)) (node (lf 126457193447558) (lf 8191210134026410508308) (lf 126457193447558) (lf 126457193447558)) (lf 1153058410315284664) (lf 116553870114827))) (node (node (node (lf 1204359) (lf 119852807815192) (lf 1204359) (lf 1204359)) (node (lf 3288719399) (lf 1103500665089097736) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769429) (lf 882802290967740464) (lf 66526963769429) (lf 66526963769429)) (lf 3277089)) (node (node (lf 1417357) (lf 16643981384) (lf 1417357) (lf 1417357)) (node (lf 9076653869361651925158) (lf 675614717875765256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 107598678076771388835266596) (lf 3359067)) (node (node (lf 1269787) (lf 981886979388424244) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 7305586270103599759372) (lf 1581121) (lf 1581121)) (lf 1007667) (lf 9060483096)) (node (node (lf 11476967587) (lf 8043735281518988918842) (lf 11476967587) (lf 11476967587)) (node (lf 1663171) (lf 8191102048734865047574) (lf 1663171) (lf 1663171)) (lf 14093884496544902529086) (lf 954865381221548043))) (node (node (node (lf 2483134469) (lf 100067101294636) (lf 2483134469) (lf 2483134469)) (node (lf 12819226791) (lf 1103500666028621846) (lf 12819226791) (lf 12819226791)) (node (lf 104576584816600607743361050) (lf 1071975470918910040) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3244337)) (node (node (lf 1140957193) (lf 126459138850916) (lf 1140957193) (lf 1140957193)) (node (lf 11585104751532957909034) (lf 828753600028393480) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 131407143526567) (lf 3539301)) (node (node (lf 10403094669) (lf 136347495497780) (lf 10403094669) (lf 10403094669)) (node (lf 141300197630113) (lf 765688909446594572) (lf 141300197630113) (lf 141300197630113)) (lf 991349) (lf 12483354682)) (node (node (lf 1026915284114751620) (lf 954868680561950784) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107586627) (lf 828753601236353050) (lf 6107586627) (lf 6107586627)) (lf 17249018049) (lf 139647037456456))) (node (node (node (lf 188423) (lf 786484) (lf 188423) (lf 188423)) (node (lf 3557187603) (lf 1103490773510832196) (lf 3557187603) (lf 3557187603)) (node (lf 17114587355) (lf 972888577166475338) (lf 17114587355) (lf 17114587355)) (lf 3506491)) (node (node (lf 14161207443) (lf 8043618180232095678508) (lf 14161207443) (lf 14161207443)) (node (lf 1548475) (lf 101164197412872) (lf 1548475) (lf 1548475)) (lf 16040878251) (lf 3449251)) (node (node (lf 6375612447) (lf 1144040757645852724) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 675621314945531924) (lf 55531042054213) (lf 55531042054213)) (lf 2040055) (lf 15436177510)) (node (node (lf 90067113590792198824411146) (lf 1144030862041055304) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 102762974726246480931749908) (lf 7305676355290286866468) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3178761) (lf 1117018059967332363)))) (node (node (node (node (lf 286731) (lf 1026915279751708696) (lf 286731) (lf 286731)) (node (lf 97318390292621) (lf 1117018059967332448) (lf 97318390292621) (lf 97318390292621)) (node (lf 14161600663) (lf 855775195645329446) (lf 14161600663) (lf 14161600663)) (lf 3227927)) (node (node (lf 614411) (lf 12885491776) (lf 614411) (lf 614411)) (node (lf 105015777091763) (lf 7453151213295266594824) (lf 105015777091763) (lf 105015777091763)) (lf 15504007363) (lf 3342663)) (node (node (lf 819742003734659206) (lf 981879283209945132) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911309471) (lf 6272559594774731063308) (lf 105015911309471) (lf 105015911309471)) (lf 17114718439) (lf 126452897726475)) (node (node (lf 53328528744465) (lf 8486529194683838267446) (lf 53328528744465) (lf 53328528744465)) (node (lf 57730333745223) (lf 8781541973183208931348) (lf 57730333745223) (lf 57730333745223)) (lf 1007707) (lf 136347495333899))) (node (node (node (lf 1335435) (lf 139646433034264) (lf 1335435) (lf 1335435)) (node (lf 4228243499) (lf 134702523580428) (lf 4228243499) (lf 4228243499)) (node (lf 66526426865689) (lf 891817192172601406) (lf 66526426865689) (lf 66526426865689)) (lf 3227943)) (node (node (lf 253963) (lf 125358553464916) (lf 253963) (lf 253963)) (node (lf 9076653868811560468630) (lf 6125039683181291503624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 134155788370084) (lf 3539291)) (node (node (lf 10671579283) (lf 1144016568389681204) (lf 10671579283) (lf 10671579283)) (node (lf 175926222913568) (lf 828747003226963980) (lf 175926222913568) (lf 175926222913568)) (lf 111830139851395718072385586) (lf 125353386082328)) (node (node (lf 12013854883) (lf 1026922976333529146) (lf 12013854883) (lf 12013854883)) (node (lf 1663117) (lf 855785094336987158) (lf 1663117) (lf 1663117)) (lf 141304358887615) (lf 1144016568994218042))) (node (node (node (lf 9463472261) (lf 116559775957036) (lf 9463472261) (lf 9463472261)) (node (lf 35737416622125) (lf 134702523744288) (lf 35737416622125) (lf 35737416622125)) (node (lf 120410684874907) (lf 7453376426261984362564) (lf 120410684874907) (lf 120410684874907)) (lf 3424565)) (node (node (lf 3288473609) (lf 139653412798566) (lf 3288473609) (lf 3288473609)) (node (lf 103916399648939) (lf 8191102041038283653128) (lf 103916399648939) (lf 103916399648939)) (lf 135805189808295) (lf 3162479)) (node (node (lf 12684894357) (lf 1026937269984591924) (lf 12684894357) (lf 12684894357)) (node (lf 9445602263833815416992) (lf 972878683977744396) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 2040053) (lf 1105992)) (node (node (lf 10846928735012479320070) (lf 8412697187890150195264) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14295916691) (lf 972862188887408666) (lf 14295916691) (lf 14295916691)) (lf 3219847) (lf 1026937269984591883))) (node (node (node (lf 1237127) (lf 17046683700) (lf 1237127) (lf 1237127)) (node (lf 12550856883) (lf 1103500669249847366) (lf 12550856883) (lf 12550856883)) (lf 53332690051161) (lf 3309887)) (node (node (lf 1220629) (lf 864785691287486508) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 7305793433487435923464) (lf 1564735) (lf 1564735)) (lf 15973761194) (lf 3187075)) (node (node (lf 4228112407) (lf 9150422830154240180278) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 7305631310497920057364) (lf 125908377182403) (lf 125908377182403)) (lf 17114783927) (lf 94561490010123)) (node (node (lf 102815948431523) (lf 125351037239368) (lf 102815948431523) (lf 102815948431523)) (node (lf 117112149942421) (lf 101166076461092) (lf 117112149942421) (lf 117112149942421)) (lf 3293449) (lf 1144050653250650123)))) (node (node (node (node (lf 548899) (lf 136347495333912) (lf 548899) (lf 548899)) (node (lf 103915728511117) (lf 1103463281693196296) (lf 103915728511117) (lf 103915728511117)) (node (lf 1108007568621060294) (lf 891803992664358950) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3424537)) (node (node (lf 1663115) (lf 125357211287616) (lf 1663115) (lf 1663115)) (node (lf 105015777091735) (lf 5903633718300100444168) (lf 105015777091735) (lf 105015777091735)) (lf 1876069) (lf 3260747)) (node (node (lf 18143619768329) (lf 1116987273641721900) (lf 18143619768329) (lf 18143619768329)) (node (lf 140200551833775) (lf 7231790286609372577804) (lf 140200551833775) (lf 140200551833775)) (lf 1958065) (lf 9060122648)) (node (node (lf 12953329823) (lf 8412580091001303466042) (lf 12953329823) (lf 12953329823)) (node (lf 48933166948361) (lf 1071938082557460500) (lf 48933166948361) (lf 48933166948361)) (lf 1711434936395595868) (lf 837769590141796363))) (node (node (node (lf 1597603) (lf 1144030862041055256) (lf 1597603) (lf 1597603)) (node (lf 7449600047) (lf 1103489670777962516) (lf 7449600047) (lf 7449600047)) (node (lf 66526426767385) (lf 107764488405060) (lf 66526426767385) (lf 66526426767385)) (lf 3162411)) (node (node (lf 647215) (lf 14630518874) (lf 647215) (lf 647215)) (node (lf 136352328261814) (lf 7231844327605877866504) (lf 136352328261814) (lf 136352328261814)) (lf 61029942616135) (lf 3408225)) (node (node (lf 14698111123) (lf 105559559241780) (lf 14698111123) (lf 14698111123)) (node (lf 106115691389089) (lf 6272631652368769122316) (lf 106115691389089) (lf 106115691389089)) (lf 2007219) (lf 136347495104523)) (node (node (lf 8338730055520019054755) (lf 9372062984415078187066) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302214727) (lf 882787997316579350) (lf 5302214727) (lf 5302214727)) (lf 1153061708850118846) (lf 1035933476472012864))) (node (node (node (lf 10000375941) (lf 136350985551916) (lf 10000375941) (lf 10000375941)) (node (lf 1369129474381430800) (lf 1103500666968145956) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 120410617757850) (lf 972885278631592004) (lf 120410617757850) (lf 120410617757850)) (lf 3359031)) (node (node (lf 1812111379) (lf 981879282806980652) (lf 1812111379) (lf 1812111379)) (node (lf 102816351084699) (lf 7969786148149640167432) (lf 102816351084699) (lf 102816351084699)) (lf 1108016365720617126) (lf 3342703)) (node (node (lf 103364831690900) (lf 1026940568519524404) (lf 103364831690900) (lf 103364831690900)) (node (lf 13356277955) (lf 7969885229540465754124) (lf 13356277955) (lf 13356277955)) (lf 8523817079) (lf 14630469643)) (node (node (lf 127005875298467) (lf 1116998268757999680) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698569923) (lf 7969849211738563002400) (lf 14698569923) (lf 14698569923)) (lf 3285391) (lf 119853210615819))) (node (node (node (lf 40133852274697) (lf 116560447045686) (lf 40133852274697) (lf 40133852274697)) (node (lf 12550824083) (lf 5460866824533992112136) (lf 12550824083) (lf 12550824083)) (lf 1585320401457348696) (lf 3408193)) (node (node (lf 14295408773) (lf 8412580083304722071596) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956063) (lf 7453376393276635529224) (lf 69823350956063) (lf 69823350956063)) (lf 7315693613) (lf 3416479)) (node (node (lf 10805829783) (lf 954863182198407222) (lf 10805829783) (lf 10805829783)) (node (lf 1026937276495052932) (lf 7305658332095684329492) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2039929) (lf 1116987273641295883)) (node (node (lf 12550758563) (lf 1117018059967332424) (lf 12550758563) (lf 12550758563)) (node (lf 1098995421161226388) (lf 828759099599880230) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3244301) (lf 12885426200)))) (node (node (node (node (lf 1204357) (lf 1026922976333217816) (lf 1204357) (lf 1204357)) (node (lf 846771849111306380) (lf 1103478674856214536) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1108007568620961942) (lf 972870984980430890) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3277083)) (node (node (lf 1206988890263601156) (lf 14630469704) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 135802102669463) (lf 7231799291609604079624) (lf 135802102669463) (lf 135802102669463)) (lf 59930162274341) (lf 3424597)) (node (node (lf 48930482233365) (lf 100060390408244) (lf 48930482233365) (lf 48930482233365)) (node (lf 9371810785588751548574) (lf 8191020978444014092300) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 974947) (lf 9060286488)) (node (node (lf 2885984291) (lf 102261024423994) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 720658410730946582) (lf 1663051) (lf 1663051)) (lf 17181868220) (lf 1026920777309929483))) (node (node (node (lf 1409359877) (lf 125351037239320) (lf 1409359877) (lf 1409359877)) (node (lf 16040468655) (lf 1103469879702585366) (lf 16040468655) (lf 16040468655)) (node (lf 52232909840411) (lf 972888582535184458) (lf 52232909840411) (lf 52232909840411)) (lf 3391789)) (node (node (lf 1302663) (lf 15301640288) (lf 1302663) (lf 1302663)) (node (lf 1531963) (lf 8191075019440519381000) (lf 1531963) (lf 1531963)) (lf 108203214782563847118798918) (lf 3539297)) (node (node (lf 8043618172539877081226) (lf 119852807815220) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557171361) (lf 828753600296828940) (lf 106115557171361) (lf 106115557171361)) (lf 1859795) (lf 1105972)) (node (node (lf 10773348923200854310916) (lf 1026926274868215872) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7449731143) (lf 972859989864153110) (lf 7449731143) (lf 7449731143)) (lf 17249067257) (lf 119856096297032))) (node (node (node (lf 13221666949) (lf 12885426228) (lf 13221666949) (lf 13221666949)) (node (lf 105564995961004) (lf 134701986414640) (lf 105564995961004) (lf 105564995961004)) (node (lf 1826911) (lf 8191327255104513048646) (lf 1826911) (lf 1826911)) (lf 3359035)) (node (node (lf 12013707411) (lf 819749696624312364) (lf 12013707411) (lf 12013707411)) (node (lf 846779546229620890) (lf 891813890416492552) (lf 846779546229620890) (lf 846779546229620890)) (lf 66527500755017) (lf 3252619)) (node (node (lf 1302559) (lf 136347495694388) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 828744804740546580) (lf 13624729795) (lf 13624729795)) (lf 8523800631) (lf 15301640203)) (node (node (lf 1035927981061849222) (lf 116554675683400) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933972254741) (lf 891800694129475616) (lf 48933972254741) (lf 48933972254741)) (lf 3449251) (lf 125351037239307))) (node (node (node (lf 9740205143286557491204) (lf 12482838586) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1387172460461588500) (lf 7969624018563054534664) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 1859683) (lf 3547567)) (node (node (lf 84022336846697872777953286) (lf 94564443029548) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691405495) (lf 8781623031379431981064) (lf 106115691405495) (lf 106115691405495)) (lf 1648386740299874350) (lf 3359103)) (node (node (lf 12819095707) (lf 1116992771199664182) (lf 12819095707) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 792714905257377812) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1693419988130267224) (lf 102258474123275)) (node (node (lf 59926672416811) (lf 1026937269984690260) (lf 59926672416811) (lf 59926672416811)) (node (lf 14564352151) (lf 891813892429758502) (lf 14564352151) (lf 14564352151)) (lf 3260687) (lf 786456))))))
set_option maxRecDepth 524288 in
private def p20738 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c40ee41e180e207820fcc09503f1162604a8c8487eb154c1fa410f80de043a042c06d010912ce2a884b28963154425843f98aa60fe21f9c55307e50fde2a983f68b0f153c2c344838a9e16221e3c5650b090b160388c6e83ff092c062419581a205840d0808b044e01a406b811d007e34742f385e90bd61bbc37886df0b96186431586370c0a189400c860f0256344467281e901e6065424183c7058a15840ff845d0bc935fe0bb8cef80de33ba307c08b0c1d35f624980389af71944320c6d90c8135e60678d1c9aef01bc0bb810e9aeb08a4068832904a5187e046816b0586187c0944d7381a235ca6a2c16b00d20a0c6a2461f8c3e07aa337c46d0cd70f4422b463d8a0a16ee2e085ba8c3f18f430f46339a1a1ad4337462f846605ac1618ce505fa18bc36f866a8bb300642ec86329ac3060406245ff82ee0312027c04f010502e62ff80b88c1f035c09445fd80ca02e403285fd0dbe183c6b080fe9ae70ca40c94d71811a33fa6b7c5d70bcd340e68180b89adb08b46724d6b8d0e1a5637886948d13025411c80c48bf3019405c85f90dde179c03e80050391001e05c85f90bfa1bbc36f85e70d1201ec003837c9ad301c411d80c499db0a0c676409d807a0272300c0b90c021ad436a85009acf033c1db8d5e8c07180c05c44658b4611926b2c5a305f9358e1f8843a8203019408b81009ac30a040ed4d5f8726174e03285d29abb17e405c41c983920742438c2f310e1356e032804100f1356669286469aaf0194021839900f5355619482569aa7168c2804d51814e087a676c0651a1a1ad431981cf002600146764d0d80ca17bc3098d0c9a07340c0e94d4f80ca045c082466d8da619b26a6c1c3038a352e0d3821c8d1f19cc3474d49834e07022fdc5fb0171351e69285f69a8b036407f41e78586079a66fc07119bd350e04681e69a6b151c69a4d4185e60caa69fc7030cc31bdc330463d8da618f269ec6e50cf134ee02c815a8bb31ad42ec4d398af634de2cb86e30dee1bd22bec547078a10bc22d857c99bf08ec66f4ca7994e11e269ac5570af51aa637b86a88dcb1b9c3724d338c0202e2698c43905791a7637b869c8ceb1534132827c8cbf0cac33a865e9a5f099413d4d2d89b6320a695c26905f20b2237fc7010dfe3352690c54d04ca348231cc0690bfe18c405c84fb03a90e860f480b9074218e2694c6ef0c6d349e36f862e9a4b1b7c2f54d1d80d23472691c067020133fe0338cfe9a4309ec65f82c89a3f1c0432f45f58a9a09ec669857a84ab09542fa46458c720956322825480a301440414d1d807e01e2671c6f10be9321e67182548bcb14bc2cb8c870db516a62f285a89a37151c2f28cd49a331bc431c4d039a0618ba68bc0691a2133f60b080b9013617e437785f28bbb032c10182548bb71a3c05c85dd0c05173631586330b9a176c2f3868d19f934562fe80b88ba702e42fc85fd0b9a174c2f3868919fb33f403e4d138dbe1a22688c1a103a1343e1aa83829a1b01e400180fe9a1717d4322c6f10c89342604b80c49a0b341405c4d019a0202e2683c6df0c1d34163078d038dbe17f2680c5ff193603fa67fc0b90bfa174c30781068c93176c3244cfd800e0dfa305c6ef0c1533ce0338cf299f7019c02080cd022e33e603c8ce1817233842f34cf78da6187a674cce90c551a5e0b480fe8d0b1bbc315461b8de2186a2ebc6ef0d09173e05c861b07431bc42fd400b8256186c30f85cf0bae17ec34b80b900160e8267ac623032933ce06c8cf1817217f42e9860f020133be06d810e8c231844369863099db03fc03c8ceb8c1633a637785e699cf176c31941c98c6602e42ed86008387070c01081c8827f024c09f4ce58342073a09fc0e3027d338e05c864319c31bbc2fc4cdf834a076a66ec3f101f1336e2ab85a718f615e202ac0550105179637f85e50de71bcc2cb4c7d812604fa18fc55718f90c7618f80c3063919762e085090b6d178e2f1865c997f32fc32f4cd98aa610e42c445e1835e06c42a2457d87c61a8c2be85e10dd5335e2ac84df0af133562ab8cc2996b32d432f4cd38dc6193637b864c8bbf1b942ef867906553346126832a999f15a42a785c705621622666c5750b0b153c2e28584999706a401c46758bca19d2664c55f0b51331e0c8832c8caf1c0432b4cc58d3a1bdc35b4cc38b1a16a2327c64f065a177c33c4cc18dfe32fe380864a997b09f464cc5971932193a65dc5470af932e62e38cb28d3f1b9c34f4cb78ac616da65ac7010dc132ce2a785848cb7177c32d828899631b9c3274caf84b60312656c533191132ae12181f8995311dc653c6e50dce1ae2256c551095932962df85868423069c10881f89947104c20580ec99430b9416f458b8ace162a64fc5c305d2167a1c3c0730ae20e1a64ec68b19371b4c3084c998dce1be20d4c1a90356151220cc5710832325e0398386992b14e429f841a883f107c29d8418992701cc1ab8386810701b40414c918b2e0cac37a86f70ced323e29a8c8d85da167a645c53519130bac2cf46a78882165c3538c878e021bca642c1ad03f1320e2a3857b0946320637186c18dee1b0263fc4cd18dd110e22c844298fb15ec2d38c7b8dc231e638086fe98ef151c2ad857c98eb0f341e7803898e7151c2be852304f531c62c8826905e20b1a637c1ad0482078a2bcc5470af1) (ReplayFast.packedGroup 6 0x156c134827d190a0a2271dcdf507c138e612081ad03b938de6ab8e3599d603fa719c23b1c5d38c60d981b50a8938be0d281dc9ad70e0c6b583a48b9701a40ce85ca9c5b0d0c12f4e2b87760d5425e83829c53023c1dc86bc9c4f08cc0b98d1494f7032c0688a7a9c4b046c0824e2382f20312710c2390416069c0fc4c73865a19dc33c864d0dca31ca37fc6ff0dc10a36037828c9c3f151c69b8c769b3f367c1be4e1d963a046c582428d80e6107a142c2850a460a3270dc05d01f1386611e831a9c2f08f412f4e158d761b6a68ec04d1a39384e04a82430189384606a80d9160d350e0748c7c98ff31fc2f44cf180ce33c2100c0610071067e0cf82011a8530a61a9835118512d961df84b706fd2d8e5b18b6508022d82682c1631a0a0412707c45d08ee1adc35c869d0dca0fa41f1838b0a4215e2706ccb10cf1382e17f826f05b1382617c8c7718f6330a703c0a702b9381623c87078d761c1a701c5c50b0d380612183229bff0f2c1f94211848a08426fec54f1bed37ee1af8c969bf3029c1104df78b8a167a6fac6a30db537ce230845908f137c61e583f49bdf0f2c1fb4ded85e60b2a6f5c13902b537a61b883f69bcf15d42104de58aea0aa26f1c26305ea0a226f0c3c907e9377e1b884b08cc7198c65886749bbb07cc6504ddb88be114a6ecc48709d9375e1d484509bab04e4229444588c211126e9c08b011e36cc1e286ab0d3e0f8a6e8c5571975373e2e4859e891703dc1fb44898916122401c4dcd884e0f8c077815d031611f26e5c1391b930f442294dc785ca167a6d9c45b1b65371628680c49b8734f41964dc185de0cb26dfc1f309dd14762cb851d197536f624384ae9b7707cc16c4db98a0a16da6dbc265059936d669b8cba9b670f14223468d80d21a346898ce71a2a003c0e84db1811e0eec35e42fd85860bf26d7c05d038936b667186869b570d541c98da986fe369e6b7807c975b2eb41c98baa9b4b15440e24da38086033c1cc807c9b4312342764d9f9ade01ea6cec16f050603fa322c1fd0c8935f624a8d7c9a8b34640f54ce999d207421a3c2831a8a18440e74341868e0d042cf415182a236126cdc3c907e53666176825e9b2f00f403c4d959a8e026a6c9c185021d364628a859e9b1f007c0414d8d890e12b26c5c50509e1361e190832305ce361a6c4c4590c6d17fe03785fe82530b0c0b581289b0f09bc16f4303860603126c2c5190b3d18a611e8187018907a60c381fe837f067c0f48629037d360e24684f29b030d441be4d6d85da087a6b3c6730c6935760c1806f03fd355611384b909f9354e24384f28c0f181c2fb4d2f84ca0b1a695c037038934862f38d7899cb33942f343398672167a68ec3df01e533d635e8cf49a371ad427f4d1180520702380c64904ad18ee380863a9a1f0cdc1594d038ada16d2677c18319dd33f62d9824b064533ee683810099cb182c0804cdb86ae0dda66ccd071a451916112819f0c8a07a2664c5970cfa0cb21adc35d06b61512655c07919d618922d7c24b0b5e0c8a652c0790bce182c6914c858cae192a314c6290c7531fe671809884ab032c12a809898df18c464d81068e03349c315461f822e1892156c0d70c3d0a96152853d05591bf606c81068bfb01c42fe46fb8782354a37cc16d19e5002e047800a839301a40e446f780d2340a2d4c58d0b5118e611a86388deb032467e46f1811e359a2e6c06b0b991bbe0b18cfa8833106420d461f845e187a317c0690c5d079e04681e68dcf08a46aa44658782119236fc3b91a1d1b762c68d1a863f163418f458b8a9e162a36cc073018904060b18100813b022404e46d78b22348236ac5911a551b4e2c68cda8d9f1634664407d80ca01f203cc06500f101fe032807e80f7019403d408180ca0202224c58f089111162c784448883163c22044a58a921292253c549094d04a60458128839f01a40e7409f8112027a0f4c08d03d104ae045812a825b022c096437f80d60dfa04cc08901310e8e04783a286fb01ac1be438380d60e0a1c0c06b0701075603481d483a301a40e841d380d2074a083c067020d040e0338102820b019c08240ff80ce03fa04dc089013509f62a6827c84ff153413f43e58a960f921f4c54b07d10f9e2a583e687c7152c1f1427b8a9a09ea0f5c08d03d50e9604783a48af7151c2bd45a58b1a1692163c591058d111e2c784468887163c22142cd8b220b32165c59105950b262c882c88aff151c2bf43e18a960f822d3c58d0b4d16ae2c685aa8953152425444a18a921282251c5490945185e37386168d871b9c36146978dee1a5a31fc6f70c7d174636f85d08c531b7c31446078dbe181a35ec6ef1ab9172e37785ca8d271bbc367467f8dde1a4a33ec67f0cf919a633f86688cab19fc32a46bb8d7a1aea356c6bd0d591a8e35e86a28d971b6436546918db21a42362c6d90d89175638085d48d931c0436446738ce61b5a366c6730d991a0e33986828d6b1ad436a46b38da61aca313c6d30c4d1a0637886808b2f1bf42cb46db8df6165a34bc6f50b2d18de37c85968a5f1b7429745d58db614ba00cc5d5003117462e880188b97172c00c462b80d235b2312c0d900ce1a5a30cc54d1a5d183e2b38cd88c0b025465545eb8a9e3292108c095042112be2a884ae8bcb01c463f41db80e2076a0f1c07103c5077e03881de83bb)) (q (ReplayFast.packedGroup 6 0xcdc0318b9517be033408b87330e6a1c2c2bc85590dc21bac63c86bb08ee116439284670e7233542d284fb16d90dee34c833700e201bc031838d07260e4451b8a3914da304c5358c59172a2f6c06681170e661cd438584bd06f62db462d8c49063e16cc39c4b95986e2a946e74a3987220e4c34c8337017e358c53a8a3917c22be65528dcf033128e61c88337186a1a646b1839307662d6c06383ad18ce0edc0478a7500e23064634806f071a28dc03181170e6612f45b68c6b189a144c2d9859f0b0a15d457c4a37977e358c5db469980e228e41c68393146e2dec5ca8b89075a0ecc5c88b21011e0edc1aa803d018e2ddc6318b97046a12f434c4c6380de2d9c0388b7b0a2e144c5bf859f044e1d8c5aecb5d154a2dca5aec06316ba058c67c4b8f8c9a09fa5bbc355076e02fc25a84d708da10f46b54a39866e01cc0378b6114722e345bb8b8f0a26167c631876317162a945b7811718db1cd4270872e98c7137c3b44b7780e62e340388b7709f212e461dcb790ec530de05f8198946f00ac00d85530aa20ddc51b4c3580e630d45c08b8387262e0a61acc3500e630dc1cd8391187930de61d8393188930d619b807308760fc460ecc1d07320e3461e4c1d986a0e4c61b4c1b807a026c2fb8bc19a4a01e25ddc5510b3d2e76039806f173a044c5b74ba7879237a25c5c5711d552e1e2ab85a496f315c424684d896e30ea42764217842e097a5b6c283046634125b5c43108661cd22edc5db0705135e2b584d696c70bcc66a4b5f82d233ca580c0bf004e3a6c63e4af9818202fc198832295db1b8c55fc64d04f52ac6732857e8c0f172464440f38136181c0794a8b802e00146d44a858b8a39aa3e0c2e71d61138e037806d09c516a622c85a88baf179c2eb837c856315a41588e6e8f7303c41f4474385061d0a3dbc56719711ed6039806f08391afe72d827a8b0b02fc039806f0d7e11b219bc3370ace1612366c07300de0f2420e46bf87a210722f5cae302322a6a271c4e30bd62a24037806d02222a6a2f5c06f09c601b455944e389c6045c08e8b5e89c72db40898b98866f1c442f58337157e2a9421c840300e601bc3da84e3023a044c5ce8ba7173d138e2f58711066e100c21c8abf154a2b3c3da84230aee0bac03980710f6e2dbc5b58b7307261ee43e0845d08f61adc35f87b30976138c34e867d0d9a0fa419785f11b451ede0378b630e3d1ed65678aa500e601c4036802b00361ed45428a95150e2a3425d82eb0e3e0e2c54583771d561edc0c887e08f6b0bac55280c1017e01cc038806f00da00a43da8aaf15822ae454b84bb01aa0bb417381f906422ac455a822d034205bc1418a9998de07523dac07300e201bc036802b00361ed438f811101e22a645508aa709760e2c54f83771d561e32567c027003603e255fc4030a9e380c2c1859e866f10e419b4aa5817e1e8e1758198866f159c70187110ace01cc03784210a7e01c426a8337004e006c07c87a31776044c08b8b708f4701bc0368aa516f22afa19bcacf017e01cc03680270036066419b82b101f22e1c57c8b0115da1e8a5c3c0731776044c5c38b9517160a0c3d1c4bb0f452eee039806f17822eec5d3c3930e9d2de60888a9295db01bc0368aa505062bb23a5c75903221d2a567c07100de01b4013801b159e2e9c08980f916f130566318c1b182a12dc60e4c6398da318425c8c6298db12ec25e8c6c9d6b19f43844e0785da381a758c13902ad2d76039807100de045c08e8b5d16c212ec5b3471f8f821c7c0c887b296c7045c08e8b6707262d8a26bc07300e2142426b45eb8b7e108c75885eb1d5d3ace755872e9d631c443ac874b032211ec35f867d0eb21d2c38881910b7e0cbc1268eaf8a0a146a724c7170c321c6a3e6ce490ce91ed639187cd03221ed2756c01707053aae0398071090a13522f5c5c70a2e32dc2b183350bd53aa6041802103b53a9e113868c9d4b089c0e445cd8b9a0742751c23503a13a8606b812a9d3f15bc2db444b889631f274ec5e103b51a661d184fd0d6a1a6274dc2e70b3d3a6621f812c9acb05cc11b8d648dfb05a437e4e97845a075274ac16f020d3a4e0c88e919b8615fa747c4e50a893a3609382c89c170b8c7054e8b8eba06ec39f4e898dc61b042504e8785c6167a742c5090ad616d22bcc5590af13a0e1e48e818aea1512726c5210a46393273fc3d108a237ec2104e7d82f2384a73dc5570af108462438d53042213b273cc3a9076939de22c8461088139d617680a7043939ce17a832c9b07025c04a8d829933153464c4e71958e2ff41c68bfe9cdf171c2c34ce999d201f232ec56b0cb939b62e4851a9cd7159c2c34e159c2a11e2734ce671cd114be29786a307c139a61758e509ccf0bac7314e658dc6193433a4e638aa6373a730c27d1cbf19543768cba9cbb024400e8095005e071410f4e5b8d8a194272cc26304f918061dd86009933326430c4e578dc6193430c4e4f85d6171c7274e51812200b400e80931ca139562148e53878a0f8a728c0f902b5393e2a7859e9c9b0f8c725c27d1c9319543524e478122024c0ac4e458796115a721c091012a087a6d2c2e90122007404a802f193e369410f4dab876e36aa720c01d005e071271fc097012a362a32dc55b1c7d178e32d87048513178c1444e3f851232ec2f1c5e30dd938f61b881c6990b) (q (ReplayFast.packedGroup 6 0x33401f80790bda189c0148192832b31541cc8c6480530c9c01f80cd023a01e42f383b3075e03bc060807300e2006c01482170e1a381c173814b0e7607040fc87470b9606545fa81fd17c906562c8873f0a9a01cc3438bc3032a2f9a343c4b31d15172e039807100de2fe45d58c2517d6035461485ca842f030410b41c781aa33620c7c01b1a210066036807300de2a840248adf031e2ae40b180d50222348c64d860d19c601b4039806f15422ae406a8071159603bc031801b0052381c1f68a7d07660ebc5778af7009a0d4c0478019033a2b0c6c681c687db01141bdc0c90135063e039806d144a30dc55283450b3d03ce02280c901e5049629f83f6809301cc0368125172e0dec1f68a830d0e01245468acf0c0e34c2024c68700e201bc03683bd00922b2454f8af3172a05c455b818f15aa145c3a587d2831f12ec11380d10d1a0e0c00880171d4901261de868700e201bc036806306a20e2c54a8aa7172a05c45608ad1031e145c2898ad9044e167c0a98a810292022402486f51559063e039807100da2de43e98063046a12f43f087330e1e0e0c689818f1a292a1e1e483f695070fb41bd807300da28dc56f46df80e601c42b884d48d0f01b4013801b0aa603e450b43ed8dbe0e64343837b172e04940398c1d00e62e3422f83ed08722b3a1f6cadd00e601bc1f64a7b8ae21082538c56d0e711d5610180988dbf01cc1bd868700de2ed45338711022e2ee2343c68707260e341bd806f17121b7c08b8bb68dbf2b745ca8bda8d0f04941bd838d07260e940b883bd0e1601cc038806318262dfc613851716f22be462d43ed88760fb421086070aea0ada1d2c06f176d0dee5cb8027003633741bd438f8d3a0f921bdc12506f60e941c983a5077a2ba4038806f16f62d9c1d683b317222c840478355007a031c34383831c560e3a343c6870d2b1a541d143a580da0ef4574807100c62a1c1d683b3151e0d5454a84bb0dbe1a1c34a83a5087a10fc5418755172a05723b4c07300de14fc29c84208eab02fc01382e718f90dee3aa8ae9172e049422f83ad14e20dec1f5845100e601bc5b0806d151a117c5ca8b6f0842045c2b687250e4e118439c437b94e20ecc0378ae90056006c1bb87690b3e10ec2c08eab154a39fc1bd47698b0610ea3aacae9024a01cc03883ad14f62e043aa81490b3e17142898c3d0ed22de457a475580e630e422f8bcb08aa10fc3aa4a898caa09fa53dc06d024a2e0c544806d075a2b841d98ae915ce0d54036806f153605c40388ac7077a018c25d86df0d0e1a541d2843f155205246c2814115a629ec7534b83972e29c45c14bdd8a8614f42104b97824a117c1464b7f819e089c35e8cf10bce000c03c4b6b871a0e4c1c88c5696bb06840e44b5789ee06ec13f8b039cb612a2580c22d1a2d2bfe37f8d3495f312f43994af589be1d8a574c02b0036154c2a8837695bb009c00d855301f12b1609c826f05b52a4e22d8e529523397c33a4a7187e22b3a51bcae707162b72366caf107162bf2092c1250eb11ae637185db8c9a39621c7cb970a26145c2cf8b7f044e2d721bdcb0102a90496036837b066e0e3c0928a93152201b421d8ba707920fdc1d68a8f00da01c45438073151a2a545bb84bb0fca1fb2092c33706f601cc0368125144a2b7c30382bc871f0cdc5b54125866e2dac1c7837b0d721b343a585db097a04923a5c4f900e601c425b8c3a8d9b0cdc036874b1ac610ec3e983370d991f4e581838b15e91b362a985130d9a167a3a5c06d004e006c0148a27158a2bf457f8e1b0716144c578859f05da38f22edc07100da2b42092c235077e13e419b837b024a01cc038806f00da018c5538afd16f2058c6b187330e1e2bcc0c783510bb51ae61bd806d15ce01b41bd8ae300e22b1c19b802b00360e2c25d8add07e20ddc5c587ed1c1e1f4230bc7351976335c2bf85550e661384759438f86f60cdc1c78b6b024b11ec35c8617024a1c421c7c37b066e01b43e98513071e28a4388859f05d61d2a1c7c1b9071e0e2c51b8a390ed213843ae8485095d28de038806d159a358c56447d380e601c40368b79146e14643e98ac715ce28e625d87628fa70cdc51c843b0aa61f4a3f2c4df09c21f9251cc06d1472167c514838f144d28e619e8a3894d714fc29c841c947303046cc4a378a3628dc2e48337057928de038806f00da2b1c54d8ae915a606740b183bf097a03443868ea48fa7167c19e82bc8d9b0bac15e46999b62179a2c2c23319d90dee34c833706f628e451b8a6b0b0a10c421287d30ae21b32535c38d0722315c63483ad16ee319a51bca3900e201cc5bc84f9066e01bc2118d630876154c538838d146e304c535851709ae2e546138af917b529c619b843b0aa601c40398b7909f201bc5388c17177a145c26b8b9518562f7c57cc0cf044e045c0b18ced0e6a0c7c39c4a3980e201cc5bc833700de0e6c1cc8393147216146b18c53176a100c08b8eab18d916160398c5f09ae15c42c24a3980e62f845378bdd154a144c2cf437b8d3202fc039837b14720e6c1cc8b5717c229bc57c8bdc97c30cdc0398d6314ce2ee65ca8bd896af0e6419b807300de2d5c6b18bb5022e2f825abc0cd07320e6c039806f1772314408b83b318362d5a5f0c73509be1cca51cc33716d628e25b6c5c91d0d28e60398a7300de2ef40388c1718c2) (ReplayFast.packedGroup 6 0x1342541cb8f0dc52a061e28e7694ff0f542a24a7d821629e61ea80ec94e7118457f402380460712533c5310b3d29166db8cbf0c3128e637f8cba8d731ae463b4a379b8631da40bc6e51a691fb60dc827e8fcb1a5c3718d348fc30bcc36b47d3884a109c4fb47d18ac616e23c6cd3f0b4d1da61f187558a5a09f23a5c58d0aae36d23a3cd370afd1cfe2138429102d1cee21a8e928e6b157c704404989b60122399c0691c4d0bf611782fc868f08cc1a3406d812201b2023c0470ea91cbe22d8e548e4f05b474c47238aa63a0a38dc23d1c45111622c844483cf08bc0f346e781a21b9a232c17308c90c7e2a3831e832706040c9470f85ea1b3a386c18719f91c2e22d8dd2813b031c04e46178b86185a1f0c18107c11bd62e08e848dbf16fc65b458984821622366c4bd0b011a66045808d1b6d1a5612280c48d2306ec104467f834a076a30bc3071d3d17ce019801f0389001e00380010022367a2e8c54109a9173608b85848b970d0c0cc458383fa35d22c0ca8b0b9911f60c385b308d9113e0d08e968897119c6e443eb8aea104c15543e181d6112a036c06d03fd0e960ce8233039d0e361e5845286f715141ad8217892200e20e6c0eb089e31f20c9c44d08d9063e24983a709d9058e2b884d0813f07cc10c406384760772024c55909023a242bd401b897a3a8a00cc06f00da006c00c804900c628645ca8a9680c70e34031839300de2e545cf4049813e006c00c804901de062c0b1815d071a0e4c03783b3176d058e02481630316027c10b416380360064036806f0766058c54f409f80360064037806d013e0e340b1c38b154d027e552806f00da006c00c804902c62a5c54f83b3075a29e45518045013d058e1c9859d00de2e541d28b9f00de0ecc1c9803f00e601c4066811d16522ea41bd85f71a4a356c6bc8ba1031e2eb2031c06f15d2291200dc06300362e54015c5530a9e10ea00dc0490056044c385801907260e3400d806301aa03bc0388a8708760cdc5ed8c1302e20ef4066819319e2309c11a851718b500ae00d806300920064015811101de058c543843a82c7153c21c833708be1da436f847c8057006c031804902c610ec19b802b08be1da20b1c0ef150d00ae03684390dbe1c8c39984ad0e5e0d9c26e8af28053116c1e283e080372ba40318019009201c403681630052044c0e6801b087200ac1f58aaf09761fb41b887e487d72ba45ca402b80e601c45bc851315d2044c00d859f07d601cc037806d0ae2108455283ad16ee2aea00dcae90056006c1bb8b8b08fb01c403681cd08fa12ec5ca8aae88fb1f44078878c839b01b45ca8ac08053018c0148439039a018c014858102c60d94211807300de1c8c393833708ba117c21083c307c21a7435b847c8053018c21d816300c6108c02480d500e601bc1f587270c2e1b8c37586610d7611ec23e845f02e200a422c84210c1a1c942ba856d0c36372c38c873902560e7636a871a82c70d94031842300920354077811102c6160c21d87350c2e1ba46918691193617b45d3872f09c20e7401f80cd00f1160e2e5804902222ba41b2806308460734039806f0056006c2c08583066e117c23884390ed210841bb8723095e0f0c1f086a50caa167c0dc82e71c91172e02481110e4d16962d28c7b19750e8e2ef857e81ff17042da409f86f60edc1aa85f30cfe0e8a031c01900c60e44024811307262dac1d98b5b018e306a031c04900c60454039806f083e117c393833708621cd2031c04901aa006403685cb013e2af40b18063076e348c57d860d075a338c578804d06f60ebc53f40638b9601b4024809f157a01c4566801900c62bf41c58af1075a0ecc57d8a7f06aa03fa04fc06d144e07341a280490032172c03680d50182174453f80450d2a1834671809f013607ec065825f15ad1a560368a2700e22b3406080bf1b3a348c0818aeb02d20a045558323028a1a1e2e0859e8cf71aec33d45d180da0ecc36645cb80da289c0e68049017e044455e84e383320d161a2833f0b3d073602480ef039a138c03785cb14862e522e5c06d039a01240898a2101de2e5427141cd803201b40e685cb146d0736036806f0b962a6c0388ac700320eb457083b706aa1a5430681cd02e22b945738b77147107362e5806d009201bc0e08a9a81ff011404480d502c60dec06485f70be6341c2e886bd039a03fa2e5c01900e60e4c2e580c7183a0ecc5a945cb8b96012401f80788b9700641c980730bce19fc60e83ad18820edc1aa83a2842b058c0e0c0d51a4500a60b88d22803300a400c81c11729063e10a818e838301cc57481c0832b0e6453340298032012401485cb00e606545ef45cb80e600fc59a80c70b9617dc04d45cb80e62cd406380ef173a00fc5e0419587320ecc5ec419381aa33946bc40298052058c00c804900de01cc08e80cd007e2ef41cc8bb500f20ecc2f48b2719c60dea014c019009200a40c98195042f03bc0ae419580e60ecc1d781950383299c1cc8a72832b0474066803f00e6018c2cf8d850a26065411a81c10732313c34c8078838308d408e80cd00e6018c62e8c2b1b6234820c9c01900e60124038819316820ecc6088399182d064e037807300e22e9406a803f06f633ec2fb402980520064024811d019a00fc039806f00f2179c2f4860b19c60dec59380d5020100a600c8049023a)))) (q (q (ReplayFast.packedGroup 6 0x166c28d4d3188ba22d247ac2f3059123c6478845d11e932de2438cb7075a12b2696c3d11d01348633784549a2f08e411f84ee99f708e40fc4cb7890e12bc67d8cb6977b2edc5de4d118186097a682c17d01c6043a67ec17f18f933ee03084ac99e70d6401c467189fe19cc3384ce58b920bac5dd464f8c9e09ea0abc24703b904be097815702ee03b266ec55f1bc5264e4db82f11325335e179832c9973121c6ec84f3034e32e2669c2c30fe933466188cbf9886168c62341338266114a5d6c0f5026a2eb24bfc97712f6109c4bf42898aae0a246e849758ae6329c2a2496f92de25d243ec2f312d521ce01f807a90e321f4438887293f327e44568431133532f64e582f3135529fe2ba8a7e997313cc28381f8996f121c2798d49095d329e1388ca69963240c48b8425121532a61e884509017202c4164ca784e600e243ec2f505f221f23a7c0190e9d320e12481dc904b304c412843513bd304e2178427105130462ab8c12972f307c62682c3179d16962ab85a494072e5c5ce497593320be44ba482d940620b46088a0098df31d401c80f507e927e62158427133d0c0e22f8302938327e441bcc6f106d1e36179878d0595210642089c1139610944eb4841908210ac21389bc93f327e45048425142531be215842713e931b617982c6800f01ac0034c6b80be03e24b7c2f505e625ba634c13308ad27460868de681c3274423089d681bf037c0708544972f05ec0ab4aa38c320bcc5514b8783320552382ce571a69145624381f309de2e5c28a8e7486071c145c3430186020c0a405c80b18cf10ac2178808901723ec21b880a98cb15c42694b03960609ea631c41d1b26105a5cac1bb17293186188865c98bf0bd41954c5d8376213a62dceb50b4d3166173831502620b6a189c3130a1a16da55bc313156e0b6262bc19108f11afe2e4834c89471afc2514217891e085a361c4f70d85314e2a48c529473155c51c4c3588ba22aa361c549037618dc13fc6c3196209fc13d80ef0a5630d41fb4b6188c22d8434d4a8f884e11742a4851d0d2e12c424e8a8e98ab17042dc4c5383761472628c5c10a121bd4314851a989f17042db4c498b823a7a620c5c515352abe1318aae987b0b9c6fe4c3b8872378261cce0519852a6e2b3843919651a7e21480f10c6e2e8434f8a9a986f11740788a88986b0d942534c2b88ba2422614c70f19822b7a613c45d08b227ea4eec45d08b227724a5c45d08b2252a612ccc7183b383413e44438d56110a60dc1391c892f6e0788bda982f0644407405780ae03e2609ccbb18f6169a608c43313c920360c8880c87a70f4c564474b8a8e1d2a5fcc3d30a891aae355869f00512fd602d815a97d703c4725872e97cf0b7c70082da97cb1a5c38185aa97c3117c23b4bdf81e21cba5edc26317412f662178af49797117c2dc4bc388be1bd25e0cca91975110e1e284428a3b147432a827b0a4e148c6da4bbd9162137c44e4bb988ce372a501ca0310592ede213842b085e20a2501c429085a27ca41bca03086a20da506c2630ab60a1a4e6c45d08b62832420c841138d26e64dc894712be10944a849b993721cfc218893c93732504215894c908310c44dc483588ba116c4e6482d908220b42128834804b024c0128baa976b09dc16c49fd88b227f25d6c2e7173a0b6c0bc81568e8f151c3a34bab85b60b7404a82769753024c04a82dc974f0f245644ba581760664723427784ea09dc01c4ba18a9a32f25cec19902ad1476376851c956f09142db43c3878614b455b4b8b87922e2a3f6c0ef0fd92e5e2a88e9a956f2adc1fb4ae7824e111a258c58f15cd121624284b095cb16fc5724b959a6a2afe64186e30a562afa35fc5230d7d2a0e541857e972313dc0244b8d8376214a5c5c43907e50d2e15c834a971311843874b838376215a5c0c4e1111d2dfe0dd885096f7150416c4b77994e32ea5b7c26f0e452dae17a8b6b08ea11bc1968eb50d9d2dae17a8c7715761b842388b6198f21b3a5a0c57306f52cd61e5806100ba0fda594c5c51d352426483845912112c9e0dd88ae8bbf177c2bd432f849a0cba57ec4f70d2d212e0dd884a95f703c41f14af980c20dda573c3c515cd2bde291827a92ab116c22e895495eb03c43b44af38a7a150426843e99c960fa2364c6c90dc12bc60c58dc095df12042ac8d2c95db0bbc6684ae999a2146a573c54b1c752b5e56b8c76865f062c1974ae58ac616d22b0c5610a92136c69c45258ab2149256cc42715b12b860dd8adf84c609ea544ca890b2d0bfe171826f05fe0b6a56ec4270ed115e626d85788ed339343b4452589b615ea1f3c6530caa1a8c2cb852507cd1d563aa83e695b315346da4ad784c62bb256ac0a504392b4e2b8854495a3137c4634acf950632ea566c82b13de10dc41f482b886210d44154acb8a42330a564c56d0a89122e1b9848a92c7151c2a4896295870bc451b4abd8b7e1f423e2c0190f891ece00c87b295770bd451b467b8cf60cba55cc1271b6d2a962138aa50afd2ade077827c955f03c413e4aad857a2952555c55f05ea169a554c0ef024e056a552c6e30dd61a7435d8dcc954732fc6974aa185e634d465a8d2e902f19d46698d348e0b205c3824a9f9982169a3b4ccbb0dc6193434e8768953714b41f14a9795da15fa3f2c58d0fc92a3e371857e951b37d41f34a8b8aca) (ReplayFast.packedGroup 6 0x159c2c38cb3067a083428d433d8b8a32cc2c385070a060fec2a7829c841b153c19e823b04be08346ac83fb05390cfe19e8405067e34442368689075213c219fc33d041a13bc27882b30a82025c31482ae82ab0cfc0a9c17b033105261d7815481bf17142b385871966108c620845f1baa153c07782eb07f6100417682e70292054c3e380df1b1a204c2a2867b04c20a4456e84d509de13e43ca83e3116e225445688bf110a214c46283c508b6152c27b82f30b550f8e42583e3116a220444887fb0aba064462d43e388ba0f8c23b86b70c9a1a7413e872f10c9212e46788031132222443582f31849204e3ca83b508da1394688851a81bf017c635803501be121c1bb47c78b8a159c2c382eb05650f8e22e84770d6e193434e83e30a5a0f1413e88128f7b0bd443e475990be212c44b467b9a2e141c28d4337928219d44cf428d832219ec23c40199baa0a3419b845f0eb201cc03780190f8e118421083d10f79375671f85051baa2b9422f833695a70f245694cb598ee32d46384e559ca615047114d218176025c0498d209ca70b8c6ba4025806200740124c1d84ca3072725cd13067539261378d748ecf351c3b34e03817a02ec734831a8ba314f42e84ddf9616127458b4d538aca380a3b3cd830ece1d8426e8750824b0dc40928dde841f0b94107823d05be05fc0624d47812a025c6a94c5b85e6316c66b409d9a8e0272695c0611a560dda5c6cb8d117d391e252852b04f52c9e5938553109d2c9e2a88553164d383e7238e0f085e10d42a988ac9c1f383c2a9854f1165391e723854f1009391e72385530ff5391e21587f89adf35bc19d4e4589ee328271ecce307d938ee2f380789c1b05bc0e047b59c1a1ed40624e278a9e154c4dc8551196206ec50287d3141d388e04a809709e5336e2a8855319b5383e2a7842901e2257a706c5310a6a05ec0bb841a8f6b14c429a87b49c1315cc1574dd58a0a16fc6ea851a9c0b123428784ee9beb154c6464ca18376128a0f7c1ef194136de6db8de0970f2e1c01c4d638302358a6f4c56b0a1e134a1ffc3ff1d39094e1298d5a972b155c27b8b949bc7154c2cf4dd595ca18a436f4db780be0fca6c9c2f904d20b1a6acc48d1b2533062818da0985308cc0e946cd877e1b325e5c0c700f9197e63882f10cbd2e0e4648b8310d917ae2f58123022e2ec214ec1e103ba0a742f04b2d85d6056256ece3103f12b06718860484a735641294abf807a01ea164c269059129c6046808b16591f160bb81988f6706b412081da8f5f1a341bf87a58022005c0e4428b80ce01a414547958752115a28fc24903c1128e3ca851f09451e5655f857a8de7123c1c284d48b57163c36d86f30d5a31e468f84410b560b1c1cf84f903ca13c2358c5430a7a106a231c4630256186c358475d891a134a35fc2e904ba1afa3a1c06119e51ce62338ca88bc7157c2f186ce8e4b05d404980c48e3f00fc06b80cd025636dc03d471d82e207021bec0950482031219dc3b706aa0df20dac1f9036a13b2199c33b0666167a38cc171020d1c5e24384ee8dbb37a433b45db8a0a13ba2aac2ef179514ee067807c895f117456e44758bb61c0a15bcdf5055d0a362b38759056e1f1421a8ac10e3a15b43ac82b70f8a10d421185390aea0a3422f87390e320bd438787090cfa1c5c2578475065912be17a8c2915fe1b740dc849b095e1d721ceccc10ce90ade6f18ac10f661c7c3ac839d056e1c942308a70856f15d42aa875919761bb433e8577158202fc038806f0322331c0cc82b717a21d0c5cc439d8aaa1d6465d86e30cc21c7c22f853b08a6049c3ca81911c0a14ec2b68dd5073a1ce23cac71f0aaa32ec376867d065a0bbc22f863d0a76117c6ea855519761bb433e832d0f2a2aec17887ae8f2b14ec22f8dd50aea1e94179879497ab09a4746471f8aea2b0400c80bf033215dc15b871f17aa100c5e94e058aea1c62700c2e705b537d61778a389bd319846f3c2650591378e2b387c496ef11742138b7695830bac2988dce8bab044c0888ac0878719342c8826507861752143c26905e20a1a6ecc5c904ba146a6d4c07300e201bc2b98da90a820aba6ddc2e51b7533666df81f316f5320e2668c828bb306742ec83a485fb05ac17e421582220852189c5c10625032e05383b480db061c036409f85ca027a023c0cb008d1f462df87d092c715344b14115822a336237dc2370df5180604786009a03019c68046f981161be26e1c6310bda01e400281d096bf022c5af4afd8a922bf2383c4770e0e330a3e8c5630b6a092c3e8430b9b8615ea184c30b0612031260ecc1d19ad1bfe37f8e7a9ba7118436744d989de162426c4dcd8122025c1da4d878126025c22b4b87994e29fa3e1c093012202ec5c3464f84ca0bcc327472b8a7614f4076402585ce024c04a80bb017a361c01244b188b612c2390c72b086210d4390472b8e5610dc3e14dc18a8214e41544db78c3617a26dac4cb0a8935862288d6108ad36a62b984d4975b09dc5d68038996f32dc256c2ed0aa2167c24384ad0a260eb46ec49db82ea31f24c9c99313b52fe601c813517552a062ba8bf88d571aac5404a9f85e62a7c30c429f853e15126cfc8610862219a6cec1fd065536661b783cd07ed364e28184ee9af307f46974d758126025416f4d6b8b360572679c09719e5358e0c382da9a6f)) (q (ReplayFast.packedGroup 6 0x2c8c00381a51616010403c85e70c1607ac0af810480073844691400194ee045c066815f05f6094c1fd8001000601046808b0b045608c40f58b1117a62c3a1fdc11704a603340af83fb00f2003471a43fb80ee01940af80cd04a632ac67c8b07046e05fc58a432981863aa2082cd2302fe3842003c0c303ba2c846418b1903b60a0425a815f065229dc1c98007163e0ef451a8b05020a0e02003c185030e05ec582800716110ca6590808300aa014c2428ddf1001074e53b815f034a2c2c02081d3162a05e40c1817f16122c1470880cd1949074e0d68b0f035e0bbc0e98b0902ea2c1c17ec2e119a5074e0d68b0f045e0bbc53b81a5011a2c2c020806502be033467c81d3163e2c840c280071609074e1de83fb163106c658e8e1d024605dc5844077964206c458481771c3a01dc58941b182462c4c58e807785f613e406181d3161a01dc582829b03b607840d8840902c50bee1df83c11632100458f41d3897208d40af81d3160a05dc58480cd033a0e4c2048b1883a708d408b8b0902f605e458f8b150506074c31a86730df501de08b8b0902f22c540bd8b1f0b4613e403382fb00ee16ec45442fb82f22c5411b817b163e168c1e08175160e022c0af80c30172180c33686730a0212d40f08e3905020bf458742538502030c0ed87b3034a2c3c585808d0462094c2c384ff14ed094e14080c303b613fc0f5401180222c3c1c184b51c7107ae590800784a60bec5918a77019a2c540af80c300ca001c1408cdf1616010428f81db0f6601e4266819b161e179c6928b19045e298469483bd163e06040f58b06800f29dc066815f000e2c2c0208b6500f1001e17d8b2314ee033458a8c5b16320e4c0038081163e179c0c0860b0c3e2c1a129c2fb164629dc0668b1502be030c58882290652094c14087011a19094e53b8b15065208a4066867f1616010412981fd161e17941628b19096a13a46d58b1a85f729dc0668b1502be030c63f840b160e060458f85a30c662c4417d86e70502191c33f8d251ab62c2a319ca77019a102c583818118fe2c7c1e086330502337c58586ef0f6602345874633962a2c7c2d183c109f203340af8d0d0d6a1bec25a85bb1c661db43778b0a85f70334194863305f5316e06184cd1c5d001e066815f07260ef4003823704522c8c2fec5171621102e63f815f14ee022c2058b19096e0efc6af440b831603ec0938189145a102c06c8c7f018629dc2fe83bb1636316c1af815f018602fc3b38a77145a19fc1408e37162e01846498cf3194e132453f45fd81b2022c0af80c30bf931fe06180bf14ee02ac118823704562c3c58a8b11035a39f40c1817f16122c14583811717a6316e585804119560a040ed4bd399be0c3c710468b80ca08d425c81c90d7a001471d41ff80e61d9c0628e130446091c11e8b0f161a2c440d081ff03a218d43398d548b0f05e40c38b090b0e2c7a082c68b193604125dbc3991533325c1ab8b1683ff1d9c25c81ff164507560b7806705062a6468a8cff1a4e004c0ea4a99801a003c54c4b99844608ec11e8b0d162a068414181d50c221bf25b2cceb1a9d1c3619a870c96bb045c0878b0495670e041c98b20955b13242a24a61811a08bc68a4a4f844e08b45888689161d08061ad82009497101458e4a4389762c8251ac29b162528be14a8b1286ff02345ae4017897a0efc6898d2706fe005c00d49d983d2265e3b38b2093270eb458b496f891a31920cec4b911320672467cb0508262c7a44cc001001e33a243ecb051c3a33b2435cd6703a1212e589884b161235dc0718b0702d6343c58a484b82c234145834831897a0d441df83828cc7198c6f3482d905a2094409cbb7086e10c441847c7885e10d44ff475d916a0bcc440472f93920bcc4d4471b9322276417889b28bc317844b982f9132d178617a82f312d9104620383fd0a89102e20584110bc117e65e98ab302362e622f9c96f132511a663b899087f70fec2668dfa826711a409944ff8042020a20ac4150a8907ae16181ea89ab034432243fb990606c4279405784ba015c26a433d86a22d9204cca571c1e28ca02bc33d0132154c12e805709fd0cf619e83fb008209740fd85f3018e31fc5e545f38a9e0af451743fb87f6082c299851709dd0fee12e83a58a9e2ab20cec2350bf102662a7825d057a0fec2a885f314aa010439780db1486009c01680330a6214dc12c81fb033a045c527871b029a0aa45308a2f03b6031c04c8a5b0bee0a0c69383a4833b1cbc06d80dd149615442f98a55004e00b40198259033a1c6c2ce8159814e05620ceca430a6214dc1548a6103b6296c0ce83468e5f0fec12e84ff89fe09742a782bd067a1fe4089811d14861f1452744ff8a9e0af451a43fb84ba007c04183fa867b021412e83fb09fe0e6c12e833c8b570af46f244ff89fe14cc5368517075a13b227fc54f04ba0af427f839914c9161e1e086ee89ff097426ac08507f7153c15e8a2087c7153c15a8a64867b153c2a982bd0876298a167c05b19b5083611884fe82ab15940a4c5030eb9037e3d98d58803337f417582ed0b8a159c65983fb067a141c2a7801909ce2b741678544803317142b38cb31baa00642c380df02aa083419e84050a0e0cfc0c38181029213cc2a082af05650cfe2368d2101890cf610685c50ace32cc2c380191baa0cfc28d420d8b8a) (q (ReplayFast.packedGroup 6 0x12f407140e7835e005c582817101be2c640568a4301c71a343d283828037006c0718b23004f009c01680bb8002001a00dcb1102be06bc0718b2301762c3400b8b0502d2037c58c80ad01a600041258245162a2c3c14182c30036066c09683bd087a2c7c288846c81c702ec5868017160a05a406f8b19015a12f41df815f02062c440d780e30506039c58a410382be037c58c80bb161a12f400b8b0504722e6458740e381be06b458c40bb8066040c05d81af00c62c4205dc127020602ec01980e3033502ee06f8b19002e00cc1df8b23049202ec0f141ad877e066e00b8b05011605a406980ad19fd040e00b80df024e040c124815e82071cac57984d10a7e03b2073c23d04862c4458781af06fd037e06f819b1629037e07381030502005c582828301be2c320cdc0e7004e00040c2ce131ab105ee00b8b05004e00b40008629162a35a41418b0c820b045c5844103803e040c0418a7682070414588803507aa325c00b8b0501a60004516810308022c7c0b88107193605ec08b8b1309c62c220bdc1af096a005c58280ad145a370c58680bf099a03a45918b0707822d7a081c105162206bc01a83d5070e005c58e841b1c3a066c00b8b0501a6100470e810282d7226437b4105802e2c140698035020a08ec11e8239161a2c545878c97096a3a54084c611089d041601680010db1039e01a8c9681cb02b4069803319fe038e14081de817709cc53c401b8c3a349c0d08283039d005e05680d3145a038c07280e7160e022c0af816b002e2c8c11f824b048a09245888b15161e2c340d782c300d2006c58c8413163e05ec58d87270772173a00dc15f002e2c8c1248b0d0036091458781a1015a290c0e8401b82be005c5918249161a038c583824b162a091458782c3034202b40d6401782be005c588823904762c3c58680bb0c5a006c25a8b00803702ec316815f002e2c4411d8b0d04722c3c0d0810500362c62082c15f002e2c4411d8b0d01c62c1c11e8b1504722c3c16180e505c213e465185bb163e2c842d184b9136902ee0718b0702be005c588823d162a08e458782c304762c340d080ad1a89005e07380e5006628b400b8b0d01762c6405f810b03bd02ee00b8b0d035e363c53b8b1301c62c1c07280e7015a00cc14d80bb03bd005e0d78017163e0f04084816b00d2038c583808b015a34546898d3319ce041458c84bd1d5a006a082c16b020a2c84204839b163904160c28b20802f04140d7810902d601a40718b07011602b468a8413163206c400b416b82be038c58380ad004e00b4054816d02d62c7c58a81e9010a091c5918a77161a104c58c86cd03630e4452541ad9a8a18b20bdc4e50829057e013802d00020312082c0e501c60f041df8b1f19462c6205fc4c9099e151205dca2d016e2c8c1df84b501162c841c9884b0ba502b605680bb035a09cc5168237045e2c8c58784e714fd02ee05682230066076a05bc4c71b6902b60138b0d0002293a03bc27301ce0a7a020c001132e0312003c23f01890016066812300f5000e673844e800304245908001161a000c0668b0902ee05d40bc8b05160e2c541418077000e0d1c3098c9b000a339c2f68041096a30a203bc003019e2c4403b8104800702b40008b0d02be02dc58c84bb07261ebc1198b15017e000c6758080816f0004586817b163e02b40af80b71636023c05d81b1017e2c543998d270392102458241c984660a0c0e7801319fd02fe0bc81831612045c58240bb816e2c6c0478001161a05ec58f80ad02be02fc05d8a2d0d162c8c0f38b1d03a6355c6ad8079162e2c2c01d800506ae324c2b883fd096a13142a281c91d4a09dc1168b111c422c3a0e9c001161a01a40af85e703a638a20f3c001161a05ec58f839b0102179c692860b0e66000c58a41d3844e17f20c2c235033902de1af8001161a37ec1c384b5075a2c5c021839900fa179c3428b01161e123427484d2815b02b405b8b2302f62c7c1de83b916322c6c2818dfa82f70004586815f030a061c0bd8b0503a62c5205bc0ad016e0004586815f07820bec58f8185030e21f458a41d38b9a2c220d7c0cf0213021453b400382be060c0bf8003160901fe1158256808301fc1cc8393162e324c58c400782ee05d45828625160d0006000800714ee28d419440078002030c516800700ee06c45918b130536078426583fe800f001c0008177161203340328185163e060c58a815f018601e42f78d250c9201040ed87b3034a2c3c585858314c22c441e081058a2e2c8a020ca350001001e00080c3017e02ec516804100862c2c58b81a503ba076c2b982a102120802000cb05000e2c8c0428a77000201dc1298104835b28bc58a4001800e2c8c582815f14ee01dc08280cd00022c74712819b993617b4040839b1641001e58280c3035a076c0038281010a29dc08b8b09162605d40bd8179160e384458f8b1503361c620d6c021010606b453b8b05022e074a0d6c1a5035a2c3c0d78b0902ea05e458382e1162a0b0c28b8b0f16162c4410d81fd1091066e30686151a321a3c0f5819b034a06b45858b0f03ce07ec0fe8e2d162107ae0ee8c83096a2c6459083bd07260e02082cb0902f22c540bd8b1f02ea2c1c061810503ba076c00384b505022c8c31286130d6a1bea082cb0902f22c540ba8b07035e06b417e8b0e800329dc06681170002) (ReplayFast.packedGroup 6 0xf446b0428d8a9a1472141c58f151d095e2a583e684a713dc348424b89ae3142124c4e115a1091e6fd83fd017e319202ec05d199509061c5833c847f03dc07a8216847b335c69e81ae84730b5c56a8276846b0bb46fe421b85da37e20dbc1d7036d08362a387e4841734f466b420780920d9429286e307861b82100c571083907fe09980c483fb15242a589e083f302341d041eb883a036c63141e783ee06da0f1cbd11746045c56341df8872333a0edc45f051907562a38d3883a7119c0e7c3d11bad072657f846f08e23a420d8c0710a7e1e520d6c2f30e96374451c86ed08e206b20d7c4351ba106b633e8cd6834b153461b419d9cae37420cdc45d15b1064e22e854d0d3d06162188dd0800732bc2e48002823f047c68e417b823a1c7a0b7c265160505ae26d85590be905a6282861680a7082c029415f933e06444ca412d85e20be44e1410f80ba34ea084c5c50c1d041e1748de2820b1414081c56d189d03ae27983b1043d03a601b81f9048a063a073c3a91b15039616a83e081c707cc172821e81bf153464840d38a0e0312060c37307ed02f6247838509a102ee0c08c7c816b17ac2fc40a9840e35ec13d408181a2321a03fc6d505f2049c6ed8a3880fb07cc2794073807212540fb8071875213ca037c03918ea01061b683f6804f27344fe8a0080370b9c6f140178a8214e4153400385d60d32000c003004e2c64039801b002e2c34113808514ee06bc032800100822c843b380c5048a2c3c046806f1a2a0dfc69284b51b462a62037c041004e2c64039800116421d9c062824b00dd010659080411636023c59180271632000c00d8017161a089c0428a77035e019400084b903fe2c5403786011b621bdc17a864300fd01be58a816f02e6233a020c027163237ec25a8017004e2c6400d8b2300822c540018b0d044e021453b81af03aa2c142048413163a2c7c0b98b2107360672020c0271632000c00081ff1641000e0138b1900e6006c00b8b0d044e021453b81af0002000c02080d31c3a2c547098b0f00de01c45918c93162e010c03c85e716421a1425c8b0080e300040138b1900e6006c00b8b0d044e06bc0428a77000601040698185162901be0378b1f0036005c5868227035e021453b80030082034c58a8027163201cc4ec406f8036005c5868227035e021453b80030082034c58a8027163201cc00083c107722c8c58d824b1a1101060138b1900e6000417d8b2300822c7c1dc8b1b1a12142c6fd4041804e100458c4003804e2c64039808514ee006c00b8b0d00060004516810f0502103c2048413163a2c7c1e083b916462c6c590899706be34241cd8245161e18ac34285e70a76368c01d8b17194e2d046494027808202d40134041810a29dc00d81af002e2c341138a4301ce2c82013c01b002e2c3411381af004e2c8c1df80e2804f006c00b8b0d044e021453b8b2109761bc458d84e9161e2c0434285e71b46264a00bc02704822c3c00d81af002e19145854017804e09245918b21010a29dc12080710006069400b8743162e0e646ac8dfb114a12dc58c4017834a006c0428a77004e09041248223017a01c40018b1b002e368c58b806100720d7427a402780e2010200dcb1116421d9c074801b0ece000425c84bb16462c6411f86d88037006c3b1801b00e601c403785d1004e15cc155806f160a021453b800101ca1c42013cb130036009c039807116f20304000870d066a1bd41914027810a29dc0388b0d00de009c582800300022c546d4816f0b0a2d7458985cb1611006e05d8b230ece021453b800100fa037c5868b79046a1a240628b0f015208f40468b01162a18c469386850cda1acc2f380eb0102006c5828e1d02de0a0c17d816a81d7021453b839b163a100417d8733163d037e3b380de80fb1d9c03e80e981be2c3203ec0bb1646021453b8001046a1a2458780a916021a142f3807d16320efc073407d810a29dc5db808514ee01f40218a9881cf0e4c2c040bb8ece02ea072c5cb0209014e0298d4881bf00046b440d3960a05bc43e40ad9bf6325c1b084ec8153009c53b401b80060004087841305022c7c2d18d6508ca18bc15f843d0035009e0668b09035e2c4400085cb1625006e63e8b06802f0004038837d161e17bc32485e70d2601943b380c51ad209241238b1116462c540d783bb1b6201fc17b820c8023059c7144003945a037c58c801b160e03a40758003077e0ef41db8b23163e2c6c27285450b62064a001c15f004e2c3406f8b19002e2c14056800301ca2c8c25e81d5162a090c5878b010c6a1a3c715883113262c6a001c027161a004458f80df1632005c58280d3015206bc588817b047e08e40838b23161e184c25e800281cb009c5868017160a02b4069824b048a2c54587816f050635c2013c08514ee009c25a8017160a019c0af823b162206bc0568241161e02341238b1502de345468980df15662c62013c15f04762c440d78017160a091c58a816f04822c3c04680e48023009c5868011048e057a008cb1501be2c640698017160a039c38c86150d1e341c0138b0d02e2019c056810319fe29840084103835e2c4411d815e81cf009c5868281002e037c22f801b160e03ac0198a7b03bd009e0738b1101be2c640138b23097a057c00b8b0501a608e411e8b0f162a0a0c0848718804f039c0138b1081c7))))) (q (q (q (ReplayFast.packedGroup 6 0x31e468f86cf08be0e34164449b88c216a21c6c1270719113e06886f888971ecc632412d889625c4225812d1329112e22782f10f7a26020edcbb315d6045c5eb416b83b605ac2e08a9a8817170420541db83b617040b5840b8aa63222103c4810ab2151c10341fd8b8237d20edc7f903b617040b5855308163a6c2e08df503fa27cc22c80e713d907f62e08df503fa165422586331941112e2e08df501ce18a20fec56d11de235447f88e3032211640fe88fc881705ac0ed85c10aa626fc4f789430ad6064422c89eb1d3613444d0897d0ade07f6233844b081616e20edc5c102d637d40ed81fd0036126c2b584f7120610d447f449b89a213dc477890311fe126c47144d1937e27dc4f789a10937064456141fd83b605ac2e08df5093615ac1e4862f086a1c840fe449b82d617046fa89630206126c2cb86970caa1b8c63b890315c2251a24dc1031c3e27da0edc16b0b8237d428f801b03b615ac27b81050c6623bc48188ff05de1cea0edc5c103b613dc47788db1206235447f88e30a0a15bc2078e9f0c9a0bbc30c849b0e75076e2e089bf13ee25f44f78943120226842b78191081e193430c84d1040a076a28fc16b0b8237d44b181030b7a108c2b58de1079203bc2cb86970caa1b8c31784350a4a147c19b462f8206240c36189468b7b05ac4b185bd0b8237d4081856d079218d431786c3128e18cc3a34635820623bc36189308c5f040c31788fe8c671d9c2b685c10a0a161e08284cb0b0e16d22dec5c1020626fc4be89ef0ade18ba2b5c9f7105627ba076c0ed018200e2184c56b0a1e16f2183c3071c060c220aec15d02b518c6077832e8c5f1a5c207462d86ca2d5a205c12705de102a197ce07065e086a314c94108b224fa312c2ed1aa114463a7851089c71d3c27145078e9e141a21ec74f087901763a7805c899f1d3c267423f8e9e08fa0ffc74f03fd08e63a78238842f1d3c10b40038e9e000a069c74f01a5001e3a7800680df1d3c037420f8e9e083a30fc74f12e912263a78488867f1d3c19f461d8e9e2ed2184c74f061118563a7872485871d3c161429f8e9e0a7a308c74f1759183e3a78cf286031d3c18046018e9e31ba2fcc74f194d17d63a78dc484ef1d3c13b437b8e9e0dea2e9c74f1c2507a63a781e88b0f1d3c31445798e9e32ba062c74f018900e63a780388ac31d3c63a416b82d60c4e3a7856d062617041738e9b0a6e35d462c80c483fb040c2b081fc8a3f25ec63089f087a7124c1e940e78a0a0ea40738b71036a14e4121833c89a314142e0863d0b6a0bbc2b78a3712f905ae0e9816a893f1d3c053858687ff0cac0f2824d1ce90a0e57e88e282d722740b5854f0b82040c646887f11460a0c47e89e9127e13dc2fc428390c20a0c13288ff17d62022146c9f913450a0e0dd84f708b617d20fec24b13e105ae0fe899b13c227942fe88fb127a1eec13281bb02d60ffa0fec5fd03fa27ac4f6893f11fa27a427b81bb13ba109c14641fd8c0217f40fe810308b60a0c4dc851f093e13dc268449f8fa627ba141c8a308b60a0c27b890311aa2f644044499893e126454b428388b6040c141894709a2240a141c45b020618dc36d86e50d7615e430782830ba5183e4a08945178611da301c2ed014e032c0ad839f15cd136624684d88c0326844ce89a308b617f447184f713f2314c49145fd8b82323402b84ca8bf306ec4ee8c988beb040c64c45eb8a0a17ac26545ef89b622922f5c74f0ade3a7c31485b48a4f0b9429341038b1a040c45445e58e9e1e546eb83a905aa07a427845e183e62dec03e45dd8e9e0b9c09c8c1b07562eaa09ec2e71bd501ce3a78795027a01ca2e9cc5311fd173e2a285cd8e9e35f2081c10317721732081c74f0b1e14143df81030b9b164443f415d93b605722e5c58f0d4d16ee1b683f28b631d3c053821b04b2161e703872502b50d461a883688b0b03c45484583822e044450b458185ce2b1223dc19108f515c61788d9d18e115961f88c6a89071594241455596e214fc6eb453d80be2fd2293c1f31bba0b7429b854104de061c2cf85af1b7d0c5645388c909ba2332122c4ed09e6091456e425784ae09f4293852d1519040e2b6831302060c54062453b971a219a297c2ed0431147e6338cb08a3b02240478b308a2331d41fb450795022e1a1b5c3df009a0daa02cc0590389140624a81f109dd13d617281f30439138e04a869489af2f846eb44d398ee31ec55544d183763262267c31d04ee2f9a03cc03f019a047403c44cb8b823aba25dc53d0a82134a247c127081512162ae8461198511e60f282ca88e314145724465998a37ca1ddc0f10775011e0238d0b0bb9113e3de89a4887b329c01c84950e45107617983fa881f1adc33b8191081e331a20ac46106b9103e2aa847888171b7419643ff8496278a1fec60b04290fee1968d3d1a690f9e0f684f087ab2e0444b43c3992e29aa1dfc0c71b2d0eee3e68a9287430bbc154439d85e20b221c1cb730baa2e7a1c0c0f11709082e1058dd086ff08cc1178bf286fb0e745b1436183721f821aec2f3147108f62f0871a82f7064411e416182c205ea1a3c55315a5092e125865c820f1724083433d8b8236e205ec57101790ca62468de885fb031c55f42fb807a2f2a17bc5710de50b860448a70827f05f409f42d78a9614ba08ac0d502290b0e1738bf8853f) (ReplayFast.packedGroup 6 0xc22108c3a904210ca62668328845f08bc1168c0c8a13034c277450789021302266c5891c0913261ce81b118e1131e22e89ae8363079409381b0898b117c244c4f90aa9046e08d812302322a7208dcab502362e6a191c2d906460b640bf82de87070e0c2448a9487af33ec69b43ab82720f5c1d58456896f12e425b8c0a81d3124c07484ba85ef0bdc61844bb874e13ca1c1c383023a045c5b34347891a0d1a219c433100a10c43ff4433886e10cc46144898baa2a9a225c50308963562241c5c7090511f6601811b174511b627784f1012e173202fc05f06ed055e0ab82aa842f122410b446b8d9215ea231c56f18a9115646e845d11bd0cc6549802901de0cc2227c04f158d0f761ee89fe86730ce4613845b1415107e492845d12510e8617680a7074110662e08dc6882305ac4f3407f8aee01fa183c305060d0c5617685b0817b02f418a43eb85ca17821eac08b0a3901061e680408777116423b43a188ba2a92168c06519f101a603485d884730b4411c420f8122083a0ffc3d103fd0e3e2c88c98871b2ea430e437d940e1174508435d930611744c4433f935e11644d64339984e27fa198c3650c050c86433842710c50c5e421881b05ea208a17bcbaf02362b6a164c17f0b5d0ade09a8038855311ac681413b82760aa422a85431ac50aa609d8456851b0a344c142a793a611744e442a58aae169a151c2f51151020663b86ed0cfa134c1e08abb18be059c04042a18ab6098c078842f1cc10a7672c8cdd02222aea146c45b130d09a6615890908b6243a124c3170a1a312211fc89f077621fa10ec8c108ba22c210cc3310671085e2fc8722840308ec14e4017996e005a0cecdd10dda19f4371866105e606746bc8d4083af03bc0eb41d98b821d9c2f541d7851a160200bc017017906d62b7833c82f30f24210413387a204ca0b1c7c7100102f612485ef0492228a05bc1b509e1005e00b80b705fe04c405e40bf8b92006a05ec5c90ece140c2bc851a816f005c2b98d590a0605246ec8588816b2dfc43240598432016410e4017816a0f242a982010ae602f427c850902f2169422f8017099a108415080b6802f02d405e84f9040214240bc8577057a304417783c90ae61d9c17b82a7054a005c2e884090c5d02f63b381d7016a02f43b380bf0bf20f2424540bf8aee0af405a82010ae602fc22f83eb147210141d040bf816a07641e485530ae602fc0b185530992104205fc0bf082d07662b984bb047e0aac0858216816b02d422f820103b213e428485a502f1058e246816283b30a8c0ec80b508be08041ea85730aee1d9c15e824b02f2155c51c835d05de0adc154826f0a3e113c231826905920df215bc10d067d0a8e05a82010ae61d9c5bc84bb056e075e125817982f222a205ac5030aee10ec05a417989c2232a05ac57d016a0a8435840b58afa075c0ec86f504020f542bb8767057a311c5318c4307820c846e88cd1197e1bb4151867d192a2ec4283817100762ba40bc80b5075e02245a74179807630fc04780b59762019c3b3851918420214062822b15c605e406780b519f10c8620c841f071a09a41c7423f8ae62de425d84090555080621185770b5213141f585090a16154c1e48201057a08fa100c4cd098e080408682a11a5a11b211fc7670b7a061c23e83211be208fc5b743eb817a0f243b382bd07d618cc10084c90c5f154c317463383ae02f41e48767021618a66db803887d72de425d83ea898b16a41e48553084615cc3b3841b082e042c1c28629042e1314317cdb70c3d18a62b982a11559085e1e4876718ca36dc10b45a98b5220922dec573054e0a9420985d08b5313842c2c42b115d15f62b981488ad7155c22c84611781147e39784e11335118e40e84e1103d0ade22f8413056d113e49184e11255107e4a484e112c9106650884e113e90e3e4f384e1140d0e3642184e1105d0df641f84d1135d0cde0c380c4859303c465d8acf1cc21b8c24e852d071d0a3657887c085070c442c0426988ba2bd2105c0f50071057e1728cd8825b01fc45340fd8782321a03fc0fd1cce20940af812d10fe37443708c7905f222846e9889f0dc619841e8807e82bf03f40b58103130225f44b5897712fe25ec6e8845d0dc6057c1778afd11b61afc0c5897f1ba21bac35d855712f625dc5bb8df308be25e46e483d1083232a20afc16b130225fc6e886e30cc225ec51c845f08c225e46e481271bce247a096c16b115103f60b5812d071a03f4141815f041626f44108435035e1cd43708461059226ea105c20b084637840778269105220441be8473183909a60bd8941190a046460e420b84d231dc105828d0cb61b8c088817b0c9a0cda0afc16b025a0e344ca899f103a057c21a8a36850705ac4d289c313ea0a0c21a882e85072b0c0c8882e81fb0e342ad816b025a147c14180fd108226f439a8cbb08be118437189bb0cc22f546e440fd913a304c134855b18ee1cd4269820b0cb60a3437183c102ce04440bd80fd0cc215f423188f4851b09a463b873509a6082c32d86e30dda0f04330867d1b2623d46a08225089d0a0e1c6851f1342266c4ca828d133e31dc22e86e30506248c55d84af031603bc703428382060a0a20cc43b1a0a107c20c83851bf5147e0b589a513ce156c4a4882f09a310bc2c2438d82d626044b5897112f605ec40c42c985f2)) (q (ReplayFast.packedGroup 6 0x2a5c2a586ec834f043c25682a706720d7428f89af09122572087c4ad054e0ce422e810f06ba147c4d48489129d043e22e84ad0afa0a9c19c8269021e086c12681a70afe0e8c37682ef0cfa160419789a901de2ac44a741a782c615f2087c4ad08ba0ce408785df0356069c038410f895a0ce4176810f027217f42f545df895a07122beca0508ba283a134c2690a79132622a836f09130bc41ff4455935611744d84269802e09a412a84ad0a3e0a9c154c4e1025909a600b8269095a00ec19c4269802e12b42fe803b0a3e0d741be8b6b0afa26bc381866109910296052826901cf147c07340a58bc217bc134851f0bbe23c415482f30c06117c0528455091216e2052cdd70a7e0292301c5e10bde155c134851f0bbe23c41798cc30e06198430184c908a9180e00b8afe8bdf242c22e891687b304dc1ec87948bd712b417682a706fa26a41b0894e8bcb21dc22e88788bc3153c2e2859f05da13322efc8e508ba23a22afc55f05f2169c38186611b2606c436a45979266117449b409d822602722a6c1f305ce361473a40df8a9a332406f85970316093432a8e070fda086a2a5c1b90cfa18c2297c54d0b22165c334838f0372037c697824d03ca14ba1ffc54b01de19d4325864d1a3e19dc1ff8d2e8a97029c1768e0702b6062c247436185e6029c1b086770c9a198433a8aa91bcd0d8666b8d41031609340ac821b024e0d8212bc54b04ad08f62f9803b04790a8e15188748b1315242c442ff846e0f046b285a30ce107d670581f504de394c17f81310189170e17585510b86167a2eec1870ba5136e6bc85de881f11740788429081e0c7e326869d04fa14b457d40fd85e6136c20e8aa11c8a0c7c57f85df01a2059c11880fc8a73005c5ca42018a7215041008dc08bb3226c44582f311a11756035808f076e345224fc375091a388c66083a70792154c245849e890b31e424245d1996e070a2dec98508ba262a0edc54d1511046e08d81da843f07b410f459b8b3635ac0ad817582ea06622ddc8f7182e244a1decbff077a30122dcc017063d16de2a785bf191916d61398a7c8b67121c5b845b19272064440a45af8a9a21a22c4c54b0a9a253a2b9c3651cf114f6461845d116505262b98d590b120522232c46517bd06960dd81a48a3b1474456845b116d147622c8c3489eb224422e8894845b1634116431386261fc220cc0f70a7a0fda1f1ca1308ba28221c2c48d070a0e9c1b683628787122c30843738a3218041b980f707f10dbe4af845d12a10d3e4e5845d13ad0cde17683e701a50c8e1378dba8633124c1e1431184de0c446dd431383761fca15acd3111890aa648c845d1219095641a851c8467258422e8952820b13e46d040b58ade092419e8319018900c600e803106ee373203fc5c10a0a0cf419b85b48077000c05a82ed014e00ec27a805704b2364420c83230a8236fa01dc0b5014e0bb40fd80030aee125c2fe831d00fe13841f18d851cea1ecc15a810516a630cc6038c23007608cc12a4105814e0bb46a6821a816b15dc24b80b501870dd405e40b58006041415480c3069e1b8c3708c790aee000c15d849703862fbc29d836f016a11642b584330b5d0aa624b8003020a01fc2708003063a15dc24b82b5186621c41b74105862614142e084cb055204122d7c10315fa23bc46d88ff120a2e2447e41059c3204122d4c49509dd143e0f68e7489b30e9c01c43098a1e0c2420084d88a3f2ee4061451d938a11644e340c385ce030a1a6c955129625321a4c5610b9d0c1e6d282eb0b86299c64f8537060e32b464780a71c0e2cb406e83490a3a0d321a4ccfd16e216cc6eb43078b860bac62c8ab70189000e00183070691147653385b90b6e0604003434f9a6a15fc2bd855b0a390176011805c869717246564325831e13bc171c1f7007104ee0fa80c481870ea46e58139027619ba001c5770b9232b471180c30006065c15c82e28007172465680031c460c02001c2eb1b9e14dc70081310005030e2e48cad1c460bac1a5834901860c940cb85a90a3e0d3a2d4c5770571147e28b83af09d9000e2e48cad1c46000a1a5c5c9195a388c1a480c3064a065c0bf8b2c869317246568e230aee0d241a581970af10d2e17585770695008e01b80228587147c16145a58272177407b853d1bdd14764c68431130112f62e482e901a50b9636984c50dfd08e61b284a4841f312c25e8c0e814b13245b8866909f2147204fc2e503e6027c07184bb0122029413b820f0719057e0f984bb05ca057c6dd82dd1b2208e21f3c3a91a420f443358dd70302144c1f380c48afb2aac262870e864707cc191451f83ee0e3222bc45f0aa9034e1d4859f0a6a14cc228845716e2060406943eb875201f41f5853f0bc90c0e1e5827596e2375c27c830283cf09d40f3451d8e122aaa284c26f1b762bb404f449f891a187a061c0c3048614220f3c49503cd1246176849e836f12440db44bb892612ea28cc3cd0b7503b602080ec8473024c11c420184020aba286c553174d112e00b8d350dc6163457e4375891a112a1b7c85911963914437434985d60ae41a442e385c615e41808348842f06ec42a415d9bc203d41ba836f042d007e00f80f702b906de13881b6877f07dc308422d8b22223204ec09d077d06fe11681be8a17346c30940eb83e203aa266c85308ba213a184ce051582) (q (ReplayFast.packedGroup 6 0x545ba8c0307be002c5d180d501e50116601810f158e01545fe8043872a301a004c109180600240878ac7024204246018009021e2b1c602838917fe013c59f841302d900260048c0900da2fec0848c03002a2dd40218ac7007e00142f686270089010e0048c0900da2fec0848c03180a026c600801516ea032406d804304520dfc5fb84e300a606045f18bc701ae01546038bfd093a0d4c08f836b0d06182206dcc0500d62ffc03381b08193034406d4043801230240368bfb02ca026c600808f0d7a188c021404582ca010e0058d7301b500260368bfb02ca0424601809b1802023c00a8b75046e00245fe8043167e01140648115024601940c34115802a2dd40218b3f019201b45fd823702ca04246018c050136300404781e3158e01941c88d1517fe04540d841e3801204820c3cce10009010e00483b317f900260368bfb046e05940848c0301363004047801516ea002c1ef8043158e061c00480f381e607260278b3e830f026c600808f0212300c0368bfb02ca08dc0218ac7002a2dd40278b3f019238f42fd404380ca0e5c0668ce1008501b60848c030136300400a8b7503922ff402683df06a601b45638397008617a4340836880db00545ba8109180607245fe83df180a002c0c38c0900da07a459f809301e6035c5e34187980a061c2e9809b09f213c20e4c1230212300c08783b303922cfa084c109180a10045ff81e317fa0e2c60341e3980a04242008bff00aa058c5634109821230120e0c0c9019a113c59f410988022ffc04d8c01002a2dd4202833b1746327410a409b843a021456380c7002a2dd41d68bfd009a002c04d8e710211026e00a8b75075a2ff402681e3080230140e0809a843b0ebc59f41e3873e02146008c03158e00545ba803f00160ebc1d68b3f17fa0e5c08441d99ade01ea0e4c123002a2dd4022800b021107062fb8d07028700545ba800b0812050a0d3c089002a2dd400580d502e233c40e082230c1a185467183ed17a105b65d18153802a2dd410a8e3d0c19053e10a8ba282871c745d14141887e3a82021c0430009048e02a8ac6824301545fe410985fa031c6ca4015950a005201ecd57180d005601e8015087500f660180150b1620b200ac015007a2ffc6cd83ad024500f600a8d9b002a300c00583b3075a2cfc600805502122b1a00ac03d07b60fc400a814f1bc500565fe8051158e00545e84109872204061aa83b70bae0bf201ec10917a204046018d9b00aa0ecc1d68ac7167e300401e812117fe048e6608c9282430e441aa83b70bae0012080c3db00a20fc45638bfd002b069c0668043001601ec2f385e90c161a041a8836917fe0054204810117450426005812107e20eb46018c0102460fbc2288c0502822f1c21f8839104e10c4084883c824717240a9412180a22b1c038c00b17fa301c1cc87f8801701c45e88085158e002c601847d024205dc5ba8d7f03321e8c6678e631059036e28b8bf6801701c45e88085158e301c005839907262ff45ff84091746044c5ba814f07e237f421d400b80162cfc0428ac7007a031c6ca82fa8017113c1d78c0100e22f440a18bc7029a2dd406b8a5b022604845d18c030f8a036c2028333068230145fd8bf7077210fc11480cf0015036e0b6840518090176720805c80eb10245ff407180e202145634071831601d409181e31806102403a818b0246300c03883bd17fe04745ba81e301b603342b28bfd1ce2010c6d38d808363104c5d141a78732301a0b1c393180d043e1cd8c0680e310140f14049947a167a013c51d03a60124140807105ce147c65b8339007637f401340718a3a012414182b507520be42af84f90aaa13c422f81e50d9e34fc6c940498bca076428e81630ad237f42a7804903f6147c1d48071021e125427383d680e301c429f80191bad058e0b180170a79058e65b82330a3e058c024851f05be069c22a834f043a0dbc0dd86d703622a8a0d3c0490a3e34d472286e1083e0c8463c82f316c61314152416385be012415381a70afa058c179881703920f740ce423380920f8c1be8e450465087616f845505e60d3a0ecc1d9043a3754013804903f6039a10ec51d0696087423386f4869715642bd86e30cc21934024851d0a3e0d2c16f84f50506186426d82ef08ce118a1a5c1d306990c862cb82df8a3a17246458d87069617241d4867b18d20312141c88508ba2202024c51d00921334134c2691a4212f2134c307193e36940cb85330bea2dc20d3c4c71351058e4ae845d129d043e1e88244814b056c0f28ab88093178429e80490bc2029408780a704d20bb40d382830b2a128c0b1894a834f0bb40d382838372086e10d825580ae36120d3c59509460c820b1c57f1902069a024c5e1014a043c024803b069e16f4264851f004d01262f080a50092009c0b181d307c5058e013851f08aa0d3c176836106dd01262f080a5021e029c2ca828302c609541d48e7919820d9402489d48507043c134826f03e60bb42ca862505be06e409c84a30699058e44285e1014a17f40b141a78b2a15cc254416384d205644e081ab12c105661768d35083a0bcc37186ed0316198433e815906ba0caa087c4ad04d20a9c2be810f034e0a0c4d7816312b90d76126812708f239d2141c4ad06720bb409c82830b0205641be82ef03160fea0b1c4ad02c606ae132857f1562) (ReplayFast.packedGroup 6 0x1342a980151006081c2a687f48193009c0084015802a127c3fd401580220f6c01340118fe632dc40080110fee0334402803b002e39143f880a7019206ac3fa801501de2a0c0dc80e2802b00543fd855300221fdc0668805196e200401d8017019215fc376867d0fe639143f881ab0fea381c197818b037231cc177815e802b00443fb80cd100a32dc400803b002e03242bf86ed0cfa1b8c354869d0fe639143f881ab0fea00543b481d70ff9032606680c8819f0bcc1ff40cd819a153c65b8801019e13dc3f882ed1bed033e40380110fee153c65b80cf16521fd2067c58d0fe60bcc1c780df009903362a787f3196e20042df8e9b0b6e1fd43f8804d09ee0e3a008c7f3196e200472788050076005c0088e450fe1004665b88011c9e201403387f50076005c3f98715019a201c69a8705102e1b8c0dc80ef002103361838617032e17d2064c433000d031e1e483848157123418c407b85ce169203cc095077d001e3fc80cf111e01ec03c82ef0156159c2a787511142064406388a905e621fc173858104de227c16c8007171610e41e483f501ee0d6c7188600800f2284430889d000e1192063c0cf111e01ec055856710c21d442df816b081e22745c5843902b901ee063887500f202ac2a780c900f6223a064c0ab0b8e0bac6f18026818f21d406480c710990326064888f10ea01e405585c70156153c2db8e9b11520be443f40c78ff2033427b80c6819b218413180ab02062e845ed80ef18762272064c87500f202ac2a7807b85460bc42df8e9b10fd01e63fc88a10156159c430854f0ea201e403d889d08720f241fa80f701ea077c077888f184a09842e7407b80f2218445080ab01e2117421480c9113e01ec233845f11520ac444781911c9a30e2064c86101562f7c35282b10cfa331c447407b80f6218203cc861114202ac43a8079019a2af445480c9113a03c406b889f00f7372c6e4807b10fd0326450886110ea098c055856708720f2420d80fb1a0a178c6e480c8819b01e40558567019a227421c83c907ea33bc20d40cd90c221d413180d3114101e6430887504c622840668079113a001c0788c25111e03542338305047d035622f8861115211d43674079819a218443a8263114202ac2b38b8b08720f241fa80ef03d630941ab8c97111e01e424140cd90ea02ac066843901aa227206bcb6117bd0356450886104c6034e0788c25111e033e72780aa819b021406680ab0a9e0bdc08d834505650336055856710c2103420981eb07ea227400383808193118444f40ab8156218445380cd196e228406484350ff103260648553111e228c722884d0356153443f40cd914e032444788a1113a009c21384af0afe03bc371869d0d5232dc4518e45109a005405381ab113e04f443f40c9802e21d401d80c88157229c0558017000503261ba88a31b1a36f41b881b9177a2b5a055c0ab1152170c0b540ab8156031e65b88a28157229c43085c91c8a213417488a10ea2378c069889d113e109c2b540a5802e34d204dc69d0d52005203dc1270cc501e62a9821880eb0af40ab40719cf20f2c6f781470f2901b607a82e280cf07d40014065986230bc1c88ada80ab23b448e82f311f1014e42d8847037621ea027cb8314a901361898800808b2e0c5f740438a3218a201fc2f305c900f61e583d90606122c2e64015878a0cc2008c66105da029c05286248017156423584c080130bcc2dc4007914210a444e4005810a2b1c0388085158e002404d8c01002a2dd46038c93000a2e8c1d98b3f018e001c1cd8c03080230141dc81710286069c3068bc70c360502003c01516ea03546038767010a2b1c04d800b05fa179c3058d231c1a05c45fd8c0503d23682002c0091926301c3b3801516ea0214563803f000a2f4404d8c01011e002c0bb84130bfe301411183b900222fec0b9896f000e2fdc06782d08023301c3b38d5d12dd00260428bff158e058c00a8b75013630045ff800517a2002c52d810106762cfc34785f110e6033c0a88bf6800b00f4002801516ea002459f83ed0bee338c683804502862ffa004c00900222ffc026804f1ce1004601e80110136300400283b902ce023c20481431746326c033804301710136008800502ce026c60081c11c961752022c0110136300400283b902ce023c03581c10bf5010e066844e807b00245fe801516ea300c1ef83f900860014601847313bd0046055801516ea00245fe804d013630040058011174600f4563804508122ffc73881d8808b2b1c5fe80050016300c2398397105100f60088ba3007a2fdc0228bf30462145c604404580222e8c01e8bf7044600245fe801516ea025428b8c09046e2fec0c186d917fe013c59f8c0707da36b4120403d845208941158bfb17e6302404a8d5c802300545ba821500222b1c0a981c88023326c2f680ab00122ff4005803c801300545ba80091746085464d85ed00aa01e45634009801201545638c0707360e4c03a8c02801300245e38093008a05f4091809b1802001400a8b750016019401f80cd00f6179c00882230189011600a8b7500162e8c02a8ac7007e033403d83fd0bcd0026002809b180200545ba843f02c2048a002c09b180200545ba8c050212300c00483b717fe01140298ac7007e00142f3860b0826053a029cc050212026c6008009076e2ffc02a8bfd0826)))) (q (q (ReplayFast.packedGroup 6 0x19f43e587870d521934032808b011e02ec0dc827b094614b42ca84468127020c376867d0d520194045808f011202346d9809301b202843ec807f03e600ec00b80a7168d02860dc808707d6028404383eb0752198432686c100ca09ec048803b0a56032c00b823881b3023c04586a91b6602dc3ec80bb80ca019c03f8509007502de3308065010e023c04483a907d6024401d80a7002e2d62050c66100ce022c046877f1bda0e7416587930efa0bbc0da4093895a020e0498dbd0ea6023c04586a91b6619843a087570d32147c04140938ea6028431f8089011a024c3b7808f01161aa46d987750cc21a6428f877081431aa433080670116023c04687cf1b661f64073851f0fd237b43d5409780ce022c047808d0fd231b43d5851f0fb236cc5b787ce80df021c12540678e9a019c001806480cf019403380a50e9a05a43b640678e9a1b8c03780668127094c3a0406f80de024a04ac6990f0d024e03280030cc205a400b85c9191214d429980930d3209d43d8409380ca09d43c940678dc6019c733807e81231e2c34c87aa80ff1aa4330808b011e01d4048869900fd024635486610f4e1a6403a406780ce0192041c7710d52193431f808b011e022404681b9041209ec2ca852d088e32e41d487a880ff36cc3d440758116023c3c38db30f1101963b58065187a01d203dc13907560b9c1e5807b083204cc26740758e9a01d4045808d0e921db46f682f30cc219dc3ad8cc70e2501f66aa84b910d501d6238807500fa01fc1d782e080ff13a42ee86de80fb01d42b182350a9e01f42748ae50dbe0394560407d80ea01fc2df85a10a9e02cc0588089011a01f4226818107c204fc05d8d4315922c9406e859f09ca00040a28b491666142c10a407d8ac6153c044808d157a2b943e8817f063607345a1828f1d1d01d62df82350a9e01d403e8083046a022c047808d1792090c28280b68107158c19e407f8b7e153c03ec14b0b3d01d62b1854f011e02240468b4507aa01d455e86df07c2139c12240758112023c0468b4507aa1814019810080e30e743be40659c9e1cdc03880651c9e1f6c045808f0f1e01d43ea840b0fde111435786690d3202fc3d6407581e210a4385407180ca1f8c3eb87b7084610e443388ad0e5203c438540659c9e0194037c13905d6021c5b6853701e5019667287e70f1e022404687ad0d321994320825304d21dda030c1911be5016624f8914807b00ec00b805d1c8a00f403084f710ce127c4b38b9106ca016422c807112b500f601e8e6700c100f603080650076005c29c806f10ce1e0c22c803d126901be225803a80cb01940378017092e15dc154406f8aae15ec3708c7909ee16340ea8b9500ca0184433845900de1e0401e892680df06b42378b6280cb0184032849316de00ea032c06100ba00941e4803b09160f0c019843c80c300ec00b802700ba13dc7228867041a254c21387470b1e16444ad851f125d017601d856f049238fc03f4059841a01644ad858f0e8e108c6cd4059879637fc211857f0dd61aec26b402381b2219a00fc01f05da008c053815a80470f2401183f305da007c20c808301ea02440fe801d0aa632dc0838df505760bb472e85cd00b20c7402e810300ca0e1c037405d86b2017202cc5cd00c20162011c0f507920bb400f8419003a008c65b81071cba0164249807d03e63774293835f05ba33bc5ee402383fa007401181070639008e08383f105da007c1e48419010602440fe801d057632dc096823d185a2b6c1cc8c32803f01d407a80f701260bb42a980231b22173423681f1003e13b2011c075028e0bb411080f701ea024c02d8039196e008a03ac10702ea381a037c1a9092a03aa030c35900f9016e6a5822080b300e413b81ee803b007402c827304e2150402d405d8a2613b202dc01f09e6025401c836d0195007e04b84d8803b03dc02c826f00b6007417680a1003e2cd410f81fe80b7016413982710a820bb41e4855300b6390c01c8a870c1e0d5c27981ed053e01746e78a0313a22e7202ec27304de02ec4e88c7c80b7016413982710a82016c17683c907ee056c307821309e5016e02c827104e6024c01c8d990389016602d805900ba1c8c24a83c907ee01841e482ed0f86381c037812f0331016e084843900b20d1c2ba82ed0792154c721805b00ea173a071c1d307cd016e02e872307920fdc1768e4300b6038c10f8d6d09d60bb414f801e821301746f040598e460974243849505da01642738e6c82072e9401c405d8aea1c8c07a848705da0f242a9805d1c8603dc2e74075821609cc019857500ea16aa080c73919f903ee6a380b4805b1d9c21d882d005903ce18082da81bf0ddc02d822080cb04b411e806481b715242d740d98cea221206bc3c903d503560788256812317146fa402f826a12ec74d85cd071a0b24277402d988a024c04a8bcf183e03545df829b052e306462681a1005a0ab45c9402d988a03545df8293012a307c14d8297045e024c5cb809116b600b4017828101ae386c1e4872307e612ac6d740d798322fc431d819e81ab025460f8093179e311414086fd01b2183430d80d5052a04a462640d581262f3c37e861319ce025460f862b1831034e3aa80ef062a06e472340cd802e15ea064c45908c22f9200ac01118820322008c0c9196e1fcc40080110b2a201400384e10946) (q (ReplayFast.packedGroup 6 0x14600185990a36140c027ca290aa2153c05e4021804228a2026c0070aa6204c713404987360e5c536402d94d20e6453a402180420654512402187160e4c511400380420134001810d0a9e154c0168578800701240268021000614c429b82ab066a3822024c04d0042013c1a1829b00ae294c52480150b3a166408b8111145201440244057809a013c14d8021068615442a78017002a015c0e18b83149a290408b8111143a0144519404f809a299400b80570aa2153c0e1804e809b0dd4001c0030043015c2998d1704bd000e2a7855100ae070c12d80210a6214dc2ce8553000601345c18a55066a0abc0868e510189013602b80030aa2070c00b8a5900ae000c2a9804d164e218a026c01700ae1544026842f0a9e154c019c43b14e9000e2a7855103860ae452a80031705008602b80631c6608ec2a8855303c20774010803301f2025450e8a21009a0a6c7168a190b06286a04ac057012e005c04a409780ae15442a78b83002a0e9452a8a33023a044c1a1829b147d025611d855114ca296414d8e2d07060132031c4ff00c50016230800481270bcc23085cb01920e7c082409189ee0692005c1f30015023e23083ba811b0964287408b85ce022616d82d9026204ea03ec56d0a0a38fc03e4087802e0e82041c2870ae206fc65a404583860112040caf901bd01fe01381da80fb17042c340778b1e362203ac4b7041d01ce2468cc11ab2140c2a783c71aa6055454587b30522091a02cc059196e01cc00e80170afe34d403a8431114600f44824075942200f448c4073802e15fc69a883680b3005c2bf80fb00b201cc456842b02d501ce07d80170afe34d421384310821016607d80170afe0164218816a80b3007407d80cd0ab222fc01e80588003000407e407180020202037c00119e901a6000806880db000405c4067800217ea032c0011a2900e60008638806f007421d403591e62034487402f920e00f44fd400f81e20c7a006c11d0029002e17382551ce9001604d86b708ed000603280010dc60014052876d00ca00043718005019a15640378764800b1d1400087030dc6019403383270aee156c2bd800b05ea2aac27c800d096a12e40178717058a0aec002400d80021b8c033806518ee19dc32c800f001a02cc05780b109fa1b446838d2703a20a146918119065900be03280010dc614943af400b80ca0004371855b0af600bc3b2852509be1d7c00585150f0a1cf46de81b90112023413180a9049a132c3e4402f810e092c3b6400b80161d24033808d005e197c12684cb0ed900be3be808d011629140dc8dbd012d002e3a4800b00ce0194000870316c61b8c33b8dd119ae11cc3ce400b8116023403380650aae1e3400086e30cb2003c05980b1050e197c03e8d34800300bc0dc8039013e1984033808b0002002c038877e800300bc0dc806d007200043308065014a00d434c87b103fa1e9a01ac01d0f0d00be0008065006a19340398037005e1e1c56f8798806f00e4000864d00ca0c4405280cd15ee1e4a01ac0350cc21934033808b006e0e7434c877c80e700e4036807300ea028428285b280eb01cc047808b0d5236cc1ed80390c9a01fc03a831115be1e6a01ac035019901ce039806d0072021c1f580a10422038c5dd4073811e022c3548db307b60004326806500ea1f7456f80a50f3501b61ed80391b7a02dc04f807e807300bc04140378efe2b7c3cb40358cc21934045808d0a460b3413d877e805f32dc2a980010cc2019401780910fbe0b9c34387e9035e1cc2017c0650a4a127c3b24001812a00043b78065007a32dc3c5400b8cc21a643a440018cc21a643a48001012a1742000c09300ce154c19380011d3603dc051859a8003021c32680930176154c0008037006a0f3428c83a709260db41b1840706910006043809300ca198434c86a90d82022c0478089005e14ac2968263001607dc2b08039024a144404b8365002e01cc036800104f2129459d8b2b0fb213a416a8449167a0bfc59c406d810e002c0fb85110116023c06083b116d209e45e24039810e01b4005c2630a56021c03b80d901960b8406e80391b7a002c04b40d9810e022c047808d179213cc06e85cc8197021c1d884b3012e002c10540978196019203bc2630a560194043812500ee025c1d885110016032e01d879e812f023c0468be904f22df203bc089011a2cdc13c80008017019400b80870066079c24a81b7064a072c3b284f9001500be03280930dc231e437486cb0d521984326808704fa03bc092802f0a7e0f3c2b0832503ee079c27c81cb00ee005c0db87650ab2141c2ed809680ef019c032803b0f3e2aac2ed87e8805f024c326806700ca09f40778125010e0c9c2bb83f7005e07dc01c807707620af4045808f026a2f3203bc0870c9a019413e80ef07ea02ec2a9808b011e022403b8b4d165e13a427582d516aa15145a5840316a2168c5b7803b0a1a1fa203bc08703ee00e4326806700ca09f407780bb0aa60c9c2bb80c101da0f5427580770575030604381f7056d00be049864d00ce09f407783f7010e02ec2a98327011202340608b4305c20b9c09a802f05860a642e740c1810e022c047808d07622f2427981350b9902ee2a1826104fa03bc02080c104ed025600f80938cc2021c0418093012a1e9c1f580bb095a1f3a05dc065012600ec00b80830dda) (ReplayFast.packedGroup 6 0x2d40044011801a32dc44380310aee00440bd8039805a225a01bc1cf000100c60068cb7117d005e0788014801b005c018803b00b21b8c0dc8b8f01de0034046849080630034176821a802f0034176803d007601643718017092e219c02385a100620bbc72e8323006e012401c8337000101264488159124900de00684970aee00da023c867001a00ec02c86e3092e15dc01f80010072017401b8952807f038c011403d805e003201cc459084e026a018c0590dc231e400b85b919aa29cc27c8030801b00b401e800d007238fc3bd40398076003405a803d10b1003601e8039109200f401d8017001a219c4698d9f082a00fc000400d892e00ec02c80470c9a099430c800d0eb1011e24b86e300b20022021c51f000100e601d82e71c92011c187830d0189000e29f80028063115c000402f8b92008a001c0030401008e0018c8c8037000c1bd401380063612007c0030a89002601d802d000e003c00489731272274c218801f0eb22b5a004c0130012003c2e08023003625b2011c007001e002400981fd057e008c26f8329131d008e00780070012004c49081fd131209942188053152d004e016800f0026008c178801f0b762b3451b40238026002400781fd0b82006c4754013802a156c0168acd19761bac35d86e30cc219340fd800f001215b400980231bc2035c67784130c79008e2b684050a0a03fa009c0131c7e000c1e4848b005e074c2b680230a1a0f4c2e7849501ea18440768c97024e10841ce845f110a0cfc62b402380060f24245802f0ada15040118179192637ec54383b509da13cc1228147029a0b4c0c485f48047000c1e4848b0ada117c0118e9b04ee16b40c74023800615041228023075a2a1a011c0ef08f6008a017c0030ada0f246c180c7068e09dc1844013800615b41e48de107e6035c05580f506ae388c2a28c97008606cc7024009805a003c003802f0062004c4b2891b0fd6156c2a38a110862002456b86b90dc61b8437686e50096193433086570cfa020c4d9807b000201dc10280bb009a0caa009c031005a0bd401c8263159a002455d86b90cb61b8437681110cae004a01cc8671b3e16c455d4031800e00b4007802f1322238401889890862061437586bb131226443d0807b103601840004031924225b40ce8437103500be00f800e80271ae4131855b051619f455d84d305ea28e41448c5f078208ac0b380d1038e0192007c07d005a001c2c2800f12ca00b40038585001e1fcc01680070b0a003c490802d000e16140078013157606444334013805a001c2c28939001f01f400486e10cae1b8c32680130aae00bc0fd8031001e260c14e889080630024376867d0dc2195c63c881b0e5a0c5c411870f141a317c1138070805f01f400985570b1a0024371864d0dda19f43708c79005e206c39683171066203c411870f15be0cac6088a3702ce0814128824f0782066c037402f8aae01f400486ed0cfa1b8432b86e30c9a003c448898319ba39cc0888e58801f01f400486e30c9a13440078aaf12da147c146401380fa264442182a1140d00266e88468800300244328013002a22dc0c88031005e163404881bb0c9e22ac00085c50036220a01ac3db01e201fa018c8b710a2007c00180010b8a00540c8802f115603c460e8e9b11050006000802f80fa22f2000c001002732dc45c4009805a224a000c8bb007622ec02c86ed0cfa1b8463c86e90d961b8c33080170502155c0168031000200bc479877311ce10746a0800916c6059c11580d1078200e403381f90c36004c0d1812b11e900be45d8059000232dc01e80488003000401888bb004e32dc0178035007a255c5ec883a806b011c1778034808f09bc1738e49011100d601688f31176005c2ab8034800300c445d80170aae00b4023800105ce3924137803d11e6022c1778035806a0c2a026c2ef011500060238031005a22ec00088f30a7224d2000c8bb008e127c0188557009a1dcc47389110002235a026c8bb008e127c02c86ed0cfa1b8463c86e90d961b8c33080170502155c27b8539124e25643f9841d1a8200245b184fb15de06343228167049e00e2023ccb71176016402380498dc6193401689cf135a255c30c82650019011e01682e71c922dbc1e4849509260f0a018c01f006100de01b82ed014e39741b985010a2e016a018c031196e011c005802711760164371869d0c9a1b0400b85570b1a249c44289a701a6066c21380870a5a1262023c00b135900c6023803080730bcc63682cb0a5609b4135812b0c4233dc35a803900da13f403584c2808f22ec02c86e30067193430c8675037203bc18a40319176005c0168159126900b600186068057000c74d402186ce001a006c6ed0cfa1b8c3308cd71a8213546364003810a000c2a9854f1059000e0068a270062001c010800d009e0ecc2a98551001a34ac50a8003143e2874023822b0a0628aa006c00d000615442a9802b005a00c452e8a69059e0d5c2098a3100be2be45238a3b00ae295a018c401001900b60038399001a00ac2008a748057153c2a9802b087629ba015c54f0aa6001c1c98032801b14c429a802b082e0144003802b001a0124016400d80c600ac02880030aa216742a983b306ae00c402f8af9010202640268a311476011c00682230f6a2942031c02b000e01440018a5d0736297a02bc2030139))) (q (ReplayFast.packedGroup 5 0x1f465b80090b2a00fc132800500a22704010801707d10016007803f04ca1654002801b010a356466081e5073e023c03082c708c2199c33486ad0e122b2c2204005801e004c01782bf196e01dc179800500d5006e2ae803f002600bc007801b198600cc381401b819e01c2009c00f057e01f465b800909ee165402f805910160174010801319820214240855d003600dc22f802d00aa1c1a00dc55d0b2a164c1e2846100520b5c221869b05821212009c39f0d56023a007ccb7001213dc0078079009d003e03e8cb70016014c0268885000b001401180a705da023c00983b50a26063c0404001811a0002006cc41196e003c00680c2801f007c65b81c31882003415c800f196e31040178044801f32dc6208025001a310415d8cb700fa01ec18e809717d9003665b800d08723332006c00d01de002401280f501ee0074074843d1b9a1d9c02b862d00dd00360068c3b07920fdc1b2801d004a003c00484f710ce22140dd8046801f30ec03e80250012003427b83c907ee0d9400a857509160104733801b0f8606ec2fc827f0cf2003c23f84a70d8e195430c806d032201fc196401b804a0d944b180090aea01bc02580650bf2019c0c8806319ae19dc00786c108fe128405e801b010e16d2023c16f029202f2006cc3b003a012402083c9091630ec00e8047009e01f402e8057002a10f401685b500b601540064079996e009601280310012011c04d803c804b0244015807d004a0f24289848b031e0f0c03c85a88123005405f80430062163c004804700c2024401e40478016011a04dc4f70086163c22d81bb002e076a012ce550049001622c8093000902660108008812f007c041400786f2001a04ac42d000d024e21280068003114c000408f87520002046c1390001022e1e8800080c70bcc2c6803f08b2126c29080930aba021201fc07d009632dc00484f7009200fc433800100c6165439f800480c7007c031407188be073c038408990ce221429d838e810f04dc000400980122322022c009008901560048054810b0024466408380122e0a03fc0090bb101ee00485f280ef002465e407180120382037c0090f2101b6004899880d700244eb4067801224ea032c0091259018e004895080c30024461405f8012242a02ec009122d016e00488f880b3002448e405780121de2029c009136d01460048a08809f0024476404d801226aa025c00912d1012600488d8808f002442b403d801221b201dc009113500c600488b280231374003400d8322123a004ccb7001a002403e88ca801300446e88011001200c437586bb0a3e023c0004011806210c40034009996e003400888cb0ec2) (q (ReplayFast.packedGroup 4 0x193433a800a801f009465b803905e6002e0158886801300340058007804a003400480030aba001c00f8001005622040678c5d153d0026003800d00fa22d2003c00d004e000400a807d001e00d407880030aba12040088021012a1ee4350869b0d8a1b2c63c84a5097e13040de800707d200242d34001801a007403e800f0b1a218c65b8869004216240138867012600540c8802f108a13dc70a84b1000200a2009c2e70025000e00d8025096a13e428d8019006638e400b800309dd006600c84f9096a02b4012851b182a168c03a8023005900d6140801a802f0a6c00b4033852a005a014c07d001e163406d802701121a5c33b8029065a1d7466b819310b900a600e801f005200d2018c07d001d00160398004805b00b470b402f846a001200cc019000900a60168758804b1714002401f805a224200ec02d10bd006e01682b3002f2a1400240139bfa0012007ccb710de232c00a800f118a003445a81930b1e010c116400f800a13dc11a8858801732dc45740018116117c2308000800b003401680048013099c0344005807a00240058027000a0e3c0dc8dbd010500260138009000a01e4007804c8017001400480270016003e06a80148017002c01d800f009900260048030801f01f402882f3000a009c297400986ca363404c4005801e) (ReplayFast.packedGroup 2 0x196e00140018007002a0024010800100060254078802f0026002c132867507d2194432985950d8a1a8c1f28529042e129a005c0031111002600188c6800f003445840038062001c000855d000600240128cb7002a03c400785a70e06))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20738 : (runProg 6 (evenMask 217) (s20738,get4 s20738 0) p20738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h64 h76 h78 h84 h90 h102 h104 h107 h116 h117 h118 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s20738 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1082,(R Z5772 u112 112),Z1082,Z1082⟩,⟨(R u107 Z2220 107),(R Z7591 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3388⟩,⟨⟨(R Z166 u20 20),(R (R Z5105 u20 20) u84 84),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1341,(R Z6729 u116 116),Z1341,Z1341⟩,(R u57 Z2509 57),Z3633⟩,⟨⟨(R Z515 u43 43),(R Z5252 u100 100),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1581,(R Z6881 u116 116),Z1581,Z1581⟩,(R Z2850 u56 56),Z3881⟩,⟨⟨(R u71 Z746 71),(R Z5453 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1790 u43 43),(R Z7130 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z3107,(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4826 u76 76) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1128 u118 118),(R Z5990 u28 28),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u107 Z2241 107),(R Z7693 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3447⟩,⟨⟨(R u78 Z290 78),(R (R (R (R Z5131 u20 20) u84 84) u100 100) u112 112),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1381,Z6757,Z1381,Z1381⟩,Z2581,Z3712⟩,⟨⟨Z561,(R Z5321 u90 90),Z561,Z561⟩,⟨Z1603,(R Z6899 u116 116),Z1603,Z1603⟩,(R u57 Z2940 57),(R (R Z4004 u76 76) u100 100)⟩,⟨⟨(R u1 Z823 1),(R Z5526 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1893 u38 38),(R Z7213 u116 116),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3211,Z4348⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4887 u76 76) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1167 71),Z6178,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2316,(R (R Z7757 u28 28) u116 116),Z2316,Z2316⟩,Z3531⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5173 u20 20) u84 84) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1459,(R Z6791 u116 116),Z1459,Z1459⟩,Z2635,Z3776⟩,⟨⟨(R u78 Z679 78),(R (R (R Z5356 u90 90) u100 100) u112 112),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1646,Z6964,Z1646,Z1646⟩,(R u121 Z2962 121),(R (R (R Z4127 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5596 u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),(R Z7290 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u120 Z3292 120) 126),(R (R Z4486 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1235,(R Z6534 u28 28),Z1235,Z1235⟩,⟨Z2404,(R Z7830 u116 116),Z2404,Z2404⟩,Z3591⟩,⟨⟨(R u65 Z422 65),Z5216,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1499 u125 125),(R Z6842 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2680,Z3858⟩,⟨⟨(R u7 Z707 7),(R (R Z5402 u90 90) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),Z7046,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z3033 57),(R (R Z4168 u20 20) u84 84)⟩,⟨⟨(R Z968 u84 84),(R Z5666 u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2157,(R Z7484 u116 116),Z2157,Z2157⟩,Z3337,(R Z4654 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4772 u76 76) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1101 u30 30),Z5788,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u107 Z2224 107),(R Z7596 u28 28),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3420⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5110 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1364 u28 28),(R Z6738 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u121 Z2541 121),Z3645⟩,⟨⟨Z531,(R Z5270 u112 112),Z531,Z531⟩,⟨Z1588,Z6886,Z1588,Z1588⟩,(R u120 Z2856 120),Z3886⟩,⟨⟨Z754,(R Z5488 u112 112),Z754,Z754⟩,⟨Z1820,(R Z7150 u116 116),Z1820,Z1820⟩,Z3120,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4842 u76 76) u100 100) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1137 7),(R Z6022 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2255,Z7712,Z2255,Z2255⟩,Z3491⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5137 u20 20) u84 84) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1390,(R Z6769 u28 28),Z1390,Z1390⟩,Z2586,Z3735⟩,⟨⟨(R Z620 u14 14),(R (R Z5333 u90 90) u112 112),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1614,(R Z6915 u116 116),Z1614,Z1614⟩,(R u57 Z2945 57),(R (R Z4023 u76 76) u112 112)⟩,⟨⟨(R u65 Z845 65),Z5545,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z7225 u116 116),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,(R Z3234 u64 64),Z4391⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5059 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1174 71),(R Z6226 u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2321,(R Z7774 u116 116),Z2321,Z2321⟩,Z3550⟩,⟨⟨(R u7 Z336 7),(R (R Z5181 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1470 u30 30),Z6810,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2655,Z3784⟩,⟨⟨(R u78 Z684 78),(R (R Z5362 u90 90) u100 100),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1654,Z6981,Z1654,Z1654⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4135 u20 20) u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5611,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7337,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 (R u120 Z3305 120) 126),(R Z4511 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1248 57),Z6614,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2440 107),(R Z7849 u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3596⟩,⟨⟨(R u65 Z430 65),(R Z5228 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1541 126),(R Z6847 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u117 Z2761 117),Z3862⟩,⟨⟨(R u7 Z716 7),(R Z5417 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1734 u38 38),Z7062,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u121 Z3048 121),(R (R Z4182 u20 20) u84 84)⟩,⟨⟨(R Z1046 u53 53),(R (R Z5680 u100 100) u112 112),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2162,Z7506,Z2162,Z2162⟩,Z3352,Z4691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4787 u76 76) u90 90) u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1107,(R Z5842 u112 112),Z1107,Z1107⟩,⟨(R u107 Z2232 107),Z7605,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3427⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5117 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1369,Z6744,Z1369,Z1369⟩,(R u121 Z2548 121),Z3656⟩,⟨⟨Z547,Z5287,Z547,Z547⟩,⟨Z1592,Z6890,Z1592,Z1592⟩,(R u117 Z2866 117),(R (R (R Z3978 u20 20) u76 76) u84 84)⟩,⟨⟨Z777,Z5498,Z777,Z777⟩,⟨Z1827,(R Z7161 u116 116),Z1827,Z1827⟩,(R u62 (R u57 Z3131 57) 62),(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4861 u76 76) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1145 7),Z6086,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2259,(R Z7737 u28 28),Z2259,Z2259⟩,Z3503⟩,⟨⟨(R u7 Z309 7),(R (R Z5152 u20 20) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1427,Z6781,Z1427,Z1427⟩,(R Z2611 u118 118),Z3752⟩,⟨⟨(R u78 Z628 78),(R (R Z5340 u90 90) u100 100),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1633,Z6926,Z1633,Z1633⟩,(R u121 Z2949 121),(R Z4027 u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z5570 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1957 102),(R Z7253 u28 28),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3254,Z4419⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5065 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1196,Z6334,Z1196,Z1196⟩,⟨(R (R Z2342 u110 110) u125 125),Z7799,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3568⟩,⟨⟨(R u7 Z342 7),(R (R Z5192 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1479,(R Z6816 u116 116),Z1479,Z1479⟩,(R Z2660 u116 116),Z3821⟩,⟨⟨(R u78 Z692 78),(R Z5380 u90 90),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u1 Z1663 1),(R Z6998 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 (R u121 Z2996 121) 126),(R (R (R Z4144 u20 20) u84 84) u100 100)⟩,⟨⟨(R Z940 u20 20),Z5630,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7413 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3321,Z4570⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5088 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1276 121),(R Z6645 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2458,Z3612⟩,⟨⟨Z456,Z5237,Z456,Z456⟩,⟨Z1554,Z6859,Z1554,Z1554⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z3868⟩,⟨⟨(R u7 Z723 7),(R Z5431 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1755 102),Z7079,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u121 (R u107 Z3058 107) 121),Z4199⟩,⟨⟨(R u117 Z1056 117),(R (R Z5688 u100 100) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2177,(R Z7562 u116 116),Z2177,Z2177⟩,Z3359,(R (R (R Z4751 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4801 u76 76) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1124 u118 118),Z5962,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u107 Z2237 107),(R Z7628 u116 116),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3441⟩,⟨⟨(R Z268 u14 14),(R (R Z5122 u20 20) u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1374,Z6751,Z1374,Z1374⟩,Z2572,Z3668⟩,⟨⟨Z553,(R Z5297 u112 112),Z553,Z553⟩,⟨Z1598,Z6894,Z1598,Z1598⟩,(R u120 (R u104 Z2924 104) 120),(R Z3990 u76 76)⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u112 112),Z5519,(R (R (R Z809 u72 72) u76 76) u112 112),(R (R (R Z809 u72 72) u76 76) u112 112)⟩,⟨Z1834,(R Z7192 u28 28),Z1834,Z1834⟩,(R u126 Z3200 126),Z4331⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4876 u76 76) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1158 71),Z6142,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2271 107),(R Z7748 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3519⟩,⟨⟨(R u7 Z317 7),(R (R Z5166 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6786,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2620,Z3760⟩,⟨⟨(R u78 Z635 78),(R Z5346 u90 90),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1639,Z6950,Z1639,Z1639⟩,(R u121 Z2955 121),(R Z4046 u76 76)⟩,⟨⟨Z864,(R Z5588 u100 100),Z864,Z864⟩,⟨(R u7 Z1992 7),Z7274,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3260 u125 125),(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5072 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u120 Z1212 120),(R Z6394 u116 116),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u62 Z2351 62),(R Z7815 u116 116),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3574⟩,⟨⟨(R u1 Z398 1),(R Z5206 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1495 u125 125),(R Z6837 u116 116),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2665,Z3830⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5392 u90 90),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u65 Z1692 65),(R Z7025 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z3020 57),(R (R (R Z4162 u20 20) u84 84) u112 112)⟩,⟨⟨Z961,Z5642,Z961,Z961⟩,⟨(R u121 Z2128 121),Z7461,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3325,Z4627⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z5095 u20 20) u84 84) u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1296,Z6714,Z1296,Z1296⟩,(R Z2477 u64 64),Z3616⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5245,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1566,Z6866,Z1566,Z1566⟩,Z2825,Z3876⟩,⟨⟨(R u71 Z739 71),(R Z5446 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1768,Z7104,Z1768,Z1768⟩,(R Z3092 u64 64),Z4248⟩,⟨⟨Z1070,(R Z5707 u100 100),Z1070,Z1070⟩,⟨(R Z2188 u110 110),Z7581,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3382,(R (R (R (R Z4756 u20 20) u76 76) u84 84) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1088,(R Z5773 u112 112),Z1088,Z1088⟩,⟨(R u107 Z2221 107),(R Z7593 u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3390⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z5107 u20 20) u84 84),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1358,Z6732,Z1358,Z1358⟩,(R u57 Z2521 57),Z3641⟩,⟨⟨(R Z517 u43 43),(R Z5256 u100 100),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1582,(R Z6883 u116 116),Z1582,Z1582⟩,(R u120 (R u117 Z2852 117) 120),Z3882⟩,⟨⟨(R u71 Z748 71),Z5467,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1791 u43 43),(R (R Z7135 u28 28) u116 116),(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z3116,(R Z4264 u90 90)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4832 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,Z5998,Z1129,Z1129⟩,⟨Z2242,(R (R Z7695 u28 28) u116 116),Z2242,Z2242⟩,Z3469⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R (R (R Z5132 u20 20) u84 84) u100 100),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1384,Z6758,Z1384,Z1384⟩,Z2582,Z3713⟩,⟨⟨Z564,(R (R Z5328 u90 90) u100 100),Z564,Z564⟩,⟨Z1604,Z6900,Z1604,Z1604⟩,(R u57 Z2941 57),(R Z4010 u76 76)⟩,⟨⟨(R u1 Z828 1),(R Z5530 u100 100),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z7217 u28 28),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,Z3231,Z4350⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4893 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1169 71),(R Z6194 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2318,(R Z7763 u28 28),Z2318,Z2318⟩,Z3545⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5176 u20 20) u84 84) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1461,Z6799,Z1461,Z1461⟩,Z2637,Z3778⟩,⟨⟨(R u78 Z680 78),(R (R Z5357 u90 90) u100 100),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1649,(R Z6972 u28 28),Z1649,Z1649⟩,(R u121 Z2963 121),(R (R Z4130 u20 20) u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5597 u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2083,Z7313,Z2083,Z2083⟩,(R u126 Z3294 126),(R (R Z4488 u100 100) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5078 u20 20) u84 84) u90 90),Z88,Z88⟩,⟨(R u57 Z1239 57),(R Z6554 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2423 u43 43),Z7831,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3593⟩,⟨⟨(R u65 Z424 65),(R Z5223 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1530 126),(R Z6844 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R (R Z2691 u20 20) u56 56),Z3859⟩,⟨⟨(R u7 Z710 7),(R Z5406 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1706,Z7049,Z1706,Z1706⟩,(R u121 Z3045 121),(R (R Z4170 u20 20) u84 84)⟩,⟨⟨Z969,(R Z5667 u100 100),Z969,Z969⟩,⟨Z2159,(R Z7491 u28 28),Z2159,Z2159⟩,Z3339,(R Z4667 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4774 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1103,(R Z5817 u112 112),Z1103,Z1103⟩,⟨(R u107 Z2226 107),Z7598,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3422⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5113 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1365 u28 28),Z6740,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u121 Z2542 121),Z3647⟩,⟨⟨(R u107 Z535 107),Z5275,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1589,Z6887,Z1589,Z1589⟩,(R u120 Z2858 120),(R Z3895 u76 76)⟩,⟨⟨Z758,(R Z5492 u112 112),Z758,Z758⟩,⟨Z1821,Z7155,Z1821,Z1821⟩,(R Z3121 u116 116),(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4843 u76 76) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1139 7),Z6026,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2256,(R Z7716 u116 116),Z2256,Z2256⟩,Z3498⟩,⟨⟨(R u7 Z305 7),(R (R Z5149 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1391,Z6775,Z1391,Z1391⟩,Z2596,Z3737⟩,⟨⟨(R Z621 u14 14),(R Z5334 u90 90),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6918,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u57 Z2946 57),(R (R Z4024 u76 76) u112 112)⟩,⟨⟨(R u65 Z847 65),Z5549,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u117 Z1914 117),Z7241,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R Z3235 u64 64),Z4399⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5060 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1175 71),(R Z6254 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2334,(R Z7780 u116 116),Z2334,Z2334⟩,Z3563⟩,⟨⟨(R u7 Z337 7),(R (R Z5182 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1471 u30 30),Z6811,(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2657,Z3789⟩,⟨⟨(R u78 Z686 78),(R Z5374 u90 90),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1655,(R Z6992 u28 28),Z1655,Z1655⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4138 u20 20) u84 84)⟩,⟨⟨Z917,Z5615,Z917,Z917⟩,⟨(R u121 Z2115 121),(R Z7355 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3317,Z4559⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1253 57),(R Z6621 u116 116),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u107 Z2446 107),(R Z7851 u116 116),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3609⟩,⟨⟨(R u65 Z431 65),Z5229,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z6852,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,(R u117 Z2764 117),Z3863⟩,⟨⟨(R u7 Z719 7),(R Z5419 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1736,Z7069,Z1736,Z1736⟩,(R u121 Z3055 121),(R (R Z4183 u20 20) u84 84)⟩,⟨⟨(R Z1049 u53 53),(R Z5681 u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2164,Z7515,Z2164,Z2164⟩,Z3353,Z4692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4791 u76 76) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1108,(R Z5852 u112 112),Z1108,Z1108⟩,⟨(R u107 Z2233 107),(R Z7610 u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3428⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5119 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1370,Z6745,Z1370,Z1370⟩,(R u121 (R u117 Z2550 117) 121),Z3661⟩,⟨⟨Z548,(R Z5292 u112 112),Z548,Z548⟩,⟨Z1594,(R Z6891 u28 28),Z1594,Z1594⟩,(R u120 (R u104 Z2912 104) 120),(R (R (R Z3979 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z779 u14 14),Z5508,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1828,(R Z7168 u116 116),Z1828,Z1828⟩,(R u62 Z3181 62),(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4862 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1146 7),Z6114,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2260,(R (R Z7739 u28 28) u116 116),Z2260,Z2260⟩,Z3505⟩,⟨⟨(R u7 Z310 7),(R (R Z5155 u20 20) u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6783 u28 28),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R (R Z2612 u116 116) u118 118),Z3754⟩,⟨⟨(R u78 Z629 78),(R Z5342 u90 90),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1635,Z6934,Z1635,Z1635⟩,(R u121 Z2951 121),(R Z4030 u76 76)⟩,⟨⟨(R u65 Z854 65),Z5576,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z7261,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,Z3257,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5066 u20 20) u84 84) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1203 u20 20),(R Z6342 u116 116),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7800,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3569⟩,⟨⟨Z387,(R Z5195 u90 90),Z387,Z387⟩,⟨Z1484,(R Z6829 u28 28),Z1484,Z1484⟩,(R Z2661 u116 116),Z3823⟩,⟨⟨(R u78 Z695 78),(R Z5381 u90 90),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u1 Z1666 1),(R (R Z6999 u28 28) u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4151 u20 20) u84 84)⟩,⟨⟨(R Z942 u20 20),(R Z5632 u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7449 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3322,Z4582⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5089 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1277 121),(R Z6646 u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2461,Z3613⟩,⟨⟨(R Z462 u14 14),Z5239,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1557,(R Z6861 u116 116),Z1557,Z1557⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z3873⟩,⟨⟨(R u7 Z725 7),Z5437,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u102 Z1756 102),(R Z7080 u116 116),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u121 Z3059 121),Z4221⟩,⟨⟨(R u117 Z1058 117),(R (R Z5691 u100 100) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2183 u110 110),(R Z7568 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3372,(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4807 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1125 u118 118),Z5970,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u107 Z2238 107),(R Z7630 u116 116),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3443⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z5125 u20 20) u84 84),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1375,(R Z6754 u28 28),Z1375,Z1375⟩,Z2573,Z3707⟩,⟨⟨Z555,Z5302,Z555,Z555⟩,⟨Z1600,Z6895,Z1600,Z1600⟩,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z3994 u76 76)⟩,⟨⟨Z811,(R Z5522 u100 100),Z811,Z811⟩,⟨Z1838,Z7193,Z1838,Z1838⟩,(R u126 Z3203 126),Z4339⟩⟩,⟨⟨⟨Z35,(R Z4877 u76 76),Z35,Z35⟩,⟨(R u71 Z1161 71),Z6154,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z7750 u28 28),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,Z3521⟩,⟨⟨(R u71 Z324 71),(R (R Z5170 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6787,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2623,Z3762⟩,⟨⟨Z641,(R Z5350 u90 90),Z641,Z641⟩,⟨Z1642,Z6953,Z1642,Z1642⟩,(R u121 Z2956 121),(R (R Z4122 u20 20) u84 84)⟩,⟨⟨Z882,(R Z5590 u100 100),Z882,Z882⟩,⟨(R u7 Z1993 7),Z7275,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z3261 u125 125),(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u120 Z1217 120),(R Z6410 u28 28),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u62 Z2354 62),(R Z7817 u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3575⟩,⟨⟨(R u65 Z415 65),(R Z5210 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1496 u125 125),(R Z6839 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2668,Z3833⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5396 u90 90),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u65 Z1694 65),(R Z7032 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z3022 57),(R (R (R Z4163 u20 20) u84 84) u112 112)⟩,⟨⟨(R Z964 u84 84),Z5652,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2136,(R Z7466 u116 116),Z2136,Z2136⟩,Z3326,Z4643⟩⟩,⟨⟨⟨Z163,(R (R Z5096 u20 20) u84 84),Z163,Z163⟩,⟨(R (R Z1310 u28 28) u30 30),Z6716,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R (R Z2479 u40 40) u64 64),Z3618⟩,⟨⟨Z493,(R Z5248 u100 100),Z493,Z493⟩,⟨Z1578,Z6870,Z1578,Z1578⟩,Z2842,Z3878⟩,⟨⟨(R u71 Z740 71),(R (R Z5447 u100 100) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1771,(R Z7105 u116 116),Z1771,Z1771⟩,(R (R Z3093 u28 28) u64 64),Z4252⟩,⟨⟨Z1076,Z5762,Z1076,Z1076⟩,⟨(R u107 Z2216 107),(R Z7588 u28 28),(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3384,(R (R (R Z4758 u20 20) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1089,Z5777,Z1089,Z1089⟩,⟨(R u107 Z2222 107),(R Z7594 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3413⟩,⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R Z5108 u20 20) u84 84) u112 112),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R Z1362 u28 28),Z6733,(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R u121 Z2535 121),Z3642⟩,⟨⟨(R Z518 u43 43),(R Z5257 u100 100),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1583,Z6884,Z1583,Z1583⟩,(R u120 (R u117 Z2853 117) 120),Z3883⟩,⟨⟨(R u71 Z749 71),Z5471,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u107 Z1805 107),Z7141,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R Z3118 u116 116),(R (R Z4267 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4839 u76 76) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1132 7),Z6002,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2253,Z7705,Z2253,Z2253⟩,Z3471⟩,⟨⟨(R u102 Z292 102),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1388,Z6761,Z1388,Z1388⟩,Z2584,Z3715⟩,⟨⟨(R Z572 u28 28),(R Z5330 u90 90),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1605,Z6905,Z1605,Z1605⟩,(R u57 Z2943 57),(R Z4018 u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z5531 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1897 u53 53),Z7220,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R Z3232 u64 64),Z4366⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1171 71),Z6202,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2319,(R (R Z7764 u28 28) u116 116),Z2319,Z2319⟩,Z3546⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R Z5177 u20 20) u84 84) u112 112),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨Z1464,Z6802,Z1464,Z1464⟩,Z2651,Z3780⟩,⟨⟨(R u78 Z681 78),(R (R Z5358 u90 90) u100 100),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1651,Z6976,Z1651,Z1651⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4131 u20 20) u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5609,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2089 57),Z7314,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R u120 Z3301 120) 126),(R Z4506 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1242 57),(R (R Z6562 u28 28) u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2427 u43 43),(R Z7832 u116 116),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3594⟩,⟨⟨(R u65 Z427 65),Z5225,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1535 126),(R Z6845 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u117 Z2757 117),Z3860⟩,⟨⟨(R u7 Z713 7),(R Z5407 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,Z7050,Z1712,Z1712⟩,(R u121 Z3046 121),(R (R Z4171 u20 20) u84 84)⟩,⟨⟨Z1023,(R Z5670 u100 100),Z1023,Z1023⟩,⟨Z2160,Z7494,Z2160,Z2160⟩,Z3341,Z4674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4776 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1104,(R Z5821 u112 112),Z1104,Z1104⟩,⟨(R u107 Z2228 107),Z7601,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3424⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5114 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1366 u28 28),Z6741,(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u121 (R u117 Z2544 117) 121),Z3649⟩,⟨⟨(R u107 Z538 107),Z5276,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1590,Z6888,Z1590,Z1590⟩,(R u120 Z2860 120),(R (R Z3903 u20 20) u84 84)⟩,⟨⟨Z775,(R Z5493 u112 112),Z775,Z775⟩,⟨Z1822,(R Z7156 u116 116),Z1822,Z1822⟩,(R u62 (R u57 Z3125 57) 62),(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4847 u76 76) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1141 7),Z6030,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2257,(R Z7733 u28 28),Z2257,Z2257⟩,Z3500⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5150 u20 20) u84 84) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1392,(R Z6777 u116 116),Z1392,Z1392⟩,(R (R Z2607 u116 116) u118 118),Z3739⟩,⟨⟨Z625,(R Z5338 u90 90),Z625,Z625⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6920,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u57 Z2947 57),(R Z4025 u76 76)⟩,⟨⟨(R u65 Z849 65),Z5560,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z7246 u116 116),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,Z3245,Z4415⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5061 u20 20) u84 84) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1182,Z6294,Z1182,Z1182⟩,⟨Z2336,(R Z7792 u116 116),Z2336,Z2336⟩,Z3564⟩,⟨⟨(R u7 Z339 7),(R (R Z5185 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1472 u30 30),Z6814,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2658,Z3800⟩,⟨⟨(R u78 Z689 78),(R (R Z5375 u90 90) u112 112),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1656,(R Z6995 u28 28),Z1656,Z1656⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4139 u20 20) u84 84)⟩,⟨⟨Z928,(R Z5625 u112 112),Z928,Z928⟩,⟨(R u121 Z2117 121),(R Z7356 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3318,(R Z4562 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1254 57),(R Z6622 u116 116),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2451 u103 103) u112 112),(R Z7852 u116 116),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,Z3610⟩,⟨⟨Z436,Z5233,Z436,Z436⟩,⟨(R u126 (R u78 Z1546 78) 126),Z6853,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z3864⟩,⟨⟨(R u7 Z720 7),Z5425,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u102 Z1743 102),(R Z7072 u28 28),(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R u121 (R u107 Z3056 107) 121),(R (R Z4187 u20 20) u84 84)⟩,⟨⟨(R u117 Z1053 117),(R Z5685 u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2166,(R Z7522 u28 28),Z2166,Z2166⟩,Z3355,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4793 u76 76) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1113,Z5954,Z1113,Z1113⟩,⟨(R u107 Z2235 107),Z7615,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3430⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5120 u20 20) u84 84) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1372,(R Z6746 u116 116),Z1372,Z1372⟩,(R u121 (R u117 Z2551 117) 121),Z3663⟩,⟨⟨Z550,(R Z5293 u112 112),Z550,Z550⟩,⟨Z1595,Z6892,Z1595,Z1595⟩,(R u120 Z2913 120),(R (R (R Z3980 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z780 u14 14),(R Z5509 u100 100),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1832,(R Z7170 u116 116),Z1832,Z1832⟩,(R u62 Z3191 62),Z4314⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4866 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1148 7),(R Z6130 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2261,(R Z7741 u28 28),Z2261,Z2261⟩,Z3506⟩,⟨⟨(R u7 Z315 7),(R (R Z5156 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6784,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2613,Z3756⟩,⟨⟨(R u78 Z631 78),(R Z5344 u90 90),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1637,Z6939,Z1637,Z1637⟩,(R u121 Z2952 121),(R Z4042 u76 76)⟩,⟨⟨(R u65 Z856 65),Z5580,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z7265,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,(R Z3258 u125 125),Z4430⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5068 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z6362 u28 28),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7802,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3570⟩,⟨⟨(R u1 Z389 1),(R (R Z5196 u90 90) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1487,Z6831,Z1487,Z1487⟩,(R Z2663 u116 116),Z3824⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z5390 u90 90) u112 112),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u1 Z1672 1),(R Z7000 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3018,(R (R Z4158 u20 20) u84 84)⟩,⟨⟨Z943,(R Z5633 u112 112),Z943,Z943⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7450 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3323,Z4583⟩⟩,⟨⟨⟨Z141,(R (R (R Z5090 u20 20) u84 84) u100 100),Z141,Z141⟩,⟨(R u121 Z1279 121),(R Z6694 u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2467,Z3614⟩,⟨⟨(R u78 Z473 78),(R Z5240 u112 112),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1560,Z6862,Z1560,Z1560⟩,(R (R u117 Z2771 117) u125 125),Z3874⟩,⟨⟨(R u71 Z733 71),Z5441,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1758,(R Z7097 u28 28),Z1758,Z1758⟩,(R u121 (R u107 Z3060 107) 121),Z4223⟩,⟨⟨(R u117 Z1064 117),(R (R Z5692 u100 100) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2185 u110 110),Z7571,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3373,(R (R (R Z4754 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4814 u76 76) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1126 u118 118),Z5974,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u107 Z2239 107),Z7631,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3445⟩,⟨⟨(R Z270 u38 38),(R (R (R Z5128 u20 20) u84 84) u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1376,Z6755,Z1376,Z1376⟩,Z2576,Z3708⟩,⟨⟨Z557,Z5312,Z557,Z557⟩,⟨Z1601,Z6897,Z1601,Z1601⟩,(R u57 Z2938 57),(R Z3998 u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z5524 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1844 u40 40),Z7195,(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R u126 Z3206 126),(R Z4343 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4881 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1163 71),(R Z6162 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2295,(R (R Z7752 u28 28) u116 116),Z2295,Z2295⟩,Z3522⟩,⟨⟨(R u71 Z325 71),(R (R Z5171 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6789,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2632,Z3763⟩,⟨⟨Z644,(R (R Z5353 u90 90) u100 100),Z644,Z644⟩,⟨Z1643,Z6958,Z1643,Z1643⟩,(R u121 Z2957 121),(R (R Z4123 u20 20) u84 84)⟩,⟨⟨Z884,(R (R Z5591 u100 100) u112 112),Z884,Z884⟩,⟨(R u7 Z1995 7),(R Z7276 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3263 u125 125),(R Z4482 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u120 Z1223 120),Z6518,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u62 Z2360 62),(R Z7821 u116 116),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3579⟩,⟨⟨(R u65 Z418 65),Z5212,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1497 u125 125),(R Z6840 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2669,Z3840⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z5397 u90 90) u112 112),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u65 Z1695 65),Z7040,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z3029 57),(R (R Z4166 u20 20) u84 84)⟩,⟨⟨(R Z966 u84 84),(R Z5664 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2149,Z7470,Z2149,Z2149⟩,Z3328,Z4647⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5102 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6724,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R (R Z2480 u40 40) u64 64),Z3619⟩,⟨⟨Z496,(R Z5250 u100 100),Z496,Z496⟩,⟨Z1579,(R Z6879 u116 116),Z1579,Z1579⟩,(R (R Z2848 u53 53) u56 56),Z3879⟩,⟨⟨(R u71 Z742 71),(R Z5448 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1787 u43 43),Z7112,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R (R Z3094 u28 28) u64 64),(R Z4255 u90 90)⟩,⟨⟨Z1077,Z5766,Z1077,Z1077⟩,⟨(R u107 Z2217 107),(R Z7589 u28 28),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3385,(R (R (R Z4760 u20 20) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4767 u20 20) u76 76) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1097 u30 30),Z5778,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u107 Z2223 107),(R (R Z7595 u28 28) u116 116),(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3415⟩,⟨⟨Z194,(R (R Z5109 u20 20) u84 84),Z194,Z194⟩,⟨(R Z1363 u28 28),Z6735,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u121 (R u117 Z2538 117) 121),Z3644⟩,⟨⟨(R Z519 u43 43),Z5269,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1586,Z6885,Z1586,Z1586⟩,(R u120 (R u117 Z2855 117) 120),Z3885⟩,⟨⟨(R u71 Z751 71),Z5482,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1814 u100 100) u103 103),Z7142,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R Z3119 u116 116),(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4841 u76 76) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1135 7),Z6014,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2254,(R Z7710 u116 116),Z2254,Z2254⟩,Z3472⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1389,(R Z6762 u116 116),Z1389,Z1389⟩,Z2585,Z3733⟩,⟨⟨Z599,(R Z5332 u90 90),Z599,Z599⟩,⟨Z1606,Z6910,Z1606,Z1606⟩,(R u57 Z2944 57),(R (R Z4022 u76 76) u112 112)⟩,⟨⟨(R u65 Z843 65),Z5543,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z7224,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,(R Z3233 u64 64),Z4383⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5058 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1172 71),Z6218,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2320,(R Z7765 u28 28),Z2320,Z2320⟩,Z3547⟩,⟨⟨(R u7 Z335 7),(R (R Z5178 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1469 u30 30),(R Z6808 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2652,Z3783⟩,⟨⟨(R u78 Z683 78),(R (R Z5361 u90 90) u100 100),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1652,(R Z6980 u116 116),Z1652,Z1652⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4134 u20 20) u84 84)⟩,⟨⟨(R Z915 u90 90),(R Z5610 u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u57 Z2100 57),(R Z7322 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 Z3303 126),(R Z4510 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z5081 u20 20) u84 84) u90 90) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1245 57),Z6602,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2439 107),(R Z7838 u116 116),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3595⟩,⟨⟨(R u65 Z428 65),Z5227,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R (R Z6846 u28 28) u116 116),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,(R u117 Z2758 117),Z3861⟩,⟨⟨(R u7 Z714 7),(R Z5411 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,(R Z7051 u116 116),Z1726,Z1726⟩,(R u121 (R u107 Z3047 107) 121),(R (R Z4172 u20 20) u84 84)⟩,⟨⟨Z1044,(R Z5671 u100 100),Z1044,Z1044⟩,⟨Z2161,Z7505,Z2161,Z2161⟩,Z3351,Z4687⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4778 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1105,(R Z5841 u112 112),Z1105,Z1105⟩,⟨(R u107 Z2230 107),(R Z7603 u116 116),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3425⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5115 u20 20) u84 84) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1368,Z6742,Z1368,Z1368⟩,(R u121 Z2547 121),Z3651⟩,⟨⟨(R Z540 u76 76),(R Z5285 u112 112),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1591,Z6889,Z1591,Z1591⟩,(R u117 Z2862 117),Z3955⟩,⟨⟨Z776,Z5494,Z776,Z776⟩,⟨Z1826,Z7157,Z1826,Z1826⟩,(R u62 (R u57 Z3130 57) 62),(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4848 u76 76) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1143 7),(R Z6062 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2258,(R Z7734 u28 28),Z2258,Z2258⟩,Z3501⟩,⟨⟨(R u7 Z308 7),(R (R Z5151 u20 20) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1393,Z6780,Z1393,Z1393⟩,(R (R Z2608 u116 116) u118 118),Z3741⟩,⟨⟨(R u78 Z626 78),(R Z5339 u90 90),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6922 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u57 Z2948 57),(R Z4026 u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z5566 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z7248 u28 28),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,Z3246,Z4418⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5063 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1184,(R Z6310 u28 28),Z1184,Z1184⟩,⟨Z2339,Z7797,Z2339,Z2339⟩,Z3566⟩,⟨⟨(R u7 Z340 7),(R (R Z5186 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1478,Z6815,Z1478,Z1478⟩,Z2659,Z3818⟩,⟨⟨(R u78 Z690 78),(R Z5376 u90 90),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1658,(R Z6997 u28 28),Z1658,Z1658⟩,(R u126 (R u121 Z2992 121) 126),(R (R (R Z4142 u20 20) u84 84) u100 100)⟩,⟨⟨(R Z938 u20 20),Z5626,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u121 Z2119 121),(R Z7393 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3320,Z4567⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1274 121),Z6638,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2455,Z3611⟩,⟨⟨Z440,(R Z5235 u100 100),Z440,Z440⟩,⟨Z1553,Z6856,Z1553,Z1553⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z3866⟩,⟨⟨(R u7 Z722 7),Z5429,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,Z7075,Z1746,Z1746⟩,(R u121 Z3057 121),(R Z4191 u90 90)⟩,⟨⟨Z1054,(R (R Z5687 u100 100) u112 112),Z1054,Z1054⟩,⟨Z2171,(R (R Z7529 u28 28) u116 116),Z2171,Z2171⟩,Z3357,Z4731⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4797 u76 76) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1116,Z5958,Z1116,Z1116⟩,⟨(R u107 Z2236 107),(R Z7616 u116 116),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3434⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5121 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1373,Z6749,Z1373,Z1373⟩,Z2560,Z3666⟩,⟨⟨Z551,(R Z5296 u112 112),Z551,Z551⟩,⟨Z1597,Z6893,Z1597,Z1597⟩,(R u120 (R u104 Z2914 104) 120),(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R u78 Z787 78),Z5515,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1833,(R Z7172 u116 116),Z1833,Z1833⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),Z4315⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4867 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1149 7),Z6138,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2262,(R (R Z7746 u28 28) u116 116),Z2262,Z2262⟩,Z3517⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5165 u20 20) u84 84) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6785,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,Z2619,Z3759⟩,⟨⟨(R u78 Z632 78),(R (R Z5345 u90 90) u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1638,Z6947,Z1638,Z1638⟩,(R u121 Z2953 121),(R Z4043 u76 76)⟩,⟨⟨Z859,Z5586,Z859,Z859⟩,⟨(R u7 Z1990 7),(R Z7270 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z3259 u125 125),Z4450⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5071 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1207 u20 20) u56 56),Z6386,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7813 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3572⟩,⟨⟨(R u1 Z392 1),(R Z5200 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1490,Z6835,Z1490,Z1490⟩,(R Z2664 u116 116),Z3825⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5391 u90 90),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u65 Z1689 65),Z7018,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z3019 57),(R (R Z4159 u20 20) u84 84)⟩,⟨⟨Z958,(R Z5636 u112 112),Z958,Z958⟩,⟨(R u121 Z2126 121),Z7457,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3324,(R Z4623 u112 112)⟩⟩,⟨⟨⟨Z159,(R (R Z5092 u20 20) u84 84),Z159,Z159⟩,⟨(R u121 Z1280 121),Z6713,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2475 u40 40) u64 64),Z3615⟩,⟨⟨(R u78 Z484 78),Z5241,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1563,Z6863,Z1563,Z1563⟩,(R u62 Z2790 62),Z3875⟩,⟨⟨(R u71 Z736 71),(R Z5444 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1762 u100 100),Z7100,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z3071,Z4247⟩,⟨⟨(R u117 Z1067 117),(R Z5696 u100 100),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2187 u110 110),(R Z7578 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3375,(R (R (R Z4755 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4820 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1127 u118 118),Z5986,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u107 Z2240 107),(R Z7683 u116 116),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3446⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R (R (R Z5130 u20 20) u84 84) u100 100),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1377,Z6756,Z1377,Z1377⟩,Z2579,Z3710⟩,⟨⟨Z559,(R (R Z5315 u90 90) u100 100),Z559,Z559⟩,⟨Z1602,Z6898,Z1602,Z1602⟩,(R u57 Z2939 57),(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u1 Z817 1),(R (R Z5525 u100 100) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,(R Z7200 u116 116),Z1871,Z1871⟩,(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),Z4347⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4883 u76 76) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1165 71),Z6174,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2310,(R Z7755 u28 28),Z2310,Z2310⟩,Z3528⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5172 u20 20) u84 84) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1447,Z6790,Z1447,Z1447⟩,Z2634,Z3764⟩,⟨⟨Z651,(R (R Z5355 u90 90) u100 100),Z651,Z651⟩,⟨Z1644,(R Z6961 u28 28),Z1644,Z1644⟩,(R u121 Z2961 121),(R (R (R Z4126 u20 20) u84 84) u90 90)⟩,⟨⟨(R Z887 u20 20),(R Z5592 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1996 7),(R Z7288 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3291 126),(R Z4484 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z6526 u116 116),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2401,Z7827,Z2401,Z2401⟩,Z3589⟩,⟨⟨(R u65 Z421 65),(R Z5215 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1498 u125 125),(R Z6841 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2674,Z3854⟩,⟨⟨Z705,(R (R Z5401 u90 90) u112 112),Z705,Z705⟩,⟨(R u65 Z1698 65),(R Z7043 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z3031 57),(R (R Z4167 u20 20) u84 84)⟩,⟨⟨(R Z967 u84 84),(R (R Z5665 u100 100) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2151,(R Z7472 u116 116),Z2151,Z2151⟩,Z3333,(R Z4651 u112 112)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z5103 u20 20) u84 84) u100 100),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6727,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2507,Z3620⟩,⟨⟨Z514,(R (R Z5251 u100 100) u112 112),Z514,Z514⟩,⟨Z1580,Z6880,Z1580,Z1580⟩,(R (R Z2849 u53 53) u56 56),Z3880⟩,⟨⟨(R u71 Z745 71),(R Z5452 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1788,(R Z7126 u116 116),Z1788,Z1788⟩,(R (R Z3097 u28 28) u64 64),(R Z4259 u90 90)⟩,⟨⟨Z1080,(R Z5768 u112 112),Z1080,Z1080⟩,⟨(R u107 Z2219 107),(R Z7590 u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3386,(R (R (R (R Z4761 u20 20) u76 76) u84 84) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20738 ok20738)
