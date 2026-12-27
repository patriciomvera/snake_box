import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s33559 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391797) (lf 57349) (lf 57349)) (node (lf 55528894275619) (lf 1053936877918584872) (lf 55528894275619) (lf 55528894275619)) (node (lf 13893181639) (lf 128657491050586) (lf 13893181639) (lf 13893181639)) (node (lf 15772442787) (lf 8191264186018032074788) (lf 15772442787) (lf 15772442787))) (node (node (lf 9887797121270329483274) (lf 3277151) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11068532859376786243596) (lf 8412535047308448284716) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121509793849485) (lf 134702523695130) (lf 121509793849485) (lf 121509793849485)) (lf 61030076833839)) (node (node (lf 29138736029715) (lf 981868287690473483) (lf 29138736029715) (lf 29138736029715)) (node (lf 34638307581975) (lf 15033172020) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564352151) (lf 6051252709085342334988) (lf 14564352151) (lf 14564352151)) (lf 8523800679)) (node (node (lf 87971266199692) (lf 17046683659) (lf 87971266199692) (lf 87971266199692)) (node (lf 140200551833775) (lf 8486421113790339317824) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101305037) (lf 828753600967917590) (lf 15101305037) (lf 15101305037)) (lf 3449251))) (node (node (node (lf 1204363) (lf 3375425) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 1026920777309929512) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 139653681234026) (lf 14027399367) (lf 14027399367)) (node (lf 61029808136231) (lf 1071957877524906022) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385055) (lf 3408231) (lf 385055) (lf 385055)) (node (lf 4228243499) (lf 8486421102795223040044) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 1103490771363348516) (lf 6375989319) (lf 6375989319)) (lf 131407411994799)) (node (node (lf 12282175639) (lf 1116987274916986924) (lf 12282175639) (lf 12282175639)) (node (lf 135802505322647) (lf 1053967664244621364) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568620961942) (lf 7453250294686092181516) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 206716307144792)) (node (node (lf 10805829787) (lf 819738698689347608) (lf 10805829787) (lf 10805829787)) (node (lf 1153027620231119024) (lf 9371972915721065496640) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101321375) (lf 7010501426313609642016) (lf 15101321375) (lf 15101321375)) (lf 3490065))) (node (node (node (lf 1220741) (lf 3342663) (lf 1220741) (lf 1220741)) (node (lf 1333091880732508196) (lf 1053954470104891432) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 120410416455883) (lf 8634112177562782056544) (lf 120410416455883) (lf 120410416455883)) (node (lf 2040039) (lf 936856486981271620) (lf 2040039) (lf 2040039))) (node (node (lf 2214731789) (lf 3359091) (lf 2214731789) (lf 2214731789)) (node (lf 35737416622125) (lf 8634085127377715462188) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750395977) (lf 134704134553680) (lf 53331750395977) (lf 53331750395977)) (lf 958563)) (node (node (lf 12416393367) (lf 900825483422728199) (lf 12416393367) (lf 12416393367)) (node (lf 136352328261784) (lf 8633977046484216512566) (lf 136352328261784) (lf 136352328261784)) (node (lf 136904298930329) (lf 7969903243938975268876) (lf 136904298930329) (lf 136904298930329)) (lf 14093884496544902529086)) (node (node (lf 10625756967207516225552) (lf 7527091320773662916632) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161633475) (lf 8412697192288196706376) (lf 14161633475) (lf 14161633475)) (node (lf 53332555800609) (lf 7674701306558673305632) (lf 53332555800609) (lf 53332555800609)) (lf 3326235))) (node (node (node (lf 13422952580) (lf 3293521) (lf 13422952580) (lf 13422952580)) (node (lf 11745452195) (lf 1117018059967332392) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921869) (lf 1103464382010146836) (lf 44535388921869) (lf 44535388921869)) (lf 131407411962027)) (node (node (lf 14027202705) (lf 3416479) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 1026926274868150324) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 6493920523659648335884) (lf 123709085556881) (lf 123709085556881)) (lf 2023651)) (node (node (lf 10404368998033136959498) (lf 1144026463994478603) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 96114251527134608588390430) (lf 8412697182392592056374) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 121510733373595) (lf 882806691967041556) (lf 121510733373595) (lf 121510733373595)) (lf 17249067201)) (node (node (lf 2617548835) (lf 119856968712216) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 9371927886321861476428) (lf 125907840311429) (lf 125907840311429)) (node (lf 9445746397716005191840) (lf 936849888569327652) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3457321)))) (node (node (node (node (lf 286727) (lf 3522869) (lf 286727) (lf 286727)) (node (lf 55528088969221) (lf 105557411659816) (lf 55528088969221) (lf 55528088969221)) (node (lf 1035941177416278210) (lf 126458870415456) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 13134604257418382426148) (lf 8781587017975575740452) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 13758505101) (lf 3408225) (lf 13758505101) (lf 13758505101)) (node (lf 97318390243469) (lf 8265006130714777223212) (lf 97318390243469) (lf 97318390243469)) (node (lf 936861435992506508) (lf 1103478676466827296) (lf 936861435992506508) (lf 936861435992506508)) (lf 13503584176538449985582)) (node (node (lf 10268876947) (lf 109955994943499) (lf 10268876947) (lf 10268876947)) (node (lf 11437512780695877238806) (lf 16643981364) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16577667271) (lf 6272631652368769122316) (lf 16577667271) (lf 16577667271)) (lf 2040055)) (node (node (lf 120957017686156) (lf 1117012562409111563) (lf 120957017686156) (lf 120957017686156)) (node (lf 35738356162593) (lf 125357211287616) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690034767) (lf 936849887629803542) (lf 53332690034767) (lf 53332690034767)) (lf 3383707))) (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (node (lf 56628540137507) (lf 981890277923356712) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027399365) (lf 9371954915616207143002) (lf 14027399365) (lf 14027399365)) (node (lf 15504007367) (lf 999900283755282474) (lf 15504007367) (lf 15504007367))) (node (node (lf 1187979) (lf 3539303) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 119858310889516) (lf 7449600047) (lf 7449600047)) (node (lf 14027448519) (lf 101166210785318) (lf 14027448519) (lf 14027448519)) (lf 9372022478413690945710)) (node (node (lf 1253401) (lf 119856096297012) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 1144042956669141044) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287234073) (lf 828759097855049740) (lf 53332287234073) (lf 53332287234073)) (lf 1007723)) (node (node (lf 10671579287) (lf 1026904284635398168) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 8412634141893413404744) (lf 1597507) (lf 1597507)) (node (lf 17114587355) (lf 7674584212968361459744) (lf 17114587355) (lf 17114587355)) (lf 3277077))) (node (node (node (lf 11074117765) (lf 3490121) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 15033172008) (lf 1400875) (lf 1400875)) (node (lf 129207314784459) (lf 9372063005305799114848) (lf 129207314784459) (lf 129207314784459)) (node (lf 1876169) (lf 936857586492899398) (lf 1876169) (lf 1876169))) (node (node (lf 5436088337) (lf 3252619) (lf 5436088337) (lf 5436088337)) (node (lf 91880723694654925561987088) (lf 9150611975841031946284) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12396644407632502292496) (lf 1103500668712976446) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 974931)) (node (node (lf 119307817394325) (lf 1008911876090232843) (lf 119307817394325) (lf 119307817394325)) (node (lf 12013887643) (lf 8412634131997808754742) (lf 12013887643) (lf 12013887643)) (node (lf 52233044189259) (lf 6051252713483388846100) (lf 52233044189259) (lf 52233044189259)) (lf 140204310388959)) (node (node (lf 15100813471) (lf 105563317338136) (lf 15100813471) (lf 15100813471)) (node (lf 42336097181763) (lf 8634103157169387765832) (lf 42336097181763) (lf 42336097181763)) (node (lf 12986944728738600452128) (lf 7231871364596804927524) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3277089))) (node (node (node (lf 106507) (lf 3178841) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 864785690750517292) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 134702523645972) (lf 59928551710733) (lf 59928551710733)) (lf 130857656139946)) (node (node (lf 5570207763) (lf 3539325) (lf 5570207763) (lf 5570207763)) (node (lf 3691405331) (lf 13422362676) (lf 3691405331) (lf 3691405331)) (node (lf 15101206673) (lf 7305577262904345001996) (lf 15101206673) (lf 15101206673)) (lf 1859763)) (node (node (lf 14698111123) (lf 15033524320) (lf 14698111123) (lf 14698111123)) (node (lf 12953575583) (lf 8486529194683838267446) (lf 12953575583) (lf 12953575583)) (node (lf 999920078253867210) (lf 7453367392674450538516) (lf 999920078253867210) (lf 999920078253867210)) (lf 2105569)) (node (node (lf 11208532131) (lf 128653061865496) (lf 11208532131) (lf 11208532131)) (node (lf 1026930679425286276) (lf 9371954907919625748556) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859683) (lf 7453340379872779288612) (lf 1859683) (lf 1859683)) (lf 3309867)))) (node (node (node (node (lf 286739) (lf 3473719) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 126450682724392) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852103) (lf 126459138850916) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369789637) (lf 7231916401692590342182) (lf 15369789637) (lf 15369789637))) (node (node (lf 112711552835717) (lf 3539297) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119165653132) (lf 109962706092076) (lf 95119165653132) (lf 95119165653132)) (node (lf 1695823) (lf 1103500666699710496) (lf 1695823) (lf 1695823)) (lf 16040943823)) (node (node (lf 84022336846697872777953286) (lf 125351036780551) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107957911) (lf 1053962166686400564) (lf 101717107957911) (lf 101717107957911)) (node (lf 14161600663) (lf 7305649320498383061004) (lf 14161600663) (lf 14161600663)) (lf 17114783927)) (node (node (lf 4228128799) (lf 1117015862219309152) (lf 4228128799) (lf 4228128799)) (node (lf 175926222913568) (lf 139650862661696) (lf 175926222913568) (lf 175926222913568)) (node (lf 12913288357932668928030) (lf 828753601236353050) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3260685))) (node (node (node (lf 1409392645) (lf 3227973) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 1116998268757737512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564335817) (lf 9371972930014716657754) (lf 14564335817) (lf 14564335817)) (node (lf 16040911015) (lf 999900284157935664) (lf 16040911015) (lf 16040911015))) (node (node (lf 1302667) (lf 3457387) (lf 1302667) (lf 1302667)) (node (lf 16040468655) (lf 128654404042796) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 134702523826218) (lf 14966972619) (lf 14966972619)) (lf 17248936145)) (node (node (lf 48930482233365) (lf 139646432870411) (lf 48930482233365) (lf 48930482233365)) (node (lf 136902151184567) (lf 8043645207327418089526) (lf 136902151184567) (lf 136902151184567)) (node (lf 1549304248486395928) (lf 909828289194442764) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 1711434936395595868)) (node (node (lf 14966579351) (lf 7527046284777389129752) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 119860189937736) (lf 5033746499) (lf 5033746499)) (node (lf 17114587295) (lf 828753601639006240) (lf 17114587295) (lf 17114587295)) (lf 3277079))) (node (node (node (lf 13221798021) (lf 3342667) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 16643981352) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314768067) (lf 9372063010803357253738) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030211084363) (lf 972891881070067792) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 10805715085) (lf 3449251) (lf 10805715085) (lf 10805715085)) (node (lf 106114751783085) (lf 864791188308672564) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085573325) (lf 1103503968455868496) (lf 123709085573325) (lf 123709085573325)) (lf 811091)) (node (node (lf 12416458905) (lf 13422362635) (lf 12416458905) (lf 12416458905)) (node (lf 11946770586) (lf 119858981978166) (lf 11946770586) (lf 11946770586)) (node (lf 50033349713947) (lf 7231862348601457147924) (lf 50033349713947) (lf 50033349713947)) (lf 1153061708850118878)) (node (node (lf 12953329809) (lf 8265042148516679974936) (lf 12953329809) (lf 12953329809)) (node (lf 11953940561512800755778) (lf 125358016593996) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 123710025179345) (lf 8781397866791225835556) (lf 123710025179345) (lf 123710025179345)) (lf 3162407))) (node (node (node (lf 1155211) (lf 3342681) (lf 1155211) (lf 1155211)) (node (lf 26941055082509) (lf 1008900880973856812) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344237589254090412032012) (lf 1103512760522489876) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7315742821)) (node (node (lf 10403094675) (lf 3441023) (lf 10403094675) (lf 10403094675)) (node (lf 1466531) (lf 13690830900) (lf 1466531) (lf 1466531)) (node (lf 6107586579) (lf 8191020978444014092300) (lf 6107586579) (lf 6107586579)) (lf 958565)) (node (node (lf 10805797013) (lf 15435874315) (lf 10805797013) (lf 10805797013)) (node (lf 140200686117047) (lf 9371999931821271629878) (lf 140200686117047) (lf 140200686117047)) (node (lf 999919527894007962) (lf 7969930269934786052116) (lf 999919527894007962) (lf 999919527894007962)) (lf 3187075)) (node (node (lf 11476983971) (lf 94561490010152) (lf 11476983971) (lf 11476983971)) (node (lf 56629748359235) (lf 9371972922318135263308) (lf 56629748359235) (lf 56629748359235)) (node (lf 7181492323) (lf 7305793448880598712356) (lf 7181492323) (lf 7181492323)) (lf 3440941)))) (node (node (node (node (lf 1138821) (lf 3277119) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 864791188308672552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1477229061658452036) (lf 128658296356966) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 1099004218327990436) (lf 909828290939273254) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 139271) (lf 3457381) (lf 139271) (lf 139271)) (node (lf 3288719399) (lf 112161729380396) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 1103478676735262756) (lf 7449747535) (lf 7449747535)) (lf 17114718415)) (node (node (lf 100615582834835) (lf 11543085067) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107859607) (lf 1053965465221333044) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568621060294) (lf 8781388846397831544844) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 2039929)) (node (node (lf 6375596059) (lf 1144039658134208523) (lf 6375596059) (lf 6375596059)) (node (lf 141300197744801) (lf 8634058116775067467840) (lf 141300197744801) (lf 141300197744801)) (node (lf 140202833862875) (lf 909828290133966874) (lf 140202833862875) (lf 140202833862875)) (lf 3244303))) (node (node (node (lf 4630683653) (lf 3211591) (lf 4630683653) (lf 4630683653)) (node (lf 126456052375714) (lf 1026930672914726952) (lf 126456052375714) (lf 126456052375714)) (node (lf 58829979623499) (lf 9372063002007264231514) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870067985174806694) (lf 972881985465417790) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695903) (lf 3285391) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 8486484153190006341676) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 134702926594110) (lf 16040845519) (lf 16040845519)) (lf 2105521)) (node (node (lf 10268893333) (lf 981884780365135883) (lf 10268893333) (lf 10268893333)) (node (lf 136352328261814) (lf 7527172402059630149686) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711885001) (lf 7453340366678639755276) (lf 16711885001) (lf 16711885001)) (lf 17181868252)) (node (node (lf 53330676293663) (lf 819738698689445912) (lf 53330676293663) (lf 53330676293663)) (node (lf 15235326147) (lf 128656283091016) (lf 15235326147) (lf 15235326147)) (node (lf 53332690051105) (lf 882806692772347936) (lf 53332690051105) (lf 53332690051105)) (lf 3162395))) (node (node (node (lf 13490135173) (lf 3178833) (lf 13490135173) (lf 13490135173)) (node (lf 129204361732267) (lf 1035947767908483112) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058123378647646346) (lf 1103472078054785036) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 109412288176133265261412394) (lf 8191291221909447508030) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1450129) (lf 3187075) (lf 1450129) (lf 1450129)) (node (lf 12953460909) (lf 1144014369366392884) (lf 12953460909) (lf 12953460909)) (node (lf 123709085556937) (lf 5903624713299868942348) (lf 123709085556937) (lf 123709085556937)) (lf 2023669)) (node (node (lf 7969822190145161576596) (lf 13690830859) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823350956079) (lf 128655075131446) (lf 69823350956079) (lf 69823350956079)) (node (lf 104576584816600607743361050) (lf 828753600833699860) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1148553160883421374)) (node (node (lf 123708011454617) (lf 9150485864056349065240) (lf 123708011454617) (lf 123708011454617)) (node (lf 112713432342723) (lf 139651667968076) (lf 112713432342723) (lf 112713432342723)) (node (lf 123709890961569) (lf 7674638258362913259556) (lf 123709890961569) (lf 123709890961569)) (lf 3309863))) (node (node (node (lf 1155085) (lf 3473755) (lf 1155085) (lf 1155085)) (node (lf 11068262641749675245580) (lf 1144008871808237612) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510062301387) (lf 1103496267982045206) (lf 121510062301387) (lf 121510062301387)) (lf 7315693613)) (node (node (lf 12013723795) (lf 864774695634010119) (lf 12013723795) (lf 12013723795)) (node (lf 1387172460461703188) (lf 1053954470104891444) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1728659) (lf 7453160222693544607756) (lf 1728659) (lf 1728659)) (lf 2023543)) (node (node (lf 14832328853) (lf 15704612970) (lf 14832328853) (lf 14832328853)) (node (lf 12819292319) (lf 112163071557696) (lf 12819292319) (lf 12819292319)) (node (lf 6510321741) (lf 7231862349700968775702) (lf 6510321741) (lf 6510321741)) (lf 3260675)) (node (node (lf 15235113123) (lf 918828887084204072) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106405347334) (lf 9371999943915899535436) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15772475619) (lf 7453376408669798318116) (lf 15772475619) (lf 15772475619)) (lf 3211569))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 1116987273641295912) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503794375) (lf 136354072559706) (lf 15503794375) (lf 15503794375)) (node (lf 8634112179769926238370) (lf 8781559996377811468324) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 9887797121270128132100) (lf 3318163) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 97318390292645) (lf 7527136367765052981292) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 1103492969715548186) (lf 114912724033677) (lf 114912724033677)) (lf 69826438291535)) (node (node (lf 10182836929063844724740) (lf 1053925882802143243) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11437260579116744491030) (lf 15301640244) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14967054535) (lf 6272613637970259607564) (lf 14967054535) (lf 14967054535)) (lf 8523800631)) (node (node (lf 120957017735316) (lf 1008926169741606923) (lf 120957017735316) (lf 120957017735316)) (node (lf 140200551833759) (lf 9150503900445091135552) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843421) (lf 7231871356900223533078) (lf 1843421) (lf 1843421)) (lf 3457285))) (node (node (node (lf 1335435) (lf 3408193) (lf 1335435) (lf 1335435)) (node (lf 30239321546787) (lf 1053942375476805672) (lf 30239321546787) (lf 30239321546787)) (node (lf 14564270279) (lf 139654620758136) (lf 14564270279) (lf 14564270279)) (node (lf 13208400242012121219110) (lf 828759099868315690) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 647199) (lf 3424615) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 8633995055385167888428) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 1103496268921569316) (lf 7449731143) (lf 7449731143)) (lf 140203773485263)) (node (node (lf 12282159251) (lf 105562444922932) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 1117018059967332404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568218308758) (lf 7674611223571009454092) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 16711884985)) (node (node (lf 10805829783) (lf 900803493189976088) (lf 10805829783) (lf 10805829783)) (node (lf 1153027620231119008) (lf 112163608428616) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 140202833862863) (lf 7231862355198526914592) (lf 140202833862863) (lf 140202833862863)) (lf 3178773))) (node (node (node (lf 1351813) (lf 3408201) (lf 1351813) (lf 1351813)) (node (lf 162730472685604) (lf 1117004865827602472) (lf 162730472685604) (lf 162730472685604)) (node (lf 129206509478091) (lf 9150621011627589025888) (lf 129206509478091) (lf 129206509478091)) (node (lf 1892553) (lf 972885284000301124) (lf 1892553) (lf 1892553))) (node (node (lf 3288473613) (lf 3391859) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605737) (lf 9150593961442522431532) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396644407632502292552) (lf 134704671424600) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 958547)) (node (node (lf 14563877015) (lf 12885426187) (lf 14563877015) (lf 14563877015)) (node (lf 12819259563) (lf 112162400469046) (lf 12819259563) (lf 12819259563)) (node (lf 1117015867454455960) (lf 8191264172823892541452) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 14093884496544902398014)) (node (node (lf 87046201075363972919787536) (lf 100065759117336) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15235375299) (lf 8486484168583169130568) (lf 15235375299) (lf 15235375299)) (node (lf 53332287299617) (lf 8191291205416773091360) (lf 53332287299617) (lf 53332287299617)) (lf 3178785))) (node (node (node (lf 13423018116) (lf 3342673) (lf 13423018116) (lf 13423018116)) (node (lf 15772016811) (lf 1144039658134208552) (lf 15772016811) (lf 15772016811)) (node (lf 59928551710789) (lf 1103469879568367636) (lf 59928551710789) (lf 59928551710789)) (lf 131407411765419)) (node (node (lf 1204243) (lf 3441021) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 1035933474257109044) (lf 3691421747) (lf 3691421747)) (node (lf 14027432081) (lf 828743704692031500) (lf 14027432081) (lf 14027432081)) (lf 2023635)) (node (node (lf 1302683) (lf 14630469643) (lf 1302683) (lf 1302683)) (node (lf 11732696719070564040734) (lf 9150566945342316298294) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 122610245066955) (lf 891813891221798932) (lf 122610245066955) (lf 122610245066955)) (lf 2105593)) (node (node (lf 2885984291) (lf 123155503644696) (lf 2885984291) (lf 2885984291)) (node (lf 1026932878649893058) (lf 8412724216084984234060) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9445746397716005126304) (lf 972878685588357156) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3522857)))) (node (node (node (node (lf 155659) (lf 3359031) (lf 155659) (lf 155659)) (node (lf 29140078338053) (lf 426024) (lf 29140078338053) (lf 29140078338053)) (node (lf 1646665) (lf 128657893703776) (lf 1646665) (lf 1646665)) (node (lf 13134604253569890156580) (lf 8781650068370359042084) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 112711552868493) (lf 3440993) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768634470564) (lf 8412580083304722071596) (lf 96768634470564) (lf 96768634470564)) (node (lf 990906280989769868) (lf 134702523744288) (lf 990906280989769868) (lf 990906280989769868)) (lf 13503584176538181550126)) (node (node (lf 10268876933) (lf 327691) (lf 10268876933) (lf 10268876933)) (node (lf 11437512784544503480342) (lf 17046683700) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14564253847) (lf 828752500785184780) (lf 14564253847) (lf 14564253847)) (lf 16712130743)) (node (node (lf 1302559) (lf 1144034160575987723) (lf 1302559) (lf 1302559)) (node (lf 175926223028272) (lf 126456722931776) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825498701915) (lf 7674701301061115166742) (lf 69825498701915) (lf 69825498701915)) (lf 3178765))) (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 1008911876090232872) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270277) (lf 8486529214475047567450) (lf 14564270277) (lf 14564270277)) (node (lf 15504007335) (lf 855785096081817648) (lf 15504007335) (lf 15504007335))) (node (node (lf 1302673) (lf 3359083) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 123156845821996) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 134702523793446) (lf 14966989007) (lf 14966989007)) (lf 2105583)) (node (node (lf 18143619768341) (lf 125353654517812) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651826838) (lf 1144050653250650164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769369) (lf 7453277316283856453644) (lf 66526963769369) (lf 66526963769369)) (lf 1007707)) (node (node (lf 12819095707) (lf 774702702281457688) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 8486421118188385828936) (lf 4765294659) (lf 4765294659)) (node (lf 14967070879) (lf 7969732118148251156512) (lf 14967070879) (lf 14967070879)) (lf 3162391))) (node (node (node (lf 13221601413) (lf 3162443) (lf 13221601413) (lf 13221601413)) (node (lf 25841543503907) (lf 15301640232) (lf 25841543503907) (lf 25841543503907)) (node (lf 120410416439491) (lf 9371981942711529554020) (lf 120410416439491) (lf 120410416439491)) (node (lf 2040009) (lf 936859785516154954) (lf 2040009) (lf 2040009))) (node (node (lf 5436219409) (lf 3375481) (lf 5436219409) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 9371972904725949218860) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396644407632502259728) (lf 1103500669115629636) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 974899)) (node (node (lf 12416393365) (lf 1026926277485690944) (lf 12416393365) (lf 12416393365)) (node (lf 12752142506) (lf 8633995060882726027318) (lf 12752142506) (lf 12752142506)) (node (lf 51133398278219) (lf 7674566191972782178324) (lf 51133398278219) (lf 51133398278219)) (lf 140204310388927)) (node (node (lf 10805780625) (lf 7527172385566955733016) (lf 10805780625) (lf 10805780625)) (node (lf 55530505183301) (lf 9371999941716876279880) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944727638820388896) (lf 7453232293481722200100) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3326241))) (node (node (node (lf 221195) (lf 3211609) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 918828887084269612) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 1103489670777962516) (lf 44535388872717) (lf 44535388872717)) (lf 130857655943338)) (node (node (lf 1812127763) (lf 3359103) (lf 1812127763) (lf 1812127763)) (node (lf 1499315) (lf 981894675969933364) (lf 1499315) (lf 1499315)) (node (lf 8265082710607389065360) (lf 7453151215494289850380) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1728691)) (node (node (lf 1794203) (lf 15301640199) (lf 1794203) (lf 1794203)) (node (lf 17114341567) (lf 8634103147273783115830) (lf 17114341567) (lf 17114341567)) (node (lf 999920078253867162) (lf 7674728321559367811092) (lf 999920078253867162) (lf 999920078253867162)) (lf 2105537)) (node (node (lf 11476967587) (lf 136349643374616) (lf 11476967587) (lf 11476967587)) (node (lf 1026932878448541828) (lf 8486529206778466173004) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6913040483) (lf 7674701308757696561188) (lf 6913040483) (lf 6913040483)) (lf 3326251)))) (node (node (node (node (lf 548883) (lf 3522871) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 128649974415400) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852101) (lf 128658162139236) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369789605) (lf 855785095410728998) (lf 15369789605) (lf 15369789605))) (node (node (lf 13758734477) (lf 3375461) (lf 13758734477) (lf 13758734477)) (node (lf 96768634421388) (lf 8043681230626878980140) (lf 96768634421388) (lf 96768634421388)) (node (lf 5436465227) (lf 1103503965234642976) (lf 5436465227) (lf 5436465227)) (lf 16040943791)) (node (node (lf 10256524826167014998022) (lf 136347495235595) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015777091751) (lf 1117012562409111604) (lf 105015777091751) (lf 105015777091751)) (node (lf 14966907031) (lf 7674584201973245181964) (lf 14966907031) (lf 14966907031)) (lf 2023655)) (node (node (lf 6375612447) (lf 1053967664244621323) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389105) (lf 8265123235300205346880) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913288357382577569822) (lf 7453250302382673575962) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3326221))) (node (node (node (lf 2483134469) (lf 3260741) (lf 2483134469) (lf 2483134469)) (node (lf 127005875364007) (lf 918844280247222312) (lf 127005875364007) (lf 127005875364007)) (node (lf 1712329) (lf 9150621008329054142554) (lf 1712329) (lf 1712329)) (node (lf 16577781959) (lf 882809992917844030) (lf 16577781959) (lf 16577781959))) (node (node (lf 1433739) (lf 3211631) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 136350985551916) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 1103500667370799146) (lf 16040714443) (lf 16040714443)) (lf 17248936113)) (node (node (lf 1261056276323049494) (lf 900819985864507399) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 136901614297241) (lf 8265006136212335362102) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101272265) (lf 936849886958714892) (lf 15101272265) (lf 15101272265)) (lf 2105589)) (node (node (lf 14966841503) (lf 94568200896536) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 123158724870216) (lf 13356277955) (lf 13356277955)) (node (lf 9371954918371161129118) (lf 7231871362397781671968) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3326231))) (node (node (node (lf 188423) (lf 3375437) (lf 188423) (lf 188423)) (node (lf 10994736874783114616842) (lf 17046683688) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8043708269824413548682) (lf 1103463281961631756) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076604459) (lf 999913478834339920) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456909) (lf 3473785) (lf 11879456909) (lf 11879456909)) (node (lf 11879702701) (lf 12214255668) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 1103503968992739416) (lf 14027448525) (lf 14027448525)) (lf 811059)) (node (node (lf 14563942553) (lf 13422911560) (lf 14563942553) (lf 14563942553)) (node (lf 104465551409306) (lf 123157516910646) (lf 104465551409306) (lf 104465551409306)) (node (lf 104576584825608357357961290) (lf 7305649324896429572116) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1153061708850118846)) (node (node (lf 15100813457) (lf 8412616101106624823320) (lf 15100813457) (lf 15100813457)) (node (lf 11953832472922519257092) (lf 126457528238156) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 141302345490641) (lf 828755800930730020) (lf 141302345490641) (lf 141302345490641)) (lf 3211559))) (node (node (node (lf 1269899) (lf 3359067) (lf 1269899) (lf 1269899)) (node (lf 59926672416805) (lf 1026915279751774252) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947084) (lf 1103469879702585366) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7315742797)) (node (node (lf 12013707411) (lf 3473791) (lf 12013707411) (lf 12013707411)) (node (lf 1466515) (lf 981896874993221684) (lf 1466515) (lf 1466515)) (node (lf 1522266157645053970) (lf 8781316788803793485836) (lf 1522266157645053970) (lf 1522266157645053970)) (lf 958517)) (node (node (lf 10805797005) (lf 15436177510) (lf 10805797005) (lf 10805797005)) (node (lf 140200686117039) (lf 9372062982216054931510) (lf 140200686117039) (lf 140200686117039)) (node (lf 1810525) (lf 8191291198819703324692) (lf 1810525) (lf 1810525)) (lf 3195139)) (node (node (lf 12013854883) (lf 819749693805658152) (lf 12013854883) (lf 12013854883)) (node (lf 56630151028807) (lf 8634112166567665778764) (lf 56630151028807) (lf 56630151028807)) (node (lf 15772459235) (lf 7674728330355460833316) (lf 15772459235) (lf 15772459235)) (lf 3457325)))) (node (node (node (node (lf 1204357) (lf 3309887) (lf 1204357) (lf 1204357)) (node (lf 125355399856260) (lf 12214255656) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490512069) (lf 136354877866086) (lf 13490512069) (lf 13490512069)) (node (lf 1892455) (lf 936849888703545382) (lf 1892455) (lf 1892455))) (node (node (lf 647185) (lf 3506533) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 8043699245025388494892) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 134702523777060) (lf 5302214727) (lf 5302214727)) (lf 17114718383)) (node (node (lf 10268893331) (lf 11543863340) (lf 10268893331) (lf 10268893331)) (node (lf 135802102669463) (lf 1117015860944044084) (lf 135802102669463) (lf 135802102669463)) (node (lf 999917878626533526) (lf 828753600296828940) (lf 999917878626533526) (lf 999917878626533526)) (lf 1693419988264583256)) (node (node (lf 4228112407) (lf 1144042956669141003) (lf 4228112407) (lf 4228112407)) (node (lf 106115288670369) (lf 9150593972437638709312) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025195679) (lf 7453340374375221149722) (lf 123710025195679) (lf 123710025195679)) (lf 3260687))) (node (node (node (lf 4630814725) (lf 3227975) (lf 4630814725) (lf 4630814725)) (node (lf 126456052433063) (lf 13690830888) (lf 126456052433063) (lf 126456052433063)) (node (lf 99739700883462732043010058) (lf 8634103170363527299168) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1892581) (lf 999903583229689918) (lf 1892581) (lf 1892581))) (node (node (lf 1695919) (lf 3309935) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 8634058105779951190060) (lf 16040452263) (lf 16040452263)) (node (lf 8781650092566125297862) (lf 134703329247300) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1712305)) (node (node (lf 101715094462613) (lf 1026920777309929483) (lf 101715094462613) (lf 101715094462613)) (node (lf 1116998273120780440) (lf 109963377180726) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14564270233) (lf 7453367388276404027404) (lf 14564270233) (lf 14564270233)) (lf 2089087)) (node (node (lf 53330676293657) (lf 10200973336) (lf 53330676293657) (lf 53330676293657)) (node (lf 13624729795) (lf 136352864600136) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018385) (lf 909828290536620064) (lf 53332690018385) (lf 53332690018385)) (lf 3195163))) (node (node (node (lf 13490135185) (lf 3211601) (lf 13490135185) (lf 13490135185)) (node (lf 11611234467) (lf 1117012562409111592) (lf 11611234467) (lf 11611234467)) (node (lf 8634058124478159274122) (lf 134702523580428) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 109412288167125515646877738) (lf 7674755369545411149892) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1712273) (lf 3219847) (lf 1712273) (lf 1712273)) (node (lf 11879686289) (lf 918839882200645684) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 6051198665889813790732) (lf 14027432137) (lf 14027432137)) (lf 2007267)) (node (node (lf 1269787) (lf 13691347020) (lf 1269787) (lf 1269787)) (node (lf 69823350956063) (lf 136351656640566) (lf 69823350956063) (lf 69823350956063)) (node (lf 104576584825607806998102042) (lf 7231871355800711905300) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 17249067257)) (node (node (lf 123708011454609) (lf 9371846792941266337816) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907840311491) (lf 8412697194487219961932) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709890896033) (lf 855785095276511268) (lf 123709890896033) (lf 123709890896033)) (lf 3326247))) (node (node (node (lf 9887652990688889487364) (lf 3490139) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11068532859376786292772) (lf 7527091331768779194412) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912724082829) (lf 1103500666028621846) (lf 114912724082829) (lf 114912724082829)) (lf 7315497005)) (node (node (lf 14161207443) (lf 900803497686532120) (lf 14161207443) (lf 14161207443)) (node (lf 11363716796102272647188) (lf 1117004865827602484) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14698569923) (lf 6272586616372495335436) (lf 14698569923) (lf 14698569923)) (lf 8523817079)) (node (node (lf 14832328845) (lf 16643981319) (lf 14832328845) (lf 14832328845)) (node (lf 17114325175) (lf 8043699256020504772672) (lf 17114325175) (lf 17114325175)) (node (lf 15101305051) (lf 7305649325995941199894) (lf 15101305051) (lf 15101305051)) (lf 3293443)) (node (node (lf 8338730055520019054755) (lf 11543085096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736546106338197510) (lf 123159932829786) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504007363) (lf 7674737337554715590692) (lf 15504007363) (lf 15504007363)) (lf 3244337))))) (node (node (node (node (node (lf 548869) (lf 3473717) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 1144008871808172072) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893165251) (lf 139652607492186) (lf 13893165251) (lf 13893165251)) (node (lf 1876069) (lf 7969930278730879074340) (lf 1876069) (lf 1876069))) (node (node (lf 112709673787525) (lf 3342687) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390292621) (lf 105564659515436) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301325) (lf 1103472079396962336) (lf 121510062301325) (lf 121510062301325)) (lf 69826438291503)) (node (node (lf 1243006692703223812) (lf 94560953106443) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11437512784544503578662) (lf 15435874356) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577716441) (lf 7453205258689818394636) (lf 16577716441) (lf 16577716441)) (lf 7986798647)) (node (node (lf 120957017735308) (lf 1026940571136852058) (lf 120957017735308) (lf 120957017735308)) (node (lf 9371810785588483047582) (lf 119859653066816) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1810637) (lf 882806692101259286) (lf 1810637) (lf 1810637)) (lf 3514795))) (node (node (node (lf 1597579) (lf 3440961) (lf 1597579) (lf 1597579)) (node (lf 30239724216359) (lf 1116992771199516712) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270279) (lf 8412724223781565628506) (lf 14564270279) (lf 14564270279)) (node (lf 13208400238163494748198) (lf 909828291207708714) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 647215) (lf 3457383) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 9150503889449974857772) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 1103500666968145956) (lf 7449862223) (lf 7449862223)) (lf 140203773485231)) (node (node (lf 12282224791) (lf 425995) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925158) (lf 1144039658134208564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 7969759128750899150860) (lf 1777753) (lf 1777753)) (lf 9445854497302812229816)) (node (node (lf 12819112095) (lf 10200875032) (lf 12819112095) (lf 12819112095)) (node (lf 1153027620231053472) (lf 8043699260418551283784) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 140202833862815) (lf 7305649331493499338784) (lf 140202833862815) (lf 140202833862815)) (lf 3195157))) (node (node (node (lf 1613957) (lf 3424585) (lf 1613957) (lf 1613957)) (node (lf 162730942472230) (lf 1144026463994478632) (lf 162730942472230) (lf 162730942472230)) (node (lf 120410282221763) (lf 9150639026026098540640) (lf 120410282221763) (lf 120410282221763)) (node (lf 16711999689) (lf 999906881764573252) (lf 16711999689) (lf 16711999689))) (node (node (lf 5435957261) (lf 3424627) (lf 5435957261) (lf 5435957261)) (node (lf 35737416605713) (lf 9371954890327439704108) (lf 35737416605713) (lf 35737416605713)) (node (lf 101553310987325458780586000) (lf 134705074077790) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1007735)) (node (node (lf 10805780629) (lf 12886040640) (lf 10805780629) (lf 10805780629)) (node (lf 12819259547) (lf 8043699250522946633782) (lf 12819259547) (lf 12819259547)) (node (lf 1794139) (lf 8781559983183671934988) (lf 1794139) (lf 1794139)) (lf 14093884496544365527102)) (node (node (lf 10805829785) (lf 8412535036313332006936) (lf 10805829785) (lf 10805829785)) (node (lf 8338874188302428700867) (lf 8634058121173113978952) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12986944728738600517712) (lf 828753601907441700) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211553))) (node (node (node (lf 13423018128) (lf 3277139) (lf 13423018128) (lf 13423018128)) (node (lf 15771984035) (lf 1144050653250650152) (lf 15771984035) (lf 15771984035)) (node (lf 42336231399437) (lf 1103472078591655956) (lf 42336231399437) (lf 42336231399437)) (lf 129207851638955)) (node (node (lf 1543675923) (lf 3473789) (lf 1543675923) (lf 1543675923)) (node (lf 3557187603) (lf 1116998268757737524) (lf 3557187603) (lf 3557187603)) (node (lf 15101206729) (lf 7010429357724455305228) (lf 15101206729) (lf 15101206729)) (lf 2023603)) (node (node (lf 14698143899) (lf 15033171975) (lf 14698143899) (lf 14698143899)) (node (lf 12953575607) (lf 8634085132875273601078) (lf 12953575607) (lf 12953575607)) (node (lf 122610245001371) (lf 936849887495585812) (lf 122610245001371) (lf 122610245001371)) (lf 17249018081)) (node (node (lf 3422855203) (lf 125354526933016) (lf 3422855203) (lf 3422855203)) (node (lf 918844288368394372) (lf 8634085144969901506636) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9445746397715736690848) (lf 1071957877390688292) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3162411)))) (node (node (node (node (lf 286731) (lf 3408183) (lf 286731) (lf 286731)) (node (lf 55528894341157) (lf 119852807651368) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453701) (lf 136354475212896) (lf 44535120453701) (lf 44535120453701)) (node (lf 107598678076771388835266596) (lf 828755801064947750) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11610988677) (lf 3490145) (lf 11610988677) (lf 11610988677)) (node (lf 792728653582860428) (lf 9371810775139363586092) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990904631520952460) (lf 1103489671583268896) (lf 990904631520952460) (lf 990904631520952460)) (lf 16040943847)) (node (node (lf 83572884127876) (lf 119852807553035) (lf 83572884127876) (lf 83572884127876)) (node (lf 93696104730988573316399126) (lf 1026940568519524404) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14967005383) (lf 7010501415318493364236) (lf 14967005383) (lf 14967005383)) (lf 17114783975)) (node (node (lf 2214846491) (lf 1053965465221333003) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028256) (lf 128655746220096) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690034719) (lf 8191291199919214952470) (lf 53332690034719) (lf 53332690034719)) (lf 3195149))) (node (node (node (lf 873787397950750852) (lf 3178821) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 88859811084653856798556166) (lf 1026926274868150312) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270277) (lf 8634103167064992415834) (lf 14564270277) (lf 14564270277)) (node (lf 16577847527) (lf 936849889374634032) (lf 16577847527) (lf 16577847527))) (node (node (lf 1433745) (lf 3391851) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 125355869110316) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 101166210834470) (lf 16040730831) (lf 16040730831)) (lf 1958097)) (node (node (lf 48929945346069) (lf 136347495333899) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653868811560468630) (lf 7527136373262611120182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426767385) (lf 855785093665898508) (lf 66526426767385) (lf 66526426767385)) (lf 1007725)) (node (node (lf 14966579355) (lf 6715389545532692463640) (lf 14966579355) (lf 14966579355)) (node (lf 5033730115) (lf 8633995070778330677320) (lf 5033730115) (lf 5033730115)) (node (lf 140202699612367) (lf 8191093047033168429088) (lf 140202699612367) (lf 140202699612367)) (lf 3211543))) (node (node (node (lf 11074183301) (lf 3195211) (lf 11074183301) (lf 11074183301)) (node (lf 58826892337187) (lf 15435874344) (lf 58826892337187) (lf 58826892337187)) (node (lf 129206509461699) (lf 9150639028225121796196) (lf 129206509461699) (lf 129206509461699)) (node (lf 136354878750920) (lf 972888582535184458) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 10035389090458612408332) (lf 3408249) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 11215908654132681342992) (lf 9150638997438796218412) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396644407632368042000) (lf 1103500669249847366) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1007715)) (node (node (lf 14563877013) (lf 918844280247222279) (lf 14563877013) (lf 14563877013)) (node (lf 12752142490) (lf 9150503894947532996662) (lf 12752142490) (lf 12752142490)) (node (lf 51133398212635) (lf 6125057704176870785044) (lf 51133398212635) (lf 51133398212635)) (lf 140204310257855)) (node (node (lf 12953329817) (lf 109961363914776) (lf 12953329817) (lf 12953329817)) (node (lf 42336097181701) (lf 119860458373196) (lf 42336097181701) (lf 42336097181701)) (node (lf 123710025212113) (lf 7674593222366639472676) (lf 123710025212113) (lf 123710025212113)) (lf 3178789))) (node (node (node (lf 352267) (lf 3227993) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 11543150636) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551661581) (lf 1103496267847827476) (lf 59928551661581) (lf 59928551661581)) (lf 129207784521898)) (node (node (lf 5570224147) (lf 3383707) (lf 5570224147) (lf 5570224147)) (node (lf 12282388643) (lf 1026930672914726964) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 7674512144379207122956) (lf 1728595) (lf 1728595)) (lf 1108019663920054450)) (node (node (lf 14698143899) (lf 15301640203) (lf 14698143899) (lf 14698143899)) (node (lf 106115691372719) (lf 9371972910223507357750) (lf 106115691372719) (lf 106115691372719)) (node (lf 999920078253801626) (lf 7674737328758622568468) (lf 999920078253801626) (lf 999920078253801626)) (lf 17248821441)) (node (node (lf 12013838499) (lf 139648178307096) (lf 12013838499) (lf 12013838499)) (node (lf 1026932878649892996) (lf 8634103159368411021388) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7181475939) (lf 8191210142822503530532) (lf 7181475939) (lf 7181475939)) (lf 3375405)))) (node (node (node (node (lf 548899) (lf 3162431) (lf 548899) (lf 548899)) (node (lf 94569074278532) (lf 136347495333928) (lf 94569074278532) (lf 94569074278532)) (node (lf 1477229061188665412) (lf 136354743648356) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 125909316706469) (lf 882806693175001126) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7527046280383705464964) (lf 3391845) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 8412616112101741101100) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 1103473179177041956) (lf 5436465223) (lf 5436465223)) (lf 17114718439)) (node (node (lf 10256632915856673923078) (lf 136348770959400) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105015777091735) (lf 1144034160575987764) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577716375) (lf 7969732107153134878732) (lf 16577716375) (lf 16577716375)) (lf 16577781943)) (node (node (lf 2080595991) (lf 1117018059967332363) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389089) (lf 8412697187890150195264) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321435) (lf 7453277323980437848090) (lf 15101321435) (lf 15101321435)) (lf 3162383))) (node (node (node (lf 4630618117) (lf 3342661) (lf 4630618117) (lf 4630618117)) (node (lf 100067236438178) (lf 13422362664) (lf 100067236438178) (lf 100067236438178)) (node (lf 1777865) (lf 9150639022727563657306) (lf 1777865) (lf 1777865)) (node (lf 15503777959) (lf 891817192172601406) (lf 15503777959) (lf 15503777959))) (node (node (lf 1695883) (lf 3244399) (lf 1695883) (lf 1695883)) (node (lf 12819226795) (lf 139649520484396) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 134702523875376) (lf 14966972615) (lf 14966972615)) (lf 16040730801)) (node (node (lf 1261056276323049492) (lf 12214255627) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 136902151184537) (lf 8412580088802280210486) (lf 136902151184537) (lf 136902151184537)) (node (lf 16711950553) (lf 972878683977744396) (lf 16711950553) (lf 16711950553)) (lf 2105565)) (node (node (lf 8191210140627843104918) (lf 8412490000317058220056) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624713411) (lf 125357748158536) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 828755800662294560) (lf 1843297) (lf 1843297)) (lf 3490073))) (node (node (node (lf 319495) (lf 3457357) (lf 319495) (lf 319495)) (node (lf 10994736874783047434250) (lf 1008926169741606952) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8634004080183119200394) (lf 1103466580496564236) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 109412288176133265261609034) (lf 1071971072872398928) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 14026940557) (lf 3506553) (lf 14026940557) (lf 14026940557)) (node (lf 12953460911) (lf 1026920777309929524) (lf 12953460911) (lf 12953460911)) (node (lf 14027448521) (lf 5534689831825006821388) (lf 14027448521) (lf 14027448521)) (lf 679987)) (node (node (lf 119309428072601) (lf 981894679258415176) (lf 119309428072601) (lf 119309428072601)) (node (lf 1564735) (lf 125356540198966) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357961242) (lf 7453223277486374420500) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1153061708849987774)) (node (node (lf 15101075617) (lf 8486403077401597247512) (lf 15101075617) (lf 15101075617)) (node (lf 97926681079912863791333380) (lf 128656551526476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025113761) (lf 828759099465662500) (lf 123710025113761) (lf 123710025113761)) (lf 3227943))) (node (node (node (lf 1400971) (lf 3391835) (lf 1400971) (lf 1400971)) (node (lf 59926672416781) (lf 1053936877918650412) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939107644646129676) (lf 1103472078725873686) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7315742765)) (node (node (lf 14161191059) (lf 3506559) (lf 14161191059) (lf 14161191059)) (node (lf 29140480991253) (lf 1026932871938015284) (lf 29140480991253) (lf 29140480991253)) (node (lf 1794259) (lf 6272568601973985820684) (lf 1794259) (lf 1794259)) (lf 2040053)) (node (node (lf 14832378011) (lf 15704342535) (lf 14832378011) (lf 14832378011)) (node (lf 140200686117023) (lf 109964048269376) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321755) (lf 8781587009179482718228) (lf 6510321755) (lf 6510321755)) (lf 3227907)) (node (node (lf 15235080355) (lf 864785690750451752) (lf 15235080355) (lf 15235080355)) (node (lf 12027628456416746422278) (lf 9371981929517390020684) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15369789635) (lf 7969876235535350530084) (lf 15369789635) (lf 15369789635)) (lf 3522861)))) (node (node (node (node (lf 1335429) (lf 3326271) (lf 1335429) (lf 1335429)) (node (lf 1026915284114751620) (lf 981884780365135912) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512069) (lf 139653412798566) (lf 13490512069) (lf 13490512069)) (node (lf 61029808365607) (lf 972878685722574886) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 253963) (lf 3539301) (lf 253963) (lf 253963)) (node (lf 7449485359) (lf 8265060173910305767468) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 1103486373316771876) (lf 6375989323) (lf 6375989323)) (lf 140203773485287)) (node (node (lf 100615985504407) (lf 981879282806915083) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642841239) (lf 1144037459110920244) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108007568621060246) (lf 7453232280287582666764) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 206716307161204)) (node (node (lf 6375596055) (lf 774702701744554008) (lf 6375596055) (lf 6375596055)) (node (lf 141300197630113) (lf 8486529200181396406336) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101321423) (lf 8191291202118238208026) (lf 15101321423) (lf 15101321423)) (lf 3293455))) (node (node (node (lf 9592613182896179609605) (lf 3260743) (lf 9592613182896179609605) (lf 9592613182896179609605)) (node (lf 1035927981531652258) (lf 981896874993221672) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99740291179273090748661770) (lf 9150612004428334268512) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16711999717) (lf 891820490707484740) (lf 16711999717) (lf 16711999717))) (node (node (lf 927837191354318986) (lf 3342703) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 16040583343) (lf 9371927868729675431980) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 134703463465030) (lf 1712209) (lf 1712209)) (lf 17248690353)) (node (node (lf 10805780631) (lf 1116992772475125814) (lf 10805780631) (lf 10805780631)) (node (lf 136351858475160) (lf 8043681236124437119030) (lf 136351858475160) (lf 136351858475160)) (node (lf 16711884953) (lf 7674737324360576057356) (lf 16711884953) (lf 16711884953)) (lf 69826438225983)) (node (node (lf 10625612834976808763408) (lf 1026904284635496472) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 14161600707) (lf 139651399532616) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018337) (lf 936849888300892192) (lf 53332690018337) (lf 53332690018337)) (lf 3244315))) (node (node (node (lf 10201727108) (lf 3244369) (lf 10201727108) (lf 10201727108)) (node (lf 129204227498147) (lf 1053965465221333032) (lf 129204227498147) (lf 129204227498147)) (node (lf 1679437) (lf 1103496267310956556) (lf 1679437) (lf 1679437)) (node (lf 109412288176132714901618730) (lf 8191291228506517274698) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 11879587985) (lf 3375485) (lf 11879587985) (lf 11879587985)) (node (lf 12953460881) (lf 12885426228) (lf 12953460881) (lf 12953460881)) (node (lf 114912724066449) (lf 6124985642184786214924) (lf 114912724066449) (lf 114912724066449)) (lf 2007251)) (node (node (lf 1270031589404983306) (lf 1008918473160097803) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 11732417495893667069982) (lf 139650191573046) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610379350219) (lf 7674593213570546450452) (lf 122610379350219) (lf 122610379350219)) (lf 2105599)) (node (node (lf 8265006124671624741008) (lf 112160387203096) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 125907840344261) (lf 8634058123372137234508) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445746397716005191888) (lf 882806693040783396) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3408169))) (node (node (node (lf 9887797105876965343236) (lf 3162463) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11068532859376786292748) (lf 100067101294636) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 121509793849541) (lf 1103472078994309146) (lf 121509793849541) (lf 121509793849541)) (lf 1957999)) (node (node (lf 7748434236364146507923) (lf 918817891967762443) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387172460461588500) (lf 1144026463994478644) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14698569875) (lf 828747003226963980) (lf 14698569875) (lf 14698569875)) (lf 8121147495)) (node (node (lf 14832377997) (lf 16643981323) (lf 14832377997) (lf 14832377997)) (node (lf 17114325167) (lf 8265060184905422045248) (lf 17114325167) (lf 17114325167)) (node (lf 14832853197) (lf 7674584207470803320854) (lf 14832853197) (lf 14832853197)) (lf 3318163)) (node (node (lf 1351717) (lf 981879282806915112) (lf 1351717) (lf 1351717)) (node (lf 113812943986883) (lf 125358956118106) (lf 113812943986883) (lf 113812943986883)) (node (lf 15504007331) (lf 7969885242734605287460) (lf 15504007331) (lf 15504007331)) (lf 3309873))))) (node (node (node (node (node (lf 155655) (lf 3506485) (lf 155655) (lf 155655)) (node (lf 55528894308389) (lf 100059182432296) (lf 55528894308389) (lf 55528894308389)) (node (lf 15503843527) (lf 125359358771296) (lf 15503843527) (lf 15503843527)) (node (lf 13134604257418382426180) (lf 8191291207615796346916) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 11611021453) (lf 3375457) (lf 11611021453) (lf 11611021453)) (node (lf 95119232770189) (lf 8043645201829859950636) (lf 95119232770189) (lf 95119232770189)) (node (lf 990906280989769924) (lf 1103473178908606496) (lf 990906280989769924) (lf 990906280989769924)) (lf 13503516619794991923246)) (node (node (lf 1243022086067363858) (lf 9328558120) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 11437512784544503578646) (lf 15704342580) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967054487) (lf 6125057699778824273932) (lf 14967054487) (lf 14967054487)) (lf 17114800375)) (node (node (lf 120956615032972) (lf 1053962168901124186) (lf 120956615032972) (lf 120956615032972)) (node (lf 1581121) (lf 123158187999296) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 891813891356016662) (lf 1826911) (lf 1826911)) (lf 3547567))) (node (node (node (lf 1335443) (lf 3506497) (lf 1335443) (lf 1335443)) (node (lf 56628540153895) (lf 12885426216) (lf 56628540153895) (lf 56628540153895)) (node (lf 1646791) (lf 9150593986731289870426) (lf 1646791) (lf 1646791)) (node (lf 16040911075) (lf 936849888971980842) (lf 16040911075) (lf 16040911075))) (node (node (lf 81605370723245044590002182) (lf 3506535) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 9371864818334892130348) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 1103512761596231716) (lf 14027448523) (lf 14027448523)) (lf 140203773452495)) (node (node (lf 819742003801809042) (lf 119852807651339) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 9076653869361651925142) (lf 1144040757645852724) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769417) (lf 8191120057635816423436) (lf 66526963769417) (lf 66526963769417)) (lf 1040507)) (node (node (lf 14966595743) (lf 981868287690604568) (lf 14966595743) (lf 14966595743)) (node (lf 1153027619828400288) (lf 8265060189303468556360) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 14967070927) (lf 7453223284083444187168) (lf 14967070927) (lf 14967070927)) (lf 3227925))) (node (node (node (lf 10000375941) (lf 3457353) (lf 10000375941) (lf 10000375941)) (node (lf 162730942472228) (lf 14630469672) (lf 162730942472228) (lf 162730942472228)) (node (lf 129206375243971) (lf 9371999954911015813216) (lf 129206375243971) (lf 129206375243971)) (node (lf 2040037) (lf 1071964475802632260) (lf 2040037) (lf 2040037))) (node (node (lf 3288604689) (lf 3539315) (lf 3288604689) (lf 3288604689)) (node (lf 35737416572945) (lf 8634103141776224976940) (lf 35737416572945) (lf 35737416572945)) (node (lf 12396576851988690042896) (lf 134706147819630) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 974947)) (node (node (lf 101715631349909) (lf 981890277923356683) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819194011) (lf 8265060179407863906358) (lf 12819194011) (lf 12819194011)) (node (lf 52233044189267) (lf 7674521155976508391444) (lf 52233044189267) (lf 52233044189267)) (lf 141304358887615)) (node (node (lf 12953329823) (lf 7379562404179991855128) (lf 12953329823) (lf 12953329823)) (node (lf 1613893) (lf 9150566955237920948296) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517664) (lf 7010510435711887654948) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3244321))) (node (node (node (lf 1138699) (lf 3342675) (lf 1138699) (lf 1138699)) (node (lf 8633859947400709554314) (lf 819749693805723692) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51132458688525) (lf 1103473178103300116) (lf 51132458688525) (lf 51132458688525)) (lf 130857656139978)) (node (node (lf 1812111379) (lf 3506557) (lf 1812111379) (lf 1812111379)) (node (lf 3691405347) (lf 918844280247222324) (lf 3691405347) (lf 3691405347)) (node (lf 14027399313) (lf 7231790286609372577804) (lf 14027399313) (lf 14027399313)) (lf 1859795)) (node (node (lf 1269907) (lf 15033171979) (lf 1269907) (lf 1269907)) (node (lf 12953575599) (lf 9150593966940080570422) (lf 12953575599) (lf 12953575599)) (node (lf 120410684874907) (lf 7674701299961603538964) (lf 120410684874907) (lf 120410684874907)) (lf 17249018049)) (node (node (lf 2886000675) (lf 126454038577176) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 9150593979034708475980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746396616225063072) (lf 7305766427282834440228) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3195179)))) (node (node (node (node (lf 548875) (lf 3424567) (lf 548875) (lf 548875)) (node (lf 88255274378863047984037892) (lf 123151745187880) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964805) (lf 139653010145376) (lf 48933166964805) (lf 48933166964805)) (node (lf 13134604257418382180388) (lf 828759099599880230) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 13758472325) (lf 3514795) (lf 13758472325) (lf 13758472325)) (node (lf 96768634470540) (lf 7527172396562072010796) (lf 96768634470540) (lf 96768634470540)) (node (lf 990906280989720716) (lf 1103496268653133856) (lf 990906280989720716) (lf 990906280989720716)) (lf 17114718443)) (node (node (lf 1237015) (lf 119856096297000) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 1035947767908483124) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967005335) (lf 7231862344203410636812) (lf 14967005335) (lf 14967005335)) (lf 2089207)) (node (node (lf 2214846487) (lf 1053965467436007520) (lf 2214846487) (lf 2214846487)) (node (lf 1441187619047604256) (lf 136352327729216) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12913153249393756454942) (lf 7453205266386399789082) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3244301))) (node (node (node (lf 1089541) (lf 3195205) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952419553286) (lf 1035933474257109032) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1646789) (lf 9150612001129799385178) (lf 1646789) (lf 1646789)) (node (lf 16040911047) (lf 972878686393663536) (lf 16040911047) (lf 16040911047))) (node (node (lf 1695889) (lf 3441003) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 126455380754476) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 1103500667102363686) (lf 13893198023) (lf 13893198023)) (lf 1958065)) (node (node (lf 48930482233367) (lf 136348770959412) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115288719513) (lf 105565330604086) (lf 106115288719513) (lf 106115288719513)) (node (lf 1549291054346862616) (lf 882806691430170636) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 893021)) (node (node (lf 12819095703) (lf 7379472332187444281368) (lf 12819095703) (lf 12819095703)) (node (lf 5570601027) (lf 9371864833728054919240) (lf 5570601027) (lf 5570601027)) (node (lf 17114587343) (lf 8781388857392947822624) (lf 17114587343) (lf 17114587343)) (lf 3227927))) (node (node (node (lf 13221666949) (lf 3244363) (lf 13221666949) (lf 13221666949)) (node (lf 10994466657705893576714) (lf 15704342568) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 129207314800843) (lf 9371999957110039068772) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 1071967774337515594) (lf 1925227) (lf 1925227))) (node (node (lf 1187981) (lf 3424633) (lf 1187981) (lf 1187981)) (node (lf 11215908654132681310224) (lf 9371999926323713490988) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 114912858317001) (lf 1103500669920936016) (lf 114912858317001) (lf 114912858317001)) (lf 1007667)) (node (node (lf 119309428007061) (lf 13422362631) (lf 119309428007061) (lf 119309428007061)) (node (lf 12752076954) (lf 9371864823832450269238) (lf 12752076954) (lf 12752076954)) (node (lf 52232909840411) (lf 7010501419716539875348) (lf 52232909840411) (lf 52232909840411)) (lf 140203773386943)) (node (node (lf 15100813465) (lf 8043681219631762702360) (lf 15100813465) (lf 15100813465)) (node (lf 55530236715013) (lf 123158993305676) (lf 55530236715013) (lf 55530236715013)) (node (lf 123710025212065) (lf 8191102056431446442020) (lf 123710025212065) (lf 123710025212065)) (lf 3227941))) (node (node (node (lf 614411) (lf 3277145) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 981879282806980652) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 1103500665894404116) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1071985919098699946)) (node (node (lf 10134659219) (lf 3408255) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 1053952271081603124) (lf 12282388627) (lf 12282388627)) (node (lf 6107586627) (lf 7969660049559096819724) (lf 6107586627) (lf 6107586627)) (lf 991349)) (node (node (lf 14698111123) (lf 15301959780) (lf 14698111123) (lf 14698111123)) (node (lf 106115691372703) (lf 9371981917422762115126) (lf 106115691372703) (lf 106115691372703)) (node (lf 990912328639266970) (lf 7674755343157132083220) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162371)) (node (node (lf 15235063971) (lf 8412697165899917639704) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 9150611993433217990732) (lf 1630279) (lf 1630279)) (node (lf 6778806339) (lf 8781505953182282924068) (lf 6778806339) (lf 6778806339)) (lf 3391789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211583) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642914) (lf 139646432870440) (lf 125355869642914) (lf 125355869642914)) (node (lf 1477229061658452038) (lf 139653278580836) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 15369543845) (lf 891813892429758502) (lf 15369543845) (lf 15369543845))) (node (node (lf 139275) (lf 3424613) (lf 139275) (lf 139275)) (node (lf 3288719403) (lf 8633977040986658373676) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 1103475378200330276) (lf 6376005711) (lf 6376005711)) (lf 16040911055)) (node (node (lf 10256632915856606773254) (lf 139646432772107) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802505339063) (lf 1035951066443415604) (lf 135802505339063) (lf 135802505339063)) (node (lf 16577519767) (lf 8191093036038052151308) (lf 16577519767) (lf 16577519767)) (lf 2023607)) (node (node (lf 4228112411) (lf 1117018061242564708) (lf 4228112411) (lf 4228112411)) (node (lf 106115691323553) (lf 8486484164185122619456) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025195727) (lf 882806692369694746) (lf 123710025195727) (lf 123710025195727)) (lf 3211535))) (node (node (node (lf 2483200005) (lf 3162439) (lf 2483200005) (lf 2483200005)) (node (lf 126455515504802) (lf 1008916274136809512) (lf 126455515504802) (lf 126455515504802)) (node (lf 1663051) (lf 9371999951612480929882) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 936853188446388286) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433759) (lf 3260783) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 8412697176895033917484) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 1103500667773452336) (lf 16040714439) (lf 16040714439)) (lf 2105553)) (node (node (lf 88520954929301) (lf 12214951990) (lf 88520954929301) (lf 88520954929301)) (node (lf 105565532897432) (lf 8486367065097252634678) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101272217) (lf 1071957875780075532) (lf 15101272217) (lf 15101272217)) (lf 2007261)) (node (node (lf 1318945) (lf 9371720692151699734552) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 126457259802696) (lf 14161584323) (lf 14161584323)) (node (lf 53332690051161) (lf 828759099197227040) (lf 53332690051161) (lf 53332690051161)) (lf 3522841))) (node (node (node (lf 581639) (lf 3490125) (lf 581639) (lf 581639)) (node (lf 11745468587) (lf 1026940568519524392) (lf 11745468587) (lf 11745468587)) (node (lf 8634058124478226456714) (lf 1103469879031496716) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 109412288176133265261609002) (lf 7969930293024530235454) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1319057) (lf 3539321) (lf 1319057) (lf 1319057)) (node (lf 106114751766673) (lf 1116992771199516724) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206735) (lf 5682263784414951669772) (lf 15101206735) (lf 15101206735)) (lf 111830139851395718072385586)) (node (node (lf 14564139161) (lf 1008916274136809479) (lf 14564139161) (lf 14564139161)) (node (lf 69823350956087) (lf 126456051843126) (lf 69823350956087) (lf 69823350956087)) (node (lf 104576584825608357357895706) (lf 7674584206371291693076) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1153061708313116862)) (node (node (lf 106113677861009) (lf 8633977029991542095896) (lf 106113677861009) (lf 106113677861009)) (node (lf 11953940561512599404548) (lf 136353133035596) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 141302345490593) (lf 7231916400593078714404) (lf 141302345490593) (lf 141302345490593)) (lf 3260711))) (node (node (node (lf 1663115) (lf 3440987) (lf 1663115) (lf 1663115)) (node (lf 59926403915789) (lf 1116987273641361452) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082885) (lf 134702523662358) (lf 114912724082885) (lf 114912724082885)) (lf 7315693645)) (node (node (lf 10403111059) (lf 3539327) (lf 10403111059) (lf 10403111059)) (node (lf 1387172460461703204) (lf 1035940071326974004) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1728707) (lf 828744804203675660) (lf 1728707) (lf 1728707)) (lf 2007269)) (node (node (lf 10403094669) (lf 15704342539) (lf 10403094669) (lf 10403094669)) (node (lf 12819292335) (lf 8043681241621995257920) (lf 12819292335) (lf 12819292335)) (node (lf 6241869901) (lf 828752501456273430) (lf 6241869901) (lf 6241869901)) (lf 3252619)) (node (node (lf 12013887651) (lf 900814488306286632) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 9150639015030982262860) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789603) (lf 8191237164420267802660) (lf 15369789603) (lf 15369789603)) (lf 3178801)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 125355869642884) (lf 1008906378532012072) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027399367) (lf 136355146301546) (lf 14027399367) (lf 14027399367)) (node (lf 65428391780423) (lf 999900283486847014) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 385035) (lf 3359079) (lf 385035) (lf 385035)) (node (lf 3154468903) (lf 8412634126500250615852) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 1103489671851704356) (lf 7449731147) (lf 7449731147)) (lf 131407411994831)) (node (node (lf 10671562903) (lf 1116987273641295883) (lf 10671562903) (lf 10671562903)) (node (lf 105015642742935) (lf 1035953265466703924) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108004269683425430) (lf 828755799320117260) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 1693419988264583256)) (node (node (lf 6375858207) (lf 83566373699608) (lf 6375858207) (lf 6375858207)) (node (lf 869299194036617376) (lf 8634103152771341254720) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 17114603743) (lf 6125057710773940551712) (lf 17114603743) (lf 17114603743)) (lf 3326223))) (node (node (node (lf 1155205) (lf 3293511) (lf 1155205) (lf 1155205)) (node (lf 26940786663461) (lf 1026932871938015272) (lf 26940786663461) (lf 26940786663461)) (node (lf 113813212455107) (lf 9371972933313251541088) (lf 113813212455107) (lf 113813212455107)) (node (lf 15504023753) (lf 909834889216999492) (lf 15504023753) (lf 15504023753))) (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 8412724198492798189612) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 134703731900490) (lf 53331750412365) (lf 53331750412365)) (lf 140753461969072)) (node (node (lf 101715631349911) (lf 1144014369366392843) (lf 101715631349911) (lf 101715631349911)) (node (lf 1116998273120780440) (lf 8412616117599299239990) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 123709622395033) (lf 7674755338759085572108) (lf 123709622395033) (lf 123709622395033)) (lf 14093884496544902529118)) (node (node (lf 10625756950164884619280) (lf 7379517368183718068248) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15235342531) (lf 8265123239698251857992) (lf 15235342531) (lf 15235342531)) (node (lf 53332689952801) (lf 972878685319921696) (lf 53332689952801) (lf 53332689952801)) (lf 3277083))) (node (node (node (lf 109961364504708) (lf 3260753) (lf 109961364504708) (lf 109961364504708)) (node (lf 15772000427) (lf 1053967664244621352) (lf 15772000427) (lf 15772000427)) (node (lf 44535388921925) (lf 1103500665357533196) (lf 44535388921925) (lf 44535388921925)) (lf 131407411962059)) (node (node (lf 14027071633) (lf 3391869) (lf 14027071633) (lf 14027071633)) (node (lf 864788446912544912) (lf 981890277923356724) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101206733) (lf 6272559594774731063308) (lf 15101206733) (lf 15101206733)) (lf 2007219)) (node (node (lf 1270064574753816586) (lf 1117004867103031372) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 11732696719620923834398) (lf 8265123229802647207990) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 122610379350171) (lf 7674638249566820237332) (lf 122610379350171) (lf 122610379350171)) (lf 17249067233)) (node (node (lf 1335331) (lf 8412634115505134338072) (lf 1335331) (lf 1335331)) (node (lf 112713432342661) (lf 9150566957436944203852) (lf 112713432342661) (lf 112713432342661)) (node (lf 8302034753247350751392) (lf 891813892295540772) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3424553))) (node (node (node (lf 81000834017446539126980612) (lf 3244383) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068532857727317475340) (lf 8043600165833586163756) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 112713566560397) (lf 1103475377529241626) (lf 112713566560397) (lf 112713566560397)) (lf 69826438324327)) (node (node (lf 1220629) (lf 10200743947) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 14630469684) (lf 1499191) (lf 1499191)) (node (lf 14967054547) (lf 7453178237092054122508) (lf 14967054547) (lf 14967054547)) (lf 8121147447)) (node (node (lf 14832279693) (lf 16644137080) (lf 14832279693) (lf 14832279693)) (node (lf 17114325151) (lf 8412634137495366893632) (lf 17114325151) (lf 17114325151)) (node (lf 1810651) (lf 7969732112650693017622) (lf 1810651) (lf 1810651)) (lf 3326211)) (node (node (lf 29140078338083) (lf 1008900880973791272) (lf 29140078338083) (lf 29140078338083)) (node (lf 13490512067) (lf 126458467762266) (lf 13490512067) (lf 13490512067)) (node (lf 15772442819) (lf 8191246171619522560036) (lf 15772442819) (lf 15772442819)) (lf 3375413))))))
set_option maxRecDepth 524288 in
private def p33559 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31c0378f430b861dc43ca4fd581ca04ac0884fd38842147a7e8c2071cdd3f3e31882369f9b068c05e4fcb823203f23cdc4030a3d029e053879b117222042c74e81808a3a027e4c2b70d513f1e02180608a9b15442a687889f8b12ac35f4fc3807e3a6a7e0c79b014d3d3e0a08f4e9e87124c7a14fbf80863a6a7dec0e702b93eee21380609f7303847dbc4ab01793ed679d807e9f67049c00d8f589f6304e402e47a991721ea27d7c38903793e860538fa10f2908be11780a69f5b03847d44fab9072213646d884c9f5301d415580bc88af01dc22b4fa785b602f222dc07708b520de41b88d910b2132a7d2c2ad01793a7e2da8e9e9f47021c1494fa191b221642634f9f89c602f23cfc79f014d3e7639e83629f1f16fc7c74f9b8f2a029a10fc21f0459230e47088c30dad3e661c482ce9e5b16fc2654f1181260a42117cf2d045d0d8639e8360903322e440c41c3814e3c440e14f21802e029c79087728fd3220c3f44831919220c27cbc21704363e560f5828e9f2703bc7a94841903e210279dcf3b014d3e460f582148f2f1e5c0534f23814e3c8c0ae4e8b814e3a2c2624f8f814e132c745ce8b0f293e367bb83909f17034c16f4f8985b20a3a0a3c14706813e1e0758110849f01b41274f858fc23d9e3778f668fc31f844694f8385860e427c0c7af0f8d3dfe31d821a9efb1c8c1a04f7b90c6207c3c94f7981fe060a7bbc8cf10493dd602481869ee70ab411a4f718e3a3dbe39888cd11c2237a3f0c8bf0fc209027b6c8051ed722fc3f04f69807e06227b3c6fb0e393d96477887591c221d27b1c5870a39233e46888ce8f3b1e740534f6189ca179a7afc6f302560be27aec4df0d7d3d6e2f58e6e91d723b44758efa9eb3035c09e805c9eaf12b405e4f55897216ca7a9c1af062a049a3f2c8d90fc93cd637786ff1e693d4621a851e9e9f033c02e4f4d80863a227a5c0db1e9310cc0324f4783ce188411847d591921f527a2c0411d11044e02981128eef014c3bb4f438196029a7a0c6f31e6b0bdc77c871c8f1b1e3479a82ca9d6f010475b4e7391b61e323fbc7f705951e2636b87311ce623023a1c7890e853cfe37787891df51f9e46d87e69e5b3cb43ea4f3d831a029c03e8f3b8f2a23643c54f39807e01040c347998f32029a41dc8c910751f663ec8883107d3cde0218e929e6b236c3fc4f3380ee3cc625380bc9e5f3cbc05347fd8ffa029a3d7c8c90f5d3cbe3d78f2d91921e623fec79b0c6604423bbc0a70f321ddc3d781168efb1df43fe47ab91b21eaa795c03f1e53190c0304f1b80a63c6a3dfc8b90f7d3c9e0a0851e8f77236c3dd4f2591b220da791c7bb1e43236c3cb47718ee23c7e3e181be9e233c443e14f1d81560b7a78dc0eb1e33029c3cc87770f5e044a3d8c7b111721f5a78bc7c50f4b236c3d24ea980ee3aa278ac77d0fb13c4e47788ad91c222b210fc7d9014e1df43ce4217842e007410f42c985921fde05387f71e2323643ca4f0f8df63bdc3a04f0d803e00ac10a4e87808a3a1a785c7011e131d043c4c8eb0f12237646e87309e0f0fbc28f4e638df6398a782c75d0d2a1d4a409c717065e048417683268f0f1e1c4094f0383e607d43764ed18b0a3b4277bc8eb0f123bda780c12106513bfe044848e9dfb1bf438d4efb8df63baa77cc8cd100323844004781919e1e04412838a9def232c38d4ef5857e0e2a776c7310b923bb446f4ef38e161bd43b383310e49086602482189de31c0c3a14eef83760e32410c821101723b44054eed91c22222775c7270e853ba647588ed0ffd3ab617c88038e623ab44014ee785c63b961138304918b231436b47b58e0e1d4a3c2c7850f6921ce47688729dc7037416f4ee183aa179a76fc34d069e0bc41334edd91a2200a76dc3a51db30b7416a80bc9daf009c01486029dab161404481d303093b4e0fc82b704cd3b460e8808903093b3e36d8e789d9b0acc1334ecb8b8a3b2646788d111153b1e381835706093b1600d802907c907b60f681eb06a13b0e1a6835100ea07ac15a82669d830dac1a64ebf8a26143407e4ebd81b20172744c43500c520561dd8e888fa301dc25783bb08b50d7e16587d111b21fda166c29b059a0d7c3fb88d910293aee3b087389d731c4c2044eb781ae051402f4003800a000c000849508220fd40898eb5907a18ce45c87b08c53102431486330dd93ace05a802c9d631bc43078eaf8e62225c756c8d111c53aae0f681ef0dd9146e389851b095e1022754c4b108b53a9e06f81530862017a752c4b901793a8e2c0848a9d431b84373851c9d3f124c2644e9d8b16172274dc0d702a2017274cc0d702a610b402f4e978292150a43ec8d910f93a562c0848e9d2710cc0304e918dea1c1c3924e8f81b20182746c42f00c13a2e46c88589d1301dc25784528a431484371851a8ba7174c2e687389cff01dc1da8e7e9d0f036c21480609d0b12ac2d94e83895210842044e8181b610a402f4e7f88ee129c2294e7d8e620e2c46f88e1104539ee36e8e798b0a1ce273bc5770e5610e43398e758aa61cc44398e7391da2372738c72b0ce610e432c4e6f8dde1c743048e6d919a225647088949cd71cac2bb867b1cd309ec39887f3117e2392733c72b0aee10e42ac4e658aea1552731c71d0e82232c730c8ed11d51c7e37786ff0e3d397e377871f0d960bda38dc6ef0e35) (ReplayFast.packedGroup 6 0x43162be84490ad1430e44f8852a11f162c2ab488ba11e222a860c4f5216715fc85950bf8df61c6a85ec76b0e7142ee0dd85caa17313d42b54fa785a63e9a85bc6d90e7142d636e8738a16705ac2b550b18d361a6405e90ab09d2178a857c69b017942b67bb838ca157074c0e480bca15322ac43250a786aa0e32852c25f0cd1428e0a78182a1431cc4362871aa13f16a43aa509d84be0d2a84dc68f0ea542660f58266a12f01bc036908aa12b233c45750939ede1c6a848c74d0699423e467871aa11b12ac27480bca11717b432d50898eda1ce2843c055107e20ec78a8799001a08b2842c06f093e212a841c07101a202f2840c57d0add41fe22b845b076a3a5283ec04d043541ee7398838a0f3069c06f8fb6a0ef00c402980c100f622fc83ac7ab0f1541ce37b821aa0e317e4333506f8f3a206c1ae506d8b060622835c5a720d313d42b445e58e6a157c2e685b30e1e1d4a2efc5e50e6a177a833c0d91d1b0114746411183360c04088506589ea15ec2ca8568a0c7031401a846b00fd418621880649fc718047f1505f8c061bb282ecfe90301416e2cf85dc86370c4418d9059877e0ef437650578b02121a1cec39d0e71415620189e6a0a712a420450518d321d42827c2af01ba0e5c16f504d83da086a700c76b074537e670084b51bf1412e20d8408a093125c42550478e1e1d7c2cf8754a08b06c409350438d721ce2820c6b30e7140fe3518750a07b03647fa503b82823d4c00d805ca0731a3c3354ff580823fd281bd029070940d62ba87a0a067050475e503189323e82817c0bb09d540b63b08752a0570a843ca87e52056004412a502b832e0572814c2eb06a1409e1b480bca04b1af439c5023855e06cc7dc502183663a9280fc5c3098940761d583f4a0371a4405e50198c36102280bc1bf00fa39cc3e25015876e0fa2752c2bd1d49404e2f9866ca0231e94082500f88d601f2806c42d00c53a4e06d8e92a0171eac7cd50098056086a803c2f71002208c1c550058b8606fa801c1130c661de2800c4a909d53ffe1d983e4800b00141fa4ffd8b7a06fc7c0cf8102253fee01f80cf1d253fde0648ff69ff307b410a4ff78b863c7e4258f1e9feb052c02e4ff38f521de235bc6b70e713fc60be87389fdf12dc1d984089fdb010c02e4feb87560fda7eac70f0ea13ed607781269f37065407581129f3300c403d4f478c66044a79fc74f057a0e1279ec3b307d13cb63d781129e1f1cc41dcc82907190ede1dc83b70dd91d1e15e874707093a463ad8e909de31d7c387859f0ea1399640587fe9cc715dc43348ed81ae0514474c04100b9239e460888d0b89239606f84ea91c711bc42b88c091c31f5c319811686571c5c196432386461b9419547d98fb20fda46fc0691f69087e02a821e845f015411747438e4e1d0a46dc0c11e79146e28d851c91b3125c79648d185363e62464c0571e8d231e3938f3e918b1c9c73148bf831e3f5245ec7271e1d22ee3938ef08cbb1ca432e46598e52196232dc7290cb5195e39486568cab1ca432a455b8e56156a2abc72b0aad154e39585528c171bc4305460d8de218320aec06b02b908ae02a822a80ff01a403f408380d2020a128c06d04a10586035816087ef015c1fb407b80d201ea21ec06f08790fd602b83f487f7015c1fd43f980ae0fe2118c055046108b602a822c822f014c08b411580a60452088c053022110ee037843a80fb01a403e408180d2020217dc6f305f50be637982f885fb1bcc17e42f78de60bda12ac06d04a91c76377871c8e7f1c9c39f45598e5615622aac72b0aa922c63958e648e431bbc39047418e4e1d023a2c7270e89094e036825282bf01ac0af460f8de2183a303c6f10c0d1826378860891472344462489791a2228a422c8d11089203e468880e8fbf23443ef488f91a2225a433c8e110cd1fbe47087ee8eeb23243ba486d919221b23e7c8c90f9d1e9e46487a6909723647cd476f91b21dba415c8d9109520a64158828901320ac40447f590561fd23f1c82b0fc51ede41587b6819b223c066488d911e223243dc88f10f5215e44788569093223c424403d917e00f2455c8bf1161229645f88a490ab22fc42a4847917e211a44cc8bf11311e0e4768782913f23b4455481f91da227a279c81f09e522e640f88bc910b207c4424871903e21c2431c81f10c520d640f88349107220c45d477f91721dfa440c8b9110121be45c886e8f9322e43e4477391b61dca417c8db105d1cc647487309183239c398486791be1cc2432c8e50e611e8647187308daf231c36b478391821b5a279c86709e51dfe43284f2819b1e84066403d8f0600f200bc77f002d1dee3bd80168ef31de400b47758eea005a3b9c773002d1dbe3b780169f7b06347de4fe9819e00fc02e4ed380ea3b4a766c0751d99114e03b8452812b01c404a445580ee115222cc07708b1099e03a82668c331bdc30c47258dea1c927c9c13b1f253a3e0218e8e9e6f036c79b4e99808a3a627f3c75f0e713d6601f8f589fcb068c09f81269f7b01ac7de4fe38bfe00b27f0c8050fe722fc3f94fdf8d561ce27d9c1a3027a3eca7a7c03f1e9d3f7611f82ca9f5f031c7d74f87832e01541808f869fb721642644fd98b663f5e27a856e9f631a3c7a1c75d0ead206e441881a90a3207c4284ebd80863af23dcc0411f611e5646c87b88ee3)) (q (ReplayFast.packedGroup 6 0xb8c3c452a98cee39ba953c5eb0e3a233444a88c30e5a181a90fc621243d4a962c281889def3bdc39f52a3831e3e02913c1e1244d44be89785caa533063c94c52a1842a186294fc58509194a763ae8750a02340443d681129f0306fc0c780e51f014a6e75a83fa9a3b01a40378d1ca533031c78c529788ba0f9294ac18f252703940895291833a044a1c7c38f1eee1c82947c47707c901ee138807aa51b15f4245528b8e6e0622944c4850d6d3cb60728f2ca50f160c86652858062030403e528380620412940c10524ff1e9c3de513180620304898407f84e201fa93ec8d30e4149ee3cf8863099149e6442858ea4ef078411552758dca148a77cc71d1df20be2939c1e7043d49c68d4860ea4df23ac7b3526d84e21fda913c23f244d49ae0b59224a4d3233440091a6a4cf1c6c3c188caa4cb20f441d86330f32002c0895263900a3dac12152618bda19c4304525f8dce1b8428f48db80d6236a92ec5eb0c0d496e40082fca4b31bec39f52578892199a92ac75d0e71494e18082a51e5d49463ae8e78a49f024c247524d876210ea78dc1951e35492e466924990020bda923c20d0cf2183a898d13100f9471e33c91c6a48b15d43a1507ba0f601f2803c2e3200d490e8d482f6a48320bc1e9523f8ece45ca470c8e1046144168828886a47b15cc39c523b86ae22ec91cc38b246f20a447b52358afe05ac0c1523386d60e92918c57f0e7148be2c286b6a45b087c00a83faa45715842295229886a0192913c299043d4896175834ca4470eac20783f4a443078490fc2a70459487601f80cf00bd4036022900ca4373acc2045219896e1022828c75d20a1485e05780ad0e9e1aa290ac47f24270ed4229521181ce0582907c7110ea5483673c8094a417153c0b04f9d833e0aa47ce520989ee0f0c37652078aca2052902c57d088241aa901c0cf00c148060dd90ad0e4147fe259865f078611528fec4e123f742ac8f351f990ca22ac32a51f7915621e28fac237004602f28f9c8cd112a181a8f8c6950e1a1d428f7c67b08dd47b638b86eca3cb19dc8f251eb8082018a8f4c5ed0c0d479e2c185e2a3271c441b89192a3cb0f2c30351e3834a44aa8f0c4490919226e2f586770c0e11bc42b889aa3bf1c5c28c51dd8e6a110c24551db8aea162c2a951d981260a3a8ebc679040a0b0c14051d586ae0e328e9c89d0fc609028e8ce0d1c32194c71051cf8f42473676e82f69e0b1c3478251cb84e2347a8e4c4611c81471e102860ea38b01dc03991c38afe15b28e0c3b11e4146fe89785c6a37b14d48b951a18b0246828ddc1d9074d46e60388021003201cc0868186a36f161424551b58cfa1d028d9c53b0a3946c617c880911ae1c6a8d7c071003201d4011821b052146b60388075051d46ae30491a9913220128d3c2e305f1467603880732339469607f8186a3471bfc38e51a180ee01c426f848aa33f17b4304519d8b0607540c2519b8872196a8ccc07100420064039810d0301465e0e6833ca32b01c403a8290a3271d843aa51918b0e1552313c6270dd9463e29e918d8ec645ca8c5c071003201d40118ebb20e60a428c4c8651132181a8c3c8ab0cad461614891838032008c10d50a9a152195a7c4c07100ea3e228c0c07700e645fe27a85a90ae145f603b8075207145ee8bd8306a2d720248b5517b8f0e235a8bcc59f0bc145de03b80731fad45d603880730b06073c0c251738e121c928b8c2d9074d45be34786bea2db1c2429e87670e4945ae46b871ca2d30acc0f88236a2cf0ab48af5165809602528b1ca4b14760f2c51a4f0b8e4e19d433f8f0a83ef07dc0fc86eca2c31bb40fc8350a2bf07a411b476f80aa07843b7504b8766412a8aec0dd07360b7a8adc49f076218841fd515980de1274425515781a60a1404a51558e021d028a9c0dd22a3069405e514f81ba45360d380bca2970aac3338266a293035c7f651478086017a475c8eb11954516736871ca28717b43065141a25602f40398350a27f118422f8ce6a27b44f419f4e5b879610e472d513d8e1206940ee85350eca44ee19b8724a27312dc3a8430b81be0344676430386061b2c1855137815a077289ac653087905760ca80eb02b944ce15782dea263449c3c7512f911a2302896c039020944ae03a82b50179447e075911ea2530ae411a51278f4e0412892c0e501d6335a891c2f3005944862ae81869e33014c78c511f832a3cb43de815ca23b1d7c3a8511b81ae054c02f51198bf61c54376511785ae4456045828ea2270a5c0f1826b04a11e3623082710f1a01fa888c0bb015e08dc00e8060a1ef12bc87b4f2f831e3cbc08a510f8cae0d54124834aa21b0d1481b510b9dba2092884c36505d60d2a883c58501260622881d103074d4416730873ea207408c2f351018bd6182287fc81f112543f644688f4a1f71d9c39c50f9856a0e1287bc3bb081143d644788aea187024c14943eda18611d21f1c3e3003e0fb2879c6f50ec61ce2878c0d5012943be025847f21db0ed41f250eb85c6202417b50e98b1615d42e350978ce2425a873c57d012605ac0c350e58e2e148a871c717064d43863b48f60a1bf0b8c1ab8306a1bb2194455865aa1b7161c77d50d98892419286bc87721ab233c38e50d389be179a868c71702420c9a867c25f06a143363b48738a19717cc33350c983aa0e8a863c3550699) (ReplayFast.packedGroup 6 0x4ec69798754a61719c44335275a4ea4c2a9d7cb5106ae30129d6c15b0aad4eae57f8b0315ba2b4c5808b09160e2c2c2c5867127530d5c46353a7834206941a753a585d60de41a55275835606bc93a8350a6170d2c1a786e526154e8e39485ed0ce24e867578608a73f0b8c92553918ce24c4a98cc091051d47e639485ed0ce247e288acfa7222a02f2403d0c1100e096c9bf4807a182201c21b931912ee4e444b6539d88b6134c247539b81720e12445c88b0b8d4e6638786eca72f22bc44791e8a72b1bbc3788b22a7271d6c986532b86ae4caa9c7c25720a21d5422d834306fe0f041e183b50dda450439b808b09c6123a95fc029257d4e0637b80930b0a4c6e9c087390d724c6a9c2c2e305f54dce0498585220e061407f815b05f21b542ac533f87ba493a26ec4dd01794ba60db838ca0630afc1c84807a1824c6412d8257012616143e88249086e4dfc9c286b1100e435c99f9373271e1bec9c88b8907be40c460343df8df6024c2c284370b160f7c38d88cd11aa21d4446908f0b8e056c0db818487bf01dc293852b176a279426d92e907be493a9c8c6f304924c529c7c6f3086e4c5460b53738b0a43cc3798437262a3052845c67121154d2609092e8a67f096c9bf86f3049210dc98a8bfca1af1ac499f4807a182095c358858501264e1412d937f21e64c6412484371802308460f933f0df61bcc2c2845d2692201c605903189be4d0c3b481b70bba1afc2928975857e3e3438d48078df625d42c590d7211e476c0ad86d5030e061407f81b705f21ffc40388011cc2223441185c71d3a0e4429380cb20610f7e1da83df26e540c6775873f05520d6c818538d8682326a9c5c6d505ed4e2638183570e814e1e0e280bc8d63024c2c280770966116c1da924f09c61ac405e873902c61b7c0c281a506994e169a09359269e0d1c22d912b030e0614014801f2707072c086531984b64c649bfc5850dee1ce404990bd0ed24dfc9c0c6f7012616149a846c386f61b0a9bfc58500ee0f6c1f0845b005a02bc05c8167030e061408481dca6fb037c0c25319849210dc98c533f8126161403b82d926464cf423b84e3267e058c05e537b9f4e1afa9bcc7610ea14bfe38986388d871c443ac46c1a5fe1b04361865b26ef47dc2ac52ff91ba437443992fea6534ca44785375824214829b9c11b00594dc69258720a6df1c9c98f536d8df6435686a88aea6d723343904e319dba0bf26dbce2d1b6e16fc7185369818a237a9b3c3c100521bd4384852324120bac09353658be243729b1d25b1199435e37d90d6a6c31c3c828535f805a0bcc9aec4f90dd94d6e3839050a1cb0e1418f90e4a6b341443ae90b6a6af048c9aac4f901f94d4e2c5926ea6a31adc247534f86fe4d029a6c5250a314d2e33885ed1fa14d265c693151711221e4398886a68f007c10d534589be41fa9a1c7690bc54d063ae90b70ea94cfe85e848f0dbe138c813834ca67b134c25992cca3fb0ad48fe912aa5b3100c96c533b85ae0a4a87dc6f521f54ce605b81dc9d933b2439053379f4e0a4a475c8eb0e354cd62f8867f0cb94cce0f58618a66310ac1f4532f80a2123a996c3df091d49a6934871ea65742b438f5329919e3d9a993c6ef16114c960d080bca6470b64966532187c2123a98fc867119a3d9a797c0531e5d437639490dca12b425477e531d8df639ba98dc61705254c665818b07262f1bc498a530d8e0e1d52649d30d0b76170c64953158e5219c42f690dca6271c9c988c6fb21254c3e7b78720a61b32442df8cd2a61706a429153098672330a900c52b24013ff60c98ffc80f7031c03d489b8796226a983c0cb059d17960d685e49d4b01c4752530581ce4a0a03fc03300fd482e0cc920aa3c315f48f0500f818a403a8a9c2af22a545e63af9178a11f15d484750698542093a46cc0c911b1234606388d091930a8c46448c58dde231274ec5751d390c3e2bf906883e707cc187443b892610ea963c153258d4b160d692c4a49f161492751718ed645c28a1c67122854c0e1ab88ba9e7f06cc79f503b81b240ea795c0cf1e5522fe02988bea60303647dd52eb8ec24baa95bc62b256d46f63b291bca3e31d748f85203807e480a8b6c33522d93b4e3308ed28f6b1d6c3da52f9a5f2025400e801f04ce02ec22a52ff8da2156297ec16b25f715ac3758350a5f302b405782670056115297bc4b9056e02f297ac72710c94bce372834aa5e3083413f52ef83aa479a976c2eb06494bae1b8920ea5d314ec29052e7840a19e488052e5855a08ea971c2050cf2090c88088950fb94b86013801b043540b6387902c861f0c3c11c52df83d208e296ed05920a544f684a871a872b0e5489e52db897206cc3a785b2a5b31c3c27a85a90a314b5e5e6867b15514b561a882831d853a960678ea4a5a71ec408a52d183c20a9411552cf818a126446f45fd8bfa00b277bc6fb1ded4b363b586be88770eb422f843aa43318bc90c52cb81b610cc02f52c98b3a42aa766c1f11d994b1e06b9228a58b12c42b285b2a58717fc2238666a583037494381dca57f007c08652bd835e0e1295dc25f05154ae60e6876107454ade37086db0dce3c0c1568236a483104c2358035092a0eac911924110714ad603580eb032a3c82959c045085e017a958c0d924514abe33b8606a55b1bf42f591f30e3911c62bc8470a557))) (q (q (ReplayFast.packedGroup 6 0x4d0c2ee81b70a4a196438d8aad11ae20a40498391268a446615f93ba900f2ff43798bd10aee4c7a345d0c1241a1da439786730cea2f445568581100d0f7e7c690c107be1a2c5c88b8f170e1bec8608b850aea19c437987291ee11a2e33886f30e521f4421b868b1806308c606858b0aea4f3c46088dd183621ec73091db260613b49df8b5a9f3b0bac1a9468b8bda19c43e8843722324d243458c0f0df622ce737820714911a2e2f686710de61ca42ba90dd23f20a8c98f86f3118221ec43388230f423b7430d8f710d9222cc2a985890d1522ce45b881911661eec36486cb0dfe154c2ac82f91f3a4fc67de838ca69317b43388c050df64ba67378207148d4516338914523d1446633886f30e5244649748c1d18121bec2c585752766231c295852706ae279c5db934916ad44663388bfb180a2ffc84a867f279e16dc8fc43dfa1823e3488c87290fa22ff460b8c151712301c2c5857527e23044a0f8675155a0f7c015845b09a6504aa0fc6fb0de64ecc3a1852b0a4e0d5c4f28bb526922d52a09c43f21822ff42ba87d107be493c00e864307d14fc68608bfd086e4f3ca16867511de23dc556880110ea20a49b9d42526e64f1e15f93f0a23310dc88c53ab8e26510a88cd1190ce24eac6018c23181a162c2ba93cf275b4ec460d53ab8ce24eac9b393ad27631bcc338872910ca226432193a323d2081c8b153ad8aee15d45e75367979a2fec9b38c04a75719c437992af25d230745e98c0926cf15e49f352e98ce21ca437e871d119a22b443393d90aea303a957cbcd17f630145ff8579277944665fe8c17182a301c5e8857528553e365848add27561da47c691190ed24ed456991f1160a17c4860920d15fe10dc33893e9119a235c45688290caa19f47a18355255e2bc42c092e926854abe33887290aee4faa7c6d3ab0ed23e3488cd36716053e365848b0b21824eac9068769223216049a185dd036e14947c6907f012647f27c6cadd27760afc7c690bea12b19c484a93d8a23317b458590c127564834584932715fe1f4421b845708b22bc405c8029078215dc9de8b0522321c4ca0951198ed2446439b86430bba2ba429283cb255d4eae58490c1086e4eac3ae91f1160a4eb49d88b02a75b17c433893c727d14eae8608aff160215d421b8b0b0b164eaca0f937f14da19d49d6541f886e2bc433993ad8c764f3c58253ab9602430457f8b0b0b162c2437d8575264e1ca421b8b030ce21d0c98a93ab11820d5412482eb10f64eb41a953cfa7b23c4ca1653b1a83644549b0538f8cf2219a9b3c6f728394d663ae90c106d6507c3ab91150966115a4fac20d040e27d29a7c3c126cd4d0688a941f279e116c01583b5288e1a6c133875d1cf216149d886df269e45042718efea22b1d7486080770b0a1ce49ac9341269e1b641be938f2229507e3ae836b0eae4ec4259869b283e116a77fc5851dfd511e3ae87510db239e29e7c75d279d4d869b08456a88b3abc8f45443846a18e29b3d3670a7a1462999c5f7266551064049426a87f19dc9f3543da41a4bbaa1dc6f7250d50762c18738a41b129ca0e51fd80ee116c83f801f01a248340b986df06a20d340e491fca873223c41254378bda081c30453318b061772403c8070bba493c04983b50522014499854358b0a42f29b6d36d27b150ce33a88c0a863056ca17c24906a150b633f87010e7d50ae33993e6a6ff43049bf880701260844148526785c6499aa14c2051cdd509e36582f6a1af476412b90d6a84b201c8ec54238ce64ff2a10c4db249d49d61249274a83f00ac133541d89be115aa0dd3cd279e116aa0cc20d27454fbe2c093ee9eb72ac45838c1318322d6460f820d0e0a3d6aa0bcaaf27d629f2a0ac2031495504e29185190a6e049aa08c2eb22120d9438583311d9a0c92502c2071409503e1bc912aa81b1c2c1988324a817080c527540996b629f45aa8b570cea17b41069404a14f06dc85354078bd6501637e8e6ea8070b8c38287829deb0d5477a54019052195433e90310d7d196633a86fb0e36233446b88ad10520e4415f86bf0cfa195432c86d304d64dc29ffc20713f5397e5858c21156a305c611820d24c2227444c880911a6397a9fec7270df64eca9fdc1bb225d4fe6139838aa73f4e7c38f524b841a0b8c925871aa16b05ac85a5383811206149c18186a7ef13d49fac717024214729f9c4df0bc54fc60db8390a7df137c2ee4b178cfe2c5a9f6c7070ea14fae38286f11ee11836921860ca7d31bf438e53e78de64dba9f2c4bd0cfa1afa9f1cbd127be2d0a9f0c6ef1ee14f7e10693dd85c60bda97ec57f25f94f6e43288ab27b14f4633893d0a79b00ac00f93cca79f02ec05793cea7b317c433f8654a7af19d43398a6aa16b42d42b550eba1d61cc29eac2eb06ca0d329e9d3d30cf219dc55153d3958e19ec5f653d18cea19cc54f53cf85be4eea9e6c3c3076a4a829e5c619279319241f253c7919a22b432a867d1fa94f16339867116fd4bce339867115e949d629291df24ea14641c292f2a78719cc3388be2a78319cc3388beea55f4abc73690bea77f1c5428c85230242190c2a153bd8cfe47e29ddc4a709661afa9dcc20722014ede260889a9d831b9476053b586f61c443aa53b38de6424a9b2c67326c94466175911894270eec25784549423284450b8a130cfe45521dcc3b911ed) (ReplayFast.packedGroup 6 0x43041ef8e63171a300421b937287bf430422c8553279a08745ea8553156219ec58390c1180215dc22c83c307821cac609820d07be307c72f8b591b931bcc87543df843a154c5588b0717aa19ec8608c010aee1cac1ef4553a18208746008bd50aee11641da83c30782115c25984a70e562c1c21b8dc91826191c31d8619183e30640fe86fd0e3a2334400887527ba0bdc5ac86d50d86154c610943b0b16302a6e4d323171a1bcc33b83df183e1d8c9ad8e5f0d7e30845ac82bf1a2f0d5c73e43df8de61e8446793e9183247c47b38c20843b08741ef823d8dea1d8c73c421d87be430421b845708b2129c259935b0056007c3208647212a192c991821d1a2e115c22c83c1076a12cc1e186411cbe02ec015823d094e192c99182670de6191c89e935b0ec61ca421b8dc9269a4e442f8870127b24f3c99988af06aa0d2c17092ef255d4e465ff857717a54abe4518547255d372660b8bd9156a2d745de8c1d14a60f2c10682271b914d36379872925e64f6c9a65361980e2aac9738a48a69b1bcc6089419155d4cce33f93d91e264552979c6f3182e506455a5095a182115c1ef845907820f0c84a52afa55e2ff293acc050aee2f6284ace5f0c824d6c3b186f5086e1ce49dd8573057e192c68b85830de644f4394909524ea1e8473e8edd06ae4f7460b820714a549d65bc8b8b17122dd49db8b86a27b19cc3388bd09cbf1bd4175870b0dd9345e5858b0315e24bcc5828ae927b20f2c9cb43dfa1820f7c3b58d170dee39e472f50e59dba4f7286ad33304cd3e3657f8b0b14da2c0458286751f19397e22b8459094e12cc99193cc9a2f0f7c3b590c11a2e397c3798e63287a43546018c151566303486bc57528314356860876b1cc601dc86a84b308b600ac1da90e521ae138c23c92750dbe42f2872c367056e0d2c36f8e78a1af099c88490d70ae642f477f86df24e9435e379872926c14356860876b1cc650f49ac87290fa201dc21b90d7094e138c23c845b217a00ac1e186df0db249d41b3834b069a0924766815b0c7244f487286750d8215d46078c0721aa302293ac0bd04ce0da41a550d7a1821dac731943d26b21f4421b92cd057e0b5410b90d70e5e15cc85e8ecf1cf61b7c36c9367269a49d41a583970726322c6628c9b0b720834603536d96a215d45a9527584923b3493a8639119a468c84a534da212092493a88cd269a1c829b3caa90aea2aaa86bc6f30e52435c9b0d1df0dfe1c74466889526c219d44335361955a27ec9a0c671286d49d645687ef21162ab45258675040609ea86bc7290fa210dc88493d50492099c766815b03f239e436c863921ca44f433a86c09cc70b6486b4e5f87be4d643b590c1086e2bfc9938b0916162c0c338943d160215d42c593cf160a190c57485272721345e1ef935921821f4421b845708b202ec25384b30056007c1e183b52646099c8848e5f1a2e300c60a8bd70aee4c8c5598e078de6506268bc4a70ed64bbc21b80bb094e12cc8848e5f015e4c8c04a821d1a2e1bfc25384b3221202ec21b93ab2646398a6fbc20d2829345e5aa8b5d16862d445a98a7d041a162c7038df708d6345a8efc6f316aa506453e4e638de64f44394871d119a2004872913d1cc64f8a89ecaad156a435455750e597fa301486a8bfea12b2d745ab8b5116a63e362c593ce9cbf1dac57f8b0b25e64bbc580858b279e4eac58243df87be43049a09360900f0afc3c0c7810e390f7e860843707be50ec4038b8517222e1c2ba858b1cbe4dfc31d8a85171619d49e74e5f886e2de4339863b279e2e2a403c3df287643047c683df100e10dc31d8e5f1806308c6068c1b0aea162c9bf93cf0cea2aca72fc6f31cbe430421b90950e5e43942ba936d1811439639786fb17f62ffc9e793d90b6e44f284ac6f30e5243043e8843726fe4f3422d80bb212a19d443393fd11822374477852510f6227c9ec8c0917fe162c8ed930309da477c5ab50958df62aac5578aa90b1650b447788f110ea22b446791db266a1c6c27692749cbf1ca48608c05181e15d49bf8ab50cea18ec60e86fd1ee1201e21b845907860ed431d86490c3250ec0fe88071806308c6068bd71836162c33993ce900f1bcc39486591ece2334400887505ee1b5440386731cc64d9a403cbcd23b62f3a32cc729180a303c5ec8c1d177a15d433986fd0a4e4eca1efcf8d21821f4421b83df0ed2483432c86710bda201c5c88b8f0df6397c2c093430bba149484a8b8b1cf2072436e86df0db21b6c38d88cd115a422c32a82490cfa0d2c35f8639055e439272fcb850de610dc5bc8577277a4ec45c548078cb243041ef920d0ed23e344038e5f0b024d0c96385dc9cbf308c60186f3086e2f5c2bb91f90cfe4eb2403cf8d0cb217b433890c107be48343b48437100e16049a185dd036e149472f86fb0e36233446b88ad28014d1633e82bf0d7d397e1ef8769218248347c68659100e16042ee8525268619c472f8739268a307492781cf076a190c1f48a53068201449a4c20719354d169569119878e493a403c671241a1da421b8457100e1bec86a9345276215cc9a185dd036e149438d88d7105244641c8534597fe2f4c2bb93e6a1ab1bec33890d527b1201e33886f30e5230145ec85770f424ec4467868ba7d2307232cd0c107be48343b48f8d0e5210dc60b8c1517121bec34588070b02)) (q (ReplayFast.packedGroup 6 0x2a1a2e0c3db05d61bdc1db87150b8119663949446842b0f6c17586590429424e850880905ee1b3c36590928cb3007499e815b0c7619642e092a18df61bcc7b3936f119a232c46792d7100221d47308b7d0b16397c2aa873f0daa194417b940b15612df65e786731815170632c8f67119a20043f793670e5e52942e082fd06aa03fc1a58a87049201e413f46598cb23082543c57324ea4d9c5be81891ece06dc46b88291f06528a308c58b150d085610a92a10c21085631d83db0c3208541aa94970b824b5c9a994568b83525ca4d94930a4e17042de88c71779526ea4e86f30e42526c46688cb10ce398493a85b91df552862d490c087b70f6ca4fc58528b55276395872918014c862c2808f264152466078527177908567c8821528db0bc41a5535185c61bfc18252a180e617dc2fa946c87b70f6c2c286f72179184637485f726790f6e95083db07c25244a4f835507ba161437b86110c7652849a894950de6524ca4e94970a4e16f49378bbca92f525c6078c090cfe302aa49c6f3293a4f8c1c68825119e1a2e7b3868aa7c7524c5c35351a7c603fc0c181b726a2526e379949d0e42526c46b8829071a2e345c5867f17214f8e9a886f3293a4f8c390949b119a200417c86cf0d96529484994a715622ad433f8aaea94f19d4a0554a5a6ce080ca51ca470aea2922a50d0c109ea45dc2d594a10dca1c5c87c8350a943448c376549f869a5234178946ca8f30434a3c5351a64e2c0457f8b0714da2c149a88b0aa93b30346018c23183e2acc9a88c1aa937526c37d86fd1839526e38d88cb11ae398441487411722294c55a949985860e2aa4bc8c5181d52565848b010a4e2ba2a49c52716e9524695083dd0b0a1bdc35b9491258a520aa48c5850dee1adc95083dd043a520e901848aa6a315d478552a18b0a1bdca4893510d6e01c40478487279a520c1a886e905e24a82a48c58502d6058ca4885b3258a12ac24354918b0a1bdc10e86b7090d523e0589448a91b01cca38548ba2460d2aa44c1fb04c202f2a43c5751805521603980b101660e14a38402380e6008c99e4b6f8df61bfc37e8b6ea9074354130946ca9032ca42c58b10910f10e42608886a8ff115ca3ec4b109664fb2a3dc72b0e522c42443c5750b8a221c2ab5479a8d20d34a3bc1a5030551d633d8af8a8e715e42ba8af2a8e30d341a78075224551be0398075069d51b6891802d28d7059c99e512385e2448aa31c07300e2061a8d8c34f069a01d437294629d5b1bcc7564ec19d8251725a2c6f305f246c44048edd0d8a235c3d08bdf0e3e2d128d8c6f305f246c476e8bdf28ce1e82a34c183030e03440ee54678e561ca461a50a191ae42825a2c5790aea2d129ced39d091951961558266a8c71d841b58edf069e518615b8752a6b30bac1bd871126b20cb2a2fc1051e2e06faa2ec76106d61d52a2dc6f724a9516621c87f091cf14a44735457a8ae19cc33a8aa6a8af2b3c33d8bf8a7f714a49fd510f8be219fc8879154a8ab5154339867515495156566867b17ed514e0e883a4a8a31c5c976544f85c20bda91cd2390e81513610182f6a897056c12486c0a89302dc0d98ede9eb71bdc73c47f18aea1ca446e887310ca22ac2c5908f23b6056c36886c90cb61d0c1248f5a84fb1fc4412838b07220d540db834b0312092403c827c9c6338c43f854478e4e1cac61b51a58de61e844328edd0fe60bec13f8079234950f6175837b069950de175837b069550ae10193dca84b1bfc9d9541f8aea30029f6c75b27d9506e37d86ff16e1504e7b394019cde23343699248a7cf1b2c92153e3a6c61c82875c20d21d54efe2bc857517b94ef61aa8780a76f2b3c33c8c4ea763084c108802ca75b46a488053ab8cf24dfa613c5790aea2f6a4ffc20d040e27fa5efcbdf0aee15d45f34bdf984e15e45ef53978b164c0a9bfc20d1b914dd60bb8350a6e708341038a02a6b33b341a54f718dfe3dc29a6cb150aea2c7299ec351069a0ad413353338dde4c3a957c76b25dd483690685750af22f82906cbe90aee30a25c9c4c10b892df68fe8b7d0aee2e4a8fec5750af22dea612cbe30aee30924fec20d13f944563b48e78a12b0d3c12490dc9f0b1bbc8494f5b86aa0d3a731c6e906951ac6736871a8aa703fc8d3447d85d60ddc1a543df86ae1c7c99588cb0b72398445d421d843a154c1ef8647183d0f7e86083df0aa61ac49e6845b01760874558863b18321bdc5838e6326b242f499e8c2108fa0afc86a8a4f2212080c7c2822716b1398e10e90c10aa618ec60c86fd0d6230043e88437171a506c3b4875d181630842c58e6316b20d5c9374e6385d6397c467871b0a4a14ac9ba89e89cbf162c43b88f1211e25d677d815b218d1ac62a983df21820874600937f287615d4605455387be08f410e8c13160e1bcc8608c010e5610dc2a98ab1041a19e4358876b26b250f46108c0b0aea1e844608edd10f64e2c8ed46b1843a304c2a98ab10cf22c1c60f83df21822e343588c210eba47c49da8f5a8d632ac433c8c010e561bec35885730aea302c3b4920d268617748fe81b70a4a12cc4ba46b18df61bcc7b84553843a307c1ef90c1180244542c28e6318422e3437d85530aea302c0498769241a4d0c2ee907f036e149405d86b112eb25d435f4553843a0f7c88a8c210df61c7446b8829119a21d4400821d160e) (q (ReplayFast.packedGroup 6 0x38c413f4a39841a09fc499919e93df06e437a816b0afe27bc3849177218213d42d585a70ade267c509845505d60bcc00f8edf01a202b408680950a7a061409bc1370a3d27be2bf816b03721bd43849177218213d42d59081088a267c1759123011e3b7c47391370309267e8b0933c92d71ca4a2249338fea2272473c10b011e061a0dcc6f50eb639e40dc48e38aea2ff244dc8950de60834433919f283d22462ba8afe910f08144cf486b93de30b439493fa90af4f748d4919e90a7490c8cf47b78f6e2242306c72b0e5230b2298c8650bda461a26ec2270c45133e3ad87b509724c32239d1ef26790f2626784dc83731bd47698707042a525c32581b923620daca2e815b02d61ed42c3867d22da17041e48b070de62f545dc89e9293a130447343c98b82525c1e48b0308e627945e88bfd0a52221a239c6f30e522ea45e08e6711b90f263788729079242841e684c1079611cc55490eb16a111ce21c8e6710a611ba1e6c6f1168643ac54c43c98de22ec45d1843923f106e610a94970dea3b4c0dc83c916422fb45638b6b0af20f3439594a118590f3637987a11dba4f741018a5e879306e432582150792528461343c98dea3b4c3948531292e2c0c5c4860d079252845fe43c98de61ca426093fb1182215c46e84391cce11bc239806b079a0f243948aad12d62d54171912e8c1b1bcca4b8a3e8a63525c5768ba9152a2cfc3798579147106e63ad86f5247a06e2186d1ab05ed06e63258215292e1bd4769875b03720c344358b070a621b343678b41079648c455d820d0c1914c637886f51da614c2435c6f10e562c1c298c7a11dba223c27883cb248e2ac2278caa327be2d2a186c6f115de1caca508bc483730854a4b86f51da606e418683cb0e521bc4a2244bf879627d48a141b9842a192c0dc86f1097e506454844bfa9422baa0dcc7290de2525c37a8ed303720c3426083cb0872238a186c7290de21e8476e8af116864f7c54c41b991361ca437894970dea3b4c38c88dd10ce1e84405889f10463b7484b94a5087250c4733931523f20b840ad82490cfa0a8c1a793ed06aa161c73b86c909e22ba454f8129223e0c340dc853110d61eec9f88eac8373219c44485c5237e032425f81b91e450c3602a830d12652a7e37891f90cfa4fb42c3872910ce208c54f94191d5a0e3409889ae953f46fc0dd89cc91371bd47698b7511361ca4378949711821e8442b8edd153e13041e5843908dd2a7e54193df1659226e56d84c10872226c3208ae294731e8476e93dd040628e251fcb49153e28fc3d04b41a9422f72577cb41152e43ac57754a5951e2ce49ef8ae6a937035c03254318de210e439588dd262a50c47334a3f947e3b74a155497a7a24f4aa49c6f12745399e439889f1ccd4f5e28e851f096a16ca90dc01d004e4f5a7fccff924360ecc30c547b83060614023810ca8671ca4a1954798a522eeaa3ac0b909d542864dd8ae90a524282a2bc67d06aa1ed2a2ac4f727310ffe27b83ff0789512e2588456a88f13dc376540b8f4a20e27c6cb07087219047c653d7821a03429acc04b030d4c4e5d889e109824fea733c4391cce155c36885870caa19f49f652d78afe43ca5ffcaa917fe2e149d78f0a842b191c10a50f986a243e41a651ef803a009ca3c447584de11d2851c15521453b4e3ad82eb06f64d64a1b93b50f6a3b4c2879398a1a30b141608fc087b715e4578421587b6434410a51b186d646c276fc3851dbd3146393872918a143460b5857f0c92430486886eb0ade4f3486ac4b108a9434686a83509edf2bc4a2c8b0a9db704849ac42158c920852765c32f21a12d162c387548d8706ec1c842158d8608545844a758e1e517210ac6c307b60854580947314ea5254a3d93271ede1c7c56946c3842a0f6c361497b82c605d476d46c39d961b0c2e0949d0de6230442b92d716b6300c5dd8c1f12f62acc4be8bd705c6130421c91ef08e60f341e48b450a5244be379873110123ab417b81ff04de1b040738ff326092d1660185c10de652744608bd7183e10e442b847300f22d6c1718731101244bc0db93dd168a09bc07f86c102b6060296bc6c30b8252743798867119a4b5c29391a316754b5e3798867119a509477e92a18c762d5a765c6c30b8252743798c0d1ee22d4a5bececb0e351b0e361867b0ce62ac2361cbd50cea2a6210ac3db042a52545be943d286e056c361858721432bc45748aff160e221c5804b7d842a0f6c5be4a75a7ae51d453a4b7d95e22bfc58384390c763e3210ac3db042a4282361c6c3056e2df286ad33d003a00ac13083e521a903460c1818701a20252195c12106554286a338bdf28aa1bcc6018c0d183e2f5c21c87f18fe2308ca1e944b286d2df686a8267003a00ac1f24215842a2df488486f726264d625bec21527aa0f6c0ad910904922df42e082eb21424a84a2b50a18b821bcc850949d17b2301496b8c20842b1bdc10a9359286e4c4e388837b05d61d749da920f1da6143c3764b7d8b8252745e78bfb18162df496bc4390d8117062e085790aea2f322e0cbcf0aee2fea10ac6f305d60f6c10a85c0a1434c4c2938ba3176251645dc45c18cb21704a2b8bbd181e219c293936a8b831bec9b78f6725ae2df446588cf0b16397c730873f0ca22ac433d8bd4842b170410a4a87974615e45d945c187b617041f2804b009e) (ReplayFast.packedGroup 6 0x7e63c48215184207e443592f3161507e63c48c210bda2dc455a81f9079a05ac9ea8b5d0dfe50a452941f9879a1e240fc886b0dde2ad46109419161507e61e6878902d60d4499e81f9003a3b341a68ec30afe2a5c0118ab518422dc42398b5d06f22c2c509857917b24e0ca44844109a615bc18784870dc612d481083c70c724ab460e4a138dde5062239c16b00460bfc87c944921810f360dc821508e6305209bc16b06a23b3499e8ec30afe008c09b921b039a061497c8fd6826f05ac1a881f9069a0da42bf8ed1291211042b786dd286903462bf816b0f121bac37282eb05e642cc2b791770b4e16ac76f80ad079a12fc22a8a13003e034404a8185029204da566c21d0ad925fe3f7882291cf19e43388acc88e71bc40dc8789181a2dc45598c1f08e62c244738b5b27aa05ac86b8c0291cf083461186f118a20b8c4738b7f1805239e171820d0de205ac2bf88e7069a0d3c36f824915da15e4a1a8bd691cf05ac4bf835506d20d9c473857917ae3b4490280bc91cf15fc0b5870305c646943a182490b0e4bea239c1b9181a2c242398c030aea30c2278c347065911ce0dc878918a2308c6068b09171e307c2f68ab312fe2dc40b5857f186215e45eb8c3716b60bac54b8473069a0d4499e88e706aa0de41248ecd03f24e0c895844121020c3c3718587204212d427886390cfe306a61bc20d0de24f7c171870315b61ffc3c1858709da42ca618cab31c0e307a3c4c789042a301c6188789042a30dca5088e2986f2ab460986750e521bbc3d088cf160630dc5aa8edb13ca14ac3904c378dde304c3948aad0cea1e8476e941527b930c63c481b9042a30525ffcf7b09891e263c48c0b0bda2dc45558bff160208346188f05280a3022618caab160208341bd885716a52ffe3c481b918192fb6378930e97d7032c2634bc58eba1d4a44dc89924f91fc62d787508f1352840dc82150fe252745b886f10f12226c9b38867119a4fa47828aae913752745b88bc50aea2244a0f820d10ae2d4476d89e10a56226c9b54bc5a93a2dc43788bc51db650dc12488dd113e2f2c33e8657160e27a4106852b21252f2e3ae920e978b2dc45e28ad316b23c14a044bc58de21e8476e93eb27be3c145824789a93a2dc41aa837b0f122d64a0f8bc48f131c3c37885ed17964d9c5368a7d05c61bfc4339417284a1e2440685250a4e13b41838a91021e1e6a5e5cbcb11224db4106885697972f148ef8ad2978b1bc47b84bc1840a2be657c87209733032c14e87f68fe35284a4e8b7103722acc60f8c03161208342ba86f10f42219476e888f0fe64f748a18b5b078e50dc3f88249086e10e49788bd700f24a7a5cac6ff24cd2dfe2ba91ce96e319e43388ab09653092413d4b218e362be6736919e959f1a6c76c8aa1a8a602f20dccaa1037208546034aa18372302c11e92d703722aac37887290ce217044328899179e2c04106864b22860f2c5d94a97804e51aa502c08f2549280603b80bc897f15fc0b5844511ce448a1e6c1dd28f506e610a83cd18260f3410a84bf0ece06e437a8a0525ae2c0c60b86f317fa516411e8bd0879b12fca08876703721bd410a92d70cb22a5c55083cd14022b3c11e93be959f1bc4a0887a11dba2d649ef8ab0879b0f344f7c57321e50f3633886f10f4227bca2c8671047a0f324f7caa913de2d42550d2d7159e2a845834acf847a51ca550c671152e4b5c3788aa128b208f45784aa194de524c1028a0c952f06e496b86590de2085425f9411152e2a849db8c37159e2dc42ba90ea954319c4378886b0f422d7417191cd0feb08343fa4a978de22ca453c934d142e08149d14a059cf24f424fec20713f9280673c93d293df0834872486b8aea30123faca0514f113c632b8f130e8912fe0dc821513de196411e9497097e309c27887f5182e162c4358a0116422b1c379886711ba23bc439930316d60bac59f824914be080c1618e6a9403162c21c9459279e1bcc3208b1e90d7162c5f68af50de6219c477942d0c822faa3fac709184e525c6188ab7185a2f6c58686f30ec6192c5e084c110d614f4320872518560ccc785835716c113c65cf8ba116fe2e54a2c86f315c112fe10a823d292e06e44f786590de212fc2ba8bc510ca22645e584f128b2192c58387f5152e28041e582070c1d1fd63258e31177113c62ba86f111ba21cc39888090fea2a8457c8aa309e20bac59f8a4104922e62550c58b0aea1bc443388ef285a2ffc3208aa097ff1bc42ba94190de23dba5e5c4bf0aea1bc40dc89ef0cb2085411e949710ca22645ec8bff16522b3c3258bcb1c630f2c9234bff83722ad425f81b9047a0854a4b857513de1bc432c886511322f643258f8d177a08341e59142978b08540dc823d097e1bc4a4b8b9116f251645c64b99841a0b0c13d4b41a89e0d3258ac2e1069912fe4f78aa913de06e432c823d042a525c5a085790de2219444c84bf162208343258bc50796183a25fc9ef0372196411e8215292e12fc58a8b410af21bc43b1864b173214f4320917306662ffa5ccc5790de219649894b4197ba2a6c57985c11c0d12fe37891fd15be2dec5cc864b10ca2ddc44c84be962b1bc49068c37157a506458a4b3f8b1615d41a5835106aa056c3a18b2d8d9222c2577d1050b8d2bb610691a495b74c0c54fcee927b92a562df8e368caf17b432b4a3f841a))))) (q (q (q (ReplayFast.packedGroup 6 0x3aa2500c0d10ed239e436f81c903a61b6426f87430b46280476d81731d453c2e1ab88c49dd32a4429689b29dbf0344a4781c90bbd3b6e1a6912b06a13b4e28f90450a313b46a25821c9d5b17b48f24e678492399a73bc16b0add399e21b865a97db02b4055838496ff17742f385a321552c8626b84e9228119562f6865495b72dbc38d4137826e1b7c2dbd28701a104de09b8bed15b62dc46108ab10df616dc5834475839e11d256dc5ed0ce22fb409b8adb156a2dfc5364adb826e17b43388adb026e2c845854dc98b0e479a58ec2af07092b6e106889a95830dec7824a9786f6411a51cc7270e523082507c357071504de0688583026e1b7c866453f8a7e4382499c59f23e1239e10693fe88eb14cc870446f86d6411a09bc1371cce03442ce8a0f292e2acc60f8bd708ea12f42ce8c0308721ca4378886510aa139423783cb177511d65eb8c1f0b3a283c2ce8c03087217b439486f111ce2eec1e5886521ba226442a84752285239e2ce8c0308721bc42c185330dae308c8fc867f0c86306a36bc75f20b516762ca90c084fb3dec26441379cce09f406884df01a21db409b81d500464bbc2ce8b3f1db22b0435f83a50112408213ecbed163a31440688c23171e137c5598c1f11ce03442c1827d0ed2179c5848ac100f205cc499427d983e17b46018ab311ce2a5c06885830a6e1da45848ac100f2023c044810d0dae2d6c106919f1472224c44782491cc2227c13e834b274a443c15f83772282306c34b86be8daf083437887031b924f7c56d82e31012151c36b4e6781a2381e2c190f297db0344011859f11661c3c2394b6590124e2a59fc163291d24ce1a8824914710a064998280957b03443b48abc9583137c751821d096241fa55ec58302d642d41a683511daa165c2cd912a94e3008c068816b1daa02f42208597061d283e601857717ad22ce1bf8163069921ae1e591c68f131c8c6c2474386fa1a6c3a944e18b461d5a239c75f0b0642c43a843df86fa51841a5421589c2134405e41f98ebe160c2cc90b481a307e410a80d1180d06e60fc821501a230ec3948abf0cea06e461e8789187e0f36377931e81a308540fc8c13079a15e423986df01a207e410a886a879b085406884730dbe0f7c1e686ef03f21e2460b874317fa5164435d43517a11d0e3c4821501a211cc36f83df05d60bcc37282e10dd60f3439481f902d615fc860856f0b0e523c21b87430a4a149c2958b03157a07347bc8eac8e8708540fc83cd0f1211cc60b90c10b0e15fc8bb86fb0e361bac2bf816b0ade0bcc46588d51cc2223477585c706aa06dc1a7947b141e061225fc76b074911ce06881f9042a11cc09b88e288e71e241e686ef03f2085460b8aad0cea4dba1efd43527a103461e681f9042a1e2423982eb01a21ca447183de88e71e2423981f9042a2c7447144738f120f340fc8215163a21ac25f87170dde1ca4459852b155a305c5fe89e528661bec2c5812110f61d0c59f835508e522ce37793110dde2c9456590930406298a435c72907bf0f7c25fc67515590f7e377886711de2d5460b8b89272e2ff20fcc1b903f20b8417583df097e2c646228ac116ca083479a44bf94e20f343c483df181e1bec2f6867111650f7e1ef81f905d61bac3c483cd10d614ac4f48b0716e225e45ac8c2115621c9c9bf8573283e15e40b5856f097e2f52435c1f905d60f341ef8789283621ac5ac924b1561283e25f92f890d72c1c1efca71141e0f7c1e685ed0ce207e417586df0f1221ac55a8b7f8df63f444fd486b8bda19c4394886b0df63f4450d937f286a1702435c86b26fe2d72538c3cd0f1229c45364b218df62c845054b118ed63b641d34abd824e27344f6851f279e4152538cb0b0df639da507c1f90afe1b7c85e83df83f203441e6867105d61e245078a7107be15d455a858b150a4ea453e43df87be2af2538ca0f0f1207e406883cd0ce21ca417582e10de208345bf83df10d6381a507c1f901a222443c483cd0ce20bac57f8b0b15ba2b4c2c593a893ff19548fb85568bfb4f9c30445fb8e261bb42aac5fb0bf907e62aa81f913fe2b041068679079a1e2462386fb282527fe0fc85550f120f3460786710bda1bec4ff8e6e8aab07e458c81f914e2155458886fb1cd6283a58ece6715d92c460fc8789163915560fc81b9163507e61e68b110aea2fb476881f90b162ac437d872b0de219e42aa4ed1879a2fb458885750ce217b40fc86fb0b163f444fd86fb0ce21cac3788555841a1d0c3d088c106aa3b7443d834d05ee056c36a85549d9b218c3e54e779cd6282a4bac8cd119621d473089750aa92c863388205164139ae2f6867128512fb6583867117da2c442ba872b0de206e40fc94950b16219c477942d186f190c5824bed960e2c441e685750e5619c45f648eb8df623aa44dc89b0c112c4661b8137079a07e437d8b1116e239aa588c137162217b453786790df650a45064c37986e0f340fc8e6715fe2aa437d86791cd730042f692e89ccf2a5c0b584f5218215fc1a6933d0ade16ac2d38377003a00ac22a9383228130de1e681f90e7630dc57683de9c631bec33c85b7841a504a1efcaa90e4e083470383df26da2e142db8ada9c0f19e49bf8b50986f07e439d8aff15db05ac57690c09863190c0324aed8b5643e2509c671164111ce766832c87bf15d49b683df1709) (ReplayFast.packedGroup 6 0x160c2c2857f0e6a4bbc06881b725d218ec61188e50d7e19f45c783b906aa489450843b987721d1245ecee305560abc1a746118b0603442f981b902ea16142c1857f0e6a3fe490682631dc64ba490290cb0cfa1c8446b8829036e18443c681fd117a0e441c68f8d06aa2c549b848bd8e42235c4148f351db622f41aa834d05c20bac9b88a1f1f06299a3c6c619008a4112308c721119a20045c8909315ba22f4308835516810ede0559474837315cc2c181b90b0a15fc93e873525de15cc2c181b90c7615fc2c292e9240a17cc30c8ec521961ab41db82eb241a45a413292f1240651441a38181009e47bc08643b78ae6160c0dc857f0b0a49f47fc85730afe160c2c2873525de06e431d92e9240a432c33e8a2b241a45a497885f324061bdc30c83b70a86378c69a8dbf1ca238747268e2f0066030411f82990f1928ae8fb90b11e265254785872714222acc5ad874505c623bc47b880110ce20a49fc82f6876f0edc1a38bed0302042c03043b78b0615fc1db818114562e440a68e38945728ac5088ab31c5634b41388dda94573bdc2c38a7e876f161476291690ae6160c0dc826500ea15fc0b183490b66011401683b70df228ac5c88a531852308c56d88cd10022c2c6078b5d1b6e2a549ee823f1b6128ae53f8a11156628ac6ed4a7f9dee2ccc76d8a1f16a636dc2c582c314fd2cce56e8b330c224e7a978c5730b0606e42bf858524fa4bc417585730b0606e42bf863b0b0a48348b48ff9068217cc90186f70c320cac18b8347076e060408593caa5e33fe419c4f0b9e162b6278ec0b71e394bbe7fc857f0b0a15cc2c181b925de483415582df015e3e4400f84530d5e432a977c5f30c321abc8658669076a0aac22992ad815e0b7a7fcc6f7250e3fe2807c035201d3fe63b586f70e723fe495681cd22914ba634893bb21954b260d480f7024d4ab63b59203255a0b648b8828f074a0d941a3833d0296060295ecb570cfe2d62956c573037216142bf8ff924fb4834933c0431f213fe63b586f71ff21ce2925c3b500593fe67fc81cd03a20192923d3d50679490e22c85f522970ed430c4ff9a40630cc3b58ff907460e9c2c2857f0ae606e42f9920d0c3209941a386af229606049e6804f279548f600e802b27953fe62b9920318661dac0dc85f30c323fe419e836524793fe69018c330ae606e42f986190ed63fe491ed0670749486e52482271811483e089800b10953fe62b981b90afe161490682650be61864762863b24060d1c0c0804f1f26053c9e58ff9279a432c96d8520a41b17cc334866d0d2248169e6845298670b641494a2b918a1d046198203145545ee35685e69dcb194c1284b278782114a58bd0010a412b665a98527167528465c7835716b50bee3908b6f119a232c4008e6110160bec5088b1715b23b945934b17918a49bc2c3821d061e45ec58b5187a30e1c5c37691fd89ee00b28fbc6f3264d47be0908f0121c6477e15c8236a39f0af435450df896a1022544c32d067128a638190de8c2328a4101861115113e3650b82c314f12cce598858b16653ace60788d5111a17042e28bd909822ef254acdb707122a52732c57f09fa05a473290d50add39962bf8f8d0ad611540b48eb296334f7473290de962f2c5c58c416582ca15aa8e6c7350afe47269dd8456a2f752042c5867f161d28ae47888cf217e29420dac6fb22f642fa08ec16306f2071408e81b4945328ac2c58a288483080c12051c7836614828dfc717076d461e38b935c85db0bb48c351b18e2e04849eb851f017210228d4c5010dd9469605680af0d51467e77490e4a30f0bbc0165161895613aa8a1c2bb046d44de4e6852b176544be0dd8579225d3f5e7eb9468a25f13042e5510f824e1482872c9eb28f2303272ad23b16b530a678990e497d32fa421c8c289c6f395439e8e3696f715e45ec4b77919a235443a888d211e17145bb84c116f5287e50e858b143d3c4ea488c22988704849fa852109ee1022619cb1b1626162c78947458e8a4554619858b1885441608f81b49e031c5c78050eb9a5e472471f50e597261c846114b9391aa22345de8bd91726303a86ec093236d435e0908322a1a71c5c3758324a1634f8c5c74e399c7238bc1c48dbea143013c08650939e6a2e3a82dc80f11e103ce07980f50dd9415605780b903b9411603081cb00c5409e0e593869faf069c0c14f8d8afe15a27bcc4f707892a7e54f93889ee308f4879857f08a53dbe1138ec69e272c2c79a8b08957b021c0c24a0189fa15aa359c5f304be19a450086b302d615fc97d834f057a1d3c0d990368d671acc50085f304be19a433684b300ee1bdc40a845307823c4c34786ab0d5e1a4c39c828f010e05ec1a8834f0dca2af2359c5f304be19a47ad86b323b13cd699492589e471f943e14f1384be0bac9d2834b06ee45043578edf810e0a3a76dc35711792af681092bd0a45280612f85f30cda19a425981c900ee13441a781630d2602f2268c367204d10fe2c190888393021c16b828e804704dc29280d10b06008c0ea876d21a5008e09b852501a2160c0e482eb004613443b484df0bce177421f817306a24cf413092c889a30bac068816b14023b541a8834d09a2503a500c16b06a24cf476f826114e1072609b852501a2160c3b484df1cf2179c2ee86df03922af450090f902e610fe245907f087e)) (q (ReplayFast.packedGroup 6 0x37c7ab4be1a15a1c725c9c699215d2dde2d1905096df0ac48a74ad986ea0dcc05e41db83b60e92508c58b117525d6043933a8f030114031448d80e201dc246465980e601dc2b745a78dd6438a284c07300ea02c40599037291913c6891802d0212059c27c8ec488c7033c04a444b9a5a2e121dcc1d520d90e3e56c8b5a828f18ec0a341b9815a4ce20a3c14703720e3c1098062871f06e40a382fba4060a4c16d8064828f14240dc9203071e0a3c12b86f7250e0ee4149821303d645a403a82fb1ff2051c7158b7706b613dc231816b1cee112c813818488c7308c03080ab015e16cc19c8a11180638ec2c58c0c8773480c0dc838f05261cd435986170c2615fc768828f04ae084c0f591691ff213c47158462871f0e3c1dc458d80e606021c7ce8f071d13c67fc86f70672388c1758e2e871f3fe42c1857f071e06e415f82fb24060a4430c91690bea2e3c2c684f11c5516366118c0d1806162c72a438f8c2e06e4901838f03721acc90182fb052209242b9857f23ee306c5eb8c03183e10e49b24551834a060217dc2fb0a13480c28481b8828f0ce40a382eb0b1914262c286f726350e3e1dc829285f706e437b82fb0e72480c35c828f00ea095c1c7816b218206142d39026871f06e43598ed105f60e3c3c092031ff21bdc39c8213042225d435c828f22d238ac5b7825703fa4a1c30986b70e3a2334400865922d238ac5bb80750aa214245c84551a2d238ac5b7871d0aa22dde1a38385034a06122a8c0750aa214261ad84f7078a101481381851c720d2428486ec8aa3170403a835b09ee0f142029027030a0d242a849758c2e0e3a3c0c1b90dee1ce47fc920306720bac0a386b9051e45a42c6c34706550e3e17d86f703721ce490186b905250d662fb923c85f715fc0dc86b31da230a41c78ff90b06480c1ac82130422163414782bf22ce38ac5b787811d2e06e4901828f0422084c3598ff905f51e0637485f51e161e3401642fb85f60094a4242fb85a607f43c084f7078a10148138fa702c60d440c0834f05c203fc1aa82fa8f03448c016816725a91966a4a93dd15b116367fc81b90d661cd41ac8283071e45a47158613239a095c10882131852118e2c680751f9212dc05c838508c5163679b86be88c73de41adc02d02ce51c21accc2903721acc1c78ff90b0615fc2b9920305220a4c30c924300ea096c8b482bf0dce1ba437085f50d761abc7158b6f1e1600b40178e971c562dbc38e82db00ea196413483591722303c1ad8eb316de1c7446b882911a6211c15f85870b1a0fbc58593b30722118c2df8417175d118e231846d1a61163625d8523023e3ea21adcc0f1c2a34bc72090eb1c8e2e4c02a82a7018a12645f0858d11bd0d665b7871d057e09a42a8878106aa0d5c1ac835b069a058c7d3849116ee3bdc71b873d1c9e388469b845f12e93bde95e8ef696ef38546978e4121d625d602a93688aa3233c7c68b87170a397c2c589750aa2235444685c516ee117c5bc4f8da1d62de2785c6e90dce059c0848ec5823603f2614c617071e3fe42c181b924060a441499169057e38ac5b78c291d2f42c47898ad906ae1e02614cff90b0639341c781b924060a448b48e2b16de1c7446b882905261abc35d82db057e0ecc1da86b30afe15cc74b8b911852161c1c88781097606dc1aa8fa902c6441274bd1691c562dbc15f8e970f020d5c5698b4328462d6274bd1691c562dbc38e88cd115a09245c58b79170a2e3421c93349c9b01141f24e2b85d63c02711c1b90422084c7fc833905d61e349018e2309f238aa711c12105d6160c2bf91b1005a053c0b380fc871f06e47fc833905d60e3c90186f71c4638ac2fa8e2f8e2e511a715c2eb0f1a4ec42784e2385d6059c084811926a913c6175878d0522186412d91690dce1b84278802d02ce374e0848fca89e30bac0858151028213c40c0438f9ba63fe419c85830372480c37b8e2b07ca388c109810b1e260a441499169057e0bac1958355068e06040db838e9c570ce417591be9c4706e46e983e50426480c0dc8293057e0a448b486fb1ff20ce417593bd0655374e7fc858321622e4485f8ff90b0615fc5c883390ae61bdc1758dd3237e13b40dc8ff90672480c1f2821302160a448b482eb0b0615fc8d8832b02aa378e1a381809ba72e1c5c2858b12e936fe2958bce8c231a4c30886be9b6f1a4c3344d3595fe15dc5784d2d8aee2de25bdc4df1d2906e6a1d81b8952b1a343344a7f8e264d723c6c07300ea0d420dcc1b901a1146e606857917ad06e60dc851b0f191aae71191cb1ba5146e2f992030dee3d6c35b86ab23ba122c9908669258601dc224912304ca2c540168167030e061407780f51d2e146a3c6c1b90be6480c37b87390d5619a48658265279a1e3453f8619009e2a523c6c075030e06240b3802d00861e325a0cb7b181d2cce03b924a962b16cc9628adb83660d3254ad14b2795051e0c28147030d29fe0268f90945715e45bc4a1f815202cc16f4a01864a0cac1a0416982d22802472c4f523d922f67ec856c8e8b02ec956461185560ac433443b98dee410a0dcc5830c223c4c7fc81b902ea16142bf8735117a034485881b725d218ec47286bf0cfa1a4c3a290e5039607141dc80bd06aa51ba3a2c5251ece3cd478588d70b0e20a4621919f1f0629242938a348c2318440dc81751ff2) (q (ReplayFast.packedGroup 6 0x316613881cf03a5315e37f916b27b90146028900907d12a563128a95060530a636982f685eb30a437b82f513f530a637b8df6952b1e1c45448718f5e1f1c802427183a6149439b86f70db21bd436e8871152a322c0a0851f084e480c3268c570c6a321c13890670d763234647848f082611ac5d1427198ae07f4644829304e208fc4fd4a9598e621c464f81d30b862a540a08c2919812a5629286d90dba147c2138a9490e3074c0948f612692326c0a08c7501ca3de43d687b30f4a21c49e59203250631629e5c40b086614bc2e18ca2a6934efc37b8043043607ac10b8f3719424d229dfc6f70086086c0f5821724063a3c147534983a604a4205842f2692050465d8cc1197a170c24a852f24464ef67928868a6931494819c6d90dba147a7b0c5250dee1b6436e8c8b190a050410b8043043607ac28f8ca1884e4c04901828e98e7149439b87330bce30a62198a9581fe1cdc901818885eb081c55641d38a4a1cdc39986f505ea04b40988a950a56074c6458c7306820cf418a83a52066036464280651ec2327a0e9c2f5152a14ac09880ff1852327c06b80651fd21bd40ea81d30682316c21984271982490465e4c9f8dee301c5248207160130a606b80651852327a550c16b27a92a56098812d01fe1bdc37a8a9521ca29445848c15040e2a849a481d11942327e02e9149008a327a9a4c7371e573fa40c44ca18dea2c2437b8c1514a2081c614cfe9229231642198427194649046504aa18dea0d0463b930d19152a5607f86f70dea2a541a08c8b14a22c2460a91492691074e37a8a95068232ec64581d325652a567f483b885eb0bd437a89ea85eb26ec17a93bc93cf0b5c55042f5934a081c39b82f5078e2a544f38643139a149c1e589e313ba137c795848e952b1b6c36f93e9280e232c33886791cc227a44d990a504be19f4347834b13da0d548aa42f5934a081c54a89e70dfa0bd436a8f40952b14949b886db0c86273429389e3185227b437d8e31228a26cc4f4825f15294ef637b89e4a6d719e49b54c298e6e411c77886d722f20af49bf8c28a76f07542f053b184be442274bc3ef0a3113ce1d784f3002d0bd62f586fd0e3a3a5c46682f5112a182a9d4c1b322554e8e14c822ca73f39cc9424cd18a4a324c6688c8ea72b3c944164cd18b7a170c668507b818a4734230907aa71f066c949538b8bd646226dbc6db1b6d25ae338896a97c31bfc5f053878b5e414291ed37f0db21b7491e80bca2ef1cdc37b86db00ea0064012807100ee02a405a91770cda0fa49ce84eaa707149c6034f3d808a3cf2596c1ad16594dfe36c86dd034e068c28e5377981214ac4f3537181fe1cdca3151bf8dbe1e327b6c039237d39c638a832c8da327fc21c8e710da24dda4ffc673087215dc4ff44dd8e0a1372120cf6d04813b060d381a11d810f061e0856308b503ce079802ca6d708342fe536984b60d429b2c2070bf92dbe25c8b6ea6bb1124187534d8e1e16c43aa533b897212c48384adb835a2b6a99cc4f5164d4ca62be8568a64f16fc0e053218e2e048428f52598b16496298fc0e5031e517a231c03f08c54c6e2fc8a9486bf09c4061835e85971fec16540f581e203d42b5505789be415a91bc68d20e12cb639b818296470644064879e8e7f162c7308873165a1cfa56ac76115b21d52533d23723a9280e5308a15041a280a4cbc203040a2c8a497c92f15aa080c540492f840e08145334921932e2484106892ea62b12c490941f183e23f3a315c62b0dd94c4e036806b19f534f624c84a31a794c460958ce2859301b414b826b05914c3e41a8792a0c3036c830530d81ae068c0ee53078eca179a742c1b11d0940160649004856707c41598234821b010408652fb81ae077200ad08707ee003c00a821ea03f104480f52f3876a4352978c05300aa0c22840c44921014bbe2bd85990ad54ba615d823aa5ab15ac2b784b1076a1344a3845fda5aa1b1c2fe52d5a8021c725cac6f317294af624984c687871b9c2b5856f07864352956c70f0ea216a4955c4b108a54a9e37586e50a394a7e4d9852b15554a569dd86910ccd49f645288f2a4cb11442b4525389f2147a7e5c5ed113222ac7e58608a4970b6425f45318de214c258cc703163131366268bf78cee2fda91ed07909521462906c26304ae0342798c1a100e6037c7985205833a4a4a8f7c4a1244547b624a9222a3d3036c7dbc1b31f6d477603a82b30179473624d83b107e9472e073818d02c1045e0ce8116a37f0eac20783d2a36317cc334519f8d1e19a25a2c3551689452e2fc90a4a2871bac1a650918dca1b8c0b59091216544162bc8866a1d705ac1a650af8946078472350ad886e199a849c66308a941161aa904385d642727fcc671112a22b48808fcb8cae07f4124828a9f331a3c8654f91a14a097c73146378c6e450a03dc03100f53e3614e93068bcb12ac2f24f7982564a523a1c75d0e853c6e049929e8cab19c432a4e778afe39da32bc6710cad3c2e33891e89d4b06cc752407f818601fa77bc0c11f31388e3ad8e2282d315fc0b44ec58de64e52759c6f325553a5e37892a69cab015492947fd80a61ff2727c05324c9391e31087d9243d38ee0358f1a9c731bc49c74e378b8a43f477542d785ae0b4405e4e2b8aee1e82711c7070ea20af49864d378082017a392c5410e4934b62d285e29853) (ReplayFast.packedGroup 6 0x8c46718301073633940d292c0898f035c02e80d72566339c251801f0086336c8908cdd258e0194677840b0866488c67688391076032c3f3885d098e132c22e88710b7633c40d384b121aa4774327911319bd448611f8fc50c4220fc78a92209e93035c09e91211e9233b2890c13d0346314c8908ce125820e6c67147d99f4a3ea466e87d919bd448667984a301ae04f49598ce70756506c1fa883b10ba12f40d192c701962fac6778fb3099621c42da85bb03ba33c497584b10b664b14890543380ca50c60a88ce2a8533a6c67154238196132aa0dc411081a33bc74c8ce69fbb09ac7ee54178632338aa09c4a307f1504612f821d26eb12c41e052cf8626338a965c41d269149ce0369272a30b141c66a5167847e232666d862d1e6e33b2316c6210946032c671862d1f7e33bc66c8c5d0822232442e513799de442e0ab8ce2a07b063c81e50e58c9e1a1a10fc29900aa087c3ce87f703be079c441826919be1a1c1a3864f06864cf283bc68708ba193c22a50698a2633c281ec51319a934f60db92a4919320ec1fc4395835e3f4c0938507003633bc20892cb19d9065e4648cd91fca04fc07b8cd7032e339406b83949193063466b814125911f6681d840b20ce339c213843319d234f431083ab0fb2232281dc0d920673f4c03248c9a0ce339c06c806d054e015431088c909460eac17f8fb319b2338c81d814119ca0194205843307ee2c8c6764ff5803e3a4a7e9c14119c53f1631083ab09460fea7b4c1e304d6093a316c1571e99189e31686269e57106c90c4f29a932442ca264db58eba02f45c98fc520a135be87291370a5a149c4f14cb38b7e36d2650c9b513bf19ec4ef4aa78cf219dc55349b18cee26c263cc52b180d31ce38f8b6c98e317ac3124c6d8b56059228bc5170dd931a62c2848e82cb15fc0b24c638eba4d3262dc585090d22fe89f8d6a90e321c46b7846519d921c6235845f19d5046e08d88710dea0b6445f834102a24b3c63181d3192122fe4388c8b117e4b1c66148bfa826046e438811b05b63fd40868145191521c608d86f505b60b6443882ff067222fc020810d02720184094814d18ee102c984818f18b6330406485c3200a1f2c43188d918ba132c2668cc5197a1244249845d230a32fc633c5ab1029316e36c86dd1fa522fe16c86f510e20bfc19c8c6904d222fc62d8c6718ee31c4639930898cf3bdc630c78f0f5e3de245fc2d90dea21c417f833918d20b6c01f81d3117e4c22438c8710236506c43881b70e6e0b6c7b488bfa8220172438c11b05b221c40868f2a90e321c416d88bf0f722d1ea098cc2917f06dc4388b470dbe056402088bf050a4dd245fc2db1e52459a438c6bb207a2d1c16c86f506720c6445f8c61031e31bc1a0812918da21c408a48bfa07a1bd416c8b4706720c4c18c826903a631ec63c8cc9117e0a1414487ad196632943f381e320d12d1e16c8b47194232bc655903d18cd32869678caa968f2d1c16d82d90f7231c4795814118d22d1c16c82db0f7231c4795814119413cae37a8341282e32860e98cc298e306dc39b81431e552d1e08d82d904d232845a38c71259e31dc83b90332837053408652cf8dea055c1a05033a82e055c6344c71a836055c62d4b47968e40ca62ec4950b8610442654b4785b21bd46508b47068240f40ab86bb18b931ae00f840898bb09a463c8c5d18d6074c6304c6b80aa09a40c781d318a61abc833930118e231ac01782a708d64b3a63ccc5f18f641dc6374c5d98ba31b483b8c78968f06dc08d87370db21b7c16d82690652316c63b907718d20104086814d00c2330c29f8421083a33042478cbb0b8611ac5a34f5181ca1ff2650c2850db21b7401f920319423d42a0fc18f0229506e37a834118b54e3637a938ca833117c95e865310b6213421e52bd88be4af28c2c6f705b63e9c7d4807123094c2637a9308a82f1bd41a08c68a827074c634411b80360b6c02e8061260210d408d903298cf074c63354118a760182a07cf7b098d459e8b491670521438e1a090e2a813054c0c454019e32393c00983f4a7ff0d440d5834a890b03542429160a7f71ba43308350a7f31bb41a1866ca7e316cc45e80bca7d7055c8304d3781b634da9f3c40f13994f8e50489f514594f5e33d827ea7a719dc54753cf974619dc43353cb81b24dfe0ab8064a6c703649a4c04500c14a0e06c8064a493007401583e89d3b43f474e44758b0611d27f3c5831fcd48f67c4878d01a21ba48094a6794ce4c0a2c6c0710b1922f605a80b100ee01cc45e4509804a006428451f98de247e2644c5831911470624d91c0a2ef41f40c0516b90764732814c07500e640a27cec07500e60dec7ce501380ee01d4336500990760fda591c84116453d8610393631ecd1ac63588f0a9bef0a141578351035602f2651c72f26c9327e03a8077202532662d48fd4991f1cdc39985370bcd323615e8668991314cc36b4c598886199a0e9c5250db21b7463981d3084e147a544c89505eb4924369860a84e319dc2fe41d398e6316413881d30a4a03fc36c86f50dba52549bf851f0a3a12d417a8a890dea1bdc399864d0c6a18bc35f852501be1bd48bb923d0dbe073419c837706552a2639b80dd28c61b6436f86f522a60e6c7d28a88990f328c35d8c9885eb035c90193bf00c2326c00c933705e931ce138813d03a5)))) (q (q (ReplayFast.packedGroup 6 0xef6088840b0f6233b408a8cdd01560ef414c8ce119c64f2c67793490826339a1deccd70f6233b424b85711c7504463d88ced077a125c6788f4919d228cc08a8cdd0f6233b41de849719e206cc67281b119aa069c66c81ad224a3d24674849319d615c42e1812f02221ecc43184cd08ba319a1dec7b119da15c40c583bd098e336494d8ce5035e06ac0d98cd5224a33c496881130f66218c46c52d1813e1ec467685711e9233a408a8cdd031602ac094812f262233bc21291472796336c9138ce0a5371ec46768571077a027c2638cd9022a337402a818b054a3fd466a81b11c8e33c27fac11519ba1ec467685711f9b0a94006409f8f6233b42b8811519ba01ac04f8cd7035206ac66a800d19c915c60649120877b186c7a48ce9084e131c66c8f4919d21ec4676811519ba02e4055840921ee007c1d983bd19d6122402f806f227e04a408f8cd51caa33940d581b319ae15c4678854f17493d267a48cd525363fd40a18fcca59f103480e4ff58f6233b47a48cd5034633640d88cf10b7e33bc2ef8ff50822047c4e8529b8f6233b47a48cd50352335c035818b022a337402a81a319b203240d78ce5054a06c4678840b1c8d3f3605580649e933d2467780ab086a4dfc6714f49a2421ec467680c91e9204bc08a8cdd283e3f3494d47b1898e336408a8cdd0d76338414c80c7086602ac3d88f87825201923d8c433022a33747c38cf1259e5164035800b19ae06a40d58cd519ca514418087b09f0f3e1c0d88cd49f0f06b466b81b319ca045466e83011f0e1ec63d892d0a59f12849678ce8a5a3339408a8cdd1e6e336ca2392d0a8b310cc08a8cdd00aa062c7e0863328c2516466a5461815640caa2fc14100c951662638cd9022a3374a2891250356395467254518316044aa19cce327d633ba967c4a5093a33cc67583bb24314a6e1808ce4a38f031c890c4c719b13f360c581af03563f3466a4fd3a59e33927e6d12502253e3e0d68180822b02ac05b811519aa3e3c11a801d1fa601727c7c1152241045e67792b119c1045608a80ab016e08d400e81170252017208bc0b7047618d405b823b0c6233a405b8235003a02ac03082b319be01b40c58cf309460a8c20584c71f9a336208ad1c70c36131c66c80ab0c6218d46798ce9022a04a40978065086a33ba08ac4a301563a3467382ff098e336408b8ced086604546728f8f23db031ca22411789460eac064840d1f1e0fdc672883d035606cc3199125022e33c28e3c0ab016e08dc11d801d00560bfc02e80610252131c66c84351d1a50c42198cef19ce33a4676941f1d6a47b28adc1af238d3fd667784c719b204bc66a81a903013f36a0080c9086633b27c7c18b0552128c7b4ce4f1e5e01b40078cdf07f6186c8b44f4998ba218c3d94e9b81ba3f32726c493075a10f2470c49510ba20ec9114777803a08da08ac2b901b6131c66c818f1d0e0184673801d075608dc30d929b0229131e3bb8ce9098e33cc47084c719e64b1c6778e4d092a1ab46764e4d81ae3a346738f4919ba131c67981f124463a6c41f8cd51e2a3ecc09e82ff2292393466d4777884e1dda7a3d059081139360f0822b047e23863578ce08eef035ca194231857a486425b8025017900360cd8053060200343cc87770faa0044118400d801600344704e47892e3e3a519c50319dd1f4e2098a32845b0a9c06d8e47045a33a425487d31c9a186c3ebcff51d051f4e3e987d70fce18cc08a81130602449467280731f8e06ac8958cdb017a337c1578f6919c139369108fc719b508b672382a70c42128c116915b1f8a0fec6758ce7075211dc726422d907a20fc3198f15022600441164e47881610842148ce919ce0eac2518fc51c8e20f40088f46a89f10cca24c0db1f8e336ca23c23f288b1aec670503b8086336c11f8ce12076338c06c806502a233649e58055008a339c00f921919e60a9ca2286bb19d9511666a818f00ca04a467780c91d16104c2e1849919d612bc87b87131c76335c90784c508ba481c99c851ca41f217442c87af241d3a2e249806f0192109c74680651f8e0184673913f19b6007c90c8cf32862337402a82a7047e338c67093cb028233bc66a85c30826063c7455431884e18d48888408a853006403b80a919d601842198ced084e1a04674541b81b202f2960c1910536212a8c2c06d05421e627d6c299053e33847d68cdea243338c18c8cd48d034484340516b831e4612340c0c900ae124c037868119c207c48b5885d0f32064c0c78cf119aa317495ec50719dd1a06064849320ce44fca0d8681031e33540a192c08d03419c67380c90762124c34083f71076217495e4681a0ce44fc3408cef086a4f2c671468181920ec402b849300de407c42d8859109a212c21e86810d5e33caa0dd067227e032424992b1258333bc80f916b10b94ad68858f4c83e30a5414b8299053a337c66e81f119e544862068ce7008a1044677840b2216018a74dcf4919ba0a6406b8057258e3a346778ce70756338c0a88fbf1d36019466d802f0866078411f8ced092a032c8f692b5107220fc66b87e71e2a08ac1808ce51ed20d1c66f4f49898e33cc15d8631046e0074a1444c78cfa3d2466a912119c250c42635121a862419c67384a3258e33bc911883f1e2a035c75e806500ba336c00e9121055a190c11b512198a63374153862103c2) (ReplayFast.packedGroup 6 0x27c08c80bd017e029466e80550f3e218c14f8ce901f200a400a861b08123afc205841f19e223646764015814a337402a80f719ae01ac0508021013e046405e80bf1f821efc14f8ce9002a33ac0c580fb01f2038c0148c5324e6337c0b0854508b6199428b429f832e33cc0c58021013e046405e80bf014a337407b8cd700d6028431084a3098e33640c69087245900560cb8cf3093e008404f8119017a02fc0528cdd00aa03dc66b806b01f20284071801519d23afc14f8cf0802b065c67980a519ba188400a419781ee03ec07c8c53072a065c9fd86ec832f065c08c809f01ee03e43308ce5072a164c675818b004202f405f8cd70142038c1908385070e3b6467082cf0ff21eec905851519e1164e3318350872b065c08c866119ca03ec07c8c530c4e473a00ac18b0042027c08c80bd017e198467280a519ba03dc66b80a101c6126c2c98cf1002a08be0c69120802b01ac117801505fe0e522c9c05500d60a7e0cc8fc10f7e482a0cbc021013e046405e80bf0cc233940528cdd00aa03dc66b806b01f603e4050802918a61cec3a5874f0dda33c40cc819719d612742a78fc11102164a0c5c11901f603e40148c53031633a421386288317008404f8119014a337414f8cf322ce062a14fc0210232027c05e866119ca03ec07c8c530c4e0a7c66f86030d521ab43318ced19d6131c3408cd88c0703e407d86270052009c3a58b990dda099c30182db0c260a4a14fc0f701f250ba0cbc65f1c8d046608c857119da131c8f68cd882331984672811919c60c540cb41198922029466e805501ee335c03580a11f821e743df8883053e33cc08c84af096233a431090e50439046607b8cd700d6028424880a519ba01547e087bf053e33cc3cc883b015e198467280e3003633ac9058cf1096a33a431083b107ee102c1ca811900bd0a7e07184b909660a7c6784e4788b611542be856a98cf144c674466181ee0d5407c834c8c5703e407b84a5094633c475f8ce8814b505c052443b98a61c4c31540a5804e08d2050c0a1052a009c0528234853f482c67540a58142029467982a91fa502960508295004e3f3a050c2950042009c04f8cdd05320a7c6708cdf087602847d382668143337414f8cdf054a33941a380290042006c89182a719e6009c6298661014233c427c935f0a2a03f2050ccdd053e337c1538cf30cc633ac1528ce5068e335c14c8ce1004210ec8a98cd918ce33b405280a101c616fc2a7920b24f21f0221dccdd054e33cc2598ceb097233c46338ced053e337c14c8ce1054a3394071834719ae153c90587c110a210ec8338ce698cf0a9c679809f095a3eb25ccc74b0cc21bb24a6c02b003a25344fbc42708112536057840100c11f6e0c98e468eef337431891688ee333a4205843519de238446c45ab99ce33a41d5849500ae01dc2058571013e12c43578cf3098e336406c941b1f4a3ea41578cdd19be33943108191201246121fcc3f9102912de25b809f0562506c00c9300846301bc24b8571098e336404f812f1caa33942668ce101b208c2266c12f00aa064c14c877087f315142c741f78ae201542638cd9086a403467381f7081a33c44848e46878333740f08ce9243e1f6c3ea8f151082128c1538621025201542638cd91f8a0fec1fc8ce7001e01141e08cf1051a33b42b884110f3a45ac67743c1898e33640c98799017e0182164c2b11ead08b61518ee483ef131c66c868119d612c403b809f03ee338406c8fa50d5e33743108cf283ef186c0fb92b519b608fc6718cdd02ae019403180ad0eed07de2638cd922d608b40f882bf0c36131c66c868119d612542b8805718a607f416484cd19be07dc679862122d233720fbc0ad0962198c8d283c10e9207dc1498266859312c403b84950ae2015c04f80bd0b5633743108cf320420adc6728cdf07120b222d5c09f23ba0aec66f8cf300da09ac5cc428d851a50ca266c06d04d61fda146c0db0956045467484c719b2027c79b8cdb051a3384833942919ce02f47d283ab081e0ac466e8cf3289242ba146ce871e6e036c255811519d2027c67383ab081e16ac6758077017a338c0f884c719b2031c15f8cdb28be33540c787b1094633cc15d82b719ba337c146823f09991ec672783f48b5704546748ce7081e07c42638cd9018e036c037849b19c6517c66a818f2801133613589f6822b045400f8e93077b007c9808ce103e2131c66c80c7077633ac03783b319ce33b424488710926140c67785c3082613144a68859207a212a116d2b519b5045686f81150c6a337208bc09f052a0a740c54115896a144c66a850d21be186c629811719da04542b8862f0c5233cc1538e3b001a335c1a28ce48317506c6704115822e33b424c8114822f144c0888115a43233ca088c4c719b233540c7944f0459027e0c5811519ba1ec46768f4919d215c4088840b013e33c40d881b3035a33546728cd7224a0a94180806b022e1ff424c849319e633ac1dd90f70d1a16ac7544117813e33c40d88cd5098e33647a48ce9025e28ca04fc11108161ec467685711e9233a408a8cdd031602e40558497077a04a48a3805f19b6007c022840919ce186c209809f244e045a1dec111081602ac1de903319a90ef63d88ced092e131c66c8111081615c47a48ce9022a33741de81ab19ca0a941808ff50c3643dc675806f1e5d)) (q (ReplayFast.packedGroup 6 0x4ba2353c6a70ea1200e37e8f408ff71d841d183a116de1d4a0f8c49f03e11fe602792bf07d109b603c826d0d551f6634792ea813714bc434886d1e4a1f1c1fa80a3013606fa3e9c4a10b7a0fd49de852e827704ec7c9934d024d1efe25384528f3704c48028f172259011e0c2804703051dde0268f748ee301bc8e0474b8cee19cc62746818a761e6a330c68f0c5b1c3c5e2462b8b162bba301c59b02c916ae22490388b27180411a45918086018a140c2810c1115c60d98f048aa3097c14845318ce214c228bc6f31cf913365868a0d14de4b9c58744c78d1a452a25bc693203510ee3668e6e87f3129c23d845687ef01dc258914c8783136474a43bd8eda43221cac2d907410d4e37a870b0ece3bcca06832707424adc8d4432184f23f8417b431182ce0d441438180861750ac58042cf900650aa164c35729310a7e1e39420851b097c3364235889219b2118d487181908ae15e9150802b031c00a421f8e6a06220fbc1ab0aa107ce064904883e30eb489a41e780e2023c1ad41c1888641c20cbc47f22c9045e0568234822b0c0411541118b7e1642052c0bd004a1022050cf03046d027e030911118d5005614e8798801b0284676801519aa0034679809f19d2109c317921921ee00ac00f83bd19d618dc0318cf119ba08c489b409f801a33cc04f8ce103e202846768571098e336400a8cd5031e014c24a80a519de10d408881290f023d346738cdb081a04543cc883b03ce08bc66e823f03ed0456036890919be08fc3bb4111898e336400a8cd5014233b42b8809f19c207c40528cef086a12540c781150222500208ac09f19c207c400a8cd5014233b424a84c719b2063c2b880a519de10d400787b102231034673910b0f01029624a818f025e1044052800f2801003604f8ce103e202846768571098e336400a8cd5031e014c24c800d19d20444677812f241e3172088cce9014233b410f8cdd22ce065a052c12f08220a7a006c0a119da126404f8ce103e215c400a8cd5084e338c0888cdd014a01b4037806b19be33ac66b90f70c360032052c427002a335408a8cf1014a28ca08ac0a119da15c424c801519aa014c04f8ce103e2131c66c818f0f3e2214671811119ba109c2df927b08ba04541fc8cea822b027c67080a119da005466a84c719b244fc266878102ae33ba088cc530c6a50c40f9894d077e38bc11c409f898e3364a14809f19e60444671409f814233b42638cd9013e12dc1678ce90d0233aa088d06719ce03642638cd928520284676811700c23e1c9e5801f19de170c209811119d20454a1885df062104460508ced19de104c24c8571098e336400a8cd5031e0fbc34083ab0f6204442904117a0ce339c0508ced098e33642138ce90ee21a0467885ab19d5044667584b1022d0286a2280a10d5a33cc00a843301b63e1c030801f28620442050c1f1238e1ab46798433002a33542638cd901b63e1c1468cf1094a063c6748e93003a01147278ce71f8a0eac66e83fb0c3602847b44015802a33b421980db206500562638cd918a600540c98191031a33c46728cd70a261454674868119d612c469e856508a60d149044015898e336404f801519c20364a1481c1059e0b246798cf109621f620e0c4c719b233ac3408ce90a16070467742c98b0e0054670906719ce131c16484bd0616109c2859301077633bc2ef943108260c4651b903b19b90c2e24b801519c2419c67382c90ae233a420683ab106e0fd2167c4b30562506a0e0cceb084e131c66c84bd002a338483380d919ce122489f8e8b0fa5005600a809f18a607046748ce3084e0504a2f812700c602bc2888311003e18a20e0c1c119ce01142178ce30282018a164c4c719b216fc2e192bd19e1070624a84c719b215c420683ab0592141c67885bf03810b261d5840d098e336424a857119de170c0e0cce3098e336400a81411ea633941fa8389107a1f240e0429f831e1ec210fd10b043d08be24a840d1fd5087e21a84c719b21a04675849525620194806806303ce338405680af19ce007400f883f10760a742068237110621745f5861b20ed065e6748435032e3374316862119b648841e087d50ff63e341c38f7d19c5065e21a81970ff620ec88581e7892a01948068063015a339c00e840d075608dc30d83f6832f131c66c8f8d11a20e1c6728ce306261c8c0ab833e8317107c87b9053077e199a088c11119b904662f9861881f70ecc795402181c20b22006c00d068e339200ac01502ce335a00ac021002a056c014801b22464d52052c4c7022a04bc66c40a185fe08e200ac015014233cc15b80f7057a0292050c0150142338407b82af0556029607c83528143028466e8ce301f203ec0138319087608e2050c015015a006c05091671f7633a2050c0a5002a02ec07b8cd700d60284014811919e212940c58ce9059e131c66c8055238e1e743be927319be0ad44688ce48317471c3109227119104663158055238e029400a80f719ae01ac050879d0efa3c5408c8ce5098e234466c4119856a337c0f3921f18cd029607b822f19ad005607b8cd7053e33a400a819920d10056010809f023202f400a8cd90616065c6798e9b19c212640c580bf0cc233940528cdd01ee335c0358321043d00560cb8cf30c560052190c29f19d2046401482cf8c3627da00ac0f719ae063403580a10042) (q (ReplayFast.packedGroup 6 0x13e38787431f761d7473c94a10b0a1b7c36d878d116602f427180891dfe122c1da845b07d23fac8cf8347009d3ec6347825f1f6149ce45084dc9f6329d43a8465f8eba16647d8868f0cbe097c8528a750dc21d4283fc473222a41fc36f86d90db6008c459874316ee3fac8cf80bd068e3b52936c7070b3e14d469e511d9fc642925bfc75f16fd3ec633c93d2975b1a3c3ae8fb10ea21b8c370856b068e467a2ccc6770ce22eb2239c59909ea1c3c30184728cbf1a3c2cc911d0cbe3ec4371919f068e4bba81cc093220e493c78d8f31030d15062a081cf260d11e67cf87391f761c3c3ae868f0cc21d4493681b30d7e138c23c912b20713e7e8be868f0eba1b6436d811b1fd61d448cf92950d7e06cc15a8f9ea4db0b6c32691f11e0a48dc98d84b1275149963478ef0a0ff137c3ae8e790126437408d93bb22de41fa926d365146942363ae8b77211a4dea91ec641176d0b7e16f923381a6061253ad03914ea467a81fc5f9246e4cec40a84530056510a593c6e3164e454c81f4d3d9a7a3bc2916c6fd27c143162248e76a10342040b790c508920d1c4fb866b2042138c042928c9cc7097c731828ca41f483c3938bbca4431bac73b521f89723f6280dc75d203544ee89d92650059197e2bd85990dce1b842b4865f223948467f186eca41f5284907514b8d3a452a88ec5992239483e3958bb0a137426c1c5520b86fa1a943a94a758bfe4aaa2d4c5a914e947ce1b892b8a3db4bf4859825b227539d63958e749eff024c86182d305b6161488381871efe134c86e8443096208728eec3ab07a5471e33b8e2a9d93161c6ed45c79d92171a866c57b219947061aa90eaa35312541fa4e2b8e5638aa6f2cde51bbd46966ef8dc51bcb18846f25185a4ae1b9c8624abd83a22af28bcc26506a1013e02793588e8f097c867834f0dbe1ba417581b30e721d1c8524cd786d651bc66b516ba2d24bb241fc71122d50e0e1c18c628c5b20fc56c862ca2d703448b3c37b1fd5453602080609eff01cc9924e5d8e661cdc2ee4d0b8e660e9a24fc499094a127c72e47b184d6342a1eac46b006a10341d5822f272a0f520f4c043229a0184056915f03d23dfa007d401001e1ec267fc06900de33fa8a9c56309622c9a8a8c06d00d201bc690514d808607a4324821aa28f1bb489dc4fd227544fe0e78583030544ee27d802ca273126426551378086086a89ac5e7034e177269ec75f1a79449614684b321494486024821aa22313a435f50938c020974334506984be0a3a750c4b32125027e21394310c6a00ac04f80ad046d04560cd830125a6045253cc07525ed285e8348ea0822f045c03040f3808203ca3fac7f5142e08141038a78a21701141f5510389ea1472872d12321f119be05a844f0ada15bc81086e70cdd432637386669c0306bc0d18e011e393eae7fe8fab239942d63b0923297df097c8d842818cf20b0c1028280954b2a945f7867b15912a9633c8677154942be380858b1dd52086410838c92d71bc44b54f418cee2bba5a2c6771e812226444882303763bbc5a285c6a1370d5433050878672056283bc4b308a53dde1c68f771ecd41c63389364a0d3437c92f50518f8e1ebc7cd4d3d8eaa1b5c69e9178a09339848aa43278dd20c9a81ecc070ce2302a81dcb8b0cfe2e32150c2a505423832819c4330d7d406e3478c98a01316bc89c4d3d81be34f21b0c19f06c1339e3808ce68d031c4c340413b81de04ea08ac2a5022931760648c5c97d712645f54e65804e3992011c605004504de30281369ffb126c9264e4d88be39326edc76d1bb53fd624a92ce9fd71d7484d44858b9a12127f0d19d24793f4e16c828a9f9f04f49864fc5825a48127ddc70f270d3eb60349312959f1dac567497b8ed625ea360c72b0d812c562588b1490a719c44294fa58ec644ea7c9c3bb269d399600d8e6490af19c442b4aeda9422bb251fc679147d3e362bf90b49f0f193c10e4f83a42249fc9824f7d829634da7bac0c324d90d8615483609ed315947544f57825e3ff27a4c76927dd0ae615c823a9e831bbc3d08f85111e1b1c8f24f2b9f2e0a4a78bc80f06093c561a493192245108e21192189e071a549754ee586d6492a770c5ad20a13afe16c8f9718653abe7c2871b0d9a47ca74dd16906953a5697394391f053a2e8b48a009cab1db42c191030779393e2c18ee09c8f1bbc9b74ddb8b064eda6bbc1cf23cd34f6256822a99e71bc42f586771d5e4792678c5eb23c933be3b4933099db1da42c093f2872b1dac1ca435f847e0d7a675c7130a3d33a60a8806499cf17c433f862299cb1bc45da4ce38dea1c2499c86ec99c319240a34cdf809e0fa20fdc26503f533762c185e699b71d6c51b4327864e0ca415c80a0904320841824cd98dfe4f8266bc36b0ff71feca2e4cd58b524fda647c705060931ae3ee824298cf081c5774c538b524d72614c89709b9231e379872710ce231c9fe88230b7a0e325e2c03507a64c3c03e4aef8de62194398889910122bba5ccc679041a22544008aef9852182211ac2350dce4202099c053026528de1998a338a7a45ca25fced9097d27de7f1866c929b37146ed83011aed242621683e291a31fe424748c9831e06fa436c2bd036621b40c2816b25b606240b38073250e4234647810c90db15fc2c192da90d304c4896483f95b2318c5c948378c62) (ReplayFast.packedGroup 6 0x47b69db84db267d422e2998a1b16aa1dec5694ea98a662cba6ddc57f13e91dee2f68671040e226a35ccea9043914ce299943b0a661bdc2db86ff0e36235444685330e321dec35c81fd13ea315c2c28dba8d731dec38c833f0a6618ec35c8359047227d42b9857f24861bfc38d88d5111a234c45287291b764ecc3398a3b17a617c411384dd0ca238626ddcaf113762c04897864915d11dee299877b0c9216423bdc719067e14cc31d86b906b208e44fa857f24861dea35cc6f71cf21ae48614af7844e2b8a3bdca2717161dec1138e1893eb19249db488ba49e2ccc86e45338a662c0c29989f50dfe1c6c46b88291196398446688010e32222c068876915ee137c95c8c17234224cc2a5864c95ef1bfc39493d1172a4eca445c72916fe2bdc4458b958b3a4f3a57bc7292796222e89e94248a6704dc4fa824f0dfe1c6c46688950ce222b438c833f28522ba4505888b0a662e52445c6ff0e36233445686b113760f6c58086ff0e36233444a88ad0d623c2c46a888d11a622940dd888b0b96161c2f690c1043a36ec57990e915fa1c3c3ae86430ea24a6c57b4dbb878e117c697908b1b76021c12493a703b9093e37f871b119a22549308f0b115a19c4465880b10021ca49d993df049d392e394933293eb27d45c44b95a6124a1a4fac5ed0ce21bfc3f4ca271fa22b723bfc9f527c60814534477b96f210e45c246558a86330a2a5c58323d9093e01d90970bda1ca437f82e3234e08045ca92f1075e03a43bd87790fd21dfc2a5865521160a8c12745b18b62392a358c6710d61284e0278bbc8d63284c2f686b1286707f41e38e66a81b15e466c52b781924ada8f6c70f281934f63878d3ca38b47148f651118ed2444289cc0cb227110ee362843a8223125c088501f8192407a993c0c9264d393e3b68e4e8a83160c2a050098e1e4022a18c0d919d139960148e6499ff01ac67f435f85320d7a854c72921510d4e1988352a833124ca0c52d58cb24b523b8c0570ee118ae2ba862a9bef01c46fb497b9fc225ea188c2f3062114c6394853088771cb421d426d857e09b2960c0c7258107ce0c981f28223064c0884fdd852e3f72368c5770da1500e3799402a03f125480f532783264c9a613cc2715653e4e3848f92a85f51bca4554298bda3c2c9308ead078e07f45788e679e22399c78d4c279522149c5554c25984e30929acc3cb13b92bb657693591745450629689ec9eeb01a47ba48e391c6301a816c37f06fa450256cd02d0b5e2b62a10c33d0a663952a0fca490af228eaa0bc16b21f150362998d3ca8032d4c29589c2859b0e2416653fd809a060207ec6e70dd21b8407e81b1035e1d527eac5b11fa94fde37f86fd16d130ee9e18c3aa7e719dc5ea53ef82da4fbc2b686eb15b54fbe0b6856ea7b73e9c14193fea7a70cf47dd84e10156074458853cf97a215dc5fe43fd87fa12ea631c37f18c5076e3a781daa7974b446034c7998f227921edc3db16014f1e5a9857916854ef601484f71da5456e0e3915b07494eee026802c96e32dc45568675182518b616c862ca39f2b648e753b7a8b6051a9c3c0d5051d4dfe5a8857716854d662bb8bb0934714b44f243a3a6b2268a0a4c149029e0e8a9bdc57715514dbe024804d03112f2e1c0869b17954d662968a34a6ab06cc2d950d5a1aa08729a7c719028d4d1627184d301794ce607f90a6a66319cc21c93daa64b19f45e54bf38cee19c45f950a7a14e49aa882c67722093a6e1758e9a8af715ec39c4e9b9d360caa644c4e5191114fe8b4915f051507660ec853ea63f3b64a2953198b4e0282636c4f518d94c4e4fe8a0ca62302ac05785b2a61f135427380bc9793016c05e4ba986ee0de405e4599975216645e4512185164484147530d89ae02f2983c11b1e392ea62cc867317512df637d85750b162df2853d0a724694bde8c984b925d547ce19791f29a7b167c69e52ef86f649aa969c4b913cd4b462bc8bd09e131c9c78452cf8e4e1ca462752bd86de02f295cd389268a283a2fdc4f70bf540e62c29038a56f04ac98f52798ed2137c2c085e69f9719c47e5524d812616140c252458b16491291ec76d03aa0e928ddc76d237539560ea919d1caa376a764cec924dd462634f86a10179427e1478eab224141fe37891889f630814a03480385c6200a7a1c70f0eba3ec27a0c70f213d3bf61aa92008caf224c44f86569c9716bc05e4ce599ca34be725846108be34ba725ce3f08d634c2672cd331c96119472046a78e1e16bc3534b7fa7ba469c0fe80ff220e4f1c8614af995f22c1a291c1af0a4506ae0d5947683b71d842d2847903b62e4a543c36b28de2b3c0e3924b167d11e616e876108f1197e35a8f428c5b0daca37876128a613867dd862c88f33b645c984e088e7376c23c85a51f71013e3ae8bb508e61bd451a804f15d2081c73c920f150e3d045d1404f88e6013c29287070e861bd44a985830d6e11e62c18b7e88e72ed45dd8ae9249a2ed45dd8ae908e61d7433c8671152211e45dc4473974619dc926404f8eba013c37a8e7908e6013c5da8ce5241e2a1c5d186770f42223c51a9279247911ce703804f99ca2ed45dd8efd119a11cc027920f150e4f3a239cbb517763bf4467895319ca41fc4a98ba30cbe38ac2398bb09dfb1c7c77e8b3b15822eda95ac6f524a14a6e33e84dca4f3440477fc20715d1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56490e417d82fa0e922cac5f70c31154e15988372361152e334866b00ee3f8a2a4cf7322520e920e1c0c10385136606d8064871f477c194429f8fba091a09ac7b7026904068558046807704045ac829f00760e3c38c84d8871f00ec14f833b0076040414f838f0a6e073c9bf85730b2a0e8e3b485e0853f0a7c1d1872f02022d545699365143514cea198f0a87470e3c14fc533053d0e3e080872916aa2b4c3388c6714350a7e08093c7053e1ca40808b430ce604049f086fd25410a7e08093c702020a7c39487190dde1e84467871d26661bf41c7864316ad0a7e3388673169104061d1943b053e040401d8b0707460b8c37f8ef901fe1c744668801119e073c91a89b90dde4dac0118aa31576525c71543a381a20a7e08086ff053e1c7446688d7100220a41d18b7f160d0e8e0808bd5007615240808719074613644d643a38a9200ec08086ff0e3a233440083a3227e1bfc38e88cf0dde38ac0b58c008a93152401d8101053e1bfc38e88cd10020e8c465880b160e152c171898f0c76310452e83491ede311a2a5c5490076040414f86ff0e3a233440083a31196398438c8979069236ec6109397180115260808bd50202302c08089ad0af21bfc9f0949d294228e21e1c57f02d60f0a14fcb8d02031c64080844b053d13ce10e84f526510a7e01d810109e6040414f86ff0e3a235c41488cd10022dfc58186710e3a233445688950bda4514a1992608a671c64225429f853e040401d84f38676034214fc719053e0404225c58513e90a7e080803b0dfe0cec38e88cd171222b444a87190d623c2c14f90b0867714dc19d43dd8be219fc26e410188960f74080803b0ed21bfc38e88cb1cc2233c29b81cf0b0645d469e85e10b0e165498186ef180a44f47158bd889b31bdc7f38475028d0f761ee844b82021c642c193b7020211d401d43dd820200ec9e287290b06073c29b87690bc216542258cd8849f0f2c5ba4101807604a4080824f0dfe1c7446787190dde2f3c3398e2b1b762fea127c03b0252093c080852707ba19245d143dd8e5219cca0641018e520f749e18cd907b6040460343dd8e5244f466c83db02024b42127c0d10076093c38f88cd10021ca437f87190c924edc0a385731f0a19cc5788c57234e07f407f91950691093e394913d19b20f6c12793ca86933eec631870f0e860f0410982110dee3e9c81380bd09e2021c2fa945503020d2414743c1a32a3e9c7d180bc8677073c93c403b80762d6401d833b13d10e8e2a98b06867714cc295852d007614945c68bb912f2302c2a5858318420d5c5f081b721c100ee19d803b13850cee299852d00761c64597940116760cec1d186750ce629f45a184e525350e8e49b854b16ba391c1d1863f16ad0e8e7b388cb1cc22334456867f27b250b446284370a9241949d7433b807614cca0089370a962d745aa86711c8e2d545698ca3143500ee01d80d128760cec4f2810113750cee299852d0076149438c80d10b060cec1d189531a7a051a1d1c71b0a6600ec37f871d11963984068858306760e8c33a872927c2160c37f871d1196202c46688010a6614942ce91b91a7a13641ee8fe9078113662799275234e04b451443a38a4a3ba448d8d3d156a4e2433f863f155d0cee01d85330dfe14b419d8a91176a39ac1d1433b8a661bfc01d871b16e203442c187290a4a4f8419d896509b21b5c29986ff0e3a235c41488cd1002008c60b8b0323aa04c48d34965972a4dac279caf10aee167457f433ba53e2ab4011859d04034dec54c41018dfe1c744668801234e315c465880b05c64bc4100403b807626ec4d0803b0dfe1c744668801234e0b8c9ee88cb10164bc410089e50dee4a1c0804201806e1c7446688ad0e521bbc2f69097228a080446180e9075e3fcc896410193761bfc38e88d710522334400872916fe27743398cd90af2278a01dc03b0dee14cc4d086ff0e3a233c46688011196202c46b8829250e14ac3778b01234e2dfc0968dbf145219cc7158c0f29422fea01dc53313421c6419d803b0a5a1bfc38e88cd10020404574928703a6469a080c58323721bfc38e88cb1cc223344568101160616742a586710bda45147378aff16160f1c0fe93031cce161c5788f87250e10e465f41018dfe1c7446b88291196202c46688010e52469c5bf812d227a28a466c859d0a9649d201dc52b0dfe1c7446b8829119a200439486ef18f22c0481e896712ca17b48a28e6f05c6469c5bf8cd90076080446181011b7e15dc27949a193921c6e299852b0dfe289c56e8b87269650ec5c445338a662d6429989e913421bfc38d88cd100214cc5838ab12856293a4dcca5f28562b1a4d0c53313422c1a4d6d3f3182526864d086ff0e36235c41488d5111a2334400853316fe26b4a1d864918162ee48978bd4935b1bfc38d88cd100214cc609877b149d26862998b8c8ef7081c9ee45338a6628644d0877b135a2cd454089c48ef714cc50c89a10e521c643bd89c52876490c9998673138216148f6477b8ef626e259ac67517812866725853314322a0637b85b69433286439088cd11a622547b58b35125e498454082c3048d2cd651089f326d6281a50cca1915a21dec59a4e4ba1163aa439088d5111a14cc38c943b2486392c3398b530376172c25e8b432537161499f93b69c971c64299908b2876392c921c573278e) (ReplayFast.packedGroup 6 0x19ec55f49b98cee2d141e589b893db0f2c5db49cda6b227323afc75f1a59277630289f483f718040fd48378bfe20da4bac7292661227e346903e8fb703243ed489b875a50623f8c699159d11ce8ce84728e9726c489d466f815e19ba303c0731e2911be0698df687731d843f841499c9e05241dc43738e1e4de20ecc1d906e64bdc97587d9150e464a1b9c8bf03b21d8438c846f05b23e244ba83a106ea0dcc5c98db5154e1c34326446f88de034432f81d888df11bc0ec44e58ec20dac12b924b1d82420c34c8b7f26450ff676c92cc86df1a7477841d983b2297c1fe84e5117e0dbc2f4ca5317b2081c3a58c210bda498444d8e6f11261bfc44f8b5d154244241b282eb04923b2c32d89ed0a562fa21b7c3fd117e305a0ecc1d9117e1c648ce81d51fa60dbc8b8924b068e160c55e90a309a2393c2558dda8aab0d9419e4549a79e4f821fec3fd03b23f4c4ba84e514da0b643b58f67119639844668895117e3c2c95d825b04ae17042a48555287e17a45be852b13b917a65ee93411479155644a8c0b268229222a4c76b1f120b647b388cd1002225437d8719039a399c925854916920d541b488c50cfa1afc98790010c9a15542f492fe8aab3f448b1860687fb0764619808d12ea29b47e982d90ed622fc78592bb04b6095c8e483fd18f2301c7b388cb1cc22df45fe43fd8ed63e2416c8719039a399c925854906aa0da4268926f118a161c33e84f1005210141fe85550c992d2e146912508a52d26338867714821dec5a54697865e0d941ca44e596922c2a1b7c1d50eda0b64272917124960cf41b6836f0782193434b84d70d7d2d260ec8b491ece233444a88d305b2297c5838fcb0cfe2c143218af11d5a2ba25bed25927ca2df252fca5f03b129b67e982d914da48f41aa82b506de49bc1e0858709ae4aba5b6c67d1f2113962c1919d03aa1394925934312ea40849914b49917e2c0a536c58303aa1c647e9924b22e20d541a3833d21463b2252fc2d9257521ae21d8a5f27c107664358eb703b121ae0ec88bf10d638c46238ee9169121ae5368c471ece233444a886b25ce30da0ecc8bf182e076445f89651c8e2a849e74af58e3219320ecc8bf1f0a22fc0ec8eb716d9076645f81d91df23d9c46688011ee63d9c46688011df22ab46dd8af483b3076445f8f8594a6311e52589fb1c62282a5b6cb2516da311c56541d983b222fc60b8eb7956a4dac585486b912a2e6443541d9917e3d9c46688951d6e3e14718886b0b061c640ec942090d72bc44358ae89f0b3d9c466880116aa50ac5814eb79ece23344008aad1d6e2d269b28a6c96472c8c1fa4af595ea50ac5a44f739d6e391a78bc29d24f5309e38c94951c62309a1d0c3a5232e0e82785c16b1f1a48c42c386df218e49ba766cecd11b13be69e58ca307b53ba645f89649d6f19e45fb86771d6d200e10388029d6f1dec53546398c72301a5f0c89524de2f8273fc2bd07493286227821c98733b6426883a0936301cc03b856c926f328449b89b0917f18ec3248c39269e22fc38c8e7f06823aa2757c71122cd3aae33e90ac9d531c441bd916b286d39fe1bd8e9a9cd7454c3334b27964e199a733c32f039a0e9a193c6e7064d22fe3248c39269e22fc35792ea9ad3178c27f85e69a6f144473848bf8e3222fc14986f70ed635a467048bf9a6e22fc0684c41865e46ea61ccc41187200ec725c62d1b7d31066208d3701a131066df88bf188204626dfc71919c136ee33d8e469a6f1c6469b4d699fe23b9269bc6f71fce338261cc7190be60464670875d1a6d22fe38c85f302321bdc3b58ce124621a3c61c866726464f3445f4d378d1e199c1da92ac99b308748e148bf86d622fa65fc14b0679313634791b08cbf0dac33044798eda11e469685a50cbd311e1018c5698831a3c3ae8c991881310e05c910e977b45045de4c41a19630e435f8745242530e63568e7f21952fde33b867914f52f8660e8c1714a64b9c55a4bc1810e4df2287c71121a6143c1964b959fd23af41474b7f895a12ac3ab43fda61e0ff24bfc443017909ee13d897f2931195e32b92608e9b1d343a7908c96e33aac82f46a38d4a1a8c05e4b358af22a62563d3c118992aee102891a956317b47fc9272954f0dcc1ba930f264507d611c82b303ea467a551c2151d452a7627a939892a7254c5dd4a838cd219ac2ff84528a1f13e42878f530ea92a0686781770aa122fe2299315117d14de2cf8537188529fe25b866893d32a9c4f446598cb2404a53ec02d08a227da52fc6c71235188e2f586228cb31b9c32c4a5d8cee1cc251cc6770cf22a7250cd42d0cfe3fe447749f5a7822fda4f4cbf10cf62b2a4f1c7270e5630e24efc6770cf22a0a4e2c6f12715270e96490f9035e0d324e0c34b27fe0e124d6ceb7135926e63628eae935b34dc2f349a182d615fc27d84510add263e0d292fa817702ec9cd46e3983e306c33f8c22878b1b8c37083c492f33d5429047418e061d0478b88f092cf2ed49c18c1492cb259433b86791531254e4a98c1492cb2ab433d8bd092a70f2c5eb49378cf2277a48dc6f1274122fe35187568fe31c3c35187f08a471b9437581b30a4521c68099186906f111c33647dd889e41aa389c3cb153118e61e58bce8aab1c4c2aa86388f6f03247e6471b8bf217ee53f85fb00591b5e43888bf1ad11ac601483e88b3b)) (q (ReplayFast.packedGroup 6 0x29860c880c120dd280e3ec835319c1265e5018a61132e4dcc53b4a6194c2265c5644aa3a51a2a8c98847258eca1c927c2c73128824f827b9c703060a416c45d4241844e50ac16182409e2b160c9364b5d84be0b64024cfd320d244849708b49009207bc17881ed13ee44945ae922a9e172d245a5480786aa201c8904ef981ae3a3277ac64719c13ba61a6909d258a087267bccf70602346a765c05700de126c3cc4ec9853208fc93b435f83c20d7c11f93a281e306240c280f102190f661ec93e315c2080c5454ec18a3e148427a93109d7f10bc3c04ebb8a72019403180ab0036049a75bcaad282a2c0a57cc5fd15f13ab60ed803a8a1b143431449f5947227d2755c4d106993aa686c8c529d4705ac9188e6f8dbe0d424bac57712e92ebe35d848e8c07180ca0b43d5919a232c43a8e61175d08be11788391ce6418c10283d484f70b0c13d46b180361ac2733d20908a537de056902e9aef0ae497487b499bf385c2508e1e987345a48ef834a8bef17dc1088618966b480c2444acf85de4d5a4fed345091527b63798b0293931bc488249ab95823aa24cec3c723c1221e2ba8a469027081ca49477fa62627f41028a6e8e3714a44e443238e161bd498c83228b4f169c4ce820713550d4e175836506a51aa60e68ace8d0317fc50b4655966a2aaa31bc9ed17a517a6175837b2139169e106888689c7048497583711026435c2d386372641134e38c94950d022c12246c0e12619111e2218ba887fb0ff401143d98c0a1dfa1ccd1890cd10e16812848a867f4e548ee42df84ba1d2a0fdc25b28d9079e00c802507d2123205bc0b701721aa20e2c75d0d1e45bc7f5875103664d1202ec1db0076161402e809320d2046c169904124aa2fa437490a480bb1c640ed803b00ba137c26d84d309c6079c2848585038a0cfc2f481fa83cf079c92841fb89b6137c32a86b6838b138c26f85850d5a1adc36d8475038a1d7a0f3c6610dbe40b202ec1db00761c64302805d0ed2468419c8217250e0e6436f86db271a184493289c3138231dc1598cab03ce32e4180892f140e08344f941e781760e1456d91fa80bb076c38c803b0c0a07ec02e864d246e110c34692c32636099416f858507b2079c3c0848e87b34c6c132868d0a122fb41a183472266478c02386bf0e661c6a02ec1fb03b600ec16f8dbb07b2076c284803b00ba22d21ecc44707b2316a02ec1db17da01720fdc6050e32076c01d82df0a1230e432681db00760b7c2848c391b7607ea61cc5f926361a3491b8475241a110c81341fb8c0a085c0ed850900760f7c27888b522460ae40fd4b118e32181432642df8b0a1d748b79251216e198436d904f233e482c1a382de88eb161461c43998ed235dc0e78475234216149438399159e337c36f86db162202246fb4e63808a0fa26fbcadb096d376e2c2808f265d36ee2c2808f265934b612c91d899bf1614751848f20da111c66f4ced82ce0d4265fc4470059314e62983fc98b32e142ba8b8687fb431437383fc98732b3c1cc8b10984f2244580474b8afe05a43a543df888e0f642ff83fe877b16143b090b719ad0e660b3810903050e5e8c58761216e3aec36f82238ec20dac45983df28ba4b4c3a941db844616140ed83bd184e0e641cb91d9218639e41a381eb0eee41ca613c3bd039a076c38c833d07290ef611183bd03b52f8e95f90a127390ef60498585030a0b64925834723b1076e0ed83bd01a12f861038b0696234b0c334826500592b3e0858a0492ff26ec2958b008ebf19a4333920d12fd0ff62c2844924ae4d740b593ef243d0ef611187190ed63b3c80983bd038e07340e8833d096e316461c43bd8ed63b3c80983bd06d20ff40578089162232fc95243fd86d2404c26884b718b10ef62c290bd0dbe1dac1d0834d05ba058c3b58ecf202612dc62c84be83b746740ea82230b0a181426f927919da149456781db0e420ef446641db8ebe168c0ed83fc959f024c925886d26450ef609b81d50eda33b42c287390dbe2b6c19d8587233a075438c833d077a2c441aa933b17c111ce56782d108e52d260159346959f075485a48b597c60d6a2f7d2c9024e0bcc1a645e98e32309c78942238c0a088c112c62d188d088e3b587190c0a34b416c8acf03b20e840fe83551b76088c2f48b0a84471bec7b388c524de233446584a5112a20044059261149e2c1c5ac8b4905c64d449c294071cde183c9788307044a088c01c80e50bde1a1c45a89770ee936ee38c8d2d05b21dac1d081d90c0a46bc2c181d526de3afc0438dbb09ae13426ddd32320424aba567c6051a5a46bc16c876b0e3207641d08acf1b7619346ed869109a1376e8d7932309aa13426ddc25f039134b63028c47842e076255dc679157508ae11591e30cd120de3788679041a39a2048c25f0aa20244045883700e2448ca1793ff205a1a8c221866a88df097c95d8551106e01c40489123285e02ec237460784be20dc7c8909d069e41043034c2189be1da434686bf023644525f4c25f13812f8e132942e97bb161c8c244e59fa613946194bafa4b23aac8ed4b7f88920a3473186e721012d7612f909d224a445c2684b4593fa17f2593d1012092224a567d31b04be085a55fc75d22dd2a9e17881fa950f1b9c5934a5f85d6297a536c04f175d297e84e8ef5257528f61aa8f909373149c4dc49f597c6) (q (ReplayFast.packedGroup 6 0x142c28190f71b02387c06c80cf01ae38646978d1d00a6383c68d8db10b821e2c415887d03e6393408882970c9e1cec7e48e0c84fb0c3c2058e210c4e387c13e8e150a163604029819d0d951fce05491228d97036c70d8499017e036406780d71c1e346c6d8829d00d23cec365427d8c4e387c06d8e1b093202fc06c80cf01ae383c68d8db108d617042df827c8c4f140c187c40b01b6386c05f8e1701b2033c06b8057092a10347078d1b1b62385403486cb0f1639cc22d8e21053a1e5c0f9830e88b70364707805701b6386c24a80d71b62033c68d80690d961e2c9608e130f26218c41587e51ce6011405f87f3110e387c22d8e191ffa151474f92da88b7036470780d71b62033c68d80692582384c05f8cab076a189c706829708b61e5c6e2818f1e9a050c6c0488781b2383c0678d1b008a036c70d80d71b621b2c3c587e50fe61e4c4318495017e16fc26446278cc60d0c9ba8627242d116e01987e500d2036c70d80af052e444c46d81f30c9e364470f856508b51fce06d8e1b015e11742308e19076a3a8422a83e71c1a193c30b91131b891b2e02285c10cab117423090ed1c31170603f92851b8a35640a68f4c89a703ec70b43db8d5a38821cbc3471c190c3e0c78e1f05a3141c6c0423184620e5c1ed42318b82528c118830f18b20b442698c268b8308f41ed451b8a4a1c6466a88b326ed134e10182c309a61c74365944d100a3dac12344d384062b0c46b43db85a2507c269820307b5134e1ed82d1061e28aca0f85c10e5e134c9e3827b85d605ac935835106aa092413d44d385a20c3c515941f05861704397942b200e20141aa87f302d62ca41a7430f89a60c3c1cbc2d104d22c6a187d4a30ae60c3c87d8230861f309c168820304d2315c1b0936c85a3224416882310a36112c44388e285a319541878573072e05ac2b988bd0a361954187924d157a22e44bf82d104ae47624bfc3f720f2437245cc57321712246187857321f5146e18784d38ae643cc28d85c11542076c9e393cb117e07f462b83da861f27bc32a84d30a36170444892ef24d62d041aa926f0b0e42cc45c830e9167149466a92d91add224626985c113de146c32a85730076183e0b58a7689a727bc32a8c3d09a608c45c7860f16b62c24629816b21ce2b2460f460f93de134c32a8b8f187230f2269c8b313de195461e8093089615cc02e91af09a6183c0fe90c3023625fc443c72f1339183e39785fd0c1e2242269c72f09a6309c9b2888689a7112c8d780930ae6134c0fe90c3023625fe1c2844118da3e9a269c72f0bfa501c269897e8c1f1c84736860e916727bc32a8c3d116601745ad8b8f046230f4629816b21ce2c246228ac9a49a03fc42b81b7234e07f440090c3104640c2459c9ef0caa30f44598c39171d22ce4f78655116630f24cecc2726ca528a459c2eb2052267412b825b15f24944a1e88b30236059c9a28ac921852be64ce825f012615cc57c81fd21860b6c08d8385043a3ba456d84b122552be639785fd160126763978f1106a207f40b585fd184d183e397860f133a2be2269c4f50242134a61ec44b1712305461e844b11c605ac977926b249a305c1aa81b71eed30f62258c1511c6314c01d4c399612146c118816b21ce49ac92680ff06aa06dc1c6882310020bf45b9c20714a119569b38b1b0ca918fe31f81469637314c0684a2b94562e1a564cddb11150b7e149828b011a0b7a561c2c30fc6091a53ec3752699112e323844a94ef1d1c8604a61a5c241048128ddb223927b637486610686467a4bdc25b04ca008a45cd41125f922de12b828e87930f246dd888a82df05bc53e486d8cf61bcc3d048378dee10fa40ec0d1249605d485e48198e4e345a3b2c0d719d10c6e3b285df1cba4e4c748831b10320c5429048198eca39742ef831b1d221c1c28c852109f23f92234c647009d119e382870116e50c6e90c91730e1200a427b851d027e068c18d81268497159495541bd8f22119c234849d00de030477b8fc1037a07fc12590d11cd11a2694384ea8bcb1bc44f644bf9d4a21b2248d02100e221b21b0c0d106bb44242f286630cca4ec450182170fb21dac131826504920bac3c693d506ca0d4c327838705fe2a840b184bf09224a5425784b10886129c15f81d9255e278c4cb8231103a1a241ae8e0b1c120d846d746899b4237b46f583618b7e2c6c561883718790d761548689116e20641ae8361032236b2344c2a90d121a1c39e861b1bfe30e43108dce903b45740ba8c9b217912fe25f881783a202f22f2c76b05d61e349ea836502c61794348931f096d1796884826505d648dc61c83650ed64f540b38aa12762280c10b87d904921e341a9864f070e0bfc33386db0dc23b3c7f18739250e0cb40ec802f02f605e44bd8175132e2a9424883a50bca37447018def1a3236bc02a82a500de29822f2c2bf0922278c2e08ec5070e29dc40b8dc71a1a36846f48055054e03042f28ded032645643c58e691ded17962f285130c9a37ac40e8de6902f0e1c154881706ba0d840c88dad1a02369c2f285130c9a36a46d2881d881641ea40bc2a90922205c40e881b1ce622e434486870e7a2b246e58d071b9e367c94285e508c23732564c2a9092201543108df900de2b246d685131b492b260c8879d0192030435d8d1294ef353c6aa8d4d001a3524154806f00aa) (ReplayFast.packedGroup 6 0x3de46c0445b9c2e015c09c8d590146001470f8cdf03261e5c94982951b0206a4799442d894e001465584310d11106e09c8d5901ce028c896831d1c290fd609c8d5908ba11ec9428d1a873f04e46ac87bd1f790cfe05182b1057a383c7d78e12863b0ed40228429251d0bb680587a2858347bca05912c852f48146c0427d884a054c03241f3831e232408987c2831b388414e8e0e8273063421981388387106c70b418d91da070c70a818d1c3a386c09c840b014600146d8841d0f72385c6c08495031e044c42c8c5c82273c943d583f50026044a0e1c1c311da36c20e1c00503861ee46c041c3831e386c0c68e1d014640143e28e73201e346c0bb90511b21063609c853b000a23a20a6d22f200104e6002914c81c73fd401a846b067d028e0518e1b0866038a051c0a302523fa2088c34725d9028e0518e150252001495940f5818a503c03e40a38146346a071c129006502fe14b882c814704a40028065086a109c70e92411c2d02062358bc480ff3fa468d403380ca0016365807f1c3e035c6d8819301b6386c2df849704fa02fc0348005098a216c42c885f1ce61f2499381bf00fa04a4000803303e6371475e8e0f05820202002c0db1c3611ac70a800501b6386c057845d08c2484c70c40058a8a18a40678d1b01b6386c03f8e1f092e001413e80bf015616fc0c980f51c26038c6c081111c2a163c43f88850f5e1f2c7bc81bf1ab204bc0518e1c822311ac5ff900e81eb01fc70f80db1c3603d49938389105503d603f8e1f01b6386c13e8ecc81c703e40c9831d024e163c09488850f9606fa051c42d029a47aa03fc0f50146385406d8e1b017e033c06b80e31a3636c470b85030a2638746c085c300fe1e443e488c881eb035c6d880e31c2e140c2898e1d025e3602071c0a31c2a033c68d803501b6386c2358ff5107239cc27f40a381b6386c0518499092a134c71040a38146387428185071b02038c70b827d017e036406b842d1c1e36c40c7800f053a116c71040a38146149400286e50dd602a402280f50a3e0ecc89140f5819e346c02280050dca1bac13e80db1c3602a418e80f90a263b4c70b81391ab200c483d8e19076a448a051c6291c2609f405f81b7032203640228e0f073e0a6c0518e1d0a06141c70b8d81001e038e094900c814703647078389053606440678d1b00d2001413e80db1c3602ac05485c3014604a4098812f1ab236042898fb51c2e0bb402b83a91645028e03481c31282016c47c407f81b6403c70d4005819e346c06d8e1b01c6385423580051c2e01fc70e80d71b62170c07a827d017e403c3c887930f92218c26280a3200a04bc075c5131b01038e0028e1701ea02bc65583b3083a1432002c0cf1a36035c6d8807f1c3a03d406d8e1b015232ac0888e15008a001422e84611c320ed48a992f3262a092c2a28d91031a14140b080e301d6484428a8d808a0b1f044318c5c800b036c70d849501ae36c403f8e1d04fa407c42e885b107639cc00284ff819e346c05f807c8223035c6d880cf1a36036c70d846b11c2407a03fc0f50222385c0678d1b00fe385406d8e1b08d6035c6d880d91c1e09f427f8e2117d6216c73985c089ff015c06d8e1b092a11ac2828e1304fa02fc27f92db0b6a0c3e18784c48a0b035c6d880d91c1e01a413e80db1c3602fc14d81911f4113fe06d8e1b08d6125402b827d0a8a13fc6c885651f56386227fc03501b6386c23580d71b62036470788db053612fc709407f819e346c06d8e1b008a10b432a80d91c1e033c68d80db1c36044470b849504fa02fc27f8dc5281e01fa27fc0f5195610b4022850509fe1bb430a9014861f217441d8ff4852f3c947fa41118a0603d607a80db1c36387c2df862881eb387c07a8e17019e346c314806900ae036c70d827d0fb6044406d8e1b092e09f406c8e0f052e3834288885d10b620ec739830f239a3862187c0db1c3602fc0568663061e01fc6e2909904d20202187c45d08d63a841da8e14822338841878e0f01ba36c402b827d01b6386c31388d910ba21643f9887d0d0a04423f9c27d1076504a313cdb100d2036c70d827d0fb50c3e034805701b6386c13e829d0fb618a207ac6cb1c3e036c70d849701ea1e4c431851081eb387c18786271c320eec05480d901ae383c6d8829d052e38847068ea10cc611743e8807f250a15f46e28d5901ea07ac9dd462781b6386c24b87f310b639cc313882b81b2383a313c0db1c360a7471080cf1a36403c31347f384fa036c70d80bf098a118468d80d32846383a187c30f0d97033c68d451184fa036c70d80bf09950c3e06d8e1b1c3e125c13e80bf00d214446c08053033a0c3a288c5110c53035c6d8462781f63852288ce1f032601a406d8e1b092e09f405f8511061f212c05388590a8a131422e8461061d14460db827d01b6109c4ab850b0bbd09f606d8e1b015e32ac205827d1c3a104c2088e151c2e036406780d7076603ec7078d1b1b6238842e1829d0fe6387c36581930c52189c28880531b011fce06d8e1b04fa387406c8e0f0822385c2098e1501f6388414e849901ae36c42e180cf1a3601a405f85131b02014c097818f1e3d1b2e06d8e1b04fa38742098e15008a104470b83b30fe5189e06d8e1b092e01a405f927b014e11742308545061f205470c427d861e102c06d8e1b015e09f407d862f1c2a)))) (q (q (ReplayFast.packedGroup 6 0xbc025807f802601fa05fc00f000a3a940d9912b23a1012e70f802f001e38642818e170936015c03781391ab2001425585d109d6117402586bb0d5a383c71080c7053a1e5c739928500fd0206060807fa406346a025c18f05a100be2818e17001e386409c8d590816141c8e680f71b01003e0078d1b00fe36c4009802f07ea10b2007c0bf08f6386c03f8db1001e387c2df8497019211740408fda801f003c70b8503005d003e09c807f001e02fc2408182801f03d407180bf08f6386c0258e15081a125403f8db1019200bc03b80a3000a06b405e82950a0e36040c7800e81eb02fc23d8e1b00963854206849500fe36c4064845d1c3e16fc18740e3817e11ec70d807f1b62032405184b101c502fe05f8e1b00fe36c40258e15005e04e46ac80f50a06141c70b8d81092a103480e80f79d6a3de207ac07f1b6202fc70d80c90146038e70f81930b7e06fc04087c2817f10b4017407f805e054c03f4081809638540178f250f563fd40408e1680ff01fc017801302a6418204dc40d092a4a443d988412039012e017804b0336346a017c0e31a3600fc07a802f1c2a11fc20e90ec805f03d41dd84af013636440178e1f033204e46ac80e701c6346c70e80a3225a1e8c3d587951f8a05846c0854508a611ec70d879b017d03d60178e1f1c3a385c09c8d590136364407380e31a36028c160804b1c2902fe7ac8db0805f03d405f855d0ac6026c0718d1b02723564002802f0072385423f916525e64b543a340f58272356404d8d9101ce028c94080bf0a8a04e46ac809b1b22039c0af40bf8962026c6c880e31a36387409c8d590146001490a8e15007203dc6d883f701ea1f441fc84571c2e386c22e80bf1ed903de07392811f7903d632781391ab2038c68d84b1242a385401c809b1b22039c03b80a3000a0a541318e0d020a1e8c3f2902b01ee094c70981df03c609a48108dc52362086204dc0f51c3638740718d1b0342387c2588565242a385409c8d590072026c6c081731b62170c95b40f78c9e0a5413182551c19026e0718d1b0342387c0b98db10aca03dc25892151c2a06b40028077017a03d470d8e1d007e026c22e82511ed2098c45a90210a95094620981391ab200e41d483bb07a6385c125c83110ba407a04dc0e31a36387407a8e1b0342387c0b98db10b86159425892151c2a104c05192ab240e0ea404d8e16834303d470d80e31a36387405185bb02e636c40c980c9037e1f2c43181a11c2a116c46c41a1819216ec0518193037e1f2c431841311b103d60d08567195600140718d1b01ea05940028f33034232ac00280e31a3603d470f847b094e387403b817302d236c40c9824b08aa193c14a803f08c600b4134825903be424c70682511e460cfa125c5bd01460ea41da83bb1c2a385c207809a834332ac00280e31a3603d470f847b094e38740519215102a114c0b98e151c2e0ea46d8840f0fa503d623d80770aca06b412583f9003e17fc04a90a50ba61a8c7aa40e38272001403c80e31b6203d40098e1f034236440d68f330aca129c952845704c641b453a92c48343038c6d88013073e1e9c20d40e382723564051800501c60eec00984211d060a5c2128d8103423644176930483431f442fc807703423cc4131839881c7038c70a831d0025038e70b8e1d08ee017c6c081391ab206dc0518ca9195a0eac207846b01c611b4009922309460f6a02fce1d0146001409e805f008a4f9c70a44778866004a236c031107220f4417886f07a614bc2bc846d1dd911ae7e28eb523dd109609e803281eb04e46ac80311c3a028c0028cab0182064c2de9017002606fc22e831d0f8e385441d91ef1c2e108407a42979956001407a8477077612bc75c90f700f213d414b91031c3e38745bd86410c7635bc4b393f500ba30342de813d1b610a5e2a281391ab2028c28985651b0236440ca8f8281eb12bc40a90cd09d503167fd8d1a8103140c1158e1e8027386c06281391ab200c405182971c3a03d470a8413201e02043c78013224d0fae289815881eb03d41f2c005259503d614b8e1d1c3604e46ac80311c2e104424a80f508ba118470c83b5008a4f2488542979c36031409c8d5900620f9470b82971c2a3a64806819b1b62050c70c8d8108c23de483a807c852f125414b43e5818a04e46ac8031084a140c70f822b0f5a39cc807807d1c2a11740228ffe852f11ac20680f4845704e46ac80a30a160a5a025d0ef009611fc1da864907d5066e21583b502723564051819b0a06142c70f8d81033a4a4c3d68e73008a3a646d892972509066e0cd8e1b08ee10b20cdd0ef1a36031426983b51c2e125409c8d59000a011402f83e508ba13fc70e819b027a36c49428f7b203d066e70b80770272028c0028d810a42497c0ac84b107ee0a540078e3b03363644709822b1ed113fe09c8d5901463a640a18db11b024a140c781130f15134e1da8e170272356420584111c3a01148778e99201a0f9468d8db1028611749428c611b01116e2058005269106f66c0818f027235640728053018200c403780a3000a32a46568f791f021eb43d786330b6a39cc3d287c7250a040c22e84651c2a011421483e522c20ea470f81bd0ef10fd609c8d5908f60fd468d878f1ce601a406087af09fe364422d850b09a513fe0518f9b1b02050c830445b8272356422d850709a7) (ReplayFast.packedGroup 6 0x2e1c1188c0d00fe391c33a835d181501fe31d807e8103315c580407f949230345a98c0901024fa201cc04b170e197c01c404b80962d4c03f8c0d0dfe292438e8081919a2004185407f94920b0c0258b5304d2191c3208c071812486c10291d326c1017e37982ce8097017c524804b18163abc60787271602080c118807f15de191c603407f8ec619e433d8c0700fb3d6c5e7405f8096302c7578c0f00be19e460386490e76051a02fcc0d0096302c1188e471d5e303a025c64f007309a406840338afe183a018c2c3005f0d5c91c4013a202227440482f70d9e2bba008c9b5137a080c4d4400f8d9e0c32003cad906e5001637e84668007000c1f28003084e38540078e190022386c22f80051c3a104c59a8ba2800b000c0038db1000a09f2008c0030842001c6d88005195600440e7814c8023000c21080328007001c6d88e1700060044009843300bd004e09e90608023001c6d880131a363d64001c003027235646c080e5001e386470b83b10936015c0038db100de00443d6884d1ce63ff421e864f005e387c2a78d9102e6346c018807d0186020c3b98e0f04d2077c12694651c1900be6c0800300221eb4739802f009600e46c8404b800e36c409c8d5900e605cc5b78d1b1c1e00c4061807c8073028c88f402f9c2e003c70c83b109363604001802f07f600443d6884d087a17c47fe91cd081604e46ac80e500ae01bc0028ca9195a388430f86511f8e371401b877303ca00e42a68d908073015c0078e1900de04e46ac80e5076200dc3b981391ab200dc3d28e73000e36c405181730206346c0ff80828023003c70c8e171b02000c01791cd08160ec424d81391ab2039402b806f014600149488f9b271e387c6c88e131f8e371401b8011087a213c3ba81e3072d004600280732042003c008402f82723564072800f1c320ec424d80a3000a20e441e884d0c6610f49488f9b271e387c6c88e1300e64084008c34723a1000e6c0800f1c32385c0018e1b002238542328d1b02723564072800f1c32126c0038db1014600fc0b98ea71b2238740ca840f225a044c3d140119b02000c70d845d000e36c40028e99085214842ea91608007117409c8d5901ca003c70c8e170762015c0038db100de028c002846108be346c70a916502e636440ca80110196383c74c8285051238747068dc50006078c8014011832a04e46ac80e51c2e001c6d8800f1c3200443d687af0f763b2c0b082950a9e387c0d390830972388414e82a31c1e0a147064011832a04e46ac80a32525001e003801100fd001e00380111c3616fc064800f1c32127409c8d59081600bc70a8039075a117c262885d10620f4a017c1c3081600440038e1b0326003c70c80a3076200bc70a842b1c3a46a441e87c9200900be0078e190762001c0088e1b0b7e032424e845f098a217441d91a8802300bc218802f1d0e3854003800f1c3204e46ac92031a361194942878f1ce61ebc008822b1c2d0046008800f1c32001c24e819300de015c0408796805f003c70c8e871c2a001c0db81391ab200146558e1d005e364403980bf009606a4062840f1c2e12a405e80e31bee4a2495240e3827206dc7fd906c818b001c70e85bd0b0e06dc5d98583074502fe0078e191d0e385400383ad0146102c21087d31c2d00be073854f10d249fc8e540118d761ab40c64007836e387c017800f1c32001c24d8e170926386c09c842100223854289804b827235640db800f1c32028c6c0815901ca48740718d1a80230fac7404007805e387c0db80070022386c009804b1a3500460088e871c2900460178e1d000e387c0078e19081e385c0628d1b0a2606f2003c0071c4202fc70980f501d603dc14d8e0f0d7604e46ac8e1f000e388400280bf1c2603d407580f7054229e40d68d9101ce06c46c08191005e38740db80a31c36004c2e1879b1a3607cc70a80111c2d03ae70f80571c2e014c07540f58192031c07a40f7800e388405f8e13005e38740c8800f1c3201bc42587c301463ebc80280f59c1e1ad470d4007800e385407a8d1b1d0e004a07ac0071c2a02fc70982a9005e387470f81b70272001465580111c2e015c07a8e1b0956120c21485d309d503d60c8800f1c3201bc0518ff680231074289859c800f003c70c81391ab2028c008800700ae385c0718d1b018a03d422f8e1b0842253a07ac00f1c320eb409c8d590072028c1e988330f520412071c465226100460078e1900de02fc7098191055204e46ac8011018a346c0608465273e1e5a062c40b2405004605f8e130022032406080c51c3500460078e1900de064415483ad0272356401c80a30f321e5c84287a710621f9c3e183d308ba119468d803f08c609a47d7912d1c1e00448ab822d1c1902fe09c8d5901c6385470f800f1c32028c00280bf1c423a948108d1b00e6119489880e71b2102fe09c80e31c3e06cc00280bf095644ac0db80f50b1a408a07ac00f1c3238343298e15000a32ac70784331e6e371488987eb10a207c422e868881c73a1c05fc0131a3600bc70e8e1b0b86032470f81b7001e386409c8d59009602fc70b80f51c2a117c12580e281eb10bc03f40e388be3db205fc00500e2408471081b3001e386425a80bf017a44ac14a82af1c1a383c89c88611136220c70a86870766107480c404b9c3a04e42058411243a0fac70b402f9c3e)) (q (ReplayFast.packedGroup 6 0x9c00d816709f2494ca38935f0a320e4c9fd8e850d7d05f62c1857f0ece1c2491f83351de63b4c373817d0cce1abc8ad812712f105f63848ed30dd61b9c6718b15188502967f085830afe00a43b387090c8e48fc19a8ef30dea0b643168b5d014a456c0be81270a423b047aa9161264505f6013801b1dae4d7a052d21920a64c8a014c7670e12191c91f83351de61bd40128029003e13dc9de840516920efc82c90f3014a16dc16c8fd318660d0c0be40a5a1ee1d9c37a89f70cce4fe413186af074a514c0e380a4864f0a4c0218f9682c3176c0b04325a0420e92188cc3b278619dc5f2430f972602f43a982af0d7d09ee8048f4684e31c8c2cf8ef10d5a33ba116c75b015a388c169869b0d7e17343259160827b05ac09e41f3a4c22c1a0cdc23110c900c62c18d3c8047008c4eb8031176a16443c081188063066c01889d9241e26ec0f989af0cf227bc57741f3833600c44ec87630dea008c4eb920f098e1ce44ea85730bd608f44e58677123500c6018819b862226ea018c605009e276c01189d711f63d9c4668895100226ec7188c57135e09c417b89bf04be272c36982e127fe11f430593452231008e011830f064a013c4ed867f0061008e0cd89d1061e1d8c37a87390ae60c9402789db0046271c5da86710de2483c298886711ba09244779389137e0bac1a8815b0e7e4b5c4e7419b861e1d8c37a87390ae60c945da864f219a44540cd91f880470c9401182d9176a0c3c4d28353137e2ac40184023864a2ed402789db134a0c3c4d7802306a626fc11680318c822752011c9a5064a07cc4d78bb50ce2013c4ed864f138e00c44df802304f6272c4e7819b0aee47e2192c647061f0c3c4dd4311840e2692187c9d9061e0c44907804f176a276c18ec67107990c464ec920f0c76275437e93e10ce6112c4e5430f8ae64edc4ec8bb519462692185c6770af2319a17dc895040e0bd2176c65f01a1070e0e190d480631c0c018414382863aea151c6e105450b461778dd2859f12c465042c1a02629fa0e0c69f03810aa62d2874c85471b6c19341498eda0522150d34d0fe10a7e29a8e4f0b061bd435b42978dde3e1214ad43b17690a2612f86df1b6e2fa213ec62d1de909565d4904284a708c43d0425184623c3a126c2db0b61092e3398866846b19cc8cd422da5ce43fc1ee422b8462391a10cc2d3116d07fe73c86db0ebd07ce4e98205135d07c66b287231ae1079610382c317320a7a0f1c3cb0cee081c938877a83bf20043bd41d786820e3a0e1c1590d7106fe175850e837b0d740ed41b18a424a9c31792dc83530aec8fa41a18cfe0f7493e93888337273c4eb843913950666175815e832b1c0491c416d8e8a4a520b0c5d90b9e33ba0afc717140105660af876902b22c6a0afc15902be05b40b04191925e281c4f9820d144106363fa8a631596080c59240118b4e00420b7c7390dbe0d2a0b6c57d0892196411a85930b5619b4335816f02da1b9c34984b7268a15a40428aa282c305ac73785b682bf15f40af844902b2058439c86df267a098410e8adb14e105862b2821c82bf15f40b0415982be15f40ac81618e721b7473b41598e66057c2be875d0ed222f4049815882bf057c220856500ee15f42258093249a069c7d390c30eee3e5a0afc57d13622dfc27941598afa4fbc9468385116e4d120a6c16b0afe4954a1e90910eba1b7c08d8ee11f1a43ac8168f3f17821afa09ed22106a104e612b83c8822707f432b4105851e040e1a3818481ef118c07840f5a43a03c2073d34d13cd038e12b8367069d03161138002817f3eec7d340a38e8a3c747d44083811a0a3a025cb01007300e40628c06807302fc52482070106020437a82310ec6012c01c8c0b10a6498436a889310e61ce4a1e93b502b6157c0514039810600e42f48aaa809702045d9864118121d8c37a8231181e1c9c679804a8107292401c8aab0102038c3b380e7018a301c580820705b2020c149864b240503ae2c882fa81cf190404040e3810219040628c0716a62924071880d10021dec58040e3818a301c5c38b53160200e45558a4918120b8c103885701c63dbc6058355181e27b484e40e39812486c64740c58c8e0202041cc09010200e45558083074a0e9c5808355066a0cc45a9870524360b8c182880d0f0e200447b938501fe0dac1888c0f1ea6455433e867f1816192c39186812149020e04183530101020e0419148817f192c040408396a6486c96f8081066a000a040ca490102301c606807d00ba2f3c33b936516010206606844b117e07f403e808116a501fe9258395067a075c270407d981a1bbc118807f18161ca403e8c0f0e220deca1e943702b6092404193e12666230436386c90dfa21ec854867d0a361d64051d19117f5020e605903d0ce61bdc9288bce80fb01f4175807f181630341188f671c8e234c81e88a50c76302433f8ce7118a08841aa87171d360d04192407f981a01f45c38039155625a411885e904be410c60783551ece391c46288d70cfa20a45f7866b0716301c15f867720d22f3c045844680fb303401c8aab27621dac03e862d181d01f660582311c8e40f4339807c809739e45e740398462292401c8c070cf20814025886b1819012e0258b8700fe0d4c5a9407f8072301c5248b01040a19e4a158805113219048808c088073191c01c8c0f0096) (q (ReplayFast.packedGroup 6 0x1c8c6924123813a4b5c06881791e1a085c2f9823d024505e6175834b013a4b5c047831306a2059c38580d10dea019c55381791fc600b4904866c82f30bac1a5809d25ae023c18a8333274a0d4438580d10dea01a403680e319ea342497d915100d200340368a051a06399c09584b323620042047c2eb06a250dc38586f500de01a40368e251a3e482458a81731c5205e404787bf03dd05e6036806f1c4a01a468f817903df012c6598e2682f311ec87841058ec61afc3088f8a813b08f4116810503de4b5c0fb806900de01b4690825b19fe0d1c0b1825700ce43cc0bc8175001a341404e84cf069244dc1e0409d8c96002c04e806f00d216cc29e84ab0c8e350469f83e30f3634ea0fbd0f3046204140378069045a350c0368d2104be33fc1a393931a724b5c0ba898106420a7c6824105a5ae041412f944b06d104160f792d7045a3eb40b182cd03ee0d9ca25810483ef0d140fb947d01750b36034806d0666347a0fbc6f508ae399c834870b0e0e2c720f7d2d7045a1bd416681ef0e0e51f4a3f8e6704be0d9c1a28fac83df0b340f792d7045a1bd4034806d05c20f940fb83eb1f5a349c1a283f508ae399c834870b16390fd6116806900da129c82a8d231a0616fc02543eb868e097c0c0905508ad0f9611692d7059a0b841b3836988b2115c05c8f9286cf15443598f9123fe3c2a170c06b00d201b4a2592c504be33ea166c22d00d207bc00692d700de01b46908cff068e097c69c82e1064241540c48d050ae6260414f8d43059a23fa14fc06b00de01a4036873d1a8a12b469f85bf12ba260c14f898c864308b4034806f19fe01b469083471a72058c96b80670b66350c8798fa7130205d46958d050712251c2c5894885c333fc37a806b00de01a4036875b27261ed42c3867d0e7205d468282cd120223f43688902859b01bc034812b026233e42838d4083df08b40f782ab99fe05e487941efa5ae08b415580b9096204142a886b3089a01340f742ab88ae154401586b320f908b607182ab0eb61c1c39d8087012609a437a8097013a019c035806f00da0534879822d1e8651fc7f88d931b1e0a146ca8db506fe0b346cd42ab81c64b5c4c0864712da012c4b1806b00de423c2c5887910f622ac47a9097128625dc98190cf05d624d214fc6730d8104167c9845881c705ec87940d381a60a7c15580e301a6160c0ea876d06d20d9c84482d90dbe0414590808723ce124496642ab9226247c0698837132a038c2c1876d040a01ac0368739042e325c1a38c7c81c724b406981d52496034c91e82bf03aa1db4033806b00de01a4036891f1226080c13c83210fda1b541708873069a0d2c8758163055626242468dc90ab5034e02580d312fa258c2ba806f00d6038c2ab908f0b0e1c24a2e898081c71d9c37a887710f2223c42a80e312e2192c4a88e7912b233c4323896c81c7006c071853912a1038e3b386f500de01a473c8959098211c41e5863d12d9034e069857f0b5201ac03780d102d6038c55e90bd159a1b7c6418adb09624fc2069c9a11d5205ac2bf806700d601bc034806d0ed642f47c686df18fe320c62a84b11d563a8406980d525990f760dd90e8845708ac02543db94d600cc579422b879a01741158ba31686149c38f88cd16862bc40ef8a3a84570f6c1e68ead077e18140278a910456131c5db43db846226e21e6c3cd07b608ac32183dc845719dc0ed8ead077e1bbc9f488cf04562ad40198e2b18090f761ee83db079a3074118804b16ae19dc1ab88c716090f761e681db1722076c37d83db0cee190c5c585eb03b61fa21edc1db00ba2de402583cd00ba0efc32183db169e2fd49f488cd10022bf43bd8a4487b7076c02e8a991d5a2d0c1ab926f0b1600cc5e643cd80ba3ab41e683d3a0363d0a1e6c05d077e0f345358a7b18ae081c4fc43cd8c86012c1df8aaf0cee0f3439594a115510f362bc922c877f08c41df867926d6391c58543bfa6d608c41df41d78b0a316c247808f03ad0efe1e6867926661cac57f83bf15ba19e402583cd0e424ccc3948b070afe235c41488d5111a2eb42c385c5097a2afc15f909a879b0f3446682311c721caca508afe879b012c3028527009e4fa461b43bf83b6012c9b587d9160e1ca41df8721119a08c471c43bf8a4a14ac4dd832f09c50ee62a18d6f19850db61b692bc876300ac10d43ada13e0a2a1d4cfbb266d0e8e7ca8292873f2454062893c86b30ce460d8ce5148603145a6402b805618041ac41ef843607bc1acc25d02450bbe016912326d1099e1118ef483af01dc65f41238cd241dc336402782460bbc013871703ae438a111c22307062f2c7dd86170782088ca4f839f1796185c1ac8267286d0e7e7dd901b24263e62111c6471f3a2f2c31d839f0e223abc37b82eb06f616dc1118a00873f08dc8af859487331cd43bb43978d764e1a0fdc1fb01a10e3e2f58aba870b0cf43fd400787721c3c56a80070d4a16c21b9c1db18f10d4e200925323fa147a19fc1c707490cd67f488ed01e10cc66fe8df5081a3812184c2d9042d006e11e864b0c82006c879417d85c61c14405881f28060c2431284ed021e3c1a052c231123500a67f48fed0525006e014923f066a3bcc37a80a50b6e006c90c9053081243dc96680b90cce0e4c2f78a1680371bd405285b70b060bb47f0857f00521c2491f876702fa) (ReplayFast.packedGroup 6 0x5da0b8c40b02e20edc2d281778d5a4fb20b8c40b02e2048c06a80df01c202a41d486ad072e0e8c3da834722ed05c638382710e49048e275916126b50416391801a81c7301438380e3046214943ad8aff009627845a88b85111220043bd8a4681c7006c7d2409d8e0e1bd48de90470a6a167c778831503620c6a048c41905f6210a007c72d001d01fe602807f013a013c071864b0c86197c75781f50121038e602807f013a013c3258c2f186a519c6448a5b0ce208c46338b12813b19242348bc68123306c52d8339018a2d8a03fc719013a0414091895515d618ec5e186fd012228d49f488cb1016038c59e82e3044e0c141aa807e81232bac5498a350406315c0488b3c82470274324810582460414487898522fa24a48388986824747cc0ed8a5716c2468c58682e3119a2004a26862d156d04163b0810506e20a8497541058e324f4a051caa9077e2ff204ec09d0896027402787190146041401d40a38e32190c75781f500ba0ce4091409d813a028c9078aeb009e2a4c5d2943b117e19ec5df81fd0af20a5a051c649014600ec38c8643042e0ce40fa81230efe0f3464d928682472d8461580c514ad028e1bd8eaf1e0a525c051860d18561bf42a440a3968a29bc54b83be813b1c6404e80a3020b50dc175837b0e22190c74540a39e8600ea04ec04f1e86048a048ca9706c102168a5803a80df35dc062406d844e077c1038c6a80d71aac136826f1ba9019e1d19136806316b48a7402186d61d5c01090b4805f161422591d91e22046c530400b801600bc466871d0dfa25c431d806b001600bc466871d0dfa25c4018836f00ce190c027406b801600bc466810480cf002c033802f119a1c8429380698e3201f2033c02f119a002c8d18067005e23340bb893e80cf00c4051800b005e23349f489710d3a1c3438c8387067217e4033806b00d21d747f591f10e864c6c64c86a71faa0d1c1a1912b04ca227c67e8c81010a17ea017c06d00de00c4005802f0bd20412017c03102e207f403692bb01460e1c048803302f23d0c05182bf013a19f449a802f1301024601880a3070e02442374171900205c449293dd126905e600586ff126905c6036806f100200c400585e91ece1c74a138930820b3d9c4c040d382ce3f8a037c03100ce0414036895916fe01bc225896c80df04144ac806d11ae20a44b1892510ea2004005806b00de034c0fe82f70bfa1b54397855881a700c400580a314be0172036c17101a607f43f780a300d201b448c82790586242a0b8c7ef014601a44b6891923ae242a082c10508ba1fbc018800b12da22fc0fe81710d6624620b8c06900da4f5a082c45d1196398446787ef0146002c034806d0cee0414115893502e24e2439d867d013a246413f82051215027601880a3070e097c7c880330139041646b88290062028c1c3806900da041401990a7123203fc51f8924820b002c33b88cf0dde04120b8c00b0dde26040fc81059c56258a018c105001625dc84b88af119e3d9c0b88031130105c6037806d04624c5a082c171020a3bd44c94171820a002c0b888af119e3d9c38e89990dfa07da0b8c10502e225c44b6800b0e3218fa0b8c06f00da17c499a865b133219cc2258960820b041400580a3070e048e111803a820b048c4b88105119a22b400580a3070e00ec037806d132617c41bd93250cb9048e00580a3070e2b0401d41058016028c1c3803b0e3a1bf456089708063002c390852500ce00c2051c00b020a05c4051822d02f1028e005821f03de04144a181db01463d9c091899a843f250c00581bd02e20414005821f1ece266210fc65f128507be0b8800b128607bc082894300163d9c116821f024624c2116c00b020a3d9c0b889431332048e7818122843f07f4103820d001604147b38943122e13944824171820a05c400541f78c7625c20bbc00b0df605da0f7c1db020a05e649d86ff02ef1c7400541718c76048e9f48970820b250c08288cd115a002c4b69097037a25da082c123020905b62ae821c8247392c0054105801603ce38c943b05da3382071d43b0dee4f5450183651039034e005844b117d028e93090f5212d027605d8a82812f50f42af93b4811f1bc452e405f84be433c84e856106aa46d4335403f9e861d747cf8e78801725f40698e0725ae258c0058925126a00fc04e92b5009615d4395891912b219ec02f890a807f012c04e894325ae002c01f8935011e260201fc91d1272249c01f82e31e522432047c35700d601bc8478f65142100fe49c83571315002e04b86f505d61c2c051920925ae0274068800b0cca198c1328067005a023c01f8a050f7e041404e80d10016028c33280970dea0bac385920925ae023c1328067005a00fc5028e67043e05b201fc0f3007d028e005803f068e250c04e806f00d2038c69c80a31a0a03ce0ba90f2814701bc03483891a56036405140e381c600fe035806f007e33fc6cc83331fd100fe04782eb0e164b5c37a806b00d200fc0c38cfd0302161419990551ccd00fe04b86f505d61c2c904809d01a2002c1328067007e00b204bc08f02ce2b3a047c08f012e0ccc7f482aa812f01ac03780691b3205dc698408f813a0344005826505d61c2c37a806724121994079400b85d64b5c04e8097001601a40368351286e0d2c0478315024605dc0b8915119ea340c58a8d271eae))))) (q (q (q (ReplayFast.packedGroup 6 0x11e419f41498ec20754108919d042a4abc2d1874f0e9202f41c280890291039e8c980e7038e4bac0e88a79286d039e10991f325d60dc497b8761233208440734213a3e64bac1b88761188e16148dc82a084230ac473f416d9d3a42ba07ec6f701fa184c3598ef50eba4954108816d1e822a741a2917e8423191c3598ef5044603f431d92df04fa0ce401d8c1b073e1bdc3ae844b0c2e184c108821318c61c3c7dd8fa726be1d0c22b94551b6a021c147829f06861ab43a9417f855628220bdcad7044e28520acc15903860874904870f162903f622582670c9203f49b18119a4060a4a07ec649023218ec32388bf183617dc11c827d0c3217d419c839f0dc250ec0a38087276e02343ae817b02fe00b407e8b930ea245842d7830e823317dc08c82930d7618642fa863b047222fc323827d03860d620efd203186503169c49303094a0d5c171882910121e1c1c5838d27ba3b1c063819304e102763959034810b289c0488b890c8e017e02f8b2f144e02445c4808517162e3c19c803b0aa6031202fc05f144e02441118b8880bf077c5c7805f1dea027202fc08b1722012c12785870b162e1412981fd00be2e2410991c484a7022c0258b91049e162c5c2858703be2e3c4a2825304aa2e249c088be84ab02145c88b8d03be2e3c3778727011608c45c593e926162332129c2df0afe31b43ee8fa6849f077c5c78b91010a3cd4937867d147a40ea0efca270c8e2e24048c24f00bf2b740428b8b0bd6022c118805f165e08ac5c78091171a077c5c88727123619e454293dd100a1ffc452880b144e1c1477384dd06aa2db20efc08517162b740ef8a268123498444786710e521bc4045825280bf02145c585eb00be2e343388091280a2e3a048c05f171a19c4378808b046202145c58a2715ba4ee444c809125ea2e42048c64b0121017e378808b046202145c58a2700be2a1433c92e711324bd47578b9080bf02145c58255171e1d8c37a85eb0116012c1548b790cee18244498e6105d63abc821873917220d5438090af00be2e12154c255047a2e3a12ac085171617ac30286fd013a047495488cb16f23984045804b010a2e2c757904302b22e441aa90af1709022e513943b1712022c127c20715b9022e7038b8f05522cbc08e88cd112a50ec5c480851716093c2f589450c12182c9308677078e2e345bc8b7b20ae022c22182548553381c5c7943b171202145c5880315b9093ea1d809d1c0e2e3a04ecb89150a19e40428b8b1f62289a042c64115ba2e3c04e943b171225145138207049e2a140428b911ece2334263889524c22e32042cf0523e20aa41c08084849f19045c7809d28762e2456e8e3112662e4204ec09d1e0a0dec31d8b89045619045c7409d849e2e343208b8f098e2a141df809c849f2e4456e82cd0c762e242f68641049e4c745c742cd8ce20272127c207144d027631d8b888123027404841df8bd61c140ef880d11423b9ca2b84dc81231d8c51b8091256a2de2048cb7500961c6c2608add144e0b341278090859b191c5c442ab95ee2b4214fc03b06b10a5e62685f3052e499c30c42979f324f343478c4d0be6327c3ae86f70e1e4ab41f0826526bd07e608e88cd0dde219c723872b1809073e293804a83630d8c40d81b0823b04740fc871d0dfa3d9c14f411d83f20a5c3908f670d162ef415581cf09d2135c81480bd0b4204720e7c72103f23d9c14b8bbd0a4a1da40e78cdc85570bac1bb8233065507e614b943b0e42149438e86fd0df21b143638b7703f224cc64492650b3e14dc0278f49134614b49c889cd17e641fa14bc2970e421c7437e8f670e323c4c14fc64318390a5e025823107063eec1118bcb0e421c7437e8f670a4e284c3218c11160a25cc14b8fa7261e2afc526881318310a5e60883bf155d002e0058f508507002c78b428180163c7a13fc00b258100560058014814f002c053427b80163c8213cc00b21a109c6005922684df002c94c426d801649ea12cc00b0ff9095e005876e845b002c797421f80163c6200bc00b002d080e005877283ef002c3cf41f580161e5a0f7c00b0f3106c6005879c82e3002c3fb416582ca3bfc51a416582ca160c3b4812903623d9c46681710e720d749c641b18c0a284a0b2cb1103fa1da430281b1263648dc3468b49042e308412c82830d7e44443df8f33219a166c36e8164836304a4302804f02e223347b38bbd0e4105c644a9261177104de1aa83a081c32ba41e58af0801f003c0b880e10eb61c1c35d8a1f0e8a3c7406c830e801f05c407086050c82003c56f8a6f0efe13345068ac31139003e0d885eb02e203843bf81ef0cf2440444e8809026e07d4094918f001e0c3413882e305ca0bf45af8b31143a0a0418591311d2907d609b80e10efe06c40f78679220222744048605042e05c419b93df1baa2cc41618a1c826f04dc2928e9106661cec03f81ef02e209c45c281e5134e14a452a413781c23abc09b41ef81c22aa20dfc75b0e0e1bd413d41b18c822c3c0b880e1172e2ae40f28a5882f319e410691ab27b905de2b891f082e31c1c0828cd681c34ad40704123a4060c9a070c0e10eb61c1c3028fbb235e318c1878fa701c7021c19340e182ee1cec03f840b0c0a05c41db81230152190406a83a901be03846fb875b0e0e1bd485a906901c6457c1bd82eb169206fc5b841778b3e) (ReplayFast.packedGroup 6 0x3d639b80f4820710d406484b901f603dc39b86d90dbe1ccc37a84bf074a03c40a0814b00b6421c0c19463065a06b415d80bc81e31cdc07840c981f6040c06481050e6e03c436c86dd0219041639b8023020a03d40e7811b829631ba064c73701fe0624901873701fe062407d80c902ae3fa2064c1030192046c6678c930095046e668804a821b05048d941058dea055c2a1410381f61cdc39985e327d6178207dc10501f61b6436e8427086a040c28f8b4701df03bc0864103886a330c2198cc10206322c2e1804a81f7041439b86f70dea008c1dc86ad1982048465e80fb0c5e046c65d90f71986140c2438153198a18e42df8c8a824333040118121081a32ea090c7370dee01141f183e9076a520a08fc6f71e79041635687370e66041421a811f197a108c281801f2236178a08fc0f7020a10d40118cb51982032c2da87370dee015c24a840d1976242474c804507d211749a18c8b076a132424588591d4a09fc65c410599821cdc39985e7226a330c2ee80d7097229e4658811b197a104408280230006190c0d4411b81f6109c65d84130045041606b80f7196a330406585b5092a1044265802310c2040c3be8fed1fba326a039c73700e601dc0588fd88193107c36c86dd0a31002e63d8c91199e32bc6648ccd18de0c0406482a5092a002a081c435028a2d1a078cfe901e103de082811b024203dc08184032505040e08180f70db61abc97f411b820604140a480f70db21b7c19483931ce1040e07b86dd0c6a046c0948103256233aa081c10502921bdc18c81030612326a081c1050632046c094814901ee18c497586f503fa047c16c83b90206395208fc64301ed046e082822102920afc37b86f5028e048408d811e828f03dc31a81490dba33ac0a387370dee1bd4833843505b2480c4cb8baf188d051e07b8635020a08840a482bf0dea1b7408f832f028e3a3c64d411f93d626943f0811c82370b640084105829203dc30d82bf0dee1b6c37a811b05aa0b7410b91bf0d5e05bc1c9839b02fa4bfc20380bd023e06344cb81db020906366428c8718ea32746538c9509321eda0bec14907261b7c159834a82df052437b811b042e1bd464d899703b63ada0a4c14902364c1c37a83390dee085c64d899707b206440188b1d031a0d5c65c4149a60e1b6436f86f502920abc1568a008293046c3a28a1f2835051e29d932081ef036408d87370dee1b6437a86dd0d76419c3268435084e147c3dc8b4702823d3c1a0848f073603da092c99718c9047e37a811f024a0cf4700413b8f72142c5a341058dee3ada081c6f706320c7c2838c9b198e32e4662873d03190356433873111de0312011ca3515d2008c3b186f51cf2008c3238bb501aa483c63386771745037637887311012219c477880d0e0217ac7599389234e0d5c5148f0f103203a43428683025609ba06ac9ef0045034e043808d20860bac5d490cf01a64492011cbbb0046035406e82950dde483c3028ead023a233443381490b3103765748bbb01ba04145da40dda876035606a8bb501ba2eec0118bb50276051a06ac02317761bbc9078ead023a233c11887a10ce22ee2027c23110cd008e0818bb5009e2eec01181db0456035436e86df051205bc3018a91241e2cec5748bb10aee4eaa0b7c1db00ba483c59c8a8f15ce2bb49d54105994628d2011cbbb02060414011858503ce2a44017c25f005d05961698d2c80472eec0818023020a04744658e61119e2ed4377920f04622a443d0867714da2e9c0de9043098e00cc1aa8bab215e2e92011c105176a0594011814915224a1c36d811b18824aec0198f0a82932ed40b2833b0045041608e88cd176a2e64574410381e6051a04ec6f327be3b7404e40dd8446051a047c809011d03565da8097a50e08aa044c06f006230544b78f1480df00c460a8097010a01bc044833716aa08c45258b030bca1c3c29e86411822089c1208aad256a0f4c5e88c130ce61ca42f8817d11b9025e0378031020a3052037c031182a02243208b55149600c460a806f182102260188c150eb61bd41bd93b51d5e1ed47828587182619f460885f10e7250f404b815b17fa27fc2c28bd080ff0bc48bc40318e1e1d740b7813b0d1e1d447f581b322fa1d0c03f857f02d63b8405e8031157e41e406a8184806315fc018923280ff001c0b7813b007e1c3c3a1875d0d1e1d447f581b322fa052403f85851cf207140ff80890db60374081919e80ff0524115813b01e61c3c3ae868f0ea2227c9fb807e807f00cc01f41d19f4e07520b7c1d102dd075676f8db483a30dec7828e9a82df001c38c83411355053e2c19175237101fe377871d00fe23320a4ca97029101fe44a873b12ca053c433872b0d9a2ff403f91e51799053e69a93cf173208020a4d2650277001c01d40f381fa0a5a035c15329350086355806b0f6234a2003c02104fa001a073c0e504dd008607980078ec229f4010814901a2039c38c8761044a161439c8e7b1d9e1b648df83bd000e0cf405681d101121aa4952814f02760daca2e816f08ea42d445a851f0cc61a747dc83df1fde316a0a4c02101ce1d841b58ee5036e07341b9870f0eaa161c11885c7009500868ce81d50292084401092af0b460b5c85a40218292084423981d5233a1d842e8802082931c640738c4704220524778421183aa160c8ce876106ea)) (q (ReplayFast.packedGroup 6 0x42402e811d119a07f454483c724b603fc03481652071042609c80690c0a04242c2809321863dfc09088d0821301a40d885851e223dfc090825d0212042c44541b1a18601a209cc19f00ba0474466889500d204e47bf81fd09b6493c1e382f4827301a40cf805d023a233409c80ff0212042c92d81fd1e22136c4bd888a8273067c02e811d11ae20a446680690b0a024c175813901fe496c0fe8a812186079c0d8924c83cf16140b3816b17c504e62c291b90126047446b8829220e061c0d8816302ce024c8ec83a3027106c60db82bf023e0e44042419f81aa01a40d8805d0096079c822819e83cf2c2c03481b10bd201720d8c05d023a2334456889500d22c1c0f986710bda14ca0cfc11d119639844628efb26a619f40f340698c0a01a4099c0f1188d01a606a823101aa08ac03480d5077e07fc4d982010422003c06a822b023a235c41488d5111a1e1417f80850a5642ec90086c303760f74065829b0b8e04cc0cf85890361084606a822b03fe181458d926b1472277c77e893684030354115811d119a0efc0ff86ef1c8e219c395800f25de49ac4db8ac51dfa2a320ffc0d50062181438c822b077e0344118807d023a0bac55a88cf1c8e25941fe800f26a6397c1aa8437246e3a6a0f7c521083e177a062cb69163e2e740628c4a83d7003c395854883d300c4007811d119e1bbc71581f9279e34d46518a3a83cf2f7400741239f76102c8d78fa7024507866f1828e83b707f40ec8c1516e62c22051c00b0145075639385750b16491446e86c910e622c20e4c6f311b9055e0b5857f04be00cc1a781c90cde1342061ce8709b2480c06d8061048e377409481571a1e01040a08151018635442908d791b4645840c785b51f01074e7228e3f0a9e365a0e7c331039e37cc2078dfa839f10442098df082b3052c8f5400b801605620e2c00b075906d60058fde8143002c05041ad8016181a0d4c00b24a9063600588708313002c2bd4183801648c20bec00b228d05c6005918682df002c7f8414f801616da0a4c00b1c5d051e00588e4828b002c4cf413b80164942092c00b211104860059024823f002c1ce411b80161bb208ac033001d041606a822a80731a3c94e4007800e008c01c8104818f2b2ca4c8a628073021458181290062045401c88cb11ae202c5aa8031182e49a417186ff25e220a49958edb06ae23ac0da8a0f094a0a740c980c71e5a07ba08ac00b250e073a086c0c702e10416003802313462c0c08289e5006200e446b88291196202c4668801010a2d5451491d50256469a082c031182d040e91a800e812f002c85e4039a17e31ca003c00b286a311c0ed8039000d01ce0b5800e800f001c60b4039804603ec0e7809701f642fc4658e6100e600e207dc00b087d025e0ed8b0280e7002c3b582d916fa48c4007c00f15fd016e39386f300e500ae0058738801f016c04b804b0056003c3938a47061608f45e640f781a61542037c5290045016e703802a801f002c0158c050eb6003c02d941d00dd025e5fe805b8c8e00ae0158c050062300a015c73b19c22ff40058c03012e016c07e802a8147024c10c858505d640a44fe816306f20d32015c00b250e2ff40158c030e4e08c418e405b801600ac32785b68057002c0158c030e764a1c67080a28057016c04280fd005646bc0178c00805703f4600802b18061bec12f8807208503d602b862480b703d460181bd00b503d6601805b03b60474466889501e207640fe9261180103c6005943480b7300c0038ce10016300c02d9435188d016e0058269130a300c0038c05217a50d42b980dd00b630b206ec00b16ba42f206ac00b250d03260058e788137002c88a407381ba035202dce470ce62a6c07e8bda8053031c0c981708017002c04d805b00523df4901873700e6136202dc02300b603c466080c9197a103c7438cba819303c466080db019212a479b80f7196a326c02d809f000608fc0f081290a4a002c36d86d90dbe1bd436e8f0102762d1c63b851d028a04546858cb9036644ac334828b196200ec1358ab281e3008c02d8411082632f408f8cba8193016c29287370e661bd46b789ad168d026e07b87332065016e01480db08661cdc032920300c2010402d807382a2062202dc7372812330a014c00b01ee1ccc35f400b81f6002c37b8217008641cc0f58b9500b61b7407b83a31e9e1b648d980fb00161bdc10b804320e607ac5ca814b01ee0e8c7a780cf23063efc0f4805b0db21b7c810832d0219002e02d843500e6074c014807326e203fc02d80fb01ee1bdc37a8ca50866109c2178ccf199a332c4cb82930516033c7e18fe91e9e0adc648812918f6063c072809b19a6408400586310a7d01ce01480fb019201cc0ab811a8193016c01480fb0db21b7429284271e4e01ce07b87370dee1bd47f483350526049202dd20301f601cc0a5805b251501ce07a805b8eca03ea014c0fb00b6054406b80f70e6e1bdc37a807300523fa49598341188e10cc247407381f61d9402dc0f1019212e4018805b029e01ca02dc0c9020603fc082810d01f6016c0a084b90db21b7c810832d05762cb405e410d80b603ec0a0815701ee1ccc37a9087237e0c92082c10303a603ec07b86f70dea03d40ab8cb70c9a480c9df861b0c62317c652835f195d040e07d87370e66040c01180f502ae052c637917b039d) (q (ReplayFast.packedGroup 6 0x6d40418587043a100425d40678e6a15fc35f800f0cfa3f2c4798081215e042202cc37f00cd012600281a50092016458e82d305b603f48d78fbb0179016606a8059034a012416982db205202f41bd8005036e0d5407e8069000e3b1409c805d037a19c41284059834a012416982db205202f41bd82bf06aa035402c806985d640a4867912501ee059c0218fe280b303f4003800500ba06f433882310a2e017a024c05900923efc149404980d20ddc024837b00b20c5418b8005235a03f40d280872106034c0b9808d0126077402e903702aa096c1a98231000e07ac4b54069800a0ce402cc06900b1020e32181ff14320414409812480b346b40418049034a001497d80d7204e019c05d82eb00b200be017800b21b901660d2804901ae019c00291ad25f6409c05d82eb01fa054c7e78083011e016432182a31e5605cc81b825b02e1023e01181eb07c6390472184111e02027c71e40838092069400280df03ba46b47e7815300d24c3c9a28fb7162d01a607e82b504320a2c04181732099019e8d6837d0e1e36d2024c76902c200aa002c00504fa019c0ef4005800a017412f800500ba025c7c482d904fa0122002c0f10c86001416c932309aa139c0348f890ed613441d040699f124bac1b6924b04fa193c16c876b02de0a3c12481d900d1001616c876b011e03741d380050aa901a600381db0cad001604782bd1f12001405580af17910016327864301ba023c16c876b074e0cbc13e80070cfa07fc7fc88a11f12473c34c80050c4601a40bd40dd8ed60b6433e827d000e05bc1478c330492044a047c39524961dac01581cd02ea491a034c27d04023e24048869702660374034805d0e5209f4003808f0ef508060788168818f204c0634007800e30520bdc00702f507fe0038c1a83f3001c4cb41f3800e2b1a0f5c00712a507a600389e283cf001c4ee41d9800e1b8a0ebc007154907060038920837b001c62841b1800e519a0cfc00717bd0666003895e831b001c4c84189800e2e6a0b4c00717ad05960038b4c82bf001c57d4149800e2e0a0a3c00717cd04e60038ae4826f001c5844133800e2d6a092c00714c904860038ab2823f001c5b3411d800e3122084c007184504160038b2a818f001c52140c5800e28c204dc007144902460038a5080bb001c60f403b82d2003a018c2eb0235001e0188dbf000d009e1598239057251b2003c09b004e001c048805d0e3204cc19c803b22d2000c34588cb11ae3984062822716a900ee063809b0266009c01d821700ba001c9fb81050dd20bcc1788669085e10cc0da81d70afe25940f54105869627041a882b901760af40b3816b154e2a0c217843303ad026e013803b04be026c16982d905b627042848033005e1ba414682c1102a058c291834e8137097c8d691d92576020c0ab83b0804f035408e88cd10ea0bac01d835d018e0174082810904ca009c2bf816b21d60d5404d85871e721d2a013c03b00ba001c063811d119a21d4082810904c640a41ae8719004e08c409091690331009e02e803b018e04744668875020a009c084826505d6063204dc11d11ae20a402e926f0135009e01d800706ba1c64373811f02ce009a08fc03b00ba031c08e88cd10ea041408485ff04c6099481482eb005a08c408f834d02430d541bc800f261e07e46dd89e926a627d208fc0c700760174003811d119a21d4082810922d20bac1ae8719068e057a084c11d11ae20a402e803b06ba0bac048834b06aa2ab4a4c8084820b40a4175835d0066097c06990cf001e11f49d2906902b6059c7d38691212619ac1e48437184a155c60b858b0095009e1688026818f4d3c0038af48137031c5d04067a4063a3c0334007813618ec02e8643000d026e175803b0136097c98d803a813700ec08285f9028e1c5408d84ed0212012c08f81c10bf2404c38a811b015a08cc04d8ba91a6d047e01d85810d1a1da426f8f5d1ad2047c7714109807617e40078031023a18ec02e83d5182d041601d85f9028e1c5408d84ed01aa041431d8031001e047401d85f903d227d41ea89e8820b00ec2fc8147029200ec2fc8b4a8147042c0c0409b8bf21a8411992fe807700c477a803a809f4704007403b81aa00c402e80d1009e026c01d80970ed60b642bf800f182e00ec38c813726a5026e01880d1009e026c08e82eb1196398408280a3001e49ac2bf816b06aa436c566410580ba08c408e88cd259e1bbc627824b17e1028e467805d1cbe304c21c8bd0809f0344027809b81e200ec17580a2809f00c4188805d187e3d9c46692cf0dde013a048c09b00fa16d406881051b7e0242082c0f30121026e07e809180ba292a03ec0d50095017602e810480d315cc092823080bb035438c811d119a225404881fd24c210ec034805d00fa2724018895b17b22f54821835526a6055c007409181aa00c411880911c8e026c9b28a52813700c4585409180d20174018809b232a042409086710cee15141348165012204e41ed8b0682cb055c5204139823a235c41493391ec10486338867702ae2fe2084c06900ba465408e88cf0c0a1bbc00781e9238e19c403480f717a9026e02e81d90ed60474466889500ba18140fe9261013619dc084818903d1042608e88cd03fa2254930809b08761c644e4807c813701740de8bd480bb01a402e810905d6026c0514109833e) (ReplayFast.packedGroup 6 0xc602f8031010e069c7ec4031800a034402e805f005e01fc03a80ab1e720d6c0168bed206e019c332803080eb02f41fb81a52286003a02ec1c7102d00be03480750105001600c80d50009002e026800e800b002c07e8007017201742f6800500be01cc37881e7005e0d343758231010610dc84a40b9800a01cc061400581720014061c25f005e0d3a002c00b018602e408480fd000e01740f38005005e489409b80cb0872052402d8164819717b437890948173056c005816901fa001c33b800b0186001401781090e4e02e402e8f91208604dc33e80cb0e7e072205cc0fd000e19dc00580c30e4e02e443981c9026d02e621c908f0095024e1a8834f03664432043c07300be021a005c0c90ec600bc2c281ad03f600643b585090126086405c800b043a070c17992c5003e222c83c924c81730064064876b0a12024c10c8585089627f478d91b70172058c26d8187249a409c3fc40cb823a062402d811e818f27344f240c59b1204ac6de40c38aea15dc0a340318e2e00c205fc40b098502de20583d08047105401140a3882e008a04ec3f10045026e1f98022812f1034011408f8822008a046c3cf0045022e2078022811315142d9400f8ad6003a043c56d001d020e2b7800e810311240074079889e003a03ac451001d01c6222800e80db165c007406989f6003a033c4fd001d017e2bf800e809b13d40074033819600ca020c6f1238d00fe03880d28073022460b403389320a0a013c0191de9009601280270c8200cc526864713f6286c52585eb02f2282a019c0190c8e1d8c01280270c821ab435d8e870fae10cc79b8f4b1d26007429e803909be16d400d82390046036c04580410e1228cca2f851f0a4200cc026803f0e260794070404d9826305c0d08b5480832abc6088205058618dc6eb403f9d2601042198f4b1e6e3a1c06d803f17ee497444e87e30322030a01fc129044e01b400192e31c22356ca2f815114d20b1c6c192a31b6500e63eb8e93008210cc9018f4b01b61c24519945f02a2147c29084f509563e3c2d940278d7610cc79b8118804b1d8c51b8f4a803300fc325805f003203ac02f8019007e191c8d78707004e4fb401286af01c5009e02f803f0c8e006438391af0e8600e401381cb0b6100e600c803f0e0e191c8d78743010e16c2013c05f007e191c32580230032009c085818102c6048a013c05f007e191c00c91af0e0e1d0c1268f2a803300fc3838743027600646bb8647004e0e1c06a875d042e0344347917d0cc200e44f681a9154e4b5c543811b14ea17fc1a3804d00d22afc7c58ee300cd01a601f87070e86192c242907900cf028c278404d807e03540688707007245f4347875d0e8616c47a5804c80bf019c01f864b19b603aa01fc027070e03543ae813b0e1e017c07e8183005e00fc00381b10ea601740f9867d0d5e3f2c8fb819a80bf1d7406a813b01a2019c079800703ae060c007804b026e04cc04e8120804f009c02f80d5000a0bb2013c0270c5a0212013c02700cf035441f40278c8e085c32580230e0e006406a802702760bb406887430cc227b43c683d90d1e00e41f181bf00ce28bc59b8ae31702078c5ce4067a34a1c8c8f481ce80b30f2c011404d81b21afa019c6e71cd500963ae87510eaa0dfc5c940198c763c1400c8641005d006606a8019046245f432081c1000e524c02e40198c86006434a813b1e0a47c406a875d0d7e37dc8f440198c861a543ae8c991f76006431d86411d8a001c09d80d5033e3c14007872b00460afc1aa81771f4e3b640eb81f91d620f2c0344019804604ec06a8019004a01dc05480b522fa13ac8c0800f0c8218ec0c6805d0332001c1f384c11cb500be017805907a60164019919502ae013402c803305160b4c1489195005e001403380f7011a27dc4e08b1d102a148a02cc005009a00cc145829105a60b6c8ca802f01aa0d5407e81f300ea01e40078ed1011a02041bc8059206d020600789c101762c7419c86e9068a4d54291912307660ffc0f581d280f301e44e08b1d068a06cc66c407997520b3c09e4075809a00cc145919506fe02fa019c04d00660dfc1be80fd235e1c3c7dd81d0809313040114033805e013406a8355009203f40028033000e01d433b8168806700cc0f44075821204dc98d81ff046200140e48e61010242bc08a404981fa0134024816b1d4607b41cc821a80930d5406a802f01fa07cc007804900b3056c02c40699cfa052202cd1f7009607540844049809a01241a88059011a4ff2033c2f319d9016607e82f1043500be02680d5009203f492691d9019246bc1a286bd005d01360248347249a013414282bf04be0174394834700920d5400280fd03e606142b981370a2e0212026c04d001e01d402c8347009215fc0348184809b097c03a80fd01aa0164011825b009215140cf800700ba0924026829300f2019c063815e80eb0d1c024924c80d3097c07e834304b60d1c15a807501aa00141e1814d0afe3994043808d159a0bbc0be83e303664fc425884b50789019e2f68671087208d41e583ec80b303f412d804900b20136143821b009a078202cc64322d207fc002825f00ba03f40038671056a01d406a83550526021c02c823100ce0de405b8339000605ec0348207084e3792034c09b018a016c09240678462190c0ff80fd000e017498783c100ce)))) (q (q (ReplayFast.packedGroup 6 0x188408780630b0e012441188251002230c42282f927ba13b40748037041e14743e68525012a095c1d7802280930e34024838a80c7299c024923a80c304a40024049831e0432014c787101e23dc4128eeb071a00a41c540478bd60b8c1ab8701000e0c147b98193101a20444078801114a20943bd86250716015c08640038eca000a021c141000500860a58002803f026c001401d80c2000a002c073000701a4036804700fe02542c88005008e01fc04a80eb008e000c03f906100f202548f5804b009201940568063003a08dc0359283243a024c0c08a9902220082002c027008e01fc04a9061243a01ea001c003000a011a001c06d008e01fc0238f4500e2010c0138019008e418403c8fe9201a3a2400e801f0472016491480ad015602bc05083c10812000c0c88ddf012e3772038c0b100e1010e0138fe900863af47cb40b1a58e011a038c027008e41847f4900d18d210d44d28047201a01c48b18d85025636e2001c003044e011c4a680bb060233dc058822f1b0d02ee71980971c6902e600c8a52801b016403c815900190046008817e816b004458e400582860012059c011017502c63c48004815300441ec40a180222fb204fc0111245026e1998004812b14e400240938e160012048c7090009022e3b18004811300445cf4087802228b2042c0110109020e008894a81030044504407d80222b82039c011066d0186391800480a30044534404580222a2a01acdcd25ca3762006c0050c96001403c80611ada00d475f81411a8e3be46a5818f2406003419990671abe015c0228d5d053201446ab823f06be026c7ba40518c2e0142022c0051d1a02b40228117047618f49244061806a00141d98e8d015e412c31e8e62806b00140f88d6b011635b404f92031aba00d46af86470c8243dc2449163047e355c0218b49000a07c46b58061015e022c6b6809f1aba00d46af9203001a102430d863d06be3e5c6ab4035800a35ac03c81f12406003401a808b1ada027c6ae8055250650c498081410d5e352c00f8d471aea063c06082a70c82004400690f70812437c36b849f0e8a09a446f405f8a820012016c02d000900be00287630c8e2d5433b80c9168500b602f90f2801f01f42da8231001e021c6b3802d1b1600bc4dd807301ca2b4c08387a30f563de47e285c921fa22ea039c0050a7a395a017c011012100b60078079005a04fc0d185ee805b003c043807d005a020403c8d671b8239642838e57026205044dd402d8b16040a007c01100f2003c39d8315035e0504016400f801e01cc002801100fa021c007835500f200bc19989bb010a06ec044816d015e30c4582402f802200140ad83550b6a08c439d80bb15a601cc381858b005e284471b88ef0a4a21d4384851d09da22c2007c011010e01f42da80831376024c044805f009a3f5c00740898b6a1cec2c5802f0111024e008905520b902260088d731b1a04ac4c78dc281070014008808700fa16d439d807902520ccc05d80830b1600bc04440838022001439d83330a1202ec2da805f0356428c87c86eb001e020c049801f1ee1024e0028011017606cc7ec8709009a147c1dd90e48113363488f8d9c810f01f4044808700df016403740878022022407f807d0b6a08c404281bb010d0246094833700f102264dd814b00f1021e09a85ca81030044042835715a501e6002864b00f101fe29e800480f300148c7807880f731a402286b124922ccc8db4079800a46348068e41000a01e490e8c690c8e031a03cc0791b7a04a403d8e51025e04c46c480ef1ac901ee0028539000a04a47f48d3300f236f48f587810b2201949418d651c8237840568e2d0262031403d8e510286142c283878f05fe1c2c7248e530a0220ec3ea83ab09420fec764861b0142000a03cc12900f201a40088005293606e497d8fcf034a19141914079825223b47d9949b1aca362409684351ca101de2c290f3000901d600286471495006e1aa904314350046002801b0e460042038c78120c201940318d611aca02bc00f80970812358a036c641000901a68de8004804b009400240678b0e162c02ec05f00150046002823d000a004409480590ece017494183a680bb0044094805929350046002864700b20f8c3b3805d018e16446ee801122e205bc619405da2da001202cc64b0009011e8c68004807719dc02c89c48063089c3a0402f83660222016c9c301f2049a005c073001d001e17187031041001600c80050242002c395809101aa33840168231000e0e3c0ff402d80320424002812100161cac0a780d519c248dc118804b000e3b1421b858b0cf204dc106873116ca39d2005c0730032017c0058077015202c405980b50a12021c07d93f08017017c0158031001600ec03f802f008e1bac033834d06a200b415a8100808f017c002800f0106175c0408463030900ee002803b0dce1ba437081448077017c01d804d010500ee018800b01f6017c0158019000a00ec0078b3f0bae0614023805d06a2024c89180ad00e2025202ed2f91daa01c48959470807700c4005805f000a1bac03483511d864cf422a826112f63b548558007030a065c30c400b80be01b4005403180be006400280d1007600c403c8087010612e4864403ba41a0d441a786e9191900c602f800501a200bc03f8031030a011c1ad9123005a0d4401d80cf2751) (ReplayFast.packedGroup 5 0x433f867d000e181417f873b160e241c01b89f0800f17ac1ab8701044e001c02980571529001e003822706ae003c181810f0de217ac00582e905ce089c00e83570d061a1438080150c4a22a445388a5112e20a442488f307160e3498182c7036e064c137858703ee04bc0dd88850b1e0104019804b03de028a00ac10f012200741f785210a3e161c0268a6724764c0c0c782c711de23c40fa88750fbe090c3dd820902ba1dc42ad400f8de217ac003800b05d20b9c1138091003a0d5c00082ff0d061a14380880d10221e1c4078895114a23dc4128c7126060e2c1c683ef0b0e0b1c0c98519009a01048578033001e10cc04e827b04120234305400b8e021c9c461880d1edd001e2f58091003a0d5c34186850e0213b436a8007044e3dbc7b988110b0e229474b8c70800f1b541ab8701000e0c1c4088029114a015407a400789da024400e8053021e3d8c03140018d061a1438087270de60b8c00085eb000e0074048808506ae011c02a8227005228a408780630092161c41188c309da1472003c00127be19e410693ac80030004003802704d20b8c054808705ee089c9314007804e000417186f30d061a143808727000e015430e82290c420114514803d1dba211445193dd234e082c005923b002e04ac00a4017833a03b4808401586ae0e2c413923b033a161c9ee820b01da13b48d386f30e4e04b4033805d0a8e13bc787827b0406005c33d8277019a216c41a83d7017e008a005c0010e021a143418007007a3b749ee80550c3a08a40228a290e4e0b8c37988a309da469c1ab8273002a299c78785870ae6151c0054015831e3d7c7968014807b1c0434286830002015430e8229008a28a4310835705c61bcc393882511e20e341c5930303260b1413c80150c6620c403287a110da09cc13a82f7100a1ffc423878301da087c7bc8eef025e09b405380a309de02dc01e827a80cb064c17186f30b7201948d387ff0f06151c053406582560a02022c35705c61bcc393880d0f0e203c40088c311ee20949ee91a701d24c0c1c6838b0416064c162827304f209ec433888109de16e42c7400786ae0b8c79486f305fe1c9c76380071ee620344078193100220949ee838b058a09cc43385b9000a2444094828080030b8c33f867d000201141ab8f6f101e20941c582bf0116009435f4045804e0bfc39d80830112011401bcf91214a097c00480b30dce1ba437093db0389002695d8f91214a097c05a86e927fd00060008027010d000617186850e020d5c01b80530002002404c92f11632203c10788250f9e0b2c1c5403781220d5c17186f30d061a14380872700523b1c514861d0452)) (q (ReplayFast.packedGroup 4 0x3c0048077002219c433b802f17aa410c01f906906aa0afc0ca4011800a003c103800a801f01dc042800d00021c0400286f3147619dc00788e7005a25d42bb8a4f1e12016c00d400f810a000454f8a1b05d619dc0008013164e15dc027400d8116032400280b9040e00645ec86770017035411880128013000411383570011001e315802c800b00140034009a7121d0447886d31851001e0138b02800b0064585806d160a0164393808b000600ec0648af08007022c2b9802a800319f433f80010016000c01380050c361c9c5aa8b59143600bc56985eb0316017c10380a48007009c003800303fa002c000867f0e7619f40048a22800f009c001800b000219fc0068006801300240c8400d800607f400580010e76064433e80088007000c33f800100161cec5ac80272306085c33e80368007000c00580608007002c00086830d0a001402c801d0042000c0219203004a003c0068dab1afe3454060822c801f354c6d28d7b1a220394060818f04b1003630d8621011e00d40068da901ce35f2005c67d00b2007c0458f4b25061afa003cbe116d5000600380010cfe2c1c33e802700fa027c17f861b0e76020400892e3006e0142003c001000e282c1648227058620943ef8244800f000433f867d000e0bfc39d8b07004e24ac01b8a72800f) (q (ReplayFast.packedGroup 2 0x1b40008019183a1c9c6088005149a081c0018aef0cee01dc5e94001810a009c003801f000a002c004800f000200345aa400f801200e2003c009004e003c06a80390e02000402581bb00de001a007c02700122792006c2e306ae00c2005c075001300143028077001e081c004896500150026042800d0002) (ReplayFast.packedGroup 0 0x4e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33559 : (runProg 6 (evenMask 217) (s33559,get4 s33559 0) p33559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h4 h28 h30 h42 h64 h68 h78 h84 h90 h93 h106 h107 h116 h118 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33559 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3564,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z873,(R Z5069 u84 84),Z873,Z873⟩,⟨(R u107 Z1796 107),(R (R Z5764 u42 42) u106 106),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u121 Z2551 121),Z7554,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R Z271 u14 14),Z3754,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1102 u30 30),Z5216,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1959,(R Z6254 u28 28),Z1959,Z1959⟩,Z2838⟩,⟨⟨Z443,Z4019,Z443,Z443⟩,⟨Z1358,(R (R (R Z5375 u42 42) u90 90) u106 106),Z1358,Z1358⟩,⟨(R u107 Z2219 107),Z6932,(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R u57 Z3029 57)⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z4587 u42 42) u106 106),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1597,Z5603,Z1597,Z1597⟩,⟨(R u126 Z2388 126),(R Z7217 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3614,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R Z5096 u84 84),Z917,Z917⟩,⟨(R u68 Z1851 68),(R (R Z5785 u42 42) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2632,(R Z7596 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z314 7),Z3786,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),Z5263,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),Z6374,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2864⟩,⟨⟨(R u107 Z529 107),Z4248,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1386,(R Z5404 u90 90),Z1386,Z1386⟩,⟨(R u107 Z2240 107),Z6976,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u71 Z733 71),(R Z4753 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1654 u94 94),Z5642,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u107 Z2434 107),Z7402,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3397⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3651,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5144 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1899,Z5843,Z1899,Z1899⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7743 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u7 Z336 7),Z3833,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1184,Z5294,Z1184,Z1184⟩,⟨Z2041,(R Z6550 u28 28),Z2041,Z2041⟩,(R u57 Z2935 57)⟩,⟨⟨(R u68 Z580 68),Z4421,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5450,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2287,Z7023,Z2287,Z2287⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z782 u14 14),Z4802,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u65 Z1703 65),Z5681,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2467,Z7456,Z2467,Z2467⟩,Z3449⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3694,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u93 Z1060 93),(R Z5181 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1928,Z6102,Z1928,Z1928⟩,Z2758⟩,⟨⟨(R u71 Z370 71),Z3875,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,(R Z5346 u90 90),Z1235,Z1235⟩,⟨Z2071,Z6890,Z2071,Z2071⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z625 u29 29),Z4551,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1578,Z5482,Z1578,Z1578⟩,⟨Z2330,(R Z7129 u28 28),Z2330,Z2330⟩,(R u126 Z3294 126)⟩,⟨⟨(R u1 Z814 1),(R (R Z4860 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,Z5731,Z1757,Z1757⟩,⟨Z2503,(R Z7526 u28 28),Z2503,Z2503⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3570,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z880,(R (R Z5075 u84 84) u90 90),Z880,Z880⟩,⟨(R Z1814 u67 67),(R (R Z5769 u42 42) u106 106),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R Z2582 u52 52),Z7560,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u78 Z288 78),Z3759,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1114,Z5240,Z1114,Z1114⟩,⟨(R Z1973 u118 118),Z6306,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R Z2849 u56 56)⟩,⟨⟨(R u78 Z467 78),(R Z4143 u84 84),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1365 u28 28),(R (R (R Z5380 u42 42) u90 90) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2223 107),Z6947,(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4643,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1614,(R (R Z5611 u42 42) u106 106),Z1614,Z1614⟩,⟨Z2403,(R Z7252 u28 28),Z2403,Z2403⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z932,(R Z5119 u84 84),Z932,Z932⟩,⟨(R u68 Z1857 68),Z5822,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u116 Z2642 116),(R Z7649 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3792,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),(R (R Z5269 u42 42) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2010 71),(R Z6409 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2877⟩,⟨⟨Z546,(R Z4284 u90 90),Z546,Z546⟩,⟨Z1391,(R Z5414 u90 90),Z1391,Z1391⟩,⟨Z2260,(R Z6982 u28 28),Z2260,Z2260⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z742 71),(R Z4762 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,Z5657,Z1659,Z1659⟩,⟨(R u107 Z2439 107),Z7406,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3658,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R (R (R Z5150 u42 42) u84 84) u106 106),Z1023,Z1023⟩,⟨Z1905,Z5852,Z1905,Z1905⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7749 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u7 Z343 7),Z3854,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1203,Z5301,Z1203,Z1203⟩,⟨(R Z2054 u56 56),Z6586,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u57 Z2940 57)⟩,⟨⟨Z585,Z4443,Z585,Z585⟩,⟨(R u93 Z1490 93),Z5458,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2297,Z7068,Z2297,Z2297⟩,Z3254⟩,⟨⟨(R u78 Z788 78),(R (R Z4828 u42 42) u106 106),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1713,Z5694,Z1713,Z1713⟩,⟨(R Z2478 u64 64),Z7493,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3725,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R Z5195 u90 90),Z1076,Z1076⟩,⟨Z1934,(R Z6130 u28 28),Z1934,Z1934⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u1 Z396 1),Z3879,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1251 57),(R (R (R Z5353 u42 42) u90 90) u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u120 Z2076 120),Z6894,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u78 Z632 78),(R (R Z4564 u42 42) u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u93 Z1582 93),Z5494,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2342 u125 125),Z7146,(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u65 Z840 65),(R (R Z4864 u42 42) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1762 u106 106),Z5737,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2507,Z7533,Z2507,Z2507⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3577,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,(R (R Z5083 u84 84) u90 90),Z897,Z897⟩,⟨Z1823,(R (R Z5774 u42 42) u106 106),Z1823,Z1823⟩,⟨(R u116 Z2589 116),Z7580,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z292,Z3764,Z292,Z292⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5248 u42 42) u106 106),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1977,Z6334,Z1977,Z1977⟩,(R u120 Z2854 120)⟩,⟨⟨Z514,(R Z4165 u84 84),Z514,Z514⟩,⟨Z1370,(R Z5393 u90 90),Z1370,Z1370⟩,⟨(R u107 Z2230 107),Z6952,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z713 7),Z4668,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5616 u42 42) u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2426 u43 43),(R Z7322 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z943,(R Z5125 u84 84),Z943,Z943⟩,⟨(R u68 Z1862 68),Z5827,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u116 Z2646 116),(R Z7694 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3806,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R (R Z5273 u42 42) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),(R Z6454 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u120 Z2912 120)⟩,⟨⟨Z559,(R Z4311 u90 90),Z559,Z559⟩,⟨Z1427,Z5435,Z1427,Z1427⟩,⟨(R (R Z2266 u42 42) u43 43),(R Z6995 u28 28),(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u71 Z749 71),Z4773,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),(R (R Z5664 u42 42) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2446 107),(R Z7413 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3670,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1046,(R (R (R Z5155 u42 42) u84 84) u106 106),Z1046,Z1046⟩,⟨Z1914,Z5871,Z1914,Z1914⟩,⟨Z2722,(R Z7759 u28 28),Z2722,Z2722⟩⟩,⟨⟨(R u71 Z362 71),Z3861,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1210,(R Z5314 u90 90),Z1210,Z1210⟩,⟨Z2058,Z6678,Z2058,Z2058⟩,(R u57 Z2945 57)⟩,⟨⟨(R u68 Z589 68),(R (R Z4475 u42 42) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5465 u42 42) u106 106),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2313,Z7087,Z2313,Z2313⟩,(R Z3258 u125 125)⟩,⟨⟨(R u78 Z798 78),Z4842,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R Z1733 u42 42),(R (R Z5711 u42 42) u106 106),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2485,Z7500,Z2485,Z2485⟩,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3732,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,(R Z5201 u90 90),Z1088,Z1088⟩,⟨Z1946,Z6166,Z1946,Z1946⟩,(R u62 Z2777 62)⟩,⟨⟨(R u65 Z418 65),Z3883,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R (R Z5363 u42 42) u90 90) u106 106),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u57 Z2102 57),Z6898,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u78 Z679 78),(R (R Z4571 u42 42) u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1586,Z5505,Z1586,Z1586⟩,⟨(R Z2347 u125 125),Z7163,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3318⟩,⟨⟨(R u65 Z849 65),(R (R Z5057 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1768,Z5742,Z1768,Z1768⟩,⟨(R u57 Z2518 57),Z7539,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3610,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z913 u84 84),(R Z5089 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1844 u4 4) u52 52),(R (R Z5779 u42 42) u106 106),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R Z2611 u118 118),(R Z7591 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z303 7),Z3780,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1135 7),(R (R Z5258 u42 42) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),Z6358,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u120 Z2859 120)⟩,⟨⟨Z522,(R (R Z4215 u42 42) u106 106),Z522,Z522⟩,⟨Z1375,(R Z5399 u90 90),Z1375,Z1375⟩,⟨(R u107 Z2236 107),Z6958,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3071⟩,⟨⟨(R u7 Z720 7),Z4691,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1642,Z5628,Z1642,Z1642⟩,⟨Z2430,(R Z7356 u28 28),Z2430,Z2430⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5132 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1879,Z5837,Z1879,Z1879⟩,⟨Z2665,(R Z7737 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z331 71),Z3823,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),Z5287,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),(R Z6534 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u120 (R u116 Z2922 116) 120)⟩,⟨⟨(R u68 Z574 68),Z4339,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5443,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2276 107),Z7003,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩,⟨⟨Z768,(R Z4784 u90 90),Z768,Z768⟩,⟨(R u65 Z1695 65),(R (R Z5668 u42 42) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2458,(R Z7445 u28 28),Z2458,Z2458⟩,Z3441⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3689,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1053,(R Z5167 u84 84),Z1053,Z1053⟩,⟨Z1922,Z6046,Z1922,Z1922⟩,⟨Z2743,Z7788,Z2743,Z2743⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z3866,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u120 Z1223 120),(R Z5326 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2067,Z6886,Z2067,Z2067⟩,(R u121 Z2949 121)⟩,⟨⟨Z595,(R (R Z4515 u42 42) u106 106),Z595,Z595⟩,⟨Z1562,(R (R Z5469 u42 42) u106 106),Z1562,Z1562⟩,⟨Z2320,(R Z7097 u28 28),Z2320,Z2320⟩,(R Z3263 u125 125)⟩,⟨⟨Z803,Z4847,Z803,Z803⟩,⟨Z1739,(R (R Z5716 u42 42) u106 106),Z1739,Z1739⟩,⟨Z2493,Z7517,Z2493,Z2493⟩,Z3505⟩⟩,⟨⟨⟨Z247,Z3738,Z247,Z247⟩,⟨(R Z1097 u30 30),(R Z5207 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1952,Z6214,Z1952,Z1952⟩,(R u62 Z2790 62)⟩,⟨⟨(R u65 Z427 65),Z3997,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5369 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6911,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3018⟩,⟨⟨(R u78 Z685 78),(R (R Z4576 u42 42) u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u93 Z1591 93),(R (R Z5598 u42 42) u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u62 Z2362 62),Z7207,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3323⟩,⟨⟨(R u65 Z856 65),(R Z5062 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1790 u43 43),Z5749,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2544 121),Z7546,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z875,(R Z5071 u84 84),Z875,Z875⟩,⟨(R u107 Z1799 107),(R (R Z5766 u42 42) u106 106),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2556,Z7556,Z2556,Z2556⟩⟩,⟨⟨(R Z272 u14 14),Z3756,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1103,Z5236,Z1103,Z1103⟩,⟨Z1963,Z6270,Z1963,Z1963⟩,Z2842⟩,⟨⟨(R Z461 u14 14),Z4035,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1362 u28 28),(R (R (R Z5376 u42 42) u90 90) u106 106),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2220 107),Z6934,(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u57 Z3031 57)⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4623,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1598,Z5606,Z1598,Z1598⟩,⟨(R u126 (R u78 Z2390 78) 126),Z7219,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3334⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z919,(R Z5098 u84 84),Z919,Z919⟩,⟨(R u116 Z1852 116),(R (R Z5788 u42 42) u106 106),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2635 u52 52),(R Z7633 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z315 7),Z3787,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),Z5264,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),Z6382,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2865⟩,⟨⟨(R u107 Z535 107),(R Z4264 u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1388,(R Z5406 u90 90),Z1388,Z1388⟩,⟨(R u107 Z2241 107),Z6977,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u116 Z3117 116)⟩,⟨⟨(R u71 Z736 71),(R Z4756 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1655 u94 94),(R (R Z5653 u42 42) u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2435,Z7403,Z2435,Z2435⟩,Z3412⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3653,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R Z5146 u84 84),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨Z1900,Z5845,Z1900,Z1900⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7744 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u7 Z337 7),Z3835,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1193,Z5296,Z1193,Z1193⟩,⟨(R Z2051 u56 56),(R Z6554 u28 28),(R Z2051 u56 56),(R Z2051 u56 56)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u68 Z581 68),(R (R Z4431 u42 42) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u93 Z1484 93),(R (R Z5454 u42 42) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2294 u106 106),Z7024,(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R Z3234 u64 64)⟩,⟨⟨Z783,(R (R Z4803 u42 42) u106 106),Z783,Z783⟩,⟨(R u65 Z1704 65),Z5682,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2472,Z7480,Z2472,Z2472⟩,Z3469⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u67 67) 68) u84 84),Z3696,(R (R u68 (R Z191 u67 67) 68) u84 84),(R (R u68 (R Z191 u67 67) 68) u84 84)⟩,⟨(R u93 Z1064 93),(R Z5182 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1930,Z6110,Z1930,Z1930⟩,Z2761⟩,⟨⟨Z387,Z3876,Z387,Z387⟩,⟨(R u57 Z1239 57),(R Z5347 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u120 Z2072 120),(R Z6891 u28 28),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R (R Z4559 u42 42) u106 106),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R Z1579 u29 29),Z5486,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2332,(R Z7130 u28 28),Z2332,Z2332⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u1 Z817 1),(R (R Z4861 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1759 u106 106),Z5732,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2504,(R Z7527 u28 28),Z2504,Z2504⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z881,(R (R (R (R Z5078 u42 42) u84 84) u90 90) u106 106),Z881,Z881⟩,⟨Z1818,(R (R Z5770 u42 42) u106 106),Z1818,Z1818⟩,⟨(R Z2584 u52 52),Z7565,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨Z289,Z3760,Z289,Z289⟩,⟨(R (R Z1124 u94 94) u118 118),Z5241,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z1974 u118 118),(R Z6310 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R Z2850 u56 56)⟩,⟨⟨(R u78 Z477 78),(R (R (R Z4151 u42 42) u84 84) u106 106),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1366 u28 28),(R (R (R Z5381 u42 42) u90 90) u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2224 107),(R Z6949 u28 28),(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R u121 Z3048 121)⟩,⟨⟨Z705,Z4647,Z705,Z705⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5612 u42 42) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2404,Z7260,Z2404,Z2404⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3620,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z938,(R Z5120 u84 84),Z938,Z938⟩,⟨(R u116 Z1858 116),Z5823,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2643 116),(R Z7688 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3801,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R (R Z5270 u42 42) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),(R Z6410 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u120 (R u116 Z2909 116) 120)⟩,⟨⟨Z547,(R Z4292 u90 90),Z547,Z547⟩,⟨Z1392,(R Z5417 u90 90),Z1392,Z1392⟩,⟨Z2261,Z6986,Z2261,Z2261⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z745 71),(R Z4768 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1663 1),Z5658,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2440 107),Z7407,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1024,(R (R (R Z5151 u42 42) u84 84) u106 106),Z1024,Z1024⟩,⟨Z1908,Z5856,Z1908,Z1908⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7754 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u7 Z344 7),Z3858,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1205 u56 56),Z5302,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2055 u56 56),Z6614,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u68 Z586 68),Z4448,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5460,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2300,Z7077,Z2300,Z2300⟩,Z3255⟩,⟨⟨(R u78 Z795 78),Z4838,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1724,Z5704,Z1724,Z1724⟩,⟨(R Z2480 u64 64),Z7495,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3475⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3726,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R Z5197 u90 90),Z1077,Z1077⟩,⟨Z1937,Z6138,Z1937,Z1937⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u1 Z398 1),Z3880,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5355 u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2078,Z6895,Z2078,Z2078⟩,(R u121 Z2963 121)⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R (R Z4565 u42 42) u106 106),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R u93 Z1583 93),Z5495,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2344 u125 125),Z7147,(R Z2344 u125 125),(R Z2344 u125 125)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u65 Z843 65),(R (R Z4866 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1763 u106 106),Z5738,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 Z2509 57),Z7534,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3579,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,(R (R Z5084 u84 84) u90 90),Z909,Z909⟩,⟨Z1829,(R (R Z5775 u42 42) u106 106),Z1829,Z1829⟩,⟨(R u116 Z2590 116),(R Z7588 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u78 Z293 78),Z3775,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5250,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1981 7),Z6338,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u120 Z2855 120)⟩,⟨⟨(R Z515 u43 43),(R Z4183 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1372,(R Z5395 u90 90),Z1372,Z1372⟩,⟨(R u107 Z2233 107),Z6954,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u7 Z714 7),Z4679,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1637,Z5625,Z1637,Z1637⟩,⟨(R Z2427 u43 43),Z7337,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z961,(R Z5127 u84 84),Z961,Z961⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5830,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u116 Z2647 116),(R Z7733 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3820,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R (R Z5275 u42 42) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),Z6478,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u120 Z2913 120)⟩,⟨⟨(R (R Z571 u4 4) u28 28),Z4321,(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨Z1430,Z5436,Z1430,Z1430⟩,⟨(R u107 Z2273 107),(R Z6996 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z751 71),(R (R Z4774 u42 42) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),(R (R Z5665 u42 42) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2451,Z7415,Z2451,Z2451⟩,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3671,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1047 u29 29),(R (R (R Z5156 u42 42) u84 84) u106 106),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1919,Z6030,Z1919,Z1919⟩,⟨Z2735,(R Z7760 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z363 71),Z3862,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1212 120),(R (R (R Z5317 u42 42) u90 90) u106 106),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2059 120),Z6690,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u68 Z590 68),(R (R Z4476 u42 42) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5466 u42 42) u106 106),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2316,Z7088,Z2316,Z2316⟩,(R Z3259 u125 125)⟩,⟨⟨(R u78 Z799 78),Z4843,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1734 u42 42),(R (R Z5712 u42 42) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2488,(R Z7502 u28 28),Z2488,Z2488⟩,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3733,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1089,(R Z5202 u90 90),Z1089,Z1089⟩,⟨Z1948,Z6174,Z1948,Z1948⟩,(R u62 Z2780 62)⟩,⟨⟨(R u65 Z421 65),Z3884,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5365 u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2105 u42 42) u43 43),Z6900,(R (R Z2105 u42 42) u43 43),(R (R Z2105 u42 42) u43 43)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u78 Z680 78),(R (R Z4572 u42 42) u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1588,Z5508,Z1588,Z1588⟩,⟨Z2348,Z7164,Z2348,Z2348⟩,Z3319⟩,⟨⟨(R u65 Z851 65),(R Z5058 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1771,Z5743,Z1771,Z1771⟩,⟨(R u121 Z2538 121),Z7541,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3611,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5092 u42 42) u84 84) u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u116 Z1847 116),(R (R Z5781 u42 42) u106 106),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2613,(R Z7592 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z306 7),Z3782,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),Z5260,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),(R Z6362 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u120 Z2860 120)⟩,⟨⟨(R u107 Z523 107),(R (R Z4216 u42 42) u106 106),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1377,(R Z5401 u90 90),Z1377,Z1377⟩,⟨(R u107 Z2237 107),(R Z6961 u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u7 Z722 7),Z4719,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1649,Z5636,Z1649,Z1649⟩,⟨Z2431,Z7364,Z2431,Z2431⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R (R Z5138 u42 42) u84 84) u106 106),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1893,Z5839,Z1893,Z1893⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7738 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u71 Z332 71),Z3824,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),Z5288,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2024,(R Z6538 u28 28),Z2024,Z2024⟩,(R u120 (R u116 Z2923 116) 120)⟩,⟨⟨Z575,Z4347,Z575,Z575⟩,⟨(R Z1443 u90 90),(R (R Z5444 u42 42) u106 106),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u107 Z2277 107),Z7010,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3211⟩,⟨⟨Z777,(R (R (R Z4789 u42 42) u90 90) u106 106),Z777,Z777⟩,⟨(R u65 Z1698 65),(R (R Z5670 u42 42) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2459,(R Z7447 u28 28),Z2459,Z2459⟩,Z3443⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3690,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u93 Z1054 93),(R Z5170 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1923,(R Z6062 u28 28),Z1923,Z1923⟩,⟨Z2744,Z7803,Z2744,Z2744⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z3868,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u120 Z1224 120),(R Z5341 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2068 120),Z6887,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u121 Z2951 121)⟩,⟨⟨Z599,(R (R Z4516 u42 42) u106 106),Z599,Z599⟩,⟨Z1563,(R (R Z5471 u42 42) u106 106),Z1563,Z1563⟩,⟨Z2321,Z7099,Z2321,Z2321⟩,(R u126 Z3291 126)⟩,⟨⟨Z804,Z4848,Z804,Z804⟩,⟨Z1744,Z5726,Z1744,Z1744⟩,⟨Z2495,(R Z7522 u28 28),Z2495,Z2495⟩,Z3506⟩⟩,⟨⟨⟨(R Z268 u14 14),Z3739,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1098 u30 30),Z5211,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1954,Z6218,Z1954,Z1954⟩,(R u62 Z2792 62)⟩,⟨⟨(R u65 Z428 65),Z4004,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1312 u28 28),(R Z5371 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 Z2126 121),Z6920,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u78 Z687 78),(R (R Z4581 u42 42) u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u93 Z1592 93),Z5600,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u126 Z2377 126),Z7208,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3325⟩,⟨⟨Z859,(R (R (R Z5063 u42 42) u84 84) u106 106),Z859,Z859⟩,⟨(R Z1791 u43 43),(R (R Z5761 u42 42) u106 106),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2547 121),Z7547,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3568,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z877,(R Z5072 u84 84),Z877,Z877⟩,⟨(R u107 Z1802 107),(R (R Z5767 u42 42) u106 106),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2560,Z7557,Z2560,Z2560⟩⟩,⟨⟨Z286,Z3757,Z286,Z286⟩,⟨Z1105,(R (R Z5237 u42 42) u106 106),Z1105,Z1105⟩,⟨Z1965,Z6294,Z1965,Z1965⟩,Z2843⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4123 u84 84),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1363 u28 28),(R (R (R Z5377 u42 42) u90 90) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2221 107),Z6940,(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4628,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1604,(R (R Z5609 u42 42) u106 106),Z1604,Z1604⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z7249 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z922,(R Z5100 u84 84),Z922,Z922⟩,⟨(R u68 Z1853 68),Z5817,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2637 u52 52),(R Z7646 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z316 7),Z3789,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),Z5266,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),Z6386,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2866⟩,⟨⟨(R u107 Z538 107),(R (R (R Z4275 u42 42) u90 90) u106 106),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1389,(R Z5407 u90 90),Z1389,Z1389⟩,⟨Z2242,Z6978,Z2242,Z2242⟩,Z3120⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4758 u42 42) u84 84) u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1656 u94 94),Z5655,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2437,Z7404,Z2437,Z2437⟩,Z3413⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3654,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R (R Z995 u4 4) u28 28) u52 52),(R Z5147 u84 84),(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,⟨Z1902,Z5848,Z1902,Z1902⟩,⟨(R u116 Z2700 116),(R Z7745 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 Z338 7),Z3837,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1196,Z5297,Z1196,Z1196⟩,⟨Z2052,(R Z6558 u28 28),Z2052,Z2052⟩,(R u57 Z2938 57)⟩,⟨⟨(R u68 Z583 68),(R (R Z4432 u42 42) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u93 Z1485 93),Z5456,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2295,Z7026,Z2295,Z2295⟩,(R Z3235 u64 64)⟩,⟨⟨(R u78 Z785 78),Z4807,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1706,Z5683,Z1706,Z1706⟩,⟨(R Z2475 u64 64),(R Z7491 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3470⟩⟩,⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u84 84),Z3703,(R (R u68 (R Z192 u67 67) 68) u84 84),(R (R u68 (R Z192 u67 67) 68) u84 84)⟩,⟨(R u93 Z1067 93),(R Z5192 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1931,Z6114,Z1931,Z1931⟩,Z2764⟩,⟨⟨(R u1 Z389 1),Z3877,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1245 57),(R Z5350 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u120 Z2073 120),Z6892,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u78 Z629 78),(R (R Z4561 u42 42) u106 106),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u93 Z1580 93),Z5490,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2336,(R Z7132 u28 28),Z2336,Z2336⟩,(R u126 Z3302 126)⟩,⟨⟨(R u1 Z819 1),(R (R Z4862 u42 42) u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1760 u106 106),Z5734,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2505,(R Z7530 u28 28),Z2505,Z2505⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3574,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z882,(R (R Z5080 u84 84) u90 90),Z882,Z882⟩,⟨Z1819,(R (R Z5772 u42 42) u106 106),Z1819,Z1819⟩,⟨Z2585,(R Z7568 u28 28),Z2585,Z2585⟩⟩,⟨⟨(R u78 Z290 78),Z3762,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1125 u118 118),Z5246,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1975 u118 118),Z6318,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u120 Z2852 120)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4159 u84 84),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1367,(R Z5391 u90 90),Z1367,Z1367⟩,⟨(R u107 Z2226 107),Z6950,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z707 7),Z4659,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5613 u42 42) u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2405,Z7284,Z2405,Z2405⟩,Z3373⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3632,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z940,(R Z5121 u84 84),Z940,Z940⟩,⟨(R u68 Z1859 68),Z5824,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u116 Z2644 116),(R Z7692 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3803,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R (R Z5271 u42 42) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),(R Z6411 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u120 (R u116 Z2910 116) 120)⟩,⟨⟨Z550,(R Z4307 u90 90),Z550,Z550⟩,⟨Z1393,Z5432,Z1393,Z1393⟩,⟨Z2262,(R Z6992 u28 28),Z2262,Z2262⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 Z746 71),Z4769,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1666 1),Z5659,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2441,Z7408,Z2441,Z2441⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3663,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1030,(R (R (R Z5152 u42 42) u84 84) u106 106),Z1030,Z1030⟩,⟨Z1909,Z5858,Z1909,Z1909⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7755 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R Z360 u4 4),Z3859,(R Z360 u4 4),(R Z360 u4 4)⟩,⟨(R Z1206 u56 56),Z5308,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2056 u56 56),Z6638,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u68 Z587 68),Z4469,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5462,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2304,Z7082,Z2304,Z2304⟩,Z3256⟩,⟨⟨(R u78 Z796 78),(R (R Z4839 u42 42) u106 106),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1725,(R (R Z5709 u42 42) u106 106),Z1725,Z1725⟩,⟨Z2482,Z7496,Z2482,Z2482⟩,Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3727,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R (R (R Z5198 u42 42) u90 90) u106 106),Z1079,Z1079⟩,⟨Z1943,Z6150,Z1943,Z1943⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u1 Z402 1),Z3881,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1276 121),(R Z5357 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,Z6896,Z2083,Z2083⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u93 Z641 93),(R (R Z4567 u42 42) u106 106),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1584,Z5498,Z1584,Z1584⟩,⟨(R Z2345 u125 125),Z7153,(R Z2345 u125 125),(R Z2345 u125 125)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u65 Z845 65),(R (R Z4867 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1764 u106 106),Z5739,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 Z2512 57),Z7536,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3606,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5086 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1842 u4 4) u52 52),(R (R Z5777 u42 42) u106 106),(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,⟨Z2596,(R Z7589 u28 28),Z2596,Z2596⟩⟩,⟨⟨Z296,Z3776,Z296,Z296⟩,⟨Z1129,Z5252,Z1129,Z1129⟩,⟨(R u7 Z1984 7),Z6350,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u120 Z2856 120)⟩,⟨⟨(R Z518 u43 43),(R Z4184 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1373,(R Z5396 u90 90),Z1373,Z1373⟩,⟨(R u107 Z2234 107),Z6955,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z716 7),Z4687,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1638,Z5626,Z1638,Z1638⟩,⟨(R u107 Z2428 107),Z7347,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R (R Z5128 u42 42) u84 84) u106 106),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5833,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u116 Z2649 116),(R Z7734 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z326 71),Z3821,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R (R Z5276 u42 42) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),(R Z6494 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u120 Z2914 120)⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R (R Z4331 u42 42) u106 106),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨Z1439,Z5437,Z1439,Z1439⟩,⟨(R u107 Z2274 107),(R Z6997 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u126 Z3202 126)⟩,⟨⟨Z754,Z4778,Z754,Z754⟩,⟨(R u65 Z1692 65),(R (R Z5666 u42 42) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,(R Z7424 u28 28),Z2454,Z2454⟩,Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3675,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1049 u29 29),(R Z5165 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1920,Z6038,Z1920,Z1920⟩,⟨Z2740,(R Z7762 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z364 71),Z3863,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u120 Z1217 120),(R Z5321 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 Z2062 120),Z6884,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u57 Z2947 57)⟩,⟨⟨Z591,Z4484,Z591,Z591⟩,⟨Z1553,(R (R Z5467 u42 42) u106 106),Z1553,Z1553⟩,⟨Z2318,Z7089,Z2318,Z2318⟩,(R Z3260 u125 125)⟩,⟨⟨(R u78 Z800 78),Z4844,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1735,(R (R Z5713 u42 42) u106 106),Z1735,Z1735⟩,⟨Z2489,(R Z7512 u28 28),Z2489,Z2489⟩,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3735,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1092,(R Z5204 u90 90),Z1092,Z1092⟩,⟨Z1949,Z6178,Z1949,Z1949⟩,(R u62 Z2781 62)⟩,⟨⟨(R u65 Z422 65),Z3885,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1296,(R Z5367 u90 90),Z1296,Z1296⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6905,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u78 Z682 78),(R (R Z4573 u42 42) u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1589,(R (R Z5588 u42 42) u106 106),Z1589,Z1589⟩,⟨(R u62 Z2351 62),Z7166,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3321⟩,⟨⟨(R u65 Z853 65),(R Z5060 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1787 u43 43),Z5746,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2541 121),Z7542,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3612,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z915 u90 90),(R Z5094 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u68 Z1848 68),(R (R Z5782 u42 42) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2626,(R Z7593 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R u7 Z308 7),Z3783,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),Z5261,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),Z6366,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2862⟩,⟨⟨Z525,Z4223,Z525,Z525⟩,⟨Z1379,(R Z5402 u90 90),Z1379,Z1379⟩,⟨(R u107 Z2238 107),Z6965,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u7 Z723 7),(R Z4751 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1652,Z5638,Z1652,Z1652⟩,⟨(R u107 Z2432 107),Z7389,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3388⟩⟩,⟨⟨⟨(R Z61 u4 4),Z3647,(R Z61 u4 4),(R Z61 u4 4)⟩,⟨(R Z969 u67 67),(R Z5140 u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1894,Z5841,Z1894,Z1894⟩,⟨(R u116 Z2694 116),(R Z7741 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3825,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1175 71),Z5291,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2030,(R Z6542 u28 28),Z2030,Z2030⟩,(R u120 Z2924 120)⟩,⟨⟨(R u68 Z577 68),Z4364,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5446,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2278 107),Z7017,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3231⟩,⟨⟨(R Z779 u14 14),(R Z4793 u90 90),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1700 65),(R (R Z5671 u42 42) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2461,(R Z7448 u28 28),Z2461,Z2461⟩,Z3445⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u84 84),Z3691,(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R u68 (R Z188 u67 67) 68) u84 84)⟩,⟨Z1056,(R Z5174 u84 84),Z1056,Z1056⟩,⟨Z1924,Z6082,Z1924,Z1924⟩,⟨Z2745,Z7834,Z2745,Z2745⟩⟩,⟨⟨(R u71 Z368 71),Z3873,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u120 Z1228 120),(R (R (R Z5342 u42 42) u90 90) u106 106),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2069,Z6888,Z2069,Z2069⟩,(R u121 Z2952 121)⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4527,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R Z1574 u29 29),(R (R Z5472 u42 42) u106 106),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2323,Z7102,Z2323,Z2323⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨Z809,(R (R Z4849 u42 42) u106 106),Z809,Z809⟩,⟨Z1750,Z5728,Z1750,Z1750⟩,⟨Z2501,(R Z7523 u28 28),Z2501,Z2501⟩,Z3509⟩⟩,⟨⟨⟨(R Z269 u14 14),Z3750,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1100 u30 30),(R (R Z5212 u42 42) u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1955,Z6238,Z1955,Z1955⟩,Z2825⟩,⟨⟨Z436,Z4007,Z436,Z436⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5372 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2128 121),(R Z6922 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u78 Z693 78),(R (R Z4583 u42 42) u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u93 Z1594 93),Z5601,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u126 Z2382 126),Z7210,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3326⟩,⟨⟨Z864,(R Z5065 u84 84),Z864,Z864⟩,⟨Z1792,(R (R Z5762 u42 42) u106 106),Z1792,Z1792⟩,⟨(R u121 Z2548 121),Z7548,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3569,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z879,(R (R Z5073 u84 84) u90 90),Z879,Z879⟩,⟨(R u107 Z1808 107),(R (R Z5768 u42 42) u106 106),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2581 u52 52),Z7558,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u78 Z287 78),Z3758,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1108,Z5239,Z1108,Z1108⟩,⟨(R Z1971 u118 118),Z6298,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R Z2848 u56 56)⟩,⟨⟨(R (R Z463 u14 14) u42 42),(R (R Z4128 u84 84) u90 90),(R (R Z463 u14 14) u42 42),(R (R Z463 u14 14) u42 42)⟩,⟨(R Z1364 u28 28),(R (R (R Z5378 u42 42) u90 90) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2222 107),Z6946,(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u121 Z3045 121)⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4636,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1606,(R (R Z5610 u42 42) u106 106),Z1606,Z1606⟩,⟨Z2401,(R Z7250 u28 28),Z2401,Z2401⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,(R (R (R Z5117 u42 42) u84 84) u106 106),Z926,Z926⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5821,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u116 Z2640 116),(R Z7647 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3791,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),Z5267,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),Z6398,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2868⟩,⟨⟨(R Z540 u67 67),(R Z4283 u90 90),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1390,(R Z5411 u90 90),Z1390,Z1390⟩,⟨Z2259,Z6979,Z2259,Z2259⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u71 Z740 71),(R Z4760 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1658 u94 94),Z5656,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u107 Z2438 107),Z7405,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3656,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z5149 u42 42) u84 84) u106 106),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨Z1903,Z5849,Z1903,Z1903⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7747 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u7 Z342 7),Z3841,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1199,Z5299,Z1199,Z1199⟩,⟨(R Z2053 u56 56),(R Z6566 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z2939 57)⟩,⟨⟨Z584,Z4439,Z584,Z584⟩,⟨(R u93 Z1487 93),Z5457,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2296,Z7048,Z2296,Z2296⟩,Z3246⟩,⟨⟨(R u78 Z787 78),Z4826,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1712,Z5685,Z1712,Z1712⟩,⟨(R Z2477 u64 64),Z7492,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3471⟩⟩,⟨⟨⟨Z194,Z3706,Z194,Z194⟩,⟨Z1072,(R Z5193 u90 90),Z1072,Z1072⟩,⟨Z1933,Z6118,Z1933,Z1933⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u1 Z392 1),Z3878,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1250 57),(R Z5352 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u120 Z2075 120),Z6893,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R (R Z4563 u42 42) u106 106),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R u93 Z1581 93),Z5492,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2339,Z7140,Z2339,Z2339⟩,(R u126 Z3303 126)⟩,⟨⟨(R u1 Z823 1),(R (R Z4863 u42 42) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,Z5736,Z1761,Z1761⟩,⟨Z2506,Z7532,Z2506,Z2506⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3575,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z887,(R (R Z5081 u84 84) u90 90),Z887,Z887⟩,⟨Z1820,(R (R Z5773 u42 42) u106 106),Z1820,Z1820⟩,⟨(R Z2586 u52 52),(R Z7578 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u78 Z291 78),Z3763,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5247,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z1976 u118 118),Z6330,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u120 Z2853 120)⟩,⟨⟨Z493,(R Z4160 u84 84),Z493,Z493⟩,⟨Z1369,(R Z5392 u90 90),Z1369,Z1369⟩,⟨(R u107 Z2228 107),Z6951,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u7 Z710 7),Z4660,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5615 u42 42) u106 106),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2423 u43 43),Z7301,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3375⟩⟩,⟨⟨⟨Z35,Z3633,Z35,Z35⟩,⟨Z942,(R Z5122 u84 84),Z942,Z942⟩,⟨(R u116 (R u68 Z1860 68) 116),Z5826,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u116 Z2645 116),(R Z7693 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3805,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R (R Z5272 u42 42) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),Z6434,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u120 (R u116 Z2911 116) 120)⟩,⟨⟨Z553,(R Z4308 u90 90),Z553,Z553⟩,⟨Z1426,(R (R Z5433 u42 42) u106 106),Z1426,Z1426⟩,⟨(R (R Z2264 u42 42) u43 43),(R Z6993 u28 28),(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z748 71),Z4772,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1668 1),Z5662,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u107 Z2444 107),Z7410,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1044 u29 29),(R (R (R Z5153 u42 42) u84 84) u106 106),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1911,Z5859,Z1911,Z1911⟩,⟨Z2719,(R Z7758 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z3860,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R Z1207 u56 56),Z5309,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2057,Z6674,Z2057,Z2057⟩,(R u57 Z2944 57)⟩,⟨⟨Z588,(R (R Z4473 u42 42) u106 106),Z588,Z588⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5463,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2310,Z7086,Z2310,Z2310⟩,Z3257⟩,⟨⟨(R u78 Z797 78),Z4841,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1728,(R (R Z5710 u42 42) u106 106),Z1728,Z1728⟩,⟨Z2484,Z7498,Z2484,Z2484⟩,Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3729,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,(R Z5200 u90 90),Z1082,Z1082⟩,⟨Z1945,Z6154,Z1945,Z1945⟩,(R Z2771 u125 125)⟩,⟨⟨(R u65 Z415 65),Z3882,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R Z5359 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2100 57),Z6897,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u93 Z644 93),(R (R Z4568 u42 42) u106 106),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1585,Z5502,Z1585,Z1585⟩,⟨(R Z2346 u125 125),Z7158,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3317⟩,⟨⟨(R u65 Z847 65),Z4877,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,Z5741,Z1765,Z1765⟩,⟨(R u57 Z2515 57),Z7538,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3608,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5087 u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1843 u4 4) u52 52),(R (R Z5778 u42 42) u106 106),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨(R u116 Z2602 116),(R Z7590 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z302 7),Z3778,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1132 7),Z5254,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),Z6354,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u120 Z2857 120)⟩,⟨⟨(R Z519 u43 43),(R Z4187 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1374,(R Z5398 u90 90),Z1374,Z1374⟩,⟨(R u107 Z2235 107),Z6956,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u7 Z719 7),Z4688,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1640,Z5627,Z1640,Z1640⟩,⟨Z2429,(R Z7354 u28 28),Z2429,Z2429⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5131 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1871,Z5834,Z1871,Z1871⟩,⟨Z2658,(R Z7736 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z330 71),Z3822,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),Z5286,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),Z6518,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u120 (R u116 Z2921 116) 120)⟩,⟨⟨Z573,(R (R Z4332 u42 42) u106 106),Z573,Z573⟩,⟨(R (R Z1441 u84 84) u90 90),Z5438,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u107 Z2275 107),(R Z7000 u28 28),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u126 Z3205 126)⟩,⟨⟨Z758,Z4783,Z758,Z758⟩,⟨(R u65 Z1694 65),(R (R Z5667 u42 42) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2455,(R Z7434 u28 28),Z2455,Z2455⟩,Z3439⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3677,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u93 Z1051 93),(R Z5166 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1921,Z6042,Z1921,Z1921⟩,⟨Z2741,Z7787,Z2741,Z2741⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z3864,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1222,(R Z5325 u90 90),Z1222,Z1222⟩,⟨(R u120 Z2064 120),Z6885,(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u68 Z592 68),Z4485,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1560,(R (R Z5468 u42 42) u106 106),Z1560,Z1560⟩,⟨Z2319,Z7090,Z2319,Z2319⟩,(R Z3261 u125 125)⟩,⟨⟨Z801,Z4845,Z801,Z801⟩,⟨(R Z1737 u42 42),(R (R Z5715 u42 42) u106 106),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2490,Z7514,Z2490,Z2490⟩,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3737,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1095,(R Z5206 u90 90),Z1095,Z1095⟩,⟨Z1951,(R Z6194 u28 28),Z1951,Z1951⟩,(R u62 Z2789 62)⟩,⟨⟨(R u65 Z424 65),Z3886,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5368 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6907 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u78 Z683 78),(R (R Z4575 u42 42) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u93 Z1590 93),Z5590,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u62 Z2356 62),(R Z7205 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3322⟩,⟨⟨(R u65 Z854 65),(R Z5061 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,Z5748,Z1788,Z1788⟩,⟨(R u121 Z2542 121),Z7543,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5095 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u116 Z1850 116),(R (R Z5784 u42 42) u106 106),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2630,(R Z7594 u28 28),Z2630,Z2630⟩⟩,⟨⟨(R u7 Z309 7),Z3784,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),Z5262,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),Z6370,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2863⟩,⟨⟨(R u107 Z526 107),Z4247,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1384,(R Z5403 u90 90),Z1384,Z1384⟩,⟨(R u107 Z2239 107),(R Z6972 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u7 Z725 7),(R (R Z4752 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1653 u94 94),Z5639,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u107 Z2433 107),Z7398,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3390⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3649,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z971,(R Z5142 u84 84),Z971,Z971⟩,⟨Z1898,Z5842,Z1898,Z1898⟩,⟨(R u116 Z2695 116),(R Z7742 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z334,Z3830,Z334,Z334⟩,⟨Z1182,Z5292,Z1182,Z1182⟩,⟨Z2032,(R Z6546 u28 28),Z2032,Z2032⟩,(R u120 (R Z2928 u118 118) 120)⟩,⟨⟨Z578,Z4367,Z578,Z578⟩,⟨(R Z1445 u84 84),Z5448,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2286,Z7022,Z2286,Z2286⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z780 u14 14),Z4801,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u65 Z1701 65),Z5680,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2463,(R Z7449 u28 28),Z2463,Z2463⟩,Z3446⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z3692,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨(R u93 Z1058 93),(R Z5179 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1925,Z6086,Z1925,Z1925⟩,Z2757⟩,⟨⟨(R u71 Z369 71),Z3874,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1229 u84 84),(R Z5344 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u120 Z2070 120),Z6889,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u121 Z2953 121)⟩,⟨⟨(R (R Z624 u14 14) u29 29),Z4548,(R (R Z624 u14 14) u29 29),(R (R Z624 u14 14) u29 29)⟩,⟨(R Z1577 u29 29),Z5481,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2325,Z7123,Z2325,Z2325⟩,(R u126 Z3293 126)⟩,⟨⟨Z811,Z4853,Z811,Z811⟩,⟨Z1751,Z5730,Z1751,Z1751⟩,⟨Z2502,(R Z7524 u28 28),Z2502,Z2502⟩,Z3510⟩⟩,⟨⟨⟨Z270,Z3753,Z270,Z270⟩,⟨(R Z1101 u30 30),Z5214,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1957,Z6246,Z1957,Z1957⟩,Z2836⟩,⟨⟨Z440,(R (R Z4011 u42 42) u106 106),Z440,Z440⟩,⟨Z1341,(R (R (R Z5374 u42 42) u90 90) u106 106),Z1341,Z1341⟩,⟨(R u107 Z2216 107),Z6926,(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u78 Z696 78),(R (R Z4584 u42 42) u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u93 Z1595 93),Z5602,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z7211,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3327⟩,⟨⟨Z869,(R Z5066 u84 84),Z869,Z869⟩,⟨(R u107 Z1793 107),(R (R Z5763 u42 42) u106 106),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2550 121),Z7549,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3563⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33559 ok33559)
