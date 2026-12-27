import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s29215 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8264961083723387158552) (lf 155653) (lf 155653)) (node (lf 7046766631) (lf 8855473077860397006892) (lf 7046766631) (lf 7046766631)) (node (lf 7449731147) (lf 8855491117547673960538) (lf 7449731147) (lf 7449731147)) (node (lf 1126035161941164210) (lf 7969786150348663422988) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 112161730035853) (lf 8633850931400998748188) (lf 112161730035853) (lf 112161730035853)) (node (lf 62125695672361) (lf 918839889314283574) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804250415255) (lf 137998775877654) (lf 135804250415255) (lf 135804250415255)) (node (lf 3440925) (lf 1044943972181000224) (lf 3440925) (lf 3440925))) (node (node (lf 118209782145171) (lf 810740300359565352) (lf 118209782145171) (lf 118209782145171)) (node (lf 171527438139416) (lf 1080966173606936634) (lf 171527438139416) (lf 171527438139416)) (node (lf 15034212570) (lf 1130522265135022122) (lf 15034212570) (lf 15034212570)) (node (lf 3473755) (lf 8560262135479863541828) (lf 3473755) (lf 3473755))) (node (node (lf 120956816359564) (lf 8634112146776456478760) (lf 120956816359564) (lf 120956816359564)) (node (lf 15436792007) (lf 1053962166686400584) (lf 15436792007) (lf 15436792007)) (node (lf 58830516477995) (lf 891787497707929608) (lf 58830516477995) (lf 58830516477995)) (lf 126456722931719))) (node (node (node (lf 872488965) (lf 1053947876122378264) (lf 872488965) (lf 872488965)) (node (lf 97318121808009) (lf 963875885453852724) (lf 97318121808009) (lf 97318121808009)) (node (lf 132506252353741) (lf 131949851967588) (lf 132506252353741) (lf 132506252353741)) (node (lf 2015464) (lf 1071938082556870676) (lf 2015464) (lf 2015464))) (node (node (lf 1543675923) (lf 837755301054070812) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607913) (lf 8265105215404137693238) (lf 132504104607913) (lf 132504104607913)) (node (lf 53332287234073) (lf 1130500273828397082) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260715) (lf 7969930278730879074340) (lf 3260715) (lf 3260715))) (node (node (lf 18143619751945) (lf 837761898123837480) (lf 18143619751945) (lf 18143619751945)) (node (lf 11732696719070832541726) (lf 1080976073640771660) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 123709958062288) (lf 1130517868430622782) (lf 123709958062288) (lf 123709958062288)) (lf 3408231)) (node (node (lf 10625756950164884619280) (lf 864791195556429868) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 48933166948361) (lf 8855401037858544992332) (lf 48933166948361) (lf 48933166948361)) (node (lf 827437) (lf 7305658325498614562824) (lf 827437) (lf 827437)) (lf 1053962166686400519))) (node (node (node (lf 73735) (lf 8265096191712208519192) (lf 73735) (lf 73735)) (node (lf 15772000427) (lf 954862083760619572) (lf 15772000427) (lf 15772000427)) (node (lf 14698569923) (lf 1130514566271811592) (lf 14698569923) (lf 14698569923)) (node (lf 3219847) (lf 8191102048734865047574) (lf 3219847) (lf 3219847))) (node (node (lf 46731190542357) (lf 8855401011470265925660) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550824083) (lf 918839889582719034) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350171) (lf 138001997414432) (lf 122610379350171) (lf 122610379350171)) (node (lf 3350935) (lf 7969930279830390702118) (lf 3350935) (lf 3350935))) (node (node (lf 118757524668552) (lf 92365688209448) (lf 118757524668552) (lf 118757524668552)) (node (lf 15235326147) (lf 1008926176184107098) (lf 15235326147) (lf 15235326147)) (node (lf 57731273252903) (lf 1130531063107223622) (lf 57731273252903) (lf 57731273252903)) (lf 3219847)) (node (node (lf 88253503491431971867082756) (lf 954868685662224428) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 120410282221763) (lf 1008922871475208276) (lf 120410282221763) (lf 120410282221763)) (node (lf 131957436268774) (lf 8560145008904202862600) (lf 131957436268774) (lf 131957436268774)) (lf 8855139800492854706200))) (node (node (node (lf 106507) (lf 1008889887871205400) (lf 106507) (lf 106507)) (node (lf 96768634470564) (lf 1080962874132430900) (lf 96768634470564) (lf 96768634470564)) (node (lf 990910679573102740) (lf 1130514566540247052) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3162383) (lf 8191327228716233981974) (lf 3162383) (lf 3162383))) (node (node (lf 117110136348821) (lf 8043555127638289121320) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307581975) (lf 8855401027962940342330) (lf 34638307581975) (lf 34638307581975)) (node (lf 8265136760400524181660) (lf 1130500274633703462) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3244369) (lf 7969876249829001691198) (lf 3244369) (lf 3244369))) (node (node (lf 981886983818403986) (lf 8486466136592473571368) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 116561924366530) (lf 126456723128422) (lf 116561924366530) (lf 116561924366530)) (node (lf 57731273498697) (lf 666607513789169672) (lf 57731273498697) (lf 57731273498697)) (lf 105564659351563)) (node (node (lf 10847144912192639614982) (lf 8855392013067104190508) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713566560397) (lf 117656200708182) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506722107568) (lf 6272568601973985820684) (lf 132506722107568) (lf 132506722107568)) (lf 7822194189957278826520)))) (node (node (node (node (lf 286739) (lf 864793393237540888) (lf 286739) (lf 286739)) (node (lf 2751766537) (lf 1080958477025542188) (lf 2751766537) (lf 2751766537)) (node (lf 1712209) (lf 1053965465221365856) (lf 1712209) (lf 1712209)) (node (lf 8523800631) (lf 8191210129628363997196) (lf 8523800631) (lf 8523800631))) (node (node (lf 647199) (lf 810733701544968220) (lf 647199) (lf 647199)) (node (lf 11216124826914660876304) (lf 1008911881861857334) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076770979996205891734) (lf 1130500273559961622) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244321) (lf 6494001601647080685604) (lf 3244321) (lf 3244321))) (node (node (lf 117659959230615) (lf 7896026211044618059816) (lf 117659959230615) (lf 117659959230615)) (node (lf 1414164371814563866) (lf 119859653066824) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690018385) (lf 1130507971886301232) (lf 53332690018385) (lf 53332690018385)) (node (lf 3318163) (lf 8191327255104513048646) (lf 3318163) (lf 3318163))) (node (node (lf 6375612447) (lf 1053934680238014504) (lf 6375612447) (lf 6375612447)) (node (lf 57729259987013) (lf 123153758814280) (lf 57729259987013) (lf 57729259987013)) (node (lf 1126030764498763978) (lf 1044909887320227848) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 131954281152519))) (node (node (node (lf 4630618117) (lf 954846689523990552) (lf 4630618117) (lf 4630618117)) (node (lf 792726454291169416) (lf 1035933479491911732) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 131956429430988) (lf 1130480481410842632) (lf 131956429430988) (lf 131956429430988)) (node (lf 2056427) (lf 747680004065984534) (lf 2056427) (lf 2056427))) (node (node (lf 5570256915) (lf 981890282352754716) (lf 5570256915) (lf 5570256915)) (node (lf 3959857203) (lf 1008906378800791606) (lf 3959857203) (lf 3959857203)) (node (lf 14564384921) (lf 1130514567479771162) (lf 14564384921) (lf 14564384921)) (node (lf 3260721) (lf 7231979452087373643814) (lf 3260721) (lf 3260721))) (node (node (lf 2214797321) (lf 963875884648546344) (lf 2214797321) (lf 2214797321)) (node (lf 12953567408) (lf 116561118265428) (lf 12953567408) (lf 12953567408)) (node (lf 7181492323) (lf 1130534361105285182) (lf 7181492323) (lf 7181492323)) (lf 3162479)) (node (node (lf 6644080675) (lf 8633895976193365557292) (lf 6644080675) (lf 6644080675)) (node (lf 57729796874249) (lf 1053954470105088076) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826572574827) (lf 8781397851398063046664) (lf 69826572574827) (lf 69826572574827)) (lf 126450683117579))) (node (node (node (lf 1122313) (lf 8043744270026546003992) (lf 1122313) (lf 1122313)) (node (lf 129205167022243) (lf 8265105214304626065460) (lf 129205167022243) (lf 129205167022243)) (node (lf 1531272257522515988) (lf 1130531058946473992) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3318163) (lf 7305766419586253045782) (lf 3318163) (lf 3318163))) (node (node (lf 99516071190675) (lf 8634085118581622439964) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557072917) (lf 105565599334458) (lf 3557072917) (lf 3557072917)) (node (lf 9224371956933029609626) (lf 138003608223776) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227975) (lf 8560289140584953397286) (lf 3227975) (lf 3227975))) (node (node (lf 50031738724379) (lf 7822338313941447966760) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161633475) (lf 1080983770222166106) (lf 14161633475) (lf 14161633475)) (node (lf 108203214755541699262988326) (lf 1130525565817438282) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3408255)) (node (node (lf 99517145063557) (lf 105564659810348) (lf 99517145063557) (lf 99517145063557)) (node (lf 1053962173263995074) (lf 1080980466318475348) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 7584210993) (lf 8191237149027105013768) (lf 7584210993) (lf 7584210993)) (lf 8264898033328603856920))) (node (node (node (lf 1155085) (lf 83571340247064) (lf 1155085) (lf 1155085)) (node (lf 1450155) (lf 8855491096656953032756) (lf 1450155) (lf 1450155)) (node (lf 48934106488855) (lf 1130488178797658132) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293455) (lf 8560036932408750424090) (lf 3293455) (lf 3293455))) (node (node (lf 7822230218758660702340) (lf 8855211866882985787432) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107989974220161190) (lf 8634058113476532584506) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 69825498701911) (lf 1130514568285077542) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424597) (lf 8560181067388035842110) (lf 3424597) (lf 3424597))) (node (node (lf 18143888236557) (lf 981877084455125032) (lf 18143888236557) (lf 18143888236557)) (node (lf 1630279) (lf 112156897542216) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 6124994647185017716744) (lf 62129454227529) (lf 62129454227529)) (lf 105565330522123)) (node (node (lf 127005875314855) (lf 8486484153190006341676) (lf 127005875314855) (lf 127005875314855)) (node (lf 121509793800333) (lf 1053959969005453398) (lf 121509793800333) (lf 121509793800333)) (node (lf 679987) (lf 8781325796003048243212) (lf 679987) (lf 679987)) (lf 8486276976612030644248)))) (node (node (node (node (lf 1204357) (lf 105563317403672) (lf 1204357) (lf 1204357)) (node (lf 57727649128457) (lf 8633895980591412068404) (lf 57727649128457) (lf 57727649128457)) (node (lf 62127843418185) (lf 1035951068054077536) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023655) (lf 8781559983183671934988) (lf 2023655) (lf 2023655))) (node (node (lf 3288473613) (lf 7527091322972686172188) (lf 3288473613) (lf 3288473613)) (node (lf 12953460909) (lf 1080969475899916342) (lf 12953460909) (lf 12953460909)) (node (lf 48934106603593) (lf 1130517865746268182) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211559) (lf 7969759141945038684196) (lf 3211559) (lf 3211559))) (node (node (lf 13745439023113) (lf 8855256902879259574312) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126004372998078618) (lf 128655746220104) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1585320401457315920) (lf 1130517867491098672) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490145) (lf 8191327260602071187536) (lf 3490145) (lf 3490145))) (node (node (lf 4228112407) (lf 7822230229749414133804) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453641) (lf 1080990361923141704) (lf 44535120453641) (lf 44535120453641)) (node (lf 925803) (lf 7231862342004387381256) (lf 925803) (lf 925803)) (lf 1035940071326973963))) (node (node (node (lf 11074084997) (lf 1080947480969412632) (lf 11074084997) (lf 11074084997)) (node (lf 1044931881915941000) (lf 981883680853655604) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 6107603027) (lf 137997836353544) (lf 6107603027) (lf 6107603027)) (node (lf 2048220) (lf 972859988789952534) (lf 2048220) (lf 2048220))) (node (node (lf 14161191059) (lf 1053947876390813724) (lf 14161191059) (lf 14161191059)) (node (lf 12282405043) (lf 1035927976699265078) (lf 12282405043) (lf 12282405043)) (node (lf 15101272217) (lf 1130531060154433562) (lf 15101272217) (lf 15101272217)) (node (lf 3522871) (lf 8560145025396877279270) (lf 3522871) (lf 3522871))) (node (node (lf 84122774184073) (lf 1035933478686605352) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581232) (lf 116561118478420) (lf 1581232) (lf 1581232)) (node (lf 15504007331) (lf 1130522266879852612) (lf 15504007331) (lf 15504007331)) (lf 3482023)) (node (node (lf 11476967587) (lf 8043618180232095678508) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 8855473095452583051340) (lf 1663051) (lf 1663051)) (node (lf 69826438324327) (lf 7674638242969750470664) (lf 69826438324327) (lf 69826438324327)) (lf 1053968763756265479))) (node (node (node (lf 79791760533807327459983364) (lf 963853891597418520) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131661) (lf 981883681524891700) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330785989) (lf 1130488178260787212) (lf 121510330785989) (lf 121510330785989)) (node (lf 3211529) (lf 7305793441184017317910) (lf 3211529) (lf 3211529))) (node (node (lf 117110136283283) (lf 8634112140179386712092) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148162708) (lf 105565599547450) (lf 12148162708) (lf 12148162708)) (node (lf 14832853197) (lf 1130496975964553252) (lf 14832853197) (lf 14832853197)) (node (lf 3457353) (lf 7969849220534656024624) (lf 3457353) (lf 3457353))) (node (node (lf 85232590831888008332066826) (lf 8043735271623384268840) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 46734143692867) (lf 1080987068757049440) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805324288199) (lf 1130531063778312272) (lf 135805324288199) (lf 135805324288199)) (lf 3539327)) (node (node (lf 810740302977712260) (lf 105564660023340) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1053962173263995074) (lf 8486484176279750525014) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 7583965233) (lf 8191246156226359771144) (lf 7583965233) (lf 7583965233)) (lf 8855193843688383250456))) (node (node (node (lf 81000833945388945089052676) (lf 1053925884144992280) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400999) (lf 837769591081353270) (lf 1400999) (lf 1400999)) (node (lf 103367511405016791359471638) (lf 1130496974890811412) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162391) (lf 1044926379994693664) (lf 3162391) (lf 3162391))) (node (node (lf 47832447000599) (lf 810740296735686696) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 1008908579568877626) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451407) (lf 1130531060959739942) (lf 69825364451407) (lf 69825364451407)) (node (lf 3359063) (lf 8781650082664010203198) (lf 3359063) (lf 3359063))) (node (node (lf 1279039888305635340) (lf 981877086199955496) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 98530627489893313900199942) (lf 116554944118856) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404841) (lf 7674521149379438624776) (lf 132506789404841) (lf 132506789404841)) (lf 112163071557643)) (node (node (lf 1384489) (lf 1008900881242652716) (lf 1384489) (lf 1384489)) (node (lf 990904631520952460) (lf 8855446081551400173658) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023635) (lf 8781343810401557757964) (lf 2023635) (lf 2023635)) (lf 8043591147639215128600)))) (node (node (node (node (lf 1597587) (lf 981890282084319256) (lf 1597587) (lf 1597587)) (node (lf 92919941079177) (lf 8855274923874838855732) (lf 92919941079177) (lf 92919941079177)) (node (lf 101553310987325458780586000) (lf 1053968763756265572) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781943) (lf 792714901499150356) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288604689) (lf 7527109337371195686940) (lf 3288604689) (lf 3288604689)) (node (lf 16174817457) (lf 1053942375476953142) (lf 16174817457) (lf 16174817457)) (node (lf 48934106505241) (lf 137999044313114) (lf 48934106505241) (lf 48934106505241)) (node (lf 3506473) (lf 7969849213937586257956) (lf 3506473) (lf 3506473))) (node (node (lf 48930482233367) (lf 8043618178033072422952) (lf 48930482233367) (lf 48930482233367)) (node (lf 69823216705567) (lf 963882483328925772) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709890961617) (lf 1130534360165761072) (lf 123709890961617) (lf 123709890961617)) (lf 3391845)) (node (node (lf 53328528777241) (lf 8486313016404165951532) (lf 53328528777241) (lf 53328528777241)) (node (lf 48933703852101) (lf 131949851967560) (lf 48933703852101) (lf 48933703852101)) (node (lf 925797) (lf 8191093033839028895752) (lf 925797) (lf 925797)) (lf 1008923970718318603))) (node (node (node (lf 13221601413) (lf 918817893578801176) (lf 13221601413) (lf 13221601413)) (node (lf 10994736873683535806474) (lf 918833286741590068) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14295916691) (lf 1130500272620437512) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563509310) (lf 7010501420816051503126) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12013756563) (lf 1080949679992668188) (lf 12013756563) (lf 12013756563)) (node (lf 12550856883) (lf 8855491097756464660534) (lf 12550856883) (lf 12550856883)) (node (lf 1558297154224275530) (lf 138000118136864) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391803) (lf 8191237165519779430438) (lf 3391803) (lf 3391803))) (node (node (lf 84122707067016) (lf 918826688061177896) (lf 84122707067016) (lf 84122707067016)) (node (lf 5033746499) (lf 1035945574925123670) (lf 5033746499) (lf 5033746499)) (node (lf 13134550210374361710628) (lf 1130514570432561222) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3506547)) (node (node (lf 1351717) (lf 8855274919476792344620) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 963886875201421396) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503584177088541573198) (lf 7231979435594699227144) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 6346382606463792283672))) (node (node (node (lf 10201669764) (lf 1008889886126374936) (lf 10201669764) (lf 10201669764)) (node (lf 3288703013) (lf 8486511179185817124916) (lf 3288703013) (lf 3288703013)) (node (lf 990910679573217476) (lf 1130496974353940492) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3326217) (lf 8560181045397803286550) (lf 3326217) (lf 3326217))) (node (node (lf 117108257235077) (lf 1080949680932519964) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228309031) (lf 1080966172667084858) (lf 4228309031) (lf 4228309031)) (node (lf 15101304989) (lf 1130514568150859812) (lf 15101304989) (lf 15101304989)) (node (lf 3342667) (lf 7674737344151785357360) (lf 3342667) (lf 3342667))) (node (node (lf 120409073885339) (lf 954855488435683368) (lf 120409073885339) (lf 120409073885339)) (node (lf 55531042086981) (lf 131954281152612) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076843046387410583718) (lf 1130531064717836382) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 105563585478667)) (node (node (lf 56628540137507) (lf 8633995055385167888428) (lf 56628540137507) (lf 56628540137507)) (node (lf 12248998395249496195084) (lf 8855446079352376918102) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132506789224625) (lf 8191291192222633558024) (lf 132506789224625) (lf 132506789224625)) (lf 6862963498122637312024))) (node (node (node (lf 112711552966797) (lf 6862963500321660567580) (lf 112711552966797) (lf 112711552966797)) (node (lf 1958055) (lf 8633913996089433210934) (lf 1958055) (lf 1958055)) (node (lf 122610110881991) (lf 1130514567077117972) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195163) (lf 999903577189629984) (lf 3195163) (lf 3195163))) (node (node (lf 84023517546408279848181766) (lf 8264952085320225423400) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3557105689) (lf 8855473085556978401338) (lf 3557105689) (lf 3557105689)) (node (lf 105785658228184424395685918) (lf 1130511270018580522) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3490135) (lf 8560181070686570725444) (lf 3490135) (lf 3490135))) (node (node (lf 121506572181645) (lf 8855446054063609479208) (lf 121506572181645) (lf 121506572181645)) (node (lf 127008023044291) (lf 117654455763016) (lf 127008023044291) (lf 127008023044291)) (node (lf 7449960523) (lf 7969687068957837836296) (lf 7449960523) (lf 7449960523)) (lf 119859653066763)) (node (node (lf 3288670247) (lf 1053936877919043628) (lf 3288670247) (lf 3288670247)) (node (lf 6376005711) (lf 119855223963738) (lf 6376005711) (lf 6376005711)) (node (lf 2056371) (lf 7305676342096147333132) (lf 2056371) (lf 2056371)) (lf 8855247886883911794712))))) (node (node (node (node (node (lf 286725) (lf 819738701776470040) (lf 286725) (lf 286725)) (node (lf 57727112241161) (lf 1035922480751755308) (lf 57727112241161) (lf 57727112241161)) (node (lf 6375989319) (lf 1053962168028708954) (lf 6375989319) (lf 6375989319)) (node (lf 2023543) (lf 7305766414088694906892) (lf 2023543) (lf 2023543))) (node (node (lf 918828892453707908) (lf 8855211860285916020764) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 62125695672337) (lf 954868686333313078) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804653068487) (lf 1130493676490096662) (lf 135804653068487) (lf 135804653068487)) (node (lf 3490077) (lf 1044949469739221024) (lf 3490077) (lf 3490077))) (node (node (lf 100065759912082) (lf 6863008542915004121128) (lf 100065759912082) (lf 100065759912082)) (node (lf 1531963) (lf 112163071557704) (lf 1531963) (lf 1531963)) (node (lf 15034212566) (lf 1130525563669954602) (lf 15034212566) (lf 15034212566)) (node (lf 3490139) (lf 7969930297422576746566) (lf 3490139) (lf 3490139))) (node (node (lf 2214846491) (lf 8855473075661373751336) (lf 2214846491) (lf 2214846491)) (node (lf 126458200121538) (lf 119855223881800) (lf 126458200121538) (lf 126458200121538)) (node (lf 131407411962059) (lf 936823494652723208) (lf 131407411962059) (lf 131407411962059)) (lf 126456722931723))) (node (node (node (lf 1409359877) (lf 1080969473886650392) (lf 1409359877) (lf 1409359877)) (node (lf 128104984289445) (lf 981890283963367476) (lf 128104984289445) (lf 128104984289445)) (node (lf 131956429430988) (lf 8855491124144743727206) (lf 131956429430988) (lf 131956429430988)) (node (lf 2015448) (lf 8560036929110215540756) (lf 2015448) (lf 2015448))) (node (node (lf 1812111379) (lf 105563585839132) (lf 1812111379) (lf 1812111379)) (node (lf 1080969475564863656) (lf 8634040096878999814198) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14564384981) (lf 1130507970409906202) (lf 14564384981) (lf 14564384981)) (node (lf 3178801) (lf 7231916401692590342182) (lf 3178801) (lf 3178801))) (node (node (lf 2214797333) (lf 105564391145512) (lf 2214797333) (lf 2214797333)) (node (lf 106115691405495) (lf 963886881375436884) (lf 106115691405495) (lf 106115691405495)) (node (lf 123709823844560) (lf 1130522266477199422) (lf 123709823844560) (lf 123709823844560)) (lf 3457383)) (node (node (lf 1335331) (lf 7896026213243641315372) (lf 1335331) (lf 1335331)) (node (lf 57729259970569) (lf 8855419052257054507084) (lf 57729259970569) (lf 57729259970569)) (node (lf 630829) (lf 7674593206973476683784) (lf 630829) (lf 630829)) (lf 119855223881739))) (node (node (node (lf 188423) (lf 954846690597830680) (lf 188423) (lf 188423)) (node (lf 129204227498147) (lf 8634031088580233429044) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698569875) (lf 1130517864806744072) (lf 14698569875) (lf 14698569875)) (node (lf 3252619) (lf 8560036930209727168534) (lf 3252619) (lf 3252619))) (node (node (lf 46732801155093) (lf 8486484144393913319452) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 954868686601748538) (lf 1482805) (lf 1482805)) (node (lf 120410684874907) (lf 138002265882656) (lf 120410684874907) (lf 120410684874907)) (node (lf 3547567) (lf 8560226090190170095654) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 1053934678895558696) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 119859653148762) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 1130534361642156102) (lf 61029808136231) (lf 61029808136231)) (lf 3416479)) (node (node (lf 99517145063587) (lf 963875884916981804) (lf 99517145063587) (lf 99517145063587)) (node (lf 129206375243971) (lf 8855446078252865290324) (lf 129206375243971) (lf 129206375243971)) (node (lf 1974385) (lf 7305793433487435923464) (lf 1974385) (lf 1974385)) (lf 6715371531134182948888))) (node (node (node (lf 221195) (lf 1035911484024848408) (lf 221195) (lf 221195)) (node (lf 96768634470540) (lf 98964503035956) (lf 96768634470540) (lf 96768634470540)) (node (lf 1761367) (lf 1130525561656688652) (lf 1761367) (lf 1761367)) (node (lf 3211535) (lf 8560262110191096102934) (lf 3211535) (lf 3211535))) (node (node (lf 117110136283269) (lf 774711501595705384) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730988573316399126) (lf 963872583295090746) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1826911) (lf 1130507971215212582) (lf 1826911) (lf 1826911)) (node (lf 3342673) (lf 8560172060188781084734) (lf 3342673) (lf 3342673))) (node (node (lf 119859250946194) (lf 8634040089182418419752) (lf 119859250946194) (lf 119859250946194)) (node (lf 112163408068740) (lf 1080992566315188330) (lf 112163408068740) (lf 112163408068740)) (node (lf 57731273498665) (lf 7010429355525432049672) (lf 57731273498665) (lf 57731273498665)) (lf 105565196288011)) (node (node (lf 100616656707747) (lf 8486466138791496826924) (lf 100616656707747) (lf 100616656707747)) (node (lf 121510062301381) (lf 8855473100950141190230) (lf 121510062301381) (lf 121510062301381)) (node (lf 974947) (lf 7010438364923710062604) (lf 974947) (lf 974947)) (lf 8043555118842196099096)))) (node (node (node (node (lf 548883) (lf 837753098406936600) (lf 548883) (lf 548883)) (node (lf 7046766629) (lf 864791196093300788) (lf 7046766629) (lf 7046766629)) (node (lf 53331750412361) (lf 1080987063388242016) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986798679) (lf 8191246158425383026700) (lf 7986798679) (lf 7986798679))) (node (node (lf 9961593097067841011718) (lf 8633886960198017777692) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1369155862660481040) (lf 105565330898998) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 9076798001593970114710) (lf 1130507970141470742) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277089) (lf 7010510435711887654948) (lf 3277089) (lf 3277089))) (node (node (lf 117659959222418) (lf 819747497869492264) (lf 117659959222418) (lf 117659959222418)) (node (lf 1414162721943142426) (lf 123158187999304) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690018337) (lf 1130511270421233712) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375457) (lf 8560262136579375169606) (lf 3375457) (lf 3375457))) (node (node (lf 2080595991) (lf 1080956278002286632) (lf 2080595991) (lf 2080595991)) (node (lf 40136939708425) (lf 128649974808648) (lf 40136939708425) (lf 40136939708425)) (node (lf 1126030764498763946) (lf 1071931485487104008) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 131954281152523))) (node (node (node (lf 2483200005) (lf 963853888912949272) (lf 2483200005) (lf 2483200005)) (node (lf 1044931881915957412) (lf 1053947878001426484) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 16107962577) (lf 1130484879457419272) (lf 16107962577) (lf 16107962577)) (node (lf 2056411) (lf 855766396733489174) (lf 2056411) (lf 2056411))) (node (node (lf 10134659219) (lf 1008911880117026844) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 8486511180285328752694) (lf 3959873587) (lf 3959873587)) (node (lf 15101272277) (lf 1130517866014703642) (lf 15101272277) (lf 15101272277)) (node (lf 3309873) (lf 7305766428382346068006) (lf 3309873) (lf 3309873))) (node (node (lf 48930482233353) (lf 981890283158061096) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953567408) (lf 1035944475413495892) (lf 12953567408) (lf 12953567408)) (node (lf 106993846205060452603936802) (lf 1130512371275055172) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3244399)) (node (node (lf 2886000675) (lf 8855256905078282829868) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745161) (lf 1080976068271964236) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129856929871) (lf 7969759126551875895304) (lf 62129856929871) (lf 62129856929871)) (lf 131948912345095))) (node (node (node (lf 40134926016521) (lf 8265105198911463276568) (lf 40134926016521) (lf 40134926016521)) (node (lf 1053944578930204834) (lf 963869283015376948) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12544182333624451366932) (lf 1130534357481406472) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3350935) (lf 7969849206241004863510) (lf 3350935) (lf 3350935))) (node (node (lf 117108257235091) (lf 8855446047466539712540) (lf 117108257235091) (lf 117108257235091)) (node (lf 1387137825643986964) (lf 1035933479894564922) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9224362949183415074970) (lf 138004279394336) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293511) (lf 7969786166841337839658) (lf 3293511) (lf 3293511))) (node (node (lf 50031738740763) (lf 918826689671823400) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235375299) (lf 119859653361754) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643271) (lf 1130531063375659082) (lf 128108608643271) (lf 128108608643271)) (lf 3441023)) (node (node (lf 99517413499013) (lf 1035933478955040812) (lf 99517413499013) (lf 99517413499013)) (node (lf 119860459299010) (lf 8855491114249139077204) (lf 119860459299010) (lf 119860459299010)) (node (lf 62129856913457) (lf 8560172030501967134728) (lf 62129856913457) (lf 62129856913457)) (lf 756688306993168408))) (node (node (node (lf 24740152582149) (lf 8634112137980363456536) (lf 24740152582149) (lf 24740152582149)) (node (lf 1450151) (lf 1053941277307781172) (lf 1450151) (lf 1450151)) (node (lf 52232641372183) (lf 137998641659924) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326223) (lf 7969849208440028119066) (lf 3326223) (lf 3326223))) (node (node (lf 7822230220957683957892) (lf 774711503340535848) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107989974220161174) (lf 8855419042361449857082) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332690001951) (lf 1130517866820010022) (lf 53332690001951) (lf 53332690001951)) (node (lf 3473749) (lf 7969930293024530235454) (lf 3473749) (lf 3473749))) (node (node (lf 15944730714125) (lf 8486484150990983086120) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630151028807) (lf 1080976068271767624) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731139051561) (lf 7010438362724686807048) (lf 57731139051561) (lf 57731139051561)) (lf 105565598990343)) (node (node (lf 15503515811) (lf 8634058105779951190060) (lf 15503515811) (lf 15503515811)) (node (lf 990906280989769924) (lf 1080981566769725526) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1666396739890462770) (lf 6272586616372495335436) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 8855211858086892765208)))) (node (node (node (node (lf 1335429) (lf 918839887301017624) (lf 1335429) (lf 1335429)) (node (lf 7046766601) (lf 8855256909476329340980) (lf 7046766601) (lf 7046766601)) (node (lf 62128917192781) (lf 8855491120846208843872) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023639) (lf 8781650055176219508748) (lf 2023639) (lf 2023639))) (node (node (lf 2214731785) (lf 8633895967397272535068) (lf 2214731785) (lf 2214731785)) (node (lf 16174686381) (lf 105565331111990) (lf 16174686381) (lf 16174686381)) (node (lf 48934106603545) (lf 1130522263792844822) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227943) (lf 7969786163542802956324) (lf 3227943) (lf 3227943))) (node (node (lf 1677910037) (lf 864793394311282728) (lf 1677910037) (lf 1677910037)) (node (lf 1126002723126591642) (lf 131954281152584) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1585320401457315872) (lf 1130522265537675312) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3514795) (lf 8560262142076933308496) (lf 3514795) (lf 3514795))) (node (node (lf 6375596055) (lf 7896017206044386557996) (lf 6375596055) (lf 6375596055)) (node (lf 57730333745223) (lf 126452293746760) (lf 57730333745223) (lf 57730333745223)) (node (lf 876645) (lf 7305649318299359805448) (lf 876645) (lf 876645)) (lf 112158642372619))) (node (node (node (lf 13221568645) (lf 83571340017688) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 1008905279020531764) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 1130493675550572552) (lf 6107619411) (lf 6107619411)) (node (lf 69826438225983) (lf 999881586956828694) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10403111059) (lf 1080969474155085852) (lf 10403111059) (lf 10403111059)) (node (lf 12550840499) (lf 1053942375477182518) (lf 12550840499) (lf 12550840499)) (node (lf 1008925627905638552) (lf 1130534358689366042) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3178809) (lf 7305793449980110340134) (lf 3178809) (lf 3178809))) (node (node (lf 119307280507029) (lf 1053947877196120104) (lf 119307280507029) (lf 119307280507029)) (node (lf 1597507) (lf 981902379396579414) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 1130525565414785092) (lf 15772442819) (lf 15772442819)) (lf 3359091)) (node (node (lf 12013838499) (lf 837764095402262572) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 8855491109851092566092) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076833871) (lf 7969786148149640167432) (lf 61030076833871) (lf 61030076833871)) (lf 1053968763756265483))) (node (node (node (lf 79791760605864921497911300) (lf 8265123213309972791320) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288703019) (lf 8634058110177997701172) (lf 3288703019) (lf 3288703019)) (node (lf 121510599237781) (lf 137998104789004) (lf 121510599237781) (lf 121510599237781)) (node (lf 3227913) (lf 7674728322658879438870) (lf 3227913) (lf 3227913))) (node (node (lf 99516339658901) (lf 8855473069064303984668) (lf 99516339658901) (lf 99516339658901)) (node (lf 99517749035156) (lf 981886979388538938) (lf 99517749035156) (lf 99517749035156)) (node (lf 14832853149) (lf 1130500274499485732) (lf 14832853149) (lf 14832853149)) (node (lf 3162443) (lf 8560145030894435418160) (lf 3162443) (lf 3162443))) (node (node (lf 85232590957989897477251082) (lf 954855486690852904) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 46734412161093) (lf 123158188245088) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608413863) (lf 1130534362313244752) (lf 128108608413863) (lf 128108608413863)) (lf 105563317010443)) (node (node (lf 810742502202318980) (lf 94564711465004) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 128657491845314) (lf 8855419057754612645974) (lf 128657491845314) (lf 128657491845314)) (node (lf 62129454063665) (lf 8560181037701221892104) (lf 62129454063665) (lf 62129454063665)) (lf 756688308737998872))) (node (node (node (lf 81000834017446539126980612) (lf 1080947481909264408) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1564843) (lf 7527109351664846848054) (lf 1564843) (lf 1564843)) (node (lf 103367511432038939215052822) (lf 1130500273425743892) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3227927) (lf 972874282441244704) (lf 3227927) (lf 3227927))) (node (node (lf 84022336846697872777953286) (lf 7822230227550390878248) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691421737) (lf 1053944574500438074) (lf 3691421737) (lf 3691421737)) (node (lf 69825364451359) (lf 1130534359494672422) (lf 69825364451359) (lf 69825364451359)) (node (lf 3408215) (lf 7674737355146901635140) (lf 3408215) (lf 3408215))) (node (node (lf 1279038238836817932) (lf 1008898682219397160) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 98531217785703672605851654) (lf 1080980466318344264) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257833) (lf 7969669054559328321544) (lf 15638257833) (lf 15638257833)) (lf 116561118134283)) (node (node (lf 26940786663461) (lf 8486511174787770613804) (lf 26940786663461) (lf 26940786663461)) (node (lf 990906280989720716) (lf 1035947767908565082) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2023603) (lf 7969732107153134878732) (lf 2023603) (lf 2023603)) (lf 8264952076524132401176)))) (node (node (node (node (lf 1597603) (lf 1008911879848591384) (lf 1597603) (lf 1597603)) (node (lf 128104447402149) (lf 105565196451892) (lf 128104447402149) (lf 128104447402149)) (node (lf 101553901283135817486237712) (lf 1080990361923141732) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577650871) (lf 855765297221861396) (lf 16577650871) (lf 16577650871))) (node (node (lf 5436088337) (lf 8043618171436002656284) (lf 5436088337) (lf 5436088337)) (node (lf 106114751766697) (lf 7822338321638029361206) (lf 106114751766697) (lf 106114751766697)) (node (lf 53332287332425) (lf 1130493676758532122) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162411) (lf 8560145024297365651492) (lf 3162411) (lf 3162411))) (node (node (lf 1677910025) (lf 8486340035802906968104) (lf 1677910025) (lf 1677910025)) (node (lf 69823216672799) (lf 981896881838440524) (lf 69823216672799) (lf 69823216672799)) (node (lf 1013431976714764496) (lf 1130511271360757822) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3457381)) (node (node (lf 10625473221738958618640) (lf 8633886968994110799916) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 57729796874309) (lf 7896161338824648720460) (lf 57729796874309) (lf 57729796874309)) (node (lf 925773) (lf 6494001586253917896712) (lf 925773) (lf 925773)) (lf 1035945568885194763))) (node (node (node (lf 11074183301) (lf 8855355973274968883224) (lf 11074183301) (lf 11074183301)) (node (lf 10994736881380184383498) (lf 8633995059783214399540) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14698602707) (lf 1130507969201946632) (lf 14698602707) (lf 14698602707)) (node (lf 1720444884026638398) (lf 7231871356900223533078) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14161240211) (lf 8043735265026314502172) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 1053942376819408950) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275482) (lf 138000520839200) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522875) (lf 7674737338654227218470) (lf 3522875) (lf 3522875))) (node (node (lf 972861642219094152) (lf 954855485617012776) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13356277955) (lf 1053959973434638422) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 1130517868967493702) (lf 1892455) (lf 1892455)) (lf 3252619)) (node (node (lf 55528357437477) (lf 837764097147093036) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291179273090748661770) (lf 8855401042256591503444) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503584177088541540430) (lf 7305766411889671651336) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 864776900562878488))) (node (node (node (lf 11275411588) (lf 8486511163792654336024) (lf 11275411588) (lf 11275411588)) (node (lf 97318390292645) (lf 8634085131775761973300) (lf 97318390292645) (lf 97318390292645)) (node (lf 990910679573217428) (lf 1130500272888872972) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3178765) (lf 8781541974282720559126) (lf 3178765) (lf 3178765))) (node (node (lf 117110136316053) (lf 864785697729773608) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228309015) (lf 102263037689914) (lf 4228309015) (lf 4228309015)) (node (lf 14832804045) (lf 1130525563267301412) (lf 14832804045) (lf 14832804045)) (node (lf 3440973) (lf 7969930285327948841008) (lf 3440973) (lf 3440973))) (node (node (lf 102265051635858) (lf 8043744278822639026216) (lf 102265051635858) (lf 102265051635858)) (node (lf 97926681079912863791333380) (lf 12885934180) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870067985174806694) (lf 1130534363252768862) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1035913683047514123)) (node (node (lf 10846928731713944436742) (lf 8855355984270085161004) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 114912724082885) (lf 1035945568885309526) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507124957392) (lf 8560226073697495678984) (lf 132507124957392) (lf 132507124957392)) (lf 864785696656031768))) (node (node (node (lf 94568470126724) (lf 774704902646890524) (lf 94568470126724) (lf 94568470126724)) (node (lf 1958079) (lf 8855274924974350483510) (lf 1958079) (lf 1958079)) (node (lf 122610110881943) (lf 1130525562193559572) (lf 122610110881943) (lf 122610110881943)) (node (lf 3244315) (lf 891820483057057824) (lf 3244315) (lf 3244315))) (node (node (lf 84023517546408279781031942) (lf 8486313014205142695976) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1405152774043533336) (lf 1035930177333149754) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 105785658223678075989245982) (lf 1130512369530224682) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3359067) (lf 7969930296323065118788) (lf 3359067) (lf 3359067))) (node (node (lf 120956816408724) (lf 1053934678895788072) (lf 120956816408724) (lf 120956816408724)) (node (lf 14362927298) (lf 1080981565829988424) (lf 14362927298) (lf 14362927298)) (node (lf 7449960491) (lf 747672307484590088) (lf 7449960491) (lf 7449960491)) (lf 123158187999243)) (node (node (lf 26940786663433) (lf 1080958476085919788) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449747535) (lf 8634112174264247173210) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 7453250294686092181516) (lf 1859795) (lf 1859795)) (lf 864791194214252568))))) (node (node (node (node (node (lf 548869) (lf 8486322012608304431128) (lf 548869) (lf 548869)) (node (lf 3288670245) (lf 8855491092258906521644) (lf 3288670245) (lf 3288670245)) (node (lf 7449731143) (lf 1080983765792981082) (lf 7449731143) (lf 7449731143)) (node (lf 8523800679) (lf 7453340366678639755276) (lf 8523800679) (lf 8523800679))) (node (node (lf 139275) (lf 864790094971043868) (lf 139275) (lf 139275)) (node (lf 1369121227708629008) (lf 963875885588070454) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 122609976533143) (lf 1130494776001740822) (lf 122609976533143) (lf 122609976533143)) (node (lf 3522845) (lf 999917870841004064) (lf 3522845) (lf 3522845))) (node (node (lf 117657945956498) (lf 864791195287994408) (lf 117657945956498) (lf 117657945956498)) (node (lf 34638576050203) (lf 116561118134344) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967062742) (lf 1130531061228175402) (lf 14967062742) (lf 14967062742)) (node (lf 3539291) (lf 8191291226307494019142) (lf 3539291) (lf 3539291))) (node (node (lf 2214846487) (lf 1035920281728499752) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453701) (lf 123152013983816) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411765419) (lf 972852292208558088) (lf 131407411765419) (lf 131407411765419)) (lf 128655746220039))) (node (node (node (lf 2483101701) (lf 105563317846040) (lf 2483101701) (lf 2483101701)) (node (lf 128104447385737) (lf 1008911881727639604) (lf 128104447385737) (lf 128104447385737)) (node (lf 15034097868) (lf 1053968765098475622) (lf 15034097868) (lf 15034097868)) (node (lf 16510681304) (lf 7969885233938512265236) (lf 16510681304) (lf 16510681304))) (node (node (lf 1812127763) (lf 954868684588482588) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 8634058111277509328950) (lf 1466419) (lf 1466419)) (node (lf 15101272279) (lf 1130511268944838682) (lf 15101272279) (lf 15101272279)) (node (lf 3211569) (lf 7969786164642314584102) (lf 3211569) (lf 3211569))) (node (node (lf 1677893641) (lf 918839888374759464) (lf 1677893641) (lf 1677893641)) (node (lf 12953575607) (lf 981901279884951636) (lf 12953575607) (lf 12953575607)) (node (lf 1859683) (lf 1130525565012131902) (lf 1859683) (lf 1859683)) (lf 3506535)) (node (node (lf 2617548835) (lf 8264961094718503436332) (lf 2617548835) (lf 2617548835)) (node (lf 57730333810761) (lf 1008918473428697164) (lf 57730333810761) (lf 57730333810761)) (node (lf 1957999) (lf 7969741112153366380552) (lf 1957999) (lf 1957999)) (lf 1035951066443415563))) (node (node (node (lf 319495) (lf 8855392002071987912728) (lf 319495) (lf 319495)) (node (lf 129205167038635) (lf 8855392017465150701620) (lf 129205167038635) (lf 129205167038635)) (node (lf 1744981) (lf 1130522262853320712) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 7969786155846221561878) (lf 3260675) (lf 3260675))) (node (node (lf 46732801187861) (lf 8634058096983858167836) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187621) (lf 963875885856505914) (lf 3557187621) (lf 3557187621)) (node (lf 9224371956933029675210) (lf 138002668584992) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178821) (lf 8191327237512327004198) (lf 3178821) (lf 3178821))) (node (node (lf 32437673631771) (lf 1080956277062434856) (lf 32437673631771) (lf 32437673631771)) (node (lf 14161600707) (lf 1035947773948379226) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 1130517869235929162) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359103)) (node (node (lf 99517413499043) (lf 981890283426496556) (lf 99517413499043) (lf 99517413499043)) (node (lf 129207314784459) (lf 1035944469373681748) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211049) (lf 7674728314962298044424) (lf 7584211049) (lf 7584211049)) (lf 864783497632743448))) (node (node (node (lf 352267) (lf 1053925882802765848) (lf 352267) (lf 352267)) (node (lf 95119165653132) (lf 8634112153373526245428) (lf 95119165653132) (lf 95119165653132)) (node (lf 52232775721043) (lf 1130534357749841932) (lf 52232775721043) (lf 52232775721043)) (node (lf 3244303) (lf 8781623039076013375510) (lf 3244303) (lf 3244303))) (node (node (lf 7822122132367603810436) (lf 8486276985408123666472) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015642742935) (lf 8265123232001670463546) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034775) (lf 1130511269750145062) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375445) (lf 7674737351848366751806) (lf 3375445) (lf 3375445))) (node (node (lf 1286173) (lf 8855401018067335692328) (lf 1286173) (lf 1286173)) (node (lf 116561454579844) (lf 128655746383978) (lf 116561454579844) (lf 116561454579844)) (node (lf 62129454243913) (lf 7969660047360073564168) (lf 62129454243913) (lf 62129454243913)) (lf 837769590141796359)) (node (node (lf 12282306727) (lf 8855401020266358947884) (lf 12282306727) (lf 12282306727)) (node (lf 114912724033677) (lf 1035945570495938646) (lf 114912724033677) (lf 114912724033677)) (node (lf 811091) (lf 7231799293808627335180) (lf 811091) (lf 811091)) (lf 8264916047727113371672)))) (node (node (node (node (lf 548899) (lf 8264979098121896673304) (lf 548899) (lf 548899)) (node (lf 3288670217) (lf 7896026217641687826484) (lf 3288670217) (lf 3288670217)) (node (lf 62128917192783) (lf 123153758847072) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986798647) (lf 8781541968785162420236) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140957193) (lf 8855247889082935050268) (lf 1140957193) (lf 1140957193)) (node (lf 1369155862660448272) (lf 1035933479626129462) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1777753) (lf 1130512368188047382) (lf 1777753) (lf 1777753)) (node (lf 3309861) (lf 7969741127546529169444) (lf 3309861) (lf 3309861))) (node (node (lf 1253401) (lf 8486322021404397453352) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 12885721160) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332689952801) (lf 1130512369932877872) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408225) (lf 8781623065464292442182) (lf 3408225) (lf 3408225))) (node (node (lf 4228112411) (lf 864790096044785708) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852103) (lf 131948912345160) (lf 48933703852103) (lf 48933703852103)) (node (lf 1126029114627145898) (lf 6125057697579801018376) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 12885934091))) (node (node (node (lf 9463472261) (lf 1008889885857742872) (lf 9463472261) (lf 9463472261)) (node (lf 1044928033423917192) (lf 1080969475765698612) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1728595) (lf 1130485978969063432) (lf 1728595) (lf 1728595)) (node (lf 2056379) (lf 882787994900365334) (lf 2056379) (lf 2056379))) (node (node (lf 10403094675) (lf 105563586068508) (lf 10403094675) (lf 10403094675)) (node (lf 3959840803) (lf 8634085132875273601078) (lf 3959840803) (lf 3959840803)) (node (lf 123709622493337) (lf 1130522264061280282) (lf 123709622493337) (lf 123709622493337)) (node (lf 3522869) (lf 7969849215037097885734) (lf 3522869) (lf 3522869))) (node (node (lf 5972959257) (lf 1008911880922333224) (lf 5972959257) (lf 5972959257)) (node (lf 1581246) (lf 1053958873923010644) (lf 1581246) (lf 1581246)) (node (lf 15772475619) (lf 1130514570298343492) (lf 15772475619) (lf 15772475619)) (lf 3285391)) (node (node (lf 6644129827) (lf 819749698637578284) (lf 6644129827) (lf 6644129827)) (node (lf 99135754527527676485877828) (lf 112158642569292) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 69826572574823) (lf 7231916385199915925512) (lf 69826572574823) (lf 69826572574823)) (lf 131948912345099))) (node (node (node (lf 40134926082057) (lf 963853889852588056) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 8634040095779488186420) (lf 1417261) (lf 1417261)) (node (lf 1531272257522401300) (lf 1130484879725854732) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3547567) (lf 8191210135125922136086) (lf 3547567) (lf 3547567))) (node (node (lf 99516339626131) (lf 1053928081826021404) (lf 99516339626131) (lf 99516339626131)) (node (lf 99517816152213) (lf 1053947878404079674) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305051) (lf 138004682096672) (lf 15101305051) (lf 15101305051)) (node (lf 3342663) (lf 7969849217236121141290) (lf 3342663) (lf 3342663))) (node (node (lf 50031738707987) (lf 8855355982071061905448) (lf 50031738707987) (lf 50031738707987)) (node (lf 8338874188302428700867) (lf 123158188032096) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608643239) (lf 1130534361910591562) (lf 128108608643239) (lf 128108608643239)) (lf 3473791)) (node (node (lf 810742502202319010) (lf 1053947877464555564) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 128656552321218) (lf 1080980467258097748) (lf 128656552321218) (lf 128656552321218)) (node (lf 62129856716849) (lf 7674737322161552801800) (lf 62129856716849) (lf 62129856716849)) (lf 8486258962213521129496))) (node (node (node (lf 42334217805837) (lf 8855473066865280729112) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564849) (lf 1080962875072053300) (lf 1564849) (lf 1564849)) (node (lf 103367511432038939215151174) (lf 1130493676355878932) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178773) (lf 7969930273233320935450) (lf 3178773) (lf 3178773))) (node (node (lf 7822230220957885309060) (lf 6715425583125804515368) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1107986125593821334) (lf 981886981804605498) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 69825498701903) (lf 1130522264866586662) (lf 69825498701903) (lf 69825498701903)) (node (lf 3490133) (lf 8191291221909447508030) (lf 3490133) (lf 3490133))) (node (node (lf 18143888187405) (lf 8634058103580927934504) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687899719) (lf 963886874261880904) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129453998121) (lf 7231799291609604079624) (lf 62129453998121) (lf 62129453998121)) (lf 105565598990347)) (node (node (lf 15503646887) (lf 8855419034664868462636) (lf 15503646887) (lf 15503646887)) (node (lf 936861435992506508) (lf 1008926170010091610) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056439) (lf 7010456379322219577356) (lf 2056439) (lf 2056439)) (lf 774702707247513624)))) (node (node (node (node (lf 1597573) (lf 954868684320047128) (lf 1597573) (lf 1597573)) (node (lf 89464347790445215167578120) (lf 864793395116589108) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 62128917192777) (lf 1053965466563592288) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023607) (lf 675621310113693716) (lf 2023607) (lf 2023607))) (node (node (lf 3288473609) (lf 864793393505976348) (lf 3288473609) (lf 3288473609)) (node (lf 12953460905) (lf 1008906378532159542) (lf 12953460905) (lf 12953460905)) (node (lf 53332287348809) (lf 1130525562327777302) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260711) (lf 8191147092427720228900) (lf 3260711) (lf 3260711))) (node (node (lf 18143619768329) (lf 837761894499958824) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564735) (lf 12885934152) (lf 1564735) (lf 1564735)) (node (lf 123710025212121) (lf 1130525564072607792) (lf 123710025212121) (lf 123710025212121)) (node (lf 3539297) (lf 8781623070961850581072) (lf 3539297) (lf 3539297))) (node (node (lf 6375858207) (lf 8043591158634331406380) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964745) (lf 1080992560946430024) (lf 48933166964745) (lf 48933166964745)) (node (lf 876621) (lf 7674584199774221926408) (lf 876621) (lf 876621)) (lf 1035944469373550603))) (node (node (node (lf 10000375941) (lf 7822338305145354944536) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 1053941275965325364) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698586323) (lf 1130494775062216712) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563640414) (lf 1044917583901622294) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12013723795) (lf 105563586281500) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 8634112154473037873206) (lf 12148170915) (lf 12148170915)) (node (lf 1794139) (lf 137999715434528) (lf 1794139) (lf 1794139)) (node (lf 3227961) (lf 7674728331454972461094) (lf 3227961) (lf 3227961))) (node (node (lf 119307280507017) (lf 1080969474960392232) (lf 119307280507017) (lf 119307280507017)) (node (lf 4765294659) (lf 1008923977160851542) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 1130531062973005892) (lf 15772442787) (lf 15772442787)) (lf 3391859)) (node (node (lf 15235063971) (lf 8486340038001930223660) (lf 15235063971) (lf 15235063971)) (node (lf 58829979639883) (lf 1080976069211586636) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324303) (lf 8191147077034557440008) (lf 69826438324303) (lf 69826438324303)) (lf 126452293746699))) (node (node (node (lf 79791760605869320014209030) (lf 981868288362102808) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 24741897609229) (lf 8855419039062914973748) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307415701) (lf 1130493675819008012) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260681) (lf 8191237156723686408214) (lf 3260681) (lf 3260681))) (node (node (lf 117108525703317) (lf 1035913684658733084) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148048020) (lf 1008908577555415098) (lf 12148048020) (lf 12148048020)) (node (lf 15101305045) (lf 1130507971080994852) (lf 15101305045) (lf 15101305045)) (node (lf 3195211) (lf 7305793455477668479024) (lf 3195211) (lf 3195211))) (node (node (lf 85232590957989897410068490) (lf 8486457129393218813992) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530505183301) (lf 126456722931812) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266394310) (lf 1130531064315183192) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 1035911484024225803)) (node (node (lf 1368103) (lf 1080958476085690412) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 1008923970986836054) (lf 1679437) (lf 1679437)) (node (lf 132507192074449) (lf 8781541966586139164680) (lf 132507192074449) (lf 132507192074449)) (lf 6641602569237720039448))) (node (node (node (lf 81000834017453136398098442) (lf 864783497901178908) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1958059) (lf 8043618185729653817398) (lf 1958059) (lf 1958059)) (node (lf 119311441748167) (lf 1130507970007253012) (lf 119311441748167) (lf 119311441748167)) (node (lf 3277079) (lf 936853181466918944) (lf 3277079) (lf 3277079))) (node (node (lf 84023517438318590189256710) (lf 7896017203845363302440) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691421721) (lf 1080966172667314234) (lf 3691421721) (lf 3691421721)) (node (lf 105784551419033653416149022) (lf 1130500274902138922) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424599) (lf 7969885260326791331908) (lf 3424599) (lf 3424599))) (node (node (lf 86322065875085) (lf 8486511172588747358248) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768226848774) (lf 981902372551442504) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175145129) (lf 8191029983444245594120) (lf 16175145129) (lf 16175145129)) (lf 117660629778443)) (node (node (lf 2751782949) (lf 8634085127377715462188) (lf 2751782949) (lf 2751782949)) (node (lf 5436465227) (lf 1053962166686482522) (lf 5436465227) (lf 5436465227)) (node (lf 2056419) (lf 7969741114352389636108) (lf 2056419) (lf 2056419)) (lf 810731502521712664)))) (node (node (node (node (lf 106663500726404) (lf 105563317633048) (lf 106663500726404) (lf 106663500726404)) (node (lf 128104984289447) (lf 918839889180065844) (lf 128104984289447) (lf 128104984289447)) (node (lf 101553901350691461298487312) (lf 1080992560946430052) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16577798361) (lf 936830091722489876) (lf 16577798361) (lf 16577798361))) (node (node (lf 5436219409) (lf 8633913981795782049820) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833321) (lf 918834386253217846) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332287332377) (lf 1130494776270176282) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195179) (lf 7969885242734605287460) (lf 3195179) (lf 3195179))) (node (node (lf 48929945346057) (lf 8633913988392851816488) (lf 48929945346057) (lf 48929945346057)) (node (lf 1432179320012849182) (lf 1008918479602712652) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 123709958095064) (lf 1130512370872401982) (lf 123709958095064) (lf 123709958095064)) (lf 3506533)) (node (node (lf 87046200935750735069642768) (lf 8855247897879028072492) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535120437257) (lf 8855392030659290234956) (lf 44535120437257) (lf 44535120437257)) (node (lf 925741) (lf 7010510420318724866056) (lf 925741) (lf 925741)) (lf 117656200593419))) (node (node (node (lf 13221666949) (lf 7896161310237346398232) (lf 13221666949) (lf 13221666949)) (node (lf 10994736881380117200906) (lf 8855355988668131672116) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14430134467) (lf 1130511267736879112) (lf 14430134467) (lf 14430134467)) (node (lf 3187075) (lf 7305658333195195957270) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 954848889621086236) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 1080963974583681078) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224209946) (lf 138001460477984) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244351) (lf 7969885243834116915238) (lf 3244351) (lf 3244351))) (node (node (lf 118757524684948) (lf 981877083783888936) (lf 118757524684948) (lf 118757524684948)) (node (lf 13624713411) (lf 1080981571198910550) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616135) (lf 1130522267014070342) (lf 61029942616135) (lf 61029942616135)) (lf 3449251)) (node (node (lf 55528894308389) (lf 105564659580972) (lf 55528894308389) (lf 55528894308389)) (node (lf 99740291233317385855918090) (lf 8634058127770183745620) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175194347) (lf 7674701293364533772296) (lf 16175194347) (lf 16175194347)) (lf 8043483061248158040088))) (node (node (node (lf 92369178402948) (lf 8634085116382599184408) (lf 92369178402948) (lf 92369178402948)) (node (lf 95119232770189) (lf 8855446060660679245876) (lf 95119232770189) (lf 95119232770189)) (node (lf 972894631594852500) (lf 1130507969470382092) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3195149) (lf 7969930271034297679894) (lf 3195149) (lf 3195149))) (node (node (lf 99516339626117) (lf 774711499716657192) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691307031) (lf 8855355991966666555450) (lf 3691307031) (lf 3691307031)) (node (lf 14832803997) (lf 1130534359360454692) (lf 14832803997) (lf 14832803997)) (node (lf 3457357) (lf 7305793463174249873470) (lf 3457357) (lf 3457357))) (node (node (lf 119857237680274) (lf 8265105207707556298792) (lf 119857237680274) (lf 119857237680274)) (node (lf 117111747289283) (lf 1053968769527660646) (lf 117111747289283) (lf 117111747289283)) (node (lf 1908841) (lf 1130534363923857512) (lf 1908841) (lf 1908841)) (lf 105564390883339)) (node (node (lf 10847144904496058220550) (lf 954857685714108460) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 121510062301387) (lf 1053959967663226966) (lf 121510062301387) (lf 121510062301387)) (node (lf 132507124957360) (lf 8191327221019652587528) (lf 132507124957360) (lf 132507124957360)) (lf 774702703623634968))) (node (node (node (lf 112160656171140) (lf 774704904525938716) (lf 112160656171140) (lf 112160656171140)) (node (lf 1071961176731369638) (lf 837769594705231926) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 135804250415303) (lf 1130534358286712852) (lf 135804250415303) (lf 135804250415303)) (node (lf 3277083) (lf 1044942872669356064) (lf 3277083) (lf 3277083))) (node (node (lf 118207768879251) (lf 8633886966795087544360) (lf 118207768879251) (lf 118207768879251)) (node (lf 171527438237720) (lf 8855491099955487916090) (lf 171527438237720) (lf 171527438237720)) (node (lf 123160269373654) (lf 1130514568553513002) (lf 123160269373654) (lf 123160269373654)) (node (lf 3391835) (lf 8191291225207982391364) (lf 3391835) (lf 3391835))) (node (node (lf 120956816408716) (lf 1080956277062664232) (lf 120956816408716) (lf 120956816408716)) (node (lf 15436669122) (lf 117656200593480) (lf 15436669122) (lf 15436669122)) (node (lf 7181262891) (lf 855758700152094728) (lf 7181262891) (lf 7181262891)) (lf 12885721095)) (node (node (lf 57727649128487) (lf 94566456524844) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302214727) (lf 8855473103149164445786) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 7969759128750899150860) (lf 1859763) (lf 1859763)) (lf 819738699897421848))))) (node (node (node (node (node (lf 286731) (lf 8633895965198249279512) (lf 286731) (lf 286731)) (node (lf 26940786647049) (lf 1053936879261270060) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449862223) (lf 1035951066443448416) (lf 7449862223) (lf 7449862223)) (node (lf 8523800663) (lf 7969849200743446724620) (lf 8523800663) (lf 8523800663))) (node (node (lf 253969) (lf 8043591149838238384156) (lf 253969) (lf 253969)) (node (lf 1369155862660481064) (lf 981890284097585206) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 9076798002144061571270) (lf 1130496975025029142) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178785) (lf 1044953867785797664) (lf 3178785) (lf 3178785))) (node (node (lf 963870386017198226) (lf 819747495990444072) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1414164371814629402) (lf 117660629778504) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1843297) (lf 1130534359763107882) (lf 1843297) (lf 1843297)) (node (lf 3277151) (lf 8560226107782356140102) (lf 3277151) (lf 3277151))) (node (node (lf 4228128799) (lf 8855491090059883266088) (lf 4228128799) (lf 4228128799)) (node (lf 48933166964805) (lf 1080987063388209224) (lf 48933166964805) (lf 48933166964805)) (node (lf 129207851638955) (lf 999873890375434248) (lf 129207851638955) (lf 129207851638955)) (lf 128655746220043))) (node (node (node (lf 4630585349) (lf 918817891968155672) (lf 4630585349) (lf 4630585349)) (node (lf 128104984289417) (lf 105565196681268) (lf 128104984289417) (lf 128104984289417)) (node (lf 16107839692) (lf 1080992561886003306) (lf 16107839692) (lf 16107839692)) (node (lf 1900760) (lf 7969930269934786052116) (lf 1900760) (lf 1900760))) (node (node (lf 3422773267) (lf 963875883843239964) (lf 3422773267) (lf 3422773267)) (node (lf 3691421747) (lf 981884782781349942) (lf 3691421747) (lf 3691421747)) (node (lf 123709622509721) (lf 1130512368456482842) (lf 123709622509721) (lf 123709622509721)) (node (lf 3244337) (lf 8560081975002093977638) (lf 3244337) (lf 3244337))) (node (node (lf 5972893717) (lf 954868685393788968) (lf 5972893717) (lf 5972893717)) (node (lf 105565935583414) (lf 1008922877649223764) (lf 105565935583414) (lf 105565935583414)) (node (lf 6913040483) (lf 1130531062570352702) (lf 6913040483) (lf 6913040483)) (lf 3539303)) (node (node (lf 2885984291) (lf 819749696892747820) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852041) (lf 8855446073854818779212) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856929895) (lf 8560036922513145774088) (lf 62129856929895) (lf 62129856929895)) (lf 123153758814219))) (node (node (node (lf 581639) (lf 954846692342661144) (lf 581639) (lf 581639)) (node (lf 15772115115) (lf 8043744285419708792884) (lf 15772115115) (lf 15772115115)) (node (lf 1531272257522516036) (lf 1130525561388253192) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293443) (lf 8560081966206000955414) (lf 3293443) (lf 3293443))) (node (node (lf 83417800140907063963435012) (lf 1008892085149630492) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557187605) (lf 981890284366020666) (lf 3557187605) (lf 3557187605)) (node (lf 9224371956933029675162) (lf 138003205521440) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162439) (lf 8781623047872106397734) (lf 3162439) (lf 3162439))) (node (node (lf 50029725442067) (lf 92367433039912) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235342531) (lf 1053962172457893978) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798886) (lf 1130522267282505802) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3383707)) (node (node (lf 99517413531813) (lf 1008911881190768684) (lf 99517413531813) (lf 99517413531813)) (node (lf 129207314768067) (lf 1053958868151599188) (lf 129207314768067) (lf 129207314768067)) (node (lf 7584211025) (lf 7969876220142187741192) (lf 7584211025) (lf 7584211025)) (lf 756688305114120216))) (node (node (node (lf 614411) (lf 1080947480969642008) (lf 614411) (lf 614411)) (node (lf 96768634421388) (lf 1035926878798266420) (lf 96768634421388) (lf 96768634421388)) (node (lf 48934106587159) (lf 1130485979774369812) (lf 48934106587159) (lf 48934106587159)) (node (lf 3260687) (lf 7969741122048971030554) (lf 3260687) (lf 3260687))) (node (node (lf 7822230220957885309074) (lf 8633850937998068514856) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 855784546461073558) (lf 8486484160886587736122) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 69825498701915) (lf 1130512369261789222) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391829) (lf 7969885257028256448574) (lf 3391829) (lf 3391829))) (node (node (lf 18143888236565) (lf 963862687690440744) (lf 18143888236565) (lf 18143888236565)) (node (lf 116561924366468) (lf 131954281267312) (lf 116561924366468) (lf 116561924366468)) (node (lf 57731273269289) (lf 675614713043927048) (lf 57731273269289) (lf 57731273269289)) (lf 105565330522119)) (node (node (lf 15503532199) (lf 981879283478380588) (lf 15503532199) (lf 15503532199)) (node (lf 121510062301325) (lf 8855491115348650704982) (lf 121510062301325) (lf 121510062301325)) (node (lf 811059) (lf 8191029985643268849676) (lf 811059) (lf 811059)) (lf 774702705502683160)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855274908481676066840) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 819754094939258932) (lf 7046832169) (lf 7046832169)) (node (lf 53331750395977) (lf 8855473106447699329120) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986667575) (lf 8191264172823892541452) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214731789) (lf 864791194482688028) (lf 2214731789) (lf 2214731789)) (node (lf 11879686313) (lf 1053947878135644214) (lf 11879686313) (lf 11879686313)) (node (lf 53332287348821) (lf 1130514567211335702) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162407) (lf 8560036937906308562980) (lf 3162407) (lf 3162407))) (node (node (lf 18143619768341) (lf 8633895973994342301736) (lf 18143619768341) (lf 18143619768341)) (node (lf 1126004372998078634) (lf 126456722931784) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332287299617) (lf 1130514568956166192) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440993) (lf 8560289158177139441734) (lf 3440993) (lf 3440993))) (node (node (lf 6375596059) (lf 810742495758942252) (lf 6375596059) (lf 6375596059)) (node (lf 57729796874311) (lf 1053968763756265544) (lf 57729796874311) (lf 57729796874311)) (node (lf 9224444022773874507946) (lf 6493992579054663139336) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 126450682888203))) (node (node (node (lf 10000343173) (lf 83569595187224) (lf 10000343173) (lf 10000343173)) (node (lf 1044931881915957384) (lf 105565196894260) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5839167571) (lf 1130488177992351752) (lf 5839167571) (lf 5839167571)) (node (lf 2056413) (lf 891795194289324054) (lf 2056413) (lf 2056413))) (node (node (lf 12013707411) (lf 1035933477881298972) (lf 12013707411) (lf 12013707411)) (node (lf 3959840787) (lf 8855446061760190873654) (lf 3959840787) (lf 3959840787)) (node (lf 14564368537) (lf 1130525562596212762) (lf 14564368537) (lf 14564368537)) (node (lf 3424567) (lf 8191210143922015158310) (lf 3424567) (lf 3424567))) (node (node (lf 5972893705) (lf 105564391374888) (lf 5972893705) (lf 5972893705)) (node (lf 12953567408) (lf 1080980471687282772) (lf 12953567408) (lf 12953567408)) (node (lf 15504007363) (lf 1130517868833275972) (lf 15504007363) (lf 15504007363)) (lf 3309935)) (node (node (lf 11208532131) (lf 864793394579718188) (lf 11208532131) (lf 11208532131)) (node (lf 99135754527523827993837576) (lf 8634112166567665778764) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 69826572574799) (lf 7305703361494888349704) (lf 69826572574799) (lf 69826572574799)) (lf 8456536075))) (node (node (node (lf 79790579942186610048679940) (lf 8855401009271242670104) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941055131685) (lf 8855401024664405458996) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307530437) (lf 1130485979237498892) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178761) (lf 8560145016600784257046) (lf 3178761) (lf 3178761))) (node (node (lf 117108525670547) (lf 1080949679992897564) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148162724) (lf 1080969476168351802) (lf 12148162724) (lf 12148162724)) (node (lf 14832853205) (lf 1130494776941264932) (lf 14832853205) (lf 14832853205)) (node (lf 3408201) (lf 7969930282029413957674) (lf 3408201) (lf 3408201))) (node (node (lf 85231410240267290920763402) (lf 7896161319033439420456) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 1035951072483262560) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 1130525566220091472) (lf 131407277777095) (lf 131407277777095)) (lf 3506559)) (node (node (lf 774711505958748292) (lf 1080969475228827692) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 128657491853515) (lf 981902373222563926) (lf 128657491853515) (lf 128657491853515)) (node (lf 7584161873) (lf 7969885227341442498568) (lf 7584161873) (lf 7584161873)) (lf 8633832914803465977880))) (node (node (node (lf 80999653353768227677749252) (lf 8855491081263790243864) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1958065) (lf 864793395250806838) (lf 1958065) (lf 1958065)) (node (lf 103367511432038939215151126) (lf 1130494775867523092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195157) (lf 972868784883023904) (lf 3195157) (lf 3195157))) (node (node (lf 1237015) (lf 864790095776350248) (lf 1237015) (lf 1237015)) (node (lf 1107989974220062870) (lf 8855446063959214129210) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 69825364451415) (lf 1130525563401519142) (lf 69825364451415) (lf 69825364451415)) (node (lf 3539285) (lf 8191327250706466537534) (lf 3539285) (lf 3539285))) (node (node (lf 1279039888305635348) (lf 8855419032465845207080) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 56630687883331) (lf 1008922871206674504) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175145191) (lf 7305586267904576503816) (lf 16175145191) (lf 16175145191)) (lf 1053944574500093959)) (node (node (lf 1035927981128999074) (lf 981879285223211052) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 990906280989769868) (lf 8486511200076538052698) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2023651) (lf 8191048000041778364428) (lf 2023651) (lf 2023651)) (lf 864790094702608408)))) (node (node (node (node (lf 1335443) (lf 963875883574804504) (lf 1335443) (lf 1335443)) (node (lf 97318121824421) (lf 8633913994989921583156) (lf 97318121824421) (lf 97318121824421)) (node (lf 53331750363153) (lf 1080987064327864416) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577781975) (lf 7010438369321756573716) (lf 16577781975) (lf 16577781975))) (node (node (lf 5435957257) (lf 837755297430192156) (lf 5435957257) (lf 5435957257)) (node (lf 16174686377) (lf 100062269603894) (lf 16174686377) (lf 16174686377)) (node (lf 53332287348761) (lf 1130534358420930582) (lf 53332287348761) (lf 53332287348761)) (node (lf 3309863) (lf 8560081973902582349860) (lf 3309863) (lf 3309863))) (node (node (lf 2214797335) (lf 7822257249148155150376) (lf 2214797335) (lf 2214797335)) (node (lf 69823216705591) (lf 954875284074168396) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025179345) (lf 1130531061630828592) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309923) (lf 8781650096957661364312) (lf 3309923) (lf 3309923))) (node (node (lf 53328528793629) (lf 8264952087519248678956) (lf 53328528793629) (lf 53328528793629)) (node (lf 57729259986953) (lf 128651317035080) (lf 57729259986953) (lf 57729259986953)) (node (lf 876589) (lf 7969732104954111623176) (lf 876589) (lf 876589)) (lf 981902372551442443))) (node (node (node (lf 11074117765) (lf 8265060162915189489688) (lf 11074117765) (lf 11074117765)) (node (lf 10994520700901422022666) (lf 1080962874132201524) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14295916739) (lf 1130496974085505032) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563640382) (lf 6125057705276382412822) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14161207443) (lf 981870486714122268) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 1035927978309894198) (lf 12148170899) (lf 12148170899)) (node (lf 52232909840411) (lf 137999849668640) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277113) (lf 7969876236634862157862) (lf 3277113) (lf 3277113))) (node (node (lf 119307280490633) (lf 105564391587880) (lf 119307280490633) (lf 119307280490633)) (node (lf 5033730115) (lf 117660629893206) (lf 5033730115) (lf 5033730115)) (node (lf 1053968771877191842) (lf 1130534361507938372) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3473779)) (node (node (lf 11476983971) (lf 8633913990591875072044) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 8265105231896812109908) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503521126143666995278) (lf 8560081958509419560968) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 1080992560946429959))) (node (node (node (lf 92369178402948) (lf 981868290106933272) (lf 92369178402948) (lf 92369178402948)) (node (lf 26941055082509) (lf 1008905279289163828) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330671253) (lf 1130494775330652172) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293449) (lf 7674737329858134196246) (lf 3293449) (lf 3293449))) (node (node (lf 99516071190661) (lf 1053928083168247836) (lf 99516071190661) (lf 99516071190661)) (node (lf 1499191) (lf 1035930175722291258) (lf 1499191) (lf 1499191)) (node (lf 15101305037) (lf 1130512369127571492) (lf 15101305037) (lf 15101305037)) (node (lf 3293515) (lf 7674728336952530599984) (lf 3293515) (lf 3293515))) (node (node (lf 102814874558611) (lf 8855392010868080934952) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042054213) (lf 128655746220132) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870068535266394278) (lf 1130534362850115672) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 105563585478663)) (node (node (lf 56628540153895) (lf 918828888695078956) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921869) (lf 8486511197877514797142) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507191877809) (lf 7969930263337716285448) (lf 132507191877809) (lf 132507191877809)) (lf 6715389545532692463640))) (node (node (node (lf 112711552835717) (lf 8855193845887406506012) (lf 112711552835717) (lf 112711552835717)) (node (lf 1564839) (lf 8486340043499488362550) (lf 1564839) (lf 1564839)) (node (lf 119311441748119) (lf 1130512368053829652) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293463) (lf 972881979022753824) (lf 3293463) (lf 3293463))) (node (node (lf 84023517546404981246148614) (lf 8043591156435308150824) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3691323417) (lf 8634112156672061128762) (lf 3691323417) (lf 3691323417)) (node (lf 105785658228184424664121374) (lf 1130507971483648042) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3473751) (lf 8191246189211708604484) (lf 3473751) (lf 3473751))) (node (node (lf 121506572230805) (lf 8634085125178692206632) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217821735768159698950) (lf 1008923970718318664) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957033582760) (lf 8559964864919107715080) (lf 131957033582760) (lf 131957033582760)) (lf 119859653066759)) (node (node (lf 22542605918217) (lf 8855446056262632734764) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465223) (lf 1080983764853358682) (lf 5436465223) (lf 5436465223)) (node (lf 2056403) (lf 8191102043237306908684) (lf 2056403) (lf 2056403)) (lf 8633886957998994522136)))) (node (node (node (node (lf 1089541) (lf 1035933477612863512) (lf 1089541) (lf 1089541)) (node (lf 128104447402121) (lf 954868686199095348) (lf 128104447402121) (lf 128104447402121)) (node (lf 101553901350691461298454544) (lf 128651317035108) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16510681304) (lf 1044916484389994516) (lf 16510681304) (lf 16510681304))) (node (node (lf 1204243) (lf 8855274910680699322396) (lf 1204243) (lf 1204243)) (node (lf 132504104607917) (lf 8855355989767643299894) (lf 132504104607917) (lf 132504104607917)) (node (lf 48933972287513) (lf 1130496975293464602) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244331) (lf 8191246171619522560036) (lf 3244331) (lf 3244331))) (node (node (lf 5972893719) (lf 8855274917277769089064) (lf 5972893719) (lf 5972893719)) (node (lf 1432213954964701214) (lf 112163071754316) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 123709958095056) (lf 1130514569895690302) (lf 123709958095056) (lf 123709958095056)) (lf 3359079)) (node (node (lf 10625756950164884652048) (lf 810742499382820908) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57730333745221) (lf 963882477154910284) (lf 57730333745221) (lf 57730333745221)) (node (lf 827469) (lf 7231871349203642138632) (lf 827469) (lf 827469)) (lf 1035947767908483083))) (node (node (node (lf 13221798021) (lf 8043735262827291246616) (lf 13221798021) (lf 13221798021)) (node (lf 12550774955) (lf 8043735278220454035508) (lf 12550774955) (lf 12550774955)) (node (lf 14430134419) (lf 1130512367248523272) (lf 14430134419) (lf 14430134419)) (node (lf 3195139) (lf 7969741119849947774998) (lf 3195139) (lf 3195139))) (node (node (lf 29139004497941) (lf 8855392004271011168284) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550824099) (lf 105565599105082) (lf 12550824099) (lf 12550824099)) (node (lf 1558295504352788506) (lf 138001863180320) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277119) (lf 8560181054193896308774) (lf 3277119) (lf 3277119))) (node (node (lf 118757524684936) (lf 1008898681950765096) (lf 118757524684936) (lf 118757524684936)) (node (lf 14161584323) (lf 117660630106198) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616103) (lf 1130525565549002822) (lf 61029942616103) (lf 61029942616103)) (lf 3187075)) (node (node (lf 55528894341157) (lf 918839888643194924) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385788735498) (lf 8855419056655101018196) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194343) (lf 7969849198544423469064) (lf 16175194343) (lf 16175194343)) (lf 702645111464624152))) (node (node (node (lf 11275534473) (lf 8855446045267516456984) (lf 11275534473) (lf 11275534473)) (node (lf 97318390243469) (lf 1053941275965554740) (lf 97318390243469) (lf 97318390243469)) (node (lf 990909030104334484) (lf 1130512367516958732) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3244301) (lf 8560226081394077073430) (lf 3244301) (lf 3244301))) (node (node (lf 117108525670533) (lf 7895981175048344272936) (lf 117108525670533) (lf 117108525670533)) (node (lf 7986405415) (lf 8855392020763685584954) (lf 7986405415) (lf 7986405415)) (node (lf 14832738461) (lf 1130496976098770982) (lf 14832738461) (lf 14832738461)) (node (lf 3178833) (lf 7674728344649111994430) (lf 3178833) (lf 3178833))) (node (node (lf 119859250954395) (lf 963862685945610280) (lf 119859250954395) (lf 119859250954395)) (node (lf 117111747289221) (lf 1080990367291932774) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129454243941) (lf 5534689829625983565832) (lf 62129454243941) (lf 62129454243941)) (lf 1053934678895296519)) (node (node (lf 10847144912192706764806) (lf 8634031084182186917932) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 114912724082829) (lf 1080981565830103126) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507124760752) (lf 8560262102494514708488) (lf 132507124760752) (lf 132507124760752)) (lf 7527046284777389129752))) (node (node (node (lf 112161729912964) (lf 8486276978811053899804) (lf 112161729912964) (lf 112161729912964)) (node (lf 1450033) (lf 105565330669622) (lf 1450033) (lf 1450033)) (node (lf 119311441649815) (lf 1130488178931875862) (lf 119311441649815) (lf 119311441649815)) (node (lf 3391773) (lf 936857579513495584) (lf 3391773) (lf 3391773))) (node (node (lf 118209782161559) (lf 8855247895680004816936) (lf 118209782161559) (lf 118209782161559)) (node (lf 1405152774043533336) (lf 1053944575842664506) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 123160269373654) (lf 1130517867088445482) (lf 123160269373654) (lf 123160269373654)) (node (lf 3440987) (lf 8560226106682844512324) (lf 3440987) (lf 3440987))) (node (node (lf 990878240020267148) (lf 92367433269288) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 126458200121538) (lf 1008926169741606984) (lf 126458200121538) (lf 126458200121538)) (node (lf 61030076604459) (lf 882780298318970888) (lf 61030076604459) (lf 61030076604459)) (lf 12885721099)) (node (node (lf 2751782921) (lf 8634112148975479734316) (lf 2751782921) (lf 2751782921)) (node (lf 6375989323) (lf 1035947769519194202) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 8191120057635816423436) (lf 1728691) (lf 1728691)) (lf 7527091320773662916632))))))
set_option maxRecDepth 524288 in
private def p29215 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b34045864b0cd5192634786970c7a192432786cb1fd5407613b8273200217b42fa855b03a60b9404281f119be33ec61b8405012a40748078cfd06720dcc36386cb0c7a1924327869700a6000c0ee501f8c861994045501d8bbe3f9c316862b1fd2327c67d8cff186e10142e68bfd15f2052c808c08b0cc2199431e86430c9e1b247f5cfeb00a5402e34b87090d954016316862918462be411a8288a00301140238ce69f2706ac0ee408583e209dc1728ce11f264004042900304e633d480590051a22026e04d8cbaa00b00b40d581d31942401434886970c82192480886cb1a2a406e7fe80450c56403c6878505201a118c80ccd0d202f150c80ac33906ed4016802901385ae3f0a808cffd0d3a1b548078d0f0afe12dc11c83bd049a0f5403f500f8c5618a47d9500b987240260498cbaa00f043402c500384ee3d0e31685f90bda0bb47a1500184ee3384172900904e633d48009003200d40060d58ffd008a07c4315862903a6328480581dd0a76150c6868f472002343c045857f0cc6190436a900d1a2a12dc1df833306f940363158ffea0173ff402286930c861994801808aa01301947ea500799123ff402281f101161994321869305ba40160228fa91fab09cc67a4f939f263f52801ccbb0306061465081d31911400631581d31942063c68a8fff890a14127c9c27705ca33841398cf5035607c402282d703b61a4c321866518b601847fe8f930116023c65d4ffd8c5618a420084051ff7343c7a38d0c9f273e4c0e98ca1030632ea504c629140228142d88a089ff33d1c69f4ff7994e3d1c6544f2b809e00040794ab980623caa145c28b0115197632e8a7b8e821a924d5c62d0c5229ec4d5823515713fd639d86729fe702647d24ff18ce63fbe39d8664851719a414586ab8c921aaa7f6c20d185d3fae00283729fd3018c0328c9e9fcf027404a8c429fcb32840c58c889fc7327c0c58c869fbf010c164811305f70bec0798fdf0d653f8636a83ba9fbf1cfc3384fdd809e3e860458fa10c9d3f6e3168235124216c448d4fd58c5a3d0e198832686d73d0c14242e59faa0dac172827f1fb309cc1304fd3808a3e921b5c27706d6312c6798ccd1fb63f0a1b5c36b02ca3f146598cf30bf217b46668fc302ce3f74176813118f90dae1b58ccc9f57086402d436b9fb20b9412f8d1904ba341c7d5809904ee33cc0d5836b18963f740868fc305ae3f4a1b5cfd905ca0974683827719e606ac12f8d1900ca0dac7edcfd905ca097c68c81fb04ba341c0d58045013209347ed4fdd9fb20b9412e8d070356011412f8d19013200dc126805703e23f0c7edc2d7050a3d0c0ed4fd985ca3f5e1368fcd84e6098a794c3d50c5618a47a383e107be350c69b8d53008e0fdc19a83851f62356c28085050a0e118c7944fc78e7e1b1a7d8c3f7008e063c04586610cca18f432186df0d92106427283709f3f1d0433142e5999a0b947cf8fd685cb09cc6838fc31f8e0b9467981ab008a0b5c6668fab00ca0434091812d025231f46ab8c4b005e02ac082847b1ab63e6c7e68057011607c47d886689faf09cc6838fc31f8e0b9467981ab05ae33347d58fcd1fa63f561368d189fa701140fc81db03361a3c39f86869fa3066c7e7c08b1f421a1a7e6cfc7199a18bc047809318ca312c01681d300f63f2e0bd8fc9826201627e3cfc30bf217b47d74f9f82ca3f147cf8cb29f8b18b4315815e9f8718b47e0c3271f7f09b41984fbd8c7a193c027436b86d60434090811518fa325c7ddc0ab02050dae0fd80991f5601140cd86870d1218f432186610d1e194c04581dd00aa013c29d836b004e350c7918d369f73076c33a872d0d293ede079804f0ce21cfc3274fb587aa0ee27d9c3df079d3ec60ed86490d2d3ebe13b82ec9f5b1a5c04586490cd1074e316862b1f4d07360e6801303a53eae316862b030606146598fa7192d3ea60d581da9f4f02cc0b14fa5850a3e8e04586a31f431cfc3304f9f82ca059c0b48c7d18ca3e7601a807a9f3718ac314840307fe3e666a18f471a993e5e2f686209f2b18b431581629f2717e42f682ec9f2317b431146b189b61162326c64d0d613e3e25186229f1b15cc3104f8b8332144a7c4c0ff05d93e1e0a4816e9f0b034c7c04f838c160db42364f8185620b427bfc6150c453df679f801c9ef712343114f798dd211227bbc6131eeb12a43114f738c1218e27b8c0d31edf0acc1684f6d8a223dae37387430e193da606d82d09ecf10c42244f6589a218c27b1c6810dd31cf43744f618ade3d7e30886209ebb1b9437dc7470df53d6e2b7861e9eb311b47abc6e50de31d1c3784537802e006429b4f5589a20f141f54f5389223d462178446836706cc0d883129e9f0c4413983129e9b088402b4f4b844a01727a4c34307953d1e1a183d29e8b0a247a1c68f0e7e1a8a189c62d0625152e1be854b0aa218027a0c2b3059d3cfe0d981b50c013cf631483d29e77176c13785e09e73135c1f74f378c22189220ec3f5083903ae00c833f068203ac16686009e6b02ac0724f338c5218b457f4f318aee3cbe30886229e5b088402d4f2b844a016a794c37108323c9e363873f0dbd3c9662084b7188d3c8619e8f209e470cec1be4f2187b60f2a78fc4df0c611c663a187189e3b135c31847458e8e1d1221cc4370872007278dc4e5086612e278cc36d0759) (q (ReplayFast.packedGroup 6 0x190c34990131f510a1e1728543035602140f88d390da61b6411c869b0c7a1a8c14382850b9a024469d900f18bd1b661728543010a07c4316862b0b66169c2d8872b201e3f3462f89ef1376024436c472b810a07c4316862b0bbe34ec6028b01013a1b660a58fd28da70b942a1853f1a8202140f8862d049e094466b8c5f044a403c2ef8d3b1fce0fec2e686d30b6208d458046d38356011431586291802308c32cc63d0d460a32325c62b0c52327465485431e8e329a320c8d303a63fa40a2853b010a07c413b82e5080215fc3208c9d008a14fc2a18cb1194e1b4c126824f04a2326c6288225006e30bc04a8f2306fa0e0403f8ca5066611fc1ea8027195a0eec1d086d900a6192c32c46d383a614fc65881ab03e218a411c869b0c7a1a8c14382850b5a0254503872b185d190617288d30afe10040e98fe9028a02140f8827714121904677900d2002339c29e833919e2094c2e48d5105121a8c31e86d3034e0efa320c4010a7618bc31586290bee063c25b8bf5170219046738f230702339423f83571405190631586290f420ce41df86d50c82198c0458d51813232da0d3c6610d3608e411d81a70296333c0458225012a30d2504c2e511a6074c7f4808504a62822611c6610d36022c0a5823c977b34ec8068d4e975f317c8068c62941306ac2bf81f104721a6c31e86a30b920a1a501c4591779234e0e98fe9028a0b9404281f104ee18ac3148cdf193e01142a18cfb1e8e40344698cfd1a0610040c784b70116198431e86a3051a27ce2d685a71805065e01b807a828b074c172808503e209dc3158629028a3d1c806819704e6337c6818c9f19fa101c461c06711a601148068d03031e230c7d248d3813232e2461d00d1a0612dc0c78067008a074c12687b7011602540488c3718b221fe7e590248f6f093403380450cc6199432086430cf21b5434981dd001200340a883b902ca0f54036808118b11cae1128fd8832f051480681d305ca02140f88277032e0a0c2bf8691193a1cac677469180ca01140d58f9304721a443a0869c8e570b9413b81f1010a05140cb82830afe18ac31485f50bda12dc5fd85730aad0a0e032900d0c5218ac7a381d3195233a46a4818f080e27ca0cbc065201a18a43158f4703a607c4126824f04a2065c2e682830e5632a46748d49031e01147c984071f591ec67f786928e5707c43158629080215fc39587b1008a21fc3d047b183e210042bf872b00ca18ac31487b10c861a4c7c98c9d096e0cc45a347b18cca022c0c7818919311cae0328c6319b633bc6a78037008a01fc7c983d507ca1a446998641066e3f820cbd00d03a607c40cb84010afe16dc39586430d261ec467780451f251ec60f8862b0c521edc2ee85710f62230c5fd47b78c5618a43db8c0111873e4c43fc4b71939065e03286290c563d1c67480451f261a4c32186650c5218ac7a381d3195240346a48407031e21fc0454145810a05141298197028a019413b90010bda17d42ad81d305ca02140f888c3193a06ac7c9868f0d2218f432086a30d3a08e42bf8ca9201e177c655809d0b9a4012461c1450466230c130819700ca09dc80085ed0bea156c172808503e218ac50185df14122ebc46985cd0b96408c6758d3b1aa206ac7c98405044a1a447f386411fa61a740a58239183316a45ff48d38c5618a44698079079d2ebe032862d0c5635147f58ce9013a17347e98bfd02962be2501c1450466230c130819700ca09dc80085ed0bea156c0e982e5010a07c48078feb1406282467481ab1f261a44320869d047208dc5d788d31f9626d25d7c1f10c56172c2d48d4b17fe08940a58c41012a3f4a504c6290afe308c2cc8c18940708cc13081f10c5a18ac31485c30bba08944da857f15ee2fec60c814911a201e42cf8bae936b33a46208f93012a3d12461c197028a019413b85ed0bea156c0e9808503e20b94316862b0c5227a44da89ff1406230c2bf85b50bbe403c6748ca9029627ce7e9887f8132330a0cbc14500ca09dc80085ed0bea156c0e982e5010a07c4317862d0c563f340be8a092042094404889e9136a230c43f85df0292407464e8c9913e6065c7e9502180ca315c6288c531f2602640c18faca03b18b4315862913d226d44ff88c310fe15fc2108149079e32a2504c62b0c520fec20384051fd6317c69d8d3f079e09442808421118718a44ff8a030b5228220a2c277200217b42fa855b03a60b9404281f10c5605141398cdf19f630dc2028095203a3164010902107220e2c67f8cf91e4233f462c8c9f1fd218bc315862902fa32e40b4902911a20ecc4615029830605a4813c08b00e2198439f865aa03b409c0a28273186e33ec80e8391071633fc67c83e5007201fa813c14504e630dc67d81d30c5e3f34130901d006e0e441ca838b19fe340467c83e506ce01f422a817a828b09cc13b90010bda17d42ad81d305ca02140f88fe919be327c67d84051f96051446985dd044a098466881a503ba1a3c31e86a3204a3164048825705114096016807a828b07c431586290b963414112826119a206940ee86930c861994811814511a216a446a4145828a0524045828313d1408e316862915f616a457b48d38c5a18ac5fe8af90292234a7e5c62f1f9605fe317802d005e05fa810c0210c92014c0ee864f001a18f436383729fd710042028d388d9b) (ReplayFast.packedGroup 6 0x1d7e63f816d18cd1b9e37c87130e9d0bee3a186e6855f061431480c7022e1f3c35287490e861ae4314862d018e24744c4875f20560c1c15782a905f51a9631489890bda188c25484b112c6064c4bb41e583ca32f2348c32d12650a0e154830683cb328c0e986290c5a031c48e89890bf217b40f2902b05d6243a0f2c6291312322c315896d0bf217b435d86c30ea2045c17587cf121e3dcc2778f7512c5031e06386a5205a07940e99035191632f40c280431a1218bc315862d02c6057c00c80ad030240e46848cf700ca0264315862907a6347c81b827919c61a440d5853b0472170434e85c3050540de6848cf700ca40dc694503983a6322c0c280430c5618a4328807904ea0f3c6948d1f00ce40de2008ff2a06b074c81a85f90bda0baa0f2d02d19460794352903586561b5e314862d0dad079681685f90bda079417449ff8c52273236bc9ab15991a96063902d051e1b5c65186a50bf217b43148a07062e27344d482a1140a0ba410e81e9196227fc2af89f8935718a44d5831716c926ae3148a8e8daf074c19685f90bda0bac3528629151e2d9418b8c8b05ba40c467146a58c5218b414789b6818f1a9406386290c5a0a5456646a5818e40b418cc6290c5a0cac5664309847a1a7c34e873b0e821a4c35282239f26085e29d81b7851a170c2e040c7a05a031a0c9c60709d218e2063c1b719463e540db82231946074c6458043049a194467b821719c63ea434b87090cee0c2406386bb0d861d4404f80ad18ea044c07980f70326181c31c421783a617e42f6862905d6085c1958a8e842f17e4314821719aa0b3c50881bf1565088e0db8223063240b40e982dd191519be68f84011a511946314862d0cdd0c6681685ed19c60c648198cd486333e54816824d0bda18a43168017049633dc12790311a11088e32881b78c520c5411181b7062e2d9418c8c9f04d20caa18cc629049a18b40e983190cdf092c00b8f9486330b6c64341b784460c542fc85ed0c5206dc0e98318836f0934314862d193e06dc156c1a30495031e063831504460c2c15682ab036e19b60e985f90bda18a418cc2eb135506de126862b0c5218b464f824b0026006c0d881b704d209d41e98c9b193a32846598ca904ae01140ed80670802314434b807f0e120f5433486d707760cdc65283e51956177c04e85cd01160c646134223862a19b43378222a05f0e8c0138052844740bc2fc85ed0c52088c1958a8f05d240ce10d8620844717b4111502f8bf217b464d824f194240bc1749031843a1882817c62913570cb4547466f8cda18a418b8b650cde0c54195821705b23272337c5f90c52326c1678a6b037e307a336c3150c5219b418b832d16c9088e11186208cdb0c540e9824d0bf217b431482eb151e0cac150859d13550c262fc85ed0c520bac55d40c7860e0c2415782ab0552031a328d02d1945031e328902d194630ec0e98c8b0cde31740ba8c75197a043c0e98c8b197a06140ba8c75008603cc33886750e7e1cb43368695018e3ea40158ce304323352337c25504a233541108d088ca340b46518cbd03a6322c0498115205e0104027864f0ca21cfc3a0868f0cde3ea467180c718ba09541288cd5042e3422063c62b0c5a05d463a80c702ca057a0bac62b0c5a05d2817c62b0c5a00840118c5d18ea05d6056817502c140b613d826d005140ae1558317060d407608a811118d5238e35d86c30e0a12ea13fc62904fe4074473859311c5408664f857f1951407613b827f03f208141068ccf186a404e018805aa00b07e4674500383f23272792cf25185d13ce0a584f3195d09fe13f827b00513fbe017805c9fcf100c1ff8a08989b081c667416d815a3e520b5c16b02da31340b38c5082db05b40b48c6882d731ac64c816b18a531b6636810f19053f866618185191d3e7e65c8183030a327c0e98c869aa3022c7cf869c834f35440d38c589e9700c47a54fd9880a10041fd86d918c23f4e016805a8c8718ac3148cfd1e8e33ea31ec0450116199432186930cc218f435186291f263f4c29d8fdb13123e8e2d6828c80e318ac31483cf0db20f5401080709e8b04440794d5184ae09446684cd98d12194e39d865298ab18ac3148c411e8e30fa0a2c04503f60512611c57f19d129ee315862908021014504cce91e8e339a501c04301163fc407d49ef8c56118c235850519dd234e29f85431a811e8604a80911fce403c614472b85ba2ad236cc62b0c523d1c1e78c5f07be34ea320c099012a30c2141ca7b0511069e1278c54805300a480141458046013a014c2730051021667485431a7100a60a281d305ca02140f882770c5618a47f488d30c82192c1418ce91e8e400467384050db2069c2d385b10e56177c8078f2118ae0f3c672825100520f54144865d8cba01ca395c62d0c563014580823502960a1e7d18288834f09dc04286d905ca18a43158f4719ce14f46788287034d1b6604e80910da733ac8078c56834f0b9413b86290c563d1c6738405200202140f886d305121a8c31e81a713d630047e6900f0bbd1b4e314862b1e8e339c1278251199e315c112900f186a177c675839117290a1e31485cd0b5a33ac8078fcd18ae0944503428385ca09dc0e981450c82192c4698fe9010a07c43158629008a14fc1438f47201a0a0c6a58d49049e101c0c78cd9044a310404a808b0cca))) (q (q (ReplayFast.packedGroup 6 0x14ec2e085c3213e33ac6888d3b1a5e07ec04a8403004e42861c59089a112022a84fc18f00c6010404b83f91f62022c6958661073a1cfc36f841aa137063c031909b19d6344469d8d2f03f60254201909d8716404284dc18f00c6010404b83f91f62339c68681ab213307ec7d65097808218a46a28d0f19d2025c1fc81ab03f6022c7d686610cc614ec39f87410b821a8c34e85c3051240a62cb823c95b709d425b902895ab18b456d84e715a942566308263212709444d7509186e20144847c463021a0412814d0290c8542362e1828ca04f409c846827b1a49423618282751a05409e846902704f641aa813d08d096e05240a58063008218ac3148403211e102413d90591a3e023401083cf07aa409a847c4b7211a18bc3158629211e0f3c1e983d506660cf41f9806904f63ec482c508f84f6347a846c305211a09d4834508d860a40a620184b700c601043158629211a102413a8cfd197242041e7809300420f54814508d896e18bc315862921160f3c1e983d506660cf41f980691f6209d48404fb180c6025c1c88fb0a11709d467e50898cca194c02950879ab611ac64b508598c6403c6a7508398ca403c6a950599a4a348462e84b720b142066818c5919fe12dc8078cfca0ff325c69480a5060a055283ecd4319823fac1fd81690db141ee6458c8f20f3418444b503b8c6640ea83bc62b19ee340c6838633065a2d2a83ac305047715fc830823aa0e7325425b8c8ea0e3356c25b8f98a0df325c2008c8ea0db190c2008d069f3318ac3148f98a0d718ac3148d1d1a4a3d1c25b8d1ea0d3190c25b8d02a0cf0f541e7506587aa1062831c11101e90456020811501e9408646490211965225e2bf83be877705a444b423b8476168c1dd5061860a002c0068155076e08f282fc211072e40460209010a0bb3d1c6a445af8c5216ac2d78b64955b04545564feb9fd6350c1fe8d4ca0b719840455059a01e347a4d7c305135d196604586590cc1415e7f48c9f03563eb27fbc62b0c520ffc2018ff69a2f345c2a78d0ca0ab0c1457250538c5618a41ff84031a3e41467a38d1c9ff33fe46a4504f99fe0e0421585d90aad40d62a19034a09315fc824504d8c5218b431983050af62bfa825c57f15d13eb67d681dca09308e42d183bca03b18ac3148401080a4072823c7430e6b1cd42f550458c5618b45438b4b062e2b1a821c04103ee00940275041860a0c72353c6530d4d3e867d08054a07f118c28384fea07b045404981fb1f6d40ee2bf8d48a07300840118c5702ea31ba7f3c62b0c523f9a81bc2db1a3d40d61c58372a057143420f4fb780823cac384869703b600240018fb69e57010432b86771e553e6e2038f9a8f631ec40ef501d99863d1c6604ff587fe022a7f6cd0905c232227e7c1851f8a18ac3168163013e05940d5806501e619c433a873f0e5a1a1c3338695033a022c0f085070c5616cc280826f1f36356a7c8cf911965324e0d88c929f230c146834f7583a206c41314f4b84d2337a799ccf5060a3422649c6290c5a096c12546918ea21a4232fc6530cbd305621984e509751d7e3af808a97d33e5405681809577099c13482648d731d0c35c4aad8082024c0c2819b01e63fd43444aa38e5a1a82487cf95015a074c80e8c6702423202464c1e503a605b42fc85ed08d33ebc17541e583ca243c6508fed08d2232463481e503e23fba234c90f19422324634816d03ca18a45518aad185e04dc0989003066231fc1078cb108d22cea556c1e5121e08346504aa381fe32842fc85ed200609dc1754977805e016a4b1c5f90bda0ba2487c26d02da17e42f6826b05d111a6656846308d2329c2a983809193243c05e862f0c52258c7c8817b11920cc445884af018a2cb2464c62f017a243c4b18f9102f60b2464d862b0c5212a425884ff195e097c0b588d7118a139c464425f84be065a4b1c0bd0bf20b44487862b0c52294c53585ed0c4612a42588a4d09fe13bc657490f817a243c0f285ed12c60b2464d86211e9630bc0ff820d193a09ac65049638c521fdc0918c98921f17e416846478e12191a0b0c011005a06040b048719f9e067a3afc72d0ccd1d463a88c81025630b23a8c11d023230c2348cc93198e0454622416d82da1b5c336c315065905b6314862d0cda3ccc53c875f0bf20b440b68fc3194519b633686290d2207942fc875114220b440b68277200609b465047518c521a440f282a9060e1aec361875110e20be440348718c522aec2f68623095212c45518193155919b6348866d19451a463168691121e0c9c651862903ca18ac2fc862d05ee1d7c410887105a1243e7e1832c90e3032406981608ebf079431585ed0c520bdc17987f714a6188c25484b1149a296c21984ef03261bf625d87490d4b1d0c37e46918c5218ac60181e50bf217b431682f705e6188c4388a6b095212c41688be909fe305406480d309ca058465742af8cd2022a141cca303a6322a0f2c629018e079418a869083cb18a431680c7123a17e40f28c9903a605b47ca8c8118d6004414186a505a21d2447e874305521ae418342838c521f3c02b8111186107960f28629018e243c3e782af0c5a24742fc86a51f861d243a186b90dfa1d7c05e82d1050623f23afc62b0c52031c4b689890ebe03fc4b1843309de12ea487c2af018e043409181290ebe074c6348fef185d) (ReplayFast.packedGroup 6 0x96413890751a05096612980751ab61004031818d0082022c33187410d3a33bc12c8d030afe0c140d5823c84b301d467782531ab61004031818d008209a468a81fb0b9205320ecc3170b5a077a0a6c6290c5a0a1c126824b0362096466d407584a6053403a81d9063e0f44046809704ee41621e8c07504a605340ec831f15e23e6c0c78063008218ac314808b0cc21994334873f0e761c2432d86df0d921cbc36982771a1241ac1e8832120b10f4634f85cd07a216e2369c26b03b10f46020862b0c520e4436985a707a11b4e1c880410c5618a436943d1883e106c27283d506e20ccc1e848d58b4e2e5a18fc18f00c60c141358ae304d63e6c020808b063e199c3198d408da72b541ba833309ca41941e8431f9f36010404586670e5a1afc332873b0d92198439f86df0cb618a43158f471a863464369869f063d1b4e315862921060c86128906711ad076603a814d04a607641908095011a025c82c826d11a90c86129814d00ea0764578862b0c520f4c19e83331e8e3e6c0c780630082022c33086650e7e1cec32786c9064209b4696901f0a863384672802707160834029432184a62bc4020906b19c640d468d41d98c5618a41e9833d06660f3c1ea85ed1e8e17d42ad82331f36063c03180410c5a0c54182827d03b2022c04680970db2420c3198afb0a861b4a0ecc5ed0bea156c0c786290c5a199c39686bf03b218cc1908afb15fe169c580909f052e24840eb8ce719d614f42ec8cf083b3199c39686bf0cca1cec3648f9b008233cc6a18d3703b20e2c27783709a5b2bc468e8ce71a1a00a4329469f80820e44315862909de139c1b8841906660f541e8407580ea1a7c138827719ed1a7e129807515e205347cd818f00c618ac314869f04e609a41e9906b19c6342419e8543012a07ec84e8d1a9a5318a42d485ad204605244684af185ca34a234fc07519ee41a40a6862b0c5209b41e783d307aa0ccc19e8fb11a9501d60a682531f36063c03180410c5618a41e783d307aa006c00a8333067a01d4138826b20d233e467a8fb1004e0e2c04a9081011601a433082630e7e196c327807300a6069c0f881ce80eb0534315862907a6006c316869f04d2092c03a8ae3812a025c46ad0a1201e344203ac24d04a617b4314862b029a3d1c2fa855b07a60cf400c83cf1f36063c0318143008218bc31685f701161984333873f0e5a193c35f8c250c662354204900f00ea2bfc1908afb05ae169c580842115e21394571848b090e040c099817d02d6228203ac0630082022c330873f0cb618a431583cf07aa052403a807118ae316c2a18d3491ab18bc314862d07e6177c03c88d502922bfc57d85a71601235631488d4984b01046798d431a3234dc0fd80270716014a34fc14d0c5618a41e98333079e0f5412990691a0e3ec434f808d2101235e010807291ab236446b85a711a91a7e31982531f36018c0c78041011619a4384872f0bda18a4315814d1e8e17d42ad906919be150c61285910b75053625b82531f36063c0318d4d029a33f46968d1f04ee09b48168adb0d3d34b625b814d19fa094c6a68f9b031e018c02083050c6634b41358d0f012a022c3338d418e5a1afc18f4d2d84a612dc6a68633029a33f41828ce905b20c542fc85ed0c5a0ba453e414d84a612dc6a68f9b031e018c020827304e209a468f8ce91a1e18cc04a808b0cce1cb435f814d03b30b64190414d84a63e6c031818f008212dc1348d0f012a022c33187410c7e198439f864f04e233a40fd8d4d04e6347c319814d1a6a14ec0428f231a5a009c1c0837d00a6118c19983a1001e351c0ec847f140641ca69ac08b0cd21c2439785c90b752b6e0498cc28d3f33a4687865383f618f21edd029046d0c2616c8ce884a7018c020862b0c52409c1ed82531e8e09d41e98d3f1a060cf4699802707160c246a7900f18c6023413782791a2a33bc12881ab03f608dc02986530d3d0c260318041012e0fdc137827904f634546778d2503f60634844425387b6409c03180410c523524129826f04f209ec13a8d1519de34946818095035607ec0c68adb1a7e34d41da83089a6b0104314808b1f5a198429d873f0b823c8c32785d51a6640bc6ac4adb8c520ff47d6853b0a8217042ea8d5884a70f6c6a48063008218a46a7809707ea09bc13c827b04ea34546778d251a0607ec0d5818d1f5a14ec2e085c304a60a1a2dfc3f500820ce42df4ad5808216fe1c8837289e3060c66443db80c618ac314818f096e09bc13c827b04ea2b6c2788cf720d6347c6848ce3079e0f6c1e9809520be0ccc80f8d270a7617542e044f195b6102413a827904de12dc0c7902700c618ac31485bf1e8e0f3c80783db07a60ccc6a590a109e217542108ad51a6a34ac1d18d409a6b0e5c1c58d3489e3010431485c10a76407c6738d0d03f613c280fc0410806407c84d50a1812a023462d509b80821b2434983730716339468581ab03f607726a5c4b7031e018c020908119ea190c66f8cf9011a008420181fb214116fe13a827904de010467e8d0f19d202540d581fb09e216fc2ea8d4b20be34e47918d2d004e0e8c029864f0e7e1a6c84bc253046d417e04a84030a82417a278c1ab0c52170429d81dd1f5a1a4c278873b0d7a0c7a56dc27904de12dc0c7902700c60104315862915b6425c7a383cf07a60f54199833d2136)) (q (ReplayFast.packedGroup 6 0x22c33186650e821cec33c869d0daa19cc2bd841d047634e48068c8f0a0a0294231847901ea04746a3441d8af6018c0c680410116199439d867300ea18ac28284630c3e09e4676841d04a634e48068c8e8c3f18ac28284630082350c32f8479014a03d408e8d56883b18ac03a85010a0e141423183d100c60634020808b0cca1cec33986630e821a74330873f0dbe0c1427185ed0c5233b40d5823d0766094c32f826f1aaa17042e1841d1ab2145c2ea861e9ab32ef46484d55808214ec7d681fb0406345a32fcd43201a325a129c18d00c6094a2bdc3d100c60634020808b0cca1cec36486630e821b5434e8679060a01d4315865f04761414280846315fa15ec1b84afd872a0e446a385171a8915ee34e8063001a15ec11e48d78a0e107a11dc305031a018c11d465f91ae197c13c8d4c8cbf0f44031818d0082022c332873b0d92198c3a0869d0cf201d4315906104f21414280846306e20e541c8865e91af2bf41e88063031a010404586650e761a4c46b8ce91a1e07ec672c2d91f51235e1e88063031a010404586650e761b2433187410d3a19e4330873f0d4608cc18a80750c5618a483088d70a0a140413e846306e20ddc1cb83950a7617042e18ce50a2e17546aa4ce599d634440fd828c95fb2bf41378d4c95fb0f44031818d0082022c332873b0d92198c3a0869d0cf201d4315906111ae1414280826f08c6354c1b88517155b0e546ab48d7808218ac1c88afc8cbf354c28b8d568cbb0104315839106e240fc20c43d1831a01d4031862b0c5218b446b83b11e8e0f3c1e983d500360cf41e886cd04e209d41258269049a197c7cc8ce71a1a34ac1fd81fb004e1b6432e82848cbf18a43158f47080a0fdc69b9083184a009c32f80728d9b18ac31483d3067a0ec418a81430c5e190c67c840507ee0e2c6838cff201e31640be826f19720cbc0b488a287a318ac28284630c520f4c19e83331e8e01041e8827104ea09a404586610cca1cfc39d864f0d9230943668d4119cd1b36020837106ee0e2c2a18ce487a318ac31483d306660ec402086430d9a0f4246bc18d00ea13c455688d7080a3fac200906d201a09c48378a7b05c2330c81e82691a1d235e0c6807500c60104315808b0cca1cec364867311ae09c467e8d5919f640346438505014a118c23c80f5023a34026acc27106720f46020862b0a0a14042318371072a0e441e848d7955a01d4699826911ae01d40c680630082022c332873b0ce63564676c0410c56339c8068c850a0a0294231847901ea04746764d598082022c332873b0ce6198439f86a3062a18ac314862d0a0a118c6a0900d08f203e40fd8d591f63092c12682849ab3199439d86930082006c0d181dd1a9714ec1be40f980823fb46898c89023a03e26a0c6650e761a4c330873f0d46193c02086290c5a34340fd8285049a092c00b81a30362076c66b82d705c2410c646810d0205235e031818d0082022c332873b0d261b24330873f0c9e0da46a08ce9010a343c0fd81dd03be003400182d705c20ddc0278c8f08c6235a6a0c0630082022c332873b0d9218ac19c8cdb0a0a14042318371072a0e4469acced0a2e33aa66dc3390082022c332873b0d9218ac66d4d3380c60634020808b0cca1cec364862b19fa337c69a8cfb201a34cc6434d35808218ac19c8cdb8a862bee57d8376955b01d427883150bf217b4314862d1a0e35341388cf319b63fac1da900d05e2325c05282e1199a29e40a48aac99b7341c1388cf3031a018c020862b0116199439d86c919b6350c8068c971a67141405282e108c6280a66dc62b0672336c1ca83911aae354c696c5170a01336e020862b15fb0dc457dc4630a0926261348d0689e309e43158505031a09bc278891d201a11e413a8cdf1a0233d4643811d03f60b847db491d8b721b4e1fe908a89e3063403180410116199439d86c909e216e434fc62b0a0a118c0c68063201a09d466f8253190d16e613a8cfa89e318ac28284630a020104845833906e20e541c8827507a333fc28b8d0084b311e42914253814a0b8450140758c5618a4129807504b23d1c69f86d30b720cd469284f11ab60f442028063008206ac13685430d3e3eb219ac5b900c6063418283348b73023404b9084866b356c2dc86290c563d1c69f84050082022c33086650e7e1cec32d864f0d921a4c48e89891a2a0cd45718d4f201e0c846314ae38c5218b420485cd0bbe2c042d88afc866b010404586650e761b2433187410d3a40441b981f1040e003419a8cdb046e34cc0d7803f049a073a4c4c6290c563d1c2dc8d5b1a7e1014020808b0cc21cfc32786650e761b24349826b123b356c69f8405008233bc0d5854303c20dcc1ba82d705c200142318c9500a2235e08681088da7094c03a8d5b0c5218ac12c8f471a7e10140318d0304e233bc2a188d704e634940c686d291af01d4681809504d23452369c27119de16e4314862b1e8e34fc13490110d3f07ec68a45b98c5218ac7a38d3f07160e446998f211a9d096603a825901263322279ccef1ab617d42f686290c5a34fc2ad831f8a862bda12cc25300ea356c6a4840104b234941398d030afe0c7c1e8c27719dd0c7e12980751ab609cc6818063028618a4316826d1a2a00a40fd89890c7a13cc48e425984a601d46ad840100c601040c6808b0cc61d0433c869d0daa) (ReplayFast.packedGroup 6 0x138c3a8887b114218f428b891b201a3d0a4c1c0a50229246e2d280290bda17dc6738cc11a1a34f4244812b03f60cc47e180ff0f8918f62d2802900c618ac3148ceb1a2234ec6ac81fb1e8e062c6a284010c7a09cc67f48a184da21ee3a885a5079201c431586291a3a1b847a3866e8ea301c4578875110f309ec578475180ea01c431585050a0210741e4850708c6018c024862919c634742df8cbd1e8e403413a87510306347c6458cf70dc20ed405281ab022a19c433a873f0e5a1a1c350819d029208f220ec071083a09e457883fb04ee1b8220ec409079218ac03a85010a0a01c4317841d15e20fec370826d00520964371c4090bbe17d42f6862919ce34342ad81fb0b9a21e2370c3c900ea18ac282846300e2018c02086c19a3a403423c8c8b1a4602940c5811d0cd7022c7f880f4883b01c413783c90c5618a413d8d1d083a3d1c1fa8d1e883b0f2403a862b0a0a01c4031804119c6347468481fb201a11e46458d23031604741d38fa0879301d4315850508c61404038806300820f2420e827915e209dc20285bf197a0e540c1812b01161984332873f0e76193c3648051000a0dc220ec3c911420da4038807500c601042fa85ed0c5a1074578855b080a235c364873b0cca022c0c1814b197632f40148cb70a8607ec48d441d879218ac03a850100e219ac45083c9083a0ff403881430c5e09ec13a8d211a12347c67b900f18ba098c0be8cbd02d2094443d441d879201d4315850100e21074335c39504f616fe69085171a45107645080750c56141423180630082107404586610cca1cfc39d864f0d920dc41998005067226ec0298d0f03f633a220ec071030609ec65e43c9914218ac03a85010a0e1414231807100c601041fb8391079209e457882771a12173420f86e10dc61cec36086c90cd60dd4045814b15c50f261c883f7114218ac03a85010a0e1414231807100c6010457c8af1083a052c04585bf079110762f683690bea156c20e898295f30e441fb804104f609d467b8ce31a1206ac0fd8af906e20ccc19c89bb1a3d2be631486c70d961cfc38486df0d2e107c0ee85c30a761702450c26b1141260629d8980914301c403a8063008209bc57884051142235c364873b0cca022c0c1826d1979235e20283690c56141423185010082235c19983391376021457e8374937718ac79e48d7880a18ac28284630a0201041b88377072a150c69a48a180e209bc57884050c5601d428085070a0a118c0318041072222841e488d70a86022c0c18cb691af010403a862b0a0a118c280850700e20da41378af1072222841e484050bda17d42ad806311ae260e202902313030dd4793841e879310141b4862b0c521984332873f0e761b7c364841906e20dd41ea833307920212450c39100e20da41378af1080a17b42fa855b0c5601d428085070a0a118c031804106720dc436386c90e7e1cec36f8665083e10641d988a111af052c04548a18b8618a43168aff0b5a0f4243cc983130e16c44c5469b9302260c2d489848b7f199439d86c90cc21cfc36f8391008218ac19c85bf06e2150c2318ce109fe173446b441d8a862b8c67043d18c5a408c57c407180ea17e42f686290c5a0c540388093012a023404b8cbb06320c141e8826b0db2330c6608cb7201a09bc1788c81199a0f6e170857f14f10f460388093011a025c629809519760c64182826b07a2403c66243d186d217d42f686290c5a09bc2ad8cc3199a32dc2bf831e863309a465c423b84d233fa039c6790d3a1b5411d40718c5618a431683d104660c1420e83b11e8e01c403983db04d6343432e86d904f20c6403482511f3216d413189ba8cbb0fec13c8f9887b718ac314807507a60cf47a38d2b0a0208cc03181430c5e18b4673865d04de34341ed86d900d209441318cc102fa05a443c43db83f606ac0138041073a014c327873f0d360f6a44fc597046d1976314862b079e3d1c1d881430c5e17d42f6862d1f32156c1fd86d91a7601a4210907d02fa227c69488a080e701c403a841d07a20c1420283f700e609e40a3c62b0c520f4c19e8501060a0c54316826f028e145c1978abf07770e541c58d30828f01046758d111a5e07ec013838b00a6193c39f868f19c901ce315862907a60cf41e78063028618bc3168d371e52420c1c58ccd02fa0eea038c62b00ea107428085070a0a118c31483d3067a0ccc1e783d51e8e0f440c680630082022c33086650e7e1cec32d86df0d9219cc32e8d2b004e01c4676826b1a1a051c36c825100e5051e1ce841880e31074315862900ea0f4c19e8f470a020f3c1ea83330a0a118c1e88063031a010404586610e7e1b7c332873b0d92197469580270cc61d0431f865b0a0e06ac129800f191a051c23d80711a7a0e9c20c465d808219741b88395071634c428b8d2e883b063403a80410c561074282850108c6141c2bd8cd91a72403423c8c8f1a8e029408e80f50ce21cfc34381a11985336603a83d1083a15ec31585010a0e1414182818d009210041da8cd904f23fac30f900d08f24046338873f199a1a4434381a099b318a431683150bf217b418c826f1fd6197c679900d05c20bc453c4319862a0c622bdc62b0a02141c0c6804106d20ff41fb8feb15fa351428b8cc31a8e09bc13c812b1a1e33a40fd805519b2068220ec3d1031a01d403180410c56)))) (q (q (q (ReplayFast.packedGroup 6 0x14c02a8003021a076c16b810895f30da42f685f50ab618ac6848ce11a323454319854317fd2ab613d825904f218ac556818d083a141428084630a0e2be2556c39100c60104556808b0cc2199439f873b0c9e1b243498ae318be0c1467181fb1f52014c02a82d7000a04341b8846301e204246454c5f80e218ac3168ad295c7018c02082590116199439d86c90cc61d0433c86610e7e193c11980711e66055404f800b000202941b88051211e3222556caad072209d410bc0630082022c330873f0d4618a466f81fb042e2b52556c25904ea33d24f9cd1f0afe3002140c07100c60104315862d02aa2bac000800900a60a0411b49898c5618a43168f331a322ba457685a915d5260e68a846b191122863158629180a30042d88bfc913f1734106896e90f734243d88d1884b309ac12c47b18c5618b4182863315d90476231804119f6121423c8c871a02029408e80f48ea318ac314862d1a7e340c6ad8f47060a412c6a4433580e2018c6ad8d03066a352430fc339112d10760c6818f1a490966136825888331ec4045425980e218ac3148259083209bc337837520a1106612c807100c6010431584191a4a32f40c1826f0a0a0dd4231808b1a3a1994806873b191619cc4c1441984b2338c0388063008218ac314818f04de2bc404586630e821a7436a83751a3a3d1c68f826919ee06ac824437595e2338c31585f50bda18a431683690a86156c5fd8ae717fe16a41348bfd19ee0a4c11a89e884b30964038862b0bf217b4314818d06ea1064282850104de141c20e86e11e8e403423c82f120de187c53d82e1154e16d4552461f8092404430f46e18c56140403881430c5e3fac69d900f1e42145c0be8d2b20fa34f41d088b6883b18ac2808071028618b41b484051fd6354c790851704d20eec7c88ad2883318ac314826f1f36356c202840120ba33621bac18d04b2018c020841904de022c332873b0d9219cc1ba88d719da106412c818d00c60104137808b0cca1cec364867306ea235c330873f0d0e193c31585010a0e141423184e30092094c6ac8517083a40346408691034110766608d3d02560674821816502d2335c12f8c5e86eb18ac28284630a0201046a9861f0a2e2ab41ba441980e218ac316826f083233bc679863315da0c147a54419831a018c020825904de022c333872d0e0e01c431586290c5a10641b48f47083a1b841828ae920762bb2370c6e1031a09bc03885f50bda18cc27d84f708c6141c134904e8d8318ac5c1441d831a018c020808b0cc61d0436a869d0cf201c44c48f99060a06ac83083b902a608dc1ea806d02ca09340408c64883301c431585f50bda18b42ad8cd90832150c5738bff060a18cc37044198cc61d0434e807100c618ac314862d13120c140d5889f15d10efe31984fb17fe0db45c1436f8afa2ba212cc3bf04b2338c1b7807100c6010431585050a0209bc231850715e21b0431585f50bda18a41b483910792150c2ad86c717fe2fec39f85a90dbe107a12cc259077f0fdc1fd83f504de3e6212cc36f081218bc31585050a020964315850508c609bc031818d0082022c332873b0d920f2433187410daa1a7433c86610e7e1b7c32785010a0e18a46738d4304a6323423d8d3d074e10641ea83bf079e34e21dfc07100c60efc44b8ae2879301041c8837486df10240388063008218ac314836f07f20f246928ce31a3a063c7a38d1f04de2bc404586610cc6199439f87410e76193c33c86d50ce627cc199800b001a22841d3837b06fa348c231853b08fe3eb4645804d01e90fe6315862907f20fd47fc43c9831a0dbc0388063008209bc04586670e5a1c1c66c83c919de33cc31984f70a1a32da1e4c6290c563d1c031818d0082022c33187410daa01c4316841d19ca1d441828aed10f60f223a8c6670e5a1c1c33187410daa063403880630ea22622672c063031a010404586650e761a4c199800d06fa14ec31ec2d903c1107633187410cf2198439f864f031a01c403180410c7a0c140aa8001083921ee44b887a8c7b18ac03889890c7a1b8266cc62b0c5a34fc6a1863315da0c14571c26919f52b56020808b0cc21cfc327805300063eb24f9c897123709a467b48a18c5218ac7a38d1f00e2018c020862f06660014005833700a6054468d81f702ca335401f825f07de0d8a43dc6331a911d46370863309ee103c1dc82690c851b861348d028c7b18cc5c144fb8c6613ea20ec1ff00a50efe0c6806300820014830805319f607dc6498cd686df01c403180410c5617d42f6862906d20fdc1c8826f0ab60dbc6928ce315e2063c2a1808b17fe2fec33086650b521cfc39d86df0d92107c274837486df0fdc0318041031a022c02083f707220da413786650e761b241ba86630e821b5433c86610e7e1b7c327818d0bda17d42ad80710c5618a41e4836f079e0f4c1ea8333083627cc56a436f881218bc28f839107ee0da4038806306de2b540428543077e33bc65b85a720550f26204862f0a3e01c4315862d1ab633344c4850d20a90dbe0388063008218ac002800b06720dbc0288151198606645f7437586d20dc41ba8333067226ec0428d4c80eb0634038806300160ce40aa8305211501c603880750126025465e826d197501d603a827700ea0f24038862b0c5234747a382790cde1b8203ac41d079218ac03a85010a0a) (ReplayFast.packedGroup 6 0x346c8178d26832f018c020808b0cc61d0434e867901f20964038830502aa054c0048165046e0934128824f032e010404586610e7e1a8c31481fb036d0fe6053822300c6010412c82810116198439f86a300ea03e43148ceb03f606ac0dbcd55036d0f2613a8cf685030a04111807501f2018c020808b0cc21cfc35182750c86337c0fd908d00c6010404586630e821b5412c80710c5217046aa8427001a3ed2111c18d030632f203ac07501f201c403180410116198c3a086790d3a088c671830502aa054c0048165046e0934128824f032f315c0cb8cce8447199439d86930cc21cfc35180410c5207ec1114217860a0cac563407581f201c403180410c560a0413a8cf7031a022c10b8663072e0e2c3a08d0519f219e436a85d51e4201d484582ad87720f542134281814e09d467f40f9814e0964038862b0c52344407c82811a3209dc0148ce1055a02a41398cf50afe07fc4b642ad84ee338468c862b0bea17b4314862d06d2150c2ad8bfb15ce3f54119857f046a343c4f4900f04c50a0607c83150b4a21e207cc0a704b234440388063008234240c682811a32022c33186650cce19a43a0873b0e5a1c2433c869d0daa19cc383872f055a343405480f904e241e467a40f99a1234640c6807119c203e468a836f89f618cc23184f70a0e10ac2e185bb0a760e02156c2591a12063403180410502022c332873b0d92198c3a086d5014e3444038862b055a09c467a8ae310f60e5419a8d2d1a250ab668c88d715f10a0612c8d09031a01c403180410c5618a4316808b0cc61d0433c8281015209d467a8f3306dd0a0612c8d09031a01c4031827519ea3ccc571815502a60e541c5809f014602940b28d131a1631cc6448133007a115407240a780e218ac2fc85ed0c5218b405383f707f60fd41fc8f990cba09ec1568f47201a347c674828109e10ab61fd83f707ea3e64038862b0c5218b468e8d3907a609d4366833d060a34ac1ce8ad285030bc4647811d860a0b8453a40a98c5618a47fd40a788120964038862b014e177c05482e50052227c1e48259014e02a413b82e500521b8c20485df00c6050c020811d0116063c7f2900d1a29047633187410daa3f54314862b1e8e343c03880630afe0ef46008411170102a62048259014e177c1e4807100c60104315862d083e02a413886c1031a022c332873b0ce60a042e685b915d61d44182811d0a090a0605380a904e2018c02080710792102412c85df083e1b040c6808b0cc61d0436a869d0cf2198439f864f028618ac31682808153107c2048259014e177c1e480710c561604156818d031602a420e42ad814e107c20482590bbe0f240388063008218a4316898115e2338c36085cd19ae07ec29d82871f5a09341564981814e018c020808b0cca1cec33986610e7e1a8c20f840904b2177c1e48071130217342dc828d03f633b46774981814e018c020808b0cc21cfc32780710792102412c85df083e16047cc8cf303f6001402983a7073a355c69b833b06f61cd6231847f04a6325a002c0630082022c33187410daa19e4038801f000a000401083b902a21cd463283d502ca093404146c18c5618a45788d1d19ee17347a389f285033e646838f9120c21b04140473580c61b7e02081fb1f491b065758411077116e631585cd0c6630122c0c5f50bda350c2ad8cd6883f102412c80a70bbe0f240388063008218ac3148d091a1a34644c4818d04e2022c67086650e7619cc07c8d150c66107c2c040f98c561414242846308f203e22c0c18d00c6010404586690e121cbc333872d0e0e01c431984f70b761054360441f9806169c60240a784f609e41e4862b014e06340c5841d1a3a02a67ff8c8a814f0f2420480a704b201c403180410c5618a40548d1d19c63d1c13a81fb1a3e33dc04581ab0cc635543a085c10cf21b542e18287049a09441278c5d19aa00dc03f807b07aa05941de823502a502a620483c9014e01c403180410116198c3a086790d3a02a418281550012425a054c259081202a42f083c9014e09d467d82170a9e0e741be833b19f102a6031804108120f24053808b0cc61d0436a869d0cf2198439f864f04b201c431586290c5a1704054830505020554575800b001210446aa83b9141102a61e48409014e18a42e082750b72085c2a783a91a09029e2d2825900e2018c020862b0c5218b46848d0d031a3d1c13a8d0f04f233d47998ce103562ba45768d55011616042e08ae70cc6178430287410aba151433c872102aa1d0c05480a70e690f26204825900e218ac2fa85ed0c520da455685df079209dc172855b19ae22846708543083730645fd43c98812096455685df072201c4020862b079209c44c4841b031a107457885050a02173466b84630a0e260220dcaad079209c403882590812177c4c4839100c60104315862901161984331873f0e821b7c36a841f15e233dc2e6861f0836419c68f441f955a0f2413880630082022c33187410d3a19e4330873f0dbe193c03882590812177c4c48391083e0c14140441f8c56341c2e68c05083e18cc28385011a050f262048259155a177c1b4807100c601042fa85ed0ab60f24045818d15e2335c68443c986d217b42fa855b0812177c1c8862b0cc2199439f873b0c9e1b2434983c908c6141457c8c5f19af17344504c5f88c60104679908703f6)) (q (ReplayFast.packedGroup 6 0x24c65d8001000a024c65e400582a20c1403880050c5a18ac2f6800a800b05440388001012a023404b80a7028e18ac314800518ba2bc48078d1f0afe085c4b6828f052e27ac2ce8c00842f05440538af100e2000404a808d012e051c62e900f1a3e15fc31586290097012c5c0407599c62bc431585f50bda18a42ad8d1d0a862fea002c62b0c5a01c40a883050bf217b4002807512310546000809520120004049831880eb0a5403a41478c5617d42f686290c5a34446908d5304760c145748aed0afe16c46a28ae71e8e09ac2ad40a784de000404a80711a12065c13c8962801700148188918800b0004038862b0c5a012c569400180e209640008005014e0b9413b80290012101453d827320da07ec00541159a1e0ffc68a40a784f6001612c80710c5618b40028217000204547cd80a70c5618a43378af11a4a3d1c20286e0822b09e40a880050002022402080490c56051c11c905319c6349468e81fb0a0a32f4242847908c6322c34880a5022a19c433a873f0e5a193c34a804f1f26009c29d82ac847301c412c822392c6065e1959044828f065c0a88005000201c40a1862f0c560ff420181471a4a347c2808cbd201e3c8428b817d18ba0eec0b488b6828f000420183fd014e096403883050446051c2bd4223846618ac3168d49201e098c63182511361065e0028001014e01c431585f90bda18a43168d2104f20c1467581971a763d1c6a283ff1ab22ef417082f114e9065e0008279014e0ff42018d45028e353a0a8c27904b23424002800100e217e42f681511a1a02a41ff8d15201a0cbc178904482a30004053825907fa100c68781471a29001600080a704b201c431585f90bda18a40028f9b01021014200906d04e203e4370832f1e8e403417890451a3d03e631586291ff102062fc85ed15e2341c138832f00eb0ba482240099ffa3462002c00104ea33dc002864307620ffc2788d02800b1b34369400184b201c407c8001000a0b9413b802900120834005c041009218ac2fa85ed0c5218b448c897112da16c411a857f0b5225ac4da8f470ab5002612c8001000a09dc01482e501f201c40318143008218ac2fa85ed0c5209cc66f81fb12e225b42d885a912d6156c1b4864311863f8c04587b7050d001613d800181f2029c0388063008218ac3148223000209c404586630e8219e434e86d5000a01d4190800915e234747a38d1f0afe225c1de800b001a0f540a8823902ca0934128808118b9002611180630c5618a4316830515d205540a98009014602940b28237049a094412786d9032e41ec3d8857f0ea2403469c432180ea0014053822300c6010407c808b0cc61d0436a86610e7e196c038862b0c520cd46908af10c3e347c807832118b90cd603a80050446018c02080f9000209c404586650e761b2433187410daa1a7433c80710c5618a4316830515d22bb40aa8153001600240518165046e0934128824f032e1ec42d88afb0669065e63e8c6519ba00ec03d4075800a088c031804101f2096400082710116198439f86a300e2341c3158629065608345a38b4b0b520a32002c2790003088c07c807100c60104315862900ea022c33086630cca1cfc3a0873b0c9e1a8c33c869d0daa1a4c0cb8005000234746718af11e8e07ec68f8f93112e14ec19b82ad9e46346a000c071014e088c031862b0c5218b41828ae902aa002411b82510db200046118cf28003088c0318071060a0554000809f0c5a18ac576804103f63ea47c9804f05ae3e8c086810320fd00160cb80a70446018c020808b0cce1cb438386630e821b54330873f0c9e03e4038862b0c5200146908d1d19c633dc7a381fb1a3e0ab47918d1b004e0cdc02983b907420f541c08d23084a118c23c850709ea3492156c08b0cc61d0436a86290c5a14ec7d681a3001a092c1dc824d07aa0a1c2e18426800b065c053822300c6010403a808b0cd21c2439786670e5a1c1c332873b0ce601c40028cf319ce33b4675836f19dd00160cb822300c6010403a808b0cc21cfc35180f904b201c431586290c5a07ec1df82ad0a7600146a08fa31806169c143824d06fa006c125400581f207ec03180410116198439f864f1f32350c0028f2300a634dc1d083810e6a355a1dfc19700ea0964038862b1a0e190c1d88d330ea218cc1978b4a855b022c330873f0d4618a43168fad03463ec20cbc22300c6010403a808b0cca1cec34986630e821a7433c86610e7e193c07c8369032e0ab41828ce315e207ec2a18f92855b17b42fa855b04b201c4031862b0c5218b45748aed02aa054c5738009014605942d8823718fa30941268251007a0a0603d8c64832f17b403a85f506d2156c11180f900e2018c020862b0c5218b40cb8ce319ee2bc40fd854317f63eb45ff81a30b5206de125824d050d065e03880a700ea17b42fa83690ab6088c03180410116199c39687070cca1cec364862b032e33cc46b83bf19dd065e03a822300c6010404586610e7e1a8c07c81fb211a17b42fa83690ab601c43158629032e150c20d88a0832f01c412c80a7032e0da403180410116198c3a086d50cc21cfc327862b184a3c846a683390559065e2f685f506d2156c315862919d6177c6a9854308362ff203ac22301f2096403180410c5201d4140808b0cc21cfc32783f9032e347467181fb035635542e08f230baa) (ReplayFast.packedGroup 6 0x76c27c8cad000612840294051822a01c400088c9014e09c414381d306de08e4143862b0c5a058c05681d306d23fac0208097032e33f46478c7900ca008c088808b0cc21cfc327805115fa14020cbc62b0c5a058c04f81d30002232402080670406022c332873b0ce61414231890f01e9025e143862b0c5a058c056809f03a60da47f58001119201040cb80670116199439d86730406025c2bf908720c631f204bc04118e2025c6814203842e325a0cbc04119fa323c63c8d4900ca0444235866a8257343c67a857f1a31029e08a80710256074c1dc8071022a04ac31585f90bda074c178836f06d23fac2fb80a70a0a14042448517094e243c19a839115fa354c675806719b5029e08a80710256074c1b7862b0c5a058c04f80ad06d23fac02082030116199439d867306b60454038812b03a6080c315862d02c6027c2fc85ed05e20dbc1b48feb014e065c3288259849a1b7a101c5f70bda0da424585f50ab6019c6a68c8f1a920214235879a832f343c7f68c891306019c50140a78256074c1b783691fd6010419b80a704b2343c03281ab010a4262095c3691fd600046598ca9193a0c842a18067000232840fd809500820b6420c411584f2106c0e983b900e2106c0e9836f0c5618b40b180ad04ea027c02081150a0a118c0958cdf190a31bc6748065022203d433a872d0cce065c045412b8c5601c4095841b03a60dbc3168163015a0064101841f03f60df4278441f86fa3432101c62b022a141423180710256106c0e9836f0c5a058c0568275013e010429d820303f612147c9806503561a5c6aa87090cee065c64783bd85c203ea0cbc5f90bda0bc4038800111920ed40cb420380e23fb46448c731a2e04441018fb6822b01c4095841b03a60dbc315862d02c602b413a8019008204546708cdf19ce40e46428c6f19de01941be81111fce153c0458cf10cc208447de411580e204ac20d81d306de18ac3168163015a09d404f8019022a07ec24284f106fa107c64783bd18f113c664683bd18ed107e0d58065008214ec6aa8f9307fe1a5c64a8c7b0e120b840888f2a822b01c46878d0d1fda322408a80671406107c2318382890b31c41de8c86883f33d408a81ab1aa9106e0008ca9000209d41fccc9f0afa2322095c2790256074c1dc807106de18ac3168163015a09d419b8d0f077f33a46478c7903f60ef617081111f6d0ee60c8818719010dbe049809519750cde19c83fd00ce18ac3168163015a027c0e980410116198433186650e7e1d0439d864f0c7e19cc34980f7066e0d6e6428c6f13de418a19bc62b0c5a058c056809f03a601040d5800f004631cc63381fb05c23ea207bc62b0c5a058c05681d319ea31c464380f719bd04ae0008ca904f204aa190c187193104ae19c83fd00e2000465080950c5617e42f68c9d03f60c842828501025632b423d851718fe0bc4655832f05c20e4453f412b8c561414231800100820e541b886c70e7e193c02a812b19310c860008c9d03f609d464f81ab07fa019c04a80410c5200140458fad0cc214ec39f85c10d46423207bc111028901c600088c90c5618a4316826f00e2328c5788163003203dc2bf831987a6347a07bc91b00e309ac000862b0c5218b403880f71e8e0a561e98ca70032058a07bc07104de000446480410c5617e42f6862d052a074c0b182f10032027c056826906321414231823b066e15fc6748d39191e31e40d582e102220c8407b433783a633f46438191055908ee0208c971a0e33cc6a1819105c206ac11d83218cea1cb434a8d4b03c10c66134862b0c5a058c056809f03a600044648041000a0964156864301f233a46478c79035618cc170811114fa03cc11a8675135a1cb41498695157a169c0f042ad8c5618b40b180ad013e074c00088c90082019c200857f19be31c4643811105c203cc33a872d0cce022c0498cb884b30004002862b0c5a058c056809f03a601046838d5b047601947cd86750e5a199c156808a80e309bc00080410c5618a412c850508c601c41d883cf07a60f5400c8333067a3e546528cb30c96009c1c5840506ee1b1c39f86c506b600042c988c880e318ac12c850508c614041b4826f000223242fc85ed0bee0c640e982f1091209a428b84a700e2243c190833507222bf42bf8cfe866b18b43fe8833062e202a190c90f03a600044648041192e341c6798ccd05c23f3a18cc3691fd600040208cb3193a32a414385430672324c1bb8c9b0d9606940fb87090d2e077212cc5ed04de17d41b4855b000201043158629000a09641d883d300320ccc19e8f95194a32cc657864b0716101431983730f6a1b2439d866501160234038900f18a109662f6826f0bea0da42ad8001119217e42fb8feb052a074c178848b04d2029c03283190afe02146a48c8f0c66096218cc62b0c5a058c04f81d30002001464b908719e60b8450182ad8126333214ac269050f0004810425988d62f92053c5ed0bea0da42ad8d03028e029a11dc041192e31f40a88cf28473064464b8c8f042f15fc643415185c23d120a3cd070a86337a053cd0719be321c31982e1156d025e235906280e3024c04b8cc480970dc4005cfc70c9d00160c88195192a074c65740018c5618a40388001012a025c002800b214234448078adb04f60b94014827319ea15fc025896c801709b4002c001012a))) (q (q (ReplayFast.packedGroup 6 0x5fc196816b1129022616d8c8480e7089c02d4071800218a43168c35185a0f6c625400780e2001a028c26f204217e42f6800505e200043158c3719ee33f466f8c871a0e011405282e1080201441b480730a0a118c12980fb0cea1cb434a8cb9011e3164016805b1e5a07c466881a503b501ce3158d0320d218cc55340519a0e17d42f6862919f6156c0a385791569012e1fc8ca8800f17e42f682f1000218ac3168c35185a30ec792811c800b0014137902100a240341b4804b0c5618a40398d1f197a41ac578857f1f96001c462808782d23172039d00d06d240847f4808700e6413407c4073860a403431586290c5a10042bf876f15d212dc0398cc90e82198c045808f000e318a043c305201a0da4315862d199a41c47e58007113605a463240518bda17d42ad804b0c5218b40288d1f19c6347457883750a8615fc04440518bda17d42ad862d060a01446748d391a9a150c1e882991595014618285ed0bea156c317862b0c5218b403885010a0a11ec2918051010e15fc57b88d319ce14f467840878bda17d42ad862d19e6350c6ab8d5d0726150456b4071860a18a431680710afe2bfc31984f280e317b42fa855b0c5e350c6ad84b700e2014428f80871aa5022657b81491f962342043c62b0c5a0c143d88ae50a1a3332038c62b0c5a0c143d88ae719e615046ae4051844e17642bb404b800218ac2fa85ed0c5218b461a8c3b1882312c182857f15d23c94806855b063e30fa002ccfd04de341c2008cdf008a000461b8c9f1fd232e4002808b011e001c62c40298262015a003c02d1f96016c1479024800b341c2008cdf008a18ac332873b0d920014806850519f6118c19c814706ed001668184b720ed000600282770c5618a4316804b01020014000800704e6327a003c0070002328464e81fb0c5218ac0258f47194e0ec40288089010e001446480410bea17b404b82e50052156c3258fdb11ca3e4c7e68649201e0e44655404b800a09cc02581d3000a025c1728051000223247cf857f1fc10146002807104ee0142038c0a700090146038862b0c5218b40408071000e18a43158f47000a00040208c9d194e32840fd805105ca10142a1827320ad01c60028277000a01c4053c26d06dd01c6002827300e2001c002800111920104024862d012e0b94014812b080a100453d85b30b5616d432181fb124208d44da409784f60012038c00504e601c4032806719f901c600088c9000e0014025827304f604ac172902d0082022c330873f0c9e03dc2bf865319d1012e002827304f60a1a003c26d000b000431586290c5a0014651816300320c6400080051192001c011cce304e233dc2bf827915e1001e00080050506001c0c28cbc800f01c40028d0900020a0c651862b0c5a058c0568c7502220dbc0a2864f0e7e19c43308067013e010404580f507fe118c2828d24800b01c40008023000a09c413c8007030e0ee40e98c98800f18a43158f47000218b414a86290c5618b40038081000201043158ca118fe3fa46598095080a022c332873b0d9226ec199833d194a0e2c1b8846308d614146574007800201040e98ca11fd232cc04a840501161984332873f0e76193c36489bb00320ccc19e8ca5004e0e2c84840058c5218ac0118f4700e200040208007010e0224002850513760ee42318333067a074c23d8ca51942329c64e83bb004e07ec0258052800f01c4314862b00463d1c1d880010c5a001c0548ca719ce02540e9816303f602b4278400780e2008c314862b0c5a001c040c16300df00641e9400780a20ec400080411966328464e864b080a02540fd89bb067a32941c58ad50c92001c0ee40518c5218ac7a38001008209d44dd8019067a3e546528ca1194e32747f48c9f004e0e2c04a81fb00a6193c39f86610d1e022c7c983f70a76150465585c10baa32c2011c001119204540378271050e074c11c811500de09c4143862b0c5a058c056809f003201c41b781d30002232402880410092008c7cc8d39191e31e467e811100ca02040458f9b0b6a3524282832f08f204ec41240818082199439d86730101008e08a806f04e20a1c315862d02c602b404f801900e20dbc0e98001119204ac02880410092019c101802301163fac1ff8401076a31f46ad81110a0a11e4197813b1031008e00088c904e2080c02086650e7619cc011857f19f631c4088808181ea118c1bd40238cca1cec33986610e7e193c0208c7d1a86008c088804f01ea08442318d5d0aa60dfa037c051022a01c404b81d3077201c408a8051012e18ac3168163015a0dbc0e9806f077e02a2037c11500e2014404b80011192029c119806f08020ed4040406f8ca20934033862b0c5a058c056809f1f8a05941b781d30082022c33086650e7e1cec32d864f0ce604840a89039190a31bc037811118ae013c12e8c4c82a3019c12c412180823224639815119c1029e315862d02c602b404f801903a60ab411d4097800232cc1438ca11952329c64e80670802025c0c88005201a31fa04bc1fb012a000446480410c5218b404586610cca199c39f873b0e5a193c3498707012e31fc170841903b6169c0d181b6812f07ec04a8001201a32bc3198097015631a40a281211931025e0008041012e410c0278c9b003e009c0d8801d0676329204bc001201a32bc020810d0206041416b846308fe) (ReplayFast.packedGroup 6 0x22604c818d00c618ac02280890802022c330873f0d0e023c0358500811f06340318099008a100404586650e761b24000862b0a0a118c1298c2d201a405c61f4089808a02640c68063000218ac62585010a0a118c03586890d161cec39686730cce022c1fe865f014a0ef2035c507005a401c0d0405189c60634031862f0c5605f428085050a0e118c0288cb7199a407462980450122022c129866519021cec80686c9202e3302028c18d00c602640358c5702d21d5c028406b831a018c022805102d2319420082530116313c3328baf0e760ce42a186c906ed01463158629012d007e002832f000e014407d808f003e00b4088818d00c6026402284010116198439f86a30d0e0224035805900b604340f881a1051a141c2e1842a80d71004022818d00c6353c2e6806b029904562a1857916b904460448d5a81f700043158c4b1e4a311c3198b4a80a30cbc317817d00a2023e0448cc880a318a4028808918c601d60b48579116101463158d5b00a23192004c18d000218bc3158c3919c232ec0048d19008a022468a808f005a1404282846300ea148c08a8111201a32247f6805b014a07c47dc80fa822317b42fb8d0d0912150c80d900b02210456314862d03460694125825d19a50446022863c811f01140c680630c56316c047808b0cca1cec364850508c6094c644900d203103e6002800704f903de00086290c5a312c61b80a98afe0c14566400784ea001a053c02d013715c402d4007800a17e42f6862d000e33f418282e906560c24537408599fa343c3169094800f00140c68063000218ac314862d065e001c61a8cdf19c232dc18280990ed62b3456383b5096e022c67786610a021cfc2838687033e06840b38169021a31bc62b803500b1001e002832f000e0634031862b008a021428085050a0e145c231809b014e0c140d580a901ee00b411180f9198e18a43168acd07662b041f28421197e170455f839f070e332c2a78cc081f30114314862d01322b341d983b5158210842e0805b0a7607c47d640f78a2e000431586290c5a31143208acd158e0ecc1da8ac104a60f946168c3d157e40341c38c3e815300140038045010a0cbc31585050a02141c04d80a7060a145c68982230c5218b456683b315820f942108d0b0b822afc1cf83871a2d029e31585010a2e141c19786290c5a33d465c8d010132088c0538acd07660ed4560869f07ca33ec67c8387157d029e0c680630bf217b40a4819f0d161cb4333808b076a24744d5809da01a0bc204dc463008a0634031862f0c5218b4131817d01360c140d580a7013a02a46298251012226dc11b83b51aa102a60548305013a18bc0be86290c5a02644d78acd112a09440d383b502d600c41298fc9189d02a6000862d212630a2053c3050c5a32ec62d81691129026e0c680630c5618a467a8c59197205a40488097833e22c4454868b076a1d7a042c045000a0cbc0c680630c5218b4042809b060a029c11184b71992026456683b50116199c39686bf012d029e0448d14813701a4204908104450216317862d04c605f404283050136027425b909318c50276315862d158d026e315862d1976316c68a8169096e226a042c62b18b232e4681805182d212dc454401f811233ba003c05119be0c14002801f0c5e18ac316832f000e00b456384b7010a33ba04bc2d92081022625b822280a3001400f862f0c560cbc003802d00a2021628085050a4601d6253805880a301140c6806300a20c140d580750cc61d0433c869d046e0934812887f02ca054c0a780a520e501d60388d11198a353c04c8ff480e30fd4045809d01350146317851f0c5632e46818cff096e14345a04007800a0cbc317862b0bf217b41f7817d00a21404282852308f60bc400340518c5618b4028830500e212dc56340518c5e147c62c8cb91a0633fc1eb850d1639007e0c68063000230d46218c371872011404e83f50116199c39686bf060a0634000862f0c56007c28085052082148c170847b1859001e317862d07de05f403a8305000e02141708ceb196e014462b40858c5a32046488051189d01d667f8cb919be316464383d702d20b8444840718c5a318c6648d4f00a305a41eb8898803f18bc28f80010c5618b47928c47188630c42868ae4800f18ac314862d14f229d41d98a72800b09a42fa85ed0c5218b4002826f204206340c5841d1a3e338c67b8af1191640342bf855b1a3a01d42a1814b15ed00167f485f90bda0014178826f20420144003801f1a3e338c5788c8b0afe0b740528045000230ec1b4862b0c5218b453c8aa5029241ac449850502fe118c07d86750e5a1a547d4806b83e2016a00fc5f90bda0bc431586290c5a0c1400f8ce9191e353402281ab014a0b8453e8a790c6616c46a481e10a0a1a5c23187090cee03ea00fc5f90bda0bc400f82d90111007e182862b0c5218b43b28a7514f20ed425b82030afe0edc0528cf31ab606ac282846304a603ec33a86730e5a1cec32286a10cf6003c11b814f003e01ac12681650501001e028826f0bf217b400282f10bea18a42ad80071a3e338c68e8af11916150c2bf872a800f17b413785f50ab6014481085f9000a0bc43168305000e33a46478d4d010a0b8453b400780a209bc81083050bf217b400282f1000e01c431585ed0c5a17dc28085050912129c02c802f005a)) (q (ReplayFast.packedGroup 6 0x18c0aa823d154619f200fc26d0009003e0008c2d05ba30d2004c0311e99001e0178028800b00042fc85ed0c5a00140a181d3000e0cac175816d00123104647903714de003c1388cfd046a26841318261005a3eaa007c009198600240038d0f200a33a419585f90bda00140e982eb191e40dc68f8a930c5a29bc3b481910086050c0b68099001e33f4328824d1fe616d413a8d4c801f3ea411a836a801300140a185f90bda074c175816d000e0cac00f81f1001232f4684802302860a0c0c2804300ce05b4315862d05ba2a1c53783b51fe6093411a865119ed002600f81f1000a001c0078067028617e42f681d305d605b41959045076a0024138821900d23e540c881430bf217b40e982eb02da0cac04f80ad00e200ac65a806b18d500ae0c8804305b600aa038c19119a631cc035c2db1fbd01a603381d300e2021a004c005000e007c0078009044a3e5a015c62d01323e940458a6f0cca08d439d8c710ce601a200fc005000e003c00f8004801f17e42f681d305d60cac0008c3b187230b404282db00d6241413881f91869002619781d30bf217b4178806703e2050c0639045076a0edc0e98009010e18ac3168163013e02b40448cb7196a31ac17081a50056076c00786470d2d0226315862d02c602b47e281650322074c00480890132022c7d28661049a1cfc32886870336043c636824f18e102260048ce118e6334c7f681a51f7201a2043c1d319023224641818701323e94126824f0ca2321a042c06703e2050c06381d3000217e42f68c3b187230b40218191065e1904035865104e209341788fa5076a4112038c2710c521e1413c820280d7074c0008c390c8230b4618819100d630ac050810f0002074c616804300ce18ac7e2816503361a24345873b0e5a19cc33380f50116118c1ff8505188d01ae0008c37187205d4614826304a215f44ff40698142043c07940518026016a003c26b000d012e00c801106c9001e00281d30bf217b417880070096089c310404b800a074c2fc85ed05e2001c00fc05b005e18bc315862d02c1002602180451909001e0a1816d000231041378c4b0afe09a461b4005800a09c4025800504e200043148007001230ec68f8d0919ee09e4578857f003e016c0178031005a05fc13081a702d6220200fcaf104e233dc6848001187618a410f82190bba349c66a82610b96093c5024009800e0cbc0028271000218a43168009188233f40428305005a2b4456682791a9a16a42d88acf1596026c2ee4009800e0cbc00282710c5a01440358071060a01a402d821904c2002400f8cdd049e26ba03ac1af039d01c60c6832f04e23fa467a8d071972100404c8071005a016c0f8821f0bba34142e587890cb101c665c862f0c5205f403a8c5880d709e400240698c5e18ac314862d005e00b40bf803302d60fc444d889d07662262028c27104f203da003c26b000b001c64e80451952019c0028ca319420794314862d065e32640c3809900d601a48108cb30802022c330873f0d4601447d2828d049a169c12581a31f5901a66518c9d03ca17e42f6806907fa0ed4653809d208901a604c818700ce01c42e1805100d101c604c8187008a022c333872d0d7e198439f86a3051a0a2c0388275193d01c60fe8cb1000230bc0f2862d046a094418e8acf18a2075c0538aca80d700140038ca1193202646518187065e32740228ca900ce17e42f686290c5a32bc7fb808b0cc2199439f873b0d461a4c174900305b20a345378a930832170c0ec853b0b8232ca034c0450c52170413a853b20ad01460008c2f03e607f464d8ab91961001e0038ce3000a34240228d1f00c632f40c1809900a22bc4337808b0cc21cfc34386a300d207e414685c30b9a348421585070b7e04b40d04069997a060c0318d090132338c022866f0116198439f86a315e20cbc68f8001187618ac3148d25096e01a455c806b19aa06947d6828d0b4e2d1a034caf11a1217d42f685dd0aae349c2e588a080a3342465e809903060cbc671804500c607e40478d2500a201a404583fd1a3a01c40d583c880e3348402280870b860222028cd09197a026403886610cca1cfc39d86a30d920144146408f80c618ac314862d07fe12dc7d28ac7168e08d41e440898132060c0008c3b0c561404282900d0a0e16fc2318c8b014a046407a86710e7e1a1c351819d051205940b4824d204a3172043c4090306011431586290b8210ac29d85bf0a0a40340ee846319161a5c05281190e1219dc07a406b800230ec0f881f300b600c466a40698cc21cfc34380990306000461d862b0a02141c0358087033d01461fa862b0c52170c2e985c11a4e14ec2a785051a3a118c80a401f8c5218b405440098c5218b40958f331599001e002832f000e063403180010c5600246208ce91a1e353466180450132007c6a4805100d21404035868b0e5a199c354808b1fb216bc0f8828c80a3343c661809900c618bc315862918c205f40b488b5116214042da850710e1007e0008c41198635340c680630c5618b47cd863301162d2c568866102921cfc45a868702fe401c0cd4009800a0cbc00380f90012007c0288089199a17e42f6808f201a0bc42bc86d6811f333465b85f50bda18a42ad8115198102260c68063000218ac04c808919e630d453d850100d61a2c39686670116010c800900d1909) (ReplayFast.packedGroup 6 0x49408d8e148b77114c31845b98c72088e111874e8b6b185431045b382b205ea2d7c4cf0c6108ee305823b1f0516ae2178f830a221bc438541fd844e017a0eec1fd03b9163e26e845887c30f8419e83ca81e7061c7e840a18322028408980f28b1b10f41a5c34b0c01162e2ca859317550c3e0be830f015a058a2c1cbb10b3e306a1e6c58306960f322c4c5890b161efc06188bc8b1702fc06288428b131fd444480c11481160631686308a3f136428f457d878a0fc22bdc07904c515e625786228ae30b6c745452b8182132a286ceb505ba394a27dce4d05ba3aba27ccde705ba37da27bc4a507fd13d60a68185088d13ce1b1845e89e316ec0aa82ae899710bc2498448833b067437744c98042013a263c4e7097513167358e7702d2381a25fc95312920d5449d41c18bc6179423641a583ee06940e044bd81ae0b5225bc6050c6d129e2538db703fe3a9a253c20f03f208346d34483887a120c1a38600894700fc13e4485807603a223cc0b902c5107e059810a883b0c8c15c80f68837137c03c8180883312c4313440185b638fa1fec42f091e11221b7c42f06dd0fde28983d7832e1d3a1b7c48f03261124188c6e90e95076606982d082ff1354318417189aa1162076c0ad02b5039e076801101cd05b60ec816d02fe0184188875b00c605c40b98197031606143da848d07ae1e940cc8755095e12a41b7879487af0c443ad84ab09621e54060875483b307643ca874f02da0c443ad806300c212341eb87a5096212943aa879b018210bc0b98f6308910f5e188875b0f6a018c03083d702e61e0c060875509520fda1ebc48d06221d6c3da868103361ba40f0871507ae06643aa84a906df1e3c3cd84e9085e3d4c1b7851087af066c38a86810dd21234188875b0f6a144c274879b09521d543c780c107fa11320ecc3110eb61ed4031806102da123425584a3095e1e943cd875509d206647c5817103b21c32188c16d06ce1e7c3da806300ce1e0c18887a5076606343a783d70f2a128c1fbc79b07b319b40c943d78f6a1234033806307661bfc3748431088e0ff43c7436f891a1ed4303846d070a1e3a188c3670f3e1e0c3da806300ce1294255879b0f2a181c2778311031a1d3c336863886cf18ac269863086830d0c1be416d87b202f43c787b500c6019c030836f0f4a0d040b6879509ba133c3ad879f07661c140cd817286830d9c1eb83410f1d0dbe3d4878f06de13540b6879487af1e541fc845886cf0d9c3ca87a907b2115c1b7c6310c520dba1b3c78f02da0d061eb806300ce0d04188436186c200541b343d98f1e0fdc3ca816d00c6019c1ec831107ad0f661fb879506830ff420c86fe82db05b43d2834109ae1bfc3c886e906a610020b6c06300ce01840b683110f3e13443c8840f06a60f6436d84198dd210067a9879b07ff184c311416d80ce0184380816d07fe1e7c2688791081e0d4c1ec43ff8dfe1ba424d8431088e0ff61ab87a887ef0fdc22d83f98be2188a1fbc7a909b6167c3c843f589ce144a1edc42f05f6111a1ebc79f07a718ac31843d18c5218c21e4c2b305a50efe30d82ea877b091418943bb89a20f1408743b589a60ed21dcc2fb09d20ede3868510876b056408e43b389ce12f21bbcf790dfd0dd6150833086e7071c14c4371881214421b7c5930f650dae06281728683018c03384cd09aa0d021adc29f06610d063cf83110f290cee14f832e867309140954337848a03da19ac24506430acc07b430b85520c2a18fc0e105a90c6614d832a862310c425f41f389a204420a5c1750295014e01c807c801707cc0058052861f13640c0402d805a01f2184c0b302b503ce16d80f285df02e4159815a80e700cc03942e7839a073c15a82d082bf056c0af80bb021d08f601e823c805314d401442e189ba18c2156c347068a180214cc2b1059d0a5626c86308517136c318428985a20742143c0e501da02bc16742838156042a140c03b08aa09f611b836484bb0cec1bd42599e7e073a129c33b070508f622a83648477062c0a6423986760d9211bc341067e1802119c3e70c61088e0cb8510843300c402c421785ce17cc17741df83be402c0f94211808a3eb2075c03d01d5080e017805883fb011c32441fb8c5a3d3a029c04100a5013e020804e80ab010402a41f3808e0dca0eec04503b9077e02281de81e7010c07941e18e7a1bd20edc73d0d5d07663a1867e836f1cec35a41a78e7e416a0d1c73f0e51067e36186ba833b1b0c356419b8d861a120cbc7130e210636389870283171c4c37c41858e261bb20bfc7130d0505d6398872282db1cc436e416b8e621b420b2c7310e35051e3a3814682c31d1c38f41458e1205120aac7090e5d054e384868c82a31cb435b414f8e5a1a2a0a6c7390bd5052e39b85ea828f1ccc2f541458e2e14aa09dc6131f1d04ae314858a824318b4188411d8c56131a08cc6290b19045631584c8822318ac265410f8c56131207dc6290b1d03e6314858881ef18b4187401f8762007a000c00118a903d63088f5a818f0d0c1bd40a98002312a053c001188d02960008c44813f0004621409d8002310204dc001187d02660008c3c812f000461c4091800230da047c0011869022e0008c32811300046184087800230b2042c001185101c60008c2e80d7000461d406980023122015c02d00b100a6299801c8047))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9447658e0104aa3a4a128c251049e095c6fe42519be6094474848e191a618c246bc26904de04aa13fc27304fe094404848d58166040a469cbe902f9234619e801c919b0d241e548c98bfe0b423cdc10505d903fe07f879b04ee0efa462ca8709ce2a22461cdb11dae0e2c76c48bd8712373a44dc89b120922de7688e99049e3b32458c2ed115302dc30048a1819a007244fc2b5056e007244ec2bb1139120624084770c01227615e801c91370c5c4894899886613bc7c140cf89ba10e400e80cf08b51e0e06982d48ebf1e0c42984ef109519ee33d875e912f215c2728850912713a4273895a91232b0c18b8a8283b7076c3a544a7894e084c10782011b3522263a388ee90ff185443f4881815e02c4300487f857a0ba243ec2f9104921ee3148f1e8eab139c3aa47438e862a22249c87b0926127c248881690f72c8c58284991029124e4088493160d21e67298d6d07223942438c103091120f65838a7f01e22042419c5f30c4508ae1178219045520ae218842f17a5202e217895a8f3f1e7c167458d887a16341a647fd886210bc59946898b4e1a2231ac6070dce18d23ddc4b10c451ede2d089908f6b0b6c7b947b38c2e1804261c52f09851ec61ae845e8dcf1b9c23745e98bd212ea3d4c2fb01051e962d089948f3f070c0e4801c8f37186c7c4471f887a14bc38f47958b42271a36ec5a10dba2732383c1bf0e0d1e461ac835716d51bf6303843309de1bf431c478f8de611ba1cfc1bd073d0fde1fb86388e0f1c1c4cf4789807601d239ac7350b22165c2c989fa8f0b139c2748bd28f07139c27488488e77139c39d476f8d5e1b323afc75f16da125c41447658eca2ddc249882c8ed7183c23740838e1a1d2404147658922127c425475f892a128441e475b89360ee47a947578c42189c30984b28eab0d4c207849b1eda194a041c60709d2020a3a8c4e90d4119ae1a98f52898f10c426342bf857e03da08fc11f0cd5143e082821683cf079c2ac450b8566038416845098a123bb42878e788a13142c2848e748e8f1d1c17a82f912091d1e3fd82f30f891d063a08a888e870bcc496474185ea206a39fc2230c691cf620b80f28e7713a459946bb88661aea39cc5731e6d1cde2748f8a8e6b1cd42ce859913f11cd660e85a114091cce26a85808e63040c245472f9dfa3c141c58dd88e5b06640b746b789ce1ada395c4dd0b010e960de88e4873f06fc4704393874a0e7c1c98ef28e5313bc5ea47238bfa03da38fc6170c011c6e44085a111991c5e0618448810718d404185108dc3164c37047158b62181431a46dd8b261b72389c5a113351c4626b85808e13184c30046c98d921c72383c1bd11d51c0e15c841d0646185413882e88e0313a431a46ff854e18340a346f98a5216c434446978d2e165c2d08bc68deb0a84195469793ba164c4ef4197832e062c0c28607085e13a434b46ed8c320bb2374c6f105b611ba371c4a90c261892370c59710f91b7e17c87da8dbb165c4e446db9336168452f46d98c2a1b4a36bc31501ed020e20485a50bb500de01b808286970d241a546d38aea1882366c6cd0da51b5615c832302411b4e36985a10b3e2762369c9f90b462ea2368c4cd0c611b362ca85930b2e275a365c03700f91b260c2844c8aab15bc2aa46c7853a1782362ca5f0d87167c51d46c18c22156a35fc4db0b011aee27784b88d071a0c45646b789d22f3a1dbc6a5076d074600a81d08d6b10f400e418d831a1d3c31a46af89be1602356c1850e391aa6059815c8d473c6c7ae83fc8d4318142d686348d3f0a6c19845558c22155234ec5a90b622e4233dc49d0cf51a5e223846d070a144221fc43f0c011a562778bd68d2702ac1764691818a030c3dd468f807e0d92346c3dd0c611a2e0ee813e8d130db42a24687818a0ff2342c3571ea519963328b94896f16b425b468383322072340cbb9092a2dc233fc593165919f624d848f160d19ee24d848f10550f4e26883d28cf316442c98c0a8cd319a452f859114c119a62cc859314d10c3e26c830e8c87181432143f3881219a21d5c39707e5084610883aa8afb13442be41a5804a0692006c4df001919d603186290c56019c6548f47194e019464f8271193a09d465985f50bda19d2001c54300050c2e0318065061519d62a1855b02d9132e06184ca8ce715cc7af46718aba18820d7c1af03dd19be2fe855883bb042414181408007000c0ee458b8b1619bc2cd8599175119be2c58c1d0b3e2eca2c5c5910b1519ae2df8d7302263592093c4d508b5047e2df811f024e357a334c3910c91199e33288d5172519962d685a9171d198e062836e8a9f0d641ab89388a6306c40e744c38a6200720b1c54f06f902ee05d84c302c519860948093009d197e29983c301f1197626f81808cb7136c22f4659870a3762329c431088d13f625a84fc8c97146431846498c920e741d18f068c933bcc1d48ef88c8f35fc6c183851b0119161c28d7087e70e3c1f946438b5a151231fc5ff0be6122a31ec393073e370a1d5c63d1dea0eac77c463d87420e8c785421187160e5c1ca8f00835706ac10846379ba60e1c6e5461f803e02720e0c1c10a890fce1c48dc4804300847ee400d80f20fca005c2c90a71000e0068003001517de6b685eb822e35fa2f1c6130c41174e08f8d668b9b045c6af45cb9ace044c6b045bf8252) (ReplayFast.packedGroup 6 0x135c5d8470789b61ec212bcfcd04ad1b6e3148294826304c47dd46c580c227ba35fc2bd1161147e161870689e32dd45c184e916fd0abe01d8f7c8087010c0c882ae898302b40bb84c0832b065431984f0874f0e9c5718395071a0e1c6e243a78a3e0e9c1d083991b990e9e77983a71b85147e5398ef4894313a42dc41e583ca28aa19dc56b0c1e0db429381d70a91079633481e514bd0a7e0a484c683cb079439f84a1149907960f2833b11fa1b4c2ba8613053e29320f2cf6114ca079428f8a5b1eee293451a860b14d60db4274859f14761afc52186c386ae281219dc1e50fee0bdc508832306750a7e28f8a5b14d613a414f871283cb3d8453281e50c0a29aa0f2ca650d8628d450b851f14b6079452183570db61fdc7bb8a4d06da28142748a6a83cb1b140f2828a8db7147c52d86c5111606640f288eb1eca294a250c4a114690a7e28f8a5b053e16d43048a108d8b1b6c55686c48943147c52d84a117f51cfe28f8a5b092a28d214fc921053e1694204873e86770cec3894bfb9eee1fda5f8c1d50a912fbe26a84ab1efe02de05b828308b52fa67df832c8a3f147c3344aff9eae11c228fc51f0d8905560aa85b68a3f2bfc21084d70a3e18c40f2c88b0c5a18ac7e281e5142e052452945598c32156257fc4f71ec2293457f84ab148610bc51a848d09c629947c186f305f61a1452f4aff95fe297a5dbc56703ae3afa57fc59f1476135c210852294e72bfc781440584ee09c407b416f818a05ba020c36106ca00e479c402180c20104046802083bf10142a181de8a8f14a42d885468afb0f14539844301ca00f401a857c96df149c35089910c851d9608c827501f119ee33d876516de210424c8bb689131224055887097af0aa41654bd390660b3a5b9c4ab0c4d12ee27784ba93cb0aac82349a39346237c36c89e48f233ddc40a46b99eea07322f4c79116e60d545ce454f853a17720e0c60b0de205840e043078e921ae435285e9060d12fe2a784bf1295250640882f714fd12fe25f854f06a625022a7c54f097d2f462b985b484fb00e413e4bcf862e2c5235ac0b10d692f1e056815c80fb00d403e4bbd856e041a5d9c2ad06fd0f8608c83e104c92ec62f68630975f006c12582750cbd2ea609b82029747005c00881ce80bb00c402e4b9f848a09921e4c0dd07911e963d28a50853f0a7c2f04b91913e0b4a32dc35f0cb50efe15882cf077e072c080801c8793072c1e44b8f89aa148a51fca3f0182030c4464a3f917e02fc52248bb910e22ec05f8a3e910f0304061888697032e8c2cf8bf696e313945f54b6d97a213a45f74b4797e21e146024b1d963a38cc08d8d86963b04a408b8d7495ff2b8c1ce8dce825f0874195412d825a04ba4d2c5a113492bf6122811895f70f1408c4af98396038c1694af78ff6209418b8808898313040ae415382a6195a194c27706512bb61a380f895d70d0407c4ae9884e135c21545d78bae10aa573c48d0c4d22a605a88a895cb0ab41bd41ab80ca06aa571cae31b8e0e4477d4ae3870a0e2c6eb4adb859e3e0456ac03b01c92b4e3f38ad18b4620e23efc59f0fbd174e5458317159104be0978d85023638c2097c12f0ba52b3644e83be929304a408d8e2c8b9b173474782131b191736104820b1b4d13ee4a484fa897317343e2437788620ddc25c45cd925a066443a40b98172056a2e5c5a113790c4618886528b7f16fc2e685ca8f5310bc3d4844695970e441c28dca958f0e6c7814ac1896212a427f46498aba0e5c3244abd8c2a189255bc5411ba919be2f9866e8ab307a42ac85fd05d12ad60e3878283e70064220815b03e52ab603c829f1f9a0caa553c07d04c92a967a08f6f007629da551c55b018e03e253ec5a113c929ee2cc8aae941f3f4c09c47d58b421f521f2c599141d0f7e1ef842680a70f9402948978b32166c5cf475f8ebe225c4304a798a5a04aa53bc2450492073a53ac4db07a129ce07681f2919b0ad4167468988762332142c4d1021d08d62b28688840f272c5ae82351595013e0278207050916be31585ae8dcf181c373863894d310bc303819309d2123c3734a09807a1162502cf51085e3d6222fc4dd08bd280e5b08acb062e2a32001c4050005083e501820f041608047444a03940607d41028ea694073a5c0fc8e8e93ff136c23046a78aea189a186c0190215013e012804e825b045c094812d1ae5057e186815e850b1a9c142404f840e013a4fccfc500e1274e2ce859913a502de05b810a93bf00444ef49f385560c1a2e6c1230b7e17324f7c06500c637aa4efc01906c5277616c8e3692c70b744b149d985e628924e6c0b302090e0e1a18382938f00ac11449b5878a07ca4d8c0ab020d26be06d82d4935b139428949ab913e007406482d081ff0ac407f499b8be60b3a2a2c3250655052e0a58544932305d43a64989878e043a123c937145e0bcc549423f848e08fc3b749838c1613d24c0c2fb0d9d25c6296833892db052460a496b885e11b24b1c2db1d55256e1c58efe92930b6c16c8e40927303142264921853e1772391c339048a1c8a48dc6131235247630a87ba923712943124919838e0b3a25dc1490975243e15b82d091d710c406084491ec63e1a45ec4e71ee512161088dc7117a377a21fc10105d909fe0c0817d015a1212074c03d01d1095e04b827f0109095630b843e84a3)) (q (ReplayFast.packedGroup 6 0x15445724a65841a08240ff8e8889e3364c6ca83851b2106060c084f114ca2e22611c5f90c6130762cf88668d3b164460e46679b5a0e146d743f38cce1a721cdc39b07e5305e08b82dd1af52dc608d8b4710f117ae2f58878968f0e741c58e56807f00f401f82d48c6f084431b409f813e02641c2809a91a7086402c80e305a91e7e469879e8f0b1e145a3416182c21b9234ec69d17312d1e5ec8c1709de2d1a3c2c78516e22d1a60ec59312f92fde16782d100763cd25cbc69f0e690f76211838107ba0d3211ec03d047a00640724835906a0b52332c665172d1c4e3898620919f233c0a48bf698330c5c25b4bc78b322d8a127cfd300e6099a027c24f009d22ce2cc8b2e8ffb1ff44594b91838a2e425d1cbc7062525ee4bd8599130d296e44f82ce8fff200c2cf87fe947f296c51f8844973710545d24adb853a271e130826704e2271a341c683169926a61bf834508b1234e2ff8ba291570acc4d447f78c0e1fda012c025115518be31788d28e0f10dc3834a9b85622b6a027c095009d08d63058234906b00f4143435586ae0d5454d883501e22e6a30bcee91b820e2c77143798c2e17f41bc889e80ef071c04688c9050e01dc606c28f04cd232614788c8980b0d5c54d437986f2156a5d1c2b507d6196c44f48b391662c8a56ac89f15a92e0e21b879e96db0da44b54ad59356005c3cf49a997063dba4d3c1c909791c6e35b8728847f08fc190469596da139c34a432985420ca411744078e3607240e1840690e317fc15b88708e370b3c16a80dd113d101e44f88a105a1065620381948dc31b844d3859313511b862cb85a115651b2e16782d117462b52324c6e10e350eae3658260873719241d58dc3073637325fccbf909ca2f82601c89f07d60b42600c5f905292fb61a98baa971f09bc1174881910203923dfc5fd08d11b2e365826280db1efc41c806d0fcd21ae2c9886a8daf108479d4245848a1b5a0e7c01b002a073a394c72917d92dde09e8977027d12b62568b8e953310d4267888b015a044247bc39f11ed116e31584350c010fbe504801c87b70f6c3a443eb81c62a62065c4db07d6116c22c835d01950fae26d84370872032c1af846084fb0fac13e83ee9413282422d4a9981a200723d9c4ef08660ba4176831501de1b9a35fc6bf0f350b2e21780c5059611221e4c43d0f65055e05680e480530acc1e483bd02ae00a2183c317117a139c0a483068da318ac3684a979532164c54b418189e2139c2778b76807300e403c818097fb18a478e4989976226225e7ca7f179e2afa178c45305a10b8615c82e101ee04842d782710d520bc22a5c2ad0a952fee17c88108fbb16843ee418189ba060246ec8dd11e100e626e845b08c210dc1b18039030123760df88dc97af167c413433993f62c32014c02906712ec62c9859917292e2e2cf8b0295f708346cf47178862030c1658716931f16844c749d393a627562cc85a113a9274e4e98b8c93f716645894989971a16445c545b38b662dac2cc8b688b67166c2cf8b8c808301047aa43b589a605642d983b501ba27ea0afc4d1078a2bec0af81148887110c4c4801c975b00a43004b8381921e7a5bfc35d0d61228606e88a096fb02ac08248a99152041211ac529046927766bb81291c6915c62b889dd1c712dd608d81171b112dbe2ff8126919301e4133445f81c2232422f494983f2363a2fbc9490bed2b8e16d82d91c85267e4cf8eb08d93149c3648538959f10bc27a496392c6392416c8e3c93f717fc22182490625256e4fd85a317550fce1f98ddb12b63c1a39fcf690be615e22b5c27502310fce1f9873f1ba507de293856b03ed1a2634480c6806300c47d54ac787122b1a566cf011e160e147894acb927203141654a95862e2b3a45ac2b105d522ce2198b248887110c220801c915f09c413141db83b60b8a455c2090cc1229e30a8f7b123a22ac7bb88a7155a22944518a95115e3d84459841515961d6c45a4a958c2a3ddc4538aad114a188c451860b06da2b3445986d910ea22b42b58a9506ae149c37581f782ca05ac0ba8539075e07dc2a44acd923a22ac7bb88a7155a2294451836d082a15941d68acb86ae22b2556c6150af12a5645284a911461a144534a73848a098a046c1c705a9000e046800294d72a54555836d1541290e29381bd14851ca63948c0c94cb139c2728b7c8ae30b742b8499f85ba393a28fc51f120206ec0de899e94bf3dbc7c0832685cf00c41734a5b947e1f0406287f894a701940308df893033e5400c89ba8aaf17cc2fe8556875b12447a989810759293638585109487158c29c4a3b892a10cc272823a946b1814273863893e70bcc54148e38332127447548bb8b3616645d6489d829210c447189f2912b227445d4239807e08e241fc895107e22d245dc61b1f5e2b3241fc317111d132604684c88fe322ec41f80c50fe128ae2cc8a3c929b252c2cc894c942f28442cc88fc942324d451682f9104527be21085e090df27bc433859310dd27be2cc859110c9248641c85991075161e2c38600833b11340ce8bd68597067416548fd944e207417c892e8ba7174c5ad48b18bfa17cc13882750aad222e0ad81108fef10cc277846c81b30c5c7b940cb8196036400e45478c0a151a3d8c55f16dd065e24881968a9f15d42a747018c0e1c0239fc38f159507ce1e081f28e27) (ReplayFast.packedGroup 6 0xa1e1138266815f22ec6104085806e0214057826589621a9a057c0370d6e02bc39a423191222cc2042cbe9010a08c413282870da617b431884d106ba174c32486e10d2e0fac2cb89e713fa27c44d984e711390fae5798c1f18120c1c5fa435d8c921b842c985a1136e27d44f58307140d0d660c083f31de10a1e118873483cf14bc7a381e684cb08c4366422d84d608b2118c03704ca02be11882d5059e035c2fe80ae84cb00dc1328287038607244d543418da61ada132c08504ca1ada143c2d5059e032406b82b50039099629983eb09c20f4211ec1f3135508c60e481c3186a1d9429989aa815f30d43b240858e7e00da03dc5a115a101de419855f1d0a045c730403796e201dc01b82b31e823dbc0e48733185901b615989190d6d00de01b806d038e2f4a036c03700ee1a9c31185ed00d900de0428037011a071c1438015106a24642fc823117d201dc27b867313620dfc03d80ae834b24840b1c59b183903962e985990b3e2a7c5da831715b900de03b803705a217cc36985f900db3c7435b4037810a08f403b803700da038e2ba86d680db01dc01b84d707a21cd201bc0770ce613dc4d88be9010a0c9c35b86d30aea17cc16781c9006e039400c837f00da2f3c1788ab680db0c9c13284390c2e0bc428c83d101c6218c036884d06da380a071c56110d502be19381a4810b01dc04280af16de0b42057c08500ee13545f4832701a2038c0b18459015e0d8c19e80050c6108667758dbf07223b9a0b1c5ff170502be1ae879e810b12ac03b407b8c9610e203bc07b010a08c405780770b15021603d89190be6188c03d808d08a6308c48c407b815e01ec353873480f701ec05780b10e6901ee10c81630d4e02bc32281c30392300c03d87070d9901ee32281c900f6114c5f482030c620c9c03589f9011202140b4883e84cb2bdc22189dc84330acc7b780d10b5e122a0b1c735015f02bc48c81c7011a17f41598b71046208641438835002a00d41328be9064e3eec0b1867308560d040d2cbcf05e206921a0c3ed068210e20b1c42306b210e4244857302c62baa244c27104590d662118327179e0bc44138829168e20bc1ac8ede85e30bc409481171ad50bc6715811b1af908c60e38ada843302bc48c82b30bfe0ad404680e318061ee40e385f316e22fa419382b70bfa0864178810709fe04b43128af70ebe271c11885d7043a142427d880085e312241a18764843302bc323808c815f0bc42f580ae816312cc30986d2815f02bc0e487eb0fc60b4417880e5016202b44da8bf7038615ac5f4821903f61ce40e480e5016200645f4832706fa1fb433d82030af91fb6309848884330394056801909660f240fd837d0856086421c89d28fc70acc44f8baf0fc51fae17886b70bd715d43ab4443940615842e94439864e21e42f58af686ab100453f42f18c520d54318857505e10fae2de80f886ab02bc0e181c9180610e41aa83eb056600642dd84cf0a06110a2ddc01909150fae5b885bb07d51ee600c84cf078e222a2ddc019020e14cc31482cd0fd618043dc861109fe2c74096855f0c3a27722bec12d15ee08c21aac0af038607241aa448b82ba07ea1aacc0306aa0fae38386b686ab300c29984390c520b3438440af859e17cc36980ae845336fc1c58ee6815f08a441a82d5050e00bc5f48f41064e02bc4d884b30cf604b457b8ee11cee392c34182310afa108c1aa8b471dd508c627f875f1ddd02be11482d5050e00bc00a8f41059e17f42f985ff015e08c42be86b68463040c280848b11ae08c41be4229859e17f41f582970b7a234c095827104510fae16782d51e820ad41f587eb0b761ee65f687b88b7704ec46982d50c5226c42dd812c8fd70f1c54c47e38bfa30c22afc55f0f0904661e181188e53140c08e46b78d6e16742cd859913ad1ade4ad859f0b42276a2afc7290d2a157c35b8bf88d2b1a545ff84e517c91ca63ec855f0e511f6634a8c108faf2fb43f547b98fae1ee43ec87e50fc60c1c3f64bed8b3a16844334b718432016401782d4864b0c94196497b86b615da34ec599100518f65f68bc88bd72dc42f542318462154c11446378d3a25ea243c48b0266121a0bbc76f024205dc1e8448590ce0d5c4224211890a084431e863690f3310c43c838b073a3b92621cedf1b720e4476e43c98c5214b412ac25507920072620c39d07223b5261fc6210bda0a5261ecc01059d30ee1ab875a9873137426f8360986f0a2c1b14b479062209c209882c90f336ec1c28dbc90673a1c08b8e628ccb20cc16842f18c420bc4313464788a60f422a0c879168e1502322c2cf05aa17e42dd45eb8c8e17ac08b85418c8a35ba0efc4ff074e06047848ddd1e2e3b140ff81de8a7b27742a0853c87e70fcc33242f18be60bc261ac3c315a915ae1b08365067a197c299856a8a7f36841c38d9e8a7b14fc6d0853d1b5115064ee8129023638bc2a08e288baf108c2eb865e9867192c31344e1878e13820d2c82f0b3220c20a9c153034919666e486591ba130166028a9c986304641e1889e97af00f41b24ab797ae20ba29fc53f156d15462a88380985f3dfc3454c25984a07e40ff8db2984b36941068ea496eb30946d2440188020b7416c8e4a8803100475649dd96ea2772616c0e5015a07ea615cf1d06c130a600c801501c9309675b838b1d792e264bb82d48aa3))) (q (q (ReplayFast.packedGroup 6 0x149c51d43998b3216844ce4041878a01021c9cf6f04a20acc5d1438d8b2a21921b9c5991641072613981c883cf16640f3435d869229842cd8a3886b30aa41654355886e2dfa170c62d05c10d3630384a08693167c51543478b3e16645da434587962bf21a1c4dd07a101ee569807b0fbd0d062268653110e1fc43de40b9886a133c05c845a867b045c0444333883a1b5413886a9042d02e605c8728863f02145e7836d14050ad6266811c852f125c39b42938c522eb2121c24307c109660018258850b14b4551425180062a9206bc0c901ae0072120cb91003908be0f3859b174908a62cd8599163d089e14982730756098c1f385de844310c440540d1800607bc0d788cc811b02344be859b129502362cf894c80ff0db45db400381a2088420380030c5a0acc03f400381a2184c110822700061b4c1b9808d0e6908860688f770442000c114813b01a108b62558f7e845716640efc5a113c10346068800305623e147c08299019a0902068c00304a203442da81df04550346001825101a208b411740d18c2a0ac406880db0f360a6410d85b4845b000c7bf84ab123a08b2117c615096608bc0ef8abc84a33e04001424b9186310433342418c2a188410d879a847f10445cd42318db21ada117c00305622fdc176422d84520a62115c61505620bb40998f7e845318541588bf720660bb2113c0030db2000c1b986b684430a6400141fb8bf614cc27941e79816167c5d341df84360a620e4c5bd0255071e2cc85a11401070e0e185990b4226e20e1c9b30b3a2bd20c0c5a50cbd01de03b87d682ef05dc2ce85a116b105de4e78599139105662cf85a1137d04961e28764824723540fd40f988aa03e208cc4af0d4d04460888d630252386a088c125024635f207ccc2917ad038e2d0859913ed03860708123022e385a070ce1b022638aa01bc0e1006e08a2070cedd1b720e54770407797da16643f3406d89560fe40b8403787420e1c6dd402b8b3216844414003800600ac0718003006e13641e8806d038e1b32036c037187a000a015c02b00da246439a406d8006300401b402b80061b6c01b4003806e00ac31682b30a163d047b784071232076405e876f1f7614cc0368111000603e41d88343069614043018077080a03842ba86a702ee17742ed848d062a088420481190ebe05642dc8851108e1a8c42b415990820ddc42941198a7a090458e407786861552001c0370056101c15989190ede01b40ec8f6f0a16000c07081c30392101408c811109fe197c7dd81810cf601da088c15909a611041e3811083931ce40e1c0e1005600dc15981d90a1612ca0c0c4ff0ebe13ec3ff411984da08aa070c02b056618b401b840700ff24643b785330231000e0158037056624643b7840700da197c2998f6f03b23eec1998f410392070c285862d03e2089410d80e106c2108c08c84b30cf601fc1c08503076a13fc1d381df030213e47848ec51e2e000c6ee4119887a1c22070c73904aa12ca036c27b006e08fc015c037080e00dc03680370056038432f8735038e2322087c5f303b1038601b802b01c2043c576858a81cb17c42f7834c81c3162c015853301f2108c0708037067a039435b8ab516e103961cd85b281c3108c19e8be9064e038407288790b65038601b82250f062dc2015c037080e09e401586a70da615d42f982d117522e3a015c02b006e03841a38765021f0d0c20340e18ce61702046c4070a662ebc08c402b97d20c9c0468005006e3c7c015408d805600dc0468f1f0bda1b4a046c037080e0f0c1e085c10ae618440f3402b806e00ac036c6a70da617cc0ec82d101c202c2015c02b006e1adc48c81c700da0c7c1b0406d8bfe17f41a68406805700ac01b8ab503b217cc1a0402b8056071c13789c6805700dc203833d08be006c5f48327021e01b408484b304f219ec0158354810b021459f406d879a00dc203806d067a0234314862b079d01b601b84070be601b443881090036043c19e845f17d20c9c33d802b179e20f4725402b884a00aa087c585049500ae5f483a7045a00ac113821f044a100412889a080db01b401b8407067a117c05886730b820f1c280406d806e101c19e845f00da12ca042ca85062e2b12036c5f3006e101c1a480190e6100de042806d0e22043c042803711560acc316822f0906140a117c085006e22ac0878345046201b41428037010a22ac15985ba821f01b408784d70b020212087c23100da021401b88ab045e0064159848b09a21104281810e84831a543ec422f810a00dc4d388ab0c2608ba11ec5cb161908c60368085006e22ac00c82b30782122a117cf6f00361ad4159862d090e07ec2608630845b08c41c9822d1dfe0e3477c406d810a00dc7b782b300da1a9c2ba8137080a0a5c1174231959a2b1c77d838f1de908b61cc83871e0d0236309858c80db01b4042c085038e2f4c04289190be61b4c120822d0b8200dc4d3835d15aa023415a81c707d608f44d782a50bf22fa4193848d095204dc560863104620d64152848d046217f42ff832707020f741f48aba87bb0f7443c422d806e02140468919038e15cc39c88b1026e08b41304241806e269c042835d15aa24642fe8241023108c62e98231179e280c29385990f0a2cf4415823a86bb021448c85f30da60d742c543eb89622f4a1aec037134e02140e38241154d) (ReplayFast.packedGroup 6 0xb160af80c30c2a035431184b3033a1fbc13ec6150c4215bc311848d05f220443c8881f06ae290c38e8185089a194c34883671031067601588ef0c2a18842b7855d0c4612340158923124e0dc41ab859f12622494293860507a608ac495415f80ba0d6c061c02b142e03540158f7f091a1c0c061815f0b320d0a0afc02b1efe123438180c302be1c0c2cc8a450ff228642c981e506920f4c43d8a5511c622320afc2f9037a16644228831101e0d5c0ce886f147e21ec0d240c3857a030c2cc88fe8187057c2cc8957077e247c0618593089a261c04686ef10f60f4c0cd887712de06640a4816e81ab03547c082b10c2a04ec0e140d580ba1854162813b0c4215bc13e862d057211a44e683bd01a909f6170802b06b60dc40ef86150c4215bc2ae8623091a04ec13e8a210b5e181c11881c71446149c1b6889914761bdc152817517e21eca13ec02b03be185417c8811102e207c404859f0b26149c1548813104228ec40c812504fa1efa170c02b06b60dc40ef86150c4215bc311848d02760e641d282e10e5616bc18a84b9073d0e96015835b03be23bc015813b0c2a18842b789290b5e24c44918913075624aa1cfc89307ed0e66302860712c10dc649b82e590fa28ba162c02b05ca0b121a1c85f05f22972172c2e505f219a453a834885cb069453a886e858f01e447042c5811a29d431b4231903e0be45144207874a26620ddc1f70dd5017619281bb00ba05dc7b08f770f2a172c2d089c1139627441af89c283f7249c1ab892283772ab402e41b591ee0e7c0dd899481bb0ac414c8f8101ba033403a879a80bb0c940fd823100560b1430a8623096616d42b782b10d960ac430a82991f02073c02e80dd114214c403a81b505d20bb423f84810c5a18a413d8091011e026c1728543040d0b1619286dd14ea056215ec59912f106fe01581be84630c940bb41fb864a07ec2d086df131907ee01583b483bf24b451282f91035071e5fd8a1a8387070c13b86930f35070e5be82ea837f16642d088e882fb07940df88e682bf16643e8415b9d2a08346cc4115822a29944a48d8c822b08140fa82091b35037e2da857700571b6406f869f0056038e39a8bfd046100ae36c802b0d3e037a015c7350db2037c015887b0d3e08c2015c0df0d3e00aa05cc2bd087d00ae015823100ef13441e8402b8172071c06f869f0e063dfc246807701c600ac0cc85990b4201dc01581c303be23ac4f64105878a13441dd81150be217ec2ff89cd02be0baa076c4b31efd03564548537020902e605c80df0db22e5a05cc0df0e0629d41a186290c2a04ec2da855d0db219cc05c817d00061b6406a84ff0b32167c2c181e7068e0d245c08b6b058e2e8206ac5990f0902e626780b901aa03b40ad801103f504be2da812f10fe143a122c62b03d209144e687290c2a17ec2ff86be81bf1b6406f824884fb273406a424583d21bb410b827b0aad037e36c80df09ee1854001824517a204ec459859916a22c4c5af852716ce18142b08357093e167c5168629001608ac590870d169210ec1e2812509a20eec2fe84e306e209f2122c6d9038e1664411422b88620b1206fc6150db2071c00180df0732188c3108bd1091a157411582450b32149c5b3860507b6293c2178a3706da0d5c3028527088a18a42cf8a3d09ae13d450283ad054a13bc2048a55078a09f21edc0c316262cf41ab842f029a112a115c22b0b32149c2228831090a21cc3fc884f0c0a10bc2cf883b09ae13d41548581101d0e6606f86d917a20e62162c4f50ca60b1437581650a710e66122859916ce2d445898b3d06bf0d5c1f840df8c2a1b6406f8623095622ca06fcbd10db218a445980df13f61b641af83738b322d421afc0030db209142b0852709fe0d7c2cc878516922cf41638a2c86bf16645b342c78c2a0db424a8a3b054a0b145d987b31d3e086c78742458b322d7a115c59910d9037e36c80df0b3e0dca06fc43507e5033e1aa80cf06be037c23041c7923a1b647bb82450d3e2ab40018673045616d42ae80e30b32071c4ea835707d60fc453e425d87b61c02122c6d90b32091412e8357162509765568b2e848b3ddc2cc83e917a2000c1228b8717b2303c52e842f0c163d4c29385610299091600183e917a20e6412e83dd091a2d7c2938561173228dc5bd83ed17620a9415482c715b209141b7425d80060fa45e8825d16bd0fb6217898284bb149c1f5860507da28dc5bd842f091e09721f6c3f107da293a1f9c50307750fc624d860506da13a450243ed8936002c37983e116790fae2938b9914da2fac217860b029a3d4a1cccf770b32000c0f882d70b42038c1cc89d5038e268c24d85270ac210bc305825d9ea20536375818502ca0532063c0c704ba0fc21f4caad1165053629c82c502990f9e207875a87c3126c21784e91f050f762ae8abc81ab133c06a43ab85520eaa06ac4350e5100e606a84af00710f1e0b38c148787164c3e743c18b421f6a005c71905f6111c22685e500150efe4a2835712ad0c662fc8f1e83db0ac45fb81ed0dd90a4614885448577186c15882cf038a3e046148bf71f5e0efa124c593178d078e00b82bb03c61e6a0bec5270b32160a074c07909be106c074817c82570a6c095831881d302b4074412b84e615ea00ec65f0256092400e41d180360742160c2c102410ed62d088da8757)) (q (ReplayFast.packedGroup 6 0x126c0794165821a18540058b591ec2188c7bb848d166e057e5138b5b0efa1dfc5aa8b2901e713a40cb83e10b561d3c37981e1082e102c0c982fb0e1e0ff428980c501e5056e274814c82ab0c942e18176829b14441eb86a08293126c3404105955a037a080c0110032040444a40df864a05dc00586d911f903761258205041a13c206ac15b041208146da40c39f4e2df40bd404394ae25cc17c885880830c8c199402b83e6041428b80408017010c36886150086188431184f7123a00ac005856f01ba035406f814901860d6c0e340c3829a12341ab84470dd61b940b286f106b6030c172815514422264118415585f2290c40f4149923a13dc01586150c4618842b780dd0aba12340a6814902be0d5c0aa8a3082bf111c37581650b421e9452189e8829305244c7815585f21f720a4c357088e1bac37281650de216840a485390a4e1fa417c89988293147c0de82071132264a06fc6150086247427b86230956002c06e80d502920d6c3db82f90b421f8206ec2b103863e0206ac04309ee00ac30a8621001615bc06a82210aba188c246891d01ba030c491893106e20d5c2938399088e08ac37288f50de2226206ec6150c42188c48e870306b613dc2b7855d095612340e680df0b26037426c833103fa0f44318817d0115037e46e893d0f8e23c448a82a90e2d03761ab83410dd61b940b286f101ba149c29c85a10a3e237c44c81b481bb168447240d58c2a188c255848d09ee00ac493895111e624ec4a789550e0610cc2938917055208ec2778958801718540218621005615dc0058be901ba1b6c124400b8086002c06a86150c4612ac246862109ee247401580df0b322844381815506620c3c14a81fd00f20d842f4809882ab053451f84490dca1bec0af815514a9057e17c81bd02bd05565278a6d143212ec446414d886210bc52382f91091037e02186150c4612ac48e859901bd035630a8623005612ac27b891d029a0ac406a414d923a00ac1928a168293287c17c881481bf211417c8a448017010c30a8621005615dc00580dd0db618da06ec6150c4612ac48e81ec81ab0374365400b808600ac0df800b0db6077c30a86230956188448e870306620c3c14a81fd00f212fc1b080988017010c015891d142e010c30a86210aba188c255848d09ee247401587030b321f4447f895712de21dc48f83bf12ca262c41588eb0016181c27781170f1d030e4958a2305f2206202ec61500ba188a021c6150c46010c0618f810c2a017609982b11f5e22d2021c0c300ba185401580d500863d8431186211eee12342ae80df06b62c9c0a48b0b06ae05345248a590d0a0db430581ba829b0d5c5a78b3514861ab4342414992ea257447c893f0a4e182c217868506ae053206fc0c300ba037c0a48155030a286c7bb8b070c2a188c24681bd162a079431682b90346229c3318593062a0cdc58841e5957e164c2cf82a916222c0c165862903cd06160aa814901be010c30a8623091a030c7bb8f61030a28841ab86850dd61b9437881e514ce0db430581f683cb0f84514418586ae1854310855d0c4612347bb8f61021a079459c8b3f0a4e1814521822b0e3a2ccc0c2893906ce229a0f3cf1f114d07961ab800b0e921c340de86850dd60594521853902da2d843c085e709d2097461d81931596144c1fd873c82ab052402180c301aa017450f8f7716462cc42748b050c2a188c2468f611656167c58b8155057216042688b250b261ecc5968277066d055629386150c461234561859305522cb411d842d07e61ff20a4c04306b6017206fc04300ba00ac1ad892300ba030c06a80431ec23ddc30a8623091a18842ae835b01be043401582d706ae052447a890107e223ea0a4c35700161b3c37987210292259c4c2842f06da182c4b585271e320ebc238854909d6105c7db414986ae002c379893107c224a206fc02b124d010e0618f7701aa037c0a483730a7622cc33e8599167a2c4c5b38357085e1a142c981971876097430384e90dca1d3c20b840b0de2064c237878b02aa010a0d1cf1f1715052606f853b01aa030c0158f7f091a1c0c0a482bd034616645ec8a5d15de164c0de82a918260b2c31481e71e3e232a0d1c599178505267bf8703091a043416b81e5029216640d18a6d17d62c040de85930552309c1a382cb10f623620d1c293149e28dc17e83570b2630ec359825d0816068c2db4293837a0a4c5bd8ae106ae0aa42c98acb17ce23042cf887b17410a4e2c9859f05262dac5ca8ad910f60aa416588b88527065c3a783d882931c0c2cc8bbb179a2b7c2c9859f17962e741e9887b177e22fc0a4866d0df90796086802b05ae0c0435981a30b32262c4ab83bf128a25943ad825d0b26102c2db40d5955a030e02e80d501863e0414c81c517d2072c0dc80bd0562185407686b503ca16d42b786230aba0aec24680cd052619fc162859306ae1b245ae42c58b262c4213ecf1f00f218ba0f2c05d0186035407680df053207140e582b107922fa412441df8b2624ca0cecf81056218540e1415f909e203c1ac87c08187035430a80c30c4612cc0af819d04fa286c0af80c30c2a18842b7805d01aa188c259802b03be067413e8231143e12341ab82c50b3e28742c981e50c520f4c1708f1f144628541a082b9066e1b9418a8745146a0dc2170c62907a63c7c51188e31109) (ReplayFast.packedGroup 6 0x1404e8273012215fc2e4898681ff02a4047862b0bea17b431483b11e8e00042ad85430d3501c6316801904f609d403580911f2a0b64038826f060a025c0fc890281db03a42f68671002a016c31480690ade2a5c316801500b6006c0f7808f01da03fc5c983171f8201aa07fc62d01da18a40eb8943128e16c418b8af104f601aa076ca71122a075c56b40e997d20ce2073c4b10f76189c3088576818b127406240e394f209c414240df97d22c1a049c2010426367202ac09300a9033e086805e818f3aa40ff8db881870df4108409b81360e241d18d8081730c9c0024087867a021a057c89b126d028613882770641026e73d83971afd02263168327000a0ec4035831f00010176136832080870d2c1e5404183f624ba015c90501e224a2006c22504cd002e006861b00160ac4001802b05a20a6401d80ff0276188c7f781011536010417682e9011e074c23d847f04f609b41398071014e026c054809701223e6c0c7854303f219040d540418c5618a4138827704d601d4002857b079d00ae006800b01fe003430d800b056200ac09d862300860ba40208631057605e47eb4041801a186c00582b105da11dc05c80030082073c157404380160034015813b04e2010c31882bb02f209ac13140438016000c3c480418532002a015cf8100150036005819d00ba3e02005c00d123a003427b85b500821864006802b01be002c2b78623022603b4005822d019e12340be87030da2039c02184d90db60a5419881fd018609f40448087015e045c1c6404389de05ec303842f0b1211241bb859b0dca0ec4057874509ae18c431c83150009010601580df0016028447e400d801a00ac0058043001a010401580df00163ddc2da897b1ec2044c13e859b015f20e44a582f91471003607180410056037c00580af11fa2cdc7b08aad16b22ca41148b4d161a2d6420a8b5b0eb60d3c00640af81c6010406f80e900163d847bf848d065a0c5413e822f015e225c5ef40af815e064c1a68749018e0bec5d58bc90cd62e32074c04109ba037c0718f6107a203a42c5411392fa298417c886681d3137416340e38056002c0718b4d11fa2cdc586810d092a2ab40af40e38056037c050c97b0b690236397865907220e7477b40418056002c020808d11fa18547b08aad1eee188c5868b37091a23f4086815f16990236020835b01bd0106015800b01420104021cf7711f90106050802b00823ddc1e9835d034a0be40464041801600ac050804301c60102021cf770085010600580411eee3dfc2c4817b091a039c7b386e50df603b426380e9119e2bd2076c97f14c60be443440e781ce2942074c4e71ece1b9417d87450e1a0cb428883150b8e18ea073c96905f22152071c13b0141033e4af8a4b05f22132050c00b0056033c5a68b59161a105459b84950c2a038c29d88fd155a2d6c59484e90c0e0d3421781970eb614442c883150e9e1a641a8870d0e1e1c2c38082fb03c217142e483fd08de11b405080ef071619dc10b82eb03aa0a940a381450352085449740e391fa043459b8b4d0aee18942578148819f0a4406f402b8db200aa062c0ed07e900ae01584f701c6033c07180df005604ec7bb800b018a03a4006c42b001903160738589018903b67b58f66818b2d6c3418b59018a386407685731c3e10ac2e78e1c81db2d645aa85ad04de3882062c5d10856387205cc61b017100ae36c802a807313a40aa402b807224740154039822600e400580c518162f7c5c68bab0c7a2f241f38c20818b044c01c802b001604340718b5b001603142b98739091a225c005822f0c0e002c27480c7069a144418a870f0ab207845b68b28818f08fc2098b68818b08bc0a48896807300ac48e802b021a037c00580c5018e302c5ef8b8d0f5a1eac530803917a203b45e440c7818a037c015800b00722f440638bd517722f845bc8bdb093610540a684e30e3616445ee83bb078a17ec3b240c781be0314095800b169a037c062802b025600e45e8800b161a002c015810d025d031600580e3005604340898bd116b2002c5ad80c5030a052406341858cf23022062cb370292295c5c288c71782301c0628491085e15942d6836d08921bac37281750382190c38d852502490526586812f8292057a089caad005503b661080f31835031e2c88bdc8057002c071802b018d033e00580c796b2166c58f402b818e08b406f84d7005601e413f8c0c8057038c00580c709ae16045e88b5b00161854311848d166e08b4594842f0b121124372874516aa2d64350859109de2d0c0158b56818f068c06380ed09ba0f442c540c78016037c0d1812f169a2cdc0c28b5909be01e4063861516b613a40dd8b55019e1d442d68b290e921d3c21782fb032e18d42248113105d06ee0058b5b169a2cdc0c2861503d215cc122866f0f662d0a067c1a309be078c067800b16aa002c59b8b4d16b613a45ac80df034601e40a684090cba1154006412f80f20a6c7e6812e836b13a420a814c8347038c0058b4d166e1a0c0c2800b166e2d6c5a684e916b2144c38587450ea22f445aa4185892a125c41740e38d3e037e06f80e3064a05f6005891d11f905ee4a98a4105f2210a071c6d901c6037a0b2c4d1078a222a0aac6070e2a264437c410587023c2206fc32501be002c58640df864a002c5a6832502aa037c082816481e7)))) (q (q (q (ReplayFast.packedGroup 6 0x53a0a6c599029a033a0a7c5c301d2105424a834d062e16640058a9c829b12540da41498006029c0eb80d1028f140c7644145878e26b20a1c003014d04f62ba829d13dd04be5f488108257002c4f940a797d21f1204dc09b014d030616c854880d70304035401f867e007a094c35307cd04860058246823b002c3a0411780161d1a089c0031251040608d8c1681ff2fa449a40fb9eee03de258891d0d16016c5bb8011021502fe05f872c81db2fa44914093812637040ff8eb0819f2fa45864029856618b43188029066a16f411340cd819a2894067835b14b9033e2cc8a56819b265c2d08a56818b24b400589d9151102c68098f40815b0d5c0fb40a98e8e222417b8a0a814f3a0473e838b1b1102962d48046803b00743fa409f853e139c1db409d86aa0dfc78483d309fd00762cc801c812f1c544c88546812b0d541f740258056009c00580950e820bd41798f5f0c4221843e4885b0be620b40128315062e203407b81210dea09c446a885f0aca0062012c027001602543a0802b05ea21847af885b105a1884309884b004a217404b885f06b6165c3f24097896e264411a40258056025417a802700161d04310861310963d7c42d8627105a0db424685ef05e61f24430802510be12dc3a581e10fee166c4298125106d009601382a10bc20094212409580a6009c01587f31ebe002c3108613149203c452c8a3302120e041b68e590ac2295a029c02700a62fa440d4053800600ac01382f717d224b2015cbe900a600aa048c9110006284a029c6210bda2fa4013859f00a60a2c3ab407b8b322a4202bc00b150501560058a9280a7002c5404045941a000c484402b80162a2a013c0270e2601ec0138b7300561c4c413883906c21664029883a805700ac1ea802716e60d8402280530b3e20ba029c91b0c4218441c080530bc20e6c14e805e80a718842f68c32808b009c0b1402b804e168c2cf87e6804f246c5f48c3f0016189c5b986210c2212342f88603008a000c01382f710ea24a449889270056248c295836d085e2bfa013c0450006002c0298905009a2a14541888f15262a34013852b06da1bac372816b02ea1bc41d786f912d61fdc1a98a8f09c62a1c1dd8a8080a7002c4a08906808b002c0228a7f0016282c5428a83111e2a4c54684cb085e0db437286ef0de2066c4b587f708e2138c5438117099a04740a1816e808b0bd44428a1b143e2884514842f0a5603c41b68afe804f24142b38a8c803b1fe400e87ee804b1b4c3538575065217c405880590406196a00ec35b0faa1fd200dc057012202bc00d80251b7e014473b8129003a034c06687c3013a1002012c091003601440988401019e1f0c069801d8036015c04880af003a025c6df401d8036014402b8091015e3ab4022801d1da2025473b8905126e1d7443a87c508020b7c06d83091cd613140c180250c9e195432b81a7029e1aac0d0828d09da10342dc40258092198402a8025004e3a6477080530472086200ec09100ae02bc00d82c300a23ab473b809f1c0e132432a8151003a100417f409f84be3e7474c824d02a6009204bc01b00a204c42008904812301444bb8091012d02662cc85d28123014400d89770122015c04c80d3019a2bdc096809d87fe041a04ccc25107e02646d2820902523a3457b825f027e37d418481691ccd026616c81ff14de09a46d583051af20c24096813f0ff5025e73781ff1b09024675681ff1b7d015e00d832104d2006c02880571da23a9416c89050036015c76880511d4a0b647b78303058630940988e731c8a061c08b831d01221af202bc05703f23dbc00d8051120a007420040579ede3d0401d83030586007400d80511d5a100471f89050322309418e80570d7a0434048c1b705f900761ff82828037006c1938f6f003a001c1ff81dc803b006c193801d1e82404c09f401d864e006c7a0808b1ede00ec02880571f7604b4612801d0f9629dc1e1401d80360c9c7a08f6f0076015c7dd812d00a2022c61287c30fa609ec048801d0fa203d431187cd0bde16c40e487ce803b3dbc1598313015a3d0401d862d0b5a16a43e687cf0c2225c4296801d04b21b0434480fa81233b1c16e8e64811709a402e401b80360ffc02d805f002200bc085813c803701441368c2500362222028c277011609ac0288271012222dc13088da81230144057809104e20afa048cf2f03dd01461358051041a08240458e9280a30244797805103dd02466d982051b2e022e79781ae810f30dc347407597d22c9a038c47d08ea152a035c199018901a618888bc80530cdc13d8028808f13a41118700803f113c1b2401b9eee1a2a00ccae3133d000600a801b0c5a016c076801f008e00047e080048003023c31585f50bda18a431680150032006c1d88f4711a2000404c809f07123ecc03485d90baa095c054855b00d6150c1978a02808f170c315862904e207bc13b826b012214ec0358005012e09e403283b1079e1e8405485df000210840238501032a029a00fc0ed002a016c31586290c5a006400d801f04ee09ac03580050656025c7a388d1015e081404f808b07be22bc03a401f802a016c076862b0bea17b431480190036023c03880a9013a187c00f8f4711a200042ad8099013e150c1c3842b014a12c42528107010e003c402409d802a016c0478071015218a404b81f901fe) (ReplayFast.packedGroup 6 0x2c5f48a27143628bc7b08f770c1228a451081d70a4e0db419d87210e4e0bec326859f143a1a1450f84af09b616041c08327142a0aac18b89e505c6119c773406f8ac6159c067406d962a2d8403f8b3e809b01340058be914fd017e09b82d080af0c640ec405584d20c82026c055009a141c040802502a6007202acbe9009a01bc02a817f1855015602f8055009a02440f8805700f201b400588031e823dbc01d82b302ae1b2c2c983bd100d01e65f4804d00de0a5202bc05f00aa02447b7800b17d2013427b807903e2126400d84ab00ae3dbc0058fbb17d22a2c1ab85f680bf02440f8805e80ab2fa402a806f83e2002c05c405597d20244005806f00aa038c04e804d0956015c1938c2b1e3a02a404c80c680ab2fa402684ab00ae123402a84f700f2181c0058f610da20224031864b0c623c7461584ef0a2a02341b48a0501530d4c602409d97d2013404881f100de12ac015861d001602747b0854d01c602a405c80ad0bfe0b3c01d8295110102e605c8001137502b60268055012201bc5f4800b09ee00ac30e809d1ec2038c054854d0aa601e41358601059a02b405d82ef01f20ad428b80dc81770a5402640ad80c6141427780d4815313dc0058109001616fc34e406f97d2002c02684f7012201e40f886230be201bc093801b09321fea037c04d0c4617cc5f484f700f207c4005806f00ad02460f8804d012212c427b8c2e813b002c06840918962404c5e9406f892201ae00d82d0809b013402acbe900a901360268be900160242026cbe9013a07c4005806300de05340548f6109ce01ac09d84ff00f207c40058a8d0ff60db4026805f07023742035c06317d201bc054800b00ae1d5454587fb1502164c0358a8f10f6223a03cc00b150901be03180bb013a002c39f80ad155e01d47b0800b155618145548f77154229ac0378078815b2fa404e800b1522018c05d8be91ec21cfc0058f77150a002c5468607092a002c1b688990dee2a0c0568a8a81772fa403d800b141502a60058a88813b2fa4005815080f72fa4179800b151601ec00582f30102141c0f88117152602a453f8a8b118a1d9c17c8f61151a3ddc542849506da00142cf812b150212bc04e40a980160bcc048ca8b0b3e0f4c540408197d20b0c0f880c501f6045a03cc4910d8501be27384ef1541019631682b31e822e8c0d8825480c72fa40314005800a03ca031c00b150e019c584806505e6288c4cd806280cb2c24032806300cf2d242cc8b4280c7018c40c87bb0af22c945a080611ec2188c5a284a916860d7c599406596862c243088b450ac6149c03188190c2617cc0dc806505e62ccc511833b0e421c6429c82d106ae036c592406580162a1a031c00b05ee2a1a030cbe91695010e0388550800b2fa4032804317d21dec0028be901810016002809117d23c743b84043800a2fa43ac8be90f1a01bc021800517d2018c03380610ec61de41d987050336067c1b580bf02e60c2c3b98753017a1db425780790f0e03c406589ff002e05740b14079800a02445f4859505161dc2037c04317d2018c033806100de1de41d98705033605cc05e8f811ede1da4183876c80df2fa43c6404397d20f4c078400597d2001402180658ec216843bf404380f2010c030806700ca37ec03782731c0901be033804300c201e40378e1102de05ec707406f80f2010c033806100ca09d46fd404382de02a41b3807900de01840328c591e3e019403086c51f4e37846ff8c591e92010c529846b0ee901be0b780a906ce01e403082750102184c30a8611064e05b41c1827102fa01bc7d38178810302a41b3827504e605f423c80bb010218a42c3417d82de01e403180611bde37c46f6817b8c661e320bcc17b0eea01840bc8e0d08d637a20bdc0611c12380c6f1846b0f321e74273879682f318cc3ba87a709ca1e8a0b7c3670a0102a635780a906ce01e40b783cf04da29ca0b7c07906ce02a41e78b9f14e61c8c19a83cd068a0a3c0e840a980f2018403383670a02383c054877909ce1dea03cc07901e31dc4060c59f0efd02a63c9859f0f5d010e7d38f490c2618fc021400581821b6c002829480df37dc70985431c15001603380610c5619d4002806f18c100163158079015209cc1e78004815319d40338065015103060338065052a19d432880a9930233f2037c06f1f2902467e28674804b05bc05483750152024417a816f0aea2b9c36986130c063d840128a29144228bc07884e914360db423986f7031605d43a78a270c72158429380c082df024417a816e804b02a4086802501220bd42ba816f97d205a65168599144d0246048810d0056002c5f481170aea05a203bca8900ee2aa20b4c151152102460b4800b11da0434015857507ca02420b4c1f101532fa4005810d015102e631680b882c714d4121415d82ba06ca0afc60b0c1e24320aacb750a7e0e841ca8eb282a707c407d41518b322a2a0a7c5991039053607f80e390460bdc54840d981b236b40ff8ea281b307e457d408785663d0401f8237010d027e2ba86c680ef29ec1ad89a4808f166c2cc8047019e105424a80a5069a0c5c0058ab2808f166403b809f0c22118c0678415092a011c2d280e2813f0534274814f0e1a1d2414b80d902a216645f980cf178a105424a809e82a316645588aad10c5053e0a686a50b3225b45f9407780ee)) (q (ReplayFast.packedGroup 6 0x2c1411d85610072167c3fe8b2d024a2c5a007c00f0002009449382651029003e0018001124d002600080ec800f01c41bd400197d2002c003800901a209c402682f704f2000440e859314f22082000c0070016002406881eb0c2207c413b801b009a1eec074842b001e0b4416780c901ae00c4000871f046e0ab40858016801f002c00482b71eee042c00381f104e2003c00f826104c60b34507401f803605da00bc87905b61502007c26b000d00265f48016800f2fa400d804d05ee002c003814f01c5001e003827b003e005c003800b064e3d047b7803b0192130c7b882b30c5a1844360860115ca10ec0324007803607c40038029001212bc79840098052006c074832d001207c402680e7002e003c5b38b59165e2d441ab849b080212a459e81770252164c12e8055164206045b1400f865a006c074802903e2039c00b80070aee003c01b8b3100ea229420a8f2f091a12a45918047014a2b0c0448b2c806f0cb400d802903e2039c01b803f8b322d3201bc32d003603a40148017001e00240268599082a126c5ad88ad080212a459b8047014a2b240448b5680530cb4014400f865a003c014c01b0016038c02682f7029d003e00d80e900120134196807b0052003c09f8139095212bc25880d31e3e28bc50f8a21019a04a450e4029803607c4196807b20261e0c0b4401f800e006c0f8857680130024005810303e2007c014801b000e15dc00480570052007c02a8029003e006c074800703e215dc308800b000200dc029800900b6002c01f4037803e1cfc026800b026204cc06980eb059a0ab401b405780a6002c16a82cf026204541378379021501560298a5b038a26aa029c1cb0979012e54a8b66805300a40998007003607c479840298012002c014803f828212a4085402983e2007c17382d4803f0cb400b40199dd60b647604017803601ec0b4400981de013417b807b016a02ac00b82d3003a03f400f8009065a28bc50a8a210f7615e418b801901990026026807b0036002200fc0b30581005e05580b50022005c0f882888013180c3088be9145a28a45178a1503ae3064155831703b5001e026800705b207d41008009041e09b474d4009809a001c16e82d903ae0bdc03d8be90012007451486e308323cdc5178a21019a12bc00cca69143d00265f4804d000e0b740fc8201001600240408a5f094e04c47234009809a001c16c81f90402002c00c80931da604c400482d1026a17cc3124007800e0cb40144007800e012400f4029800e0124253826d000e01242e684a703e2006c1518213009a0bdc03d8019012600a400e80070092024c0268213003207c4253801b0546173417b807b0dc61064014804a800f013417b807b000e2fa401f801d0dc61064025ca2f144203342748146807f2fa40038da7009a07c4005803f0096002c46a86e3083d012e5f480071b4e013417b800b1cd2012c0988e711ede388c19381671d622bdc41f8135021e1892025cbe9000e369c02681f1001600fe00c80b1064d001e025801b00f62fa401f8be9041601340f8800b00a63d041938571000e0b52029c1f12025012e02685cd094e007c04982db1ad22fa400d804d05ee01ec0f882a3005200fe516856d143500a612d800b038a072c02e8af70dc60c344d5401f84da129a00dcbe9009a0bdc014812f103a3d8440f81d700f2002c0688b71011e006c029813b102a0d5c2c98821003e0944043805d01b1007e03c8029009a0bdc40e8f61103e209409781d716e2002c068808f00a604ec40a83570b2620841e8801b0c46129440d848d064e2bdc754806900960d8461c803f003e05940314053903e205c19d872105f618c42cf86851026136c40a401b809a0bdc7b08029103e075c029807916e2002c068808f025e07c42f986130c3a0b4440b801b092612540bf881a80a7013417b8029103a3d8440f856300f22094005802700a61884309881709d20522014c079005217cc035862700be3d84014861300d60e0403c873f00ae002c02a80d1094d015603c804d001609ac036808100aa024c03f8bce8103022c193407f801609ac03c804d00aa024c0428a0300fe2242035c02900f207c42f982cf202600a430e8613185d00de0aa82d9006d015e0678f6116aa00a43098b3700f21cfc59485f303b217bc0f8800b0922015c258806a80af159c03c804d16b62cdc0058b4d007213a40cb812916ae1d3c58f8f73024a0e4c2e9402980f21cfc7b086210f76188c2ae848d095200a40678b29166e2d6c5a68b5502520fc41f0803909d22c7c1a786f303c22d5c2d5805705f61a943878409115a0ff47aa814500c500a631184a9091a01e439f87bb1ec201340148b4f16c22ce45958b0f09d2065c304842f0d0a1d3c37286e91ee500a631184a9091a01e439f87bb0c42157404080df167e2c8c59a80910e76164c59d808d009a01e459180df06ae075c7b0800b0b42270c1e9802901a20d841938ea88123013403c8b3f06ae18340eb8097167602342dc8069081e018c1e98b18811b002c18a8085011309441904081809a1834311848d0f7601e439f808116622c1403a833b06da13a4392817503161d343da8472810301340eb80790f7618842ae859f00fe2c2c58a8b0309d2025c02b8b11114616844de83d30052018c1838abe80ff0cec0b0868480f3013417b807b003a) (ReplayFast.packedGroup 6 0x240098139017a24b4014800f06de018a014c003126d0056004801480432fa4010401b801213dc0098be900361eec30884b10016001c19380010bda1cfc0018f1d06c212fc7708db900aa0e0476e401b8016006c010c007064d006e00584f700be006c1688bbd01c1006e02f84f71362005617880138006404c5c44009800e2fa4005800300c1001e00182b3059e404c00380130055001e7b780070566002c31380150011004e009801b000e18b401486210d1a039478e82b3059e3dbc01d80210002001c5f48003097226ac0d8832104f6022421540298052004a015c0130036001c04380b100530f8c2c04013800e004c37180070026246c01480210002006c01640138052001c0058f6f005600bc0098009026e189a009cf6f0266004a004c01b000e02840198037007a002472c80531cbd00f676180531d7d00de00380a11b4e00246bb4033814200cc01b80ad1b4600246b84037803602846d080091add00ce00d80a1008e013475d8e5700130b74004402f8042000400d8007005b0acc5f4800b0006048c5b88143097227740578d83008e39fa015c007006d00a6003862d18661092010c0011ee2050c5b882b30016048c00d80070142277401085f7015202946d08d6f05ba00aa010c2b3059e0084309850b0c5a128a010c0011ee2050c5b882b30016048c2858007025a009c259401b800e178c159801b0c220e0200dc62d15c900560998122802315bc1ff8380800f00440038f6f00163eec7bb80139ede04c43458fba80230acc1678ab90022001c09f4011800e00045b8812d0285001e5f4800300160004482862d05660b3c7b7861d050200045f4800b0006004c0918b71028617dc003801109560102008c00117d2000c25c850b0021004e31682b3059e3dbc30e8281014212a425781370266004400980150a1a014c00d82dd15ca394200dcae51d6500565f480a10c5a0acc1678f6f0c3a0a0409b81330f7612bc00880130952043402180151c763acc281806f1d710056000862d05ba38b47288503084a39541198189080600846f240139ada0b746cf401180022fa40018040801300045f4800b00062412003c61d00020acc050862d0022359c08080130012360415680068027002c0508d7b056618b400182c31b06010c6c08013121a150c04e8d8b008a1754252842a8027002c001856f1216166404840118156046c0218e2e801b189c00a84db0e7e006c00685750c4617c4008801306c6115c0e8824f02810036798801b0c4617c4009845709ba136c0a0802d00e6003200dc73f155a025426a813b17d2006c01484fd00662fa409d8063012a135426d84e5013600bc07a838116aa0274784402f97d2108c0178f10806b2fa406240338e860332017c06b01162c82014c4db17d2056200dc4db00cd005626d801500ce00a431185f108ba04ec30a89b11fde006a014c457002a188c2f982d1010a136c35b40158052115c332801480530fe4009401589b61144008813b0182115c02c811f0052007a009c13b02e2163c3588015005e189c39c8013005a0894143402f8d4e108a00ac1710d6211742c78011002a01f409d86230c4e185402d802f04ce1ae439f89b1003500be2ec8428803704b400d4015802204ec311861100b6004e1c080648023282426a80130022023c00a813b00661174017837b006900ce504803308ae004c008808f002a188c09d8be90be618540368141020e047c00e81170d4e069201ac015007a00ec01a806504ce108c2ec80f500f1030626d89df1efe041a05fc0310325001600287648177182c2d687650762001435d84ef031902e604e846c816b04ec00740b3812e1472058c0af1cfe3a0c0238d82815f02bc02980ad1b1102be6c0804d1d0101be235806280bb017403780fe80130e1400440ad871e0022055c38b001102a61c48008814b0e8c004409d86da002204dc4950011026624d8008812f12d42824005878a001204ac4cf0009024e266800480a3002c0284091800603fa047c4db01290236012882281171054004408984da1772043c09b001102162ba801e810312bc00f407f8da6007a03dc561001101e6061800880eb0d4c004407189220022036caf9048101ae207800880d33c6400440678aea1ada032c3a70011018e0318b3d0b322cda031c063102e00044948119001e2cdc7b080170a4e1a9c24686d30c06002c542800314420a9c004835709ea1ff42f7859f0b262c640928b3a80c70004089802480c30004057405f8006006a02ec5650011015e2b48008800b015c2d0805d0b3e16645f48001000a2c6c5a4813d125501765f489c480af2fa45a1400597d2017c02b8a2300162a1c002805d10320464179892a800b2fa4007806317d2017c7b08b4500c22d043bb8057144604347bb8009000a2cca031cbe900ae009440c405f97d2019a02ec02500af2fa40018001125501561ca800880a70e44004404d87520022023c397001100e61ab800880630b6c3b54009806200e4004835b131100e600482c5019d00260748009006216f42a740378832009a018c001047a03b41ba80e8805315d40d2401f80020094053401b8002029a00bcb39002e278c2d08bda802f0d6c5f1859917b5003e59488b31652003c03a8f611656149c0058a830002249c00186a70da6287c24685ef0c260a9c5988b2309d2))) (q (q (ReplayFast.packedGroup 5 0x87c00440878b32017a03ac071005d019e017803900ea019a042cbe9125d01fe5f4893080972fa4025407d97d2023203ccbe9045101ce5f485d280df2fa408e406d97d22d3a035cbe916ad01a65f48b5c80c72fa4031406797d22c7a032cbe9115901865f48b5880bf2fa45a6405b97d2208a02ccbe91049015e5f48a2880ab2fa4516405397d2289a028cbe9145d013e5f4881e809b2fa45aa404797d22d7a01fcbe9152100de5f48b5080632fa4549402d97d22d9a014cbe916b5008e5f48b6480332fa45b0400f97d216645aa400d97d2003c023800d09520134031400f97d2011c00684af001e12a4258848d0006184400c8f8d018900665f480630016000400c8611085e000c0148f8d024100665f486111f1a2412006cf2f17d200fc0058019027600dc0318f03013a2a340068ec10046189a006c00d0276002c16e80b71cb900665f4800f07fe0062011c051007e001c138821f043608747678dd71d42013c76d401997d2014c01f802d0016000c03183811e0602745148a8d054e008c78a827b04f20062011cbe900162a345af8063085e16a40118eeb04ee3b0416e8a690dce2d3c27184ef0126146a011c017001618cc18d82db05b20c5c0188f111cba3b04379841f050609c48238e6d012e389c76781ad0146008a029cbe9005a2d9c2cc8b5a80a32fa401f802d0002002c0018931120a048407f80510b5a3b0478a82d904f63baa01fcbe9008e000c01f86110e721eec062809b013202d4031403f97d200b4029813b09ee003c04c803f16a1014e0298be900c601c4007809b008e02742568b4e80a72fa40318071001e0034016800b0006148c5f4809b019a2d445a6803b15122d3c02b87b10c1216b4153852708ca052a020cbe90006039c062402d97d2011c00080031ec200b4031804d0d4e010404d8071018a12b4007404197d2018c498809d1e06094c01b80411df501365f4800b091a12bc258800f085e01345458b5b169a00a601484e91499013621780391ea21bac372816b009a01ec034404d97d2002c5b08b4f00522a32023cbe9000e000c00f8045013e0f04021404597d2001c00180430b320232021cbe9103900f65f48003024100ee5f48b52806f003409d8253135100ce04e85771e1500be5f4800e805b000c3098f7700fd00ae153860d0072149c56740298de21d1427480be804313a405c401b8c1a169c294809d0295005e3028607002d0056001801e8027022c0ad40099ade0b6c6dd4007804a000e0058001000600540038f77014d001e5f48007064e0024086801302223eec1784015804200540858283121d005600d800300020054053873f17d2) (ReplayFast.packedGroup 4 0xc000801f006a00bc00684a90072018c7a8842f0dca1bc42cc80ff1ec200f400d815f0041002600284b1004e00242ba800509620112004c00509620052002c00f0006001400483ff1e5e189c008802301ee007a011c01b00c6027401a809b09d20222007c0051e5e006c1ff8063001e0e0402e80328037000403f400f800a0ffc0318003003e026c020400d80020212004c03d000b002c1ff86a70076003421587390012003c031800517de00bc038862703ba2ae414186230bde1ce41c080090006027401b8e251d3a0b24028400580c6001404e801a800b00ec00686230bde002439c86a70b220014034401b8c4e157401d800d0c4617bc0318739070200243538003006e00c402882a70036001657484270166001200dc5c10046169c00d8f0d08ce396a01bc5990b2201e405d806a805b166402140098d4e00ec006842b005a000c353807d0e7200fc023862709ee0e04031809d0d1600dc0248fc11dce00245f78074806f1a9c01d8037001900b6353803f00760034025802d006f1c44213402d8d4e00b439c8047006e0ffc046403b87fe00ea012c025009d00ee20487390d4e00ec2908523012e024a01dc03b010e00da01dc08b00760236031809d013613a428181048117011c045806c8113140c784403b8076022c016400992c6)) (q (ReplayFast.packedGroup 3 0x15d4274801f0072019c026809d010625ac17d818b0d0e1d3c03281930d5e01ca00fc5750f51000e002848d0006033402b805309d2027400ec0391409005600d802e800f001c000801d0c261b4c00a401d800a0024259801b800600142578007003a04ec00c800f000200240378043003615d4012807b00c613a404e83810a063c3a00dc005095e011200cc0010032018c30986d3000a12a40224019801e00142468003000e00c400c8051005201641538527095e00bc01c83ec802b00b402d4011885e001424680030a4e00e42cc8f5100aa1bfc372400f8c223e34000400d87723d42000c005000602040048005091a) (ReplayFast.packedGroup 2 0x16001400384a900c6002400c8001002a003c00280070952005c002848d00060044045804d00720032008c4e90026027400e8060800701b402f801100ed000600a800f0032001400384a9002e002400d8001091a018c001801f00da017c0158076803f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29215 : (runProg 6 (evenMask 217) (s29215,get4 s29215 0) p29215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h64 h80 h87 h94 h100 h114 h124 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s29215 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4806,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z979 28),Z5304,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1993 7),Z5832,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6988,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4933,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1195,(R Z5432 u32 32),Z1195,Z1195⟩,⟨Z2225,(R Z6176 u80 80),Z2225,Z2225⟩,⟨Z3454,(R Z7472 u80 80),Z3454,Z3454⟩⟩,⟨⟨Z535,(R Z5087 u127 127),Z535,Z535⟩,⟨(R (R (R u28 Z1419 28) u32 32) u60 60),(R Z5585 u127 127),(R (R (R u28 Z1419 28) u32 32) u60 60),(R (R (R u28 Z1419 28) u32 32) u60 60)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6480,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3738,Z7813,Z3738,Z3738⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5183,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R Z5683 u100 100),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨Z2738,(R Z6786 u80 80),Z2738,Z2738⟩,(R Z4449 u32 32)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4834 u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1008,(R Z5343 u32 32),Z1008,Z1008⟩,⟨Z2070,(R (R Z5861 u114 114) u127 127),Z2070,Z2070⟩,⟨(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R Z7081 u80 80),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4978 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1226,Z5474,Z1226,Z1226⟩,⟨Z2260,Z6252,Z2260,Z2260⟩,⟨Z3522,Z7557,Z3522,Z3522⟩⟩,⟨⟨Z557,(R Z5114 u127 127),Z557,Z557⟩,⟨(R Z1579 u23 23),(R Z5605 u32 32),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6584,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3786⟩,⟨⟨(R Z783 u32 32),(R Z5209 u32 32),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1833,Z5722,Z1833,Z1833⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6811,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z4633⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4861,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u87 Z1053 87),(R Z5376 u114 114),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R u121 Z2126 121),Z6008,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3320,Z7224,Z3320,Z3320⟩⟩,⟨⟨Z453,Z5026,Z453,Z453⟩,⟨(R u121 Z1280 121),(R Z5510 u32 32),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2325,(R Z6324 u80 80),Z2325,Z2325⟩,⟨Z3613,Z7623,Z3613,Z3613⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R (R Z5132 u100 100) u114 114),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u65 Z1695 65),(R Z5625 u32 32),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2623,Z6648,Z2623,Z2623⟩,Z3868⟩,⟨⟨Z885,(R Z5237 u32 32),Z885,Z885⟩,⟨Z1902,(R Z5768 u114 114),Z1902,Z1902⟩,⟨(R (R Z2872 u103 103) u127 127),Z6854,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,Z4748⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4888 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5405 u114 114),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2188 u122 122),Z6080,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3382,Z7287,Z3382,Z3382⟩⟩,⟨⟨Z485,Z5065,Z485,Z485⟩,⟨Z1358,Z5556,Z1358,Z1358⟩,⟨Z2396,Z6408,Z2396,Z2396⟩,⟨Z3691,Z7772,Z3691,Z3691⟩⟩,⟨⟨(R Z650 u69 69),Z5160,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5646 u32 32) u127 127),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2669,(R Z6733 u80 80),Z2669,Z2669⟩,(R Z4203 u32 32)⟩,⟨⟨(R Z943 u23 23),Z5274,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1957,(R (R Z5806 u114 114) u127 127),Z1957,Z1957⟩,⟨(R (R Z2930 u118 118) u128 128),Z6905,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩,Z4774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4813 u32 32),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z984 28),(R Z5311 u127 127),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2030,(R Z5839 u114 114),Z2030,Z2030⟩,⟨(R u57 Z3031 57),Z7006,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4946 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1205 u23 23),(R Z5436 u32 32),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2239,Z6192,Z2239,Z2239⟩,⟨Z3471,Z7490,Z3471,Z3471⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z5093,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5590 u32 32) u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2459,Z6500,Z2459,Z2459⟩,⟨Z3756,Z7827,Z3756,Z3756⟩⟩,⟨⟨(R u7 Z714 7),(R Z5189 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1821,(R (R Z5692 u100 100) u127 127),Z1821,Z1821⟩,⟨(R Z2766 u118 118),(R Z6791 u80 80),(R Z2766 u118 118),(R Z2766 u118 118)⟩,(R Z4457 u32 32)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4839 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1017 u92 92),(R Z5347 u32 32),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5956,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7189 u80 80),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4983 u32 32),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1242 57),(R Z5488 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u124 Z2278 124),Z6272,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3548,Z7597,Z3548,Z3548⟩⟩,⟨⟨(R u28 Z563 28),(R Z5118 u32 32),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R Z5611 u32 32) u114 114),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R u57 Z2518 57),Z6600,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3818⟩,⟨⟨(R u1 Z821 1),Z5218,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1837,(R Z5739 u114 114),Z1837,Z1837⟩,⟨Z2827,Z6817,Z2827,Z2827⟩,(R Z4675 u114 114)⟩⟩,⟨⟨⟨Z141,Z4868,Z141,Z141⟩,⟨Z1067,Z5383,Z1067,Z1067⟩,⟨(R (R Z2159 u46 46) u58 58),Z6024,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3326,Z7258,Z3326,Z3326⟩⟩,⟨⟨Z469,Z5038,Z469,Z469⟩,⟨(R u28 Z1302 28),(R (R Z5515 u32 32) u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2345,(R Z6340 u80 80),Z2345,Z2345⟩,⟨Z3645,Z7630,Z3645,Z3645⟩⟩,⟨⟨Z609,Z5138,Z609,Z609⟩,⟨(R u65 Z1703 65),(R Z5629 u32 32),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2637,Z6664,Z2637,Z2637⟩,Z3882⟩,⟨⟨Z904,(R (R Z5241 u32 32) u114 114),Z904,Z904⟩,⟨(R Z1918 u103 103),(R Z5776 u114 114),(R Z1918 u103 103),(R Z1918 u103 103)⟩,⟨(R u54 Z2882 54),Z6860,(R u54 Z2882 54),(R u54 Z2882 54)⟩,Z4761⟩⟩,⟨⟨⟨Z247,(R (R Z4893 u114 114) u127 127),Z247,Z247⟩,⟨(R u87 (R u71 Z1158 71) 87),Z5412,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2198,Z6108,Z2198,Z2198⟩,⟨Z3388,Z7330,Z3388,Z3388⟩⟩,⟨⟨Z490,Z5070,Z490,Z490⟩,⟨(R Z1389 u92 92),Z5562,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2407,Z6428,Z2407,Z2407⟩,⟨Z3710,Z7780,Z3710,Z3710⟩⟩,⟨⟨Z654,(R Z5166 u114 114),Z654,Z654⟩,⟨Z1765,(R (R Z5657 u100 100) u114 114),Z1765,Z1765⟩,⟨Z2678,Z6751,Z2678,Z2678⟩,(R Z4319 u32 32)⟩,⟨⟨Z952,Z5287,Z952,Z952⟩,⟨Z1968,(R Z5813 u127 127),Z1968,Z1968⟩,⟨(R u57 Z2947 57),Z6916,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4826 u32 32) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z989,Z5323,Z989,Z989⟩,⟨Z2042,(R Z5846 u127 127),Z2042,Z2042⟩,⟨(R u124 (R u121 Z3046 121) 124),Z7026,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨(R u7 Z337 7),Z4955,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u87 Z1210 87),(R Z5440 u32 32),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2244,Z6216,Z2244,Z2244⟩,⟨Z3500,Z7508,Z3500,Z3500⟩⟩,⟨⟨Z548,Z5099,Z548,Z548⟩,⟨(R Z1496 u94 94),(R (R Z5594 u32 32) u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6516,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3762,Z7843,Z3762,Z3762⟩⟩,⟨⟨(R u7 Z722 7),Z5198,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1825,(R Z5699 u100 100),Z1825,Z1825⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6798,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,Z4535⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4846 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1022 u92 92),(R Z5355 u100 100),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u57 Z2089 57),(R Z5972 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R Z7198 u80 80),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4987 u32 32),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1265 121),(R Z5494 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u124 Z2287 124),Z6288,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3579,Z7603,Z3579,Z3579⟩⟩,⟨⟨Z574,(R Z5122 u32 32),Z574,Z574⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R Z5616 u32 32) u127 127),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z6616,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3830⟩,⟨⟨(R u65 Z843 65),Z5227,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z5744,Z1871,Z1871⟩,⟨Z2836,Z6834,Z2836,Z2836⟩,Z4693⟩⟩,⟨⟨⟨Z163,(R Z4875 u127 127),Z163,Z163⟩,⟨Z1079,(R Z5391 u114 114),Z1079,Z1079⟩,⟨Z2167,Z6040,Z2167,Z2167⟩,⟨Z3352,Z7265,Z3352,Z3352⟩⟩,⟨⟨Z476,Z5047,Z476,Z476⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5520 u32 32) u127 127),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u126 Z2382 126),Z6356,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3656,Z7701,Z3656,Z3656⟩⟩,⟨⟨Z621,Z5149,Z621,Z621⟩,⟨Z1714,(R Z5635 u32 32),Z1714,Z1714⟩,⟨Z2647,Z6684,Z2647,Z2647⟩,Z3886⟩,⟨⟨(R Z914 u114 114),(R (R Z5246 u32 32) u127 127),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1922 u69 69),Z5791,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u54 Z2894 54),Z6866,(R u54 Z2894 54),(R u54 Z2894 54)⟩,Z4765⟩⟩,⟨⟨⟨Z269,(R Z4900 u127 127),Z269,Z269⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5419 u100 100),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2213,Z6124,Z2213,Z2213⟩,⟨Z3422,(R Z7421 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z503,(R Z5076 u100 100),Z503,Z503⟩,⟨Z1393,(R Z5571 u127 127),Z1393,Z1393⟩,⟨Z2415,Z6444,Z2415,Z2415⟩,⟨Z3716,Z7795,Z3716,Z3716⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5171 u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1787,(R (R Z5666 u100 100) u114 114),Z1787,Z1787⟩,⟨Z2699,Z6759,Z2699,Z2699⟩,(R Z4427 u32 32)⟩,⟨⟨Z970,(R Z5292 u114 114),Z970,Z970⟩,⟨(R Z1975 u118 118),Z5820,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2956 121),Z6931,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4830 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z999,Z5337,Z999,Z999⟩,⟨Z2052,(R Z5853 u114 114),Z2052,Z2052⟩,⟨(R u121 Z3059 121),(R Z7071 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4968,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u87 Z1217 87),(R Z5450 u100 100),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z2251,(R Z6236 u80 80),Z2251,Z2251⟩,⟨Z3514,Z7535,Z3514,Z3514⟩⟩,⟨⟨Z553,Z5107,Z553,Z553⟩,⟨Z1569,(R Z5599 u32 32),Z1569,Z1569⟩,⟨Z2491,Z6532,Z2491,Z2491⟩,Z3776⟩,⟨⟨Z771,Z5203,Z771,Z771⟩,⟨Z1829,(R (R Z5706 u100 100) u127 127),Z1829,Z1829⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6803,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,Z4595⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4853 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1046 u23 23),(R Z5367 u114 114),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u121 Z2119 121),Z5988,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7206,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4999 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1274 121),Z5503,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6304 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3591,Z7609,Z3591,Z3591⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R Z5127 u100 100),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R u1 Z1672 1),(R Z5620 u32 32),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2584 u58 58),Z6632,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3840⟩,⟨⟨Z864,Z5232,Z864,Z864⟩,⟨Z1893,(R Z5755 u114 114),Z1893,Z1893⟩,⟨(R Z2849 u23 23),Z6848,(R Z2849 u23 23),(R Z2849 u23 23)⟩,Z4734⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R Z4883 u114 114),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R u54 Z1089 54),Z5398,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z2183 u122 122),Z6056,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3359,Z7276,Z3359,Z3359⟩⟩,⟨⟨Z481,(R Z5055 u127 127),Z481,Z481⟩,⟨(R u28 Z1346 28),(R Z5529 u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u126 Z2390 126),Z6380,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3670,Z7713,Z3670,Z3670⟩⟩,⟨⟨Z635,(R Z5156 u127 127),Z635,Z635⟩,⟨Z1729,(R (R Z5640 u32 32) u114 114),Z1729,Z1729⟩,⟨Z2663,Z6704,Z2663,Z2663⟩,(R Z4071 u32 32)⟩,⟨⟨Z932,Z5264,Z932,Z932⟩,⟨(R Z1946 u46 46),Z5799,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2923,Z6875,Z2923,Z2923⟩,Z4770⟩⟩,⟨⟨⟨Z293,Z4923,Z293,Z293⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5427,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2220,Z6148,Z2220,Z2220⟩,⟨Z3443,(R Z7458 u80 80),Z3443,Z3443⟩⟩,⟨⟨Z518,Z5081,Z518,Z518⟩,⟨(R u28 Z1408 28),Z5578,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2426,Z6464,Z2426,Z2426⟩,⟨Z3722,Z7801,Z3722,Z3722⟩⟩,⟨⟨Z696,Z5175,Z696,Z696⟩,⟨Z1805,(R (R Z5674 u100 100) u114 114),Z1805,Z1805⟩,⟨(R u54 Z2722 54),Z6775,(R u54 Z2722 54),(R u54 Z2722 54)⟩,(R Z4439 u32 32)⟩,⟨⟨(R u28 Z975 28),(R Z5299 u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1986 7),(R (R Z5827 u114 114) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2960 121),Z6975,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4796⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4807 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z980,(R Z5306 u127 127),Z980,Z980⟩,⟨(R u7 Z1995 7),(R Z5834 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3018,Z7002,Z3018,Z3018⟩⟩,⟨⟨(R Z298 u69 69),Z4934,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1198,(R Z5433 u32 32),Z1198,Z1198⟩,⟨Z2232,Z6180,Z2232,Z2232⟩,⟨Z3456,(R Z7481 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z5088,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1447,(R (R Z5587 u32 32) u100 100),Z1447,Z1447⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6484,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3739,Z7823,Z3739,Z3739⟩⟩,⟨⟨(R u7 Z707 7),Z5184,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5686 u100 100) u127 127),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2757,(R Z6788 u80 80),Z2757,Z2757⟩,(R Z4451 u32 32)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4835 u32 32),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1009,(R Z5344 u32 32),Z1009,Z1009⟩,⟨(R (R Z2077 u100 100) u103 103),Z5863,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z7105,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4979 u32 32) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1234 u72 72),Z5477,(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨(R u124 Z2271 124),Z6260,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3545,Z7580,Z3545,Z3545⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z5115 u32 32) u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1580,(R Z5608 u32 32),Z1580,Z1580⟩,⟨(R (R Z2506 u80 80) u128 128),Z6588,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3789⟩,⟨⟨Z811,Z5213,Z811,Z811⟩,⟨Z1834,Z5729,Z1834,Z1834⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6813,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4647 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4862 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1056,Z5378,Z1056,Z1056⟩,⟨(R u121 Z2128 121),Z6012,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3322,Z7225,Z3322,Z3322⟩⟩,⟨⟨Z456,Z5031,Z456,Z456⟩,⟨Z1288,(R Z5511 u32 32),Z1288,Z1288⟩,⟨Z2339,(R Z6328 u80 80),Z2339,Z2339⟩,⟨Z3620,Z7625,Z3620,Z3620⟩⟩,⟨⟨Z599,(R Z5134 u100 100),Z599,Z599⟩,⟨(R u65 Z1698 65),(R (R Z5626 u32 32) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,Z6652,Z2632,Z2632⟩,Z3875⟩,⟨⟨Z892,(R Z5238 u32 32),Z892,Z892⟩,⟨Z1903,Z5771,Z1903,Z1903⟩,⟨Z2878,Z6856,Z2878,Z2878⟩,Z4753⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4889 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5407 u114 114) u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2189,Z6092,Z2189,Z2189⟩,⟨Z3384,Z7288,Z3384,Z3384⟩⟩,⟨⟨Z486,(R Z5067 u114 114),Z486,Z486⟩,⟨Z1367,(R Z5558 u127 127),Z1367,Z1367⟩,⟨Z2401,Z6416,Z2401,Z2401⟩,⟨Z3696,Z7774,Z3696,Z3696⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5161,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5647 u32 32),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2670,Z6739,Z2670,Z2670⟩,(R Z4263 u32 32)⟩,⟨⟨Z945,Z5280,Z945,Z945⟩,⟨Z1961,Z5808,Z1961,Z1961⟩,⟨(R u57 Z2939 57),Z6908,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4814 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z985 28),(R Z5314 u32 32),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2035,(R Z5840 u114 114),Z2035,Z2035⟩,⟨(R u57 Z3032 57),Z7019,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4948,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R (R Z1206 u23 23) u32 32),(R (R Z5437 u32 32) u114 114),(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨Z2241,Z6200,Z2241,Z2241⟩,⟨Z3472,Z7492,Z3472,Z3472⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5096 u114 114),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5591 u32 32) u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2461,Z6504,Z2461,Z2461⟩,⟨Z3758,Z7828,Z3758,Z3758⟩⟩,⟨⟨(R u7 Z716 7),(R Z5191 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1822,(R (R Z5694 u100 100) u114 114),Z1822,Z1822⟩,⟨(R Z2767 u118 118),(R Z6792 u80 80),(R Z2767 u118 118),(R Z2767 u118 118)⟩,(R Z4459 u32 32)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4840 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1018 u92 92),(R Z5348 u32 32),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z5960,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7193 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4984 u32 32),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),Z5489,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u124 Z2280 124),Z6276,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3550,Z7598,Z3550,Z3550⟩⟩,⟨⟨Z564,(R Z5119 u32 32),Z564,Z564⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5612 u32 32),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2530,Z6604,Z2530,Z2530⟩,Z3821⟩,⟨⟨(R u1 Z823 1),Z5219,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1838,(R Z5740 u114 114),Z1838,Z1838⟩,⟨Z2828,Z6825,Z2828,Z2828⟩,(R Z4681 u114 114)⟩⟩,⟨⟨⟨Z160,Z4869,Z160,Z160⟩,⟨(R Z1074 u69 69),(R Z5384 u114 114),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z2160 u58 58),Z6028,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3328,Z7261,Z3328,Z3328⟩⟩,⟨⟨Z470,Z5039,Z470,Z470⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5516 u32 32),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2346,(R Z6344 u80 80),Z2346,Z2346⟩,⟨Z3649,Z7639,Z3649,Z3649⟩⟩,⟨⟨Z615,(R Z5142 u114 114),Z615,Z615⟩,⟨(R u65 Z1704 65),(R (R Z5631 u32 32) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2642,Z6668,Z2642,Z2642⟩,Z3883⟩,⟨⟨Z907,(R Z5242 u32 32),Z907,Z907⟩,⟨(R (R Z1919 u69 69) u103 103),Z5783,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2885,Z6861,Z2885,Z2885⟩,(R Z4762 u114 114)⟩⟩,⟨⟨⟨Z259,Z4894,Z259,Z259⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5414 u127 127),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2207,(R Z6112 u80 80),Z2207,Z2207⟩,⟨Z3390,Z7366,Z3390,Z3390⟩⟩,⟨⟨Z491,(R Z5072 u127 127),Z491,Z491⟩,⟨(R Z1390 u92 92),Z5563,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2408,Z6432,Z2408,Z2408⟩,⟨Z3712,Z7787,Z3712,Z3712⟩⟩,⟨⟨Z657,Z5167,Z657,Z657⟩,⟨Z1771,(R Z5660 u100 100),Z1771,Z1771⟩,⟨Z2682,Z6755,Z2682,Z2682⟩,(R Z4369 u32 32)⟩,⟨⟨(R u87 Z956 87),Z5288,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R Z1971 u118 118),(R Z5815 u127 127),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6920,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4827 u32 32),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z990 28),Z5324,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2044,Z5847,Z2044,Z2044⟩,⟨(R u124 (R u121 Z3047 121) 124),Z7035,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨(R u7 Z339 7),Z4962,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u87 Z1212 87),(R (R Z5442 u32 32) u127 127),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2246,Z6220,Z2246,Z2246⟩,⟨Z3501,Z7518,Z3501,Z3501⟩⟩,⟨⟨(R u28 Z549 28),(R Z5102 u32 32),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1498 u94 94),(R (R Z5595 u32 32) u100 100),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6520,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3763,Z7844,Z3763,Z3763⟩⟩,⟨⟨(R u7 Z723 7),Z5199,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1826,(R (R Z5701 u100 100) u127 127),Z1826,Z1826⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6799,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,(R Z4551 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4848 u100 100) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R Z5356 u100 100),Z1023,Z1023⟩,⟨(R u57 Z2095 57),Z5976,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3231,(R Z7199 u80 80),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z424 65),(R Z4988 u32 32),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),(R Z5495 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2290 u100 100),Z6292,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3581,Z7605,Z3581,Z3581⟩⟩,⟨⟨Z576,(R Z5123 u32 32),Z576,Z576⟩,⟨Z1659,(R Z5617 u32 32),Z1659,Z1659⟩,⟨(R u121 Z2550 121),Z6620,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3833⟩,⟨⟨(R u65 Z845 65),(R Z5229 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,Z5747,Z1879,Z1879⟩,⟨Z2837,Z6835,Z2837,Z2837⟩,Z4695⟩⟩,⟨⟨⟨Z164,Z4876,Z164,Z164⟩,⟨(R u54 Z1080 54),Z5393,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2175,(R Z6044 u80 80),Z2175,Z2175⟩,⟨Z3353,Z7267,Z3353,Z3353⟩⟩,⟨⟨Z478,Z5048,Z478,Z478⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5524 u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u126 Z2384 126),Z6360,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3661,Z7703,Z3661,Z3661⟩⟩,⟨⟨Z623,(R Z5151 u114 114),Z623,Z623⟩,⟨Z1723,(R (R Z5637 u32 32) u127 127),Z1723,Z1723⟩,⟨Z2649,Z6688,Z2649,Z2649⟩,(R Z3999 u32 32)⟩,⟨⟨(R Z916 u114 114),(R (R Z5252 u100 100) u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R Z1923 u69 69) u103 103),Z5793,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2897,Z6867,Z2897,Z2897⟩,(R Z4767 u127 127)⟩⟩,⟨⟨⟨Z270,(R Z4902 u127 127),Z270,Z270⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5420,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2214,Z6128,Z2214,Z2214⟩,⟨Z3425,(R Z7440 u80 80),Z3425,Z3425⟩⟩,⟨⟨Z514,Z5078,Z514,Z514⟩,⟨(R u28 Z1396 28),(R Z5573 u114 114),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2417,Z6448,Z2417,Z2417⟩,⟨Z3718,Z7798,Z3718,Z3718⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5172 u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1788,(R Z5669 u100 100),Z1788,Z1788⟩,⟨(R u124 Z2701 124),Z6760,(R u124 Z2701 124),(R u124 Z2701 124)⟩,(R Z4431 u32 32)⟩,⟨⟨Z971,Z5293,Z971,Z971⟩,⟨(R Z1976 u118 118),(R Z5823 u114 114),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2957 121),Z6955,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4831 u32 32),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1000,(R (R Z5340 u32 32) u100 100),Z1000,Z1000⟩,⟨Z2053,(R Z5854 u114 114),Z2053,Z2053⟩,⟨(R u121 Z3060 121),(R Z7073 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4971,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1219,Z5454,Z1219,Z1219⟩,⟨Z2253,Z6240,Z2253,Z2253⟩,⟨Z3517,Z7537,Z3517,Z3517⟩⟩,⟨⟨(R u28 Z554 28),Z5110,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1572,(R Z5600 u32 32),Z1572,Z1572⟩,⟨(R Z2501 u128 128),Z6572,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3780⟩,⟨⟨(R Z779 u32 32),Z5204,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1830,Z5708,Z1830,Z1830⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6807,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,Z4603⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4856,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1047 u23 23),Z5369,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u121 Z2121 121),Z5996,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7219,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z5013,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R Z5505 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6308 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3596,Z7613,Z3596,Z3596⟩⟩,⟨⟨(R Z594 u80 80),(R Z5128 u100 100),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u65 Z1689 65),(R Z5621 u32 32),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z6636,Z2613,Z2613⟩,Z3854⟩,⟨⟨Z877,(R Z5234 u127 127),Z877,Z877⟩,⟨Z1894,Z5758,Z1894,Z1894⟩,⟨(R Z2850 u23 23),Z6849,(R Z2850 u23 23),(R Z2850 u23 23)⟩,(R Z4738 u32 32)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z4884,(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1103,Z5399,Z1103,Z1103⟩,⟨(R Z2185 u122 122),Z6060,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3372,Z7277,Z3372,Z3372⟩⟩,⟨⟨Z482,(R Z5060 u32 32),Z482,Z482⟩,⟨(R u28 Z1347 28),(R (R Z5531 u100 100) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u126 Z2391 126),Z6392,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3674,Z7723,Z3674,Z3674⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5157,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1735,(R (R (R Z5642 u32 32) u114 114) u127 127),Z1735,Z1735⟩,⟨Z2665,Z6708,Z2665,Z2665⟩,Z4103⟩,⟨⟨(R Z938 u23 23),Z5265,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1951,(R Z5802 u114 114),Z1951,Z1951⟩,⟨(R (R Z2925 u118 118) u128 128),Z6876,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩,(R Z4771 u32 32)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z4925 u100 100),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5428,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2222,Z6160,Z2222,Z2222⟩,⟨Z3445,(R Z7461 u80 80),Z3445,Z3445⟩⟩,⟨⟨Z519,Z5083,Z519,Z519⟩,⟨(R (R u28 Z1415 28) u32 32),(R Z5580 u127 127),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2427,Z6468,Z2427,Z2427⟩,⟨Z3733,Z7808,Z3733,Z3733⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5179 u114 114),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R Z5677 u100 100),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u54 Z2723 54),(R Z6780 u80 80),(R u54 Z2723 54),(R u54 Z2723 54)⟩,(R Z4443 u32 32)⟩,⟨⟨Z976,(R Z5300 u114 114),Z976,Z976⟩,⟨(R u7 Z1987 7),Z5828,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),Z6976,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4800 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4808,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z981 28),Z5307,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1996 7),(R Z5836 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3029 57),Z7003,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4939 u32 32),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1203 u23 23) u32 32),(R Z5434 u32 32),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2233,Z6184,Z2233,Z2233⟩,⟨Z3458,(R Z7483 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R Z5089 u32 32),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1461,(R (R Z5588 u32 32) u100 100),Z1461,Z1461⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6488,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3741,Z7824,Z3741,Z3741⟩⟩,⟨⟨(R u7 Z710 7),(R Z5186 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1819,(R (R Z5687 u100 100) u114 114),Z1819,Z1819⟩,⟨Z2761,(R Z6789 u80 80),Z2761,Z2761⟩,(R Z4453 u32 32)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4837 u32 32) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1012,(R Z5345 u32 32),Z1012,Z1012⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z5865 u127 127),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z7154,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4981 u32 32),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,Z5484,Z1235,Z1235⟩,⟨(R u124 Z2274 124),Z6264,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3546,Z7584,Z3546,Z3546⟩⟩,⟨⟨(R u28 Z560 28),(R Z5116 u32 32),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u87 Z1584 87),(R Z5609 u32 32),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2507,Z6592,Z2507,Z2507⟩,Z3791⟩,⟨⟨(R u1 Z814 1),Z5215,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1835,(R Z5732 u114 114),Z1835,Z1835⟩,⟨Z2825,Z6814,Z2825,Z2825⟩,Z4655⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4865,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1058,Z5379,Z1058,Z1058⟩,⟨Z2136,Z6016,Z2136,Z2136⟩,⟨Z3323,Z7244,Z3323,Z3323⟩⟩,⟨⟨Z459,Z5032,Z459,Z459⟩,⟨(R u28 Z1290 28),(R Z5512 u32 32),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2342,(R Z6332 u80 80),Z2342,Z2342⟩,⟨Z3632,Z7627,Z3632,Z3632⟩⟩,⟨⟨Z602,(R Z5135 u100 100),Z602,Z602⟩,⟨(R u65 Z1700 65),(R Z5627 u32 32),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,Z6656,Z2634,Z2634⟩,Z3880⟩,⟨⟨Z895,(R Z5239 u32 32),Z895,Z895⟩,⟨Z1905,(R Z5774 u114 114),Z1905,Z1905⟩,⟨(R u54 Z2879 54),Z6858,(R u54 Z2879 54),(R u54 Z2879 54)⟩,(R Z4755 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4890 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5408,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2190,Z6100,Z2190,Z2190⟩,⟨Z3385,Z7289,Z3385,Z3385⟩⟩,⟨⟨Z488,Z5068,Z488,Z488⟩,⟨Z1384,Z5559,Z1384,Z1384⟩,⟨Z2402,Z6420,Z2402,Z2402⟩,⟨Z3707,Z7777,Z3707,Z3707⟩⟩,⟨⟨Z652,Z5162,Z652,Z652⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5649 u32 32) u127 127),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2672,Z6744,Z2672,Z2672⟩,Z4313⟩,⟨⟨(R u87 Z948 87),Z5282,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1963,(R Z5810 u127 127),Z1963,Z1963⟩,⟨(R u57 Z2945 57),Z6909,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4777⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4819,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z987 28),Z5318,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2038,(R (R Z5842 u114 114) u127 127),Z2038,Z2038⟩,⟨(R u57 Z3033 57),Z7021,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4949,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1207 u23 23) u32 32),(R Z5438 u32 32),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2242,Z6208,Z2242,Z2242⟩,⟨Z3495,Z7497,Z3495,Z3495⟩⟩,⟨⟨Z546,Z5097,Z546,Z546⟩,⟨Z1487,(R (R (R Z5592 u32 32) u100 100) u114 114),Z1487,Z1487⟩,⟨Z2463,Z6508,Z2463,Z2463⟩,⟨Z3759,Z7829,Z3759,Z3759⟩⟩,⟨⟨(R u7 Z719 7),(R Z5195 u32 32),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1823,(R (R Z5695 u100 100) u114 114),Z1823,Z1823⟩,⟨(R Z2770 u118 118),Z6793,(R Z2770 u118 118),(R Z2770 u118 118)⟩,(R (R Z4467 u32 32) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4842 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1020 u92 92),(R Z5349 u32 32),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2083,Z5964,Z2083,Z2083⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7194 u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4985 u32 32) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1253 57),Z5490,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2281,Z6280,Z2281,Z2281⟩,⟨Z3570,Z7601,Z3570,Z3570⟩⟩,⟨⟨(R u28 Z565 28),(R Z5120 u32 32),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z5613 u32 32),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2544 121),Z6608,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3823⟩,⟨⟨(R u1 Z830 1),(R Z5221 u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1839,(R (R Z5742 u114 114) u127 127),Z1839,Z1839⟩,⟨Z2830,Z6831,Z2830,Z2830⟩,(R Z4683 u114 114)⟩⟩,⟨⟨⟨Z161,(R Z4870 u114 114),Z161,Z161⟩,⟨Z1076,Z5386,Z1076,Z1076⟩,⟨(R (R Z2162 u46 46) u58 58),Z6032,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3339,Z7262,Z3339,Z3339⟩⟩,⟨⟨Z472,(R Z5043 u114 114),Z472,Z472⟩,⟨Z1322,(R Z5517 u32 32),Z1322,Z1322⟩,⟨(R u126 Z2377 126),(R Z6348 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3651,Z7656,Z3651,Z3651⟩⟩,⟨⟨Z618,Z5145,Z618,Z618⟩,⟨Z1706,(R (R Z5632 u32 32) u114 114),Z1706,Z1706⟩,⟨Z2643,Z6672,Z2643,Z2643⟩,Z3884⟩,⟨⟨(R Z912 u114 114),(R Z5243 u32 32),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z5787 u127 127),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2888,Z6864,Z2888,Z2888⟩,Z4763⟩⟩,⟨⟨⟨Z267,Z4895,Z267,Z267⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5416 u127 127),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2210,Z6116,Z2210,Z2210⟩,⟨Z3412,Z7388,Z3412,Z3412⟩⟩,⟨⟨Z492,Z5073,Z492,Z492⟩,⟨(R Z1391 u92 92),(R Z5565 u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2409,Z6436,Z2409,Z2409⟩,⟨Z3713,Z7788,Z3713,Z3713⟩⟩,⟨⟨Z663,Z5168,Z663,Z663⟩,⟨Z1773,(R Z5663 u100 100),Z1773,Z1773⟩,⟨Z2685,Z6756,Z2685,Z2685⟩,(R Z4371 u32 32)⟩,⟨⟨(R u87 Z961 87),Z5289,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z1973 u118 118),(R Z5817 u114 114),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2954 121),Z6923,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4783 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4828 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z993,(R Z5327 u32 32),Z993,Z993⟩,⟨Z2047,(R Z5849 u127 127),Z2047,Z2047⟩,⟨(R u124 (R u121 Z3048 121) 124),(R Z7038 u80 80),(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4966 u32 32),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u87 Z1213 87),(R Z5447 u100 100),(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨Z2247,Z6224,Z2247,Z2247⟩,⟨Z3503,Z7519,Z3503,Z3503⟩⟩,⟨⟨Z551,(R Z5103 u100 100),Z551,Z551⟩,⟨Z1553,(R (R (R Z5597 u32 32) u100 100) u127 127),Z1553,Z1553⟩,⟨Z2481,Z6524,Z2481,Z2481⟩,⟨Z3764,Z7845,Z3764,Z3764⟩⟩,⟨⟨(R u7 Z725 7),Z5200,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1827,(R Z5702 u100 100),Z1827,Z1827⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6801,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z4571⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4849,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,(R Z5359 u100 100),Z1032,Z1032⟩,⟨(R u121 Z2115 121),Z5980,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7200 u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4990 u32 32) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),Z5499,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2295,(R Z6296 u80 80),Z2295,Z2295⟩,⟨Z3583,Z7607,Z3583,Z3583⟩⟩,⟨⟨Z581,(R Z5124 u32 32),Z581,Z581⟩,⟨(R u1 Z1663 1),(R Z5618 u32 32),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),Z6624,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3835⟩,⟨⟨(R u65 Z847 65),Z5230,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1885,(R Z5751 u127 127),Z1885,Z1885⟩,⟨Z2839,Z6836,Z2839,Z2839⟩,(R Z4707 u127 127)⟩⟩,⟨⟨⟨Z166,(R Z4877 u114 114),Z166,Z166⟩,⟨Z1082,Z5394,Z1082,Z1082⟩,⟨Z2177,Z6048,Z2177,Z2177⟩,⟨Z3355,Z7269,Z3355,Z3355⟩⟩,⟨⟨Z479,(R Z5050 u127 127),Z479,Z479⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5525 u100 100),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u126 Z2386 126),Z6368,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3663,Z7705,Z3663,Z3663⟩⟩,⟨⟨Z625,Z5152,Z625,Z625⟩,⟨Z1724,(R (R Z5638 u32 32) u114 114),Z1724,Z1724⟩,⟨Z2660,Z6696,Z2660,Z2660⟩,Z4031⟩,⟨⟨Z917,(R Z5255 u100 100),Z917,Z917⟩,⟨Z1924,(R Z5796 u114 114),Z1924,Z1924⟩,⟨Z2910,Z6868,Z2910,Z2910⟩,Z4768⟩⟩,⟨⟨⟨Z271,(R Z4908 u32 32),Z271,Z271⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5423,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2217,Z6136,Z2217,Z2217⟩,⟨Z3427,(R Z7456 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z515,Z5079,Z515,Z515⟩,⟨(R u28 Z1397 28),(R Z5574 u114 114),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2423,Z6452,Z2423,Z2423⟩,⟨Z3719,Z7799,Z3719,Z3719⟩⟩,⟨⟨Z683,Z5173,Z683,Z683⟩,⟨Z1790,(R Z5672 u100 100),Z1790,Z1790⟩,⟨(R u124 Z2710 124),Z6761,(R u124 Z2710 124),(R u124 Z2710 124)⟩,(R Z4435 u32 32)⟩,⟨⟨(R u28 Z972 28),Z5294,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1981 7),(R Z5824 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2958 121),Z6967,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4793 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4832 u32 32) u114 114),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1003,(R Z5341 u32 32),Z1003,Z1003⟩,⟨Z2054,(R Z5857 u114 114),Z2054,Z2054⟩,⟨(R u124 Z3105 124),(R Z7077 u80 80),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u7 Z344 7),Z4975,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1221,(R Z5458 u114 114),Z1221,Z1221⟩,⟨Z2255,Z6244,Z2255,Z2255⟩,⟨Z3519,Z7548,Z3519,Z3519⟩⟩,⟨⟨Z555,Z5111,Z555,Z555⟩,⟨(R (R Z1574 u23 23) u32 32),(R Z5601 u32 32),(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6576,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3782⟩,⟨⟨Z780,Z5205,Z780,Z780⟩,⟨Z1831,Z5714,Z1831,Z1831⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6809,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,(R Z4619 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4859,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1049 u23 23),Z5370,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u121 Z2123 121),Z6000,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3318,Z7220,Z3318,Z3318⟩⟩,⟨⟨Z440,(R Z5015 u114 114),Z440,Z440⟩,⟨(R u121 Z1277 121),(R Z5507 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6316 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3609,Z7614,Z3609,Z3609⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z5130 u100 100),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u65 Z1692 65),(R Z5622 u32 32),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2619,Z6640,Z2619,Z2619⟩,Z3861⟩,⟨⟨Z879,(R (R Z5235 u32 32) u100 100),Z879,Z879⟩,⟨Z1895,Z5764,Z1895,Z1895⟩,⟨(R u87 Z2855 87),Z6851,(R u87 Z2855 87),(R u87 Z2855 87)⟩,Z4743⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z4885,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨Z1108,Z5400,Z1108,Z1108⟩,⟨(R Z2186 u122 122),Z6068,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3373,Z7283,Z3373,Z3373⟩⟩,⟨⟨Z483,(R Z5061 u100 100),Z483,Z483⟩,⟨(R u28 Z1349 28),Z5539,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u126 Z2393 126),Z6400,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3675,Z7769,Z3675,Z3675⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5158,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1743,(R Z5643 u32 32),Z1743,Z1743⟩,⟨Z2666,Z6712,Z2666,Z2666⟩,(R Z4139 u32 32)⟩,⟨⟨(R Z940 u23 23),(R Z5271 u114 114),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1952,(R Z5803 u114 114),Z1952,Z1952⟩,⟨(R (R Z2926 u118 118) u128 128),Z6878,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩,(R Z4772 u100 100)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z4931 u114 114),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u87 Z1177 87),(R Z5430 u127 127),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2223,Z6168,Z2223,Z2223⟩,⟨Z3446,(R Z7466 u80 80),Z3446,Z3446⟩⟩,⟨⟨Z523,Z5084,Z523,Z523⟩,⟨(R (R (R u28 Z1417 28) u32 32) u60 60),Z5581,(R (R (R u28 Z1417 28) u32 32) u60 60),(R (R (R u28 Z1417 28) u32 32) u60 60)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6472,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3735,Z7809,Z3735,Z3735⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5180 u114 114),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R Z5679 u100 100) u127 127),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u54 Z2729 54),(R Z6784 u80 80),(R u54 Z2729 54),(R u54 Z2729 54)⟩,(R (R Z4445 u32 32) u114 114)⟩,⟨⟨Z977,(R (R Z5302 u114 114) u127 127),Z977,Z977⟩,⟨(R u7 Z1990 7),Z5829,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),Z6978,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4801 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4809,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z982,(R Z5309 u127 127),Z982,Z982⟩,⟨(R u7 Z1997 7),(R Z5838 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3030 57),Z7005,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4944,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1204 u23 23) u32 32),(R Z5435 u32 32),(R (R Z1204 u23 23) u32 32),(R (R Z1204 u23 23) u32 32)⟩,⟨Z2236,Z6188,Z2236,Z2236⟩,⟨Z3469,(R Z7484 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R Z543 u67 67),(R Z5090 u100 100),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5589 u32 32) u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2454,Z6492,Z2454,Z2454⟩,⟨Z3754,Z7825,Z3754,Z3754⟩⟩,⟨⟨(R u7 Z713 7),Z5187,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1820,(R Z5690 u100 100),Z1820,Z1820⟩,⟨Z2764,(R Z6790 u80 80),Z2764,Z2764⟩,(R Z4455 u32 32)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4838 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1015,(R (R Z5346 u32 32) u114 114),Z1015,Z1015⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z5870 u127 127),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),Z7163,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4982 u32 32),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1239 57),(R Z5487 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2275,Z6268,Z2275,Z2275⟩,⟨Z3547,Z7586,Z3547,Z3547⟩⟩,⟨⟨(R u28 Z562 28),(R Z5117 u32 32),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5610 u32 32),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u57 Z2509 57),Z6596,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3792⟩,⟨⟨(R u1 Z817 1),(R Z5216 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1836,Z5735,Z1836,Z1836⟩,⟨Z2826,Z6816,Z2826,Z2826⟩,(R Z4671 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4867 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u87 Z1064 87),Z5382,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6020,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3325,Z7246,Z3325,Z3325⟩⟩,⟨⟨Z461,(R Z5036 u114 114),Z461,Z461⟩,⟨(R u28 Z1291 28),(R Z5513 u32 32),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2344,(R Z6336 u80 80),Z2344,Z2344⟩,⟨Z3642,Z7629,Z3642,Z3642⟩⟩,⟨⟨Z606,(R (R Z5137 u100 100) u127 127),Z606,Z606⟩,⟨(R u65 Z1701 65),(R Z5628 u32 32),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2635,Z6660,Z2635,Z2635⟩,Z3881⟩,⟨⟨Z901,(R Z5240 u32 32),Z901,Z901⟩,⟨Z1914,(R Z5775 u114 114),Z1914,Z1914⟩,⟨(R u54 Z2881 54),Z6859,(R u54 Z2881 54),(R u54 Z2881 54)⟩,(R Z4756 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4891 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5411 u127 127),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2193,Z6104,Z2193,Z2193⟩,⟨Z3386,Z7328,Z3386,Z3386⟩⟩,⟨⟨Z489,Z5069,Z489,Z489⟩,⟨(R Z1388 u92 92),Z5561,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2404,Z6424,Z2404,Z2404⟩,⟨Z3708,Z7778,Z3708,Z3708⟩⟩,⟨⟨Z653,(R Z5164 u127 127),Z653,Z653⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5651 u32 32) u127 127),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2676,(R Z6749 u80 80),Z2676,Z2676⟩,(R Z4317 u32 32)⟩,⟨⟨(R u87 Z950 87),(R Z5286 u114 114),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1965,Z5811,Z1965,Z1965⟩,⟨(R u57 Z2946 57),Z6914,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4778 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z988 28),(R Z5321 u114 114),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2041,Z5844,Z2041,Z2041⟩,⟨(R u57 Z3034 57),Z7024,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4953 u32 32),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u87 Z1209 87),(R Z5439 u32 32),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2243,Z6212,Z2243,Z2243⟩,⟨Z3498,Z7499,Z3498,Z3498⟩⟩,⟨⟨Z547,Z5098,Z547,Z547⟩,⟨(R Z1495 u94 94),(R (R Z5593 u32 32) u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2472,Z6512,Z2472,Z2472⟩,⟨Z3760,Z7830,Z3760,Z3760⟩⟩,⟨⟨(R u7 Z720 7),(R Z5196 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1824,(R Z5698 u100 100),Z1824,Z1824⟩,⟨Z2771,Z6795,Z2771,Z2771⟩,(R Z4495 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4843 u100 100) u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1021 u92 92),(R (R Z5351 u32 32) u127 127),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u57 Z2086 57),Z5968,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3198 126),(R Z7195 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4986 u32 32),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1254 57),Z5491,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u124 Z2284 124),Z6284,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3575,Z7602,Z3575,Z3575⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z5121 u32 32) u114 114),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5614 u32 32),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2547 121),Z6612,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3824⟩,⟨⟨(R u65 Z840 65),(R Z5222 u32 32),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1842,Z5743,Z1842,Z1842⟩,⟨Z2833,Z6832,Z2833,Z2833⟩,(R (R Z4691 u114 114) u127 127)⟩⟩,⟨⟨⟨Z162,Z4873,Z162,Z162⟩,⟨Z1077,Z5387,Z1077,Z1077⟩,⟨Z2164,Z6036,Z2164,Z2164⟩,⟨Z3351,Z7263,Z3351,Z3351⟩⟩,⟨⟨Z473,(R Z5044 u114 114),Z473,Z473⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5518 u32 32),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u126 Z2380 126),Z6352,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3653,Z7678,Z3653,Z3653⟩⟩,⟨⟨Z620,Z5148,Z620,Z620⟩,⟨Z1712,(R Z5633 u32 32),Z1712,Z1712⟩,⟨Z2645,Z6680,Z2645,Z2645⟩,Z3885⟩,⟨⟨(R Z913 u114 114),(R Z5244 u32 32),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z5790 u114 114),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u54 Z2890 54),Z6865,(R u54 Z2890 54),(R u54 Z2890 54)⟩,Z4764⟩⟩,⟨⟨⟨Z268,Z4898,Z268,Z268⟩,⟨(R u87 (R u71 Z1165 71) 87),(R Z5418 u32 32),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2212,Z6120,Z2212,Z2212⟩,⟨Z3413,(R Z7419 u80 80),Z3413,Z3413⟩⟩,⟨⟨Z493,(R Z5075 u32 32),Z493,Z493⟩,⟨(R Z1392 u92 92),Z5569,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2413,Z6440,Z2413,Z2413⟩,⟨Z3715,Z7791,Z3715,Z3715⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5169,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1779,(R Z5665 u100 100),Z1779,Z1779⟩,⟨(R u124 Z2697 124),Z6757,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z4405⟩,⟨⟨(R Z967 u67 67),(R Z5291 u127 127),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R Z1974 u118 118),Z5818,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2955 121),Z6929,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4786 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4829 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z997,Z5336,Z997,Z997⟩,⟨Z2048,(R Z5851 u127 127),Z2048,Z2048⟩,⟨(R u121 Z3058 121),Z7044,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4967 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u87 Z1215 87),(R (R Z5448 u100 100) u114 114),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2249,Z6232,Z2249,Z2249⟩,⟨Z3505,Z7520,Z3505,Z3505⟩⟩,⟨⟨(R u28 Z552 28),Z5105,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1566,(R Z5598 u32 32),Z1566,Z1566⟩,⟨Z2485,Z6528,Z2485,Z2485⟩,⟨Z3773,Z7850,Z3773,Z3773⟩⟩,⟨⟨Z762,Z5201,Z762,Z762⟩,⟨Z1828,(R (R Z5704 u100 100) u127 127),Z1828,Z1828⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6802,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z4591⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4852,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1044 u23 23),(R Z5360 u100 100),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u121 Z2117 121),Z5984,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7202,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4994 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R Z5502 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2310,(R Z6300 u80 80),Z2310,Z2310⟩,⟨Z3585,Z7608,Z3585,Z3585⟩⟩,⟨⟨Z587,(R (R Z5126 u32 32) u127 127),Z587,Z587⟩,⟨(R u1 Z1666 1),(R (R Z5619 u32 32) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2556 u114 114),Z6628,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3839⟩,⟨⟨(R u65 Z849 65),Z5231,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,Z5754,Z1888,Z1888⟩,⟨(R Z2848 u23 23),Z6837,(R Z2848 u23 23),(R Z2848 u23 23)⟩,Z4709⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),(R Z4882 u127 127),(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,⟨Z1088,(R Z5397 u114 114),Z1088,Z1088⟩,⟨Z2180,Z6052,Z2180,Z2180⟩,⟨Z3357,Z7273,Z3357,Z3357⟩⟩,⟨⟨Z480,(R Z5053 u127 127),Z480,Z480⟩,⟨Z1341,(R Z5527 u100 100),Z1341,Z1341⟩,⟨(R u126 Z2388 126),Z6376,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3668,Z7707,Z3668,Z3668⟩⟩,⟨⟨Z631,Z5154,Z631,Z631⟩,⟨Z1726,(R (R Z5639 u32 32) u114 114),Z1726,Z1726⟩,⟨Z2661,Z6700,Z2661,Z2661⟩,(R Z4069 u32 32)⟩,⟨⟨Z926,(R Z5262 u114 114),Z926,Z926⟩,⟨Z1928,Z5797,Z1928,Z1928⟩,⟨Z2914,Z6874,Z2914,Z2914⟩,Z4769⟩⟩,⟨⟨⟨Z292,Z4918,Z292,Z292⟩,⟨(R u87 (R u71 Z1172 71) 87),Z5426,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2219,Z6144,Z2219,Z2219⟩,⟨Z3428,(R Z7457 u80 80),Z3428,Z3428⟩⟩,⟨⟨Z517,Z5080,Z517,Z517⟩,⟨(R u28 Z1402 28),Z5577,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2425,Z6460,Z2425,Z2425⟩,⟨Z3721,Z7800,Z3721,Z3721⟩⟩,⟨⟨Z685,Z5174,Z685,Z685⟩,⟨Z1791,(R Z5673 u100 100),Z1791,Z1791⟩,⟨(R (R Z2715 u100 100) u114 114),Z6762,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,(R Z4437 u32 32)⟩,⟨⟨Z973,Z5295,Z973,Z973⟩,⟨(R u7 Z1984 7),(R Z5825 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2959 121),Z6968,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4795⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4833 u32 32),Z35,Z35⟩,⟨Z1006,(R Z5342 u32 32),Z1006,Z1006⟩,⟨Z2055,(R (R Z5859 u114 114) u127 127),Z2055,Z2055⟩,⟨(R (R u124 (R Z3118 u122 122) 124) u128 128),(R Z7080 u80 80),(R (R u124 (R Z3118 u122 122) 124) u128 128),(R (R u124 (R Z3118 u122 122) 124) u128 128)⟩⟩,⟨⟨Z387,Z4976,Z387,Z387⟩,⟨Z1223,Z5461,Z1223,Z1223⟩,⟨Z2257,Z6248,Z2257,Z2257⟩,⟨Z3521,Z7549,Z3521,Z3521⟩⟩,⟨⟨(R u28 Z556 28),Z5112,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R Z1577 u23 23) u32 32),(R (R Z5602 u32 32) u114 114),(R (R Z1577 u23 23) u32 32),(R (R Z1577 u23 23) u32 32)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6580,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3784⟩,⟨⟨(R Z782 u32 32),(R Z5207 u127 127),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1832,(R Z5719 u114 114),Z1832,Z1832⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6810,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4631⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4860,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1051 87),Z5374,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u121 Z2125 121),Z6004,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3319,Z7223,Z3319,Z3319⟩⟩,⟨⟨Z452,Z5018,Z452,Z452⟩,⟨(R u121 Z1279 121),(R (R Z5509 u32 32) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6320 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3610,Z7616,Z3610,Z3610⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R Z5131 u100 100),(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u65 Z1694 65),(R (R Z5624 u32 32) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2620,Z6644,Z2620,Z2620⟩,Z3866⟩,⟨⟨Z882,(R Z5236 u32 32),Z882,Z882⟩,⟨Z1897,Z5765,Z1897,Z1897⟩,⟨(R u87 Z2858 87),Z6852,(R u87 Z2858 87),(R u87 Z2858 87)⟩,(R Z4745 u114 114)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u100 100),Z4886,(R (R (R Z192 u67 67) u72 72) u100 100),(R (R (R Z192 u67 67) u72 72) u100 100)⟩,⟨Z1114,(R Z5404 u114 114),Z1114,Z1114⟩,⟨(R Z2187 u122 122),Z6076,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3375,Z7285,Z3375,Z3375⟩⟩,⟨⟨Z484,Z5064,Z484,Z484⟩,⟨(R u28 Z1350 28),Z5548,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u126 Z2394 126),Z6404,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3689,Z7771,Z3689,Z3689⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5159 u114 114),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1756,(R Z5644 u32 32),Z1756,Z1756⟩,⟨Z2667,Z6731,Z2667,Z2667⟩,Z4173⟩,⟨⟨(R Z942 u23 23),Z5273,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1954,(R Z5804 u114 114),Z1954,Z1954⟩,⟨(R (R Z2928 u118 118) u128 128),Z6879,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,Z4773⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z4932,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1182,(R (R Z5431 u32 32) u100 100),Z1182,Z1182⟩,⟨Z2224,Z6172,Z2224,Z2224⟩,⟨Z3452,(R Z7469 u80 80),Z3452,Z3452⟩⟩,⟨⟨Z529,Z5085,Z529,Z529⟩,⟨(R (R u28 Z1418 28) u60 60),(R Z5583 u127 127),(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6476,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3737,Z7810,Z3737,Z3737⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5182 u114 114) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5680 u100 100),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2735,(R Z6785 u80 80),Z2735,Z2735⟩,(R (R Z4447 u32 32) u114 114)⟩,⟨⟨(R u28 Z978 28),Z5303,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1992 7),(R Z5831 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),Z6979,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4802⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29215 ok29215)
