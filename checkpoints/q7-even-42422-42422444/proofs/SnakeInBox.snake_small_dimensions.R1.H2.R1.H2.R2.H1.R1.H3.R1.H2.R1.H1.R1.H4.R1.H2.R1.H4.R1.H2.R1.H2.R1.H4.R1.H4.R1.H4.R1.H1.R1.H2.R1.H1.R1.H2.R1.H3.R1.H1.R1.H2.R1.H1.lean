import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s44934 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277145) (lf 972874283515314224) (lf 90117)) (node (lf 1351717) (lf 8486340035802906968104) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 8634085132875273601078) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 9150666050922397696102) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 221195) (lf 11275395112) (lf 221195) (lf 221195)) (node (lf 7046832169) (lf 7084369473998944649260) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082885) (lf 7822338327135587500096) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438324303) (lf 1130522263792844822) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14161191059) (lf 7527028272577902870556) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446953) (lf 819754096684089396) (lf 62126769446953) (lf 62126769446953)) (node (lf 12544182333624451366932) (lf 126458199326806) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7986667575) (lf 1130525565414785092) (lf 7986667575) (lf 7986667575))) (node (node (lf 102815008792731) (lf 9150503880653881835548) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653868811560468630) (lf 9150666023434607001652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794653) (lf 8486511196778003169364) (lf 794653) (lf 794653)) (node (lf 3244315) (lf 7231799298206673846292) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597573) (lf 3457383) (lf 972888577166475338) (lf 1597573)) (node (lf 95119098552453) (lf 11275026472) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026937276964839618) (lf 7896071256936496496698) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9076870067985174806694) (lf 1130512367248523272) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 774704907479523460) (lf 864791193073483830) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 90067113590792198824411146) (lf 8633941012189639344172) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 8265105220901695832128) (lf 5302214727) (lf 5302214727)) (node (lf 1974385) (lf 1130534358689366042) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283283) (lf 98966515908636) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607889) (lf 112162266251316) (lf 132504104607889) (lf 132504104607889)) (node (lf 103367511432038939215151174) (lf 15033417824) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056429) (lf 134704670769240) (lf 2056429) (lf 2056429))) (node (node (lf 86321998758028) (lf 1116978477548650524) (lf 86321998758028) (lf 86321998758028)) (node (lf 1414164371814629418) (lf 864791190053584950) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105785658223678075989245982) (lf 1026938369496268886) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309867) (lf 7231817313704694988822) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483200005) (lf 3457393) (lf 2483200005) (lf 2483200005)) (node (lf 88858040197222780681601030) (lf 8634040089182418419752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023109831) (lf 9150539925943575281722) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 1130507969470382092) (lf 1925227) (lf 1925227))) (node (node (lf 81605370723245044590002182) (lf 1053944576446644282) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 8265105209906579554348) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 8634103152771341254720) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974947) (lf 1130517866820010022) (lf 974947) (lf 974947))) (node (node (lf 10256777044239291965446) (lf 8412535038512355262492) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12282388643) (lf 954862083089530932) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061472918) (lf 8486457149184428113996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293443) (lf 5534689831825006821388) (lf 3293443) (lf 3293443))) (node (node (lf 14966579351) (lf 774711500924616744) (lf 14966579351) (lf 14966579351)) (node (lf 34638576148527) (lf 12214845494) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709958062288) (lf 1080987063388209242) (lf 123709958062288) (lf 123709958062288)) (node (lf 3162431) (lf 7969930273233320935450) (lf 3162431) (lf 3162431)))) (node (node (node (lf 319495) (lf 3408255) (lf 319495) (lf 319495)) (node (lf 2751782949) (lf 8855491090059883266088) (lf 2751782949) (lf 2751782949)) (node (lf 113813212455107) (lf 8855491099955487916090) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906726093) (lf 1130512368053829652) (lf 15906726093) (lf 15906726093))) (node (node (lf 1187981) (lf 126452897726554) (lf 1187981) (lf 1187981)) (node (lf 3288719403) (lf 9150620983040286703660) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069898670224) (lf 126457528238156) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1859763) (lf 1130512369932877872) (lf 1859763) (lf 1859763))) (node (node (lf 1777813) (lf 9150449837458353291292) (lf 1777813) (lf 1777813)) (node (lf 4228309015) (lf 1116991671688183860) (lf 4228309015) (lf 4228309015)) (node (lf 15101272277) (lf 8855446073854818779212) (lf 15101272277) (lf 15101272277)) (node (lf 3211535) (lf 675616916899020812) (lf 3211535) (lf 3211535))) (node (node (lf 1843393) (lf 8633886966795087544360) (lf 1843393) (lf 1843393)) (node (lf 105565935550622) (lf 954863185017077814) (lf 105565935550622) (lf 105565935550622)) (node (lf 1603338648727339076) (lf 136347898544218) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3260743) (lf 7969930278730879074340) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286727) (lf 3490139) (lf 8191291221909447508030) (lf 286727)) (node (lf 55528894308389) (lf 7527136365566029725736) (lf 55528894308389) (lf 55528894308389)) (node (lf 8338874188302428700867) (lf 8634103147273783115830) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526599) (lf 1080992561886003306) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 24740152582149) (lf 864785690750451719) (lf 24740152582149) (lf 24740152582149)) (node (lf 92919941079177) (lf 8633895976193365557292) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724033677) (lf 9150503900445091135552) (lf 114912724033677) (lf 114912724033677)) (node (lf 110621361578709332299202606) (lf 1130493676758532122) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12013756563) (lf 8412471988117571960860) (lf 12013756563) (lf 12013756563)) (node (lf 91882494649641645491191824) (lf 8633913994989921583156) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1098997070630109380) (lf 15033172058) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16577781975) (lf 1130525565549002822) (lf 16577781975) (lf 16577781975))) (node (node (lf 86871888846994) (lf 8412670146501176623132) (lf 86871888846994) (lf 86871888846994)) (node (lf 4362526761) (lf 7527109351664846848054) (lf 4362526761) (lf 4362526761)) (node (lf 1826911) (lf 1008922873220038740) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 792714905257377812) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3342697) (lf 972891875701358672) (lf 1335443)) (node (lf 125905424130181) (lf 131952670539816) (lf 125905424130181) (lf 125905424130181)) (node (lf 8412670172895966150788) (lf 9150449853951027707962) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642343) (lf 1130525561388253192) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 918828892453707908) (lf 954863185621057590) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 102815948431523) (lf 116559775957036) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731143) (lf 1008911876090445888) (lf 7449731143) (lf 7449731143)) (node (lf 62129454063665) (lf 1130507971080994852) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14295408773) (lf 8264952078723155656732) (lf 14295408773) (lf 14295408773)) (node (lf 1080969475564863632) (lf 123157382692916) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 135804250415303) (lf 15301853284) (lf 135804250415303) (lf 135804250415303)) (node (lf 1720444884563640414) (lf 1130534363252768862) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6375596059) (lf 8634085118581622439964) (lf 6375596059) (lf 6375596059)) (node (lf 105015911276715) (lf 8633941017687197483062) (lf 105015911276715) (lf 105015911276715)) (node (lf 1008928926440472734) (lf 117656200626262) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244337) (lf 8191210135125922136086) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000343173) (lf 3424627) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 1035920280117788712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575865442438) (lf 1008908577555562554) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1630363545429098538) (lf 1130517865075179532) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1302663) (lf 1116998269764829248) (lf 1302663) (lf 1302663)) (node (lf 97318390292645) (lf 1008900880974168108) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502292496) (lf 9150620994035402981440) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023669) (lf 1130534359494672422) (lf 2023669) (lf 2023669))) (node (node (lf 12282224791) (lf 7084387479601361141788) (lf 12282224791) (lf 12282224791)) (node (lf 1482805) (lf 8855392017465150701620) (lf 1482805) (lf 1482805)) (node (lf 66526426882133) (lf 963882476483821644) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178761) (lf 6272559594774731063308) (lf 3178761) (lf 3178761))) (node (node (lf 15100797085) (lf 8855211866882985787432) (lf 15100797085) (lf 15100797085)) (node (lf 69823216672815) (lf 8265060179407863906358) (lf 69823216672815) (lf 69823216672815)) (node (lf 7181492323) (lf 1053967664244621402) (lf 7181492323) (lf 7181492323)) (node (lf 3309887) (lf 1071941381092343834) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1368199) (lf 3539327) (lf 1368199) (lf 1368199)) (node (lf 26940786663433) (lf 1080956278002286632) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053955576194228418) (lf 1116994970625966138) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 16175177901) (lf 1130525562193559572) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879456905) (lf 9060728922) (lf 11879456905) (lf 11879456905)) (node (lf 3154468903) (lf 1080958477025542188) (lf 3154468903) (lf 3154468903)) (node (lf 5704933395) (lf 117661971955796) (lf 5704933395) (lf 5704933395)) (node (lf 2007269) (lf 1130525564072607792) (lf 2007269) (lf 2007269))) (node (node (lf 1269787) (lf 10469720092) (lf 1269787) (lf 1269787)) (node (lf 65425170161703) (lf 8634085131775761973300) (lf 65425170161703) (lf 65425170161703)) (node (lf 6376087635) (lf 1035940072937799756) (lf 6376087635) (lf 6376087635)) (node (lf 3326223) (lf 7969759128750899150860) (lf 3326223) (lf 3326223))) (node (node (lf 2885984291) (lf 7084369471799921393704) (lf 2885984291) (lf 2885984291)) (node (lf 175926223028272) (lf 8634040096878999814198) (lf 175926223028272) (lf 175926223028272)) (node (lf 1603338648727093284) (lf 9150621011627589025888) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3244363) (lf 792724800862027814) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548875) (lf 3514795) (lf 909834883848290372) (lf 548875)) (node (lf 88255274378863047984037892) (lf 8265006128515753967656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940561512599404548) (lf 1035927978309894198) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 135805726941351) (lf 1130484879457419272) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81000834017446539126980612) (lf 94567060717612) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96768366002340) (lf 7527109346167288709164) (lf 96768366002340) (lf 96768366002340)) (node (lf 1062963875027697804) (lf 8265096213702441074752) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132507192058063) (lf 1130507970409906202) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 46732801187861) (lf 7527046286976412385308) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318390276241) (lf 7822284277342989189172) (lf 97318390276241) (lf 97318390276241)) (node (lf 1098997070629994644) (lf 16107044954) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 8121147481) (lf 1130522267282505802) (lf 8121147481) (lf 8121147481))) (node (node (lf 1286173) (lf 954848891365916700) (lf 1286173) (lf 1286173)) (node (lf 8120705077) (lf 8486340043499488362550) (lf 8120705077) (lf 8120705077)) (node (lf 53332690001951) (lf 9150621005030519259220) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227943) (lf 7969876226739257507860) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3162479) (lf 1071975465952804952) (lf 1089541)) (node (lf 125906229436549) (lf 918826689000734760) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027664488512300269574) (lf 126456320278586) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129454227497) (lf 1103463281961631756) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 385041) (lf 1053942375476805639) (lf 385041) (lf 385041)) (node (lf 1053944578930204834) (lf 128654404042796) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14966989007) (lf 1116998268757950528) (lf 14966989007) (lf 14966989007)) (node (lf 1657386792259289136) (lf 1103500666968145956) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 117110136348821) (lf 9150395794262824747036) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959857203) (lf 131953475846196) (lf 3959857203) (lf 3959857203)) (node (lf 118211661586583) (lf 15436071014) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162371) (lf 6493992579054663139336) (lf 3162371) (lf 3162371))) (node (node (lf 1302683) (lf 8855464061865049227292) (lf 1302683) (lf 1302683)) (node (lf 1126004372998078618) (lf 116560447045686) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122609909481630) (lf 1008923972731666518) (lf 122609909481630) (lf 122609909481630)) (node (lf 3391797) (lf 936831192845123606) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298467) (lf 92367433187368) (lf 127005875298467) (lf 127005875298467)) (node (lf 50032947060803) (lf 1080966172667232314) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407411765419) (lf 137998105378828) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187857) (lf 15436144742) (lf 1187857) (lf 1187857)) (node (lf 97318390243469) (lf 94566456442924) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573325) (lf 1053947874377547840) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056439) (lf 1130512369530224682) (lf 2056439) (lf 2056439))) (node (node (lf 7896026205551422750854) (lf 837755301054070812) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 99517816152213) (lf 8265105214304626065460) (lf 99517816152213) (lf 99517816152213)) (node (lf 1549304248956297302) (lf 1026932871938129996) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3293449) (lf 7305577262904345001996) (lf 3293449) (lf 3293449))) (node (node (lf 1286289) (lf 7084360464600666636328) (lf 1286289) (lf 1286289)) (node (lf 96114251522628260181950494) (lf 918834387998048310) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789603) (lf 1053968763756265562) (lf 15369789603) (lf 15369789603)) (node (lf 3522881) (lf 765702103586127908) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1188959098322862084) (lf 10470088732) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 57727112241161) (lf 98967589650476) (lf 57727112241161) (lf 57727112241161)) (node (lf 128656552321218) (lf 12885639232) (lf 128656552321218) (lf 128656552321218)) (node (lf 8855504637150434525356) (lf 1130494776001740822) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14027202705) (lf 1080992560946429959) (lf 14027202705) (lf 14027202705)) (node (lf 7449468967) (lf 100067638165556) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 126458065109076) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 1130512370872401982) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738724379) (lf 131951865233436) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802505322663) (lf 8634103146174271488052) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909840411) (lf 1008922871206723668) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 7231979437793722482700) (lf 3162391) (lf 3162391))) (node (node (lf 12013838499) (lf 7896026211044618059816) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 1026920777310224438) (lf 4765294659) (lf 4765294659)) (node (lf 1099008066820260004) (lf 1053965466563592288) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3178833) (lf 8781505956480817807402) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 8781623064364780814404) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 864783495888109608) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377247941) (lf 1080963974583681078) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846502) (lf 1130494775062216712) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 95118293049477) (lf 954862086109429812) (lf 95118293049477) (lf 95118293049477)) (node (lf 1400875) (lf 105564659515436) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 8855392024062220468288) (lf 5436465227) (lf 5436465227)) (node (lf 1080995317913796814) (lf 1130517866014703642) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12147925139) (lf 8412490002516081475612) (lf 12147925139) (lf 12147925139)) (node (lf 132503030833297) (lf 8412580087702768582708) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106488855) (lf 126458870415456) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905708437720) (lf 1130525566220091472) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10537361557) (lf 1008892084881145884) (lf 10537361557) (lf 10537361557)) (node (lf 1405189058732671016) (lf 105565330604086) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 69825364451407) (lf 1053958869493825620) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162411) (lf 8191291198819703324692) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (node (lf 8412526037914533249156) (lf 8265096200508301541416) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821735768159698950) (lf 8486421110491804434490) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282160193960349040680) (lf 1130493675819008012) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 253959) (lf 100064014286859) (lf 253959) (lf 253959)) (node (lf 128655344099490) (lf 918828890439909420) (lf 128655344099490) (lf 128655344099490)) (node (lf 16040714443) (lf 8634085138372831739968) (lf 16040714443) (lf 16040714443)) (node (lf 132507124990128) (lf 1130500274633703462) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10256632915856606773254) (lf 7527091322972686172188) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550840499) (lf 918833286070501428) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061571270) (lf 16107159664) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227907) (lf 792708308187611144) (lf 3227907) (lf 3227907))) (node (node (lf 10671579287) (lf 6641602578033813061672) (lf 10671579287) (lf 10671579287)) (node (lf 1564735) (lf 125356540198966) (lf 1564735) (lf 1564735)) (node (lf 123710025179345) (lf 1080981566769725526) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359035) (lf 7231979445490303877146) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981128999046) (lf 9150611973642008690728) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 99739700883462732043010058) (lf 1026922978078392378) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9224435015574619766954) (lf 1130494775867523092) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 3288473609) (lf 1008918475777507404) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693907620) (lf 8634103141776224976940) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709085556881) (lf 116561923440716) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056419) (lf 1130525563669954602) (lf 2056419) (lf 2056419))) (node (node (lf 1237129) (lf 7896071240443822080028) (lf 1237129) (lf 1237129)) (node (lf 134152566636692) (lf 1026919677798596660) (lf 134152566636692) (lf 134152566636692)) (node (lf 136904298930391) (lf 112158642487372) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244301) (lf 8191020978444014092300) (lf 3244301) (lf 3244301))) (node (node (lf 15100780689) (lf 7896017203845363302440) (lf 15100780689) (lf 15100780689)) (node (lf 105015911309471) (lf 8486457137089800208438) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772442819) (lf 1080992560946430042) (lf 15772442819) (lf 15772442819)) (node (lf 3227973) (lf 7969849213937586257956) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11342520453) (lf 774711497837576203) (lf 11342520453) (lf 11342520453)) (node (lf 2751766537) (lf 8633886968994110799916) (lf 2751766537) (lf 2751766537)) (node (lf 5436448843) (lf 128655746220096) (lf 5436448843) (lf 5436448843)) (node (lf 69826572574823) (lf 1130511268676403222) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1812127763) (lf 6715371533333206204444) (lf 1812127763) (lf 1812127763)) (node (lf 35737416605737) (lf 8264961099116549947444) (lf 35737416605737) (lf 35737416605737)) (node (lf 963886882651390098) (lf 14228111444) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 8523800663) (lf 1130525565012131902) (lf 8523800663) (lf 8523800663))) (node (node (lf 85232590957989897477251082) (lf 8265060165114212745244) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1107989974220161190) (lf 9150620987438333214772) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 745549) (lf 1080980466318393428) (lf 745549) (lf 745549)) (node (lf 3293463) (lf 8191291194421656813580) (lf 3293463) (lf 3293463))) (node (node (lf 15235080355) (lf 819747499614322728) (lf 15235080355) (lf 15235080355)) (node (lf 13624713411) (lf 1116992771199811638) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 1053967665586847844) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 999892582744703018) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 155653) (lf 3342681) (lf 8781623053369664536624) (lf 155653)) (node (lf 55528894275619) (lf 8633913988392851816488) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235342531) (lf 8855446061760190873654) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798918) (lf 1080990362862747750) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 352267) (lf 1053934680841994280) (lf 352267) (lf 352267)) (node (lf 57727649128457) (lf 100067101294636) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724082829) (lf 918839883140268096) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438291535) (lf 1130525562327777302) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10403111059) (lf 7822176177757792567324) (lf 10403111059) (lf 10403111059)) (node (lf 91880723694654925561987088) (lf 7084387492795500675124) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307530437) (lf 128657222615126) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130791) (lf 1130534361507938372) (lf 16712130791) (lf 16712130791))) (node (node (lf 102814874558611) (lf 918820094346887196) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362526773) (lf 1116991672091082804) (lf 4362526773) (lf 4362526773)) (node (lf 696397) (lf 8634085149367948017748) (lf 696397) (lf 696397)) (node (lf 3277083) (lf 675621314945531924) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204359) (lf 3178857) (lf 999910174930747466) (lf 1204359)) (node (lf 125905692598437) (lf 123156577386536) (lf 125905692598437) (lf 125905692598437)) (node (lf 954875284410613892) (lf 864793389076840506) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129454243941) (lf 1130514566271811592) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 918820095555379332) (lf 12214255623) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 90068884478223274941366282) (lf 9150449846254446313516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 8486466149786613104704) (lf 6375989323) (lf 6375989323)) (node (lf 62129856913489) (lf 1130494776941264932) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12147990677) (lf 7527082315773431414812) (lf 12147990677) (lf 12147990677)) (node (lf 864788446778294416) (lf 116560312827956) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 103367511432038939215151126) (lf 126459138850916) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007277) (lf 138003205652568) (lf 2007277) (lf 2007277))) (node (node (lf 1302559) (lf 85770363420700) (lf 1302559) (lf 1302559)) (node (lf 1414164371814629402) (lf 8265006136212335362102) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025162959) (lf 1035945568885227606) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391789) (lf 8191048005539336503318) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 9150548923247225389096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 963883583311200390) (lf 954865384040333370) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 61030076604459) (lf 1130511268005314572) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187975) (lf 1053944574500093963) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 8634040091381441675308) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 9150611986836148224064) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 1130522264866586662) (lf 811091) (lf 811091))) (node (node (lf 84023517546408279781031942) (lf 8633895967397272535068) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388627) (lf 8265096207105371308084) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 8855392030659290234956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3318163) (lf 5682263784414951669772) (lf 3318163) (lf 3318163))) (node (node (lf 14966841503) (lf 8264916056523206393896) (lf 14966841503) (lf 14966841503)) (node (lf 69823216705591) (lf 7822338321638029361206) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859683) (lf 1117015860944044122) (lf 1859683) (lf 1859683)) (node (lf 3211583) (lf 8191291202118238208026) (lf 3211583) (lf 3211583)))) (node (node (node (lf 581639) (lf 3441023) (lf 581639) (lf 581639)) (node (lf 22542605918217) (lf 9150638995239772962856) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206509478091) (lf 9150639005135377612858) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726061) (lf 1130514567077117972) (lf 15906726061) (lf 15906726061))) (node (node (lf 11879456909) (lf 128649974726663) (lf 11879456909) (lf 11879456909)) (node (lf 3288719399) (lf 8855491092258906521644) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 131955086458956) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 1130514568956166192) (lf 1728691) (lf 1728691))) (node (node (lf 14563844233) (lf 864776898818342940) (lf 14563844233) (lf 14563844233)) (node (lf 3691307031) (lf 98964502954036) (lf 3691307031) (lf 3691307031)) (node (lf 16711885013) (lf 9150593979034708475980) (lf 16711885013) (lf 16711885013)) (node (lf 3244303) (lf 7969687071156861091852) (lf 3244303) (lf 3244303))) (node (node (lf 15101075601) (lf 9150395800859894513704) (lf 15101075601) (lf 15101075601)) (node (lf 105015844192414) (lf 963870381855916086) (lf 105015844192414) (lf 105015844192414)) (node (lf 1603338648727339044) (lf 9150612004428334268512) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3293511) (lf 8191327236412815376420) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548871) (lf 3162463) (lf 8191327250706466537534) (lf 548871)) (node (lf 55528894341157) (lf 7822284270745919422504) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 8634112154473037873206) (lf 1613893) (lf 1613893)) (node (lf 131407143526567) (lf 1117021358905032810) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 42334217805837) (lf 94564040146951) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318121824393) (lf 819749698637578284) (lf 97318121824393) (lf 97318121824393)) (node (lf 130305886822541) (lf 918839885556187200) (lf 130305886822541) (lf 130305886822541)) (node (lf 110621361574202983892762670) (lf 1130494776270176282) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14161240211) (lf 8486258964412544385052) (lf 14161240211) (lf 14161240211)) (node (lf 91882494649641645491159056) (lf 9150422829054728552500) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1098997070630109332) (lf 15301640282) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577781943) (lf 138001997692998) (lf 16577781943) (lf 16577781943))) (node (node (lf 102265185861787) (lf 8486457122796149047324) (lf 102265185861787) (lf 102265185861787)) (node (lf 8120705079) (lf 7896044233139708969014) (lf 8120705079) (lf 8120705079)) (node (lf 53332690034775) (lf 9150611997831264501844) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195173) (lf 7231979442191768993812) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3391851) (lf 8781623070961850581072) (lf 1597587)) (node (lf 99517413499013) (lf 136350717116456) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276964839556) (lf 864793391492759610) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 62129454243881) (lf 134699302060040) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 139275) (lf 963870384875814966) (lf 139275) (lf 139275)) (node (lf 129204227498147) (lf 11543461932) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449862223) (lf 1026926274868363328) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792662138960) (lf 1130512369127571492) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14295670933) (lf 8412526031313100505116) (lf 14295670933) (lf 14295670933)) (node (lf 1080969475564830864) (lf 125356405981236) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 119311441649815) (lf 128658296356966) (lf 119311441649815) (lf 119311441649815)) (node (lf 1720444884563640382) (lf 138004682096744) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 4228112407) (lf 8855446047466539712540) (lf 4228112407) (lf 4228112407)) (node (lf 105015911211163) (lf 9150449851752004452406) (lf 105015911211163) (lf 105015911211163)) (node (lf 123160269340830) (lf 8486511197877514797142) (lf 123160269340830) (lf 123160269340830)) (node (lf 3309873) (lf 882787997316579350) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 100616656707747) (lf 1053934678895706152) (lf 100616656707747) (lf 100616656707747)) (node (lf 8486466157489704943750) (lf 1026922976333479994) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1630361895557480490) (lf 1130522263121756172) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695879) (lf 14228185172) (lf 1695879) (lf 1695879)) (node (lf 97318390292621) (lf 1035922479141044268) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396716465226540220432) (lf 1035933475868033088) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2056437) (lf 1130500274902138922) (lf 2056437) (lf 2056437))) (node (node (lf 14429905047) (lf 7822257242551085383708) (lf 14429905047) (lf 14429905047)) (node (lf 3557187621) (lf 9150539922645040398388) (lf 3557187621) (lf 3557187621)) (node (lf 66526963769431) (lf 8265105227498765598796) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211529) (lf 6493920523659648335884) (lf 3211529) (lf 3211529))) (node (node (lf 1581215) (lf 9150359772062875484200) (lf 1581215) (lf 1581215)) (node (lf 96111964126363120197550110) (lf 8486421108292781178934) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504023779) (lf 1080989262411497562) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 6494001601647080685604) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1630343) (lf 756690508365234204) (lf 1630343) (lf 1630343)) (node (lf 57727649128487) (lf 1116985075021316136) (lf 57727649128487) (lf 57727649128487)) (node (lf 113263389532354) (lf 112163071557696) (lf 113263389532354) (lf 113263389532354)) (node (lf 15906676941) (lf 1130534358286712852) (lf 15906676941) (lf 15906676941))) (node (node (lf 14026940553) (lf 1117015861950873696) (lf 14026940553) (lf 14026940553)) (node (lf 4228243499) (lf 1116987274044571692) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 14227816532) (lf 6107619411) (lf 6107619411)) (node (lf 2007253) (lf 138000521297968) (lf 2007253) (lf 2007253))) (node (node (lf 32437673631771) (lf 123155772080156) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015642841255) (lf 8855446060660679245876) (lf 105015642841255) (lf 105015642841255)) (node (lf 6376087627) (lf 963886874530332756) (lf 6376087627) (lf 6376087627)) (node (lf 3178773) (lf 765688909446594572) (lf 3178773) (lf 3178773))) (node (node (lf 2886000675) (lf 100066832859176) (lf 2886000675) (lf 2886000675)) (node (lf 12953575601) (lf 9150548930943806783542) (lf 12953575601) (lf 12953575601)) (node (lf 125909316706469) (lf 1035951068054077536) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260747) (lf 972868785957175334) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 286739) (lf 3375461) (lf 7969930296323065118788) (lf 286739)) (node (lf 95119098552483) (lf 8412580081105698816040) (lf 95119098552483) (lf 95119098552483)) (node (lf 117111747289283) (lf 8855491097756464660534) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143297191) (lf 1130485978969063432) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017453136398098442) (lf 819754097288069172) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 92919873962120) (lf 837764094731173932) (lf 92919873962120) (lf 92919873962120)) (node (lf 1062962225558880396) (lf 8412670166292385923136) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 131407411994831) (lf 1130511268944838682) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10182836931262867980292) (lf 7822194192156302082076) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 132503030833321) (lf 7896071253637961613364) (lf 132503030833321) (lf 132503030833321)) (node (lf 1761367) (lf 16643981402) (lf 1761367) (lf 1761367)) (node (lf 8121032793) (lf 1130525565817438282) (lf 8121032793) (lf 8121032793))) (node (node (lf 15944730714125) (lf 963856088204754972) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120606761) (lf 8633913996089433210934) (lf 8120606761) (lf 8120606761)) (node (lf 69825498701855) (lf 1035944470984310868) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260711) (lf 882786897804951572) (lf 3260711) (lf 3260711)))) (node (node (node (lf 872488965) (lf 3244399) (lf 872488965) (lf 872488965)) (node (lf 6641602578041397330052) (lf 8265060171711282511912) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736546106338197510) (lf 128655343566906) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500738601) (lf 1130484879725854732) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 647185) (lf 1053942377423388726) (lf 647185) (lf 647185)) (node (lf 128654404575394) (lf 131952938975276) (lf 128654404575394) (lf 128654404575394)) (node (lf 16040730831) (lf 105561572720704) (lf 16040730831) (lf 16040730831)) (node (lf 132507191877809) (lf 1130525563267301412) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117110136283269) (lf 6863008536317934354460) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959873587) (lf 136351522422836) (lf 3959873587) (lf 3959873587)) (node (lf 122609976533143) (lf 131957099724906) (lf 122609976533143) (lf 122609976533143)) (node (lf 3187075) (lf 738665112659066888) (lf 3187075) (lf 3187075))) (node (node (lf 1302679) (lf 9150611967044938924060) (lf 1302679) (lf 1302679)) (node (lf 1126004372998013082) (lf 117659958689846) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843297) (lf 1035945570495938646) (lf 1843297) (lf 1843297)) (node (lf 3178809) (lf 999881587628425238) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 819747502366670982) (lf 8486511172588747358248) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 58829979623499) (lf 1116994970223067194) (lf 58829979623499) (lf 58829979623499)) (node (lf 129207851638955) (lf 1130534357749841932) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1140957193) (lf 16107233392) (lf 1140957193) (lf 1140957193)) (node (lf 130304007577765) (lf 8855446056262632734764) (lf 130304007577765) (lf 130304007577765)) (node (lf 132505178595533) (lf 9150666030031676768320) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023651) (lf 1130514568553513002) (lf 2023651) (lf 2023651))) (node (node (lf 1237141) (lf 105563585773596) (lf 1237141) (lf 1237141)) (node (lf 134152566751396) (lf 8486466143189543338036) (lf 134152566751396) (lf 134152566751396)) (node (lf 123709622509781) (lf 1035940071327088716) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326217) (lf 7453151215494289850380) (lf 3326217) (lf 3326217))) (node (node (lf 1581213) (lf 98967321215016) (lf 1581213) (lf 1581213)) (node (lf 106115691405495) (lf 954863182601158710) (lf 106115691405495) (lf 106115691405495)) (node (lf 15772475619) (lf 1080990361923141722) (lf 15772475619) (lf 15772475619)) (node (lf 3547567) (lf 7969786163542802956324) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740061023700435124228) (lf 1026906486007955484) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288670245) (lf 810742496966901804) (lf 3288670245) (lf 3288670245)) (node (lf 128656686538946) (lf 123158187999296) (lf 128656686538946) (lf 128656686538946)) (node (lf 1957999) (lf 1130496975025029142) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 128651921178730) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 7527091336166825705524) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 128657088397396) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 1130514569895690302) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738740763) (lf 136349911810076) (lf 50031738740763) (lf 50031738740763)) (node (lf 135802505322647) (lf 8855464075059188760628) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765570287405265141786) (lf 1026937269984641108) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211543) (lf 7969876222341210996748) (lf 3211543) (lf 3211543))) (node (node (lf 15235063971) (lf 8264961092519480180776) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 1035927976699183158) (lf 5033730115) (lf 5033730115)) (node (lf 1099004218327990436) (lf 9150666047623862812768) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3211601) (lf 882798992432857130) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1106053) (lf 3359079) (lf 1071964470836527172) (lf 1106053)) (node (lf 125905692565667) (lf 112161460944936) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289221) (lf 1116992771602710582) (lf 117111747289221) (lf 117111747289221)) (node (lf 1071983720075411622) (lf 1130496974085505032) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112710479093893) (lf 98965106933812) (lf 112710479093893) (lf 112710479093893)) (node (lf 32438747504683) (lf 7822284272944942678060) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465223) (lf 9150539929242110165056) (lf 5436465223) (lf 5436465223)) (node (lf 131957436268750) (lf 1130522264061280282) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 14295408787) (lf 8633850931400998748188) (lf 14295408787) (lf 14295408787)) (node (lf 106114751733905) (lf 8633941016587685855284) (lf 106114751733905) (lf 106114751733905)) (node (lf 52232641470535) (lf 128657893703776) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712106200) (lf 138002668781648) (lf 16712106200) (lf 16712106200))) (node (node (lf 10537361549) (lf 1035913683048022044) (lf 10537361549) (lf 10537361549)) (node (lf 1531963) (lf 7527136373262611120182) (lf 1531963) (lf 1531963)) (node (lf 69825364451359) (lf 1080980467258097748) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195179) (lf 8191327227616722354196) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409392645) (lf 3375473) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 8412670153098246389800) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118211393151171) (lf 8633995063081749282874) (lf 118211393151171) (lf 118211393151171)) (node (lf 13282196222757368004648) (lf 1130494775330652172) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 385055) (lf 864793387331960839) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 954857685043019820) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 8855446067257749012544) (lf 14966972615) (lf 14966972615)) (node (lf 1085498367919390896) (lf 1130507971215212582) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10256777031044682629126) (lf 7822239228152575868956) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12148170915) (lf 8265060178308352278580) (lf 12148170915) (lf 12148170915)) (node (lf 8191327264458147414166) (lf 16644030584) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3252619) (lf 7969849198544423469064) (lf 3252619) (lf 3252619))) (node (node (lf 12819095707) (lf 6862963506918730334248) (lf 12819095707) (lf 12819095707)) (node (lf 35738356244535) (lf 126456051843126) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321433) (lf 1026943867054456922) (lf 15101321433) (lf 15101321433)) (node (lf 3391803) (lf 8191210137324945391642) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 8634112146776456478760) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291179273090748661770) (lf 8634112156672061128762) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444022773874507946) (lf 1130496974890811412) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 5435957257) (lf 1117009264881107028) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693907596) (lf 9150611975841031946284) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132505178579089) (lf 13690945612) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056403) (lf 138000118644778) (lf 2056403) (lf 2056403))) (node (node (lf 1777815) (lf 864776896402423836) (lf 1777815) (lf 1777815)) (node (lf 1499191) (lf 1035926877187555380) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 8412724216084984234060) (lf 15101272279) (lf 15101272279)) (node (lf 3293453) (lf 666609717644263436) (lf 3293453) (lf 3293453))) (node (node (lf 15101075613) (lf 810740297943646248) (lf 15101075613) (lf 15101075613)) (node (lf 864796144299327646) (lf 8634031089679745056822) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15772442787) (lf 1117021358502264922) (lf 15772442787) (lf 15772442787)) (node (lf 3162439) (lf 8781505953182282924068) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11342585993) (lf 819747500218302504) (lf 11342585993) (lf 11342585993)) (node (lf 7046766629) (lf 9150395803058917769260) (lf 7046766629) (lf 7046766629)) (node (lf 44535388921869) (lf 131954281152576) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856897071) (lf 1130512368188047382) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10134659219) (lf 6862945485923151052828) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672361) (lf 8412535051706494795828) (lf 62125695672361) (lf 62125695672361)) (node (lf 1744981) (lf 14362034262) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 138001460822078) (lf 8523800631) (lf 8523800631))) (node (node (lf 85232590957988797898440714) (lf 8412634117704157593628) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1107989974220161174) (lf 1035926878798266420) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 745501) (lf 1117009263874228308) (lf 745501) (lf 745501)) (node (lf 3326231) (lf 8191327223218675843084) (lf 3326231) (lf 3326231))) (node (node (lf 12013887651) (lf 102265856147496) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 100064014581814) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616135) (lf 8855491124144743727206) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359063) (lf 7969876242132420296752) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 999895881279586352) (lf 286725)) (node (lf 29140078370853) (lf 8855274917277769089064) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161633475) (lf 9150593966940080570422) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 1117019159881777254) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 614411) (lf 1116985075625295912) (lf 614411) (lf 614411)) (node (lf 7046766601) (lf 819749696221659180) (lf 7046766601) (lf 7046766601)) (node (lf 130305886871749) (lf 8265060184905422045248) (lf 130305886871749) (lf 130305886871749)) (node (lf 110620845065368920025317422) (lf 137998776467478) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013723795) (lf 756690505345335324) (lf 12013723795) (lf 12013723795)) (node (lf 91882494649641645491191848) (lf 102266661453876) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 117112149942421) (lf 136353804124246) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130775) (lf 1130514570432561222) (lf 16712130775) (lf 16712130775))) (node (node (lf 102815008776339) (lf 954848888949997596) (lf 102815008776339) (lf 102815008776339)) (node (lf 3691421737) (lf 7084387493895012302902) (lf 3691421737) (lf 3691421737)) (node (lf 696349) (lf 8855446078252865290324) (lf 696349) (lf 696349)) (node (lf 3293467) (lf 7969732111551181389844) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1335431) (lf 3228009) (lf 1071967769371410506) (lf 1335431)) (node (lf 99517145063557) (lf 125355600674856) (lf 99517145063557) (lf 99517145063557)) (node (lf 1026932878448541828) (lf 8265006138411358617658) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500755045) (lf 1130517864806744072) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 918828891648401540) (lf 12214919222) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 90068884532267570048622602) (lf 864785694911365164) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731147) (lf 9150548936441364922432) (lf 7449731147) (lf 7449731147)) (node (lf 62129856913457) (lf 1130496975964553252) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14295474325) (lf 7822230220953321111580) (lf 14295474325) (lf 14295474325)) (node (lf 1080969475564863656) (lf 117659824472116) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 119311441748167) (lf 131956697071716) (lf 119311441748167) (lf 119311441748167)) (node (lf 16779215084) (lf 1130534362850115672) (lf 16779215084) (lf 16779215084))) (node (node (lf 2080595991) (lf 8412724189696705167388) (lf 2080595991) (lf 2080595991)) (node (lf 1414164371814563866) (lf 8412580088802280210486) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025162911) (lf 1053959967663145046) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178801) (lf 693636812966674454) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630814725) (lf 3359091) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 963862687690440744) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035941177349128326) (lf 963872580879171642) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 58830516477995) (lf 1130512367516958732) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1302673) (lf 12886007872) (lf 1302673) (lf 1302673)) (node (lf 1351106279510458404) (lf 9150548925446248644652) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62128917192783) (lf 8634112159970596012096) (lf 62128917192783) (lf 62128917192783)) (node (lf 811059) (lf 1130525563401519142) (lf 811059) (lf 811059))) (node (node (lf 12282159251) (lf 9150404801462079504412) (lf 12282159251) (lf 12282159251)) (node (lf 12550824099) (lf 8412670159695316156468) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 9150539935839179931724) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 6051198665889813790732) (lf 3350935) (lf 3350935))) (node (node (lf 1302685) (lf 8486276985408123666472) (lf 1302685) (lf 1302685)) (node (lf 69823216705583) (lf 7896125297933001785398) (lf 69823216705583) (lf 69823216705583)) (node (lf 6913040483) (lf 123153758814298) (lf 6913040483) (lf 6913040483)) (node (lf 3244351) (lf 8191327230915257237530) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1122439) (lf 3473791) (lf 1122439) (lf 1122439)) (node (lf 57727112241189) (lf 1053934680238014504) (lf 57727112241189) (lf 57727112241189)) (node (lf 129206375243971) (lf 1053944575842664506) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175177957) (lf 1130517865612050452) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026940557) (lf 128651921014874) (lf 14026940557) (lf 14026940557)) (node (lf 4228259887) (lf 1053936879261270060) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 136353133035596) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 1130517867491098672) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1777801) (lf 112160655638556) (lf 1777801) (lf 1777801)) (node (lf 34638307680295) (lf 8412724202890844700724) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711950553) (lf 1008918475173527628) (lf 16711950553) (lf 16711950553)) (node (lf 3260687) (lf 7969732107153134878732) (lf 3260687) (lf 3260687))) (node (node (lf 1335331) (lf 810740300359565352) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 8265105215404137693238) (lf 1581121) (lf 1581121)) (node (lf 13134550210374361710628) (lf 8634112177562782056544) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3342663) (lf 972867686445547556) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3277151) (lf 972881980096708670) (lf 155659)) (node (lf 55528894275589) (lf 7896071247040891846696) (lf 55528894275589) (lf 55528894275589)) (node (lf 55531042086981) (lf 8855473083357955145782) (lf 55531042086981) (lf 55531042086981)) (node (lf 127008828350631) (lf 1117024657439916144) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 80999653353768227677749252) (lf 94567060422700) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318121808009) (lf 7084387488397454164012) (lf 97318121808009) (lf 97318121808009)) (node (lf 1062963875027697860) (lf 7896161332227578953792) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507192090855) (lf 1130496975293464602) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7748434236364146507923) (lf 9150341751067296202780) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91882494649641645356941328) (lf 105565196386356) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 9002984002601856041108) (lf 15435874394) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577650871) (lf 1130534361642156102) (lf 16577650871) (lf 16577650871))) (node (node (lf 102265051635858) (lf 8855392004271011168284) (lf 102265051635858) (lf 102265051635858)) (node (lf 8120623145) (lf 837769592289312822) (lf 8120623145) (lf 8120623145)) (node (lf 69825498701915) (lf 8634112170965712289876) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162407) (lf 8781505944386189901844) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 3441003) (lf 8781650092559614853200) (lf 1597603)) (node (lf 125906229502117) (lf 11275321384) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 117660227125306) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 137997836943368) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 139271) (lf 100064618561590) (lf 139271) (lf 139271)) (node (lf 129205167038635) (lf 125355869110316) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448523) (lf 1035933474257322048) (lf 14027448523) (lf 14027448523)) (node (lf 1657386792662138928) (lf 1130514568150859812) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 99516339626117) (lf 8486313007608072929308) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466419) (lf 126455917625396) (lf 1466419) (lf 1466419)) (node (lf 122609976631495) (lf 131956831289446) (lf 122609976631495) (lf 122609976631495)) (node (lf 1720444884563509310) (lf 5460866824533992112136) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6375596055) (lf 9150593952646429409308) (lf 6375596055) (lf 6375596055)) (node (lf 102816351084699) (lf 864791192469504054) (lf 102816351084699) (lf 102816351084699)) (node (lf 123160269275294) (lf 8634085150467459645526) (lf 123160269275294) (lf 123160269275294)) (node (lf 3326257) (lf 909809595080851478) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (node (lf 127004935774371) (lf 1080956277062582312) (lf 127004935774371) (lf 127004935774371)) (node (lf 1663051) (lf 1035930175722438714) (lf 1663051) (lf 1663051)) (node (lf 131407411962059) (lf 1130525561656688652) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695903) (lf 14362402902) (lf 1695903) (lf 1695903)) (node (lf 130304007577771) (lf 1053936877918961708) (lf 130304007577771) (lf 130304007577771)) (node (lf 101553901350691461298487312) (lf 8855491103254022799424) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007251) (lf 1130507971483648042) (lf 2007251) (lf 2007251))) (node (node (lf 118209782145171) (lf 837755298638151708) (lf 118209782145171) (lf 118209782145171)) (node (lf 3557072917) (lf 954862085505450036) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769429) (lf 963882478899740748) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227913) (lf 7010429357724455305228) (lf 3227913) (lf 3227913))) (node (node (lf 1843359) (lf 774711503340535848) (lf 1843359) (lf 1843359)) (node (lf 96114251527134608856825886) (lf 8633995060882726027318) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15772459235) (lf 1117018059967332442) (lf 15772459235) (lf 15772459235)) (node (lf 3375425) (lf 747687705076613156) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122313) (lf 810733703893778460) (lf 1122313) (lf 1122313)) (node (lf 2751782921) (lf 6715425585324827770924) (lf 2751782921) (lf 2751782921)) (node (lf 1053955576194228418) (lf 116561118134336) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 15906676909) (lf 1130488178931875862) (lf 15906676909) (lf 15906676909))) (node (node (lf 1450129) (lf 126452897923174) (lf 1450129) (lf 1450129)) (node (lf 7449468971) (lf 6863008549512073887796) (lf 7449468971) (lf 7449468971)) (node (lf 5839151123) (lf 123159530176596) (lf 5839151123) (lf 5839151123)) (node (lf 2007221) (lf 1130534360165761072) (lf 2007221) (lf 2007221))) (node (node (lf 32437539397651) (lf 125354795368476) (lf 32437539397651) (lf 32437539397651)) (node (lf 100617327796375) (lf 9150593965840568942644) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376087579) (lf 8265105231896812109908) (lf 6376087579) (lf 6376087579)) (node (lf 3195157) (lf 7969786150348663422988) (lf 3195157) (lf 3195157))) (node (node (lf 11208532131) (lf 7527091329569755938856) (lf 11208532131) (lf 11208532131)) (node (lf 12953567408) (lf 963870384271835190) (lf 12953567408) (lf 12953567408)) (node (lf 130307497435301) (lf 8855491120846208843872) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293515) (lf 7969786166841337839658) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548883) (lf 3391845) (lf 8191327254005001420868) (lf 548883)) (node (lf 99517145063587) (lf 8633941009990616088616) (lf 99517145063587) (lf 99517145063587)) (node (lf 125907840311491) (lf 9150639002936354357302) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805189808295) (lf 1130488177992351752) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 95118293082253) (lf 864790093561856052) (lf 95118293082253) (lf 95118293082253)) (node (lf 96768366002312) (lf 8633913990591875072044) (lf 96768366002312) (lf 96768366002312)) (node (lf 1062963875027648652) (lf 8486457142587358347328) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1080995317913796814) (lf 1130512368456482842) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10182981046450943836164) (lf 774704903854850076) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106114751766673) (lf 864790090541957172) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232775721031) (lf 1032282) (lf 52232775721031) (lf 52232775721031)) (node (lf 1693419988264484952) (lf 138002266128458) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1946378261) (lf 8265105201110486532124) (lf 1946378261) (lf 1946378261)) (node (lf 8120705065) (lf 9150422830154240180278) (lf 8120705065) (lf 8120705065)) (node (lf 52232909938767) (lf 8855491114249139077204) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309863) (lf 7674755343157132083220) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113757855906) (lf 9150503887250951602216) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736550504384708614) (lf 12483280954) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642281) (lf 1130485979237498892) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 253963) (lf 1053942375476805643) (lf 253963) (lf 253963)) (node (lf 128655344107691) (lf 136350985551916) (lf 128655344107691) (lf 128655344107691)) (node (lf 13893198023) (lf 8412724209487914467392) (lf 13893198023) (lf 13893198023)) (node (lf 132507057660081) (lf 1130534359360454692) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7822230220957683957892) (lf 7084369465202851627036) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959840787) (lf 12080627764) (lf 3959840787) (lf 3959840787)) (node (lf 135804653068439) (lf 15704506474) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195139) (lf 6494001586253917896712) (lf 3195139) (lf 3195139))) (node (node (lf 1564831) (lf 8634112140179386712092) (lf 1564831) (lf 1564831)) (node (lf 1126002723126591642) (lf 12214550582) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510338129) (lf 9150639020528540401750) (lf 6510338129) (lf 6510338129)) (node (lf 3277113) (lf 1071939182069088278) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11074183301) (lf 3473785) (lf 11074183301) (lf 11074183301)) (node (lf 1035920284480454790) (lf 8634085125178692206632) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 58829979639883) (lf 102263037837370) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224444023324234498250) (lf 1130485979774369812) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 3288473613) (lf 16644104312) (lf 3288473613) (lf 3288473613)) (node (lf 130303739076749) (lf 9150593961442522431532) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353743) (lf 1080969472141819968) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023635) (lf 1130517867088445482) (lf 2023635) (lf 2023635))) (node (node (lf 10134659209) (lf 7527136358968959959068) (lf 10134659209) (lf 10134659209)) (node (lf 134152566751380) (lf 963869284760207412) (lf 134152566751380) (lf 134152566751380)) (node (lf 136903762043093) (lf 1053954470105006156) (lf 136903762043093) (lf 136903762043093)) (node (lf 3178765) (lf 7674512144379207122956) (lf 3178765) (lf 3178765))) (node (node (lf 1843357) (lf 7527082322370501181480) (lf 1843357) (lf 1843357)) (node (lf 106115691405471) (lf 8265096208204882935862) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504007363) (lf 1117019159478976602) (lf 15504007363) (lf 15504007363)) (node (lf 3178821) (lf 792723701350400036) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1188972292462395396) (lf 1116978478555529244) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 26940786647049) (lf 8264952087519248678956) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 125357211287616) (lf 1679437) (lf 1679437)) (node (lf 62129856929895) (lf 1130500273559961622) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1543675923) (lf 6346436651858344083484) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 7822239241346715402292) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 131955623329876) (lf 14430134467) (lf 14430134467)) (node (lf 8121147447) (lf 1130517868430622782) (lf 8121147447) (lf 8121147447))) (node (node (lf 85231410240267290920763402) (lf 7822338307344378200092) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135801968320663) (lf 9150611980239078457396) (lf 135801968320663) (lf 135801968320663)) (node (lf 794715) (lf 1035944469373599828) (lf 794715) (lf 794715)) (node (lf 3227927) (lf 7969903243938975268876) (lf 3227927) (lf 3227927))) (node (node (lf 11476983971) (lf 8633895973994342301736) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 1053942375477100598) (lf 5033746499) (lf 5033746499)) (node (lf 9003074083391570215076) (lf 1080987064327864416) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244369) (lf 8191327239711350259754) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204357) (lf 3408231) (lf 1071965570348154950) (lf 1204357)) (node (lf 125906229436579) (lf 116559507521576) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311429) (lf 105565599039546) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108012517094375590) (lf 1130500272620437512) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 112711552835717) (lf 1116991672695062580) (lf 112711552835717) (lf 112711552835717)) (node (lf 58827831877675) (lf 864785692495446060) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 954868682575216704) (lf 6376005711) (lf 6376005711)) (node (lf 131957436235982) (lf 1130525562596212762) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 99516339626131) (lf 6715425576528734748700) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607913) (lf 9150449850652492824628) (lf 132504104607913) (lf 132504104607913)) (node (lf 65427317907527) (lf 131956428636256) (lf 65427317907527) (lf 65427317907527)) (node (lf 2056427) (lf 1130534362313244752) (lf 2056427) (lf 2056427))) (node (node (lf 86322065875085) (lf 1053928081825939484) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576115755) (lf 7822284278442500816950) (lf 34638576115755) (lf 34638576115755)) (node (lf 105785658228184424664121374) (lf 1117009264277127252) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244331) (lf 972858890352525332) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483134469) (lf 3408241) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113757855876) (lf 8634031081983163662376) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127007486173379) (lf 918836587021303866) (lf 127007486173379) (lf 127007486173379)) (node (lf 13282196226605860044840) (lf 1130496974353940492) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 647199) (lf 102263641817146) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 8265096202707324796972) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 9150593972437638709312) (lf 16040714439) (lf 16040714439)) (node (lf 132507124760752) (lf 1130512369261789222) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10256777044239291965458) (lf 7896026204447548293148) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12148170899) (lf 9150503893848021368884) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 8265096220299510841420) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260675) (lf 8191327221019652587528) (lf 3260675) (lf 3260675))) (node (node (lf 14966579355) (lf 94569274638376) (lf 14966579355) (lf 14966579355)) (node (lf 69823350956091) (lf 131953610063926) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321425) (lf 1035951066443415642) (lf 15101321425) (lf 15101321425)) (node (lf 3473723) (lf 7969876230037792391194) (lf 3473723) (lf 3473723)))) (node (node (node (lf 73735) (lf 3359103) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 8855473075661373751336) (lf 1384489) (lf 1384489)) (node (lf 99740291233317385855918090) (lf 8855473085556978401338) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175177963) (lf 1130500273425743892) (lf 16175177963) (lf 16175177963))) (node (node (lf 5436219409) (lf 1035945568885194763) (lf 5436219409) (lf 5436219409)) (node (lf 1062944631225090188) (lf 8634112148975479734316) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353681) (lf 123158993305676) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056371) (lf 1130534359763107882) (lf 2056371) (lf 2056371))) (node (node (lf 14563860617) (lf 8265006121918684200988) (lf 14563860617) (lf 14563860617)) (node (lf 3691405351) (lf 1053941275965472820) (lf 3691405351) (lf 3691405351)) (node (lf 16711885015) (lf 8486511192379956658252) (lf 16711885015) (lf 16711885015)) (node (lf 3326221) (lf 8781316788803793485836) (lf 3326221) (lf 3326221))) (node (node (lf 1581201) (lf 8264952085320225423400) (lf 1581201) (lf 1581201)) (node (lf 105565935583414) (lf 8855392018564662329398) (lf 105565935583414) (lf 105565935583414)) (node (lf 1876069) (lf 128651317035098) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 7969876235535350530084) (lf 3211591) (lf 3211591)))) (node (node (node (lf 756683911430455428) (lf 864783496492089384) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 57727112224777) (lf 810742499382820908) (lf 57727112224777) (lf 57727112224777)) (node (lf 42336231399437) (lf 136352327729216) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574799) (lf 1130514567211335702) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10403094675) (lf 7084306414808068325404) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446957) (lf 8633895980591412068404) (lf 62126769446957) (lf 62126769446957)) (node (lf 48933972254741) (lf 123159664394326) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798679) (lf 1130534361105285182) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590957989897410068490) (lf 8486421093999130017820) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1107986125593821334) (lf 9150639001836842729524) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 794709) (lf 116556688998484) (lf 794709) (lf 794709)) (node (lf 3162395) (lf 972854492306014220) (lf 3162395) (lf 3162395))) (node (node (lf 15235113123) (lf 837761895707918376) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 8412724203990356328502) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616103) (lf 9150639029324633423974) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408215) (lf 7969930285327948841008) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 548869) (lf 3473755) (lf 7969876249829001691198) (lf 548869)) (node (lf 55528357437477) (lf 105564391079976) (lf 55528357437477) (lf 55528357437477)) (node (lf 15235375299) (lf 1008906380545622070) (lf 15235375299) (lf 15235375299)) (node (lf 108203214755541699262988326) (lf 9150666053121420951658) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1155085) (lf 837764092583575559) (lf 1155085) (lf 1155085)) (node (lf 97318121824421) (lf 8264961094718503436332) (lf 97318121824421) (lf 97318121824421)) (node (lf 112713566560397) (lf 8412634137495366893632) (lf 112713566560397) (lf 112713566560397)) (node (lf 110621361578709332567638062) (lf 1130534358420930582) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14161207443) (lf 8264898035527627112476) (lf 14161207443) (lf 14161207443)) (node (lf 91882494582086001678942224) (lf 837768492777685044) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307415701) (lf 14362329174) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130743) (lf 1130517868967493702) (lf 16712130743) (lf 16712130743))) (node (node (lf 837756402579759250) (lf 8265096193911231774748) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120623157) (lf 102266795671606) (lf 8120623157) (lf 8120623157)) (node (lf 630813) (lf 9150593983432754987092) (lf 630813) (lf 630813)) (node (lf 3326235) (lf 7231916391796985692180) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597575) (lf 3309929) (lf 8191327260602071187536) (lf 1597575)) (node (lf 125906229469349) (lf 126455112319016) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026937276495052932) (lf 8633941019886220738618) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731273498665) (lf 1130522262853320712) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 918828892453732493) (lf 12214255627) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 90068884532267569981440010) (lf 112161729380396) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 963875881829974080) (lf 6375989319) (lf 6375989319)) (node (lf 62129856716849) (lf 1130500274499485732) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12147925125) (lf 810733700873879580) (lf 12147925125) (lf 12147925125)) (node (lf 1080961228892078224) (lf 12080332852) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122610110881991) (lf 136354743648356) (lf 122610110881991) (lf 122610110881991)) (node (lf 69826438225983) (lf 138003608305758) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228112411) (lf 8486511165991677591580) (lf 4228112411) (lf 4228112411)) (node (lf 1414162721943142426) (lf 8486367065097252634678) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123160269340878) (lf 1117010363385856086) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211569) (lf 792716004769005590) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9463472261) (lf 3391859) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952419553286) (lf 1008898681950912552) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1035945575395639430) (lf 963872583295090746) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1630363545429098570) (lf 1130514566540247052) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695889) (lf 1053947873035026439) (lf 1695889) (lf 1695889)) (node (lf 1351106279510409228) (lf 963864886713696300) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 62128917192781) (lf 8855473088855513284672) (lf 62128917192781) (lf 62128917192781)) (node (lf 1666396739890462770) (lf 137999850209318) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14429642899) (lf 819740902544556060) (lf 14429642899) (lf 14429642899)) (node (lf 12550824083) (lf 8486457135990288580660) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348821) (lf 954875279644983372) (lf 53332287348821) (lf 53332287348821)) (node (lf 3482023) (lf 6124985642184786214924) (lf 3482023) (lf 3482023))) (node (node (lf 12953313437) (lf 8633850937998068514856) (lf 12953313437) (lf 12953313437)) (node (lf 69823216705567) (lf 918834385582129206) (lf 69823216705567) (lf 69823216705567)) (node (lf 7181475939) (lf 1035953265466703962) (lf 7181475939) (lf 7181475939)) (node (lf 3277119) (lf 972862188887408666) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1237127) (lf 3506559) (lf 1237127) (lf 1237127)) (node (lf 3288670247) (lf 9150666016837537234984) (lf 3288670247) (lf 3288670247)) (node (lf 129206509461699) (lf 1080966173606936634) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175177933) (lf 1103500665894404116) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187977) (lf 136348502523994) (lf 1187977) (lf 1187977)) (node (lf 7449485359) (lf 9150666019036560490540) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 13691240524) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 1130522265537675312) (lf 2040053) (lf 2040053))) (node (node (lf 118757323341960) (lf 116558702215196) (lf 118757323341960) (lf 118757323341960)) (node (lf 34638307581975) (lf 8486511179185817124916) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454570708) (lf 9150611993433217990732) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3293455) (lf 738667311682322444) (lf 3293455) (lf 3293455))) (node (node (lf 2617548835) (lf 6863008542915004121128) (lf 2617548835) (lf 2617548835)) (node (lf 4362592305) (lf 8486466144289054965814) (lf 4362592305) (lf 4362592305)) (node (lf 1603336999258325028) (lf 8855473106447699329120) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3195211) (lf 8781623046772594769956) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286731) (lf 3318163) (lf 1071961172301643838) (lf 286731)) (node (lf 88253503491431971867082756) (lf 864783493472190504) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953868503918561476612) (lf 9150620988537844842550) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 135805726941383) (lf 1130480481410842632) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81000833945388945089052676) (lf 94566456066055) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 792726454291169416) (lf 102266124582956) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 936861435992506508) (lf 954868680159297600) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507192090831) (lf 1130500273828397082) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1220629) (lf 6641602571436743295004) (lf 1220629) (lf 1220629)) (node (lf 106114751766697) (lf 7527136372163099492404) (lf 106114751766697) (lf 106114751766697)) (node (lf 1098995421161226388) (lf 15704342618) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2039929) (lf 1130517869235929162) (lf 2039929) (lf 2039929))) (node (node (lf 102265185853586) (lf 9150539909450900865052) (lf 102265185853586) (lf 102265185853586)) (node (lf 4362510377) (lf 8264979114614571089974) (lf 4362510377) (lf 4362510377)) (node (lf 69825498701911) (lf 8855473099850629562452) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211559) (lf 7674728321559367811092) (lf 3211559) (lf 3211559)))) (node (node (node (lf 873787397950718084) (lf 3457387) (lf 999917871512141912) (lf 873787397950718084)) (node (lf 125905692565637) (lf 7822338313941447966760) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687883331) (lf 12482986042) (lf 56630687883331) (lf 56630687883331)) (node (lf 66528037642341) (lf 1130534357481406472) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 253969) (lf 1008906381149601846) (lf 253969) (lf 253969)) (node (lf 102266125508770) (lf 126455380754476) (lf 102266125508770) (lf 102266125508770)) (node (lf 14027448519) (lf 1053947873035239488) (lf 14027448519) (lf 14027448519)) (node (lf 1657386792661942320) (lf 1130517866685792292) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 117108525670533) (lf 8633886960198017777692) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691421747) (lf 128654940913716) (lf 3691421747) (lf 3691421747)) (node (lf 122609976631447) (lf 136354877866086) (lf 122609976631447) (lf 122609976631447)) (node (lf 1720444884026638398) (lf 6125057697579801018376) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 6375858207) (lf 1008892086894460956) (lf 6375858207) (lf 6375858207)) (node (lf 1126004372998078634) (lf 112162400469046) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1008928926440472734) (lf 9150593984532266614870) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3375413) (lf 7969930271034297679894) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (node (lf 127005875314855) (lf 1116985074618417192) (lf 127005875314855) (lf 127005875314855)) (node (lf 50033081294923) (lf 1053944574500356154) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407411962027) (lf 134699570495500) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 113260302041222) (lf 15033491552) (lf 113260302041222) (lf 113260302041222)) (node (lf 95119232770189) (lf 1116987273641672748) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716473473078771728) (lf 9150639008433912496192) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007219) (lf 1130511270018580522) (lf 2007219) (lf 2007219))) (node (node (lf 118209782210711) (lf 8264979100320919928860) (lf 118209782210711) (lf 118209782210711)) (node (lf 1387137825643986964) (lf 963869282344288308) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1549291054346977364) (lf 1008918473160212556) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 3260681) (lf 7231790286609372577804) (lf 3260681) (lf 3260681))) (node (node (lf 15101075615) (lf 6715425583125804515368) (lf 15101075615) (lf 15101075615)) (node (lf 96114251527134608588390430) (lf 9150503894947532996662) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15369789635) (lf 125352782102618) (lf 15369789635) (lf 15369789635)) (node (lf 3408193) (lf 7969759141945038684196) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740061023700435124228) (lf 819740903148535836) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7046766631) (lf 6862999537914772619308) (lf 7046766631) (lf 7046766631)) (node (lf 128656686547147) (lf 117660629778496) (lf 128656686547147) (lf 128656686547147)) (node (lf 15906480301) (lf 1130493676490096662) (lf 15906480301) (lf 15906480301))) (node (node (lf 1712273) (lf 126452293746699) (lf 1712273) (lf 1712273)) (node (lf 4228243495) (lf 7084369478396991160372) (lf 4228243495) (lf 4228243495)) (node (lf 14430150867) (lf 125358553464916) (lf 14430150867) (lf 14430150867)) (node (lf 8523817079) (lf 1130511271360757822) (lf 8523817079) (lf 8523817079))) (node (node (lf 50029725442067) (lf 126454307012636) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015642742935) (lf 1008905281033994292) (lf 105015642742935) (lf 105015642742935)) (node (lf 6107521051) (lf 963886876946251860) (lf 6107521051) (lf 6107521051)) (node (lf 3227925) (lf 792710507210866700) (lf 3227925) (lf 3227925))) (node (node (lf 11476967587) (lf 7822239234749645635624) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 1008906378532306998) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260036) (lf 9150639026026098540640) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3342667) (lf 792726999885283370) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548899) (lf 3424613) (lf 972885278631592004) (lf 548899)) (node (lf 125905424130211) (lf 9150449844055423057960) (lf 125905424130211) (lf 125905424130211)) (node (lf 125908377182403) (lf 1053942376819408950) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846534) (lf 1130493675550572552) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 112711552868493) (lf 12080701492) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768365985928) (lf 837764097147093036) (lf 96768365985928) (lf 96768365985928)) (node (lf 1695823) (lf 8634031095177303195712) (lf 1695823) (lf 1695823)) (node (lf 131957436268774) (lf 1130514567479771162) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10537312403) (lf 8264916049926136627228) (lf 10537312403) (lf 10537312403)) (node (lf 132504104607917) (lf 8265006135112823734324) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232775720983) (lf 125359358771296) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712122612) (lf 1130534361910591562) (lf 16712122612) (lf 16712122612))) (node (node (lf 1946378253) (lf 8634040082585348653084) (lf 1946378253) (lf 1946378253)) (node (lf 1405158271735988264) (lf 837769594705231926) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 69825364451415) (lf 9150639019429028773972) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326247) (lf 7969930269934786052116) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483101701) (lf 3309935) (lf 2483101701) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 954855486019764264) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027736550504854511622) (lf 918836584605384762) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13282196226605860044900) (lf 1130488178260787212) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 385035) (lf 1116992772206690358) (lf 385035) (lf 385035)) (node (lf 1053944578930204834) (lf 8265060173910305767468) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14966972619) (lf 8486511185782886891584) (lf 14966972619) (lf 14966972619)) (node (lf 132507124990160) (lf 1130496976098770982) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1237015) (lf 100066027552796) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 7822338320538517733428) (lf 12282405043) (lf 12282405043)) (node (lf 135804116066455) (lf 136355548954736) (lf 135804116066455) (lf 135804116066455)) (node (lf 3219847) (lf 747672311913824264) (lf 3219847) (lf 3219847))) (node (node (lf 1826975) (lf 9150638988642703196188) (lf 1826975) (lf 1826975)) (node (lf 9224227823600260169882) (lf 123157516910646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690018385) (lf 1053959969005453398) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309881) (lf 7969732114849716273178) (lf 3309881) (lf 3309881)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (node (lf 8486322021408760414342) (lf 9150593959243499175976) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 58829979607107) (lf 8634103149472806371386) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224444023324234498218) (lf 1130488178797658132) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 5435957261) (lf 1106046) (lf 5435957261) (lf 5435957261)) (node (lf 792728653582860428) (lf 1008900882987483180) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132506252353741) (lf 1116998269160849472) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023603) (lf 1130522265135022122) (lf 2023603) (lf 2023603))) (node (node (lf 14563860629) (lf 7822284264148849655836) (lf 14563860629) (lf 14563860629)) (node (lf 1098977826827436180) (lf 1008905279020679220) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14564384981) (lf 1117004865827717196) (lf 14564384981) (lf 14564384981)) (node (lf 3195149) (lf 7969660049559096819724) (lf 3195149) (lf 3195149))) (node (node (lf 12953297041) (lf 7822230227550390878248) (lf 12953297041) (lf 12953297041)) (node (lf 106115691372703) (lf 8412670160794827784246) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007331) (lf 126452293746778) (lf 15504007331) (lf 15504007331)) (node (lf 3195205) (lf 7231979450987862016036) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1188972292932182022) (lf 774711497837576199) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 57727649128485) (lf 8486313016404165951532) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388921925) (lf 126456722931776) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574827) (lf 1130507970141470742) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1812111379) (lf 6641584557038233780252) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446959) (lf 819754094268170292) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430134419) (lf 136353669906516) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 1130522266477199422) (lf 8523800679) (lf 8523800679))) (node (node (lf 85232590831888008332066826) (lf 918820091930968092) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855784546461073558) (lf 8634112153373526245428) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 745557) (lf 1053958868151517268) (lf 745557) (lf 745557)) (node (lf 3277079) (lf 7969930265536739541004) (lf 3277079) (lf 3277079))) (node (node (lf 12013854883) (lf 9150404808059149271080) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 1080963973643976758) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820014244) (lf 1117015861346893920) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3342673) (lf 972870984980430890) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335429) (lf 3424615) (lf 7969930299621600002122) (lf 1335429)) (node (lf 99517413531813) (lf 117659019165736) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377182341) (lf 7822284280641524072506) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720617126) (lf 1130507969201946632) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112711552966797) (lf 837769590141796359) (lf 112711552966797) (lf 112711552966797)) (node (lf 58827831894059) (lf 8265006130714777223212) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449747535) (lf 963875879414054976) (lf 7449747535) (lf 7449747535)) (node (lf 131407344877774) (lf 137999044902938) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 117108525670547) (lf 7084360458003596869660) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030800529) (lf 864790092957876276) (lf 132503030800529) (lf 132503030800529)) (node (lf 52232641372183) (lf 136354475212896) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056379) (lf 1130525566756962392) (lf 2056379) (lf 2056379))) (node (node (lf 10537312397) (lf 1080949679992815644) (lf 10537312397) (lf 10537312397)) (node (lf 34638576050203) (lf 7896071254737473241142) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658228184424395685918) (lf 1008923970718351446) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3260715) (lf 7010456384819777716246) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630618117) (lf 3441009) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 9150539916047970631720) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 954865381624414266) (lf 127008023044291) (lf 127008023044291)) (node (lf 13282196226605860028456) (lf 1130500272888872972) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 647215) (lf 1053944574500093959) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 963864884297777196) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 1008911878103760960) (lf 16040845519) (lf 16040845519)) (node (lf 132506990543024) (lf 1130514568285077542) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 10256777044238822162438) (lf 8264961085922410414108) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12550856883) (lf 7896161325630509187124) (lf 12550856883) (lf 12550856883)) (node (lf 9076770979996205891734) (lf 8412670172889455689804) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3285391) (lf 8781623031379431981064) (lf 3285391) (lf 3285391))) (node (node (lf 12819095703) (lf 7895981175048344272936) (lf 12819095703) (lf 12819095703)) (node (lf 69823350956087) (lf 136351656640566) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101272273) (lf 1053965465221333082) (lf 15101272273) (lf 15101272273)) (node (lf 3522875) (lf 882790196339834906) (lf 3522875) (lf 3522875)))) (node (node (node (lf 188423) (lf 3383707) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 1035920281728499752) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385788735498) (lf 1035930177333149754) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726117) (lf 1130507970007253012) (lf 15906726117) (lf 15906726117))) (node (node (lf 9731940489) (lf 117656200593419) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693858444) (lf 8855473077860397006892) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1008921229322190992) (lf 125358016593996) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1859795) (lf 1130507971886301232) (lf 1859795) (lf 1859795))) (node (node (lf 1220745) (lf 8412580074508629049372) (lf 1220745) (lf 1220745)) (node (lf 4228309031) (lf 1080962874132348980) (lf 4228309031) (lf 4228309031)) (node (lf 136904298930389) (lf 8634085144969901506636) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162383) (lf 7969669056758351577100) (lf 3162383) (lf 3162383))) (node (node (lf 1843345) (lf 8412526037910170271784) (lf 1843345) (lf 1843345)) (node (lf 105565935583390) (lf 9150539923744552026166) (lf 105565935583390) (lf 105565935583390)) (node (lf 57731139018789) (lf 131949851967578) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227975) (lf 7969903257133114802212) (lf 3227975) (lf 3227975)))) (node (node (node (lf 106507) (lf 11274616839) (lf 106507) (lf 106507)) (node (lf 3288670217) (lf 6863008545114027376684) (lf 3288670217) (lf 3288670217)) (node (lf 44535388872717) (lf 12885934144) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324327) (lf 1130517865746268182) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013707411) (lf 92369446043676) (lf 12013707411) (lf 12013707411)) (node (lf 62125695672337) (lf 9150404814656219037748) (lf 62125695672337) (lf 62125695672337)) (node (lf 5704818709) (lf 125358687682646) (lf 5704818709) (lf 5704818709)) (node (lf 7986798647) (lf 1130512371275055172) (lf 7986798647) (lf 7986798647))) (node (node (lf 87421711769747) (lf 8855355975473992138780) (lf 87421711769747) (lf 87421711769747)) (node (lf 1107989974220062870) (lf 1053941277307781172) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 794701) (lf 8412724220483030745172) (lf 794701) (lf 794701)) (node (lf 3195163) (lf 8781623033578455236620) (lf 3195163) (lf 3195163))) (node (node (lf 8338730055520019054755) (lf 8264979106917989695528) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 8486511180285328752694) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 1053968765098475622) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490135) (lf 936845486496284720) (lf 3490135) (lf 3490135)))))))
set_option maxRecDepth 524288 in
private def p44934 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e412e8aa7041e08d475a827b1e55083e0da80b904ba2a9c38f86dd0da21b2c1a9835500aa08dc0f68ec907c60df413681551c5d02e638f81b507be02e487d90bd1db902e674383e521f63b7438f820f15261c74566829f111a222c05c80830db61b441f58eed21ca3c7482980ef1e52033c2578f0d0a86147c55f420f911e43ec76e820f112243f254bc85f1089224638e86db0da2070c0df81bb1e523a1c75085711e2e42148698f0c911f43ec76e820f07d606d41f290fb1dba1c7c54b871d15ca0a7c447808301723bb48728f1d11221b6c368905301de3ca406790df095e43b47868aad1d0e434e2a1851f158d083e43c820f036a42f61f2871f07c60d6c1b78ec900c207ac17482410f1a1ccc3d283eb1dda0c0c556ceed01b20564717491b890611ba43cc1b521f9083e0da871f041e0f7a3c4c0f301f2434a158d0531e39083e1f2820f1e523a1c0da887901722a9c556871f0e3a1b7436883e306b60df4034824b05623b743c48ea101f2440c85e83ef123641cc78b50bd8ee61cdc39a87710e661d5407c808300be42f4018801903d23ad402a8051051239ac7298e2f01a6064c046510380be04e285ec3e500be1dc43b987330e6e1ecc39a910304760e5c85e8eb504060062881c3e506920e5a85ec23b072e083475a491b9d421c7c38e845707ea2a547868171097642f448d478980be1c7c36e86cb031e007407980fd1cd60d5411d81391d6a1dc41a687330f660e5a107ce8700be06d405c8aa70e3e1b743658597220615c4750818f21f6007401480f301fa3b7473583e306b6050c1aa877104761ccc75a878903d20d34020820ea20f1de40f58241220b1d0c3ca51038b1a165c2c481b50e3e1c7436d86d11e2e42142a18ac10ada3a840c590f983b60f7a43cc71d0db61b444e689c121f221e40e181bb1e523a842cb8571137e3c5c880d0850a8521e638f887907bd432e430882b90b620aa43cd0cb0e3a271c38f89bb21f63b7414f8878a1971c7c4dd89c111ea062c86550f9837e43c487c8ea0a1ff1e5406087430ecd43f638f83dea1e31c7c87850f9837e43ec87c8edca1f71c7c38e82b4a1f3270438f89bb02e223d438e89c7053e21e41ef4a6f83aa16b243cc87710f227044e680b907ca0fac0ed8eed138643942c68f1d047b414c79440b98e3e02e405d81a321f63a840d28e87047a43e41f187a506b60dbc3998ec90f1a090487b81e5055e3b7211ed0fb1d4206947438aa7155a054c12e86dd0d9629bc1aa8235846a007c11e4a6f8e3e1b743658eb506ae0824539817314dd43ee0d180b5015e2a9c556871f0316063c0cc81910336007401480f31cd6394c01d808d0eae1d6439b873b0f4e1dbc87c825d046e3ad41048112a1f3068c05d80af0e3e0f7c1f283eb06063bb287bc0bb017243d60f58240a1e71c7c0d681a91d0e3a84878c103031d43be0e980a0a1db0c0c875c0c121d31e94873c8570ebd439638e80dd06061e94399875f0182126424d90dc954f2a9c38f90e3836a0f8a870c04f0141437e38e84a70946437678690851e2d436e38f80c907c5436636d86d1139a27042cb858d137e270c2ad853ca12b01a4849c1ed04a5410684a872a954f2a9c559c6d10d961c5a558c06903da0952420c8650d5a1d1e3a3884095571bbc3958aa9a0821c52553c7210e3a1b6436585ef156a424c55986b7209e2aac5588f1708a62a9c20c85771551424e79586d90da218a455790930c31435e010802d046543560269054a1a7433c75050d1844e420a867c71f031d433625d85b0a19705c475050c987ee416422284bb0b81431e36e86d106f9431638f871d0d3e03341ef50c38e421c7418e86b90d7e4306259869e83f307dc0fc86e4a17f158c85150bd83ae033a85dc6eb0e4942e60a5837ca16f1bbc39647b190b61ec285ac12321671bb419b8354a163070c1ef50af8e0e428a0f8c1f1005d42b638286e70aba1c62855c6fb0e5942a609186e706720d52853c6eb09de155c092850aa14b1bac19c812b06a9428e37387189093212436350a18dce1c0c38b509f81da0c8a3fdc85f0ff5427638f83b107660d14159509b8642033a849c6292126093c55750998cd610642465097881e00643ea88570e614256355885d10be20ea849c6351379424600e802b0845423e7b982c31ff542361da908b83de0aca844c5330a5a0432843c3ff20b9421625a83ff08e5420e3768352a1030c1c83fc78d10ae1e921dac71f076916a625d81c10a6616a23e0c8570f8141f63f0907b906a1dda83cc33906a541de065802e83e307c40f986e48a771c2429d806b096a111283ac06b096a110a839c4b708e541c625f80cea0df040427c506d8da61b7c29e435180560fec1fe813506a21b92835d05320b51c6e373871aa0d31c7438f8c64a0cf0194074828d00f941960768328a0c710c426490618fb6417e42b87f0a0bb12d423545418a821b5429d505b9c4615c4714504f87f2413a82cc4af0b5701ac1fb84448b4f16ac06685a6a0af12bc270505580ca03ac03e5053836e16f425885aca0a301942578444a09f1204256846aa09b12bc221504b84620874017504983ea0aba823c84f102b216c40a50458cde1c92821c61320754106426903f90be217281ec4f109e600ba81dc1f504b540e6637854b18e540de5d990358a962eda819c2fd0589) (q (ReplayFast.packedGroup 6 0x1f470e515384ba125c03486d90da2185c257807d2292017c13f915185ce29dc712914f81821a9c184c76706121eae3a187aaa29b0974747827f00fa38528a5c25d228e01f48a481a504fe38528a4c27f1c251cfe24b87210e3e1c7439f80af017645148a383030f4a1ccc418913b20a612ec25b86bb2292069473f8e7d0d4e190c63081731bb1452674c8e971d2a1a9c32186850bf63a7a89dd12d1d3a06b4736512d834a06a4741473f892e0d6c390871d225a3a3c7658e7501f21cfc84284af09763b8c35d8ee51dd2190c2b88dd90d463baa39fc05f1dc244ec1448e1d1dd617ec09c87710eee1ccc39f87490fc201d48a1c007086544ee0f680690db21b4489d512d94fa125c0f680690db21b4400480dd01b244b470d8ed5051212bc89dc61704a944b606e871d225a421425784bb1e1e29dc74c8f190c860a242b88a4aa25b0364390912d0512093c70a8e2114ee1ae471684ad20d61a942fd8dd2a25b0364034871d00fa385453b84ad20d6388c3218a4a80130b9c38e830321da1e94004805f00c61ccc7398e7b0f32421415186431cf929f604080831d1929de06e80d91c4926e60f680510e421b7436d86d90d96029489f8355021a08ec83b84150bdd22368888069015a1c8438f86dd0d960b6489681b507be0f8c1f2835b06de0d4c07080cf223a44c489f888d227626e41a686dd0db6043472e8e551cae0b9c0d2914293731c744dc8a7d14f2093c33f8a76a287020424b805f01f243b406e80d9072e1b6c36c8e111cca011c25684af014a41dc2448408a2773a248a1913a911b22348a19145057a451e74781a51ce9451674681a51ce5450e73781a51d11223639082d9227e0f948a0888d1d1244ee040913aa2833a3c7538e751cba03e41cb513f833e43821cbc05f069a0e5c09c91330f65223615e8e8d1ce6017c07c81d3014200c4023888d1c3544ee24b872105b21b7436d8ea71cde3a24752805f01f244ec05280a108ea067c086907707de118409c8ead0ee6190c39b913d8fce116a89dc05f0062011c4468e16a267215c3b85131a266011c898513984e63a3a89bc06f0182439e8738748a26b147c0a14783906a1e0a899c72122220b6438f83df21df03848775131a2623a9c13f8e16a26309cc13c8e1ca25b007c390911105b21c7c07080a1225a0334897c1d307bd44b6034912b836a033a4e2c71d138e273433f89c4a2231c7c38e9126815b1c8438f871d015a44443c4899722530b64893c1f5057144962fc84388f13444475a8ec904c2444475a8ec903ce018405682bb0e3e1e2405780bb0346265c77683e307be448e1ad83e52229447e83f83028f131e244cb8eeca1e70c3c03e4789a2223ad476481e7015a0aec390871f0e3a0bd417182d9057200a45538ea1010243cc88c80d91c5e06d43c450f38e3e1c7415c802521e6125c86f80cf03863ca288cc2e300c21c7c06090ed0ec60f9439d83dd0f220d6c1205111836a4442872c25d04a60d6c09c4891a1ca43b478e90df04791e2603081591d0e1e241b181a51121444688880ad05a23bb488c8e2f04fe444488e8ea121a60d6c88c8e2f00ba02b41688eed059e3b74170911f0e661dc43c690f51d920dbc74387892243069409c511fa22202b41688eed223238bc06c82cf1dba0b8415d871f0f4a0c0c1f283dea23b066c884511b806a01ba88cc71f07c6446436e86d102b20df288cd11100a201948799117851201f288ac30320fe0902889c8570f194446056910b932e1faa87cc8590efd1fae390871f0e3a1faa879c0ad0e421c7c38e80c507be0c5407087eb85b605ee16f80b983de0ae2056d0fb1dba02e44cb8eed057e394c07090fb1dba265c77680b9057e394c15e8eb500a202840cd8ea1032202e487d8edd132e3bb415f8e53057a3ad402880a1033e39ac05282e1036a020c07b80ad02f63a1c02f81a5221e04e43b987750e6e1cec3bf876302ee03043f590df1e2e418e7948db789320ac20bdc0ad017243ec76e89971dda0afc72982bd1d6a014405080a508ea0b840da808302f61fac78b85711e52414c78e8db70a26418c2998f0ca0c712641fa806308621f6c39987f109961aa47954db7836a1c7c87c85a68fd711d438e9085090e120c7868f031e3a018c24d83f10fd63ca425b85ad0b6216cc28990629b5b215c3ed47eb8936018c0d480c10ebe1d8c399873b0fe21f7c264858b086105ee77682bf1ca6067c73580f705c2020c38e817b1e2e42142418f0d1e3a018c24d87eb1e5206a40bb80c10efe2ab642c87608fd712dc537417b9dda0afc729819f1cd603dc23a82e101061c8438e8aad1e3a1aec24c800b21e63ca46d687eb0e7e1e0c0bd829d1bb2074c17e8cae9b5b020c22c83f51e1a07542d4400b82ee1dfc3c187370e7e1d843f580c100161162556c47520a612247948f0321be06a488540ad932e3bb406e8f1d20a63ca40568aad1d0d265e0da871f07d60f7a056c589015e02b40da80b921f63b74041871d0db61b4409b8789221e04e43b987370efe05d40bb829d0ae23c5c8428f0d0a86147c4cb8db703aa16346d6510f836a1c7c886c35b07c5442e1f9817708b21e0c41a87eaa2131c7c0c550d38e3e0f8a85ec6dd0da2019c034837d21b52a9e0dd90ce912304e4120888f8eee20d43c9488d81b2222e09c806f041f1dc442b87488173) (ReplayFast.packedGroup 6 0x3043af87630e661cec3a487df2287450c0395193818210cc3b1919190961f7a8bdc1bf21e21c7c1ef83e307ca0d6c18587a50e661d7c3c680c1048e45ea8c7c2cf0569463676d87131dad462e3ca880f0fc5461e04191810da21b6431082e70e421aec8ba91870e7e1e343c887330e761e943b191890d4e3c1c74c8f19095206a406051898e3e1c746fd8c5d053a0c1a8c3c08305ce1c7c38e8ec11d163b1424f86a7035237ec62e80c1053a1d9c3d58306a30301840318ebca2eb020c173871f0e3a45d424f86a71bf6374c62e829d060e1e94399875f0f1a030439f917b82e63a2a8bacec11e0e1cfc25487950e861f8c219843707ea144c78784b70b6144e60f282b88e7f07ac12140ab801202b439f91752302056475c81bf22f63b2c0f590f11d1e034405582f104ba1c7c70e80db1dca414c1478ee900a244e439b878f221a45ca89cd15d0f361f9c89c891b1dc6190c2b882a308ba0aec8c2c4750149246e38e891aa2ff45fc120518393721e4a8c0c0091d7202b439f81b522f63b2c0f58e7522ea02bc178806104ba0d8c88e82411d1e45fe3c980f9137145f614e8c5ca2f30fd428f8438a2eb02b48ae80091d720bc4030825d22f2068c0df81bb1cea3a3c0409174a2f3002475c80ad0e7e45ec76581eb22f24574178806104ba1c7c38e86dd0db21b441f1835b217a03841be8241019e43c43c88e8f0e761d8c06081a91dd212ec25b86211dc23b8c300864318b605cc6e8517b8e3e1c7436e86d1056a0b3c1f1837d02b20a3a8bcc71f0e3a02040418e8f1d96433c8bbc029057145d606087630e761e441b1917380c21c7c38e824121ea079415c8eca8e7f1c7c39f90e2a2e314cc2d8516f8bfa3baa8a0c1591ce92b7e36c86d10c311cfe00480ad036a1cfc7728eb90fd643ec76581eb05e20974030835b04821e4439d87630dba1b4456f914106f9457638e84a50952453e77190851dc1450671f807f20a63ba425580c101a6056470e5139895612b42578ee31dc2431e32183f50ae2117a56fd0c721e23a3c0d490531dd11cfe75c87eb21f63b2c0f582f104ba01841ad82410f221cec3b18e3f00fe035c24f80c10346431c8788e8f03523ba4030807f093e0bc43c8873b0ec6035c06081a30f2a1d0c3f1878f0e6e1f9c39f84b709763b8c770864308f62b0e1fa845a8e7f127c03085b10a2614cc7708601086d0026056871f0e7e1fac4e4915d0012068c1ef83e306de093c561915f228d2b0e1f281a3015e0bb4041825d00d22b0c15f83030f4a1e9c39987370f321d5c56f905301de44ec0679109033212b40c8808d000a00ec15186431cc52b7e39086bb15be2ba635386a51e352b7e38e8adf15d22b8a561c1a3227238d2004c0ad22ba0bb404189c904ba1cfc3f590fb00d21c7c0da83df07c60f941ad836f049e45040048e3515860af471c82891c1e459c24f84ab1c92414c7264ac39c6a017c17680830e3a1b6c368914f1c92414c0778e4d019e12b42578e471c8a150c321851f158500261f28009092e127c25580cf01de078c2d68f18a2830bb4041825d0e4238fc73a805f2282414c35d8ee501ae127c060916f0ec2387439b82890f363a9c77582c103d21a8c1518adf15d319fc57451419cea0bb4041825d1dd212ac8b78e1d0512450475390cf2212066407983971cb945be02f803301a644da8a0c25d0512057c8a0400981060afc06a8008a2db4214784515d93921cfc3f590fb015a3b2c71e916d01aa01fc173825d0e3e06d48ae83df07c60f941ad836f1ce600248b382c31c360a24752516d8e7e1fac87d871f03460f7c1f1836f22d9272639f87eb21f602b438f89c91d9638f4173807f01aa06d41ef83e306b60dbc7398e5122ba45a48b6d15f228945a602f914aa2bb127c2558ed520a63b62728c0f301f22a9c7464a059d2a421474b49c9a2ba02b417680830e7e1fac03487210e3e1c740da83df07c60d6c1b789c91c6a394415e8e3922d21aec72486a722d6383c13f8a61053a28128b5c0e7229945a68298e4d095606b48b38e0f009641528b3c05f01b209fc060875f0ec61ccc39d87490eea459603780030271394602f83e505da020c89c914f1c9203bc728871d138e033c32184ad1c8d39461408e50a29f037424f914e86130c240605139834a457c71b49c98e421c7415f913913924546034914904e6039c737914d809601f289cc2bf07ca020c034805f227206948b2827f229a03bc0739151093e38928a6c0d505da020c06780f9034a017c24b914aa27301a48af916504fe44e470a8e8901ce012c8a651658e421c744e4c9c7139a19dc35c89c8a2c71d5c8b0c8590f4d4576056873f00d21c7c71f81b507be0f8c1ad836f22ba39d402f82ed0106414c77280d7093e457c747914701f2452a8aece7505da020c77484ab22ba3a3c8afc1d3221145760d6805f01f2457c3ba915d0e76064c3b18e5d0182034c0af8e1ca2bf06b4881515d8ee61dd439b873b0efe1d8c0bb80c10ae2034406b8ee31dca456e25680ce8e7f06d439f5159a2aa03028a5d14b018133564258774998f1c7466a8ccd0cfe331a8abc06900f945563ba915390961d8a8a5c765137341ec09c488d84fe0a04716473f81c222340f68051222201a4056871f07be0f8c06783e506de44744dc82bb14fa1cfc12e82552296454c12e8eeb050a))) (q (ReplayFast.packedGroup 6 0x394602f8ed91da239440d69134a3db0fd400c51eb8e3e0f7412790c4a38b129c25191c4a3d309d475151e781be46a28f2c0fd154d478e06290e093731c7434b869f0d42125c184468393721a0a8f0c13901f203d472b468380c21d943c980c10d0609228e7c0c1155a1e6a3ccc8570f3146de8e791b71c79477e38e8ed3210a3b4288cc71f0e3a0ad415c82bb03ca44628eec1eb0c0209228edc06121ea091c3008ed0a3b329dc87a51d790961e428eac1391ce5474e06c80d51c1d271636c86d10c3227128e8c25f04d2385a8e7c2c3057e3a928e6c84b0e99472e0308269223547263218ebea38f1c7425284a9238b3afc8428ebca387017c060915502854706289851f0b623b128dfc0dd01811ee642f87b8a37b0fe424a51bb86c6302a241c71d210a11bc72284831e0d331e38e8cc5198e19e466851618f36458418351b7857a38e28dac71d182e304c33c8c0a8117022c00488f18e3e1b7436881b506fa0f8a045c00911e2022a17fcebf0c023c12045c2ff0012022c8da91b71d7d46e68758306a36f0024056871d210a3af42fd8ec6a36b02b417f808b0e3a17f48da90851e2946d605691b38c0217f4785519f86b643d28c2c71d1d163a5c30090851d29022e0df90f105fe0024056808b1d1617f474f40ab82b23862045c0ad0116190c17f856f0e421c740554a97a07e204a39dcf07155e3c6239bce45155e3932399c5e308b71b1c54b88128157377433c86b91bb1022e0df90f114fa0bfc05680ab05ce0974004871f0e3a3adc74680610c023b448428aaf230a3b4c76c84a5035215c4060875f0ec21d8c39987370e761e943bf87e70f22116c045824106b60f741f2830b233719e433a8ddc81170aec38e86011da2421476984a50e42004c00b81e702ee117c22c8ea5032219d433f808b1bbe38f435d919981ca462602880a088b7018425282e701821d8439b87e70ebe1ccc3d29119060e005c33a845e85ff06fc87880ad01560b9c12e80090e3a116c8428aaf05fe23c475b8ed91d1a3b4c2559187837e2abc76c81a9010a018488680c1230b036489ec1591c354436030871f0ec61cec3c8910d048d23c60ac919885ff06fc22d8aaf21e202b405582e704ba002417f88f10c8645f4745913d1d8945f6041806103d61cfc15191538f1e450e42c879aa27b02b4004825d0156116c0df82ff11e2190c38e86d90da215c430c8dd095d312bc06748f1810606fc557871d210a43c474b8ebf1e2606a40f584ab22320364471c1591c450bfe0418aaf0e3a421487882e704ba0aec15e82bf11e21a8435382fd05fe238c74b8ebf1e2606a4030873f095643fa53bd1530f21238e12e871d094a190c53b913d00c22ba4471513d84ba12943218a7701061c748cf91430e761e4439f8ec11d163a8c07284af0ae20144270913d195d450e38e87631066030434581a90b26166c7448e991b7e32bc02880e5227b076c0504a77810639347598ec51e32014403080e5014a1cfc23a84890f1e3c0439b83f3227923c655790f105ce097453b84a50c861a14419873b0f2223c47628dfb80c21cfa478c25d0e421ae438e88f11bb21cfc574c5711d1529de15f82bd0576020c557871d210a43c41738e471d2e3afc7568f1300c21cfc02884ab03521e3c3c887370e761dfc3b1883301821a1406e829d14ee3c3a557c4bb22e129de38e908521e23a5c07284af014245c40c88f13035205d407b913f1cc5116e0df90f1015a02ac00487210db21b44310919b155e29dc22d86b915d1116e15e82bb01064604173825d0e3a1a9c8d382ff053a37fc6e88dfb0cfa039448d845b018205cc2cd90531d39116e04191810ec21d8c39b873b0fce1e4439f8ebd1d7e3a8c1fa845b00a246126fdc08323023b047838e990e7e12a48a1879095d31c7c38e917d1bf529de557919b010600248c086d10db218840df90f1015a02ac173825d0e4229dc74581eb0e7e1e343c787330e6e1e943cd82a30c863a5c48d86bb1d320374353918894ef1c848cd80830012460436886d90c4202b4055825d230e1aec5748a76a36319dc6eb4a7785ce1c7c38e8dfb1ba6317470181590d0229dc8bd5187a3362abc00491810da21b6431080ad01560b9c12e891b230e46c40ac9080a3631a9478a51878e3a190c2b78dd0a1033afc711873f01b24202557c0ab015a461c557849f095612a478390531e11461e06c80d523612abe3f5919b00121b4436c8621037e43c4055825d015a2abc8c351b182b2383a557d181037e43c41739053233e0afc557519f810638ec71b8e4d233e1cfa8cdc009230202b405582e704ba05648cc8eb71da2386c25480d92336468c71e51af8ebe215c3aa519b82b2466a8d6c0e5091246ae02980a4a3331c7c38e82b523321faa8d4c0470141469e38f871d18be19dc62d51a5808e01240d051a380661d0c03982430e92005c39987db0865246e256891aa34312942548f04a2871cec0b9919c8e8b1f9406087450ed11d0e3c687950e661d0c3a487e32285466e004919923021b4436c8621037e43c405680ab05ce097475b8ed11c3612a406c919b01ca06fc8788e8d14fa019c38f83e3019e0d6c25882471db2467e3c881a90e7646763b180c0a3371c8435d9196a3331c7c38e82b5059e0a3a8cbca7705ce1c7c53e8e8d1da23b5470d84a90d4e374c62e8173232b) (q (ReplayFast.packedGroup 6 0x1c7438f82bb0d961b746318c27056a3a345b892031d120d4c1608b09240e38da5b8c71d05761c7c15a8e8d0dba1b445c98b71050e0de2631d0690d961b74368871d0e3e0efc5c98379050e0d4c38b8b090722318a887c6cb0dba1b4438e871f21e20dec5c991ff184e0e2c38b8c6295870a6c561912f221d315e1058c56a25f0aec87d90f120d21b74368871d0e3e0fb41bd8c2717260efc76f92011d99443e14d8ac30e3a1c7c7488e8f07da43be1f38c26a1870c2c3508694958b1a8434b4ac3857643ec55c8e8d1d1e0af415f8e891c6e014404586dd0da21c7c87783dd07be47ac19ac1bf06f90a6e36e86d10e3a1c7c19a829b21e247840dd837d07be093c4cb8ac485370aec19a90fb1d1a0a6c15e87ed932e3a3a3b6c6f90b1e1cb214dc2bb066a43ec746829b0eda1c7c74490c3037e0f8c1ef836f1d16018487a8795101e1fb41f582bb21f629f474690bd01163a3c15f8e3700a2038405280cf08ea125c25c84bd1d2e2b0c74a50c38dba1b4438e871f036a0f8c1ef837d049e0a1c562d0c30d2e022a19ac76d225e3a448788e7700be0aec87d8ecd0536443c75d90f50f2a203c3bc871d0dba1b441c08bf5158a0cd486781a3037a3be42cb8140866b44bc3b68e9121e239dc02f82bb21f63b3414d910f1d7643d43ca880f0ef22b1419a87bf0fa621a40798139027e06b437c872ca21f0aec87d8ecd21e21b74368837b221e3b7c900c2bf2401443e36586dd0db21c8438e82871d520d4c2f88afd041630223b6d12f06b6443c87891e11cee484c907876ca4270d6c8f090f106c639da89acef3094a3bf23b6d0f106b6478473b805f05761b2c368871d0e3e3aec9098ea9051207b41438e1f056e1c5c76f91311d9a036415f806f1c821d2c85b88591cbe1db407a913507060e1c6675213a42606c486752138dba1b2c100835306b64784368871d01fa397c1a68b1b0716484638b8b7ca41f0d6c8f082bb0e3a1c7c1b183ed1d7606c4143911d056a3aa472082c11d9948060d8911d1c81478638f916b83760f8a887d12f221e3a42897c2bb0e3a1c7c8b5912f23c21c7415d871f21e20ad41b08e72a25f45ac1dc86dd0da21c7438f920f077a4804878912ea41f45ac1dc8ac521e24802906c1e5056d0cd619a83b922d60e9c1998331240243c436586dd0da21c7438f837b15fa482e1aa9205836203f40c7520185761c7438f91e1856a3a328b5c3b9053645ac9029201078e0ef48f05209807201ca8f0cb710d961b74368871d24120a341438e1506f23a2c38b8e9f00ba43d460a87950e26203c74d877902b605848f08e6ca4131c741f68c7896ef18946674b7185761b2c36e86d90da21c8438e8e89058238dc1a9920906f2093c38b8e9f0be2481c5b88b770c4a2df2903c2bb240d482638e8afd240f0d3442e8e56a4031c7460b920107721b74368871d06f20a1c74783ed07ce3342902d16b0e3a0f0c1dd8cd12402480e1dc83ed050e0d7c74552018d961b7436c87210e3a3a248418b7f041617c46fc516b8e3a45ac1e183bb19a247fe38f91fd8362074c0c5516ba1e20ee456283bd21e21b74368871d0e3e44be1bd8bf5175206c40c581db0aea3002562c6dd0da21c741bd8c16866b0e8c1d2833506660cc414d8ac522d62ae470a80e70576265c74782bf1c6e44bc8d4517b82aa0df2897c71f036a44ba8b5c2bb1d22387c8a88e4101be066c8d4515185820afc754828d1dbd2b165628e910362447472080d322a143c60dc90f0a2a344c402e82bb00de1d243a5885710b21e343b690f51d7644d472082c1057e3aa41438edea26b1c7c85b8e5f022606440c5818d018a007405050b78e3e42da898c71f006600d47208e5f216f03f40ce818c958b1c7c55c8ac520b706d41ef4ac587d60aec74782bf057a38dc744805121dd2ae638f81bb225e062a4e6c679015927160dd90f10dba1b4438e871f05ea022c1f183df226a0df242ec0e1227d166642f885d216d02ae17a90e3015602b400485991389223674686431d2d166617a80ab0012438c85e826704e609fc751916b1c3102ae36e86d10e3e06d41f1888d06fa1664133827f015527061338ebe9377099c7454877a0b638522cdc2671d89166687d81b50da21b7438f83e3111a0df48788a7d23e60f7c1f290e3217a1c744e689bb138221dc2cd869f0d36033c2fc86a101a2075c0f1917b11ea16b42cc81711d39166e24b84b9096612fc2cd90ed01ba3c6478785711d31166e0b9859b1d39223638f81b507be0f8c87190bd21f60ee438e836f111a1a5c34f82550d42125c25984bf005207b45538a7d227626f438f83e306de0bd41ef83e522a244c402f82731d4a38e475782e101ae0c224dfc71d15ca2b445638ab90a3e114c782488d85ea1b4436d861323e2150c4df915123de2234563851f05023c2a446c2f523e247bc44686db0da2150c36587170ce647ec25991fd159e165c56251fda3de0a047858f1b1556147c2a285b70b822b028fdc0e7019d47c6390871d20a612fc4e1c6bf0d3526fe4e0871f1376273436886db0a8626fc2cb89c322be3a724e1c17111ea076c2ba89c2a3df0a0479350e38e3e438c8f786dd0da247c41be51f98db21b4438e91f78c3a1a7a8fac4b3019d47ce17082e31d6d47c60ac82f5052947be17a808b0e3a1c7c8f581b507c644d612790c30d2d) (ReplayFast.packedGroup 6 0x203c3ad4add806600dc71b8a419d1226de07182d1064523ce142829a91671efc14d88b3071e0e4c4db88f29407038c1689188936f1b74368816502b638541bd827f0fd923ce08786cb0da21c7436d850b0e32365c667811103a626da459c10f0dba1b2c1aa871d165d22c636586dd06a91d063d08019101e1d02441ce830e4e3a1a3dfc8b111061efc1e188b305361b2c36e871d06aa0e145bf48b58da21b6c2a1815b0a7122c645988830f7e2dc456e871d0e3e22c460b88b517ea0f141e388f303a6072c0f0818b1802395c2c680351d3a16b482984971d32036c4fac0c121ce01c2479c8f30f7e2dc456e871f23fa3852479c71d11661efc5b88add0d961b7438f86db03a6072c0b2894303160d542858e5715fa04445ed48b38e3e48143df815f1c2a220c459829b04ba09b413c89f491671c7447983c3116527d65208e889107220c5018e6d02a627d252ac6b30d35280e38f8a030362062a501c19913eb1c7c38e86cb0dba27d41aa8b0893eb1c7438f8b93070a0a6a441c71d0e3e2e4c1b087bf8e3a1c7c3df89f517251efe441871d13ea22cc14d825d0d961b74368871f0db61efc57e835306aa47948498e8b04da38541f1816302aa070c74d853d1cda3a7428b8be88f7f1c744fa829b06620e8c3df87d310d20e4c60a871d182e1b2c36887190aba15945f4876d1801220e38e89f511062ea438f91fd1d2127d6501829b0d961b7438f8a551d2206c44fa818f01fa0d5252ac25d14a9304e0da89970d961b748f28aa7223a0d54014801d0fd608ca52ad0db21a606ec0df8e6d06c629068498e8a94071b2c36e835313eb0a6c36586d10e3a0e341c29210939315d45b4480590b62012441c8830535230e66a879c91071c7c1f283dd0d961b4438e83950712305460b8bf50e3215742b28be90b4e165c77c429b8d961b7438e871f0536220c50a88c30362063c07e89c913ea0e0c1aa89e09393290409b86dd0da20dec38f88c30362220c1ef48c38e3a0a6c532871f1406220c50a83bd20b63a42441c71f1186304c74881b507c6230c6098e910536265c36886dd148204dc1be89c9036a1c745258a65110607840ee8a55019e163425f8e9c98271c7414d8a4b0e3e06c40c581db0aea2952461ca41026e1c7438f829b1406299436e86d107720f0c461485190a62142520c71d0e3e0a6c5018a650d961b743688a4113c20d546098ad9078627d40a9837a98271c7414d8a4113c21b743658355021e304a660c7670181304e0a98aa095b33a448788e7694830d2438e871f0536280c5328a411cda06c488e818f031600a400e80fd1caa0d34737823303a628541de910b1ced2906878829b0d961b4438e86db02b6054c38c8e9b0a16298c51e83870a9227d40a58a40954339b48f28e548fff1ffc40888668ff3216c3fc4a7986620e8a461c37b13e90a6e14d88bf118629e456c4a898e3a1c7c15c4a7998263304878871d0e3e06c40c7911d005203f415c86cb0dba1b44390871d05b62a841bd835515120e0c53c4cc19dbe1c7438f83e50362063c0c5911d005203f40c88e411cbe01fc06a803b011a1d5c42c87a706060b84631c2b91d99304e8788c6318261b74368837a98c71b743688c5786f62dc61f2871d0e3e2dc4897906898270fb456ec71d0e3e2b725bbc6a718c12b9638e871f152a2b941de8aa095b3230c45f829b16ee2b647454b779d221c7438f91111826093c5bb8a9515ca0ef41f68aa096ef3a3c74886cb0da21c8438e82d904460fb438b8e9f07ce33045bb8cc498273a3c748871d0e3e0fb41f38add96e2309a56cc8bf118608fc1f688bf1d1e230c748871d0e3e43bc4618e910dba1b441bc8b709573018438e871f21ea090489c8e8c918722fc55c90e31d1d22fe14d8997117e1b2c36e86d90da21c8438e88c31d222b64189830f16e22b741de8e0906f20a1c1278e9f0be237fc3118df895bb22fc4618e9115b20c3c5b883130dba1b4456e8c09849e0de256ec71d0d2e331c7504ad991863a4445f86cb0dba1b6436887210e3a2b941de83c315422a2418e8ae306f20a1c1278e9f0be22b743118ad896e31c745b883bb078633425b8c71d182e0ef45d448c3a1e21c7c8fe86dd0da20dec45f871d16e20c4c5728a8915420ef44618e7696e31b74368837b117e1b2c36c87210e3a2dc45d48ccd19a20f0c73b83631d760a1c38b85f11df6333c3178cc096e31b74368837b117e1c745b883bd0776305a5b8c6dd0da20dec365871d1cee230c5448b7104461c5c77d8c09182a18bc6094b718e3a1b2c36e86d106a62bf41c88c150e32158c2b28bdb0afa3002461c6cb0dba1b4438e836307060e2c75d828706a6484245fc6cb0dba1b4438e871f20d22a54189830f184e22fc46190f106f62e4c1df8e7706c60e0c75d8b09050e0d4a561c6190c3a273625e869a9187318c74848bf8e3e1c74630906907ba0f7c06681bb037e1a6c056910f0cf2093c62d429b8dba1b4438e871f053641a45618b71117e43c48f081bb07be0df418e824f18c2316c34b89cc917f2dc415d90fb15861c7c38e829b118622fc7468c571d16443c17481eb037e0a9c1f1879d06b6212c3c890f498af1b2c36e86d90e421c7438f82871d120d4c2f88c571611443e73686dd0da21c7438f8e8b06fa0d8c5c94b7195860a6c8878b70a25f0efc5c94b719d22)))) (q (q (ReplayFast.packedGroup 6 0x1c745c78e7d0ae2190c6ee8727220f23c473b4b8f8b2a033402e871d210a11cc73d83ef0c0210cc3f1880f0f2a09b4121489184e23a122cac71d0e3e07940f582b91ce50c2636e86d1026e0c242ca917f07720d9c1c0826d2416224490280d3036e0d9c17781a300ba2e3c7748e4d21b630548838ed8971f03e41b382ef019a017438e871f171e0e7c9138247048217e40f281e70d3e0ae405c8ea51dba38f43938a03038e2eb2913c1a30f2a1e44407884b0ef21f140a183cf0b1e165c61581cf17dd48161b3826d05de068c4454891861216548bf8367026e1b7436883b9070209b490582ef00ba03649138891036e3ca404082ef0e3a1c7c9028ed9073e2e345cb9239172548160d180cd0e3a1c7c15c82b5005a0aec23990ed094a3c4a448c05d05de0d9c13680d9244e482c04081b103462e3c448872709564812448c71d0e3e224487782bb0569489e066871d0d3e1a6c2fc86a1244e091a905c2ef0362068c066871d170e2ae43ca878d0f22203c42b884b0ece1d443d287c5079e1c9c750869b0d42482c74780d90615482e066871d0d3606c40d1805d0d663a6406d849d018200040394b8f8e3e2e3c5c6517f861209b40d8920b1d220c2409b86dd0da245fa913d07f0615165609b81b10b2a489c4788e90a44f0c2413681370b2a0c2436e86d1241645fe1c0836322fd211e42d88470d8d45fe91881a300ba45fc06687210e3a1c7c17182e905e23b7c7668efd05720ad486d869b005a3904359831308e63bd42488ef308f627b2905c13711e1165618481370362068c36e86d107720bbc1b3838124162dc42ca8b87036e489c91b8ee92477036444552398346033438e9239048e1e544078767018211543408f131e5242148fc5239819a1c7491d5237a44e0d9c17781a3019a017438e871f246e2e5c91c880f0f2a091c91dc5f90cfe1a7c794523980ba1de460a523781020bbc02e871d0e3e0e7c0b88ed905720ad486d81e50576393412080d300661d6e046875b0f2927e638f89f9077a279a913c2711e4d47160f5839f22030aec1504b87836e3a722cacb7106ce482c17783e50e3e44042ca88b9877a2e1a2cac1b103460174390871d117248dc28b851f0b16165474d8e95180e42148e285bf1d2e0304229876317a2212c2488791244e2ae291bc8b90b1204dc0d881a300ba1b44390871d0db62fb429e8543210a3a5c251845317a2471406091c30ec6004c42587910482092491385f90926416424851c58e3a42140d880cd018a036406980db1d1e38dc74c90db0b7e223427086b31d4144069058b8f077a05c40e28946971f1c7c5cb858d039a2e3a184c1370362033436e86d10e3a1c7c36d8e8b11e206dc1c08ebb1d8a0c2461085711d7e42142398ebd0a8600b428f82b91d6e0e7c5c583bf188d308638f920b07760efc62a4309836e3b148e2813711e23aec36e86d1070206c474580810346033402e871d0e3e48dc764869b0d42308475b82b9056a00b415d84731d7e15c461583171d720364172830898571c7c5d08cb30786308a610c1b71d8a04dc4788ebb03623a2c368871d0e3e1b6c1cf81cb1856308c2b885971d7e44046105237836e3b1409b88f11d7606c4745871f0e4e48dc75b839f039630aa91bc1b71d8a04dc4788ebb0e4e1b74368838103623a2c066871d0e3e0ae401684731d7e15c41b08bfaa46b0174131803700dd48ce1cf83caa4631c7438f81e503d6318a917c5130b66169a916c5f90d3d48ae76e8cd11d6948a634f8eeca44f06c412e826904c629065208e8ea44b0bac1708edea447033438e84a1094a3c2479492218c261a7a85bc033006a38ec85b8e58a38b1c748e2521f85e63b7290ec3611de5486e066805d0e3a3ab484284731d560fbc28f8430a24b0334064871d1de642142398ef1005a0fbc28f912504b5486628f8c46a42f0d84766521586c23bf2909c5f904a948460d180c50e4e1a241e786a107ca0caa445c05d22ca203c3ca824100260014445516580ba1d443bc9164a41f12ac86f4a7794ee091a905c71f17f60ef45c652078e4e0f3a902c0c1079e1d94901c8350f8d48061388efaa3fb0f9415d8322a3d7436c71a51e58e3a128c2538e7d210a39ea8c4cedf06ce39d2897cb71184d2ab600c80c1155a1cd2753c76705421e8640787a081731c7438f8ea701723b2a877d0ef1d4133460f78cd0a21f1f7c21850ef873e3b72873c4731dc51f6642587d8a1c71f2c3f250db8e3a1c7c16582b48f0b1f244078784a1a746bc06050698ec20302704c0c1099e417c3af4dff9d960e7c76f4df981c60c8a668c71d0e3e0b2415b4ccd80aa07b41194ac38db21b4438e8ac2998b01740698cc4998f03141914cc5811a01c460bd1cd0eb1305607c813897b70e7c1504ba981060a8214dc7bf11660a6c87886dd0da206c488e910b06f52a9e34886d90da21c845ed429b954e2ea445990f10f7e0a6c36e86d106f6265c13f8ea6954f22cc14d825d0f7e1b2c36e871f182a2a9c9058232954f43c436e86d1005207b45538380982b1c7c00e8be98362063a5edc617095e1ada5d4c27905352dfe390871d0e3e2cbe15c82dc8f77216c3dd48f383760f7a459c8b31d1e0a6c1408e9e916722cc72b829b04ba23cc0328049161303a403e48f391e6385257ec6dd0da20de23aec7cb0eb923ce4798e9e8eb7) (q (ReplayFast.packedGroup 6 0x1d9441a87c70ec6212c3ef876110b21e6c3af88570e9200e41f8843300e617e412e825504b207941ad82a123fa0f2a90cc05d003e00c49144f0b9d0639a472680f9032605d273cc3c11cf249540d88309222229f41e481a300ba3b3c060876310961dd490c925924b60e7c38e871f1e16070490a8f129e170e7c38e871f1e16485473e4f0b83620c248888a7d03460174060876310961dd40d1805d1e15496e0d1805d1e5207047858e86a4b30e7c21686d10e3e1b6c2c481b30a86311c3938e871e2e147c2b88c44988f1b6c2c486d1085a150c38f8c55188e15c492bc51f1cf9495618491110362494e14d924d911a3a82924ce471ca615c490fc64308bd486673c81b10612444453e83c9034601741e08ecf01821d9441a880d1dba3a347698f01834606cc0db8e731db2147c39385710b413b3e175921e9cf30f241e081b10612444453e81a3019a032402e871d089a11bc23984811cf23b7476782f32426030273cc02d07920f040d88309222229f40d180c900ba0bac0608f0124263c0c7498727073e06cc2c4842d0da21c7c36d8543243239e2909c76310961f7c3af88570e920fbc016805d007201cc219825d24253c060d88309222229f41e481a300ba0bac060876310961f7c3af88570e9203240db8f01249a00e42fc922980e6097412a52219d2600e403843c9878212a425381b71e510f061e680cd0e3a1a6c35983c1094e126c0db8f18878348841e680cd0e3a1a6c35986a10d3e17e40d88309222229f40d1805d245249241e084370866147c1f783f508e606cc73e43c194fa068c066871d0e3e1f7c3f0884b106a1d8c3bb80c105d63a3476a81b3099639cc23a80f90a3e11bc0a18ed307920f042b88c54a493017406681a3061244440d88a7d0e3a1a7c2fc922124520f3434d86b30d4206dc76c8f1905d6133c06085b30ed2438c92452518a26493e07c813aa493017421b84330a260fd42d3924ca4531c743fa87f710961f2c3ef8769086603041f783f505d611cc7695221836248840da8e90a443033438e869f0bf2068c02e90df036a06cc73b80f92441437e0db81b51df10f3618481b10346033402e871d079a3a3c86f8edf037e070c0048e751dd21a7c8f580f90bf23b8425392218a3e04ec83e8436a1bf0c241e680cd21be457477691eb1dc2129c0db8ee8a1bf0c2488883cd1d9606c4747839f019a1c7438f90df1dc2421477191eb1dda4856321856f189d47ae38e9220a1cf0bac1cf8015002e05f422b82a6a1bf06c4184911114fa0f3476582eb03460174060876310961f7c066871d1dd6437c21983ef07ea439a86fc0cd0e3a17e42fd92289e1703e41b08138951f147c3938c46879b06c4184911114fa068c066805d0e421c741e6869f0d3617e430986a10d7e130c86f82e5036606dc54780c10ec6212c3ef8f0b232a3c9c74291790a3e3c5421c83ef08e5465614191249e1706c4184911114fa0b940d1805d01821d8442c877f019a3a547848ed11cf63c2c1cf80f9050605f48dc8571057e120c7824a8f8e421afc2618309222206c4066871f232a3a547848ed109460e7c782848312362a3a8cac7210d7e0c2488881b10e3e129c2508b871db23c4c1cf891b1c9a2a3e16d82bf151d449602e9194a1bf06dc1e68309019a1c7434f86130bf206c48888a7d034601740d981b51cee48dc7788ef90a3e129c3a28436879b06c4184911114fa068c02e8009246e44948f583092222002491b90df079a129492443cd836e06cc1848009222248dc8f590df036229f40d1805d01821d9441a87c7079a1c9c5c38ed91d060e7c1b083ca879b06c4184911114fa002491b81a300ba03043b288350f8e06cc8f583cd242a39cc1cf8e6ca42b06c4184911114fa002491b81a300ba03043b288350f8e47ac1b083cea1bf06c4184911114fa068c02e90ef036606dc7438f2921be03043b288350f8e48541e551eb80ba06c41848009222248dc1f391eaa49b033402e871d1e2642142398f0907de10ca924c71d09564922925c72701f215c40bb85810b39492625481b7220d491e8428f12a3d7444453e81a3224b06dc7488efd1d9a3be40d991eb1cee030407c876110b21dfc3f391250c8615c40bb92458b0e1172892c1a323d603043b1884b0fbe1c747799125210a0d6c77892438a3e470a8d0d1a11e1a128478b52419df2070473b523f86f6094a91ec75f018148e648d8ef2a46f48941728ecca1d343a4060430983660c22905c0cd0e3a1a6c34f86d90da21acc30e8f19210a1264789520594fa3a340f58b8e940b1c7425184a7140943a6874830aa3d71c7425184a71de647968428ef0a2db45b417882f31d7545b676482ef1df9441e8b68f12a1ff15c477148919d9a3b4c39385711bad16563218c4e861306dc18481b10346017438e871f1cda39c474180810b2a47944488e73057200b40f78e6f04c643fc74382f1220e2e3c06c80d323d639d2883c0cd019217e430084451cf543fe18481b11cda06dc74180cd0e3a1c7c4488e73057239c40f78e6f04c647942ca80810346017434f869b0bf245fc5c782ef220d2e3e87f824291230c240db8e8323ca39c42ca81b11cda02040d180cd00ba1c741748b8f1d0e1a7c34d85f91122090c3ca880f0ece03048bfc0d901b639d43598e7e971f0c2473882e9036e3a0c8f281b11cda) (ReplayFast.packedGroup 6 0x36c06683cd090606d438e871f248a313c62a926b0e4e3c02935cc2d0e3e491462a80cd0612013c06c80db079a311c0d98e871e3a49ac62285170b1e3c942df8c48a4d7068c0d88309222229f461681b3036a45fc066804f01b2036c1e68c4724d61e0442587751d0e03e402e926d8a2604ea922c1b5019a0c2402780d901b60f34623917f073e3bf406984831de6190c616871d1a1d45fe0668309009e036406d83cd188e30b40db81b522223b3476c8edd1cf31c9c68a4c478e3a1a6c8f58ee10d663c1a616c3cd036e0334184804f01b2034c06d8c2d24b206d41e48483188e3c4c393911107820e7c62bc71f1869311e1e681b7019a0c2402780d901a6036c616925922220f040da83c9073e06cc36e86d10e3a1c7c32181cb18ae309a616c71d0d3647ac73c8f06879b06dc0da81b3009e036c069830922221b4438e871f0db610b42a18c2d079a43fc8bf839f189e311462a92670c861c9c62392451d05499e794851f1d0d45fe36d86d1085a150c38e8ef91cee3bf477a8e410a3e246c7808da4a1ff1b6c368842d0a863b347398ed91dba147c3938da8879b30b436d81b70da206cc2168543036a013c06d80d301b20c2488890dd21fe45fc1cf9245188e15c41e68ee8a48b488c54792399c9a246c78c4a8f8e3e2a3a911ce5312363c72623cf171e261c9c62343cd8612444402780d301b606dc86e81b522fe0e7c0d990ff01f230b405881b114fa0fd42b88f291c9a190c1e68eb3050e280c0e389b6a2ff3be477a8e410ae248e287fd25b1c6a246c73f50dd9db238f476a857112363b4a616c6db036e1b440d9842d0a8606d402780db01b20c2488880cd0e3a1c7c34d917f0e8230b487f86b31bfe437477450ff8e3e3bd478c839f21bb147c6224c2d8612444402780d901b6033438e869b0e8206dc0da80d31cf23bd41cf8c2c9cf31acc71f8ee9123643fa616c1b3009e033438e869b22fe1b6c0db86d1085a150c06d871f1e32147c61647419d961acc76a43cd80ba00dc0f48741054d013e18481b1019a1c7402783cd1d2a42148f59254879b013c1e681b10612444453e81a3019a017491181b3036a06dc90990dd01821d843b28859106a1dfc3cd87e7101a49b48f5924502ee499c73c52458e3a49b4842926f24d6498c07c817d073e3bcc3219244a4d73a1c9358efca4df3b348ef8e731db2492c76e526d9cf63b44778926b81f249a61cf817ca4cf05dc0bc80f9073e39da932c00700e1498e73b8e7d24c3439c90f52418ed20302911c04f079a06c4184911114fa068c066805d0e3a06cc0da81b70792484c1e090dd073e03043b0876510b220d43bf87c724464904842925b0af603e40ba525b9d0615c473e52599e5215c48635241a2220f041cf8f0d1e1239ec393836107a1488e0d88309222229f4066804f036a484c0d1805d079a06dc86e80c10ebe215c3f8871d0d3647ac35086b31e123c1c2b884cb24be3c1290dce87094a39f2909d21305d60bb477891eb1df9484e8888ecd1da247ac767473990961ce2880d1df094a3b72785cecf1e154376066871d21ba483c7849223248d437638e869b23d61acc784849d1e0d431e38e90dc87931c747788ef9210a15c477943c1a3be15c476c404f83620c248888a7d034601741e083c9009e3a84746926105da0302780c6431de539e607c8e72809f3c0402783c1085a0c2488886d10e3a1b6c0da81b721be3b3477e8e791cee150c28f8ef30c8615c46d24f0b9d9a0bb477e4f01809e0f241e081b10612444453e81a300ba04dc0df92411d9a3bf417680c10ec221643f38e79218e3bca73cc1b10612444453e83c90346017402783c11dfa3b3417680c1019a032438e847324260fe47774e438a3e04ea027c3c907820f340d88309222229f40d180c900ba0ee476780c10ec21d8c3b28859109620d43bf879b0fbe203493081b3036e220c0278e4302ea499400980f701f20a8472a82bb24c6217473782c11c69390e0db81b3061244440d880cd00ba1c74877839f1e0239cc76c8ed30a3e11cc1f78430910729f438f8e4318aa05f407c88829c8743bc1cf8e731db21c9c28f85a0809f06440d88309222229f41e481a300ba0f0476780c124c206dc0d98e790eca20d43e3876310961f7c3b088590f361dfc1e680c902e249940278e4322023c2c8f182bb0542486c0f48e6ea3c7033406287210e3a0284053802100a611cc2464f0b8db61b4421685430e3e3c2c7298a8f1c6944068888ecf050e280c8498f0b1ca60d6c39383d09c871b6c368842d0a861c7c04381931e1639ac5478e54809f032406281a3061206c48888a7d079a0f241e08ecf00ba030493081b3036e49948fe8e790ec6212c3ef876110b21e6c1dc80cd0e421c749319267009e440492d921b0576478c72192590921486e0d88309222229f415082a503d23ad475986432435499e01981b10612444453e83c9034601741e08ecf13e9499636d86d1085a150c38f8edd1ce62a3c76c52638dba1b44143837b212549861e483c1061206c406680c90e3a4954239921307f23a4a92fc47508dd497623a84c8a20339cc71a8e6f23c607a4880525b819a031438e846f0146391c2b88e4c809f0c2488883c11d9e0f241e681b114fa068c06280c900ae013c71e91fd1c8549661fc8472a4530964191835b07ca0f2a8fec05d0182))) (q (ReplayFast.packedGroup 6 0x204027805d01821d8c42587df0eea4b048888ed325a63b4455784bb24a239ca969c3f525a64b6e027805d25b316c42898430a5a744442588ed5251217ec76d52c19b6e0bcc04081a700ba03043b1884b0eea15b402792cd02de4b4c96b856f1e0a2abc25d92c11cf94b5e027805d1d7a2abc25d8e7124a349442d852d580ba46240a08e74a5a70bcc04081a700ba03043b1884b0f221d7c42b8749085a114475f82ff1dc609a4121800500dd1146040805d0182114475c92d18ebe215c3a4805d0e3a1c7c15c81ef1d4600dc13a806e88a30fd402e80c10ec6212c3ef804f0e3a1c7c30092890872144c2d884b105723b940f2927a82df020402e80c10ada013c38e871f19a2436c15a82b9057600940f2816f1c7211447824e39897648e2228c76110b21cd43af88570eaa020402e8eab1c8a00dc228416f81020174060876110b21cd43af88570eaa38e401b92cf1d7e38ec1fa816ea59f01743008263171d38e63b088590e6a1d7c42b8755010201747568e3907ea00cc0b7c16f01194b361798081034e0174060876310961f7c0278ed31d6e4b347688aaf09764b0473952cd809e01741fa860108724a242898ed5096216c26dbc56d25223c5c6db8edd22223b241dc916d034e020402e80c10ebe215c3a492b91dda463e134918ea58316c407c83670a26470a8c7c05d0e3a1c7c0398033006e394c8c78eb4a5731d7c42b87491dba4444764923524554a460d38081009e017438e84bf0b5a16cc948911123d61a6c76892c70d424ae43ed87df10ae212c3f88763099e03041728740a523013c25f81a725224b0c96092c7155e4af475b8ecb1ce64b2e13492c986ce222a963d2c51e0a3b4424c8c2d1e0d4b1621684a109363b4c6168f0ea5870b941778eb8a583013c94884bf034e020402e871d01821d8c42587df0f224ae495f922d25754afe25f85b10a26069c0408aaf257a3adc86e8e72a57b1c8438e869b248a1afa95dc05d0e3a1c7c75e8ed11dc20ae413481e504854ae602784bf0b62144c02e871d079a0fd49168438879b10b47698c2d07994a4625f86d90da21c7434f861d251b01ac91cc0ed019d437607c8a0186ce470a2b6c6d90da21c7438f92910ada3ca494690851e12437491c8c571df24ae40b989971dd20024045859b1d8a18843008a00a5733ca417684a90102013c02e871f01821d8c425877525723b141f1835b06de305474152b985da12a4040805d03d6265c30092b9171d315e91c8081034e0e7c62b523981a6036c91c4c579e520bb438e90851e1212a402e80c10ebe215c3aa8c571dd24aec6338f19123612b49558e4c98cf1c8438e871f09861a9c35d8c670cfe318295dd1951e4d315e38e90851e523c2425482ed00ba03043af88570ec6212c3ef876110b21e6c3f8804f25463c6462b92870bf63c9a62bc2ed0e3a0fbc00b8471054e11d462b867709954376948856d1e521c7494690851e1212a40408ed921ba4acc77c81a70611437686e928ca57309a477452b78c424ad63008c5aa567013c02e871d0e3e444487d8ec505720f8c1ef82bb05e207940f7835b07ca3acc13182410f1a215c3d28303132e3ba2228d29b011a11440b7c16f00314aae15f92aaa5434a8435386872563017438e925d0cea4ac292ec05d0e3a4972958c4cf0996162c23a843107de11c2957c71d255b19d469a525da50e10dc1f7858b24ba11c2955d25f25354aa64cb8ebaa5471c7495152a787f24a960718494a54712b4078926fa4de11ca950c05d0e3a165c2c6843109920fbc23a84709dfb02b477e529f8f220bc4027871f07c60d6c13691daa53b01747648eed1e0609a490450dd809e1c7438f80d101b2034c06d90dd0572009406784ad1dca436c724529b8066024293cc0d924f1317e3b3880f106e3c5c176920f073e1c9c2578f051e2e317c3508689253317ec78a4c5f8e3a1c7c63286d90da2319c33a861718bd4a5e02e826d21e94a561af8ebea523013c38e856d251a421425c846f08e63c2423a83ef25223c64949c4b90e3a11cc013926ba4d61a6a948c49b01b61c7434d869f0d4217e42659061250d4a3e06c84a123294a362b6856f1e2541fe134830b20fe43d2945c271171d4a2624c805d07ea10ca943c05d08654a1687a878d0e864a0e42b85f90f4a49cc34b5281857646aa184c05d0e3a1c7c88882b91d8a07bc17783091d6549fe06c80d31c7d49f63f884caa4f709a45c75279932e3b8a93bc04f096603bc067806900d647e2922c71d0e3e0ae40129244a4d71c74935846ea48b1c8438e871f056a0ae406781ef248949d6787849d079949ce350830aa4e3009415c526f804e033a92ac2e122cd47b6040804f0e421c7438f839f1db2444415a917f05723b1478981e503de0bbc7598263006e47b478c84b324a947b602e871d01b612645c780c10bf21d8434f8859097a1cd48f68f08a4d7136c06752558d36033c359924581ca0b7a8bfc71f0e3a0ae40168f01897211ca1e6c05d0e3a1c7c7698f0f2222036c1e64c2d89661b64368871d222247da1e6c2b91d7e07bc1778ead0613030413180370ec64734039404f8e3a03340d8804f01b2034c06d83091d1e38dc74c891b14aa4952184c04f01b6034c06c8309019a1c7438f81b5036e0f342418c2d188e45fc7808ef91e263ca41cf85949e0345fc616804f01a6) (q (ReplayFast.packedGroup 6 0xa9421691f91dfa296c23484a90da21b64310808114be319625491a714c310dc83084ce88d312a4216871d0ebe1d8c42b884b0fe21f7c2648431086e11d41f7846905fd296e152842d02de47e477e84a90da21b64310856d009e16b42d985b10a26020402e83f508621f6c3ef885710961fc43b184cf0992114c52d8a5f82e6030417892a894b71a8438e871f18ca19e461d416f854a15b436c86d10e421c7425884bb097e3bf40b78ef11862296c77086bb0012022c3538ebd0c4209a452eca5d14c219fc5344a5b854a15b425d816f132e3bc20b7c2a50ada12fc77e84bb09621b6436887210e3a05bc77a92af1dca1aec004808b1d821884300826914b6297433b8a5ea55f0a942b684b102de2dc64cb8ef482df0a942b684bf096e2dc40b780090ade3bca0b7c56d097e12c43908b710d760a9477e816f05da12dc25d8497010205a402e86d90da21c7438f862122ea190c8cb80c102e630ec632867918c145d6027805d1dc63afc17f826922e9465e3b1884b0fbe1d7c42b87f100ba0fd494484310c02144c75c85a70d4e4b625b8c2a50ada12dc9119197054a15b425f8efd16e205ba8cbc56d096e0a948cb9223932e3bca8cbc49701020a942b684bf1dfa05bc176805d02e603043b1884b0fbe1d7c42b87f107ea4a2421885130b4e16cc2678679255d2dc638e871f16e105be2b684bf054a05bc8cb911100123b328cbc56d097e12c4390816f0d760a9477e84b70976125c0b486d90da21c7438f86210fe60ad415d845102e630ec62ec60118ce3ae261dc71f234e3172228cc39010201742288ee31d7e09a435391b898730b9c1788eb88fe701740368ecb1d6e09a4300919682df0a940b791110fe505be152856d097e3bf425b84bb0962013c36c86d10c4205bc61c873b24460a944cb8e408e771c84043847b09221cea61cc71d0e3e3b4c17f8ef3056a469c1ef831718b91cee38e871f187630f433f8c3882df0a942b68497010205cc0b8873b089e05bc911d0db0fe7265c766416f854a15b425f8efd096e125c71e816f1c751cee152856d097e3bf425b84971da63afc0b7c2f102dd113e01983f508f6023c3ac8757109621643ef87f3245d0a962b6804f054a034406c80d301b64b7495b839f089e30c4977848320a61cea6dbc3670c862e4a39dcc310772162436e86d10e3a1c7c7838f0f0e764b94760806b07020d9c9738b930c863c72618c4b109763c1a227c56d054a034c06d92eb01b24b7495b839f01a2013c36c86d10e3e10b46db92ef23f2113c911862112363b043008c30a5df01a40674db78ada12dc6db52eba0a63922227c42d23f2414c7878f1d0c86113a96ed0531dc94ade82992a59c92436c76a52519dba436c7294db7854a036c06980d90ada1c7438f84b125823c3c7728e4921b63b541cf8b718c8630ca227c42d0db21b4438e871f256e3b02152c56d009e1c74152844d210a12dc2278b7111824bb4613c7210e3a130c24f89c3218d2dc6227856d009e0a9425b87210e3a12a424d8b7111824a4c4e14b71856215b2227c56d009e0a9425b85ad0b6616c4289871d08e60fe41f7846f08ea42146db82eb034e020402e80c10ebe1d8c42b884b0eaa1fc43ef844f1dfe00e44608ee10992120c15f809091831c7423983f9004e11bc39092a3254a033a227c05d08610a966db839f034e15b4040804f00ba0a9424b85b10a2649442278f0500d62abc73e80f902761ddc41a879f118247ac78b849f25b9230673e849705d60ee402786dd0da21c7c75f838103d60d9c1538b9711161a041348f1725ce3b8a227c56d1b6e0a94928804f092e16b41cf871d0e3e129424c844f08aa30ec4608b71184e3c7426c80ce984f311c17a92ea96e3013c24b85ad0772013c36e86d10e3a1c7c9768aaf07022dc40f08c26a5db414c78352eb8e421c7434d92e989ae1afa973c6d90da21c7434f8e390c39494621684a10936468493b8f0e854b36dc17581a70ada0204027805d01821d8c4258775054a15bc7828aaf0976494473e5299809e47dc2d8851300ba493c94c52e58e7639fa971c05d0bf22e3c13482711dd54a667868aaf1d0d43760d3808121b94a2e02e871d0d361a7c35985f925163c6a8fbc4bb097e3c32152cdb705d60a942b78081034e0174060876310961f7c3af88570e9247dc94c9286a3ef017493242a59b6e0bac04081a700ba03043af88570fe215b4027871d23ee0a9478b84bf0d3649dc2d686a11e1e4b662d984ce854b01a46db82eb0102069c02e80c10ec6212c3ef876110b21e6c3bf875f10ae1fc43a4839f0ada013c87392d9251248bc21885f908ea114c23d851324320a942d882bb018e12fc0528e52a3ef10b42b686d90da21c749718f17097e47da971cdb705d602040d3805d01821d8c42587df0ec221643cd877f0ebe215c3f8839f0ada439c96c804f00ba48bc21884530a260a9c2d881eb097e3b2296cc04f00ba4b64960c4b1097e3c72917c05d086248bc2644db7834e15b4040871d0e3e36dc25b8473005a4b0415c92dea5c3305c04852df809e11348ef84a909363b749498ed4a58312dc38e8473005a1c7c15c804f096e16b42d9871d08e60fbc2378475089a01748ef92db0fb61f7c42b884b0fe21d8c26480c11daa4a4c7674db78ada36dc960849f094a4b768298f0ea58336dc17981a70ada) (ReplayFast.packedGroup 6 0x3b3417492f2a5f71c7424e8499220d4bd63f283cd02de013c97a928d25ed4be61af8248a5ef1b64368871d0e3e3c2478686210e4e375c62a8ddd11d219d41cf8ddf06323b4297ac16f009e1c7438f91f90d361a7c03585f906324bd47618eb6a5eb069c04082ef25e709b4900c05d01821d7c42b874900e600145c743198e3a1c7c15a8319019d1f961e6816f0102017438e84970fca3be477881a9210a12f4779916d1dfa03043af876110ae21643aa87e723da001c9008ecd25e3190c23c845ca4031c7438f90db056a390415d847b012147b690f84591d9a11ec86d8e40a38b0174003920100e51f9624b83cd02de020402e871d034e47148b680c10ec21d9442c88350efe2034755908523da1f92937c76110b21e6c3bf81a70102431c95c90e725e11f960d3849701023b1475f8ec90e4e16742db924b0fc947b638e90850ec221643f3816f23da4bc473c81a7092e05bc040926ea5e31d8442c87e70efe069c24b80c702de020486392b908b20e7c23a847708f605e47818e5303224b9e02980a2a4df0c24789921f1db1168639385a0a3db1d7c42b874900ba001c13680729d5705bc36c86d10e3a1c7c7848ebd1e1a18843938c551bba375c1cf86751da2377c66882b506263aac1318a50a38b069c24b80810e3a1c7c25c84bd1e0a3af417780c10ebe1d8442b88590eaa1dfc3cd87e71dfe116400390e71da2436c15a8e450576024277fc2ef018e020423a847708f63bfc72290db00a63b448e280a49d0b069c040805d000e439c0398ed104c6334475543cd82de020402e86d90da21c74216849b079a47e48b686211d0a3be475d8efd035218040608dd71ba21d7c3b1867710ae212c3f887df099e163c6334e85885a0f348fc916d09360204027805d0e3a069c060876310961f7c63380ed24de1d8c42587df0ec221643f386d1085a1b64310849b02de0204742928723da0bfc300845925b7487c23d92239d6e436c71d51ed82de1c7c95c8ec3873e30ba742c3f5085e3c4c78b8e598e4e375a633c42d086210dc1f783f525520bfc78b43cd893610b40b7808100ba1b64368871d079a3be475d81a918ce3bf48b686210c0203046eb8dd10ebe1d8c33b885710961fc43ef84cf0b1e10da633c49b02de020402e84b91de60fd463392890bfe3bea633c7dd0fbe216442587e70ec61164060847b05d2220e72090db1d990f3624d808100ba069c1e6916d01821d7c3b1885710961d243ef8c671106054c0388007006a4a1c73586011cb1220e04081a700ba03043b28835101a1d8442c877f02de05a438e871f1106499c1848cd10572147c73781e5259e39c2633c76310961f7c3af88570e92126c3aec05d24450f360d3849b010201741e6875d01820bbc762851f0a2a1f96738815b1d851d761e684b9034e032c24d816f00ba1c7438f875f0ec21d8c42b885910961d243f8877f0fbe0a9494385f90d2e1a842678071000630bc68a858f23d90f3625c81a70936020402e871d0e3e15b406082eb05de0f3475b83f521b60ad42188e3b05761f9423d875d253515b602e87610ec62164425877f0fbe0a94218446988d217fc762851f1ce111a6793851f1d090a960d3816f010200541fa817d073e0f320b7c56d054a05bc06c80db0ed2265c96e416f8ada05bc23492db23e20022234cc670ada0a945b8416f88d215b4027816f0b621b74368871f21720f8a234d2f10ce611a4152871d1de24b9c8429134a5e3319c2b6816f054a3bf45b8905313854b6e2b682a50ed2319e234856d009e05bc2d685b1054a319c9788efd093e4bcc0048edf05ce4b6a979c997054a05bc2b6804f0b6216b42348c6725e23bf424f921325b54bc602786d10e3e1b6c8f58ef107c60dbc975c55b0a7d319e234856d009e0a946338efd093e4b9c4cb808b14ba2abc4784a5d89861c8435d86d90da21c7475e8ee10c4209a43538a5ca5cf45b496dc4690ada013c0b785b10a260a94040805d25b33bc45578e7701f20694957c0c122aa04ea633c56d02de317426189c38e421c744e14c5d809e296e8fc806b1c7111a62b682a514b611a462e8c6700121da2911c071000e10c2633d1f10ad931762348a5b02de0a942b6808100ba317477e84a914be30e43ef884b0ec603040b990530da210b436c86210e423b0435d8601187531961f783f525523c3a62ec42d02de47e23b4d0531de911a652d856d009e05bc2d685b30b62144c152808100ba126c2349111255e3bf40048ecd1dbe0bb435384cf0fea1fdc42587cb0fbe1da421b80c102e6319a234c49b14b615b4027816f0b5a16cc2d88513054a020402e92231dfa30e462e81730182465c2344c5d8da210b436c862118ba3192911c05d255d296e2b682a514b62dc2619c36f07c516e688885ad0b621b4438f86db1daa3b342dc83e306de14fa52dc04f02de23041529223054a01740b7856d009e16c428985ad0b66296c9578efd0936020438e871f07ea10c43ed87df10ae212c3f88763099211ec22992d9018205cc61952d9a2220bb471e80e325dd4abe24d871d0d361a7c3508a618bf2298252dc2a50ada296c5b8d05316e1297e254842d009e16c4289805d14be0fbc1fa92a905fe10da954c71d08e542f685e80ce94bf12a496d4a5b854a10b40b791f91dfa296c30092a894b701740b7856d009e16c428985ad0b66))))) (q (q (q (ReplayFast.packedGroup 6 0x1c7438f926f0f8e47b41cf8c4f18aa19dc35b8c50a3db3b6425d8ed08f8f4444040871f0e4e31542ce839f0b6e477c92592b31dad067e3c38197222205bc040805d0e3a1c7c3e381a714ee3b3477e84b71de60fd432191ed189e1fa40b5884b089e26743a68e41033e397c656c03500e11f1e0cb91110f0e3c2c0b7808100ba0304656876110b21f9c3e38ef91dfa12dc77983f523d91f1e0cb91110f0e3c2c040805d01821d9441a87c70ec6212c3ef876110b21e6c3bf875f10ae1d2465680c700d205bc932839f02fa00540018013250e01cc15085f904ba0aec9145265a2223b6425b92478ec6212c3ef911125724b4c7694cad8f0e02046568efd248e17ec77d524780ba03043b1884b0fbe1d7c42b874924ca4a1a656c08100ba03040b7871f1d861d9441a880d02de4ae439385b58b6a16723c3c197222205bc040805d097e12e425e8a770f0e3bc47688f05073e0bac060876110b21dfc3cd87e725b129de0d381a91df11e1e25f81972222020402e8cad018229dc040805d195a030425c878705d63bcc1fa8efb050a44e442b87db0862147c28a8e7702b63bda89cc05d22711e1e0cb91110102017465680c102de12e4261871d1d9a49d41fa92470d2e1a8476d82850f0e16dc76b880b0e92215c3ed84310a3e4ace0ad8e729017017403b47878102017426787f50fee1fc442587cb10ae1d343c3880b00e6167400183c502f9491e888805d0bf24a2476d921b8fb60a1442b91398e9201da656c4b9097e065c888806902de020402e871d0ebe1d84152885710b217e43a487f10efe1a5c90c86a10996133c6568ef91db23c9c1cf828502fa000c0394cad88ea1c7425c82a50bf21a5c3b1884b0fbe031c0b7805d227247947798efb07ea11ec14284311c82163c65651e582de1c7c2b6839f0b1e315289cc4750e3a12e415285f90d2e031c261816f01023b3493a8edb0ada11ec142858f1c7a32b65288313014929de77c82eb1db10a963b1884b0fbe1d8442c877f25124a1c1528ef2832f265c0cb4a5ba5663b621e6ca7701810ac617490f4832f05bc027871d079a065c77a80f10562125c52a913514b64792158c3cd032e0ac4633c7691df10ac61e681971dea03c40b7804f03520ac452a8a5b1de2317603580ce94b73bf475d86d90da210b4300862111c2033a52ac71d14a90ac61e681971dea3aec040805d095a12bc2598ef31de245b477e83f50c02464a0cbc3cd02de013c36e86d10e3a065c24b8c5d14b6319c9769085155e0e0490d82b1238e0d9c5fd868117e9319e027842d095246849518f1c98bb125c38e8c5d241e3ca425484a5248e4bda62ec4970e3a47e434d90850d663c642518f0e832f069c1e68081009e01740cb8c5d14b645b4060876310961f7c3ba8c6714be4b5c0cb83cd18ba069c040805d009e296c8b680c10ec6212c3ef877518ce297c2d885130b12437482992e498cf013c2d8851300ba319c94c4c5d82de1b64368871d0e3e12c425d84bf096e4b046188ec11e1e18843008dd1189a375c32183bd0cee4b346568dd311d30c5c15a4197834e0f340b78081009e317489c81971d8a3b04764872701e223a40674197834e020402e83cd18ba44e48b680c125ea065a97fcf1925fb03c406752f580d64a2e0279238832f45b40b7804f0db21b4438e871f0c424bdc0cb860111c237446268dd7073e1c9c33b8ed90632374a0cbc76110b21e6c3bf81a702de020495c839f03d605e40be82a101ee0aec735819710ba394a89cc04f0e3a47e434d806b0d660c647608ed505de07ac9454c5d834e0f340b7808100ba1c7c62e916d01821d7c42b874922723aac2578f191d823c743938c55073e3b5466892351d5d44e60b786d90da210b431091391d8a39e47645139834e020402e80c10ec6212c3c8816f0e3a1c7c97a8601189a375c1cf83c30e4e3b6489c8248a5eb069c040805d01821d8442c87e70f361dfc0b78f291e3a4ae42568c5f25b70e7c96cd0e7251b05e4917c58708b131760d383cd0102017425c84b3097a3c3c7608f0707ea0bbc060876310961f7c21987e58bfe3c6a1e6c3cd0fca125c24d849f0932317486347e58fca3aec1e6816f0102013c02e922f0b6216b462e85130b6645b477e92d90db21b4438e842d1dfe180431087db1bae374442b86770fe2133a917c16f010212ec25f84b71de23bf4779860107ea4a248f687dd1d0b21643f347e5879a013c3f284970936127c24c8a5b218d1f961e6804f0fca296c8b6928d009e16c42898a5b0102069c02e80c10ec6212c3ef8eff0ec221643f3879b0efe1d7c42b87f10e9216b42d9871d1d7a3c3426484751d0a11bc7824e8582de0204742847b243e391486d8ed09dff017463347e5834e0f340b7808100ba12ec25f84b722da03043af87610ec6215c42c884b0fe21f9c3ef87e51d7a3afc76483f525b648ba3f2c081034e0174060876110b21f9c3cd877f0ebe215c3a484bf097612dc0b787e51e0a3bfc74284588fcb02040d3805d01821d8442c877f0ebe215c3a4816f0fca0e7c8e2c17d000601c23f2c081034e0174060876310961f7c95c92cd0c023344892928904c63ab21e6c16f0102017438e83cd0fca4bec97a8ef91d763bc40d4806b210a3bcc97e916d1dfa03043af876110ae21643a487e7238a47b297ec04f0e3a1a6c34f83190bf2) (q (ReplayFast.packedGroup 6 0x15b6774851f1ce90c362168ed91da639cc1fa8e510a3e1dec8718430854b12e425f819f018e032c0cb816f0102017438e830d244a03043af8761054a215c42c85f90e921fc43bf869724321a8426784cb08ea15b47898ef908f60e7c72681790322028a2b6c76310961f7c0b7805d23ca3bcc1fa8c6508610c3625c84bf033e44440cb816f0102017438e8ecd1db23b2c172856c833f10b4261819702de05a436c86d10e421c740cf86bb0c42114418681a703523bf456286a71dbe3ae477487f30c0212dc6e8864322e92b1638e8ddf1bb219fc6e947f380ba3ae405c8b710c02098c3a1430d832e067c22884c30e421aec0b78081009e017438f80c1061a1d8c42587910fe60f8c3c4808b06b6477475c8a4d8d4e09fc52647f3832e067c228830d0532020402e80c1085a1b4436c862109861c8435d816f158a30e43f98ec51d763b2425b839f232e0bfc61d4c39885a1b4436c86210e3e3ae46ff8eed0c023132562c299032e11440b7874d0fe63aec8c98ec88fe7020402e80c10ec221643bf875f10ae1d240b7816904d24804039860100063bf4877817c8e9b3b7c8c98eec88a345b461c8788861b1c840cb871d0e3e05a4261819f0e9a0ad415c81ef05be0aec016842d01020174060875f10ae1d243f8830d0fe61304228918f1d911fce38e847108ea121c26586a725391d3621686d10db2188439086bb0fe63b72186ceb901723bb40f392ce833f065c027805d0e3a1c7c25f819f017606a453b8ec51dd20f7c1f1826907ca0d6c18492851db10c2638e871f05720ad40f282bb2229067e25f81970102013c02e871f033e0f8c1ad83091d8a3ba413482e3018247647614309832e0c2414c830d23e60ba475c430d8612013c38f819f07c60d6c1ef83e50972065c040805d01821d8c4258791061a1cc494b8ebe8e63020402e80c10ec6212c3ef876110b21f9c3af88570fe205bc38e83f52512117c21885f90a261a5c4dc86a1053a133c2d98786861b013c38f83e306b63ae4136917286131c7c027819f07be0f9425c81970102017438e830905720ad40f281ef05763b0c39882e31d7e3a8c01b827500e61d243a6885710961f6c3d49289061a17e45624731832e020402e8eb91dc602e41fa803704c601cc3a488570fb61cc421880190a3e145407b8e751dce055c72e4ec38e3a1c7c02783df07ca0c2415a82bb09720174060876310961f7c3c88b71137243b42fc826925123afa5b8c04f0e3e0f8c1ad8eb90172098c8b9430980ba1c747658eb705c609a4060920125061d7a0cfc4bf02de020438f819f1df20c24761419f8972065c040805d0e3a1c7c5b8819f057207bc89f8ebb1dbe3aa41718269006e44da89fc19702de020402e871d258615b6060875f054a15b442b85f90fe21a5c35084cf18cb163c68a4b718972031c0cb808100ba1c7491280c10ebe0a9442b85f90fe21a5c35084cf0996479423a8ebb1de63b7c23d847704d246e472092811ddd067e06381970102017438e8ecb1d9a3adc1728269018248043af85f910ae1a5c3a487a50d4201cc1838033006a0aec71e913f1cb5065e02782f5032e01a4888819f092e16745b88c4718ca3bf425292fd11813196907816f009e165471c92ec96e3167424b842d094223049518a55234123064608f0e8b3b125c24d849f0932431c8f588c11e09067e0cf859d034e265c5b88a768b3b265c2ce819f032e444403482f502de0204027805d1862311c90980c10ec6212c3ba926524d231949235265a5fa3bd2632c71f18c9491e97e8ed4986330c43a08c5f1e0648bc8c98594a45f3bd42578ef0a3271c7c1cf872718a93c0e3a08f1d095e3c3262fced5095e3b423a0c4b3097a3c1a2cec997033e065c888816f0102013c02e8c5f0e823c2c060876110b21f9c7819247010201740cb9111033e317c3a08f0b018201a40b7804f0e3e1674632c39f18aa1c9c06780f11e391d0617a805d0e3a1a6c34f8a550e8217e477a8c6505d6464a62fc19f032e4444040805d18be47f478580c1245e3bd42588ef8a45f1d8442c87e7033e47f40cb911102de02049328c57096212dc96092291e1d47f625f84b31e31317e0cf8197222205bc040804f00ba49bc78580c10ec221643f38c5f1e073b3477a8efd254648a47794c5f81020174060876110b21f9c3bf80c7033e065c034816f0e3e16741cf8c5523fa05f40bc87271e06005478e904f245e317a2cec765106a20343b088590fce067c0cb911102de020402792b91daa1c9c951859d1da60fd42bf8458a4df020425c84b31e1e3bd476a83f505d60e7c060876110b21dfc3f3928ca4d34444034816f009e1c7438f85950b624a64460924f073e313c3218e391e09493e289805d1da214cc9278e728b2b1c7438f8f091db23ca4842839f0b2a3c4a923c76310961f7c3b088590fce1dfc0cb911102de0204027805d18ae16c428988c10862491c00a926898af05bc0408f291db2315c9148f129d873b0c76c419f832e067c925c0692515067e4cb819ea4530fd490f51ed886200541fa81431cf91e1e38f8c551892163c622419f833e1e1c0d38a7709763bc23c3c19f032e44443c38f0b02de020402e871d01821d8442c87e723da3b347788efd210a4bc477951ed832e44443c38f0b010201740608765106a20343b088590efe067c261816f0e42) (ReplayFast.packedGroup 6 0x69c040805d0f8e3bb417980c10ec6212c3ef819f02de0a7c7768ee5227e12c452f47c7832e3b7c0d387c7053f444414f47c7833e065c77284b31dbe069c0b78081009e017496180c10ec221643bf879b0fce1f1c23c92bd1d9637fc96c47c7832e3b7c0d3819f1dca10b4616829f853e3b2a0cfc1970986067c24b849b093e12644e190c68f130e7c1b38b8c88f31c748a7419f8986065c0b7872108f21aec3e380090f12022c526819f032e11e43e380090f12022c52e8451010205a4027805d1d722dc406081a9228e2abc7744b71809e017438e871f0ec6212c3c88b711d960ae41f180b903ca0d6c131824096e31c748428ee302de1fce3218d0e8f8f130c0cb872108f21aec0cf816f0102013c02e871f0fe61f1c61791111e1639440d380c10ec6212c3ba8b710d4e39e46288595073e493c2d84b7188f230bc8888f0b010201740b7819f0986065c39086bb0fe639440d380c10ec221643cd877f0ebe215c3a4816916e130be3e387f30986065c39084790d76067c0b7804f185e37640d381a522e229da6ecc47922da1fcc26181970e421aec0cf816f0102017438e871f1bb23bf475d8e510d4e45cc13485f923722e3c15d920c9bb311e48b6808100ba03043b1884b0eea1d7c42b87a50fe6130c0cb87210d76067c0b7871f1bb21a9c73c8ddf18a20ef4185826925ae3b126ecc47922da020402e80c10ebe215c3a4819f0fe6431c764826900e6020402e80c10ec221643f3877f02de00c40038003000a00cc22c8177231e394c23a8191057602a23e3c7f30986065c39084790d76067c0b78dd922223c2c72881a70f8d394638e8efd1de23b3435390851ca11f1e040805d01821d9441a880d0ec221643cd877f0ebe215c3a491110986065c39084790d76067c0b7816921ce12ec2ca87c716e33b748778b70a1cf1c7c7868ed10d4e0e7c6284dd98fe6130c0cb872108f21aec0cf816f185e12ec53b871d02de067c23c84c3032e1c8435d87f3185e42148b6808100ba1c7c8738efd1d763bcc35382691bb246e432182bb056a3b32873c16f033e11e426181970e421aec61784bb0e3a1c7c87382b9056a079415d918f1d9239e4762518f81020174060876310961e440b7826921da09041ad8c20a1cf130c0cb872108f21aec0cf816f02d2165473c90ef054939e635387271bbd30be36c86d11e1a18848b947f38986065c39084790d76067c0b7808100ba3b7c7708eed0fe6069c179911101823ae43b1884b0eea30bc7618e791dd13b0e02785b10a66144c96a4e7982de39e2617c19722223ae414c82f3034e05bc040805d0e3a1c7c25d82b901723ba40f282630e4e2e3c6ee86751bbd11e60cf84c3032e02040b4804f0e3e11e41f1835b185e3b0c88889c306de12fc25e913b1cf649547684ec3832e30bc4e1804f0e3e0f8c1ad808100ba12fc25e8ebd1e1209a417181a9223203048ec8ed0985f3b8425e89c288f3067c261819702de020402e8c2f1d8644444e19237097e12e425e8a771e0a3bc476880c10ec221643bf879b0fce439c23c8458a2e345c473b4ec38986065c39086bf1d852076423881ca2eb013c95e4ec3833e130c6178ec31dff1c7434d4ec3832e05bc040805d0e3a1c7c25f84bd14ee3af477882ef04d203043af876310ae212c3d287911d8617e434b86a123720c2c15d8c21056a0d6c87a8ed09d873af402e873f257530be0cb8081009e1c8438e8edf1dc2069c25e92bd23d63b2c75c92c303d64b8c35f8694833f130c0cb816f0db21b44390871d085a3b0c35d819f00121e243109173158a3ae43008a61a36237420cfc4c3032e1c8476186bb033e05bc027805d185e44443f98eff034e29dc77e85b10b5a1a9c8b985130b66298277fcec3185e4444785816f032e130c39086bb0fe6067c040805d0e3a03043af876110ae21643f887e71dfe3bf476686a72452132c92f8ef29dff3b0c61791111e16020402e80c10ec221643cd877f0ebe215c3f8874902de065c26187210d761fcc0cf804f1dfe0e7c5b84eff9dba1a9c6ef84cf0e4e16cc2d68ed8985f130c0cb87211d861aec0cf842d02de020402e86d90da245b43108c2f0182069c77e91731dbd30be21686d10db2188426187210d76013c3af876310ae212c3a487df1dfe144c2d8913f185e45ce3538ac4985f01746178ec8a27f10b436886d90c423b7c75c8eed1dd244b639386011bad3b0e0cf84c3032e270a617c26900ed0a960b7871f185d0a7e040805d032e4894060876110b21dfc3af88570e920a640b78dff2389067e261819702de1c8438e819f22220a7c00486bb0fe60a940d38a771dfa3b3425b86a71ca33bcc3218dd8854b05bc0cb819f22220a7c00484c30e421aec3f98f0b01020174060875f0ec21d8c42b885910961d243f8877f0f361f7c1528b71073e3bf43538c65899e30e62bf84ca96e305bc040805d0e3e05f46288003002601cc17d82a08fe71c7438f8dff1dda313c62a87318cee3142152c4c30e421aec38e8ecd1d963b743538ddf1bb21c9c33f8ed9251212dc769429f833e013c38f84bf053e29dc619912c853f12e425f819f222210b40cb816f009e0174368871d0e3e1b6c15283df07c60f941ad836f0a860c3439882e10ada369414f8c448e63065c040805d01821d8c42587df0eea47b42b6873122ce3a0a398c73124ad))) (q (ReplayFast.packedGroup 6 0x1e543c6880f10ae1d9c3d280c1061606a435091fd0d350c3602781790e3e0f8c1ad83b9053e067c0cb805d0e6212cc94992450f8e47ac1b785b9061a3b423e3c29f009e065c0cf81790e6212cc9228edb05061c7434f85f925263b4c38f83e306b602040b4805d0db21b4475b90530c3a47cc1e6918722751cc6027871f07c60d6c1ef83e500ba1c7476a911121f60ae476082bb03ca09a4171911482f30a7c0cf819702de0204027805d0e3a297c3e39111246e03043b088590efe1e6c3f3889114ba29840bc8ef51dfa3bc48428ef30c86487c22e8015002e11d40bb82a303220aec15f8e41090703940534179986248dc52f80810e3a1c7c1cf8c4f02fa05e4398801301ee03e40c882a105760afc15e8483195e498c8c986430b2a2abc7824a6194ba22440cf8a5f0102017414f81970f8e444491b80c10ec221643f3875f10ae1d540b7871d14c23bd477e92291de6246c25692ab1c81298652e8891033e297c040805d053e065c3e39111246e03043b1884b0fbe1d8442c87e70f361dfc0b7804f0e3a1c7c1cf8c4f18aa05f40bc8015002603dc0c882a105760afc15e873114c232bc8c9867f18ae10e46ecc5130b6132be7358e531d6a01546164a618e3e05bc1cf8c550102031c25884ad18ae492439380a11cd6015475a47318e3e315438e8c4f0e421aec3988f1c94bb22440cf8a5f0102017414f81970f8e444491b80c10ebe215c3d2816f1dba3b3491b871d07da0f9c13f8caf196619dc1854891833e297c040805d053e065c3e39111246e03043b088590f361dfc38e889114ba3bd4259869f23d617e477891951df529760cf819702de02041cf817d02f2004c07b819105420aec15f82bd24ee39947248eaf1386015406380a09123444438e8ed509661a7c8f585f91da2465476d47c7833e297c14f816f0102017438e8a5d22da03043af87610ec6215c42c884b0e921dfc3cd87e70f2222443e38a611dea3bc475d8efd210a09a4779873f243e17e41f990591ddd29860b7819f053230c48b68a5f01021c7438f839f189e05f400982a1057e120c5308c51a3923b22530c19f14be02040b7839f02fa000c02e826900dd1f1e448819f032e013c3e38ef5245e491476647c79122067c0cb804f0f8e3af475b8ec1095e49123e3c19f14be020402e8a5d22da0a7c0cb816f04d229843e38891033e05bc0278ed1186201ac617c0ef019d2986390871d1daa1aec78e8a610bf2466c5624a6181821d7c42b87a50e3a1c7c1e68b8f06b6079461082b705760c0a3e3c29f0e3a1c7c3e34891833e297c040805d14ba45b4060876310961e443b088590f361dfc3af88570e920a7c0cb816f085a29844488c2f073e3aec77e82690c021cfa617c6d10db218840cb816f01021c7438f8c4f18aa05f40bc8c4d002603dc0c8867f054239ac94e82bb057e015c7298c2d81ca0282448c6d114ba1b64216862122da067c52f829f02de020402e871d0e3e224475d8ecd1dfa09a43008dd1171e375c0f2867716e30adc15d91b89123067c52e8a5f010201748b680c1053e22449688eb6912305bc0cb819f14ba298436886d9085a188452f808100ba45b4060876310961e4414f804f04d22244922842d0e3e3b748ed8601189a0f0c6eb489182de065c0cf8a5d14c21b4436c842d0c42297c040805d22da03043b088590fce0a7c38e871f096212b444887c785721f1c15a48919dba315c300889094c31b4436c842d0c421c8438e8ec10d763c743008a611ba529760cf8a5f053e065c040805d14ba2dc491280c10ebe215c3a48c2f185a3bc475d826903d64b8c82c92091ddd30b6040805d01821d8442c879b0efe067c3a0829f032e05bc38f839f18aa05f40bc801303220a8415d82bf057a30b4623c05d01821d8c42587910ebe215c3d2871d04d243d497183bf218530be0cf8a5f010201740cb8b71244a03043b1884b0f221d7c42b87a514ba1d0414f816f0e3a3b0477a826903d643d4971835b0d2a30849394b71833e297c52e8741032e013c5b892bd1d992dc60cf8a5f14ba1d0414f819702de020402e86dd0da20b94060875f10ae1e948ba8eb704d22dc4350830b06f230825b8c19f0e823bfa52fc1a70ed229da52eca5d14be065c912829f02de020402e80c10ec221643bf879b16e23aec1cf817d02f2004c0c882a105760afc15e8c2d9c7646647514b718ec6212c3c8875f10ae1e94259805d0e3a09a487a873f06b617e42ff86950d420c2c6108efa94bf065c0cf816f0dba1b4438f8ef5073e0de41f68c21184529762168a5d096647e252ec29f033e1c7438f8ec11daa3bd417782b9056a069c3e3c1e50576463a14fc19f032e05bc027871d1dca0a7c3e38eed0012022c75c80b91dc211e425792451d96190c1368a4a8173002475c808b1dda1b6436887210e3a1c7c21686010c4237446268a4904c602e414c8643053a3b8c565891b05b51f1e14f819f032e3b94040804f00ba1c7438f84b31dd649141f1869f1d960d6c2fc87c7188e3ae4829827105d23ba40d483cc8f8f013c9498ee309661c7434f85f91dd601741fa921b08650a7e0cf81971dca05bc040805d1dbe069c3e38eed05e603043b0876310b2212c3bf879b0fce1dd414f8ee108f2297488892611d9529762578edf034e05bc0278eb91d863ba43a68a4da48a3b2a14fc1971dbe) (q (ReplayFast.packedGroup 6 0x13c02e871f0e8243c40c7802901e629042fc928902de1f8417588351db239cc3bb8e4294831b74368837b04b51d060428469222202e425f819f092e031c3f9859d05ea017438e8e8d05d6065c0b780c108ea11dc23d85f90ebe3a4c71b869710ae014c052874906260c5c74f8add148209f40394469817212fc0cf84b9092e1fcc2ce804f0e3e11a475f85b91d2e3c4c17780830e8111a605c84bf033e125c027871d0e3e2974878818f00520ae423482eb14bf0bbc75b446987ea02143f9859d00ba05bc060876310961f7c234843094bb02e425f819f092e1fcc2ce8e8b05de05bc470c5ff1d3d0a7e3f9859d0172013c38f829f1d22063c011923901722b6474891310536017424b84b9097e12f47798ef911c23bc2472ce990e9b063c0119238853f1fcc2ce829f009e292c3f9859d053e4bd48fc459d8172013c06980db1c92447474c429f817212fc0cf84bd0972125c065859d05d6020c3f9804f00ba1c7c060875f0ec6215c42587490eea1d3452d829f1d3247f4878818f11ca39fa52dc0b9009e017438f8e9521e2063c73d802901e603f4730803514ab43940374a5184ba0d6c129429f8172013c02e871f053e3a5c78990f1031e39f4472c0f31c851d362ce808305d602e425f819f092e0174060876110b21cd425e84b90fe623943f28ec10e9a3c3a472c08301720a6c027805d0e3e3a5475e8f05031e07ac22b80f301fa006401a8e608fcb02e425f819f0972125c027871f053e3a5c7898ebf0e8343c40c78e7d01e60d9c921459d8fe6013c3f2874122223b542ce88e5149703b497748e581723a348788e730e3e013c0c780fd1cb600d414d805d097212fc25e85b91db21d14470c4571183147c03888bd886222d66d687488fe712cc52a44518172013c38e871f1d22114476647418fca02e4027871d0e8247e434f869b00d610b42fc831923be3b5475b808509320bbc71c819f25e51d063f280b9097212fc25e87410e8a16e40cf82ef0e991f9606980db25491d36042849701720174060876310961f7c14f8e9923fa1f9487891791cfd1d1605c804f0e3a1c7c74a84511da11d0605c804f0e3a1c7c74584511d6d16e605c804f0e3a1c7c74b8ed308a345dc0c7429f81720a6c2298196833f06ac0d78e8321e23a720cbc08500ba1c740b780c10bf21d7c34b88570d4249f20bcced319a23ab20b7c05d010a1d1494440b9809e1c740b7817901a2036406d8197033e49fc772891b24f20a7c05680b91dc212bc92287f31d950a7e25990bc833f265c0cbc17901b603640b7829f0b72065c96e874d1dd1065e2dc804f02de05e406c80d301b60a7c22886d90da21c740cb80692546067c77e92651de612bc91786431df6185c2fd8dd0833f067c2dc41978b72013c0b7817901b2034c06d829f08a2034438e81971c823bf448d8ef30c86239457487319d763bf436c86d10e3a188477886011ba1065e027817901a21c7c0b785b9073e22f406d829f01b2034c22880cf0e3e315438e8c4f0dba1b6436884af0c42313433f81971d9116e60b7817901b2036c14f85b925ba3b7c7768ecb1dd244443938eb90e6245bc6eb473182f203642dc829f1d96444456f45b9809e05bc0bc80d901a6036c14f845124a24adc44185b900d2444476c92470e4e12bc61890ff1db222d40ad8da90a2a3b5a2dcc17901a6488c06d92b7053e4944027816f01a216e43988c5d25ed1cc636c86d1085a180431088e11bae1c9c97f45b9809e05bc0bc80d901a6036c14f84510db21b4425786211d56180468644518e3a1c7c7728ef51e3a4a941cf9193189e3c643218f0f096e2302152d0f90fb90a7e02782a5096629540bc80db01b20a7c76f839f0e3e05bc06888bd019d0a960bc80db01a603647728ef5254a067e1cf82a4832f0de41af8b8c82f305bc027819702f2125c05f819f149602b4004808b0b721d0425491c7248a44041348730847b017483f419f82f205bc38e871f08a2292c9078741033e0e7c6278c550d0208f20cfc1791496483c0cf871d226a3bf477c908509524bb2525d2771495293657e83ed1121292e0cb8179092e270a448cc21185511460bc8451241e1d0411e84a9094a414c3e3c71d220d1d060bc920f033e1c7478e8f190952129497690851e1d16e68ae8eec88a305e40cb804f061a3b3422891df089a128c9488ed888a34b7c962430d892e4af214fca4d1dc905e60cb816f053e05e418680ad0012022c22885b904fe1cc602e806d0db21b4438e871f13fa2944525867f053a190c33b8a492102421431045b9832e05e4186800908a2022c056829f033e05bc0408169009e017436c86d10e3a1cc42dc92451d6e09a45288a4b0cfe2924310842d23be461c8a2910d018116e60cf829f02f21cc40cb830d00121144056808100ba12c42dc80c10352296a2dcc04f02f21c7c1f1835b07be0f940cf829f0e6212bc0cb830d001211440568763109616e4968830980ba09a418445b9a53e3ada186c179053e067c0cb804f0e3e0f8c18682e10b721d0425987c700d230ba3e3c71d02f2065c0cf804f0e3e0f8c14f830d05c216e43a084b30d361a841ef83e5010201748298ec71d8a0a0c0d490e88e830d6c0408ec106de270c73f874123fa03e40d292428b730a7c18682e1009e05e438f83e306b60f7c1f2819f0102017438e826921ea) (ReplayFast.packedGroup 6 0x2bf4041920f0eee20d43b28c4d01810c4605c829b009e017438e871f1d2a3a847458e970e8a01ac04284a519a2436c15a83191c723a2471b80cf033e3a740f3826301a60c443938b8f0cea29a21b2c29f22da11a405c804f00ba1c7438f88ed0b62144c477844d08de11cc23a802d00560fbc1fc90cf1d263a847459185007212a421c87db0fba1f8c42b8859101e1f5439a87950822103c15c80b90536171c02e8a7d1d1a07ac39f91dd003209c4131836906ca13a439948ef88d2013c47685b10a2616b4216829f22da1b4436d88ef21e24baa477c42d234202e402e8ea11d163a5c3a2860107ea334421c8e890fc6079c131880f0f2a090a476c6d1053e1b64216862122da11a405c804f00ba1c740cf88ed089a11cc01583ef219e3a8474e918509521c9c21988ef0fbe212c3b180c101a6167448d8e3691db0a7c234804f188a1d344764c518e3e013c0c780f321e202e40cf8e8724ce3b241b391c3189b034c52d48ed8da21b6421686210172013c74c8ea11d163a7407887270c0223b40674c45853e02e40cf916d08d2013c3a680db085a468405c8ea11d163a5c300816e8e9b1c7c3a647458172494a234c0b90536013c38e84690e8a44446228f0318be190c6268f05095e3c3a622c0cb053e444444690f10e3e013c0c7802914821b64368842d0c2d223605c829b009e3a6475092a311191d1605c846914c2067c14f829b009e1c7438f916d0e8a3c0c61890f1031e00a407982b918be190c6228c4da10a4a8c7834c45985616742578f0498633a642578e9494c302e414d804f0e3a1c7c25892c1096e3a64787818f0c8600a415c8ed48e8b1b4414f86d9085a188423480b9009e1b6c3a292a31e3a3a647608f190c0243c43938e7f0a86147c6d947458172067c14f916d0536013c36e86d10e3a1c7c3a290f1031e0e0401480f3057230ac069874114b6190c88e8e468e831b4436c842d0c423b6446087408e8b125c05c829b0e3a1c7c7508e8b1d2e22340428cd121b60ae47448e3703ca034c967446981960a7c05c804f0db21b4438e871f08d21d140cf8c3122223b3c53090f1031e00a407e8a41188a421430b4c458bf2444476780b9033e036c24b829b00ba311404180c10ebe1d9c42b880f0e9220dc62686430f8e3c5439386a30d11313606d805d195a39aa622c72109861adc76e8ed91db61c9c3518d38986302e42348745033e0a7c8b68c308e8b032c05c829b009e47dc71c84b70e8a190c7824c3181b6125c027805d0e3a1c7c53090f1031e00a407982b91856113484291df1d7a39ec0418367229530ae24b80b90536017456e808301821d8c425877515fa190c75f84c91cf92bf602e8e8709923b2256ec49700ba16e475b8e73010a0d9c060915523a9298606d849701720a6c02e871d0e3e3a547509085111a3a5c66890db056a02147448e370576030401b847b235e024252ec0db092e01740b785b91403398c260c083006a27d2234c6d1053e11a487883c501961c7c027818f00521b64216861714810f1638f871d009e063c01482b901e643c405c829b0dba1b441c083c5096e1304472c1ab1d0e39f4341c6431ce5130676780db092e02e414d805d0982230404180c10ec6212c3ba8c5100ba180474384c986ce04e2260c42d0da21b6431080db092e01740b78f171d7e16e473e81eb01061a0a1e2d0f10dba1b441c0842d0db2188438f871d009e063c01482b91d9e03cc01591090322036c261849701720a6c02e86db033e13042a1847108ea23941e290ff010603043af88570eaa1fc426584c90b661e1c14e8093140219d452dd11d1ca528066eb858f1b45239605c819f085a1b4436c86211d9e01747948ed91d8a3a0c041860103d61a0e1b3868318210f1676780db01720a6c02e83c51182020c060875f0ec6215c42587f10fbe1324958858b1d0e280476448c19dba180475b43c5885a1b4436c86211d9e036c02e874101060f123a0cedd1d6e39cc2dac72706ce3042234c0db092e02e414d805d1d420bcc234911114fa223425b819f1d3a0304393875f0ec61d9442b884b106a1fc43ef880d256216d2234c0b91d420bcc21680db092e0a6c36c86d10c423a2c3008741111a12dc74e84691cb11d0605c805d19a2436c7448e3704c6468a234c0b91d423a2c300842d0da21b6431082f301b6130c24b805d033e130474e872711de0f16060875f0ec6215c42587f10fbe497214fc0b9009e1c7c3f9859d053e3a440c78023247202e456c8e912262017424b84b9097e12f47798ef91de20fd4460429f8fe602e4027871f078a23941e2804f08d2492c8fc829f00d638e497d429f8e3a0f1434d869f0bf20a7c3f9859d0172013c02e86dd0da247e40358e390632426c0cf8891070243c47458e9f05de09c49024469885a492c8fc43c5853e1fcc2ce80b9009e1b4438f86db092e12e425f84bd033e296c2348e9923fa3c3c878818f010a39fc2a180f30a3e36a462283c50e81296e05c84bf033e12f424b80cb0fe61674027805d0e3e1d1474a808305d643c40c780c11cf603cc3af876310ae212c3a487750272296c1b38ebc88d302e425f819f097a12e424b829f0fe6167402786d10e3e1b6c23485b91d2e3c4c04182eb21e2063c73e854301e6147c6d48c450e830f0c8e1446988d2444405c84bf033e125c06587f30b3a)))) (q (q (ReplayFast.packedGroup 6 0x1d1438f804f031e03f40798029053e1f548788ecf032e01741888e7d1cc63b4c01a8083089e030424b8c27241e3c3c8298f12889f01a41b4c05d0ebe1d8c42b884b0e921dd452a431182de03ec88887450e3e013c0c780fd01e600a414f87d521e202e414d83651d9e01740428311089e0302188c0b905364444034805d0ebe1d8c42b884b0e921dd418886431cb6475401a835b00de097412943118ebe215c3a4805d1cd600d403782831e5503ee0cb816f053e02e4027916d01f643c488483110356067c73d84bb14dd0c4614f816f032e45b407d87d521e20c444768478862305bc8b6829f032e03ec87887d50e3e013c0c7802901e61a5436e86d107020c441b4844f894612948314369a1f60aec042871f009e063c079910903221f54878805d01821d7c3b1885710961d543a4877515fa0da422790b7011a38ec03782cf23d1113e042805d01821d8c42587910ebe215c3d28755057602e414d8269060e43b433a8c21171e091c229800503ce0d9c0488e6f059e38d21b4c05d1cea132475c43118e3e013c0c780f30056008c87884e90e6503ee05c804f1d421d147478e971d2a3a2c04284a501f606ac0cf8aaf1cd903ee13480d901720a6c02e871d0e3e03043af876310ae212c3a4879101f639b41b383cd048219d40f28b7081f709a406c80b9062203ec8e58e56862301ac05c805d246a01bc7448031007207bc01783f71d25065e0b7829f01720a6c0cb91110e8a43c43ea88e50e8a1c7c027818f01fa3b3c21691a100ba0da41888a011da50c4638f804f031e03cc8788ecf01720a6c02e80850b3a03043b1884b0eea0c4493685b086233b3c02e808501821d7c42b874901720a6c38f804f031e03f4884819109622984188844f0c86296a1b4c7450e3e013c0c780f321e210b48d080b9053601741b4808501821d8c42587750b3a1a0c321926702751a0e02e8e431db116763418e8686d301747698e7d1e26020c28f92ae86cb3b8c76586431dd9065e216816f053e02e48b6819721e20d940cf888d078a29821b2c29f02de45b40cb871f009e063c07980290da243c43ea842d0db61a541b2816f22da0a7c0cb90f10faa1c7c027818f005203cc34a842d2342017446e80c10ec6212c3ba87e502de0a7c8b6819721e2237438f804f031e03cc36e86d107021f5421691a106d2167487d82bb11dd237636d86d1085a150c36c8621010a3c5c73e8f1305fe147c46e48ef84d210b436886d90c42017462890ed237218048d383bb0799167677191891cea15b404291c286d3065c87887d50e3e013c0c7802901e61a5421691a100ba16743a083691dc6020c0f582ff24f51a5638e871f057230aa0cbc42d0da21b6431091a101721c847508e8f1d2e3a2c3008197033e414c35d8e9918761a9c1e38e02832f180404280b91d1e09a406c805d06be0f320b7c29f009e05bc0cb806911dd065e0cb816f053e013c38f8695031e008c02788ee92374b2c73d4695a58602e40278e8f1d2e3a5474580d904d21a542d885331cda06ac96446958172013c95e8e8d03d60a6c0428e8f04d2036402e871d0e3e067c74e8a0525c6311c34a86a123720a742b58c54832f05bc14f804f0e3e065c0c7802311df30bc4e148ed9d7e4b2c73e488d8172013c36886db06ca067a3eac04f223a49fa2cec3f509420214961871f009e063c07990f100ba03043af87610ec6215c42c884b0e921cd43ba87910b3a1f543f2ce71238204ea3eac71f009e063c07e80f321e201740f58019006a397472a826906ce43d22cec71f009e063c07e8ecb1cb6472c75b43658b624bac2d6419782de0a7c05c871d1d1e3a5c172808513861a7c2fc8e9f251e414c0cf416f853e02e4027805d0e3a1c7c0658497096612fc25e859d033e05bc878818f005203cc07e82b908d2065c7708f051cf63984042803501821d7c3b1885710961d243ba91cb00de04e45288ebc832f0a7c38f871d009e05bc0c78029057211a407e90f1017212fc0cf84b30196065c52085f906c911a691292371d950d9652e8f1b1daa3c3c7728083251d0c462ce805d195a396a0cbc71f0e3a013c14f816f031e00a415c80fd01e643c405c84bf033e12cc2ce849700ba4b0c56e808301821d7c42b87490622065c7718ebf2396398a188c59d1d8239948e58ee4832f0fd424b829f258602e425f819f0966167402e871f0e3a013c0b7818f00520ae487880f301fa2b7404180c10ec6212c3ef86dd0da20e0436d84bd0a86442414d8a5d0fca065c21885f91842224423d856d13720a7488e81db0f0e39320b7c0b9097e067c259859d097a125c063805d1d1e3a5c74c8e9505ca02140cb816f08ea11dc23d85f91d2638dc02980a505760f9c4dc429f81720a6c027805d0e3a1c7c14f83111d222b6477e818f226200ac1b2808305da190c7798473092e12b425b859d1df206b44fa436588a20c4614f804f0e421c74234831122221d344468745098611bc23992a725dd0c4623480b9009e1c7438f8365062242142398e950056063a188c365053e45b4234804f0e9a0c42399c05d1d0e3b747648f0d03560d9c0f58afd0eee20d43c982490bf21112274c71f009e063c07990f101720a6c02e8085094a190c75b8e7306ce04e43bb88350eca0304069840fa23a38f21b4c0b9033e1c7c027818f01e643c402e8edd1e52) (q (ReplayFast.packedGroup 6 0x3a0a1b4c6dd0da20e0401a871f1c32384c70f88770f1108f636e86d1070200d470d8ecd1da63adc739806501d20d9c11e829b897a033a11ece730da21b6c05b8ed10a863b6428f857117c505be0b7823d05360c4692688b28537056414d430986be3b2214fc5ff1e550a6e01a86d90da21c7438f8e191c3e388c717839f0c86313c43b8aaf0c424ad4710423d80ce03b40678035047a056470a423d897e00d414d823d02b238a214dc03511c508f60b78a7d047a21643ee81590ae212f48c084bf092e1fcc01a871f1c3e38841cf83f518aa0a6c624815b0b810a6e2c78430847b125c0ac87e70f361dfc2b8803525b6387a0cbc15d0a7105be01a913c815b1a8c606407780ee0bac1748eba80ef297c76640738542004c0f5817d1d7e15c4762404f95861a5a01ac035132e01cc0568035009e05ba039c035015a013c888819700e644743f580770156271460991b680ef02b401a80730012013c0cb806922121c7c1ef83e303ae033c25f836f00ee39d40d68ee8832f00d4056804f0e3e0f8c1b7911100ee44ec3a2899723e102e625f89c2815b00d414f807300ee02bc05d80350172013c38f8e8b1d1e02b474683df07c60f941ad8308815b01cc05c8e8f1d1609a438e8197210a3a542268077017a02bc05d803500ba08f405691850e861cfa11ec077015e02ec01a804f0e3a1c7c25c83df07c61a6c1f2835b0d4208f20cbc29b032d0a7e87888f0832f01cc03b80af017600d405c804f00ba1c7438f8e8b1d1e09a40cb90fb05720aec1ef83e303ca448a0cbc26901723a5c03b80af017600d4027871d0e3e1d1474683df07c60f941ad823d21ee1a843ca869b0d2e203c25984bd0bf21f8c74c92891d2902de25f91f880ef00d402780b7032e01dc039816f82de00220cbc197006901de05b80350172013c02e86dd0da21c7c1f1835b06fa43c4745826d00ee1d2442b878d15720ba41788e8d22fe3a8205bc035016e065e0cb89970fa902de01a80b7009e1c7c1ef9111053e457c01a80b91d1a0b843f6429f806a02dc027871f07be01a402e829f2212063c079807303ae033c24b83110182020c04285b8862300d4027871f07c60d6c02e875f0ec6215c42587490eea04e401a804f0e3e0f8c1b780b900ba01b45508e752292446a14fc035016e013c38f83e306de0d6c88880b91d2e1d1453e8e6d00e63a3c8b38497094247ac74a40b7806a1b7436880b7032e43c41be91e0832f036401a80b90fd902de01a804f0dba1b4438f819707c602dc878837c816f02dc05c8e971d160b8c17482f11d1e3a347508cd121b643ec3f98e891c6e0aec74c8037246a11ec9704197832e0a6e87888f10069065e03980b91d1e3a5c74581970946126474e90531d31065e13480b91d2e021401a804f00ba1c7c06091190ec63a344258791233e0f8a039c997006b02e4027805d0e3a1c7c14f80351d223b7c56c90f1031e1f54014802b01e601cc779908508e611c47788497097212b425b847508a20ae47858efd1df2020c0d684c1018101ce05c803515b23a4438f804f031e03cc0118029053e1f54898829b010a01cc75d91111d9a11a43218efd01f6065c0d691f11df1065e02e8369018103ee24b84a123d63bc2039c085017200d456c8e910e3e013c0c780fd1cbe44240c8829f0faa44c476f91cb0e9621643ab8073035a3be43b4911d1c8211ec0474073853e00d476f80b915b23a4438f804f031e03f472f87d523961d2442b87710ebe0b8c04280f300ba030409d84970946144c2d88ef8806b0a7c05c804f00ba1c7407d908500e64444234816f006a02bc05e819f096e16c42d692a908de223428983ef08ea43c47478e951d4216f42188e990fb6417c22740358e3a421422680b9009e017436887210e3e1b6c01a90c708f23a548ef80d921e2063c041802b08e611c424b84ad096e11d40608f070d761f1c2a1875f0d4e39e439388571b721fc42c584cc806b1c74842804f00ba1b4438f86db0622065c884818f0faa00ac07980fd08e611c424b84ad096e11d42a18035078a1304060808300fe103a260c05d0ebe1d8c42b884b0fe21dd42278e7f1c863c62227c6a709950f1602e8edd098239aa01ac19101720a6c7748e750ada39747658eed0e4e2a3c01a8083053a3314563809f1c7d065e05c804f00ba3a3c7368a7d1d42036425480c10ebe1d8c3b388571096203c3f887df106e065c95483ef0862144c28f85b11d390c4605c805d21e23a3c53e8ea101b212a4060875f0ec61d9c42b884b101e1d243f887df106e065c95483f92441065e05c8ea109523a3c06c8721095a12dc74c86bb1d3a4a8473c416f80d21c7425c926b138501ce38e80fb210a0a7c05c804f00ba05bc05780bd033e12dc2d892a9111a144c1f783f921e23a4c7478e951d1600e413488bd00e505be14f92c30e3a03ec842844d017205bc23c8e951d7a0364878891a82df0a7c07d92c302de1c74842804f0dba1b4438f86db032e43c40c78381005611cc1e284ad096e39fc7608f1d1e32150c1b387270a3e2fb20cbd2c302de113405c805d1d423a3c74591850952036413492010e86003c121416f8e3a421405c804f00ba12e48bf92a900560fe48678e931d1e3a547458e8d0072036413480730e92215c3c688e10e7d03ee05c829b02de03ec888874521e223940b780fb2222) (ReplayFast.packedGroup 6 0x2dc0488e911d2e38547458ea11c6e03a4067816f085a38e414f8adf18623a742488e9f08f61c9c2fe8d6882df022438f871d0572009401a80911c2a03a406780b71d423a2c74b8e9121b61b7436c86d10e42188474a860102de0e0473683670b6a3044248872709623a720b7c6d1016e1b6431080911d423a2c74b8e910e3e022438e82b9004a436c36e8721032e16e41bc849106be1a0a048c0b70e3e022438e82b9004a00d439080911c3e3bf407480cf02de10b471c829f15be0f2491786b71df61a8c562416f81120a64048888319a23aa401e8ebb00c202dc89a8efd1de602048b6871f0e3a0ae40f28ef107ea18040b78e7701f2069400c873510b21d843ee80c122f2035c633416f806a056470f4091810202dc38f80890e3a0ae401282b50576436c66882990dba1b4439081a7012210b471c829f02de05641c08adf0d6e0f1478a8ebf1e2e3c3c3e386a30bfa1c9c70143c58e421adc2488595078a13a422b8367158a3b043518ec689d316d48da867f0cea30621e2cec906ce3c74928925908f62f1a0b7c03502de388a14fc0f115d105be01a8e2f094a3864030829e8123069c04080b70e3e022438e82b9004a436c36e86d90da21c8431083c5070205bc2dc849101223afc73e8f1705fe0d9c5f985791795024639090db09221c7438f82b505760ae436886d90c4246040f2829901221a0c274872109220d9c73f8e351cf611ec39d8601078635a2341d0db05321c742da873324461a0c76045b58e3a16d45f947338e3a18047838e450d0711ec5e6867f17a116d66058453179502460408e871e3a49449158f0d01f202420b7c6dd0da202040d383c5070202dc36c862102de3afc73e8f1705fe16d4789416f8e3e022438e82b9004a334486d82b5057602dc04081a702de03a436883c50dba0e0400f873108ae1a0a398c6d10db218843988ec91d7a3b1476385710bf62fca398c6db0da2150c2b78bf317c646cc9338f0c82df46848c080351c460a7c2dc816e878b02dc8d091810e3e022438e82b9004a0ad415d90db19a2065c2dc8159078916e607883198962033a0cbc0b70e3e022438e82b9032e05be36886d90c4200d470c8e2f1c4221dc8968e28816f1c7c044871d0572436c01a86dd0da21c8436d87f3092205bc25f84bd016e3a7474a8e911d2e38547458e991c6e065c23d83811cda150c1b3851f178902de044816f097a12fc39090db0fe6124438f871d05720a6401a86d10db602dc70f8ef31dea220c77c8ef1032e11ec2b88e770a86147c6a4416f8e3e1c7415c802506321a6a05bc08102de1fcc38e80890e3e0ad415d82b921b6334414c9181016e4b1c1e281970b723afc73e8f051e1e391c78982ef06ce03e434ac51f01ae470a2dcc0b70da21b741c091f9018e460404090db0fe61c7c38e82b903ca009400f82b5057633442ca80f90b7215c4341d0f3112116e678c8f091d663934048c3f5007a11ec06b809100321ce43ac45958e42124438f925b1cfe38d423d8c371ab20f0c5e343c5806a0a7c71141978052009436e86d10db60de40cb8150853f00d470c8e251c2e383c177803d08f6035c11ed0d30121022636c86d10e3a1c7c044816f0622069c0d28a771de63aec7668efd1cee2abc32186211de21cc4300817318b505be11e8e910356067c0b78e6c847b069c0d28a771cee05be55780b6811301dc53e80350dba1b440b78381047a0c441e2829f0112387c7798ebb1dfa39dc074864306c603e403080351c3e10b4035871d0e3e2e4c5fa81710792250c25d85b1234a144c0a18777106a1e4c87a825d00f9022636e86d1070201dc38e871f073e022475f8e7d1e2e01840f580f906ce2e5c5c987270cfe3c4c12484bb0b621e5428984c1901e1de40a140898dba1b441c08077085a0e7c26080e9011215b61af84e88613115c2ca91930611115e2b8925b06ce3b12044c39f0e3a1c7c44f8b8d172611542b8859d0c86115c07c8ec91e5247dc0f585b10a2643740a187770eea20d4425873d0f3e1e0400c82a102ea00c404482bb03220284729429f878a08f436e86d102de0e0436c871d0c420a7c7798ebb1de23bf473b86010c8646ea14fc6d1047a1b6431083c506221b740b783810e3e0e7c14f8ebf1cfa3c5c17f836717210a7e1e2823d06221b74368816f07020a7a264c933077e252214fc39f053e1b4436c8621099213a61b08e7089931c7438f83671cf63a1c2ce92b4853f1b4436c86210e3a1c7c5c98b910c863b2414f8f0c898300d438e871f1c32384c6db8e2e878b08f418886dd0da205bc1c080771d9a3b4c75b8e731dba0d9c25283c5085a11e425d85b10a26437482984bb0b62149c2d680351c36019436c86d10e423b5406b8e3d0982123430c90c88983011c07481d5014511e676c83c108a31c9c5fd43c58db21b447688621118215bc5f9423d8dba1b440b78381006a08f47488e971c2a0194074829b1d1639b41b386d10db602dc74a85431d3a147c2b58be2847b05bc11e83c500d612f471c8369081f03a406743c58dba1b441c086db016e150c1b483c51de63aec7788ef91cee147c2b8836317c50f1636d86d1016e150c38f839f078a496c2078ebf1e0a3c4c1b3851f17150f1644881e10789103e36d86d10a861c7c92d85711d8a3c241b38b8b0a32059478f43c58e3e2e343c38ec506ce))) (q (ReplayFast.packedGroup 6 0x9415d92c3034e020418680cf097e12f48c08091149a15c48fe859b02f303741f390ec827b17e40f2802d004a4b0c0d386d90da21c8475c8e752312018407c82490d7e18743ca904d101e144c3bc813c80e7069c36e86d10e3a01cc066869f0bf205e475f8ed3036606dc1c08e7d038e3c4a0bcc71d00e6033434f80190dba1b4438f86db036606dc1c08179073e0da40b290a30a7a072c0e688910ae2115c78f8b95206a2e2a0bcc1b7036617e49618ecb1d6e3b6473980610ae203e41b38edb1842489c135824680e7006436e86d10e3e01cc7718ed3073e0de41f69295015b0f9c5c2408981ba127406040738032022482980ad038205e41508a4d03820e7c07790532586069c2b8807310b21f0c1f39053034e48cc0ac845680e702043bf879b032e01ca150d053003200d443b8a4c82f30e7c00c92c3034e0204390871d0e3e0b6c0bc82bf01aa2a4c4438a950ae2115476280c103d63a9a0e0d053012102b682980ac816f1d940604091816e3ba2044c0192586069c04086cb0dba1b4438f808901223b0475b8eb9093203741cf81c1097e16b42dd82a107820aec1bc83ed0e320f9c45d90ed170a0e3461442a19d723adc76087210e3e0b6c2488e3b08f60afc54841c1816e3b12048c0190112018404884bf0b5a16ec0e082ff05420f021e2c499237d0f0607381d523510a860f5839f00c24b0c0d380810d961b74368871f05760a843ce879b06f21c64425885906be1e443e1923321ea0e545ca42ff897e16c428992c3034e02047658ed501ba0bfa0e0c4bf0b62144c2c4806125861c8438e871f05b612441e0839f03823b9472482bf152a2a4c2298a90838301840d3808109320f1471f80dd018243743b18e351096070439b43c589320e7c38f80d708f6437454882bf22810f0625f85b10a264b0c0d380811d9638f476a80d505ff126406092bf0ec63b4442581c187ea443a048c0612586069c04880ad073e07ac05b8f190932039c0408ee901ba03043b088590efe1e6c1508197857646a442e81911cd203dc0ba40ad816e3b62048c7210e3e0b6c2488091073e05e40568ee51e320afc2b88a9282f3393405bc571149902b638f847b152230dc15f85711dd1024636e86d10e3e38f476c8ed50ae211ec61b8d5907860de45e34089a586069c04080351c32389470d8e1d00c2037424c839f03d603043b088590efe1e6c15082bb057e0af47078e1700a221740708e11014203dc0c88174803300d436e86d10db6022400c8e911c2a3a2c0488ea1170e162439381b302ca0e047368e9b0a7a0d9c28b8bec81233a2c17780611d2e02140d180cd0e3a1c7c3f9869f1d3e3a642fc84990122334486d82b91d1238dc0f28265032d024674b87f31d321264066871d0d3e17e474f8e8b006a38540d1809101ae02dc71b409185de01841379204803302240d180350db21b4438e871f010200640488e1f1d76018491880ad22da3bf489a81791d9a220c66882b91d5200b430c8efb20a217f41328ef5032f035c5c74179812202b477e80891d763bcc00c86dd0db21b4438e864302f20e0473b86191df617f48dd41799dfa3aec21686d90da21c740e083c90c323bec2fe8dd0815b024401a8e1f0112033406280c90e3a1c7c34d80ad056a0ae4189801f00f902b603b80910112033438e869f0bf23bec3f98ef51d763bcc01a8e1f015a390405bc1c5008e033438e869b0fe603140648196815b126491880610102068c06b826f171d024600c80350dba1b64368871d0e3e024417f8e231d7e3c5c05b83811cfa0d9c1e08ed3057200b430c8f1520a217f40bc80ad1e1d0f0678b86d90da21c7438f839f172e2e4c33f861917210bfe04481b705fd0c26321912e85ff1b7436880b70702024400c842d0db21c7438f82ff0532436c15c802d06120f0430c9050878300d470c8e131c5e21dc714836708a10c2621686d90da218641e242ff87820e7c18482fe87833b7475b8e7306ce11e217fc71d0e3e2e4c5c6864324b1024604481a3019a1b74368871d0d3e1a6c2fc80911d7e3c5403082ef03660e0473e80f906ce05e40f59183049105e638e871f1da605e415a8265062e0c4c4fc89e8838f0d9c07c82ef00c21c7c1cf81eb171a2e5c124859709821e52048c089019a1c7434d86dd0da21c7c05b83810122334486d82b5062e22440db8571019a1c7434f85f90fe602040d18eb30b2a393422b920b1d8a3c64793826500be0bbc06b83cc812302240db8090832f478c189807c81231b7436880b707021fcc00c842d0112033406480350e421b6c048816f112221dc1e08457073e00f424683f702ca14f4221416f819a1c7434d87f3038e0c5c8f140918e4216542488091073e0d8401e40919daa3adc71e83c108f60d9c5e3403d8e3a1c7c5c98b8d08a62e2200cc081011203348c091f9234202447798ebb1dfa3bc491883f50c0206cc73b80f902de190c766888319a23aa401e80190e6a21643ee917921bd05be0d98e770dba1b441c08ebb019a47e477e8ef10c021b64310871d237502463688089019a47e436c86210dba1c7438f816f1d7e3c5c17f81b3012105be04481b70dba1b4405b8381011203348fc873108ae072c44840b783660222048c3811cfa0d9c5c88c0b18220e7c1de86771da62e9c4748c0c811300d4390871d0e3e022486d82b9004a) (q (ReplayFast.packedGroup 6 0x419a056c05f00c239c200cc0350d961b743688721003244440568e971c2a3a3418880b91d1e05bc14491f10e2e0fb474482d906a63a7415e856b02f505be74780351c2a3a4403486dd0da20fb40ac83e71cda0dec1b0825313d207b41398e88817302b400c80351c2a1b2c36e86d105163a7c0bc8e8902ca057c74d871906a6395c389827b069a278a056c019222200d436586dd0da21c840568e1f1de63b3405c8edf02de0a2438b83ed1d520b641a982bd02f615c477c91f11dfa190c184417b94e62b3c1c88a9c82df02b400c80b91dbe44447668ef3006a387c36e86d10e421c740ac837b02de3bf4321817b1d520b6415e8273138d05ee01a8e1f01ce01a48a6416f9dbe444476680690e42094c0f68ea905b247c415e827321b23be205cc03506d2387a056c01922221b2c36e86d10e4205bc186839f015a02e4144871707da0b640e0817b20a61afc8f881c702b20dec1508450838f1c7438f8eeb06ca3bb496e86a318c1070638f8ee3038e3ab20bdc6dd0d960d4c1cf81c102f61c7c75981c787ce0af454641c19dd205ee2b88456815b0c341cf816f0032444436e86d10e3e02e40e0815906f6071c0bd8451054202b473e44518e3e3a1c1f383611709071e36e86d10e3e0dec44891f124b6071c77180ada43a02b20e3c71f0ae211e477491ef13cd07060b783ec81730c341cf816f0032444401a871f1c3a07041f680b907ce308a05cc03510ee41ac05c41c1806a387471187211c5e070482986bb038d0c3600c911102de11a40d38a7d006a1b2c36e86d10e42386c7658ed3061a0974144871707da0b64752835307ce114442e8e5b069a2c740b2918c88a338f48db80d515ca2a74444845521d90c3601a80192222386c0b78ecb0d961b7436883ed07ce0564739837b02ca057c90b871906aa2eac4f4839315dd05be00c806902de44440d3845109820a2c0bc8721061a0b740238b08861b0a2c0768327061a0c8a260c39f006a1c7438f8e23242a38ba228c019222200d436586dd0da21c7c70d81791d4a0564739815f00be03e490b8c1506a60dec72d877100820d3442b8aed15ee1dac0b88112861b0a2c07680690dba1b440ac837b0396096455392ee82df006488880350d961b74368871f02de3c547118ed3073e056473e81651e221c6490e837b0e262e520b7c019061a05bc1b4c451008e0da223cc36124b5114614580ed222201a436e86d10e4205e416e832706d2007c129825506f62a9c1e0c1b3019d0da614580ed22ad05e614580690dba1b44849815906f505be1cf80730fe605e407680350d961b743688e2107820fd422882870e2e0d4c0b7836908af1c7c6118c5307222c1a0b7c6dd0d960a1c1a980351c2e03b438f816f061e4bbc42e84bf1c2221dc1a68b0688a301cc01a8e211c5a018c1cf82eb01da444453e86cb0db21c8438e871f08a20c8c4db82bb1c2e17c40f48bdb0f3a212c3ef84330bf21a7c25f887713fa189c6254451806a38b407686cb0da21c7c0b7871725de12fc43b89fd18a609ec1c98e17160e280c1e4c12311610f0601a87f31c4a03b4390871f1c1e124423d8c3706d321dc0db84bf25dd0c3600c80352222386c0398ed10d961b7436886db02b239cc0b292171dae1c6429f837b0a3246345f543099dfa44447668edf006a387c390871d05121ae477d8ea905b21a9415e8ae285ff0514086419783da08da0bcc4a109323c1a044d1cf054d01ce25e91ea803300640398e9701123a3c8298e99006a38547458061010a3a449618179078a06ac0ac8e6c811301cc74b808500323a7401a8e151d1e3a2c74886dd0da21b6c04483ed06f229341f3835f175a165c2c68b9f174616fc0ac853c81133a74748819f1d1601849618e8f1d3202240bcc76310961e447458e9113760d7c55c4073803200d4390808100e6387c7798ebb1dbe01841718179032e06dc82987690d760bfc18483c485ff3bf475d86d90da2069473b8aaf0c423bc48b9860102e630ea0cbc2ff02f33aec76f82e300c200d470f808106d2099c0bc81a5061905e625f81b70b5a16cc3b480dd093200d470f80e7078a1d7c42b87f102f246e426681d5057611ec0cb43699df21b7436883790ae23aec01a8e1f0d96059477b87191df61c4c5fc8363061b056473b43098ec6212c3ba81591cee03e41b1813885ff3be42b88efd1dbe1b6436887210d72186477d86a51589065e8d48e4082f312fc38e86a10d3501ce0408019006a069c9618073032e414c0bc8e231d7e3b8c78b8f0f00c2127c06e80c10ec6212c3ba81591cfa4a5460a403d807a0ef45e842a18e3a1c7c1cf8308838f00d438e871f1c3638941cf864316ed065e03980190dba1b440cb81791dc63c5c789872706f24a541f38bac838300d470d8877232638a20cbc01907d905ee38e871f06ca37fc8974179803215bc526413d80c24be2048c7210e3a1c7c0bd82b480e7006496181a701021c8438e871f00e60ad415c82bb004a07bc16f80e1027a0c340678091096612f475f8ee31d5a3c3c8c0825f02f104f639080190e3a01cc38f82b903de0794016802525861b7436c86d10db603340d981b70d3e1a6c1c085f9027a065c35f861d02ca14f48264197836e06cc01a8e1910ee38a48e88e1300c2308412180f906ce489a048c72100321c74039871f056a0ae40f782df01c2) (ReplayFast.packedGroup 6 0x1da603191dc8ecf128c8bc476580d643223b1d03918f90a7e035829e8ec3126c943475f80fe4a6a3adc2e922f901be02e806e80eb017403a407180ba01c20bac08102e9090603082408547020c1514177810205da0bec08102f910d603184348867018c219408d80fe0232218c063086110e60318438886f018c21b424580c20912124c0610491090e0308242848f0184123414380be050a09dc05f027504fe02f813e8283017c0a04459810a116222ec08508b9023e03f808e812701fc04942a781060a9a22fc08508bd1d5e42988488eab214c40f474590a6205a3a0c85b0f451cfe42588248e7b212c3b7473b90ae48f239cc85710611cde3e987d08e6b20444044733908620ba398c84310411c6642188188be3217c2f8471790be206a365c7cb10711b1e3e588288d2b1f2c40146838f961fda32dc80f106d196640788268caf203c3db4655906a2032313c835100117de41a87b48beb21643eb45f390b21e2a2f8c8450d8d0ac603082b08bdf03e402f91208b6b01ac826459d81d6415a2cdc6e90be10d5e37683568b2b01a4821425380d2094a2b6c71d0cad096e034825a84af01a412b425580d2095212cc06904b10ec638f83b08a171bac285456b8e3a1962222c06b0889054603381508a231ba42f7450f8dd217da286c6e90be5142637485f489d31bac28844cd8dd61432260c6eb0a1111e6375850e88d31c7432d44578e3a19521aac6ed06a90d66376835888ab1b9c38b43b78e3e0eda1d9c71f07650ebe38f83ae888f01ac223444980d61122221c06b0885114e226807c88a31c0c851444b8dda41e21e3c3ff20e90f16034903a806b00d47174397806a389a1c0c0351c450da601a8e2086cb00d470e4353806a386a188c0351c310c3601a8e0e861300d470f42a1806a38b20e0c39b07b5067e33587248333176401741798cc21c920b7c66f091904e60d3806106ce305207dc06b08950306134923a815b203c3e4409186c6222a03ec997003101de2c78abe80e71f2c3f7403d8eaa215c3be4019806a1b7436887210e3e00640b490f1007a0fb41bd87bf00e6388c7798ee31cfa487403283e7170a01dc8888ed3053a05bc16d82d9008e037c88b40778dba1b4400c90f106f600f41f6871f00e639f490e8ee31de60f9c5c2805f05ca05a43df8ebf138206c488e8e4701aa01dc0488ed280ef43d414e911e80e700640b486dd0da243c41bd87bf007a00d438f808503624474884818f03220664014802300ee2b6470f8edf1c82397c02f80e701aa00ec03e91111d9a190c15f8efd011a01cc07d8759019e096c778884b097e17e43ef91791df101f600c81b1223a01dc72091090332397c01d816915b2017c01e8edf0e3e063c0148191010a1c7475d836304ce318c17180d521ea0afc3ad4077803206c48848199223a05a436e86d121e20dec3df803d07da1c8403e889108aa114c056911108d20b6c03b80c102720a248db836102df1c7c5408a7f077a2a2a09cc01921e200f41f681b1223a44240cc81690dba1b441bd87bf1122115422980ad222211a403b807d0e3e063c00e817906c205ba060c01921e200f41f681b1223a44240cc81690dba1b441bd87bf1122115422980ad222211a403b807d01ce1c7c0c780230e420d941b0816f019e12cc24840778e42444416d80850e3e39d472a8e351ce60f9c01d80d5057e01dc5528a8d078e08f2056c01902d21b7436890f106f61efc01e83ed1122115403e871f0362063c0799109223a021436587210db602b42b692c302de12448298165033e1c6429e81d5054204e43bb88350eca030418480d50382392a184cee91dce145c81b8bea85431b4436587191cea3a040e0c3e7206e31f20bcc72120aa124203ec085036244240cc8191223a43c401a8e1d1c26474c7078e1105ca017c0d5803b00fa02343ab88590ec20f140608e250946414c714407d806a0aec15f90fb1c3501de888871d00c6231c73d80730b3900f600c90f102d200d436e86d10e3e00f4888807704ba22fc143828b06f6387c7118e131c36385c0d582eb0c860d840d8911d01da38bc884818f0542066407983e5072e384203bc03d00d2006487886dd0da21c7c0d8818f005248fa01ec01921e205a401a86cb0dba1b4438f838103624474884818f033200a4544807700fa00f456c8e1f1d76390472f8ecd051a45441aa8ea916fe0d8c186403d8e3e06c40c78029151203cc0159109033203b488e81690f7e43c436586d90da21c8436d803d0ada0a345bf85f123fe0a8430c830920a60594828853d0a160704188849302f23c5c73e8e471d5a3c4c1608727137d0c46015801d084d0c262b68308861b0d34536407d803206c488e816921e21b7436883810f7e1c8403e8ad91de63aec7208ecd0c863bf43f983631dea124423d8efb04de27b203ec71f0362063c00e8023221203b488e81690f7e43c403e803c861302b4390849102f23b4c78b8e7d1e1e391c04181ab0272127c06b915885431c7c0c780f3004605a43df90f10e421fcc0678491092e12fc25e819f02de3b4c73e8f0f1c8e3c4c78280830d2905be0b78890807b074c44880350e4238647118e131c360d9c2298643007a38bc3f98490838f019403e41c18e823b420bcc8910b3a114c01e83671d6e190c764404f8e3a013a0b7c453007b00f45cd40b98096)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x150a716c679077e2bf2714c1eb0ee937ee1748dfa8b571c342d54e278cd21c92229c453070138962e5859a9c471b7c369853e84bf097c79b4e218b8a178230fc2ef2591186e30f86d30c35271e27789c69c3f1bbc3944e1d8cde027c24a4b77834a2dda70dc20b0bd121de00b800510ed386633285109c2f306411c485787e2215a709ce130e353856124888f0285384e2b18dfe84bf097c79c4e118cda08b4500ca01210522a62be88a89c1f01ac0348e038b9618726ffc8cb0afa233a6efc01f04a51d763a787e10eb936e632886530c2d36de1f3826706151d0e3a1824299a31b7c37181fe998b0ae419f83b0807b035c0d481930ae2023c01e8c56995f079c656c2f104851efe3df87f498cf41dc2224c638d26174c30b4c6183ea0b34159865d064d317e063869e98b70fe42354c5781ee064c0bb4c5583f2094a628c3e705020c2a627c57102f931360d280f90285312e174824885970b2c623c1f505653116083853102a130ee25c864d080e11b261bc71f0e4930c63788714985f1c343724c2b8b8e1782613c6ef0e2928162cd851100b22812611c33d02420d5a610c6750b92191a054c053015130663368724982b1d1441f4c138ff6148a608c565214515662ac89fc981b40fc3954c0b884a11e25f9c22717db1b848414bdb8aa624ca3dec5c70bc500ce019806e8e671ccc3de48838942220a5e6c75710c52f2e0fa8254974f09f42ef8a24972f083c8814b918cca1c925c7c1ed050e09522d5c14b09de130429e853f097616aa0fdc1fb03fa1b925c6c08305c233025c5c5bb0b5d2e2625283f50c0210e25c3c601086d2dde07c8a9c96e30214251873a9613049c1ac459f8b6e167a583c1bb0756061a57ec6f70e552b96076912a95c712143924adf81da2b760db80ce95b30b240f782ae959f2b3c79c826d1fd12b3e140826704fe3cda563c62f1a592b1631486251a4916662cc884c8bcf171c2f34ac388f611dc7a74abf8d5a1d1c42a4ab981de03847aa47b58c861ed2557c61304b52a968429087154319842b640f581ea03e47a14a9d80be4aba54ac059005d2a4e2ea8a918e161b92547c0c70d352a3617081e9057a0a8a545c4a90bf610ca544c0c704aa2a0600f81c694ff1a9c1854a7d8372040c0a845278a4e12ec2244a51896a294253bc1bb07560f6a433c3ab055d201e32483b905320eba39ac73510ce201c39986770c8e1b043944a7387a60cfc1d74a6f8aca1c6a536c5c50bc529a6302871710252986091835494bf04ac1aa4a5d8e0e115252dc6770e55295632e872494a30ffc2224a4d8402420a215c6650d7d10862108021085529060298487140b0fe42114a018dc214224fec705214527e62cb8572874b0ef41d249f58e3a1c924f3c33906a9271e20c8478938b173434f49c3829627063868542937f0cdc47649bb8e1a0dea4dcc31d0d7126de1138358932f166c37486d90e49252636f859b0a2201641fd8422926713bc285491b866e0d5a477c4190a1123b6386814b06f523a6376872491cb0ab41da48e38b9a115a470c70d0296155c29e48dd8ba200ba463c21f10492306374819e825f04bc23c41d98ba2173c01741c983b2072406748bf82620d5a45ec1250a1522ee3748724874f1ee41d348b386720eba458c3170d752146428882c913f0eac8b5489180c21f8c8c89105233a003c121488d803a08ca40ec81d0c090f461cf83d0911311bc8de8472910f22240d28886911322247cf81ad1f7522260d581a7035e3e8a443c1a9034e3ea2441c3f510ef10cc45a806e90bf06dc077831890bb017c28f876720fa050a42dc6ed0dd208e242cc5d308ad215e01c8433116a01c2429c0470145212e337849290931a8c2fd8684908b0d848814843846a08dc19d835490731c4c31e47b5857a07a43da477f85d207ac1cf83670efd183e28b81428333176c0cc46098c12183c372440388061004372408981060bac1cf808882730d9c09c888f048120de13682b0906b1e2c2114831895e1112417c4ef098120a61f5905a8eff1dfc1534827897a1112412c3372105208625d80fa8fb7019c3ed481f8ea61a0c267481b8cc215aa40cc5cd0a21070617481eb010601848ce8cc123ae1e840e043c180ce0f0235ac6b50e4905d61cf81a702e9205e1f0833f076920461ea80ce901f0b4c2b586e103e617341aa8238901b070c2dc4809838641c2401c3f10861200634780ce8fef199c39247f380b2108a3f7c1bf00ce47d23f6c5f90889044e02581c6808301041a681128fcf0b8c2fe86a50d09023604681130e7a1d623f2c5d30c391f7e32e856a8fb706fc06747d786c617ba198c3310741023e23f808e8fab14cc22147d387ee149c22147d187ee108a3e5c02d08491f2637387248f8f147c0a147c38e7649f20e0c241054e0d6c0e047bfa39a01ba3cec4bd0b551dfe3bf879c8f6f0fc421947b585c2458415147a386c60ac444785ee8f3f037c0e3479ba39a202a3cac3f7084d1e4633182da8f1b083c037478b87fa0fec372478980de083c2f742d585aa1c923c3c0ef09bd1dfe8eb82b086ff05641bbc3770dae0dfa3bec247231610ca1ccc71307311dde255921080170214005423d80fe08f23bac061171d0f3603083cc86a3015c1a84771810a4a3a3a1c0630e8514ee29d853c8edf020c5ed476b810a48a22d0c4ab0b41) (q (ReplayFast.packedGroup 6 0x11cc010881103c6028240bc4e7164d0ece0c488170765432628f8f58a18f160c4c050c38aca170285ec6590fc542de19f8a7307a61c1c849cc4706f1421e2c78728927f15f449f50818722251283fc71710992376287859b083a23720e7c899039e2c4283cc3d320eb0c741f650718b022d0a835c33f20cf1c2c1be50638afa26b282fc57d1bdd415e2be8928a0ab29cc1e9903aa0a71c340a5853c839f078c0e780cea0a3135c2e0504d970619fc5bc504389ae1ada81dcc471ce140d62c38d3e9f77161c59b4fa98b0625ea7d1c58312a93e7e1c58b189e571b5c22a4f298b9219fc3234f278dce30da78fc33f07a60ec278ec70b1ce134f620383f90a2125e6211850892eb25e469e89750afe261a69ec5810b0e34f24bcc5830afa16144bc4f1b931e161c6a24f059902161c4ab4ef19dd62d2c7828c9a9dd73bc47754c058706301278cc62518613c5e1c98a1094af0e4452b4f1584460b62789c6f3194d2f3e1c18bce9d033a0448f49d1871a274250ac391142928d61c78a349e230e4c5044f0f872a2752754c4ad1d513c36256846c9e1715246814f098e12185a783c4b90d3d2f7e1c88bde9e0b0e0c5ef4a57871e295a5fcc38317f12bfe4f1838915fd205e0c488169e070cfc1ec83ae9dfb0e3c4864efb8dd630da77cc62f16613bde23984ad0929298e5318cce9deb163c6d0412f883604ba753c82d0e8a30aa449c8931d4e23241c388a093af0e544eb4a0f8726283a50cc39107262862779c02104713bc61c88eef870e2e725d2c39117492e861c38ba08197009c06543d589ea00ba0c0c181062e0f54755802708e53bb637d83bf0e553bae588838b15e92bee57d8b189da33b4458b4af787162bda774c1c5019d3b9e127861a83031c7c25c8473004e0fe470e84db019e1c940c086cf036a0ec2065c0cb08e522ee38f88ba87ab027c18b88b11d56120426d83d50302033a29cc7050a713b961c38bf49dc709843024ee18da21c920fec1fd03de166a76fcd9516813b762ad853894cb0e4c5324edb8c5230c276cc54d1a393b5e33c862915553b561bd81b98372040c0c44ed387223252270c0ef09c13b461c58af89d9f18bc3564ecd89721a6a765c57516c13b162e58ec49d931bdc33c87289b2b15d45a14d8d9b1a3652763c3d906f53b1638186169b1b19e46c64ec38cee19fc6964ec18cee19fc6f34ebf8cee19fc6c74d6b8b1a163c6b54ebd8a9633a275dc02f068e3ae627b86e49d6f051c2a14dab8b2e36aa75ac67f12553ace27b814d13813abe6f7858d1bb53ab606e87c294c70e3c1c88a629023135c4444097862e3aac239802700560fe4756809707ab1c7c39284950d9e136c40883b0812f0c5c755871f012e033c39283d50d9e0ec2756c1b103113aae2698ea989721aea753c391116f0e0c45b4ea58cea364a74cce991b153a8e33b862f12553a860f785089a67309c38a86f316a934ae6958d329d3f04dc2914e9d8cee2aaa74dc5c7108d3a661c88c9295f70e2c57d4e97883a08bc2844e958cf22bf2749cdef19730e4465c4e91872232d2747c38717f93a366f78e8b870e3002744c9731d0f18bc4b84e838a9a349a50ac39314292e961c38ba49d030e2c48e4b85862e0fb244ac3871709151e2a685471a09224e44a889d0716224a73fc38b160139f62a68b329cf72bc41c58b328113069c0444a698c4629a2301c6f70c051d7606d875c9b6f0b946db409184da0242628c2e518a129fe06e8a7e8b3f12742cf45ab8aae16aa42ec1ad10b90f4617583d0909312a4424413985de04e2060c2e30181045607b8114989f06a4627460f835a183a5c3c4a9170d2b1e3128ac6811f035c0474b8b836e2e2a422c1ab108927e627589f88edf0bac3b7476b89421daa2d0c1af0b411da617687688ecf018c3b348f5837a23d2619c1bf186539e63118a6c9cef070c1f0475f81a61d7a73ac71f031a00ac38e818b019a11cc0dd801891e31c740338027019611cc03488f10031238e32f88e28f3f011c3cf4e738c021d0a3e9c4bb0fa539c619f83789cdf1be43944e6d8052007411c425783da095a735c6e10c3939a62e6865f0b35399606c87429cc70d8c4524e618dc60df272fc287212921de1f884348e8721dc3a14e5d83ce09841204e5b838616b2625c1eb1895396602a813492ef15dc2c2858312ed1bf637e86f30df23812698cd2b255a34c2695c6790cee34aa72bc70b0b96185a72ace550c5218d45134e55945618ac6974e5381d20caa088cb2b19de04444b64e519a4e18d45124e4d881a286a725c6230c5e34ba562cd27158a348a296c52d2199392605f80bd0482223c0a049198bfe09143c9879720f6438c0a080bd086d214e06f88529223244448c840d1225391e372878b1553175c017492b8dde2aa4394490f87ee16d247bc3b507c50f36177835f0799104602285df082123d625b85ac841319842ec846508ad081647a8205121e082448c4205840a081c49548f591ea242410588f69c8b0c8c334832a9c4f03b41918e270655390e0df83e09c8307b412d4a698b8a29b433c8a689c130b9406e86a91c1138fe02980a0995b18046564ba997521e845c64a7786b629da71ec1ad1c77147c09d41158076064c08a40438e7a1e0201ec043007938e62888e378dbe11e271ac5cb0a21180e33c86029c5f01ac03386df0da6) (ReplayFast.packedGroup 6 0x43bc6e14573880a025c0ce89c70d9211342bc8ab70772032c6a584eb0b2e427439a81690ae5032e3358419019614422b4cc210b92439c41685690ead2ade2bc8ab721fe37a255bc66b083238d457e8dd5070e2ffa364ca730d92433423849c78e3e37042bc8d610cd61f246f986c9070e300a065c6df01951b2620c866b03c7078c539419d8e3e067456488c10af22ada0ced0850e3e11340ce903b0a721b244e3513d8cd610642874de1867e3782897c6770df21caa4e3cca9222a32fc650866b0832165c71a90e7196d1b268978125089a0e0c5f78c070af22f243358419138e38d45f286c917fd44ee33584191c6944be383833f1bc20bf4842844d07723b3476283e90f9e1f34415903f184237ac33b86470d821caa81dc6e90e4a19ac88b8de8833b1ba46e08579033a358238cc3d314e61c3481d4407880e1442202c4051aaa1c62745c6e9033935de19f87071bc135562be85751aed1c6686f8d828e2f1c2c82a44858b8a39e44098719207e1c5c42a8ec90c06145476d44059aaa3a2c24284050e3e44ec3e4912ea2771c7c3e48deea25f15d46ed4e8b880a3a2c89784c10aea158c6ed512f8daa15d485f8dda9d1736fc7459119080a37bc849c6d5217d3bee1fc84708a7313bc29c4d5f8af2357a745c57b1351101620285751a1d30de53983d3024a311c23c86d51ce106763358c368197106423c866b01961b842e88407223a11cc07e80cd095a06740c44cb98cd63bea202ccb91d161bac2028485186d10168498473080a11e42608387180229cc1e98157188e0dda849c0cd212611e41c38c011e3e046c0928188a1271b543718387180229cc1e990929d1711c401682b314e63a2a04bc097225e44ea4e4c9c916b9355668d857f0aea35524cec5811339340e2a58d02a277025c884913519ba15e468451358afe15d466d4ef58b1a3bd26a8c57f0aea354229cc5550a7144c62c790e6a25f3aac74c4de99bd215e42ba8d629bd3370c2bf8d568d8b1b141a74de1a0760eba6eacdd50aea37dc57e8de89bab375457e8de0a25b1c2c2eb86e4a24737342ba8de2980b301465e51218b2e16346d74bf997f232c24d6d11f1b8615ec4d6511f8aea16044d04b3b967615e45ab49d9872a2762781c33f1e0603f41da419d825e00bc1fc8495033a11e288ec2b3076939fe5ac857516c9359673f8b1e92533594494857b16ad35962ba8581124d35666b285750afe356288dc38717fa15d45f85119824a11e288bc391222935966b285791b89445688a8c850af232a288ac5750afe320a888d0470e29443e0928e38a21b256c2ba895ca2131bac883c667186d44062058478a1ff0e1c5e450cb8b0221d2794c5d1042e166a793c6651c693b9e094802e9d431c243724e998ac21702087c40b021e11e26cacd95130215fc4d64d958b0e16046b14d3d895a2cde25c86bc92f72cdc2bf858112f52f4e5e98c850b0e25725e9c57f0b02255259bcd5b0b0e26924c3c9871676161c49449878afe160449148118cca34f204bc81119e6261c3338f27012d2bf633f8f2921962bf24c3c81119d615e466c48b19afa15e46a346c98b2e439a0f1cea10565073e3328d3d08e1025e59b88111162199c0e7809703c643c4333809703c6204461b86c920aa0e1c5e9857517a9060655d85751579025e33380970cce06020e7c8b10cce2cdc4088b41039e078c6ca41cf90222d0433383e5062e3aa40e78d9491632cdc408846f08e212b425c802d11620acc7738a73130e0e1c5e1857917a5261e5a08fbb124a076c6ca48b18cd222c24c2c9850aea15ec4c349859ae216044c24b379176204474c8b37191e15ec0ea8956a1eb15e46404b379d32204459b8d7b0af607544c74ee79af615e46a24b3787222cda74cc811166e113474c85c721ea323c64e8c9b192216348738c9521fe19cc77350ff8c8e432c70f4ee7902242141c38393173a3b9c50550f5872243c66bd85751b0d43a618982de9d33204474c8b37902243c47558b41166e199c87a888921d2027c2bd8924a1eb199c87a4b3790222d042bc8b36a1e3204476f50e79e52432c87850c38cce1f2245dc665117526662c289989023204487f90e70cce11bc25690c2a1cf4404408866721ce43fa880c8110cce437287fc8110cce353a87bc387178d26762ba899c9d43174475050df8aee15f46df49998aee15f44cc48119e4e20420f1c1db03c5204686f8eab102243da755c4ad1d5543de87a90e8a1cf15dc2c189771aae076c87350e9819611cc444802101c2072405050dd8aee43a2408d0df0b0a204486e84d70d6e12e4444809f0aee25a286ec46f095a12e445885770b06439c86e4811a1be16142bb8583124e2ce404f84d7102243d625c86b6a1e319fc37b8728a1cf0e4464150dfa1ce437c86d90e50aee43c2879c387150d43c62be8c370d924154877c38717dd2a161c38a84a1db0f4c78ec24f1e3943a62c18b38a1cf161486f83171d5211bc2bb857d0302266286fd0db21be43962be85771b85293e658838f149d437e2be8577072232a286ec5831aad436e2bb857d16ad276e1ca89da9a9f15dc2c1857d1a9d43662bb857d1b89434e2bb8de0a19f15dc5b149e5872a2792866c02d05653aae26b846e83c7078c61b80cd1d561b3c1f5909d075e062401482b29e070cfc1da8f030311284e1c88a1283c7))) (q (ReplayFast.packedGroup 6 0x2ce65a78b5d16c62d547518b5f22122ce25d6c54b19f52ea65d48b45072231c25d4ca61164d2e86609884c968b15d408f8d1295f30854112802e95ef282c1c589ee95eb35941c3839117592b5e1c88b4c938f271c6444ad38e1a42e2206c40d023e43c2560ce9116c92af61c88b44950f15f46c5445b88b629b253acc0516d927e64fc839115ed27e65d08b14938f2f3c59e480797f22d82402c80507162f7c57a48059dde2c423d7cea722a11c061708ba88d830b9c8dc46af8aee2fba162c2990589179e38a90470f79103608f90e483031034671411f812e060408f85e71c5e35fa2f3c11f0302025c1a7c5771b750cbe606883a823f060408f90df1c5e360a08fd0ad023e38bc577411f8302047c85b90a90d5e0cbc2bb834f1c5e35b21a7c181023e42dc38f90c32152171c357832f0aee13ac2cb834f1c5e36143608bd4869f060408f90b721521abc19785771c5e2d0a197cb571592367c5f7820b0df20cbc1a78e2f1ae10d3e2e384e50be2204c3d785e709fe0d3a360c70110c64372357ce2f0c8f43646c4411f94ba06048548d75030242a436081e30e3e430c2e38805023e29d456b8ac915822b4c543867709d63bb43808862823f355417e811f100e19dc4fc820b0c8e3bb44e38be48c8f171c4308865102a1d0441587470bce0b1c323914d0d5d27e657c8eed10ca1d1c35686230ac611445b34807980e0e0c5b74805997e32a46508b1719762e8c37c84eb0b2e2f32360d0a903022014360833f100d20160c08abc8d830604854871f2186369437388070e0e35dc8a283b902d234242bb8d6d1b122d0c6c28deb0b2e082c17e867710c21b0440a8741100a1abc2f382c7229a27e26f5cd6d1b1244bc6c2411f823e2d5a55ecac90aee2af26d2cca90aee32426bad11516760e0c39a4d5598060e0c5b54a33946615e452348079aaa436c2bb88069aab35545a14d6b9d8237ac6fa4d5597aa0e0c6484181a15a025c0c08e2f1ae506060c08e2f1aa90606717915f22d615d42be871f15de06046b590c3041639c46d28861102a428473c8d74a2d738bc8774701865e1c043ab51618afa36628afd0a91ab12f361978bcd21b9457654b87bc9b4b43746d2515984020d5a6d2d1591b4a2f8c33b8d7707721cba8acc6f90eda1ca41dc86771aee2fd28a6c087081611348a651578afa060203bc58d00ed455609285630a1515ce2c68572a2a3171c3244e718afa39c26b9c57d1ae5453e2be857519d5452e2be914a9ae715d46b9514d8986123a8a5c57516814526035829aa28b1c7c88e83b5005245128a3c40301f5451601684f903f519c63388724a28314f429f84bb0b5944fe27a904aa26b0ce4530513185f61ab288bc4f50dc943fe5a1857716ad43de02981a0a1df15d42be8d7ca19b0f841d84e8b85fa1ab26f5c6751bd5025e04b8e8b15dd201e08f8ca88d8320f441d882b207e1ca439786c1100d35166a290cca1bb19dc37d87289a8b15f42bf8d44a19b361c2c18d62a13b12dc23650938b96143281dc6651c49353e332850e95df353c5774edfa1ba3b7a676c01f005a108a548c6e90b962a42577ccd90afe33b24e8c2290a1d273e4e7838b13a1273e4e7839515dd2f6637a86f117b13bde2e882170a113b163168b2c9cfb2ca473e8b229d7b15f42bb8ca897232e441c18385142d27a61c88393070e27a2737c3910726282a2a3ce6f0a8e3af467b4e718aea35e2737cced1a3e152467e4e358886186a717c1250ac6424c2854df383a246ac0d04dd58a962c925a7cb610a962d3a6afc5c90cea192204bc09706723576098835496ab35745b1858b16a9025e74580971a9535762c7858d169d35662ba8b2695ff2bfc58e4d53819216b47174d4b96722cea58fcb310c6a274a4f2c9e5163d352633b892a967315fc2ba8b3899732f241d84c378afe3222604c6f5178d2f261a28347005d2f1e2bf8575178d2e464fb838f1755124e77b849295fb1ba45c84ab7883223661fc846c812f025c85385a6915f158c38d44c7898e344204bc0971d1644d2364c70b049e172c30c45738b1e327a04bc0971d16356229cc70b1811025e04b8d08823f0e0c5f7409b87a639c204bc5730d92025c45d809b0cee10642bc8de911b222bc20f84170dd21c7c27785390aaa24cc08f8ab70e0a00bc1a286e4956f17442e58c668137106404d45738d92025c45d8e8b0ae6026a4e3c5971cdd15ce33b85791bd215cc457cd4b0b2e1be4275872910c622bc88a90b717920cbc3ab85c921423572457c3831792078e38390be812f025c20c81d3222d026e2bc8d60812f025c4e3809b070e30dc39a409b8cd6124c04d83870726078c4f988af024a11e436f903d042e23ba4e3ce8b222d1f262cb8e1e8d9336fc7458d5e8ae713bc2aa84c08ad330141c3839117451016128819d8c3a1864065c4bd0885025e04b84b711ea16b40e1909c812f0d240ce9085080a113404b8539197211bc25c8ec51ab215d42bf8d492262354a04bc097080a06742b4857f0aea032c87b8de88ad315a46bb83b91d9a15cc0658d588ae715d42bf90851d8a113457e80cb1aa515a6364871f207506762028097033a1b2438f844d138e15cc3e4866b1ab2428439a832f0df634242bc85691ab91cd65f78579179115ce04b8405033a1b242b98df7070e301a2b9d0a7012e10140ce86c90ae6) (q (ReplayFast.packedGroup 6 0x23c43924035812a199401a850e98d309545694035806a025433280510466174428847858afa28fa0bac0f702ea1e141e84c2f897611125e7c17f036604325bbc51f16ed2b5663483bb18351da636986df1d6e32fa224c5cd0cca15ac0f78d5087030e34505857d14210da619b8c2e862300b401a80210cca02542e785090466298436e88e885472f3c6648cce806b0254793879f0cca1ba415d809f08921c9438e86d90a1211c416782d115aa0e0400c83530d760d9401a83dd00120b84418864306b60c441b481eb0ed2454c1514cbfa0ee354c0174ab59062209c35e4449813e025479386650dd2173c284822d05a22eb455a8d650e4a1b6c36889cf197e102456a80190d76002426a837d029611226b2c09f15dd2ad633286e9156933268738cc8997f3aa42374ab58dba1c9226fc57d1445121e5d88bb70a9a2efa16ac6650dd22b520e4c6bf197e1ae204ac8bb0cca1ba42438e25012a137c16a88f1154e072226fd1ad1ac9025604a82bb235a19946b243358e160cd204ac09509bd04768258d490239137e54c89bd072a2ad204ac4870cca389404f809504360b446b684de9ae31c2c65d86e489bf1af426f84af0c36395c1294bab972a2eaa6b6c69109be1afa6b2cdf90d7d32f66a48a609937326c2be8cbc9abb19946a882b6962715f44eb49d993b22c4c1c98a0c93af39bc4eb8b108c8f43bc3234b7d86fa041c3724b0b818a0f7a535cb0b053a2df208ec11d06a9121e5358df9090d35563868eb897db2fb42cd4d51855e15aa69ec11d005d121e53586650dd234f41fc84872356031c95487249a930cec19e802e9847105c6114d3d94d619943748ad5235a1aea65dc341197532c60348afe95ab32ac3924ab7a2ae2b52535ca6b05a232c45208bad1a7a2ada658ca6b05a219943748cb099e740c48068727205d32fe25984de99770d0c0174cb38962137a658c7250d7232ae8628018985312fc34f4a6b813e27d477d8a6a93b30e444ec4c2382622db2609c3970e492eae61483c3175530362c78da694d7199453582d90f3e1ba4603c4530e4929ae33286e9180e03345354c07812a27d49388ee896db308c1ab833b005d295e52b8b6c93eb19944fa4a6b87be286600c87249193232450c8a6b071e335a602c70d09ee0d0c3724be59cfa0e445f24c03872a0e444e9418f834207140c74bfb97ca39f41c88e7d17ca2fe61c78a2a947f28fc64d4bf782960dda5f8c12306b12fbe371837897cb31f45f1cc6d0a9a31ca5efc6f7181d2f7664e8577196528fe51f838f16952e561df83bd17292f3e658858d19792f362bb8c52959f2b3c142828104de3cd207fc0ff02021b925c8c1d11dd127961a18a91020e416c1bd48c993ca2e0a19ac379066a0f7a43ec8c910fa0e344504a5794ae3c5c65e4b6d96da27741ca8b16811307ac04449f58dd227d257fc06701920f7c1bb45438b4a053c2a14ad78de236ca4e7c9cf15ad131e2638cda95af2e4457f49e995ae32724e7c9e9139d2eb63748ba58cc627d25b4c39114e11cd639a8c9896cb1244444846120e52d162bb8d1096733c2c6794afb8e121862566cc270e2a0e44789464b853211343254a6394c62df255fc6d7214523ae1fb8446916f18cc3178a28913b15dc4fc47af8e16186239ac39116911c6657c908289cf139c2728c9e8d5f19dc55f8c2689b332641c58bdc89a30a643d7440da11e3f7204dc09b11390d3e8698d9c823f031c2d8409b916e232204bc4d909a2033a03bc077012e026c08f8de3081a025c03b811f0136378c1a78b650722074c65a434f9aba01dc04d8097069e35fa206c339067e3a3c5b2409b80ee025c04d85751b91026e04d833f0672103403b8097223639fa04dc6af00ee025c2ba88eb17e21c6435780770e6a025c2ba88eb17e229cc6238d512212372c2068da10136373c2a5870b1dea371c3148d4891d7103403b809711d60e1c73f48eb9aba1cd2357c40d00ee025c357840d00ee025c2ba8735195635741c88e7e8e6b01dc04b8d728d5f0cfc19c8ba515f5103603b811f012e448a03bc11f00ee0ce419f8b45081a3a345b4440d80ee1b8c20686af0a8a22f2357c8eb0d5e10345a28077067e43cc1058387180e1cd437791090bce18bc60148eb8d5e10345a2807706722ce45b746af823e2d1403b86e3081a23ac1a38345159a37a2206c40d168a01dc19f8bad070e1abc5ea4bad968a01dc19c90fe975315d45fa4b4583a62d1403b833f06722d8e2ba89f8968b047c03b840d0dc60d1c1a285751bd2239c566c12f005e104c88c407783a62d145668077072231ca5a7c7090dca2aa62ea8aa8968b047c03b8d1e9677175c126861c959b01dc5668b289673429c5ab8b510b2e3a8c5b5910916752b46896802e959b3574530807721fd2b2e2098478950b0164212802d046d148e3ff852280ef15d403b4a498e12391a38bc13706ed01de5d480770e322d145308b27070e2ed203bcba9168a298408f914f16721c5c03b85450a9604941c3850b17c61b5482a4077950a0f4c5398c4701361c2c03b8acd1ba2082c2e286251e32411c2f140778dde0e4c52485e7041601dc75a8aca949318943178a4920ea374a542cee50dde2a1410583870bce18bc5fb9109178d1c5e5a28bad023e29845a28ba9229e2ce45688ddd1b52082c37985e7070e18945fd87171bad) (ReplayFast.packedGroup 6 0xc5406747cf844638923b4c8150bd117ae10f90828b33015c211446381de47d2224c5610a150fa617e83e8874b087c2254369928615ec5fa434f8d3e1ada163c599184d021e066869a806b199401a80870393089c5f64087806a19940e48087013e088c874408783aa021a0cdc14d0a7e30bc29e417f829a0df206fccbb1aa9021e0e48665010e1064887408795ae074c4498665006a021c28885cf0dc21b7c56b8f2908920adc0e481d308c600bc08b817f033604340a2814701be0a8e57a8d3a81bf169c2b383dd074a15a406f8ff51f8a402c1cf8bfb1839066e33285110b9e066c2494087810e17ac37086df0392105456b8665006a3ca422482b703a6118c46e811702fe0a8c0868145028e159c1b442a38da61b8408182c70b960f7415187cd19362adc5ca834f0f9e1da456a8c290ace402a3b4c5cb104e30a43b4434f90fa0d3c82f47cf9fe23e347ed834d14d51f365b1856882ff045c36986e10dbe15142a38147228205fc0864647828a0df2163c8f306f506860a5811fa0a61b8c4dd4087806a072423186651e52105401781170b36080456b81d3023e068404382c70ace151c1b48cbb028a29040b3828906f90da62d383dd0c8e0da41d2cad519362e5480542c7838a00bc08b84f7028e29040869141197605941d282c705450e965c884410d223c22163c369156e326c5ca82c705ea096c14a42c787d21f3c3a082c686d320142be8568823f00d40e484630cca3ca420a802f0b36112408f856713a207440cd849109a63ba208fc0350392118c3328f29082a00bc0858109020605a456b844903a61ba408f8a1911e626ea1a7c67f209a0e0c607411f8392105456b81d3089a2cdc239908520e60bd425c8f091386047c151cbdd16020d3a08fc89d156e0a8c5ca83e90f9e1f343dd903f06d2047c1d2829d1d5d227644e880494831b5436b810c93a3045c5208b3703420a34081816688c7199420e89d08893072456b81d30cca17342cd844908c6224c5c84ad783921ba488341c983aa07220e7c5cb178d07263328035180e072460681cf0b96429c56b8bc78e16093c0ce4ad79bd215ce5e3856881bf2b5c2b940a581be0292449ccb11125073e374866513ea073c392807d199d072618e81c8981b173c20b8510978f44541c58bc694330f7450c4a499492320c2c18c8e86630a7419845698ad23b42580c38b07222c02603c1d515dd2fee1c883bd160905d67db8f851fb21bf47e78fe3035205d25d6c665083e2742597c6e10da60dea581c24b03fd28160a483de93cb184437249798cca173450289788fa3199471285cb049e047411487d08393075c0e4411d8e16187201ac665023a00d41168bec8dfb3f645818fe6806b30dc01a46b584aa0dda0fec5d10436166a01ac11d03a600d433289cf03fa3c9c71285cb0e1608bc10d8e0f0dfa10545978bad13ca1ad416d49e5a24e303430c46b58cca3894117821b0e16383c7938415165e2eb437486b5188227945538472965f1c7c19f8a91005e042c08081a08dfb07f40e989cf0e16383c08e86651c4a08bc793842307ee395c3488b9083fb047401a866503fa0b6c16f81ef117627d437e4ad787222d520fec1d3139e047401a86650dd222ec65881fd03aa086c05c8c0717f6273c5288ad7165e159c6094c0d8d1a0ae235ac4910d6a442c00c4b2f93861b8c6344ad7896e2e4256ad121181a370a442cad519ad21f66c8867f1b2d21ee237801883fb199416e859b03fa173459746fd85720b6a1e4c70d222d0c8e37e8ad6823b074c33283c906463c9c71285cb082e107c43d813106aa047436b8e0e90f7273c119870b214e1012191c3c903a635d409883592166308c12b8065064621f45678885071621ea6bac3c9186f30dc20c911908321b7c70c4c3783aa074c6ba8a57186e15fc51a4d7593aa075452b49d59aea0e541c8857f13a935d62bf8d848f0b08c408e43c987921e12601cc03161a0e4c503478583a600d43c28d9f0cca135c2488495082a35d49548afc9b3f074c6d28a3f1b42367a6d2c9d71806160c6c24da18b0628d651a8b3c9b3f160c6444d859e222c3a3c2c1d314ae36143c24d9d949e2d826c4c1ed15a5283e5078b149b0b074c589cb1314ad360e19b8a929aef31b42a48c6e949315dc87a430d89de2922047c365011e0c326bac0ab1d51308e33281311aea35cc6114d7588f21b7c6b984790a1213cc8254c23883e04746114d73882e13c423c4979889225e26a9cd53200d35b60e183b08ed317443b44b37902211c423984d3166d35966b28fed1eda0b047e94d659aca0af41618f689acb3d9415f8fce87470ef41d14b038e4e3f8a44ac89516050c8e06183229aa74054393901895f72bec71a4ccf8392317c35c4cc998be07221a9cb0b064502ae0638322811f43ec05582bf06a500fe01f808e911b00a44464c4187f200ba4bcc6650b9a354400f802d12f10f2633286e907921c925e6c43b081100d60e9803486d32f346204095a552006201ac095006a0da465fc13108f22f7e371835486d322ec1b44a018dbe14221b4c035012a19941b485090dbe44621b4c035012a049423c86e300a2273c6588035012a11e427486d5207a07b40ad837c86231ba41b486e91aaa44fa01ac8bb0069047e39690ab17bd0316062811e806b0c4404a86650dd200d45008051023a)))) (q (q (ReplayFast.packedGroup 6 0x68c17386a701ba126c342864107de10cc8c887f5099e16cc47a8f43034e06947a68f4106de033c0ee8e4287df38cc71883ef07e242745718f4e98a3004417386a701ba126c03192410f861a0c75a47ad850217ec35380dd09361eb4219919118a11eb635380dd09361eb4628c7f51d6d1eb61f88f4f002e001c35382e701ba1eb418382bb0bf6126c8e691d70e7e01bc12186391e5a3d1c2ee804d18a23d1415e8f49188e190442487390fe23ada628c289032d1eb62fd82e70d4e037424d87a90f4a1eb48c887390d062a2c21b88490d12113c26783ef07ea163c32084751ea642747ac48579e960b9c353849b04ba03747ad8eb91d821eac18382bb061631447a681b510ad3b063f187511516001c03748579b4a3d1c1f281ed0bf6196431c85dd10ae0f7c7a789e7181d3ae603682969d6f113c75ac57f099d3abe05c82611e893aae35186a51eaa0a7c7a54e41893e036c13f86a7103e202a12cce4104b122165d588849847171461148c38ede230c6264e419c820a5a754c5370dc93a9e65d89ba9d43053c74bc70d0a7911f674b8f9508fa3d5274bc47f08ee3d4a3dfc0db0f7e304a662c5b500423312748c5190281284e010844493bf284c4ef4e8fa2261d2491a413580ae04d2609c47718253a3650e854d14453a0e02681c69cff0fe42134c4398863f341428f2e988709e413d8f36875f0ed40dd83ae84cb1b8432788f684bf15f42c0890282db097c132816d1cfe097c132816d1e6122e61df88b897c32f8462183bb1939099612f827704fa099479a4e7f84d63cba6a0c5850b0e350273ec4ef1d4139e634d8e569cd71b5c3708616955b093c14a416d84e20a0c13e8fca82d705ac0b68aac915b19944564e378dae39aa3b3cf450bbe3d3a152c767054a313a46ec66b11b9371633585109b7f106471b88ee92af32442c08956989344446154c3fa0c6263a4a6c5810afa26224a5c94d0af615dc4a5494d929a161461f494f929e31242c0894c929f15ec2ba894e9953268c2c08dc4935344342c0857b1951086e2e8821b11dd26764ce89a90af636fa60bc621078e115a491c9230b0624924eec57d13b91d7e60b875e9b0f16046c34e73962215dc58a4e71a08e39e2737c383177d3996591839118d9391e45a8074891312249734e3583a6250a709cd171d0633ba3cac6e90dd61e52707c5771a2537e60db853c9843373c35b498581ba261252dd15d14b51aae33a86ab184137d607f802e8f97007c3e54deb8cda08b47124ddd8446375e336859a9ba7106426040df81be00ba6e7c4bf15bd35b625f84b710b106f60de8d6c84bf373c12f8f329b9f373c13482631fa9373e7e682751fd11cb627785238e1a052c29f40a58df2148c3964047808e02926e5c2cd0649372604a83f90031238627788e09b8f2f6c2a9805709810e861e1833307411f3e33687ce9b8712fc34d4db38d1a21626d3c35f05de091a43bc247231621da5f7c6d517dd1df62ff82ef0ef936962548e729b43093c14847e58d361f9434e4d9f96622ef41c38d369b1300dc6c44d978506202a6c8c1fb055d316e25b8c5a87fb0ff42124d8984ea01ba6c1c10702a1236625688d89aeb00746ba498585ce43ac4c24d75805610923bfcf4d1e823d0c7a3877f1e9134ee0fa825287ff12d41ff80fa99af08d40cb8ccf866e01541aa4cc581e20a2c0e34c9b8bfa32bc3cb86c70c7131a600880170ee930de33289b88c0f18a43034c2989561a2a611c6250c0d2bce6118b9b07222bca611c38b070e2c3a60acb9519762b4a609c4990995303e02c823a980f09441194bfb8d2218625fac2271e56420a5f9c2270cca2fcc2cd4bdd9a9200bc08c8354972b175421f861c966f0cdc6c48c6896031b8c36b853c95ff1bb46c14af582ca0a5a56bc12b06b11aae23b86aa952f390414a4a6b8cf239e44e2cc151d9d25e62888d51090225e2242c6290909236e81e84c091af0d6409589428d1f1a3c2b648d38e622192357c6af077229aa466c227104922b618e903b0d7e1ae42cd84b3138922a674a8a971cf1228602c8c4091330b8c732444f81ba113a44bc05d226d224e23b8410906f0d8c41b4881894e200a437c49b0a32200a18cc0eb00ca070c18c47c789420fd42184705835a1f1a04dc09b0e0a01a4033889707220e1c4408393119e01a4033886f06ee233c034806503a60fac14a886b8b0221aa437c38703a621ba440c8a111022bfa04dc705119e384c04d81d32195026e03480670136224c440c33f06f91c1644c8705118a0e4444b47058e0a225c44c88d707260e1c46788810aea22b2440c70b11520ee4034806511a2220476b8295063a234a382c8cf11321c142a588cc915301a403383769133384c46a4705919e1c1444c88a9214e432a454c8990e1a22a44678387214e21be2c0886e9153233c853858110d9226638288cf113215f446d48999152233c2be88989153233c386838711512ade37086d306f91da6427840b0ed129fe33483170d7129ae17a83ec88df11bc3338eab111129a60fd8cc49433184c12a49d1a16608e24ccc6f714d11d7624d875c930b0b9c53f43d1834e0f42060c3630181212e04f884a928726644c249198cde3a5a477c66b11dd07f633681fc91e71c1c608477785e61dda44ec5191231203e164880e90fb0b9466087ab18a1201602581f0862b) (q (ReplayFast.packedGroup 6 0x3d2c7ad82811ea20fc42a88f5508c63d743528efa85373d6c00f8255009a012c7a2876704f6424c512428180ca039c0da80cf095e3d5425e8f5d0d4612ec7ac849705363d2c35e828101ba3bb438985b7099e1fd439f863f107217742fc85f50ece0fdc0268427088e2f6c68e429b80ca039c0da80cf097a12bc1f5828b1c8a1adc729424587d638cc7188e27036a03a4032825d051a3d147ad81e705360914572829f0f2e12f47aa86c71eba19f63518838879706ac17283e702ca3cb406c809104fe3d1c8b280ad0f560f3c1e5830306160e6c15d86a120923d240419167092e19f47ae86130d391f1617081a3036e06d40d881b31eb23d347a18f4107ce0e7c1b080f507961f1466a860e8fdf12f4073806522563d3406783c105de068c0db81b11e823d641b380f50c1e1de405687ab220a39747a281ef0fde3d2c13383e7048e0f2c2fc839b0d3a0abc35082bb06091fbe14682c90396427a307c60f1dd90a6e2ff85fd1ea20a6c7ae479984ce03747aa80b101a20194123835f06c63d347a0912b0fde12bc7ae8ee51ea11d2e32d86850c862a947a945f38356017c1b3800f233a470c8eb80130491003e006800f1c291206124888f189911b63538eac860f3d04108c36f1e9907a60f480e71e5907a60f482010c263d447ad85f901a2031c01b827d00de220c3a4874b0ea23d4c3cc80ed0be61eac7a582e1057a2a3410883070c821d9c35483f91eaa12042364a818a26147c54043ef835a3d040ac83ef1e593ace7198e310052042475986e51aaa1c2412d4eb381e600ac014851300d2182c12d835b027e1dec87188271ea23acc4048c5f0c9a1f1c7a943c59b5a44cc1e2835b06de05047a043c58b2a0f147a88f2b8bf210da78cc1c30b613c5e0488f469e23190415c4cff8bfa3d6a4cac79320f60d8c0a04015802a005c09d888f04851d763f087e320f6441409d80130485103e032840e8c4f145467f454f9eb2052c55c81d103be056c7ab85b70a2a26543ae86270b0a153a785c2851eb522d61428433116a202a419c067029620cc7aa814908c63d742558694906702cc05e849b0932127424f8f511ea63d647ae83ff1b9e20cc7a54a958f162a52784c0691c6638c46c4806f1e8a00c40f68039005e1e2c7a74c51886629f62ff8f5a87df018c7a580dd04ea00dc03787491b5a444c1f78f4705c6079c76082411eba0d6c25f84b91eb23d4c5b887c7035a06a42898f4114fa3d0a1f7cf4b01ba09d401b806f0ea61a0c3a887ab0e9236b41f785f918a23d74724c4bf09723d647a987c70a3e14547a08cff82b63d5a628cf4b04ea037417388570d4e2f2c18382bd1e910fbe24b80dd25123d4c25c8f5d0d4e0fbc2674c13806e220a540c1511e81224e0738a808ec3202486445f583da0a2412a431984e617d43f090e320f61d4c09f8141000602bc0d581ad00de3d347ac8f2d06323d6c31bc5511ea917d62fa8f470c6e3cb406c8d890e9244cc09f8141002a02f421846378c6e15047ad463780d23d5431b84a70d2b217c7ac463790063d3c3e3904f1ea517d6171836303ce397472487930f2e41ec871813f002a10c22c8c0db00dd1546776854181ce01942a88f4f07e2164431b8f4b00963d142a08f5d0d4609ec77d45418ece3d147a783f1085a151424d8dcf1eb2145421887dd0bea224c2088f5308ea12e461d83c10a1a150467f455181ce019424d8063009a18dc00883f51ea63c243b084b9182610bc06781a3036e06d47ac8f4d0b6e38247a58c510ef61c4c34a85509827126c6094f09809a126c7ae85fb1e12304e60984369e131eb47a586a30bf618dc00a87e10fc641ec32c883904de09ec0ac8f471e8a3d0472f85191d730d6c09f46379d723d743d685fb15161a8c7a587e30cb220e4389825d04de09ec31b8f471e8a177472f81ed13a13ae624d87610862304e28c8c5a8ec3039c032849b0fc2464483d87f5182631447a5876110dd314607380651b9e2b9406783c11eb23d340d88f4101ea0d843824c138fc2189c25f8f590a2a16dc389855090df037435484ce8b231eb47ae86a901ba164425f84b91eb23d4c28a8c1320c21f1a2c8c6a901ce019406e849b0b2246443fa84cf0ec316dc75c459190de316a1f7c4a90ec24a2421b8c511ea616441f78f589df717ec3b38a8b217a18e26efc28b1bbe071a3f4c28500e91dae1fa876b0fd246445454ef58bde3d0a777c06124821dd4039801708bd38a60418e289ddb05947ab4ee59eb61a947748601095205947ab87130c7a208c6d691131dc93ba61358f5a9dcb10cc00b8cac9da31eb47ad4ec181ba0bc41348da491b3120446c4eb9819e3ade0db8f589d6b199c35c4e43a10a3d4a62dc1591e811ea635285fd04d60b8c0f2800f002e00140f58f4905660ae415d83ab060e3d0c3d49191239a2a2c0378f511e5a316c7ac84ab0352219a62dc06b0976070c8fd47e78fce12a424f84ab1ea23d547ac806b10bd219e17180610eea33048dc81e503d6196c15d8f490d0a219c157864107524472419c5f9036e12ec03586131e8e3d6c171826b10be033c7aa80e71e5a2b8c4198f5295c7021424c9200906712ec0db806b019e039c79686131e8e0f1c29980c181823d023f8d2c91e81113e7198e310e490fbe24d83ef10661ce48c887f10866113c1f8847518b63d3a1f7c4b700d2) (ReplayFast.packedGroup 6 0x3d247ad808305da1a8c3a58cc0849319f406d81e5015a0bc41248083010a3d247a981ef096a3d142078f2d04c63a3c121424985e2017c24f80db03ca46748eb8363049119f601281ad03563d647a684bb15c9195e24f84a91eaa0a7c7a845ef84ba02b47ad85ef149518f61758f488bdf12f414d8f508a83036c0384515893e0bcc8ce44598ce610b430d43678f2e444c87187490866001c03a41fb8516186a0dfcf5b05363d120d9c083057a46e20d8c0ad05ce103c7a541a38a26110a06dc0db0c6d04e61368742815b02b431b40c985ea0a42056cf5b015a3d1c13881b3036206d47a08f431e9a0d9c064813920f6001428a40f983f60ae207ac65108e502b62f79133015a3d340d982450191036606c8636815b17bc89980f9015a068c0df81bb0c7a3d0407a8f510a8204ec7ae8459155d18f60d181bf0376070c7a080f51c763d622f7c7490bde18de08f8f2c8bdf3d6c056863d0bde3d2c14385f59e8a00dc03a45ef81b2365a07cc0ad023e3cb42f782871e963d6c06c80f90e92365a2f7c11f1e5a18f47a2803700ea1d2407cc35b226603260d981b11dea3d02056c1b3023e3d0479681b51e9a06dc7ac81b11e8618f4064825504a618dc2fc835b1eba17bc25582f30ef203e4056865b01b217d2064c1b51e9a06c47a1863d019a03240fb81f51e920edc1cf81cd172227fc2c088fa8c7f00dc7a2463d823e3d6c1428f2c8c6f28647a8825302923d0431b851f1d6d18de12981491e820d6c12a85f9034605043bd907b21c61d3c08f8f2d00ea001c21a460f8caa1f822fac7771e95164e28f84368a8306d408f85408aa31d2489988448a833cb47a682f3036206dc7a18f590956150401b8f45050e03e406c8f4a8a8306c407a825d108a41ec28ac74f00e903e607c808103460d848b444f985e209c424b84bb095e12d43448f591eaa3d4c06d8ae30b26133a240c5fb1c8e10da22cc1f51e9207b47a2802508b2184c0f487611ea11166289802d01f63d4428f8519079f3d647ab84bf171503ee25e80fa879702fc05880f125de0a7c25984ad1ea23d747a985fb07ea047c45a8f2c87830b841768f4b1eba03c425992ee863303b41e0429b893600dc2c887530d06036c14d8f5d0d46319214dc0370b221d246d68e4882ef05dc2c38458851b01a41b686e50f16041c81e84f8850312f434c427b85163b447a5424586c23d0208fc24504f60a2c7a582891e8a047c7a882811e9a05947ab81591e820d8428c831884f709ec12282811e9a0a340ac8f4106c227aa146cf5b02ca3d5c08f8f510a823d5486a8f4f048a0a047a6806506b6316c0d585191d221dec87188810d29047e08f827b84ba3d6c073827b02263d1208fc159023e3d6425d806501ce2b7208fc24505023d347a081ab051a3d741798727023e0a2c14d8f4b0f660d841f387c1079d047e7a0828d048a0a047a68f5d0e4e162408f428d848a0a343bc86570536224c50c429b848a0a047a68f5b05163d2c1b083e707960e647ab411f82ca3d5c28b8165048a0a044498253023e2912146c24505023d340738065097a033c0d880f506c2183a122ceed051a0a6c12e8f471eb6039c03282451e9e12047aa84b30a2a3d441f8912b1e9a217c1e08f591e82129c1b3877c89030a3414d825d1e8e3d6c07380650a823d4425e87ef1e920ba40f580cf078206dc0da81b11e823d647a68f430efe145c1b384810c8248b228acc5b1e8e0a343f78f49097a0a6c12e85511e961e8c7a181b1081d09162a2828d1e8e3d6c0ac8f4106c61c4c28a8f550a823d4425e87ef07ee3d2441380cb0aa211447a58bbf048a2fda28acf5b0e263d1c0ac8f4106c6151438d85151ea217fc28c8d2f177e341471b8ad28a2b0a3425981591e820a6c12e8f470fde41644878f490bf2144c2a88dfb132a3d2c0d1829e851b3d6c28a81651eae1c4c7a381591e820d8c14d804d1eba17f412e828d1e8a079c65787970d8e227431e863b1ea21a8435185dd07ee3d5421385b517b61672146c1651eae3d6c7a38f5d0bfa0bc414d825d051a3d2c35286368a2b3d6c7a38f5d0bfa0bc414d825d0bea05947ab8515051a3d2c31bc7130c7a208c88987391b4e090c3cc8f4d0f5219043f345f59eb63d1c2fe829b04ba1a947a5828d1e8a1d9c65787970d8e3bb4389863a85373d1c14d8f5d0bea3d2c7ad85fd05e205940ac8f571e8209bc3898363048e1e5c363863721aa19f47aa46378bfa18ec05c87668beb3d6c2fe82f104d61a940b28f5702b23d043898363048e1e5c363863c8a2b3d143b38c9a85373d1c14d8f4b0a2a3d4425e87ef1e92154607380650f8a033a28acf5b04d605947ab82e30a8217fc7aa90d51e9e05647a0851906c621da14dc1651e8e0a6c28a83eb06fd145614d835b1eae01947ad8dcf1eb2039c195909f0d660aec7aa85511ea212f43f78ae5081e0f047a48f4d03623d040f58f430a2e230a14dcf5700ca3d6c6e78f5901ce05647a0851705360cac84f86b305763d542a88f51097a1fbc572840f1e923d340d881eb06ce230c7a1429b9eae3d6c38d83eb1e9a0d7c137871313ed0a06073829b038e06d4073806504ba0a2c7a58f5b0502033c7a88515096618da28ac0651eba15442fd86a51eaa217c0b284ad1eb23d5c7a987130a2a1f1c85e863c853706d4032804b009a3d3c14d825d0516))) (q (ReplayFast.packedGroup 6 0x3d24625835b05d10d7e0d88f4700c2040c7a18081000e069c1db8cc1220a00ac4108f510c020d7c1e68e5d1dd209b47a28f4b01723cb21dbc105020612ac25484a51eb23d447a9908907fd0ec67ae81b11e8e0184081802b0bf20ec436987090e160ba41db849f09523d542da8f50876f19042fc8f5d1e86069c1dc8081000e00ac00e80230052330432d868b0e4e3d641db84b71ada11a43318cb9055d0ede05685b085d3040c7a183b903623d1c082800700520dd47a4835f05d10ec62fc8f5d02063d0c0d383b903623d1c0308107020a001c015801d005238cc71886e50ba6172c1ba8f49076e07ac1cf83b10ede0a9c15d86431ea60f44714825d046e3d1483982071eb21c9c62c43d1820a040c01584ab093e12a47ac8f551ea242242da43b18102001c8a19069095212947218f5086eb0ec415c42e9834e0ee4030808105320e7c62583b717261e4c8eb9203233a1a041e841b1828a06c213dc4a904ba09ec7969125047717ec7ad41b1820e04140148e331c62096c0d88f5103f7183430a86e4836338c47198107020a00a412d82ef1eba17e412981031e86001c21681b1023e3cb4174823b03523d6425b84b11ea63d540fd885685d312a4079802901b63d5425684b11ea63d647ad83f50ae210cc3b587dd1e9243e47428c4f059b117c1cd8f10847738c471982ef023e3cb47ae84a904ba17e40409124836338c47198107020a00a412d82ef1eba094c01180ad019e06c4796827b01d63d520d8c023015a033c0688e311c66041c082802904b60bbc7ae84a904a609742fc81031e8602040039125004602b406781a91eb22ae456f8856800f00a47198e3105d208ec7ae82cd04b6001c7a08105020e0bba003c00704763d7401482e9059a096c34981b11ea202ec0798375078302b471e813b1eb2144c28c85af0b763d5a1bac0ad000e08ec7ae802905d20b3412d86930bf206c47a880bf0ef6438c2c984371bb23d62175cf5501e203ac7a58d971e590b3611d8f5d03623d4400382e9017e03cc0568e331c620d6c1a182cd0bf2182c34982ef1aaa041c7a085b11eb21c143bd90e30b250b361ad823b1eba0ba405d80b101e600a412a825d059a3d2c1728f4d06de3d0431b910320f61d3c40542cd815a2e3c1458f451e5a3d6c2f783cb1ea908ee0d88f51000e0ba405f80b1005219cc17982ed05ce3d347a48f4b04763d4c1fa81fb059a09541458f2d1eb617ec45a42cd90b2093c32e86631b960f4c15741fb9ea2096c1298e5f0bf209740fd8f4518263cb211dc2e71e960bb47a482f31e9a19cc0d88f51000e0ba401480ad0476096c1298e5f04ba07ec7a28f2d1eb636e41e583e1113e29047aa831b05361f6a11dc00705da3d2432982e71e960bcc7a6867303620ba405880291c6638c41ad834306de0dc43728f4102163d0c30b8255171e09741458f451e5a00dc3c441b1800e0ba47198e3103623d4c11d8f5d05e60b347a6423b805600a455786130c9a0d0c11d42cd804606c47a984b505ce2b947a541b1800e0ba405d80b101e600a422682cd06b60d0c1758f4d06de06c47a083751eba0bb41738f491e960abc56c86631e8a216412a811f04ba3cb401b878d22050dd67a0802b0c2603ec27b8eb302190bae1a1800705d200ac7198e3105e60bac7ae8f490c26193c11dcd5501f506c61cd82cd06b60ba405d80f306de3d0411d8f2d22061dcc87c81b1097a12ec7ae8f5905da313c7a483ab1e8506c6174802b03623d74309844484770b34174836f068600ac056823b1eaa0f042578f490756043427b8442847702ec16682e906de3d041ad80f3220641ec3a789e7089a00ac11d8f5d0c26209a11dc007003a00a433982ed11c63d241568541047618fa166c44d000e0ba4015801d004600a40568e331c62096c1298aaf0ba6216430a825d1eba238c23486610cc63d6c17382af1e962f24755829f1cbe0a2c3728f551e8a3cb481e80370f7e10a47a742a59eb2313c7a9400785d2001c7ae82ed1e920b9c7a58c47059a113a0a1c63d0285001e17480f30052001c25e84bf09723d447ac8f53054a096c1ad83751e82147c382863da0fa1f1a1bac02905d20a9412d8e331c62040c083837506de3d34534863c854b001c25e8f5109723d4c1fa84bf1eb20ba405f80f3005600740118e331c6217e421987dd21f20a941cd8bc9189e0bbc0858f42854b001c2fc84b91ea612fc7ac84bd1ea20ba40798029015a0ae47a482eb1e9a0f8c619835b03d321747a0400785d202fc058802b003a008c01480ad1c6638c406782a505723d2417082eb1e963d342078f2d0d2a17e4305861303d23d6c7a88f451cbe0d6c6b8836f116a0a140858f41000e1e247a146958d320c7c12a42a580460ba4015801d1c6638c45e482a50d3e0bbe30589e4854b00ac1cd82e901e602b4083810b09ee3d042398f431ea61a7c2fc86131ea20a942d88f5885d33d1c1778f4d05c63d2c174802315c90ba67a382e31e960bbc7a6882905e23d7425c8f53097a3d441fa84bf1eb20ba47a482ef1e9a02fc079839b07563d0c6278781232231421e0c3c105d23d1a344c4b90c9a11ca27cc5fd05e209c412187970d061b2c27c467d8c863d22124c5d70ce600b401480ad1c6638c41248f4102a23114220870903f22bea124c49f01b6175c2fc867300be19f41248f4703ea) (q (ReplayFast.packedGroup 6 0x12a40d8c0611e8202040d280f3000e45a209dcf4d020a3d4401180ad027604fe24b849b076d04ee030810502d2041c1748f41034a020402f800701e602dc83d80892205041e5208e6b0c2e1b7c0864105820a041c0448f4c820f01847a0805f027638c47198107027e3d1c0bb8f43034a001c04081b11982196c83490f91eb6184c7ae86150c1a17e4082835b01e600ac00e8023005202b475583e307363aec0be868500e6190484285b1054906c601180ad01a2036c06781a3895e3d520bbc109021607ea0b9c06106c63d0209fc0611e820d8c082413b8c6e04ec082835b005209741298f4704e23d6a09dc13b0166202a09dc02b092e03cc05e80611e821d2489981a3027504e61d58f48820f04141ad80611e8200a412d83631e8d041608284bb1eb201847a08497035a12bc7aa80db01e6001c25a8f53010a45a2082c11f1e5a041c0828f4a820f00ac221810720f61d3c06c8d971eb5041e0308f4101e6144c09f4105804602b491c408980c20912039c4bb096a3d642b88f5280c3040c7a1802b00e604147a8806103521f547ac4061804602b403980cf157201847ae83191e961a9c24f817701a202247a681b11e8e040c7a1808110ce04147a8807300561fb2082c0611eba05dc01180ad00e6033c0d88f47000e034407dc11f1b4a3cb2030c177004602b403980cf01a202247a681b11e8e01840818f430102041c0828007005638cc718835f0c8204e47a982cd06e60f34372864f04ca3d241ad814d03d60ac43c791d722863a148ce82a702e603ea1b9c073059a1a743508e311c6602b40818105020e02247a6835f02723d4c0bb8023019e03447a1800701e60dcc1f183e107360f9484d8f4b06161e9c87c8c4f1eb214d478c42cd9c6238cc0568103020a041c0448f4d06be04e47a985f90c120b347a841398c9a194409c86e486bf01cc0838105005638cc718869f0bf218247a882cd08e63d4a166c177004602b403980cf01a206c47a380070942047c3a18f2c81f719042e9845f01f60fd47a8417780e606c47a3826b1eb504e61b988f680e706c47a3813d03623d1c16681391e9207ac24b81031e86020400380731ea212ec25e8f591eba06a467f877480e706c47a382cd02723d2424b806102063d0c040800701e60d7c7ae84bf09723d647a981a90ae20fd405b92410f0601cc0bb435f83d6125c0818f43000e32b430087971c52438c0d4835f1eb20fd425b8f52859b06c47a381031e86036c1748f551eba12bc25884ad1ea23d647a986010ae21164686413d9dd23d2c1368eaf1e5904e624b81b11e8e040c7a18007027a06a47ac84bf0976047c7ae8f511e5a180409c413d892e06c47a3806102063d0c04080071c6638c405b8cc124821e0c32d8073027a3d7416684b5095a3d447aa83750c8221247ad4375805600a4159904508e10d7e24b8432859b040c7a18081000e125c0d88f4700c202dc3c1924100e604f47ae919d232203cc0148f53059a0ae41cd8c4f06bd0b367a98f5d092e02040038061248201cc8ce91910c82238c166857106bf3d6425d8f510c020fd421942cd892e00ac00e845f08ba0fcc23a84251e9d04f624b80f3005212f425f84b91ea23d647a98571189e0fd4166408983623d1c03081031e860204082800701e600a41dc81a7027a0ba41d887830112125c25e84bf097249047a88f591ea601cc2b88c4f07ea0e7c1af845e811304f417481031e86069c1dc81b11e8e02040838105000e00a40568e331c6202242fc86091ea23d6c13583ff1e920dd41e886410ca23d647a984a70ae23bba1ffc1a7000e00ac0f5839f1c5237ec250878f1ea6450c2398641054d09ae056826b04e23d2c2078f2c87a30dd432784290dc9022601180ad019e04f417481031e8606c47a38107020a00ac1e683ff01123d4c1e89072811300ac09e83ff05d2040c7a181a703623d1c0828107004602b406783cd07621e0c1dc80f3005202241ba8f49073e15bc0be408980c202b47198e310c8210a4372864f011110a629a85b087ff04f417481031e86020400381a703623d1c030802b020a041c01180ad019e0f34920807307621e0c1dc80f3005238cc7188f5907fe3d4c2b88c4f073e3d241ba864f0c821b9422f83f51ea214dc07d43ff9e8611cc1e8c0610c821944044c0891e910f367198e31079a3d6425384a31ea23d4c07d86891d510f360568e331c620f347a8849b1eaa0f442508f5287a31a7426d84dd18761b9429a85ae879b14cc07d43b1827a0ba40818f43034e06c47a380610102041c0828007005638cc71880b707623d641e6849b09323d447a985330c120ffa1e6c13d02063d0c0d38081000e06c47a3806105d202dc01180ad092e0ede55c80ce876338cc71884a71ea2182441342e9804602b406880db019e12cc7aa413d82063d0c0d88f47004602b47ae813d01a2036c0678f55095e12c42568f511eb23d4c2b8862705d10d7e32083751e910ba65c4860f0b4104f67ae81031e86069c0d88f4700c2020400383b1076e330405b919d220a19548c882e90a260d7c7a886010872005c09e435f8a26040c7a181a7005614cc2958f591eae1c9c2cf88311ea90ba60818f430102001c0d381b11e8e01841db8cc10cb64414015835f1eb20ba430084471ea10ba639383b903623d1c0828103000e00a4614864106ea) (ReplayFast.packedGroup 6 0x3d747a980f503da07d47a28f4904ee1ed207ac4b51ea612ec7ac84bd1eba0364003825b04aa097407880c50c6d03c60d681af060d031602e808505ce125c2368897158600c41fb9076818301b47ac849d01b638cc7188b8f1e8a00dc05984bd096a3d747a98f5b04fa1a8c03787bf0e921d4c7a791330d060fdc26785b71eae111c289852b0a4a14a47a081f9035a096c1ad814080db12ec05985271eae12ec03480ad019e01b47ad40b3815a292a036cf4b050602cc3a785f700da151412c835b07320f9c7a6836f02cd02ce06880b31e8a2e3c6cb8f4a816700dc068806f04ea02c60768f4a815f001c05685130a323d041b78150815709a406c879a812f21bc7ad40919e8206ac3f840898b9a142203acf49160e3d0a030c0c11e59008e7a683e5240d001603380d91e96036c7aa80b30162034405691f5053e16e40118f5d1ea23d643f185fb220a1964313815b1eae0a1438984810c7600c400280370bba090c7a28f4703da0a1c4e88e5e802b03647a580db1eaa02b414f8f51016602c47a080150a3e3d642dc8069050a3d1c2ff836306ce091a00acf4101b23d2c06d8f55015a0a7c7a880b3015e02c40308f590b7212c40348f4704d617fc00a875d086501867a080d91e96036c7aa80ad053e3d4405980610046164c03485ff1e8d01863f090e320f61d4c71e80030fd1008e05680d101b63d5406c8f4b23ea3d7414f80cf1ea212b454583f51ea500460088f5104aa17e405683f10072008c7ae86570866438c3a98f0b00e9008e2fc8069015a3d6c011800f1ea9008e06d849b11690046129836b04aa1c2c2fc8069000e02b47198e311432100c0fd8f5d1eb6047c32b8eab1e5a0a7c01782851eaa00c406d85410ea21d4c32c8683107218e42658f570bba11d40088f4f20ba11f2008c5030841003e07891f4800f02b4011802b020a3d440488f43000e125c25384a109363d647a98f5508d6025c47a4007820a3d440448f470046001c7ae800f1eb2373c7a58011023e3cb453e88988023001c7ae80891e8e003c7ac8023023e373c79682691e95001e07a825d001e3d6401180c51e96041c0308f4101123d1c0088007020a3d4430085f31e9a047c56f83eb01da3cb425b80ab06562e1c1318f530d421f8c7a2865b059219f434240f5801e3d640828f5101123d1c008800701f503160828f5101123d1c0078f590046047c42f8f2d1d823d52044c00f1eb202447a1810b021201847a0800701e6008c01480ad1c6638c4008810701123d7417780f5097e096c067835b238606ac7a68eb3018902260838089001e3d6400881051ea201847a080f30052047c796813b0bf210dc3f090e320f61d4c09f8eb904a504fe12e880a8277047c79681051ea2008c014825504ba215c5c781bf15bd041e0828f5100c23d0428c8f570a26003c7ac85bb0b4d02260078f590046217c7aa4011804602b406880db019e12c47aa400f81223d0c0858109020a3d440308f41005238cc718851f001e3d1c008835b04b6094c177825d1eba022406c8f4b1cbe0a2c7a28f5b1e5a00dc240408981223d0c044801106b6227c7a4808300c23d040d681051ea2147c00380f3153900460078f47011201847a081ad020a3d4428f80911e86042c084800701e600a47198e310e0a1dec87181072386020c04280111e923d4c21c83ab0bf2449c12d865306e21b92083c1051ea20ba40834089820a3d4401180ad1e9a022409d80d101b63d548fa81079eba08ec083413b9e9a04147a880f300c23d0404487050ef6438c0078f47035a147c0488f430212001c01491c3002210e42fc80f504b63d744dd872711bd003e0b981051ea204ec7ae860100c23d040d6851f000e03cc083800f238504ee0308f41035a04147a8851f000e03cc1748a9d01eb00ac04180851e923d4c25c80f4816f22446348438812304fc09d8f5d016e3d1c0308f41034a001c05682e90362103c0488f2c836304ec7ae80611e82069404081051ea2017c0038497097212fc9208f531eb2438c1fa851f086104fe0308f41016e3d1c1b18f4b01b206c40828f51004602b409f413b820a3d4405b8f470c0201847a0813b06c6041a09dc0611e8202dc7a383630489041e0828f5100c23d040798023015a034406d80cf1eaa12c42568f5910ba3d4a05bc1051ea201847a080f3004600a40568107016e034406d80d91eaa3d2c97791f50b72096c2568f5d1eb20d6c7a98f5b0bf6217205bc08100c23d040d2800700be05a4083813b016e41ec079802904b60d6c881413b820a3d440308023005202b424b84a71eb2096c0678343021a13dc062410782d204147a88061004600a40568265020e094c1ad8343021a13dc0d88497094e033c0628f58820f05a40308105020e04ec7aa816904ca01847a081a5020a3d440798023015a12cc7ad80cf05d61d2489983c08277093c12e827b1e9605a409d82650bf201847a081a5010204147a8805f000e126c66092410f56438c7ad86a90b260c2c7ac83e51ced09ee0b4826500c23d040d28081020a3d440038029054a3d5416682531cbe09ec1458f451eba17bc79642cd810201847a081a5000e05a413281051ea20a947aa849b01e60d6c8b442a582d204ec1328081020a3d440308f41000e008c05680f1101a033c7ac849716ed0996082806105d2041a122c1051ea2))))) (q (q (q (ReplayFast.packedGroup 6 0x3cb4006800f1e8206ac00180d106c2018200bc0171e990186881820f1b11005e00b800d00020d6c0078f410356000c068811f1e5a2e5c0384017801e3d040d5811f1e5a0d6c01191671e95004e0f68a94801f000c0768013002e3d442998f590a563d5c08f8f2d1e96003c7a380ab0fea01847aa849d0b6e025a030c0ef0005005e7a5800f1e8e0b8c08f8f2d04d2004c28980610e9236b48898a7d0486005c21a4061823e3cb47a5800f1e8e09a400180d11015003e7a5801300060344061811f1e5a001c7198e31029601847a8852b0a6214dc2998f5703f231547ac825b155e097421f8f5d005e3d6c25580310d4a003c55c40618026052c7a5800301a2047c79680610e9236247a281ed027e094a030cdad0026052c28980611eb2047c03185f904b1018e2538dad086d01860098513000638cc718852f0a6a07e455c825b09363caa009c003023e3cb400380ad02a2004c7a8854f0006031c05681df0b5d008e07680028027056c0018ab9000602c408f8f2d1eae001c05681511066000c06881df04fe202c3a98683012e16dc2d48f58800b152c2a68c8c8007047c796800500463d440318f550006004c25d84bd1eb23d740d68f4102b63d5c2db8e40802702b40118c5d1ea1000e03080231ea201ac00280031e8e0b8c08f8f2d01b201740568013233a02147a984b5019d004e0118f5100d602b406791d7023e3cb402e800501b201840018f4705c6008c7a884b51ea6021483490f904d212ec7ac8b710f4a018c7aa84bd1eba1a9c18583e500ce3d2405680911e9a0f841ef835b07360eac1208f43002601cc0be4091800a000c7a382e301b2047c796805d00463d4425a8f5309763d645b887a500c63d5425e8f5d0d4e36da033c0631eaa01840118f51000a000c7a382e3023e3cb413480d900ba02b404181eb1c522e348ce85f90f42196c8e680671e9e0fdc52888271ea63d7432186a7130a0a9c34383e5077a07047a6406780721642031c0231ea212bc0568c5c80c3018c0308f5480c7018c7ac800500063d1c17180d9023e3cb4134806701223d340118f5100d6127c4048f5c80c302b40118f5100d602cc7ae84a500c102ce0318f59000a000c7a382e301b2047c796826900ce02447a680231ea201ac404406380463d4403580ad00c5019e0118f5100d6001c056883302a214cc7ac8063893a128c7aa8061a2b63d4a011c007015a018c05e80610046144c419815080c7000c7a38a7d000a0b8c08f8f2d04d203643a1402380c2019c03184a100463d4a031c00500063d1c171811f1e5a09a406c8a7d016d008e0118f55015a456a030c00500063d1c08f8060804700140018f4705c6047c796826901b2126c53e8742800701a405680031eaa456c7a9806300463d42031c0031eaa01a40568ae88047000c7aa80691eb60fd400280d9023e3cb405680cf09663d740598a8a800701a400280d905ea047c796805d015a3d6c14186a9019e125c01180f51ea21eb47ae8063097e12e412d8f591ea60d6c078808500063d041b7887d1e99000e28f81430f8e000c0d84023823e3cb47ad80050d520a0c26180d905ea001c05680c11ea2184c25d84b508823d7435e8f591ea628a4127824d02a2008c06240c18bf2047c796800501b21eb47ae84b91ea64a24059d0e30ea6365a002cf4b000a3d6a011c1ad1e81005669d8e5f05b9003e2db881f0b21001608f8f2d015a00142fc813b002a3d1c03480b3171e3d140118f510bf63d7400781728047047c79680c10345005600280ad0bfa17fc7ae91491ea1001600288d1000a01ac03480671c6e419c00280691e8e019c7318f40800b047c7968285020e3d74056800502163d1a002c005020e3d7408f8f2d015a4bbc24b81411ea239ac06d8f55095a12c41e58f531eb20fd454590e30ea6005472f85f4802b047c79683f515161f8490180851c6638c41ad824f01e2449400a836f0046389a06dc11f1e5a001c7198e3101b606bc7a28e5f03da1c2c54a8f4f01f600e40d8d0e30ea616420a0c497000e02b414f84bb096a10f47aa8f591ea60504018907704a209220a0c085023e3cb4056829f1eaa1a8c06d805d1c6638c42c887bf0ea21d4c8e68f4f0cb21a0c31c84cf099617742db847508423d5c28181fb02b63d040d688970a2a0bb47a68f4907d60dac1d483da800b047c79680ad02823d1c0598b8f1e8a00140d78f51053e03047aa41af823e3cb401b88831ea612b40b9c29b1ea905060838f5d015a042e06782f1023e3cb40568497000a1d0c7a8829f097612d47aa8f591ea61a8c57184f9035206bc0f58f431e9a3d241d58ad903ce3d12002c11f1e5a001400a4107823e3cb4056800f1eaa033c06d84bd09723d447a9928921c61d4c085813b110600dc7a28b8f020e3d1a09dc11f1e5a09c413e8f47171e3d12085c0ad001e3d5408f8f2d09723d4c25e8f512512438c3a984bf1eb2036c0838f470c22042c785806e8217047c79680071c6638c40018039006e3d3c7a28e5f03da2a541ad836d03d1041e08f8f2d04e2202a082c1c71512284a07dc49b0f6d018e17a8f5d09723d4c25f8f5907ea02140f2806301b6125c00380ad047e07b40fa8f451e920b8415e83ef036633048ce87010d521e848c88a8d086210cc3228a810a3a146c28f881d1e820e7410840f59e961aa406c84bd096a) (q (ReplayFast.packedGroup 6 0x2ca41c38bb6802b00442ab85b5078e158c2b08545065a10b4021806b01461bcc27585751a4200542cb90990a42345c74d87fc814715d467e406b8aea346a021c0430aea37ba021c3c70b6a1514196842d008613ac2ba80fb02721be42bc85211ac61ff484c8e9b1bc5010e2ba8dae802b15e466e4011848a01ac2ab844305c60f1c25d80cd018e111c06585b50ac615842a286eb1a2a342468980430022342c1528d0f1a26345435e8015144218cc0d340158dc21b5c30c86dd0dc62f1c18e83e104ed004637086d721323c9c81d80350cca107c05186190d7a32ec00882870029010e0218d111a1e19dc751902d1a16426426341a792561b8436b86190d7a408c3218ff905720acc165833f179219a4068801480871b8436b86dd0dc61bac27d84570cc6000c23484c71b2211e47cc83a9075a46ac8048fc31ef2069c02142e382363b9a122c5570ac209c2077c0ef048907a631181e8818b0d0c06242e18df2421a166c6eb1cf90b263788c22815f1c2405742818c260a02160c0e91bbd023e3f5808e857f0a2c72942bd8aae1cb2158c709172909ee387827a854f197c40c42a58cba36ca14fc4ef1b8d0a6e07788f1048903960728488850b1bac186428380ca201213fc34316f909f632e8d5084f71bbc19142798e1a150a13bcc551cbe41d41ac811484eb0fdc200847884e333ec68a858f1a1109be1e3890f092104564fc88068087315c021811483e301540f8426d8daa3982135c12b00cd09a617b867b0d59099617a84c30d61098e33c904084c3138c74f8072848f091c4e442598b96370c30b424783aa091a12acba10e2909262b088bc848f2d742bd892e837706ec0c54245896644aa121c7d11e4d090637587f6847719b41878f148423082c536420f94c628544f08395163507d60fa8e010cfe381a0fac6770cf237f20f5ce051c1a19d47054109867e04240c64105895e03ac032828b198a04146ef870915ca217c039853c816702cc5ee41e98b8a3b24469860283cb1a7422b41d798421afa064c23f0191070633c8e9511a618120dfc1bb07c106ce55f908283630cdc18840898cbe02220d7c20117e1065e8598825024e065a0ccc20b102a1ec436285e2802f005c30c40f183321f7a06cc0f101b106060c08cf4835b210439741ab8806110a0d1c47f0bbe337a0bec029005a33b446e842682e728947268a1c81c30384053414387760f0c63f4141853a357a080c10107a904fe095850b0dc613c42798af906ad04f628888190b9e124a09dc33715fe2b4207ec0fd031104e62b18df6823f28b43198d2882171bb46a480950dc9041e2b48a7482072eac60d40fb95aa37da07aca270c462892078c26f1885036e63e8bbf07062cca06ccc4304da098479940d18cd2088487440c587a63c7c081837a818313bc2788bc6817f1c7452a40bd82920cfc76340bb8cd20c5c35f40b78a1a1b841ab40b5883611e2059cccf104902c619b812706ad02be2ea843f0c2d02b602a804b02cd02ae19b8ad2812f19bc16f40918b0a25a2041c4b715b9004e0098f6f1ece0af47b540759b46163c6de40738daa1b8c1bd40718dd23062037cf3d1e7e1c9c79d406d8cba238c1fe845680cf155c4994063853a0e82030c6d714c1017633182ad0ad5014e86588ce806f30fc2c28d86806300bc81e8aca8047439487840178dc21b4c1bc401380263fbc1608fd480270b0c15f8fd08023397c0f68b8f050e0c9c66b8f2700b242cc119400f958a2b1c7258d36801b014c62040078d2e1a7425c856a8007198442c40018002000c08f8f2d01da3d2c17182e51e8e3d34003800d04ea00447a240078002000c0768f4b05ca3d341708f4905ce3d741718f47017e02ec0078f41000e3d4401b8749078a144c057851f079d001e00082e51e9a0b847a482e71eba0b8c7a380bf0176000c06880c7023e3cb40038e331c62184c2ca836b06e2451c2898f09078a1d22000c00f1e82000c068811f1e5a000405e8ab91e2e004c7a8811f1e5a127424f8f591eba184c03640138006126c55c4011800607b412e82550e16030c08f8f2d000e38cc718836b152a09fc7a780111e95000600180c3023e3cb40038e331c62000400b8f4700460974006836b06e209fc13c8f4b1e8a07b400980111e9d003612e811f1e5a4254006402380062ae401b87530d06008c7a580d11eb61aa461c886e802f000400b805d00621d2202ec13d006d00c68899133001e3d04001811f1e5a001c0eb88370fae01d200bc13d0002003c7a080ad002e00c40d281ad1e863d6401b8749222639dc1ad83df056204e201bc00301a2047c4058f2c806304f400180d1023e3cb402e873b2271005e0078f410006034408f8f2d0106020405a8f491e8629dc445400180060004058400d9e8a09f47ad4001802e047c796800104ea09a40338f4503da3d1a000c00301a2047c796800f1e823d340d580010c3e3d1a000c017001e3d047a681ab023e3cb402e800301a2000439d8749001a3d3c0308031006e3d140f680030186047c796800704b617e40178c4107ee3d4c7a887711eb501860078f411e9a06ac08f8f2d00ba000c0688001226d003608f8f2d0072018a000c0171e9a003c7a08083000200347a480611e8a07bc033855100c5019e08f8f2d04ba09a41298f4680c7000c068811f00de3cb2030cf4d023e) (ReplayFast.packedGroup 6 0x4c03c824d007600bc145807b0c1a1854309804d08820f2c067805f01a6020c75d806517220a2442991e70cde000c894408389ee1c8c36781cd179e020a069c32b022e1c8c0e6808390a61674246405f80ca004c03d80830c2a18340098079049a184c1458441079600ec032807b019e017c0178aa5209211ac04f84f7028e14ec2ad80d71285017e032802f09ee051c1a38ebb030a05cc0de81630a7500ee30a801300f200ec221824d00f6017a042c387177901fe1c38bb880bf01940ac8165007f00bc06784f71bf100ee009824d049e0a2c03c825d0c1a184c026828900ca12bc25a84bb088241dc0be80f302be05942288041007605dc37687230b82115c16f8547188e399c758834d03f100ee0b2815f02b212ec25a84af092e424c01f803a808340f41e1403f82ca11440af8159095e12d424784410976125c06680650a8e16cc0f081d507c20d6465c8887007e3bc427e847d014500fe02f8081007e01047b881710229017e7df8fb91f421c4c081403f807e3e1a020c19301a63f5c1a68920807f3e047c98f8b1f1e017c704403b891e00fc7de840d1ff63e447b98fdd069a00ea01fc03f1eee3db47be8f5f1efe3dd47b186a901ba017c0d282e7010a11dc3e1403f807e3f1c7db81a31f8100fe020803f1f3a068c7c2404180fe3ebc7fe902920563f8407b805f034a035416186c0807f064c01f87590e7a00f40208fde807b064c01f87590fb211fc01e83f3205e10447f141738d9a1b3c08640d78dd6004481e81fa80270a2402690930f3e0fbc00980e9057e0c9c0e38a5d0092096c0b280d682132d541b68b5681af0aec03280d703960c5206bc6150c26013425784b50976110452e815907d607840e9837b00e6042426688870762151c02f80d680270fbc3cf8289009a0194009836f06d6039c0af8165036a0d5c22880cf095e12d425d84410b82424c12d81731f123e9c7ea90011ffe40141a685b70a2e2d420b9c48f2126096c27485471fca405c1398172802b1bac2a38f2080270fbc03280e702ca004c2208add0341004e144804d21260594228825b02be0fbc0ac8073099a18541bd833f0d9e0f04309860d07da1e7c1e384430b6a12ec00980152092198c42c4013891e0b5c0098469041e23241af8cf30a8e0754488857b02f5035e06b902887df224c12943cb8012025212dc25b116e3944692425b9a6e39443188a2a8223177c088400180023e5c0d18f9083f33594538417d80120062026c3f7009a01941e5817d03f209440a2802e83f30a2402683f7079605f41ed81f9088605540ae80cd1b06142a0fcc2c1079605f4026828900ca11040fc417d809a0a2403288eb02aa052c12d806702f90f2e026828900ca0f2c1f788eb04b605f40af806687df0f2c160804d0f2a0fdc144806507b607e406384b5038e093401782e3207a0fbc0fd810d23c200621f7d03d05c6004428541f987ee0f6c30a86130f2a110c277855707de046c1fa81f9005d0fd60048dc887df24cc1edc42708460f563358e248797019402680e7038e092c3ca83f7049e319c1a188eb1d4e0a2c3ce808b01be170c27b8ab5185e10b411f905311c215142ae855b07960f4668c85751a190f2e1e583cf9a2215dc67a43cb87960f3668985751a3d0f2e3788edb20fe181a144c28905d10d861b08b0d140e0e4c63e436186c20e445fc436196660e544e9428d82960a32081c36102050bce386853f1c461b6c37180de847b0be41808ae681af3df4818900d1f3a408406b82f304790eb61d6898c879340f423c40df8792037a1e2c3c5079632941c68a0c87970e2c1c48a42878b27c45f58395173d0f0638583c087870b8c26643c1866e0dea1dbc4eb191d023604683b7126a0e344b043b787120e544a2408d91f224341c588fc8077035401d808c87633eac7d88f611f4a3e0c7d9803d1f5908f601d823c875b25dc2c38d4287570c1c49843a9946a32221d0ca6713960bf450b439f836e17021cec50520dd0e6e331881886eb0dd463d439989ba1aea1bacd3706e70e4459842ab8cc6176c155856c855b0ab43c84371843e0d62143cd6b1bd90916122897f0b023582069c28701a625421b6cb6f0b2e2d421b3c58d0b16341a1b1cedb10a2357a1afd01b1fe6190c80842a3854641b2195c065009237d2191c5870b06259a18ccf1b0b0a431a0facadb15ce2bac4548ae081ef40ac3528ffc811b03dc0c9808c83d707d40f54039900600e4723431189ae1afc24880e306150c3637184f109e62be445f430b892238fc24643079dfa258217bc2ab0bb62c0a178c57b1a110bbe27780670aae0af417182ed87ee1302175c8b918690ba6073811281cb088c1898d4f0856039416f42cb8b4a3a82152c63318e90a8e6178e2284ef420448e417185462eac143817104ee2252143c0d3099109de1df839115d9069e1098221005d034e0d380d312c504d6848813481a70f0c49a403381a600ca11ec47b093208f2122c57f0b0e26aa0fbcef91665069e1de83bb128d04e64ab85850afa257207dca5919860e3c5ba40f99b0a0e4478740cb8b9a3772051caf3138d01ae63a8b2b0722349a021ce871361005636b86dd0dc603e2008c6e10dae155c223801103ee0672008c557078e111c06585630ac21b8436b86dd0dc61bac008801508ae198c00184691b220ce419f8de90aea))) (q (ReplayFast.packedGroup 6 0x14411c4429870e352a213c387165910462c0896c881f16044a943f587ea2482206c62d1a4510062bd8d1086370c6c06740278256009c02643ff92da15ec68543fd8212344a1fac57b164d0f861f0897287e715e44b243ef8256246a1f1c12b21650f862bd8d12879724dc2c08bb6879324dc2bd8bb4834306842c3858119b906864b5857f12c9036e0d080da878723fc2c38a1a8783142c279818e80a7142c27484f309e22fa402943b18af23432132c2651c39014e0298424834306845cc8387161904be097803086e715d4689436d84ea38da1afcd5916510d1e68c854b1a01030636f80c0865718cc3128a2686470c8c66c401b80360f22179c01b05e5037e00d80de809b006c02642ef80360bba0f8c01b03e10c3600d830c834f006c0d342e380360b8a077c01b01dd02ce00d80b283af006c0eb40f1803603c209fc01b027d040600d8100862b006c55442e980362d3a16ec01b1829042e00d810a8277006c09d42d780362002006c01b00190b1e00d8a948587006c4504031803600c2160c01b1d4d0afe00d8d7083b3006c0ec428b8036236a142c01b08c50a0e00d8cbc84af006c5ee423780362e42115c01b0509081600d8c4083f7006c3c241b1803606c20fcc01b1a9107de00d8b6c838f006c65d41bd80362be20d5c01b11b906a600d909a834b006c82540cf8036033a017c01b005d068e00d903c83430e4473d418786e631ea0c2c58512d9035e85a80d682fb1bb405f417b84021ef20bbc57d19f905d627f819882e715f468e4171871a28720b7c58319c503ce0798c6a82c71bb419b81aa828f0ee453c411792ce15ec675411581ae31d2048c57701210446337809f05b904261c88b26820b0e4459641038aee342a07bc387164503ce1c88b2081cf161c2bd8cda81b31bac05f40d787222caa069c1190187006c38c409b88261302041c01b025a34f2034c2510f5d01960328c7d17320e1c0918b0c80cb01940918e7a80cb0d241c880da807f08b43368bec804b44442f4401b81ae0194012801b0106074c467809b10d6020c1ac8227007d0196012812b0135009604181d301a5006e0348065159e097447880c300d2019400d802501e623a407380d881e70974034806501e60362073c2d301ce0c9a079c01b004a08cc478801b004a216c70b40e795fa08da06bc1e1010502f61638686812f027c04b4083918a020c1c580bd1149020e04188d4817b02f465890b5214a034e4388585119502f605e809b03aa21b42bd889a817b020c46283910136075443a857b11cd020e38d85630aca37fa02bc5c50c461782029c05721ed010649b8387124100fe01381e10135009e3758a5f06b2012485986e30dba1b5c370833d040215142b085630aae009c57c82830022074c467805300d200fc05e87150106010205ec6f30dea22aa041c84f102a44042f440418b0221ca01fc2950c3a0c7400740278092158452f86e31596074c013803f00820914317897a808301242b1856114be1b8c5658040807f42cc85280bd20e9009e52f86e31596074c02485630ac2365452f86e31596074c02485572166009c37986f5178a161c49e402786b2089452f86e31596074c01380490ac21514100803f12f61c543b483c8809b013452f833d0dc600fc095835908f201640178d731085013652f833d007e04ac1ac822b005e09d4026405f83d6403a026c12b06b2297c36e804d05a642ea026c6eb14be1b8c36b90bf009204ac1ac822d06e2017c859804d04ae0cf401f822b0a8a11240ee81d305d22b3c1f6802f0dc2020c331845708ce44aa041ca7f04b61b8c0178acb0402020a02fc12b21660d641b88a5f0456429402f80bd83960f8a041cde9133a25ec5198c090bcd017e375804d04ae1b5c5c287e50d2e12e440783ec809b1b8436b86dd0dc6315430e40498256297c371850a808f36442b5404183a6365201fc33b14bd00f633584191c71002e07381651d0613a2001c5d103da166a000c003000211040b2800b02b200f4075861500ca01041f78079049a00fa020d12b034100f60b2800b02b2041407586130b7a3ad4659400b8882184c03286bd15be185430986bd058201940748441019e02f40b2800a8027274c1ca8b0c801720a40d04001888616d425d800102ca1702000c443018e184c00185b50d7a0a2c00580030b6a110c06380cd0976004c30986bd0516071c02490a1009a0a2c160828921260f1c026879f091e0a24412816509d2151c01e8001069a04248178111202900060008f9c807b3f7c7b28fdd1fc23e1401e8fb6807708140ba40138c261af414581c7003a0b0400981870d6e31845398e4480271af4005c6b703a63912001c60d0c2601341448065002601e4145824f049a00ec0178003078e110c2da84970976010437687230dd61b9c22b848d10a6011c0c8811703aa0b642b391270306002a020c003088612ec24b861300260a2c1e3817d0b6a019403c824d007600bc127860d0c2a0134144832b02ee020c02f819117e2002c06b84550acd002e01780f32126114402085470016034c8098ffb1f223f741a686a903ee2dca069c0d31f2e409c80f8fe1069a177c5ac85711f81034e6cf86a30d52400a005d01720023f1c8149031205e408406e82e70ae206a423b800a80bf0f1c2da804d00bd020e0ea805f90a605bc8f3400380ca) (q (ReplayFast.packedGroup 6 0x2fc08f40a98dd21c2c793903b00b20b5c015841507f60fdc1fc90d70152380c09d828907b2006216bd03b0b96199414283fd08b20c443468691140611ba13cd03b0cca09e435f8a0307661c342e58453050a222418842798b961c34229866509ae13744a48285019e10fc13c42a585ae1af2151c6e90e3a1734602428d8e1e2c4a0e1c1c3228100160028ca10a923242070c0e1057d03fe0a2837d05120e5c07f816683371c340cd41a9800206a4387803503410a163328e190fe6166a13ac57d14390766287859b083e0762120c02f03b2105470c41ab8a1e10540d541a9800219943878035007a250a0c5cb69153102ce10e80b282b729fc05d80ef170900f66068419007a14442e882e2827f173c15140e19cea0432025c4db09a6033a00bc0590b961c2c00b8c0d033a071c1288133005e068c1718e7505fd005e02c85cb0e161ba467684230ace151c1fb8e0305120e5c1a8828d02cd004e332871f25520f7c215849105a2331a000c00101c2012c00b8013027e0452000c0010026005c02580e10c4a04fc082c10518ed05662c1897c81c303840ad90b502b1056e070818482b3004c08a40e1800218940ac80e1216a2cb20acc0010c4a33c42c2896e823f0ff43338f070621038600080130c4a035e1c88c768097012c68b80e10096035c025841081c3012c0098c74814f0e445a9406f87222dea025c0010c4a34643128001002631dc1c88b2d216a16044b7401383c2004a021c3b119c1004e02180010026074c18e81cb00de0a1402586be80df010c00b89b903a6012e33381a08077160c6bf40178002004e195840d1449000600981e10002004c02180170f0e136c01d40178026010c0e9800109a60682000c043002600041eb80a68003004c0f0870b0026010c05d83b31bc2005c1f68321000200ee0e580ce802f004c0f0803a8003004c02180bb00961c2c249823503a61c3c34886b7002e199c070811f054a10840ad80010c2e2cbc0a98158800312ec21e800100dd0566597814502b210020adc70b02b6159c59784528077004c0e58043002600ec053c0a70d220fac35e40a783ba033a01dc01300861c2c1f681a90d22005c128803b02a60b8c1bd843d1cd500ee385801300860fb40d48691064202ec0e98aa70482029c1d982b5009601341ad806704ea109428586170a5a062c16d87130075064e6818d1a807708d401d8f7b1f36064c7e242758e16056c1bd8e6b04ea0042249c337104a335c1bc44538d22110430b43b38cba1a3435b407780ee0eca1ecc453011d04ce37581a3057d005e3858016814b0f6406740138096004c85a80a5072a23fc2bd8a20824304cc09044138902142c260841305c5120627881a305c6106c27444258bae1b7c2ea82e30a150bb6385819d023a13c417642db889a047a11cc2d904720b6a200c05b0629004e02580a50722004a1fec667208501be6a9806f174e1bf2084c29f02110a963878e130c663a32052c2a5140d012e021804b01490dd633381f189ae075c8284109884a20ba081c1f108f1012e127814b17ee012c835905a814b1004021804b0212040c59280a50a8a15241ba8b22814b010c025810308022c9459a824f014a2c5402184010096040c59a8b250e1e093c05283fc8803010c0258109072210042a283751aed1006021804b072231bc63f824f08010dd6127870b09120dd2025c31d155a3684025824f0e1612240e5807b062a2fec06741098902093c0818b35164a2ca4586854b014a0422240c70f049e0e443b18c7f18de10060528c70825f04940974103849e1c2c2448102826f161482b41038dda0cdc058837906fa0c540a48480814b13ac38580a50b2e1b8409b40438086040c317840086eb030422484c102520c545e383f70239010e081870f1d120754081862f1a3a0dd42c0804286eb1c3c85a81d306e9123e19f83d31daa3c7a1ffd0fd012904de377870b023a186421686730a421ffc70f4121824200ba081c10307fd02962cb84eb06f20df41dc8137014912261a1864682071224081870f04b5040e247810319de0304124448f9a2e15d4685448d8afe15f469f44898e1e003a240d0fd023a100c5e340b1844a02c223fc1c701bd11f64a68585134911ee23d8b99071a281a23dc38b072a27aa233c467126d11de2be8bb088db2c8c1f9c577164d039e07383f312d1117e4bb8322884f0ebc07e43f5884e2eea1f0c03107c200c41e681db00cb00c41fa8d1f223e036c01883f51a3e31f45df838900ca2fc45308a2b044a1b8c0fc857f0afa33945658cf687eb036c0188c7d177e0e24515813f086500c6018845f08da0e1c1fa8027012111b601883c888cf161c5d7445f80620f0622f83c108be00c41e5445f81b600c422f838b071a281c09f846392a61614636445f81b62e641ca89eb08be04fe2b0813e88bf00c422ec9370b0a2ec222cc66725d110e62a9882e8063074c06d806517e2298419e833b03aa10e465f8059006211141c591148873075421c81d5089f2ec42be8bb6889b09c42c6859719f911165d7857f176d0f061c589a880a7014c04f83c081ef03dc5d84185830a33ba08bc585126d0246048811688730e2c21bcebd18d910d62bb8bb485d71a4c067414385d6050c5cc44339c1e33da0a1c2eb02863072218c69318c612d442c42eb85d60eec45c8bc08473) (ReplayFast.packedGroup 6 0x40218419082e073c67086290761010e0008013000600740348629016e00f40438ce10afe010c68c8229042e15841454087854e1c2c2e5824f0d922f1c7018a8f010e10f4067403d8cd600f205bc01d0006004c00080090b550246279805080d3004c1a4801d000201a420c8ce3030e004c0f0857f1a3901a60098349003a000c00080430452085c0d19119030e01a433581e1048901a602182170452068c6068511038e014417186d3028a031408681bb165d010e28686df0b9e17441718478803b007404886290086000c000806919e2173405b82a680d30074048862900d233c200ec0910216038400080030cbe1734153871d0dd21c2c1278e0307ee09fc00e410b812201a4070c62901c102de385824f1c060fdc5e34091802633d40098b4480d3000c00980010e16093c36489cd1c05010e001800100d2085c11482270296004c00486e90122156c09f82f30eca37140f081870c52010a048c0130002000c00480910c5234642be8cf080d3052c00180010026002438686e900d21c8433588250216156c09f850d19da02dc03c8835038e0fdc179410b80d200043358aee81c315dc6864091a29e3472034c997000101461148217005d00767128f29045200ba004c70d049e380c22086c905ba1a6c1148e688007004c00880010026002404880690ac200741f18002803b172c38e865f054e3034176825103b1000e2b080030cda172c02882ed0bda33342744003981a007409d8003048501a600086e909de154c14f80110982172c20b82bf0e3a0bbc4708dc300d1024607090b50121040e5178587120503fe2c1890081c300240098b1f03c20e440b140b78ab6052c0b381d5026900260098009002102be0aa826c8153143405b80778b9e174409040179b1e15f46f340118e1e3954514862d1a59002600085cb00261c3c008866d03fa375c288800900ee303420c81d90e3e1c74238813b003203341ef81d3002d01de38780090ace151c00880010b96375c33685110e1601dc1fb8e0305120e5c03840778e1e00242b385470002172c0088dd7045e07f438586e90151002600880010b96375c117866d0a2207f438580130dd201dc2778c0d08320afc017871d029a11c400c800903863a5a004c6e90b96375c117866d181a13bc15f851108321c74238801903fa00bc0a681c70e16141c057810d138206d4220874d0d36002430c40b3882a11fa03bc7130296004400085cb1bae08bc0fe870b0dd201dc179843f015300bc0e380fe80ef052c00880010b96375c117866d0a2202a4385801305ba01dc36d871d0dba26ec05789c308824214140800905a210fc2488102815f1f4c12c40778002172c0088dd7045e19b428881fd0dd23014017841515dd01462e5870b0b36424c390841f082e10140994011800202bc390866b01c2004410e8231216a02cc57f81a312e900460708001002602bc390865f0022042c84580cd0cd6172c385888d21ae06741288ccd0466014403b818f0341058e503863518f5042e385813b21ae058c73c4011800202bc07085ed0cd61c842e581b121ae0044577407794e601da008c2cd057a004441740e1800202bc335909301c2105c57740e1800202bc39090930e1606a42e5819d04a2076408580c71d06209407041d98b96107c09940e1800219ac2cc870f0ace004c0b3836f01c20a320d4c001015e19ac0858441057a2bba085c001212602bc32f8013021604ec1fb8e788217000484980af0cbe1c2c009810b07f60fdc12c89c28277110c73c410b800202bc84987210b961ba4602810b07b6071c115410b8002424c20f80af000219ac11b897481c30fb40ee8326815f00042e5870b00261ba4712851100b202bc06383270226000c1198337216a02cc3c580a107f2023c00c40038b961c2c0018069097a380a057c0011c4a172c28880590e16004c374870f01c202bc00b90b50466435c13c40af80b2040c01584f521ae02bc77f813a820701640e3842311da396c47040e1800238942e5851100b21c2c374870f083210540e380e10a8e06742b3825101fe00ba070c0011c4a172c2888059082a071c374814b0206223427b90b502320382081c0010b9614447128059082a071c0a5870b005e000c1be40a98002004c27084af0966395a009c1a9000219940098c0d003a02a40fe82428153004c00081a90cca042c35b8103015212fc74c40a98cca1adc05486e905b502a6332801d1e52068c0778c0d0d2202a2081c1a90002199408586bf03c2427a00ec01d083e040c0ec427980060672085c0010352004c0858665181a2eb479482438346047e171844881531ba42e58bc7057e02a41ff410b8352135c3878001006a120c009810b023e161c50d862d19c1047e47f862d12dd040e60686e90a221b7c36c86d30205042e26a84dd0cca30343858f272076172c02c90d5019e02a4221819d1cae094435981a3046604cc047810a815313bc2a982ca80271c3c00080350cca004c072800103521c3c01a80130152047c22f40ef863a30dc83a80ef085502a63858f270b96093c121841504f20672009c70f000200d40d480a908be199437483fd08b2135c00982d709720b6e05f834e85af0c5c65587f68027116418b84d707fa1ba4793903b0d2210543fb8013012902a63878001006a117c00081a90e1e00d4054811f8dd2)))) (q (q (ReplayFast.packedGroup 6 0x2040b541fb8e1a0b7209ec66b0279040e0fd810282230444325884a84ef15f464b415382a6089c712866b119a073c56b827703c225d213bce250cd6070a12fc30d1596020a0a9c10d0e160cdc127837d02a642ca12ccd070a9233e212bc6af1d39094e8b08df0849b32a42ba857b135d09160958bdf08910906643857f196906f65eb857d17f9048609081bd06b108ce19d8121016a07e2118c3bd1d3908be1db8c8c805307e401441c9849a0722061cb670afa2d1a014c2570052030a115c12b17b5034e06989e683ef089458441c9855207fa068c0d10345018e0318c9c8337066c2be8585134d066e6c08581131505660cd8d4102b106a649185851f75058e0b183ac826715342a48b5081a30aa4099409981320342062c0c5035102a637880a880eb01d42c68daa8077123401d8d5a8387036c1c58068835340d44c4419b9a82262a0b8d0d5011d053618e8a97052d04d65f0858317a2322c1dd8c3c8107040c1128215010504ce1268cd0825b05347784103a1060d6409681f8810707e4041835481ff03fc4c88583130503fe2c285871a8d036e78285851f45035e0cd8bd50b0224ea062c5851f51018e0318a9a81770ce40b8844a80c7307c0318c9680430084050407f8b0e3a02034c0691786161c49d40698b0a160c49c40418206161407f4031929a11f46bf40138352097c51c4011808200c4009870f001e00440e780690c5200c4020801300fe338c00980410e1e00c400780110386160c062407f8e1e003c03f801080d301040188069017600c402080130e1e003c000866b01ad01fe113807f000500c6119801302662fcc01880db0c5a0f0a06dc04102661994009800101ad00c600981330cca00c206bcbbb071a072451340bb8b0e3382054c6f30dea2f9a03fc33d21a100c65f68231043a0904015825680270104009822b0151004e020807f165a1894595870f006a01fc0208b2d0c4a2cac009892103b216040188b2880ff0e1c03f82450c5a000406d89ea80ff0914312800100fd00c633284d70832116424a8a031a9d004e0208013045e02a2009c0310082004c05d870f165a189401a8b2a81771c3c01a8041000202ec06b8625026a2ee2009c1f7006201040098b2d0c4a2cac072c66901c90916020800107e902ee53f90c1017500c60208031002602a459686251656036e000870f01de036a018c22f0002010401883f50c4a0e1c00088bb177101a64b7862912e100c6000870f006201a40208245048e02a45968b2314e22bc4582829d0b920e2c33286ff06662c344dc86730c9220b440b8756848b08bc0fbc1f704671c3c0008035006108be020822b870e00045dd8629177907de1c3800108b904d61c58c74818b33c43148cf480d301040098041070e00044f5862d1775010609a804100021c3c6f58030808304d402080010e1e0f84062847b214a01a209ac13500830314000870f07c207dc11581d5008108ae06280010e1e0f8489d8429018a0104000870f07c244ec0ea844483fb13cc0d24041818a000438783e1008207de0e1804c83b32c842c3892080830314000870f07c244ec0ec83870082076e2c38b2083b30314000870f07c244ec23340698b96089c034841f082e07dc0fc8121049a0ad40ff41cf844e2fc20e1c069136e434420b833b0241019e2ab84ef01360b8c0334171a11605c20d8caf30b0e247a0d5c58715e505be113804c81ef25042c08bfc818b04cc0b780c519ea18d450e80f7044e2fc407b816f018a33d431a8a1d0266089c712866b064503de0b7800101ed05be0998001036205bc0d581ce82df06c4099816f0c6a070c0e7822703b6137a0e7c1c317e206c20e1c16f0c6a06c409981c3044e08c410e85cb04ae021c1e141c382663894335845e82df00040628bbd036204cc0b78227071a28a20b7c0c502663894335816e837f16142bb899e8377089c1ea41b187e600041c3843482c716142c1897e818b04cc81d80c502c600043878ef10357089c23d41a98b0a15f44834163826640ec0b18227018a1c3c01a80010b0a02320b8c8b3037e42320b1c0c50e1e04cc01a80010b0a04ec1c3838b123d05362be8106827709dc49a40c5826640ec000815b018a2ec407b822702e1031609980c5063a1c3c01a894308b2117a062c0010266199481d80c5043a094c793816302990316099866520763c9c02c823303da1ba40628ee10085031609d813320763c9c02c823303da1c3c01a85cb000203140d4838d0337161449f414d80861b44474413b800204cc332870f006a3c9c81d813b02c601642e586e921ae08cc0a6828503da0c441fe83c70d2247e4392416382b604cc387803502c60c744a1842b0b961c24229903b1e4e0164332845909ba108c4a480cf087e169476e41638266172c384845320763c9c02c870f006a00040b1819b08464254158419b8cca10540cd41a98cca435c142819b88e60c420b1c1330e1e00d44a1414d870e277209dc58511f104de51d8585121104d600080e082670004086c70f07c1042e1c38f9e81c31c3c06d40c58d22110430d40b7962e15fc5874087882a3712021c5cb1c060fdc0ce401d826e41c449240139d8a274a004c4f70335000e33581aa8003010c00e80030026000446680a90012073c20b808681532cc43148b2c80d3089c0544043816e01a4314801d0006) (q (ReplayFast.packedGroup 6 0xcf40c7417b805205ec530417980be05e40c48ab321850626014808300be009c232807707f232fc01141798052020c2328ecc80c3018422a405f80be2fd40bc802903ee298437186e122aa10842048282818f031c34e405f8052073c02f417b8dc21b8c204808282f300a404183f902c732fc57741218ca20ada05dcd9b1d4a3662014c027005204841d286ed0175048601481210672034c0158027039a062209ac2fd14d5048601490a512e900a60138029043e2b5c0908bf502f6070a090c029043e017c46b85650365017e01380648093003c02f4029824229bc0248121004e0f740fb86ed026a1fdc26b80ff0cce00a400c801108c2222444291e7061104d60248121048a009c3768319017e0042024c121009203fc1228a6f004e004403440ff83ee097c0bc8029042a17641684069837a35ec2bd898e80930484122802703ee1bb40248bf5044e0d6484181190dc61b7436b86e10676081416640498242091401380ff0092036c09a8069018a0e2c10081b3063103fe0908245004e15142b280490632058c09a80ff1dae0562024c02705ae114402481c285af048401385650ac2070e0e18318824304844a141798e3a0d6484181270dc61b5c370817885a30abc40d42058112197c102804682f31bb412f8661008d04860958ad706aa085436b833d02f242fc09082791b2905e656b8227004e1c3c03240bb82f202ea09ac0db026a0efc03441798e3a05e2166c011063106260c490cc835f06bc6c542bf8cf23792145c9810af6355a062c0c502c6056445480fe84c71bdc13142858bb211a2138c4610811001e33080068213154c21c83f7021109ae12d82a0845f26cc2bd8dcc804f074c013822e83fb1a3c23541a583fa069212fc4650051001e003856c8483113413883671a4107f669881fc845f07844a1422b9776188c5dc41fd9d8634e20dec5850aee26820d7c5851365009e0138ad6834b34ac69a416f9db233d20a8cd790af626320a0c9910af635f209dcc9f0af62562096c1fd190615ec4aa410781ee249c2bb892481ef16142bd8b4081af24142bb89028153269c2bd8dbc812b241c2bd8a4681232a4c18a82be80431bc43798ca280230084008836900ef0754010801117523002031c3e70d590046010801103aa0f22008c0210e1e01dc008844f00c6106489e8107139e08a410b85810346446409d401180421c3c0548011025a121a008c0a90042004404880d7037a2fc410085e70de202542be8ba317fe0e540a989f2812b00845ce839501290246054807700420044135812b012209e40a880f70bce05bc8ac412d84d640da054c70f0f99025601089ef02a62f62048c6f30e1e0f140a980a880ef00842224063825601da010c38b18f20e2c048812d04d6069404a822b00420e341428062804302540d2822b012206bc096826b004204e204ac1d5025a04340e7809104d60e02031ca0b02a6018c39981408043156c376866709ae41441ee81df0e4a168c5b28021012908ae0d280bb025906960d7812d021a05ee11681a4816f102c05b412d825a0e1c0bd41b18aae20ba096c091214e0754387812c835f0e2c52481af0122429c11581b083fb161c2bc895a835f0e2c5e9838b035e02448538be2835f0e2c5e981af0122429c0fe81cf070107e60fc8c810afe32420fec091214e3bac0fcc57d0b0632120d7c1f904822f4c37a8011035e179a0fcc70f0ae502461c58090834b19ac84186e1067a0cec2848415083a00ba0b4cdbb0af626920a8c12b04f205bc5304133964a1524591410382662cfc2a58b4281231c3c0488169045e07f40d2838d04be02440b4822f02a207f40d28227089635dc0a981f902060a162c2895283f30dc42f58e11024e07e420a80da834b1584095850b1ae61b8c27981a506ad086e10d84811ba506c61c381b0835719ac20c8dd31dee12020a8c151045e06ac5f980910e1e0e3412fc08d0b0a282a0a8c25f0355002e0058150835708bc0b480910e1e0e1c4e7891f01ca0a2c0d5422f81220a14117829d92be1614649422f80221bd40fe8285045e0a744278d770e290a762e38815108e1ef41968a4c845f139c117428583fa097e122816883fb0e1c048817b923e15ec4fc41518ac2142c0b384f3039a05420b4c091135101de20c807704f207f423c410b884e0ed2048c1d50121040e14284d906c63252001c087034a000a05bc20104c9024637a80110e1e0244002838d02161c544278815016e040c2be8ef1039e282a085c0110e1e3244650810714221394091835506b2054c0e7832d040232dc65a85c908b5040e387857d1de2324c0bd8358816f048c1c3857d1621024681c812500221c3c1c68091020e284465f810306aa42941b8825f1be6102c65a832d184a2a7c0b48c2b053a0e9c4094091870e004437a81250e1e1c54427810b1ae6040c4e780b7083236fc0489118821720540928011059a09e4168840b1856042a168ccbf16c5042e085816f06a90b36635857918e10b1622588b304020b12081ccbf082e040a165c41703f109961328096855324d42c38b9a8517199418883fd010e3c020a0ca9b193232540a08c1e850b307c14e8a9a8467068c1548cd080ef23bc03b8dbe82df1b8c11940d38672034a09fc5cb027d009e0b7802685030fec1ce40878b9e021a13cc4f1159505ae33289788103) (ReplayFast.packedGroup 6 0x84c078801b067e239402e818305850036000802103861c54426903f10aa1cc418986690bba0a4416f823f0496006c6ba800d00da19cc0a0806f00ea1ca2078c0990426006c6ba82c3031e0b3c07840f38dd6008400081c30e2a213c42a881510561d1c5d2811f0b8e1ef461582010816044408281870d5603ca02dc07900b5094e64b8395147908f6558837c82a31bbc3798ca7072a291200ed0b502a1004e009839300390796532824681b70af447084410b59034637786f101b502460f28b210b062c8a029c24f036a08dc375870b091201e4029833f01a20242029c12502ca014a11bc6dd21fa14e20dac149036a0dda0aec019038604940108001023e179c624820108160a3c88c84e902ba09b2118c66305d6049a09ccacd1a65047e09c82468057158404d824f0e1612243758425034e047c82d871f067e00ac24086e4844f01e40e3411f849e14e45f78341023d08964d483911251016e04e81290836016a09cc39118f1030e00c812c816f00840028715109e215440a8747016e030c09c8a6d1c4215f4100840b04ca2daa05bc84f102a21341c880b70afa32dc65085c514da13941a585f0816f21543a3884f102a325405b8c9882732d245a380b794da02dc7104107820e0e44231410382720e4400e4005800a0e4408141ff8daa1b4c26081ff08161342108c1d30421087e8a590fe805b00b4779406180c2130206dc0db1ad108567388c3084231c3c1e0802704220e1c0f08928842307841e54205820e0e4c058416984ce2662063c1691259025604a8581018d05ee0bd85750af626aa0bdcdc10b02267a084c1090aea15ec48b41099592160448a40db8b06364a06bc7cb181d028e1258ad2809b01340bd812c8083036c1ca8040809b2094026408d82120af203fcc77161a08440c5404d82f601340bd807f011a035c504408d82f601fc3878587011901fe0bd820502f61c3c00c807f014508161c38391055107262e287450eaa3b8c536402b8bae0722004c02b001107f600c8b36813713c404d40478e3a011a0e4c34503910056373801481f303e41d441bf8816006a0b6cbcb02d905f681d8da1049e03a614980e9065100a6014817d037e07540fcd1150722352a0fbc70f13aa295a0f2c391149107667698b46839f07e41c88ede838740e41c88162837f05f4014812d825a0e440ec41bb94021302053c5570375008637986f1014e0082037c06f199506f63878be48353036c1c881a8837713bc47082bd185e06ce20b84c0831334842a58d0682fb074c0bdc1e1034103164c38393018905e627785570e1a052c8a041698b022d9a0b1cdd5165100ce3af8032826735dc1c8813280532fc4014415984a2419c5028bee80532094013870f005101361c68395055100a68418029003202342c2815880530064014804d0021056657b8395071a2e72071c0e30741054e379825482a30f8c4a14135803204c60588463072a017a093c5d3182d038e11e8cd3047a038a091c119024e00ba07fc389177d039e51b857d148d038e17d8aa281af0e2c4f640d3872a26a2044c4ed212d00a60148088818f15d448240c5812a15d42bf8a308163035c2bd8585146d020e20881688093157c85740198092297400c404981060122050c12b00d101260248069009209144d6408b9ace15fc6f14083a16a006203bc1fd04f9019636f85d91815017e14585870af22682024c049118e0062024c049119a0062024c15300320f8c02f80830cce019400c90b50162022c0508049063e01da050c0a101c601da045c019216a250a041c019216a039a032c17d00bf00641f1815300be006419b90b50106112c4f3821500c9020e00c80b100be1a5c0988545066e009c37680c50e1a26fc055814b01062c2c194824b05e600bc0458402818b009c00c80010262017c85a818504f605441008d77167209641e78a5b077a252a041c3370232058c1ab405f8dda006419b81310e3a017c2258215044a080401390b501a6176406f80830cc2097c10481e5018e12cc05084908107031423181850106048c09a8158818b22c42a48d4d0af236a202fc151003242d401380ff0402252c231805f077a03120b1c14509120a240b3413180320f8c0984151904a0062098c019216a04c20a0c5c50c0904c600c8001066e1bb405881310e3e279c069811902821c2c1278f1d062a100c1dc86210ce62aac02f4141804e0064058813113ce112c10a820101a61c7c00083370dda3c0c03282990bb2037c13d8715109e1d0423180832066048a098c019066e009c098824f066904c601380190002252c231812300be08c41de8ed702b203fc6e8857b1369017e0a0858500bd048e0df81508107020c2c2857b1575020e4898577122901de62f839880cb447407e82b3075d0186205805680bf15dc4d1404989ae125473f830a8053107c1654019803207540144019805244d40148083004e00a400c8061006a019200cc05f003200a40918131004e0f74043820900ee01840244131804e050a05dc0bb0afa0a1c6b582bf04a502ee05d8ebf1b19048e00c81bb004e428403240198052073c0148179004e0f740b1801902461bb4210813106e219c20bcc02d00be17640b18457050a198c157416387f2048e0b1802880bf00a402f84bd046d017e01383dd02f20064014805f11d205ec2458a610246))) (q (q (ReplayFast.packedGroup 6 0x5d40c54025804a00040998139109a40fc385800513d22a6c646820b0bce325c33081270ce61f246474013802617a2032c39108d901861c8821e809700043b6858f07721c5c0a940258dde3c4a009c0130bc1005e02580170012001401280558cce1bac2b084d7013641441cf81df061612dc1ff87f68097300c0028017001200942b08413049601740298201009631fc02a813a809700242b0841303de07cc100839116620184205804a80c313045f783b9165a22a459a404b800a0024003804a80ab061c2428c7680970e44598818b05fa012a029c0e9052100b684683de804b089400bcc03001207540028001002e00940e180210e2a213c40a807e804b0e440ea835e802f049413c870b049e03045e384890bae04ba004c009004a42d400b402580120242009c6c30722082c1a685011535002600285dd00121584009801907de04ac54284e88027002400285dd03aa01340ea856101ae130427486e309e20b8c0f681ef17de09b40858a0480130f8c0fc4005800a009c00280012166209410c800900a61bb400c8ba5216a004c10080250059014e00c8150805b179c12985771a1d009600c8d77003b0e5405840178e1e04d2009c013048a0012009c01d0009002608c8055066e1bb40fe80ab02020ba414482a0800b00140f0800503a600242ee8017004a004c016804d007306c420d8064805b0af421f8557029639b4056802f04a207ea012c0090026005c004800502b61c3c2ee8025009a19bc00a86eb0e4a0594135401581360052012c0050396077400b85dd001200b401c80150a8a19bc002815b0e1600040678431004a05ea00ac70b002900e600480c4802f005c004801303a6001200bc5ab000a074c00b8009000a056c000804d00720bd40298a2907262cc2029c27b0cde018438a884f10aa20543a38ecf0d6219cc261805300ae19e433a840b03ca1254155820905c6027400d4053818e0e4c029406184f615140b18189068e19e453585c51d9e0d2c41e8847102a138c0304039802e0024026866f05be1e7c16c816d0129005e3758001002e0b4c05c82a10e49005e00281d3001209ec1008001018a19bc00b8715109e20542f4840b00de0004062827b0e2a213c40a866f0bba0804536803880df1e7c08980eb092900e601c81ed159e014e485858114a500e611c8bcb159e025200bc00902c60e4c04a4009800a000412e830f039601bc004870b049e43b46d08aad0402088403d801703f617e415d870f0a8e159c1188feb05723fdc3ad85e70dde1bcc6d8857d1add005e002830f00122ab4127837f077201ec6d082010e16056c0e5800101b608c40e9817b002e00964ce82570499005e388818914b6064a004c005061e01bc0e58099015e005c14b807902ca002200bc09302b605bc0008201004a005c110820102960c3c03781cb07ca0aec00085c50de230c42f3884f10aa205439885e50816014c1508295007208fc1608073165e0b240ee842d04e2033a029c14b0e1a01ec14480cf091209b455b805308c22f3201cc3b90de2144c12e8001052a08fc1b582c9028210b425480391c563ce406f82e70dbe0c144e187a50b121ce405e400982960022012c16f01a2060401240af800a02640a5830f00de072c057829700f20594004c70d0012450427a802e815f001404c80930396000410080af042a074c0cd40af8296151400481dd015e0a240b381d31cb102be0a58ad304da2c042918c2f0876317204cc00500ea19bc049870f0002151c2b38f231e421c92049c30f00de00042d5827b00ea104c2a28715109e2054187806f08262bd4187806f0826080411085e90346102c0b0847880eb074c0d0406f8496084c148406d853e01960fd825105dd00160028c0280bb1c2c2b0809b002b10940ce825108250016002870b049e122400a82b100a7069c02e4015802a075400a8005020e00ac0614015800a1c2c127848900021c3c11281c300a619bc04f80650ace0054791904480cb1c2c0609119025e09bc59d4053844a00142ee80910e16093c24480c1024a06d488c82370f960194029829280cb1bac0d3836d058d0016601800503aa0014032831308b206a40028065062619a435f84d50d72036434f4065800a0754601812d020e019402dc22100b5019600285610136090c0e3824b04260bdc148829305ea00cc205804b830e04140d289c500ad00ce26080af09d1001638780050096429c589825d000a012c853814b0e1a0aec000806508ea027c0de806d06f621e48228f211c9e05940198e2a80db1b74367904480cb001402590a715dd017656982270525012e00285ab0205003647081b702f10016002828d001a1c3c0028a5713b2152c00080210e2a21343fd903f11921db42c783b904c244640fb840b00963124107400d800a0032025c8c905c21db42c7867307720aac104826105c602d401781450d6900360698094800b0084000870f001a0014025805d0626019404b820100da179c123839104ee3a4a036c313013e11d40c8800504ba0aec38782ad20b6159c8008f7d201a03541f382e50606458c0494065801a024202ec04b001a000405b81ce8097040c006c0210002089409280f3062602640e18715109e2054006811f02ba30ac12581be801b0894079831303a200340e2804b0549003611280f3024a02642ee8065001a) (ReplayFast.packedGroup 6 0x1c54426903f10aa1d1c007803903b1003e0008e650cf2003c2c286ad05ea025c4a9400980b20094006805903c223cc018866d0446158402381bb083e012c004824900bd016652e8059001a00c402d82230052351202dca5d00b2159c2a3800d00621f3c02d869701763c94460405b801a032c018405994ba00340188223227a00a46f4404d8dee0702021c05b1b1500c6018800503c223cc035402d800a01aa00dc00512f5003600681d5003600b4096800d03aa010a024ca0f0722276a021c01b005a010c0028051007a0812021c00d03aa010a01cc5770266000409c884d207e21543a38c71072200e45af800f16b5010e021801b005a0034024804d0452085c0d4804b8ac2090c0d181b28093010c00d802d001a041c023c5610355010e002802d00360452016c02d03aa0032016c0430036003401688f3075602341d5803d00f500be03c802e8087010c012800c80870034024802d0ac206ac037402d801a0754002802d035e23cc006402d801a00140248d2680370784006c00d14ba0d84039807f001b006c006804714ba001468b8b290722010c639401b803600340238a5d16520e44639804b00d2012c68c8d1d1a4200b42a28547035601d2016c67900020904495401b801a001468b400d8062006c0168a5d006a00344a1402d8062006c52e802d006a24a2016c04707222974018801b005a00d4207401b803600c4023857d00ca399200dc01b00620164034c5ab1c69006e018804700d215f467c857f0036339a034c04b0aea0f4467d80010a96163c49586791a2100c6002804716560e440188c74808f29740238d1e80b3012c036404794ba0dca021c047005b010c016402f810e00ba023c8ad00d2011a028c9df072a0e4c58c402d8cca3ca418e9079186e10ac259802d012a1a7a016c035115a08a418e842b185a41e43328c0d186e3ca40488083005a173403b40478e1a1ba4332831d20f222b461b842b0966014440884f50b9e021c023802c80a30144151869e80871c2c79380930e163c9c81d804300b2301a04ac5cd02d5024e127804281230ad432781211ab9020e20c813c80ff074c009406580ca07e2039ca5d03a626b2036c17d00d3093c11481fa803719ac20c8ef7227a08a400d808705c5019633584191dee44f411481a32232089202dcabd1925013e002912280971c2c2e586c9049e047425e804f06361a6c0258043054d013e12785cb0e161ba4364804f04fe047425e8da100a20fdc153869a806300140e98082802b016c03040078062001600390b514ba001405090b3000f01940ea800514ba0244498809300d200543348a5d000a001c032809103c224c4036808c802b2974002800700ca02445c1893113c62e0402e8b790b0e2cf400a809280d301940ea800514ba001c04889e314f6081c2ee823500ca24c40348b1d05f2161c59e807300fe024a039c32500e5024e2c28b4a812302440ea8064812300140038a5d00d20c1c2bd8a4e80db15840f840158ac201b400a408d8b0e03e203fc56106e901ee2c28a3e80e7096c7ea406983c201960328a5d00d2001c52b80051d9501a60328a5d000e295c0028575149d01960e9800514ba26b2031c06302ae428a031c3370479017631886f70cf2072441f86ad04e605a202dc437071e087a02ac01d14d9014e2be8c6c80970f5c0a7837680670d0c0bf402d863a33244dc402b907a2184007401d9026205481f883d001d001e002801d000e009647981d500d1008e1978e8a803f163c0f4400f8cf2003a00eca5d000e0014011400f80c63a52003c02503c200942b0800703aa01cc209801f04960154189821300120a3c0af8448800f0094002800700e6016c2b0809b038e104c02580170496084c2ee88f300561a5c0f5800f088e4074818829300121124032815503fe3ed428c8db4800f009400280730bba075402e88f30ac2104c125807f0252026c0e3811b0032003c029820103de07cc832829500f60554019837708160ee42f481f510261ee400e80cd000e03f4016401d87721a740528aa1031a07ac239801d1f9215bc812405d8ac2104c00b805c80e70014039802480ff15845ed844903aa01cc209805d0496014c1368bef03de05240dc84490dc61b7c1ef8007211901ce479806f83aa017a032c12905c6071c125917b05250026109824b04660022025c21305ed0096002804b0aea0092025c1e31a3d00960f18d12803b314c5b083311bb500261258bef140a09b2002c009004e00240f0804b000a004e04a839312510016002804b128500162ee80130096001400e82f112d500762c085750a96264a002c5dd000a004c025800900ca24a40008c27109e00941e98f1f037201cc00e8108804b0004613884f0f762054084894f041600740cc8a6d09c61b8c012896b015206540a38538804b0004613884d207e16042ba8993004a266a032c04b0499018607385750aee28e2025c1d3001100e68678b4c804b093c025401d902a06640878e1a8013002400285dd003a02ac00c8196803b17740048013020e075400485dd0026018421b40178682028a009c013007216aa009c08d001900260048013216a118c0098009216a006400e401387c600266018017000a0004099800900421c54427881500ca01fa004c0170012093c0328e73000a00040998139109e1fe440a8013004a)) (q (ReplayFast.packedGroup 6 0x2400884fb002d00460018387001200440058cf7186e006c01e84b30f0d00461c1800321420004457801118d9004e38d8563002d002633280090b7e1afc07686b7039a0784067869109720b52004c665001216f40eb400993ea199482885c100121994374872500260a6c03e86b880271ba433284d709aa004a00dc31d0855005e71a8437002e00041c1844e802f087c00c806100020e242274013817e21ec392400598fa28ac00080fe800700040018013002e00141c38baf0b0e074c49b4005802e001467280030afe078468f4017800a000400b810d000607841e64017807a00040098017070e2ec408b81d30005005e01e80050865004e0018017004e004a00bc003004e076c0c88003004e00145998001021a2bc41c689d31252009c02380f68027074c490400f88aa29bc45786d10dce067c5774005800622bc5378e348007004c001800f000a002c5378c730b02254c2be8e2f18d9003e002800b00020e0c5378bb7001e15fc5dc8baf0afa00f45d8400f800200141c1800b14de2edc5e088a71146177400d8017177608ac4fe86f70b8a015400e802b001e15f41a58203041a015c423857f003e10bc044400b8002002c1c88e6e801700045cc838718f90016586800516560004578838913a60e2c5998b35077e29bc594800b0ac6452a005cb3508a227f4596800f0cf2171431188a90b1e06b4026820101910016586800115e20e2c599800514de2ca2002c5b30afa352c01e8b22800700040018bc10002000c00c847b177e27ac0058bb7002600145dc805d0041005e00080168037000400d40058002000c0058bb7003227ac009847b177e00fc002862b00410016000800300162edc5cc8013003227ac180847b177e2a0c00280219776006e22880178ac611da002c0010cf21bdc002400b8002000c00c847b14de2efa002c02300560ee400288b88007000400c847b00160e24515800314de288a001c01900160e24516800b0712006400b8a2700260efc71688690e6e000c01f83e91379000e00583890032005c51380131c5a21943a388630eaa21843dd88150cf20efc37f887f0002289400180f50b8a3884100826302821ab4134860307e201142258bf1098a03741ae81e713f623fc04083a2802f0064000847b00160e2451587032146006400ac56304e9002e000801908f6004c5038c7d001631d463f805d18ee1c0c6088c73002e428a005c013001600fc54c400b801631cc000801908f631f400a80178ac6014a00ac001003211ec63e8a0718fe1bec2288c770cf218ac63f8019140e0bec0009131107a20ec3a0903f0e560ee416281428017000400c847b18fa15642b290a30dae29844a9858518da04ac0054013800200545de8b310026009c63d4015802a34dc0008084802b22bc38d8cf50aca05ca009c01307062cc2009c019004e28a463d800107122ef2007c013001e2c92009c00117660e1c682871b115e15940bb8ce880231c6c0b2814c801f000400c8a1f004e31bc1c48bb2801b00045df8a2b070a2cca004cf0d11b2101a003c00104220042002c7410589000e5128a2913d6281c5138a2d077e22a2000c007066e0004001800d0db61c7c1aa8027137e02ac12890b1024610fc4e14001800e006400180090002001400a8f27001e1c7c5538dc906a610ac8d68170801f000c0028007066e00047938a9105020d52000c0130012001c00c8005002a0c94001870b216a003422a8825001e0a241b280e300020a82007c71f0e160cdc833837902aa2c2c870808e801b000c3858007066e004c00480051522003409190b50256006422a80870261003619b821d08960562002c0070026001485a812b0309000e00390b5000e000c00c8027001e01040078003001a0c62007c3e3000d000e0078013000e04640014015845a2092009d0b3000d003e003800d0012006400290b3025604dc00b8395053900360038707003242cc03188248013009c003c00911e6001c00a800d002615dc007400d800a00244798007002a006c00685610436003c2bc80f88037014407d401583c2002600380150012006c52b40158e0e428c00480070ac60052004c1d30011006e2ba800e8027275c51f400f80923672004c943000e078c00989ac800f00240068007001e156c0a5813f1bb9003e0078009000e15640164017800a08ba007c1e1000f0034004800f000e088c014801b013e005c01a401b801e00340048007044600a400d87cf014e040a00dc223061e006c010828f002e00ba00dc23b0e1a092c018848f0571001e00280090036429c003803a8037006c003c009002e019c007870f000a001c0e980251581001e004801700ce001a007c00d0012003c3e790ad014e351400b82230066027c01acb7f00e100ce85687cf014e00da018c6e90e3a17341cd8919016500962be8042801f0014007808b001200148578555007500863868032801f002485680051bc62a1c00b8066801300340048313001e008411180e5012e00a2010ca5d000a01ac004815b0019003e0048a5d001a00840078a5d000a0754117400f801e00240068a5d004300d4072400f94ba013a004c021001e003401887cf00b200241118029227a078401c873480430164006803104460024014913d03c21f3c01c89e8801f003402c81e100621f3c00480210002088c014913d0266) (ReplayFast.packedGroup 2 0x1a001400380030e3a001432e8001042223a4005400580120064013800480130004599800907c100364578a6f002d002e00080e080130d240018009001609741c980130019002e0088001000627ac00780ef00150046001800906920e1c008800d1446005438d40118006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44934 : (runProg 6 (evenMask 217) (s44934,get4 s44934 0) p44934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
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
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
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
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h64 h69 h76 h80 h87 h94 h100 h109 h116 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s44934 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3729,(R Z7728 u116 116),(R u1 Z4 1)⟩,⟨Z864,Z5110,Z864,Z864⟩,⟨(R u65 Z1700 65),Z5490,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,Z5866,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4142 u36 36) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z988 28),Z5209,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1951,Z5598,Z1951,Z1951⟩,⟨Z2839,Z6220,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z422 65),Z4910,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1200,(R Z5326 u127 127),Z1200,Z1200⟩,⟨(R Z2160 u58 58),(R (R Z5675 u36 36) u100 100),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3034 57),Z6620,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z628,Z5010,Z628,Z628⟩,⟨Z1393,Z5415,Z1393,Z1393⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5769,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3445,Z7045,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3789,(R Z7838 u116 116),(R u65 Z23 65)⟩,⟨Z902,(R (R (R Z5130 u36 36) u100 100) u109 109),Z902,Z902⟩,⟨(R Z1759 u100 100),Z5512,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2665,Z6004,Z2665,Z2665⟩⟩,⟨⟨(R Z294 u69 69),Z4318,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1044,Z5243,Z1044,Z1044⟩,⟨(R u7 Z1990 7),Z5618,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2878,Z6292,Z2878,Z2878⟩⟩,⟨⟨Z476,(R (R Z4940 u36 36) u100 100),Z476,Z476⟩,⟨Z1228,(R (R Z5352 u36 36) u100 100),Z1228,Z1228⟩,⟨Z2210,(R (R (R Z5692 u36 36) u100 100) u127 127),Z2210,Z2210⟩,⟨(R u126 Z3197 126),(R Z6694 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5034 u109 109),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5435 u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2427,(R Z5790 u109 109),Z2427,Z2427⟩,⟨Z3524,Z7180,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z938,Z5161,Z938,Z938⟩,⟨Z1808,Z5549,Z1808,Z1808⟩,⟨Z2719,Z6068,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z317 7),Z4406,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,Z5278,Z1082,Z1082⟩,⟨Z2024,Z5639,Z2024,Z2024⟩,⟨(R u57 Z2939 57),Z6432,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4960,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1276 121),(R Z5374 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2240,Z5712,Z2240,Z2240⟩,⟨Z3325,Z6884,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z749 71),(R Z5065 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1564,(R (R (R Z5453 u36 36) u100 100) u127 127),Z1564,Z1564⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5820 u109 109),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3606,Z7388,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3882,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z972 28),Z5187,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1898,Z5581,Z1898,Z1898⟩,⟨(R u126 Z2806 126),Z6144,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4630 u109 109),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u7 Z1132 7),Z5305,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2081 u100 100),(R (R Z5658 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2962 121),Z6508,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4989,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u28 Z1347 28),(R Z5395 u109 109),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u76 Z2281 76),Z5735,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3384,(R Z6915 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z5084,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5472 u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z5837 u109 109) u127 127),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3647,Z7557,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3739,Z7788,(R u1 Z10 1)⟩,⟨Z879,Z5116,Z879,Z879⟩,⟨Z1706,Z5495,Z1706,Z1706⟩,⟨Z2651,(R Z5870 u127 127),Z2651,Z2651⟩⟩,⟨⟨Z259,Z4201,Z259,Z259⟩,⟨Z999,Z5218,Z999,Z999⟩,⟨Z1963,Z5606,Z1963,Z1963⟩,⟨Z2850,Z6240,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z430 65),Z4915,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1206,Z5336,Z1206,Z1206⟩,⟨(R Z2183 u110 110),(R (R (R Z5680 u36 36) u100 100) u109 109),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z3058 121),Z6644,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z5015,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u28 Z1399 28),Z5420,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2401,(R Z5773 u127 127),Z2401,Z2401⟩,⟨Z3488,(R Z7126 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,(R Z7844 u116 116),(R u65 Z31 65)⟩,⟨Z906,(R (R Z5135 u36 36) u100 100),Z906,Z906⟩,⟨Z1763,Z5519,Z1763,Z1763⟩,⟨Z2671,Z6020,Z2671,Z2671⟩⟩,⟨⟨(R Z298 u69 69),Z4330,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1054,(R (R Z5248 u36 36) u100 100),Z1054,Z1054⟩,⟨(R u7 Z1996 7),(R Z5625 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2897,Z6368,Z2897,Z2897⟩⟩,⟨⟨(R u76 Z481 76),Z4945,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1232 u87 87),(R (R Z5356 u36 36) u100 100),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2223,(R (R (R Z5697 u36 36) u100 100) u127 127),Z2223,Z2223⟩,⟨(R (R Z3232 u61 61) u64 64),Z6708,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z5038,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1484,Z5439,Z1484,Z1484⟩,⟨(R Z2449 u109 109),(R (R Z5795 u109 109) u127 127),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3547,Z7262,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3837,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,(R Z5167 u109 109),Z943,Z943⟩,⟨(R Z1816 u100 100),(R Z5559 u109 109),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6084,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),Z4462,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1103,(R Z5285 u109 109),Z1103,Z1103⟩,⟨(R Z2052 u36 36),Z5645,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2949 121),Z6448,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4966,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1288,Z5379,Z1288,Z1288⟩,⟨Z2245,(R Z5717 u109 109),Z2245,Z2245⟩,⟨Z3351,Z6889,Z3351,Z3351⟩⟩,⟨⟨(R u80 Z788 80),Z5070,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1571,Z5457,Z1571,Z1571⟩,⟨(R u57 Z2518 57),(R Z5824 u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3611,(R Z7397 u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3886,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,(R Z5191 u127 127),Z976,Z976⟩,⟨(R Z1918 u109 109),(R Z5586 u127 127),(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨(R u126 Z2813 126),Z6160,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4646 u109 109) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),(R Z5311 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2093 57),(R (R Z5663 u36 36) u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6524,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z599,(R (R (R Z4994 u36 36) u100 100) u109 109),Z599,Z599⟩,⟨Z1359,Z5399,Z1359,Z1359⟩,⟨(R u46 Z2296 46),(R Z5746 u127 127),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3390,Z6978,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z817 1),Z5089,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5477,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2586 u54 54) u58 58),Z5845,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3665,(R Z7586 u116 116),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3763,(R Z7806 u116 116),(R u1 Z14 1)⟩,⟨Z887,Z5120,Z887,Z887⟩,⟨(R Z1735 u36 36),(R Z5502 u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2657,Z5960,Z2657,Z2657⟩⟩,⟨⟨Z270,(R Z4250 u127 127),Z270,Z270⟩,⟨(R (R Z1018 u92 92) u116 116),Z5224,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R Z1974 u110 110),Z5610,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2857,Z6260,Z2857,Z2857⟩⟩,⟨⟨Z459,Z4926,Z459,Z459⟩,⟨Z1220,Z5342,Z1220,Z1220⟩,⟨(R Z2188 u110 110),(R (R (R Z5684 u36 36) u100 100) u109 109),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u28 Z3081 28),Z6660,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z652,(R Z5020 u127 127),Z652,Z652⟩,⟨(R u28 Z1407 28),Z5426,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2408,Z5781,Z2408,Z2408⟩,⟨Z3501,Z7148,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3818,(R Z7851 u116 116),Z35⟩,⟨Z910,(R Z5140 u109 109),Z910,Z910⟩,⟨(R Z1787 u36 36),(R (R Z5527 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2679,Z6030,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z305 7),Z4353,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1071 u87 87),(R (R Z5254 u36 36) u100 100),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨(R u71 Z2012 71),(R Z5630 u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6386,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z485,Z4950,Z485,Z485⟩,⟨(R u57 Z1242 57),(R (R Z5360 u36 36) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2230,(R (R (R Z5701 u36 36) u100 100) u127 127),Z2230,Z2230⟩,⟨Z3317,Z6795,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5044,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1496 u94 94),(R (R Z5444 u36 36) u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5801 u127 127),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3564,(R Z7285 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z958,(R (R Z5171 u109 109) u127 127),Z958,Z958⟩,⟨Z1876,(R Z5563 u109 109),Z1876,Z1876⟩,⟨Z2761,(R Z6096 u116 116),Z2761,Z2761⟩⟩,⟨⟨Z334,(R (R Z4494 u36 36) u100 100),Z334,Z334⟩,⟨Z1114,(R (R Z5291 u109 109) u127 127),Z1114,Z1114⟩,⟨Z2058,(R Z5649 u127 127),Z2058,Z2058⟩,⟨(R u121 Z2954 121),Z6468,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z545,(R Z4978 u127 127),Z545,Z545⟩,⟨Z1322,Z5383,Z1322,Z1322⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z5726 u109 109),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3357,Z6894,Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z5075,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1579,(R Z5463 u127 127),Z1579,Z1579⟩,⟨(R u121 Z2542 121),(R Z5828 u109 109),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3619,(R Z7510 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4074 u36 36) u100 100),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z980,(R (R Z5196 u36 36) u100 100),Z980,Z980⟩,⟨(R (R Z1922 u69 69) u109 109),(R (R (R Z5590 u36 36) u100 100) u109 109),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨Z2821,Z6184,Z2821,Z2821⟩⟩,⟨⟨(R u71 Z370 71),Z4709,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1148 7),(R (R Z5315 u36 36) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),(R (R Z5667 u36 36) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),Z6576,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z609,(R (R Z4999 u36 36) u100 100),Z609,Z609⟩,⟨Z1385,Z5404,Z1385,Z1385⟩,⟨Z2310,(R Z5761 u109 109),Z2310,Z2310⟩,⟨Z3422,Z7001,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z845 65),Z5093,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R Z5482 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2608 u116 116),(R Z5849 u127 127),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3689,Z7659,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,Z7814,(R u1 Z18 1)⟩,⟨Z895,(R Z5126 u127 127),Z895,Z895⟩,⟨Z1755,(R Z5507 u127 127),Z1755,Z1755⟩,⟨(R Z2661 u116 116),Z5980,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z290,Z4274,Z290,Z290⟩,⟨Z1023,(R (R Z5235 u36 36) u100 100),Z1023,Z1023⟩,⟨(R u7 Z1981 7),Z5614,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2874 u87 87),Z6276,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R u76 Z469 76),Z4931,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1224,Z5346,Z1224,Z1224⟩,⟨Z2198,(R (R Z5688 u36 36) u100 100),Z2198,Z2198⟩,⟨(R (R Z3120 u92 92) u128 128),Z6680,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u80 Z679 80),(R Z5029 u109 109),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u28 (R Z1419 u12 12) 28),(R (R Z5431 u36 36) u100 100),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2415,(R Z5785 u127 127),Z2415,Z2415⟩,⟨Z3517,Z7164,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z914,Z5150,Z914,Z914⟩,⟨Z1791,Z5537,Z1791,Z1791⟩,⟨(R Z2689 u36 36),Z6048,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4367 u127 127),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R Z1075 u69 69) u87 87),(R Z5267 u127 127),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u71 Z2019 71),Z5634,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6408,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R Z514 u12 12),Z4955,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1268 121),(R Z5365 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2236,(R (R (R Z5706 u36 36) u100 100) u127 127),Z2236,Z2236⟩,⟨Z3321,(R Z6837 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z742 71),Z5057,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1553,(R (R Z5448 u36 36) u100 100),Z1553,Z1553⟩,⟨Z2485,(R Z5815 u127 127),Z2485,Z2485⟩,⟨Z3589,Z7362,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z968 u87 87),Z5181,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1893,(R Z5576 u127 127),Z1893,Z1893⟩,⟨Z2770,Z6120,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z340 7),Z4526,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1124 u94 94),Z5299,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2071,(R (R Z5653 u36 36) u100 100),Z2071,Z2071⟩,⟨(R u121 Z2958 121),Z6484,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4982,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5391 u109 109),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2274,(R (R Z5731 u109 109) u127 127),Z2274,Z2274⟩,⟨Z3375,Z6898,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z799 80),Z5079,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1591,Z5468,Z1591,Z1591⟩,⟨(R u121 Z2550 121),(R Z5832 u109 109),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3635,Z7535,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4123,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u28 Z984 28),Z5204,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u46 Z1926 46),(R (R Z5594 u36 36) u100 100),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2830,Z6204,Z2830,Z2830⟩⟩,⟨⟨(R u1 Z398 1),Z4906,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1193,Z5320,Z1193,Z1193⟩,⟨(R Z2131 u109 109),(R (R (R Z5671 u36 36) u100 100) u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z3030 57),Z6592,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z623,Z5005,Z623,Z623⟩,⟨(R Z1389 u92 92),Z5410,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5765 u109 109),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3428,Z7028,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z853 65),(R Z5101 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1692 65),(R Z5486 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,(R Z5859 u127 127),Z2613,Z2613⟩,⟨Z3708,(R Z7685 u116 116),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3732,Z7729,(R u1 Z5 1)⟩,⟨Z873,Z5111,Z873,Z873⟩,⟨(R u65 Z1701 65),Z5491,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2634,(R Z5867 u127 127),Z2634,Z2634⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4174,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z989,(R (R Z5210 u36 36) u100 100),Z989,Z989⟩,⟨Z1954,(R Z5600 u109 109),Z1954,Z1954⟩,⟨Z2842,Z6224,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z424 65),Z4911,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1203,Z5327,Z1203,Z1203⟩,⟨Z2164,(R (R Z5676 u36 36) u100 100),Z2164,Z2164⟩,⟨(R u121 Z3046 121),Z6628,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z631,(R Z5011 u127 127),Z631,Z631⟩,⟨(R u28 Z1395 28),(R Z5417 u127 127),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5770,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3446,(R Z7051 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3793,(R Z7840 u116 116),(R u65 Z25 65)⟩,⟨Z903,(R (R Z5131 u36 36) u100 100),Z903,Z903⟩,⟨(R Z1760 u100 100),(R Z5513 u109 109),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2667,Z6008,Z2667,Z2667⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4321 u36 36) u100 100),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1046,Z5245,Z1046,Z1046⟩,⟨(R u7 Z1992 7),Z5620,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2884,Z6352,Z2884,Z2884⟩⟩,⟨⟨(R u76 Z478 76),Z4941,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1229 u87 87),(R (R Z5353 u36 36) u100 100),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2212,(R (R Z5693 u36 36) u100 100),Z2212,Z2212⟩,⟨(R u126 Z3204 126),(R Z6696 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z705,(R (R Z5035 u109 109) u127 127),Z705,Z705⟩,⟨(R (R Z1470 u30 30) u61 61),Z5436,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2432,(R Z5791 u109 109),Z2432,Z2432⟩,⟨Z3528,Z7185,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z940,Z5163,Z940,Z940⟩,⟨(R Z1813 u100 100),(R Z5550 u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2735,Z6072,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z319 71),Z4407,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,Z5281,Z1088,Z1088⟩,⟨Z2030,Z5641,Z2030,Z2030⟩,⟨(R u57 Z2945 57),Z6436,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z519,Z4962,Z519,Z519⟩,⟨(R u121 Z1277 121),Z5375,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2241,Z5714,Z2241,Z2241⟩,⟨Z3326,Z6885,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z751 71),Z5066,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1566,Z5454,Z1566,Z1566⟩,⟨Z2507,(R Z5821 u109 109),Z2507,Z2507⟩,⟨Z3608,Z7389,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3883,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,Z5188,Z973,Z973⟩,⟨Z1900,Z5582,Z1900,Z1900⟩,⟨(R u126 Z2807 126),Z6148,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4633 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),Z5307,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,(R (R Z5660 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u121 Z2963 121),Z6512,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4990 u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 Z1349 28),(R (R Z5396 u109 109) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u76 Z2284 76),Z5736,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3385,Z6928,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z804 80),Z5086,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5473 u109 109),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5841,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3649,Z7561,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3750,Z7791,(R u1 Z11 1)⟩,⟨Z882,Z5117,Z882,Z882⟩,⟨Z1712,Z5499,Z1712,Z1712⟩,⟨Z2652,(R Z5871 u127 127),Z2652,Z2652⟩⟩,⟨⟨Z267,(R Z4221 u109 109),Z267,Z267⟩,⟨Z1002,(R Z5221 u127 127),Z1002,Z1002⟩,⟨Z1969,(R Z5607 u127 127),Z1969,Z1969⟩,⟨Z2851,Z6244,Z2851,Z2851⟩⟩,⟨⟨(R u65 Z431 65),Z4916,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1207,Z5338,Z1207,Z1207⟩,⟨(R Z2185 u110 110),(R (R (R Z5681 u36 36) u100 100) u109 109),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z3059 121),(R Z6648 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z5016,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u28 Z1401 28),Z5422,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2402,Z5777,Z2402,Z2402⟩,⟨Z3489,Z7137,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3803,Z7845,(R u65 Z32 65)⟩,⟨Z907,(R (R Z5136 u36 36) u100 100),Z907,Z907⟩,⟨(R Z1764 u100 100),(R Z5520 u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2673,(R Z6022 u116 116),Z2673,Z2673⟩⟩,⟨⟨(R u7 Z302 7),Z4334,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1056,(R (R (R Z5250 u36 36) u100 100) u109 109),Z1056,Z1056⟩,⟨(R u7 Z1997 7),(R Z5626 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6376,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z482 76),Z4946,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1233 u87 87),(R (R Z5357 u36 36) u100 100),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2224,(R (R Z5698 u36 36) u100 100),Z2224,Z2224⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6712 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z5039,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1487,Z5441,Z1487,Z1487⟩,⟨(R (R Z2450 u109 109) u127 127),Z5797,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3550,(R Z7270 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z945,(R Z5168 u109 109),Z945,Z945⟩,⟨Z1817,(R Z5560 u109 109),Z1817,Z1817⟩,⟨(R (R Z2744 u54 54) u61 61),Z6088,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4474 u36 36) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1105,(R Z5287 u109 109),Z1105,Z1105⟩,⟨(R Z2053 u36 36),(R Z5646 u127 127),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2950 121),Z6452,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 Z529 76),Z4969,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u28 Z1290 28),Z5380,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2248,Z5718,Z2248,Z2248⟩,⟨Z3352,Z6890,Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z5071,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1574,Z5459,Z1574,Z1574⟩,⟨(R u121 Z2535 121),(R Z5825 u109 109),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3613,Z7490,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4050,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z977,(R Z5192 u127 127),Z977,Z977⟩,⟨(R (R Z1919 u69 69) u109 109),(R (R Z5587 u36 36) u100 100),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R u126 Z2815 126),Z6168,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4666,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1143 7),(R Z5312 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),(R (R (R Z5664 u36 36) u100 100) u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6528 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z602,(R (R Z4995 u36 36) u100 100),Z602,Z602⟩,⟨Z1378,Z5400,Z1378,Z1378⟩,⟨(R u46 Z2297 46),(R Z5753 u109 109),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3412,(R Z6980 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5090 u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u80 Z1640 80),Z5479,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2596,(R Z5846 u127 127),Z2596,Z2596⟩,⟨Z3666,(R Z7628 u116 116),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3775,Z7808,(R u1 Z15 1)⟩,⟨Z891,Z5121,Z891,Z891⟩,⟨Z1743,Z5503,Z1743,Z1743⟩,⟨Z2658,Z5964,Z2658,Z2658⟩⟩,⟨⟨Z271,Z4254,Z271,Z271⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5227 u109 109),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R Z1975 u110 110),Z5611,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2863,Z6264,Z2863,Z2863⟩⟩,⟨⟨(R Z461 u12 12),Z4927,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1221,Z5343,Z1221,Z1221⟩,⟨Z2189,(R (R (R Z5685 u36 36) u100 100) u109 109),Z2189,Z2189⟩,⟨(R u28 Z3091 28),Z6664,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z657,(R Z5021 u109 109),Z657,Z657⟩,⟨(R u28 Z1409 28),Z5427,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2411,(R Z5782 u127 127),Z2411,Z2411⟩,⟨Z3503,(R Z7150 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3821,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z911,Z5141,Z911,Z911⟩,⟨(R Z1788 u36 36),(R (R Z5528 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2681,Z6032,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z306 7),Z4354,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1072 u69 69) u87 87),(R (R Z5255 u36 36) u100 100),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u71 Z2013 71),(R (R Z5631 u109 109) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2914,Z6392,Z2914,Z2914⟩⟩,⟨⟨Z486,Z4952,Z486,Z486⟩,⟨(R u57 Z1248 57),(R (R Z5361 u36 36) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2233,(R (R Z5702 u36 36) u100 100),Z2233,Z2233⟩,⟨Z3318,(R Z6804 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5045,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1497 u94 94),(R (R Z5445 u36 36) u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2454,(R Z5810 u127 127),Z2454,Z2454⟩,⟨Z3581,(R Z7290 u116 116),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z964 u87 87),Z5173,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1879,(R Z5564 u109 109),Z1879,Z1879⟩,⟨Z2764,Z6100,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4502 u36 36) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1115,Z5295,Z1115,Z1115⟩,⟨Z2059,Z5650,Z2059,Z2059⟩,⟨(R u121 Z2955 121),Z6472,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z4979 u36 36) u100 100),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5385,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2269,(R Z5727 u109 109),Z2269,Z2269⟩,⟨Z3359,Z6895,Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R Z5076 u36 36) u100 100),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1580,(R Z5465 u109 109),Z1580,Z1580⟩,⟨(R u121 Z2544 121),(R Z5829 u109 109),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3620,Z7518,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4098,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u28 Z981 28),(R Z5200 u109 109),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z1923 u69 69) u109 109),(R (R Z5591 u36 36) u100 100),(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨Z2825,Z6188,Z2825,Z2825⟩⟩,⟨⟨Z387,(R Z4718 u127 127),Z387,Z387⟩,⟨(R u7 Z1149 7),Z5316,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),(R (R Z5668 u36 36) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3021 57),Z6580,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z615,(R (R Z5000 u36 36) u100 100),Z615,Z615⟩,⟨Z1386,Z5405,Z1386,Z1386⟩,⟨(R Z2321 u61 61),(R Z5762 u109 109),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3424,Z7012,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z847 65),Z5095,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),(R Z5483 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2610 u116 116),Z5850,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3690,(R Z7665 u116 116),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3784,(R Z7817 u116 116),(R u65 Z19 65)⟩,⟨Z897,(R (R Z5127 u36 36) u100 100),Z897,Z897⟩,⟨Z1756,(R Z5508 u127 127),Z1756,Z1756⟩,⟨(R Z2662 u116 116),Z5984,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z291,(R Z4282 u109 109),Z291,Z291⟩,⟨Z1025,Z5237,Z1025,Z1025⟩,⟨(R u7 Z1984 7),Z5615,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2875 u87 87) u127 127),Z6280,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨(R u76 Z470 76),Z4933,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1225,Z5348,Z1225,Z1225⟩,⟨Z2200,(R (R Z5689 u36 36) u100 100),Z2200,Z2200⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),(R Z6684 u116 116),(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u80 Z680 80),(R Z5031 u109 109),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1447,Z5432,Z1447,Z1447⟩,⟨Z2417,(R Z5787 u127 127),Z2417,Z2417⟩,⟨Z3519,Z7167,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z915,Z5151,Z915,Z915⟩,⟨Z1802,Z5538,Z1802,Z1802⟩,⟨(R Z2690 u36 36),Z6052,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u7 Z314 7),Z4369,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,(R Z5269 u109 109),Z1076,Z1076⟩,⟨(R u71 Z2021 71),Z5635,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2928 u128 128),Z6416,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R Z515 u12 12),Z4956,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1270 121),Z5366,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2237,(R (R (R Z5707 u36 36) u100 100) u127 127),Z2237,Z2237⟩,⟨Z3322,Z6852,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z745 71),Z5059,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1554,(R (R Z5449 u36 36) u100 100),Z1554,Z1554⟩,⟨(R u80 Z2487 80),(R Z5817 u109 109),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3591,Z7367,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z87,Z3875,Z87,Z87⟩,⟨(R Z969 u87 87),Z5183,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1894,Z5577,Z1894,Z1894⟩,⟨Z2771,Z6124,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z341 7),Z4582,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1126 u94 94),Z5301,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2072,(R (R (R Z5655 u36 36) u100 100) u109 109),Z2072,Z2072⟩,⟨(R u121 Z2959 121),(R Z6488 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4983 u109 109),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1341,(R Z5392 u109 109),Z1341,Z1341⟩,⟨(R u76 Z2275 76),Z5732,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3378,(R Z6899 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u80 Z800 80),(R Z5080 u109 109),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1600 u87 87),Z5469,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u121 Z2551 121),(R Z5833 u109 109),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3642,Z7538,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4130,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u28 Z985 28),Z5206,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1928,(R (R Z5595 u36 36) u100 100),Z1928,Z1928⟩,⟨Z2832,Z6208,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z415 65),Z4907,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1195,Z5321,Z1195,Z1195⟩,⟨Z2136,(R (R (R Z5672 u36 36) u100 100) u109 109),Z2136,Z2136⟩,⟨(R u57 Z3031 57),(R Z6596 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z624,Z5006,Z624,Z624⟩,⟨(R Z1390 u92 92),(R Z5411 u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5766 u109 109),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3430,Z7031,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5103 u36 36) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),(R (R Z5487 u109 109) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2619,Z5863,Z2619,Z2619⟩,⟨Z3716,Z7708,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,(R Z7730 u116 116),(R u1 Z6 1)⟩,⟨Z875,Z5112,Z875,Z875⟩,⟨(R u65 Z1703 65),Z5492,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,(R Z5868 u127 127),Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4182,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z990 28),(R Z5214 u109 109),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1956,Z5601,Z1956,Z1956⟩,⟨Z2848,(R Z6228 u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z427 65),(R Z4913 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1204,(R (R Z5328 u36 36) u100 100),Z1204,Z1204⟩,⟨Z2171,(R (R Z5678 u36 36) u100 100),Z2171,Z2171⟩,⟨(R u121 Z3047 121),Z6632,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z637,(R Z5013 u109 109),Z637,Z637⟩,⟨(R u28 Z1396 28),Z5418,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5771,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3447,Z7091,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3795,(R Z7842 u116 116),(R u65 Z26 65)⟩,⟨Z904,(R (R Z5132 u36 36) u100 100),Z904,Z904⟩,⟨(R Z1761 u100 100),Z5514,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2668,Z6012,Z2668,Z2668⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4322 u36 36) u100 100),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1047,(R Z5246 u127 127),Z1047,Z1047⟩,⟨(R u7 Z1993 7),Z5623,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2885,Z6356,Z2885,Z2885⟩⟩,⟨⟨(R u76 Z479 76),Z4942,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1230 u87 87),(R (R Z5354 u36 36) u100 100),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨Z2217,(R (R Z5695 u36 36) u100 100),Z2217,Z2217⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6700,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z5036,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5437,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2434,(R Z5792 u109 109),Z2434,Z2434⟩,⟨Z3545,(R Z7186 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z941,(R Z5164 u127 127),Z941,Z941⟩,⟨(R Z1814 u100 100),(R Z5551 u109 109),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2738,Z6076,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4422 u36 36) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5283,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2038,Z5643,Z2038,Z2038⟩,⟨(R u57 Z2946 57),Z6440,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z522 76),Z4964,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1279 121),Z5376,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,Z5715,Z2242,Z2242⟩,⟨Z3328,Z6887,Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z5068,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1568,Z5455,Z1568,Z1568⟩,⟨(R u57 Z2509 57),(R (R Z5822 u109 109) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3609,Z7392,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3884,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z974,(R Z5189 u127 127),Z974,Z974⟩,⟨Z1903,(R Z5583 u127 127),Z1903,Z1903⟩,⟨(R u126 Z2809 126),Z6152,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4634 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1137 7),(R Z5309 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),(R (R Z5661 u36 36) u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2964 121),Z6516,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R Z4991 u36 36) u100 100),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1352,Z5397,Z1352,Z1352⟩,⟨(R u76 Z2287 76),(R Z5737 u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3386,Z6955,Z3386,Z3386⟩⟩,⟨⟨Z811,(R Z5087 u127 127),Z811,Z811⟩,⟨Z1606,Z5474,Z1606,Z1606⟩,⟨(R Z2584 u58 58),Z5843,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3651,(R Z7562 u116 116),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3754,(R Z7792 u116 116),(R u1 Z12 1)⟩,⟨Z884,Z5118,Z884,Z884⟩,⟨Z1729,Z5500,Z1729,Z1729⟩,⟨Z2655,(R Z5872 u127 127),Z2655,Z2655⟩⟩,⟨⟨Z268,(R Z4222 u109 109),Z268,Z268⟩,⟨Z1008,Z5222,Z1008,Z1008⟩,⟨(R Z1971 u110 110),Z5608,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2852,Z6248,Z2852,Z2852⟩⟩,⟨⟨Z436,Z4919,Z436,Z436⟩,⟨Z1208,(R (R Z5340 u36 36) u100 100),Z1208,Z1208⟩,⟨Z2186,(R (R (R Z5682 u36 36) u100 100) u109 109),Z2186,Z2186⟩,⟨(R u121 Z3060 121),Z6652,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5018,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u28 Z1403 28),(R Z5423 u109 109),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2404,Z5779,Z2404,Z2404⟩,⟨Z3498,Z7144,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3805,Z7847,(R u65 Z33 65)⟩,⟨Z908,(R (R (R Z5137 u36 36) u100 100) u127 127),Z908,Z908⟩,⟨Z1765,(R (R Z5523 u36 36) u100 100),Z1765,Z1765⟩,⟨Z2675,(R Z6024 u116 116),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z303 7),(R Z4338 u109 109),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1058,(R (R Z5252 u36 36) u100 100),Z1058,Z1058⟩,⟨(R u71 Z2007 71),(R Z5627 u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6380,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z483,Z4947,Z483,Z483⟩,⟨Z1235,(R (R Z5358 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2226,(R (R Z5699 u36 36) u100 100),Z2226,Z2226⟩,⟨(R (R Z3234 u61 61) u64 64),Z6713,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z5040,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1490,(R Z5442 u127 127),Z1490,Z1490⟩,⟨(R (R Z2451 u109 109) u127 127),Z5798,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3551,(R Z7281 u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z947,(R Z5169 u109 109),Z947,Z947⟩,⟨Z1871,(R Z5561 u109 109),Z1871,Z1871⟩,⟨Z2757,Z6092,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4478 u36 36) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1106,(R Z5288 u109 109),Z1106,Z1106⟩,⟨Z2054,Z5647,Z2054,Z2054⟩,⟨(R u121 Z2952 121),Z6460,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z535,(R Z4971 u109 109),Z535,Z535⟩,⟨(R u28 Z1302 28),(R Z5381 u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2254,(R Z5724 u127 127),Z2254,Z2254⟩,⟨Z3353,Z6892,Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z5072 u127 127),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1577,Z5460,Z1577,Z1577⟩,⟨(R u121 Z2538 121),(R Z5826 u109 109),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3614,(R Z7499 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z141,Z4058,Z141,Z141⟩,⟨(R u28 Z978 28),Z5193,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1920 u69 69),(R (R Z5588 u36 36) u100 100),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u126 Z2816 126),Z6172,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4706 u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u7 Z1145 7),Z5313,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2099 57),(R (R Z5665 u36 36) u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6532,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z605,(R (R Z4996 u36 36) u100 100),Z605,Z605⟩,⟨Z1381,Z5401,Z1381,Z1381⟩,⟨(R u46 Z2299 46),Z5754,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3413,Z6988,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z840 65),Z5091,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5480 u127 127),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2605,Z5847,Z2605,Z2605⟩,⟨Z3668,Z7639,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3776,Z7812,(R u1 Z16 1)⟩,⟨Z892,Z5123,Z892,Z892⟩,⟨Z1744,Z5504,Z1744,Z1744⟩,⟨Z2659,Z5968,Z2659,Z2659⟩⟩,⟨⟨Z287,Z4262,Z287,Z287⟩,⟨(R (R Z1021 u92 92) u116 116),Z5231,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R Z1976 u110 110),Z5612,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2872 u127 127),Z6268,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4929 u109 109),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1222,(R Z5344 u109 109),Z1222,Z1222⟩,⟨Z2194,(R (R (R (R Z5686 u36 36) u100 100) u109 109) u127 127),Z2194,Z2194⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6668 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u46 Z659 46),Z5022,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u28 Z1412 28),Z5429,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2412,Z5783,Z2412,Z2412⟩,⟨Z3505,Z7158,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z912,Z5146,Z912,Z912⟩,⟨(R Z1789 u36 36),(R (R (R Z5531 u36 36) u100 100) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2684,Z6036,Z2684,Z2684⟩⟩,⟨⟨(R u7 Z308 7),Z4355,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1073 u69 69) u87 87),(R (R Z5256 u36 36) u100 100),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u71 Z2016 71),Z5632,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2920,Z6400,Z2920,Z2920⟩⟩,⟨⟨Z491,Z4953,Z491,Z491⟩,⟨(R u57 Z1254 57),(R (R (R Z5362 u36 36) u100 100) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2234,(R (R (R Z5704 u36 36) u100 100) u127 127),Z2234,Z2234⟩,⟨Z3319,Z6807,Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5047,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1498 u94 94),(R (R (R Z5446 u36 36) u100 100) u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u46 Z2456 46),Z5812,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3585,(R Z7292 u116 116),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z966 u87 87),Z5174,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1885,(R (R Z5565 u109 109) u127 127),Z1885,Z1885⟩,⟨Z2766,Z6104,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4506 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1121,Z5296,Z1121,Z1121⟩,⟨Z2064,(R Z5651 u127 127),Z2064,Z2064⟩,⟨(R u121 Z2956 121),Z6476,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4980,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5389 u127 127),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2271,(R Z5728 u109 109),Z2271,Z2271⟩,⟨Z3372,Z6896,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z5077,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1582,Z5466,Z1582,Z1582⟩,⟨(R u121 Z2547 121),(R Z5830 u109 109),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3632,(R Z7520 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4114,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z982,Z5201,Z982,Z982⟩,⟨Z1924,(R (R Z5592 u36 36) u100 100),Z1924,Z1924⟩,⟨Z2826,Z6192,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z389 1),Z4904,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,Z5317,Z1182,Z1182⟩,⟨(R u121 Z2123 121),(R (R Z5669 u36 36) u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3022 57),Z6584,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z620,Z5002,Z620,Z620⟩,⟨Z1387,Z5406,Z1387,Z1387⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5763 u109 109),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3425,Z7023,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z849 65),Z5098,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),(R Z5484 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2611,(R Z5851 u127 127),Z2611,Z2611⟩,⟨Z3691,Z7682,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3786,(R Z7832 u116 116),(R u65 Z21 65)⟩,⟨Z899,(R (R Z5128 u36 36) u100 100),Z899,Z899⟩,⟨Z1757,(R (R Z5509 u36 36) u100 100),Z1757,Z1757⟩,⟨(R Z2663 u116 116),Z5988,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z292,Z4306,Z292,Z292⟩,⟨Z1032,(R Z5239 u109 109),Z1032,Z1032⟩,⟨(R u7 Z1986 7),(R Z5616 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6284,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨Z472,Z4937,Z472,Z472⟩,⟨Z1226,Z5350,Z1226,Z1226⟩,⟨Z2206,(R (R Z5690 u36 36) u100 100),Z2206,Z2206⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6688,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z683,(R Z5032 u109 109),Z683,Z683⟩,⟨Z1458,Z5433,Z1458,Z1458⟩,⟨Z2425,(R Z5788 u127 127),Z2425,Z2425⟩,⟨Z3521,(R Z7168 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3827,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z916,Z5153,Z916,Z916⟩,⟨Z1803,(R Z5541 u127 127),Z1803,Z1803⟩,⟨(R Z2691 u36 36),Z6056,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4390 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,Z5270,Z1077,Z1077⟩,⟨(R u71 Z2022 71),Z5636,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6424,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R Z516 u12 12),Z4957,(R Z516 u12 12),(R Z516 u12 12)⟩,⟨(R u121 Z1271 121),Z5371,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2238,Z5710,Z2238,Z2238⟩,⟨Z3323,Z6878,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5061 u36 36) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1557,(R (R Z5451 u36 36) u100 100),Z1557,Z1557⟩,⟨(R u80 Z2489 80),(R Z5818 u109 109),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3594,Z7373,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3880,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z970,Z5184,Z970,Z970⟩,⟨Z1895,Z5578,Z1895,Z1895⟩,⟨(R u126 Z2800 126),Z6128,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4603,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1127 u94 94),Z5303,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2076,(R (R Z5656 u36 36) u100 100),Z2076,Z2076⟩,⟨(R u121 Z2960 121),Z6492,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z581 76),Z4984,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1343 28),(R Z5393 u109 109),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u76 Z2278 76),Z5733,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3380,Z6900,Z3380,Z3380⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z5081,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R (R Z1601 u87 87) u127 127),Z5470,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2560,(R (R Z5834 u109 109) u127 127),Z2560,Z2560⟩,⟨Z3644,Z7542,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4138,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z986,(R Z5207 u127 127),Z986,Z986⟩,⟨Z1931,(R (R Z5596 u36 36) u100 100),Z1931,Z1931⟩,⟨Z2833,Z6212,Z2833,Z2833⟩⟩,⟨⟨(R u65 Z418 65),Z4908,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1197,Z5323,Z1197,Z1197⟩,⟨Z2151,(R (R Z5673 u36 36) u100 100),Z2151,Z2151⟩,⟨(R u57 Z3032 57),Z6600,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z625,Z5007,Z625,Z625⟩,⟨(R Z1391 u92 92),Z5413,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z5767 u109 109) u127 127),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3441,(R Z7032 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z856 65),(R Z5107 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),Z5488,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2620,Z5864,Z2620,Z2620⟩,⟨Z3718,Z7723,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3738,Z7772,(R u1 Z7 1)⟩,⟨Z877,(R (R Z5115 u36 36) u100 100),Z877,Z877⟩,⟨(R u65 Z1704 65),(R Z5493 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2637,Z5869,Z2637,Z2637⟩⟩,⟨⟨Z247,Z4197,Z247,Z247⟩,⟨Z997,Z5215,Z997,Z997⟩,⟨Z1957,Z5602,Z1957,Z1957⟩,⟨Z2849,Z6232,Z2849,Z2849⟩⟩,⟨⟨(R u65 Z428 65),Z4914,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1205,(R Z5332 u109 109),Z1205,Z1205⟩,⟨Z2177,(R (R (R Z5679 u36 36) u100 100) u127 127),Z2177,Z2177⟩,⟨(R u121 Z3048 121),Z6636,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z646 u69 69),Z5014,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u28 Z1398 28),(R (R Z5419 u36 36) u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5772,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3449,Z7120,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3799,Z7843,(R u65 Z27 65)⟩,⟨Z905,(R (R Z5133 u36 36) u100 100),Z905,Z905⟩,⟨(R Z1762 u100 100),Z5517,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2670,Z6016,Z2670,Z2670⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4323 u36 36) u100 100),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1049,(R (R Z5247 u36 36) u100 100),Z1049,Z1049⟩,⟨(R u7 Z1995 7),(R Z5624 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2888,Z6360,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z480 76),(R Z4944 u109 109),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1231 u87 87),(R (R (R Z5355 u36 36) u100 100) u109 109),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2220,(R (R Z5696 u36 36) u100 100),Z2220,Z2220⟩,⟨Z3231,(R Z6704 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z719 7),Z5037,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5438,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5794 u109 109),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3546,(R Z7246 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3835,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z942,(R Z5165 u109 109),Z942,Z942⟩,⟨(R Z1815 u100 100),(R Z5558 u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6080,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z4453,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5284 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2044,Z5644,Z2044,Z2044⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6444 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4965 u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u121 Z1280 121),Z5377,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2243,(R Z5716 u127 127),Z2243,Z2243⟩,⟨Z3335,Z6888,Z3335,Z3335⟩⟩,⟨⟨(R u80 Z787 80),Z5069,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1569,(R Z5456 u109 109),Z1569,Z1569⟩,⟨(R u57 Z2512 57),(R Z5823 u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3610,(R Z7393 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3885,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z975 28),Z5190,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1909,(R Z5585 u127 127),Z1909,Z1909⟩,⟨(R u126 Z2812 126),Z6154,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4642 u109 109),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u7 Z1139 7),Z5310,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),(R (R (R Z5662 u36 36) u100 100) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6520,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z4992 u36 36) u100 100),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1358,Z5398,Z1358,Z1358⟩,⟨(R Z2289 u100 100),Z5741,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3388,(R Z6957 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z814 1),Z5088,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u28 Z1611 28),Z5476,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5844,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3663,Z7563,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,(R Z7796 u116 116),(R u1 Z13 1)⟩,⟨Z885,(R Z5119 u109 109),Z885,Z885⟩,⟨(R Z1734 u36 36),Z5501,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2656,Z5956,Z2656,Z2656⟩⟩,⟨⟨Z269,(R Z4249 u127 127),Z269,Z269⟩,⟨(R Z1017 u92 92),(R (R Z5223 u36 36) u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z1972 u110 110),(R Z5609 u109 109),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2854,Z6252,Z2854,Z2854⟩⟩,⟨⟨Z440,Z4921,Z440,Z440⟩,⟨Z1219,Z5341,Z1219,Z1219⟩,⟨(R Z2187 u110 110),(R (R (R Z5683 u36 36) u100 100) u109 109),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3071,Z6656,Z3071,Z3071⟩⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z5019,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u28 Z1405 28),Z5424,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2407,Z5780,Z2407,Z2407⟩,⟨Z3500,Z7147,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3806,(R Z7849 u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨Z909,Z5138,Z909,Z909⟩,⟨Z1779,(R (R (R Z5524 u36 36) u100 100) u109 109),Z1779,Z1779⟩,⟨Z2677,Z6028,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z304 7),Z4342,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R Z5253 u36 36) u100 100),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u71 Z2010 71),(R Z5628 u109 109),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6384,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z484,Z4948,Z484,Z484⟩,⟨(R u57 Z1239 57),(R (R Z5359 u36 36) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2228,(R (R Z5700 u36 36) u100 100),Z2228,Z2228⟩,⟨(R (R Z3235 u61 61) u64 64),Z6793,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5041 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1495 u94 94),(R (R Z5443 u36 36) u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2452 u127 127),Z5800,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3563,Z7283,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z952,(R Z5170 u109 109),Z952,Z952⟩,⟨Z1873,(R Z5562 u109 109),Z1873,Z1873⟩,⟨Z2758,(R Z6094 u116 116),Z2758,Z2758⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R Z4486 u36 36) u100 100),(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨Z1108,(R Z5290 u109 109),Z1108,Z1108⟩,⟨(R Z2055 u36 36),Z5648,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2953 121),Z6464,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z538,Z4972,Z538,Z538⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5382 u109 109),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5725 u109 109),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3355,Z6893,Z3355,Z3355⟩⟩,⟨⟨(R u80 Z794 80),Z5073,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1578,Z5462,Z1578,Z1578⟩,⟨(R u121 Z2541 121),(R (R Z5827 u109 109) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3615,Z7508,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4062,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u28 Z979 28),Z5194,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R Z1921 u69 69) u109 109),(R (R Z5589 u36 36) u100 100),(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨(R u126 Z2818 126),Z6180,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4707 u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u7 Z1146 7),Z5314,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2112 121),(R (R Z5666 u36 36) u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3019 57),Z6572,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z606,(R (R Z4997 u36 36) u100 100),Z606,Z606⟩,⟨Z1384,(R Z5402 u127 127),Z1384,Z1384⟩,⟨(R u46 Z2304 46),(R Z5760 u127 127),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3415,(R Z6990 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z843 65),Z5092,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,(R Z5481 u109 109),Z1659,Z1659⟩,⟨(R Z2607 u116 116),Z5848,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3670,(R Z7641 u116 116),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3778,(R Z7813 u116 116),(R u1 Z17 1)⟩,⟨Z894,Z5125,Z894,Z894⟩,⟨Z1746,(R Z5505 u127 127),Z1746,Z1746⟩,⟨(R Z2660 u116 116),Z5976,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z289,(R (R Z4266 u36 36) u100 100),Z289,Z289⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5234 u127 127),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z1977,Z5613,Z1977,Z1977⟩,⟨(R (R Z2873 u87 87) u127 127),Z6272,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R u76 Z467 76),Z4930,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1223,Z5345,Z1223,Z1223⟩,⟨Z2196,(R (R Z5687 u36 36) u100 100),Z2196,Z2196⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),Z6672,(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u46 Z661 46),Z5025,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5430 u127 127),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2413,Z5784,Z2413,Z2413⟩,⟨Z3506,Z7163,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z913,(R Z5149 u109 109),Z913,Z913⟩,⟨(R Z1790 u36 36),(R Z5534 u109 109),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2687 u36 36),Z6040,(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R u7 Z309 7),Z4362,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1074 u69 69),Z5261,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u71 Z2018 71),Z5633,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6404,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z493,(R (R Z4954 u36 36) u100 100),Z493,Z493⟩,⟨(R u121 Z1265 121),Z5363,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2235,(R (R Z5705 u36 36) u100 100),Z2235,Z2235⟩,⟨Z3320,(R Z6816 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5052,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1499,(R (R Z5447 u36 36) u100 100),Z1499,Z1499⟩,⟨Z2459,(R Z5813 u127 127),Z2459,Z2459⟩,⟨Z3586,Z7316,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z967,Z5176,Z967,Z967⟩,⟨Z1888,Z5573,Z1888,Z1888⟩,⟨Z2767,Z6108,Z2767,Z2767⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4510 u36 36) u100 100) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1123 u94 94),(R Z5297 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2070,(R Z5652 u127 127),Z2070,Z2070⟩,⟨(R u121 Z2957 121),Z6480,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z576 76),Z4981,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1339 u94 94),(R Z5390 u109 109),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u76 Z2272 76),(R Z5730 u109 109),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3373,Z6897,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z798 80),Z5078,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1585,Z5467,Z1585,Z1585⟩,⟨(R u121 Z2548 121),(R (R Z5831 u109 109) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3633,Z7531,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4121,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z983,Z5203,Z983,Z983⟩,⟨Z1925,(R (R Z5593 u36 36) u100 100),Z1925,Z1925⟩,⟨Z2827,Z6200,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z392 1),Z4905,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1191,(R Z5319 u109 109),Z1191,Z1191⟩,⟨(R u121 Z2125 121),(R (R Z5670 u36 36) u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3029 57),Z6588,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z621,(R Z5004 u109 109),Z621,Z621⟩,⟨(R Z1388 u92 92),Z5408,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5764 u109 109),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3427,Z7027,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z851 65),Z5100,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),(R Z5485 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2612 u116 116),(R Z5852 u127 127),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3696,(R Z7683 u116 116),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3787,Z7833,(R u65 Z22 65)⟩,⟨Z901,(R (R Z5129 u36 36) u100 100),Z901,Z901⟩,⟨Z1758,Z5511,Z1758,Z1758⟩,⟨(R Z2664 u116 116),Z5996,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z293,Z4313,Z293,Z293⟩,⟨Z1038,Z5240,Z1038,Z1038⟩,⟨(R u7 Z1987 7),(R Z5617 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2877 u87 87) u127 127),(R Z6288 u116 116),(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨Z473,Z4939,Z473,Z473⟩,⟨Z1227,(R Z5351 u127 127),Z1227,Z1227⟩,⟨Z2207,(R (R Z5691 u36 36) u100 100),Z2207,Z2207⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6692,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u80 Z689 80),(R Z5033 u109 109),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1461,Z5434,Z1461,Z1461⟩,⟨Z2426,(R Z5789 u109 109),Z2426,Z2426⟩,⟨Z3522,Z7179,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3828,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,Z5155,Z917,Z917⟩,⟨Z1805,(R Z5543 u109 109),Z1805,Z1805⟩,⟨(R Z2692 u36 36),Z6060,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u7 Z316 7),Z4405,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,(R Z5277 u109 109),Z1079,Z1079⟩,⟨(R u71 Z2023 71),(R Z5637 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6428,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R Z517 u12 12),Z4959,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1274 121),Z5373,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2239,Z5711,Z2239,Z2239⟩,⟨Z3324,Z6880,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z748 71),Z5064,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1560,(R (R Z5452 u36 36) u100 100),Z1560,Z1560⟩,⟨(R u80 Z2498 80),(R Z5819 u109 109),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3596,(R Z7375 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z971,(R Z5186 u127 127),Z971,Z971⟩,⟨Z1897,(R Z5580 u127 127),Z1897,Z1897⟩,⟨(R u126 Z2803 126),Z6136,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4619 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1128 u94 94),Z5304,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2078 u100 100),(R (R Z5657 u36 36) u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2961 121),Z6500,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4985,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u28 Z1346 28),(R Z5394 u109 109),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2280,Z5734,Z2280,Z2280⟩,⟨Z3382,Z6913,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z5082,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R (R Z1603 u87 87) u127 127),Z5471,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2576,(R (R Z5836 u109 109) u127 127),Z2576,Z2576⟩,⟨Z3645,Z7553,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4141 u36 36) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z987 28),Z5208,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1937,(R (R (R Z5597 u36 36) u100 100) u127 127),Z1937,Z1937⟩,⟨Z2836,Z6216,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4909 u36 36) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1198,Z5325,Z1198,Z1198⟩,⟨(R u46 Z2154 46),(R (R Z5674 u36 36) u100 100),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z3033 57),Z6604,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z626,Z5009,Z626,Z626⟩,⟨(R Z1392 u92 92),(R Z5414 u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5768,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3443,Z7033,Z3443,Z3443⟩⟩,⟨⟨Z859,Z5108,Z859,Z859⟩,⟨(R u65 Z1698 65),Z5489,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,(R Z5865 u127 127),Z2623,Z2623⟩,⟨Z3722,(R Z7725 u116 116),Z3722,Z3722⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44934 ok44934)
