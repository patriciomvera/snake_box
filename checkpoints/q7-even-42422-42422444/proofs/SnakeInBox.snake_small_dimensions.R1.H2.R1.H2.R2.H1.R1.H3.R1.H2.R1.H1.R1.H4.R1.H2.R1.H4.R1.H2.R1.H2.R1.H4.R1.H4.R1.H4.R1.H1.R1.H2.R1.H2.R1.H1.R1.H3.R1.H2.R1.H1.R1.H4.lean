import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s11725 : Store4 := (node (node (node (node (node (lf 155653) (lf 102266662387868) (lf 112162401321036) (lf 155653)) (node (lf 14026940557) (lf 13893198023) (lf 7305631303900850290696) (lf 14026940557)) (node (lf 17594132414484) (lf 123709958062240) (lf 17594132414484) (lf 17594132414484)) (node (lf 97318121808009) (lf 17114718431) (lf 97318121808009) (lf 97318121808009))) (node (node (lf 11074084997) (lf 117111747289283) (lf 1008923976355545174) (lf 11074084997)) (node (lf 117108525670547) (lf 1080987069898670284) (lf 7231844329804901122060) (lf 117108525670547)) (node (lf 6509830173) (lf 16040927463) (lf 6509830173) (lf 6509830173)) (node (lf 8633913991695816810634) (lf 17047175307) (lf 8633913991695816810634) (lf 8633913991695816810634))) (node (node (lf 684626317392527492) (lf 1035945575865442438) (lf 15704998070) (lf 684626317392527492)) (node (lf 118208171548823) (lf 123709622509721) (lf 972874287273082912) (lf 118208171548823)) (node (lf 93469629776035) (lf 1957999) (lf 93469629776035) (lf 93469629776035)) (node (lf 11879702699) (lf 17047142552) (lf 11879702699) (lf 11879702699))) (node (node (lf 1433745) (lf 8043708269824413548682) (lf 17047568570) (lf 1433745)) (node (lf 972865490711134344) (lf 123710025162911) (lf 7674737344151785357360) (lf 972865490711134344)) (node (lf 8412526040113757855876) (lf 132507192074449) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8855234388183685070992) (lf 126455918166118) (lf 8855234388183685070992) (lf 8855234388183685070992)))) (node (node (node (lf 1204357) (lf 1144019320927797406) (lf 125356540854372) (lf 1204357)) (node (lf 11879587985) (lf 16040714439) (lf 7231916385199915925512) (lf 11879587985)) (node (lf 2214846487) (lf 1876069) (lf 2214846487) (lf 2214846487)) (node (lf 1044931881915957412) (lf 3293449) (lf 1044931881915957412) (lf 1044931881915957412))) (node (node (lf 13221601413) (lf 117111747289221) (lf 1035951071677956192) (lf 13221601413)) (node (lf 117108257235077) (lf 696388) (lf 1044928581433901068) (lf 117108257235077)) (node (lf 88521223381137) (lf 128108608659625) (lf 88521223381137) (lf 88521223381137)) (node (lf 26941055131661) (lf 12215189656) (lf 26941055131661) (lf 26941055131661))) (node (node (lf 1155211) (lf 5436399625) (lf 1026932877709574220) (lf 1155211)) (node (lf 7895918115861830975622) (lf 119311374647448) (lf 972885282389524512) (lf 7895918115861830975622)) (node (lf 125906229436579) (lf 132507192090799) (lf 125906229436579) (lf 125906229436579)) (node (lf 11745452199) (lf 139653010358368) (lf 11745452199) (lf 11745452199))) (node (node (lf 1695883) (lf 43985633099844) (lf 1144046260975435860) (lf 1695883)) (node (lf 120407060603027) (lf 8265145767599913156766) (lf 127557845942340) (lf 120407060603027)) (node (lf 100616656707747) (lf 132507124957392) (lf 100616656707747) (lf 100616656707747)) (node (lf 104465886920854) (lf 116560447733844) (lf 104465886920854) (lf 104465886920854)))) (node (node (node (lf 1335435) (lf 401441) (lf 17047142580) (lf 1335435)) (node (lf 10134659219) (lf 7583965261) (lf 7305766411889671651336) (lf 10134659219)) (node (lf 14966595743) (lf 128108474179749) (lf 14966595743) (lf 14966595743)) (node (lf 1044931881915941000) (lf 3318163) (lf 1044931881915941000) (lf 1044931881915941000))) (node (node (lf 73735) (lf 954875284410613892) (lf 1080990366486626406) (lf 73735)) (node (lf 6641530511650192507012) (lf 14497259716) (lf 7674539170375017906196) (lf 6641530511650192507012)) (node (lf 725166411895472272) (lf 128108541542568) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 11879686315) (lf 112162266873932) (lf 11879686315) (lf 11879686315))) (node (node (lf 112710479093893) (lf 120410416455883) (lf 139652205330516) (lf 112710479093893)) (node (lf 88520954929301) (lf 14899962010) (lf 1044931881579446308) (lf 88520954929301)) (node (lf 125905424130181) (lf 9372026984762366017742) (lf 125905424130181) (lf 125905424130181)) (node (lf 16040583343) (lf 1144030864054321180) (lf 16040583343) (lf 16040583343))) (node (node (lf 1433759) (lf 114362968260804) (lf 114360350015526) (lf 1433759)) (node (lf 6862900449933387776138) (lf 6510329936) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 6715398561535624495238) (lf 132506722107568) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 105015911211163) (lf 17047175336) (lf 105015911211163) (lf 105015911211163)))) (node (node (node (lf 1597603) (lf 1613893) (lf 963882482523619404) (lf 1597603)) (node (lf 1220629) (lf 132506252353743) (lf 7305577262904345001996) (lf 1220629)) (node (lf 12819095703) (lf 127558718357668) (lf 12819095703) (lf 12819095703)) (node (lf 129205167055019) (lf 12215287943) (lf 129205167055019) (lf 129205167055019))) (node (node (lf 1630343) (lf 6912925767) (lf 116560716283988) (lf 1630343)) (node (lf 7822230220957885309060) (lf 14967038103) (lf 972885281718435862) (lf 7822230220957885309060)) (node (lf 1008894837687255184) (lf 15973834954) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 11879686285) (lf 112162401091660) (lf 11879686285) (lf 11879686285))) (node (node (lf 7527046280383705464964) (lf 129207314784459) (lf 139653010636896) (lf 7527046280383705464964)) (node (lf 119307817394325) (lf 123710025195735) (lf 972881984928333872) (lf 119307817394325)) (node (lf 6641602578041397330052) (lf 9372026984762097385646) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97318390276241) (lf 116560313516116) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 2214731785) (lf 14027448523) (lf 15570960464) (lf 2214731785)) (node (lf 18143888236565) (lf 123710025179297) (lf 18143888236565) (lf 18143888236565)) (node (lf 97318121824421) (lf 1892567) (lf 97318121824421) (lf 97318121824421)) (node (lf 1532061) (lf 1035926881885274156) (lf 1532061) (lf 1532061))))) (node (node (node (node (lf 286725) (lf 105015911309487) (lf 116560447832148) (lf 286725)) (node (lf 10805715081) (lf 14966972619) (lf 7674566185375712411656) (lf 10805715081)) (node (lf 88521223397525) (lf 123709957996704) (lf 88521223397525) (lf 88521223397525)) (node (lf 128104984289445) (lf 140203773386943) (lf 128104984289445) (lf 128104984289445))) (node (node (lf 13221568645) (lf 125907840311491) (lf 1080981570393604182) (lf 13221568645)) (node (lf 117110136283283) (lf 1008921229322190992) (lf 7305631306099873546252) (lf 117110136283283)) (node (lf 88521357631641) (lf 16040911015) (lf 88521357631641) (lf 88521357631641)) (node (lf 8633913990596238000266) (lf 100066028355612) (lf 8633913990596238000266) (lf 8633913990596238000266))) (node (node (lf 756683911430455428) (lf 8486466157489704943750) (lf 139652205297748) (lf 756683911430455428)) (node (lf 118209782161559) (lf 123709622493337) (lf 972881983854592032) (lf 118209782161559)) (node (lf 1351717) (lf 132507192090855) (lf 1351717) (lf 1351717)) (node (lf 11879702695) (lf 17047175320) (lf 11879702695) (lf 11879702695))) (node (node (lf 1695889) (lf 8634004080183119200394) (lf 1144030867275546700) (lf 1695889)) (node (lf 972865490711117960) (lf 122610245099727) (lf 7305793463174249873470) (lf 972865490711117960)) (node (lf 1368103) (lf 132507192074417) (lf 1368103) (lf 1368103)) (node (lf 1080961229026328720) (lf 131953476305008) (lf 1080961229026328720) (lf 1080961229026328720)))) (node (node (node (lf 1335429) (lf 516145) (lf 126456052482150) (lf 1335429)) (node (lf 14027071633) (lf 16040845519) (lf 7305703361494888349704) (lf 14027071633)) (node (lf 10805829787) (lf 827460) (lf 10805829787) (lf 10805829787)) (node (lf 8560081976655523119240) (lf 3162391) (lf 8560081976655523119240) (lf 8560081976655523119240))) (node (node (lf 11074183301) (lf 125907840311429) (lf 1080987067951743072) (lf 11074183301)) (node (lf 117110136316053) (lf 696340) (lf 1044931879968833548) (lf 117110136316053)) (node (lf 123705863938201) (lf 132506789404841) (lf 123705863938201) (lf 123705863938201)) (node (lf 24741897609229) (lf 17047027864) (lf 24741897609229) (lf 24741897609229))) (node (node (lf 1269899) (lf 5436383241) (lf 139651668459596) (lf 1269899)) (node (lf 7896026202252887867526) (lf 123159866687640) (lf 7674737335355692335136) (lf 7896026202252887867526)) (node (lf 125905692598437) (lf 131407411994799) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819226795) (lf 139653278793828) (lf 12819226795) (lf 12819226795))) (node (node (lf 1302663) (lf 114912724082885) (lf 1144037465016500310) (lf 1302663)) (node (lf 120407194820755) (lf 9371954918371161129118) (lf 127557845958726) (lf 120407194820755)) (node (lf 127004935774371) (lf 132507124957360) (lf 127004935774371) (lf 127004935774371)) (node (lf 12819325099) (lf 14631223464) (lf 12819325099) (lf 12819325099)))) (node (node (node (lf 1597579) (lf 13356277955) (lf 116560716267604) (lf 1597579)) (node (lf 10403094675) (lf 62128917192781) (lf 7674701293364533772296) (lf 10403094675)) (node (lf 10671579287) (lf 15571132612) (lf 10671579287) (lf 10671579287)) (node (lf 129204227498147) (lf 3187075) (lf 129204227498147) (lf 129204227498147))) (node (node (lf 1122439) (lf 1026932878448541828) (lf 17047568564) (lf 1122439)) (node (lf 7822122132367603810436) (lf 14497259668) (lf 7231844334202947633172) (lf 7822122132367603810436)) (node (lf 1008894837821505688) (lf 131957033582760) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 11611234469) (lf 116560313385044) (lf 11611234469) (lf 11611234469))) (node (node (lf 112711552966797) (lf 129206509478091) (lf 139652339548246) (lf 112711552966797)) (node (lf 84122774184073) (lf 122060489179290) (lf 972885282792177702) (lf 84122774184073)) (node (lf 125906229502117) (lf 9372026984762366017710) (lf 125906229502117) (lf 125906229502117)) (node (lf 7583703085) (lf 1144031963565965340) (lf 7583703085) (lf 7583703085))) (node (node (lf 1695903) (lf 114362968260748) (lf 15570862148) (lf 1695903)) (node (lf 8043492070650799079562) (lf 6510329888) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8486285992611741450374) (lf 2089191) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 104466155389082) (lf 139651668312140) (lf 104466155389082) (lf 104466155389082)))) (node (node (node (lf 7158066364012550996100) (lf 5704884293) (lf 1035940076561678412) (lf 7158066364012550996100)) (node (lf 86321931657363) (lf 132506252353741) (lf 7231817308207136849932) (lf 86321931657363)) (node (lf 14966579351) (lf 61029808136231) (lf 14966579351) (lf 14966579351)) (node (lf 129205167022243) (lf 17047126151) (lf 129205167022243) (lf 129205167022243))) (node (node (lf 1188959098322862084) (lf 963883583311200390) (lf 14631256246) (lf 1188959098322862084)) (node (lf 1252017190627065862) (lf 999917878962077846) (lf 7231844337501482516506) (lf 1252017190627065862)) (node (lf 11208532131) (lf 15973834922) (lf 11208532131) (lf 11208532131)) (node (lf 11611185293) (lf 123157517369440) (lf 11611185293) (lf 11611185293))) (node (node (lf 7527046286980775231620) (lf 129206509461699) (lf 128658162794596) (lf 7527046286980775231620)) (node (lf 119307280490633) (lf 123710025195727) (lf 7305793455477668479024) (lf 119307280490633)) (node (lf 8412526040113757855906) (lf 9372022478413690945710) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 132503030833321) (lf 117659825143894) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 9731940489) (lf 14027448519) (lf 130855843250256) (lf 9731940489)) (node (lf 18143888236557) (lf 123710025113761) (lf 18143888236557) (lf 18143888236557)) (node (lf 92919941079177) (lf 1892535) (lf 92919941079177) (lf 92919941079177)) (node (lf 1482925) (lf 139650191949868) (lf 1482925) (lf 1482925))))) (node (node (node (node (lf 286739) (lf 860289795624386718) (lf 14631223476) (lf 286739)) (node (lf 11879456905) (lf 16040714443) (lf 972865489569316872) (lf 11879456905)) (node (lf 10805813389) (lf 1013431976446263456) (lf 10805813389) (lf 10805813389)) (node (lf 128104447385737) (lf 140203706269886) (lf 128104447385737) (lf 128104447385737))) (node (node (lf 10000375941) (lf 125908377182403) (lf 17047437492) (lf 10000375941)) (node (lf 117108525703317) (lf 1080978823360118928) (lf 7674566187574735667212) (lf 117108525703317)) (node (lf 123705863954589) (lf 1071984270166769830) (lf 123705863954589) (lf 123705863954589)) (node (lf 8633913991695749628042) (lf 139648446955548) (lf 8633913991695749628042) (lf 8633913991695749628042))) (node (node (lf 756688309476966532) (lf 5436399685) (lf 139653279039588) (lf 756688309476966532)) (node (lf 100615985488019) (lf 123159866687700) (lf 7305793446681575456800) (lf 100615985488019)) (node (lf 99517145063587) (lf 140203907735787) (lf 99517145063587) (lf 99517145063587)) (node (lf 12819243183) (lf 954875281389813836) (lf 12819243183) (lf 12819243183))) (node (node (lf 1302667) (lf 8634058123378647646346) (lf 1144031966787190860) (lf 1302667)) (node (lf 1269787) (lf 140202699612367) (lf 7674728344649111994430) (lf 1269787)) (node (lf 1324083581831888902) (lf 132507191877809) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 12148056213) (lf 17047126184) (lf 12148056213) (lf 12148056213)))) (node (node (node (lf 1597573) (lf 516129) (lf 15704965300) (lf 1597573)) (node (lf 14027202705) (lf 1712209) (lf 7674638242969750470664) (lf 14027202705)) (node (lf 10805829783) (lf 827428) (lf 10805829783) (lf 10805829783)) (node (lf 1044928033423917192) (lf 3293463) (lf 1044928033423917192) (lf 1044928033423917192))) (node (node (lf 13221666949) (lf 125908377182341) (lf 139653010587744) (lf 13221666949)) (node (lf 117108525670533) (lf 5704810516) (lf 7231817312605183361044) (lf 117108525670533)) (node (lf 123705863938193) (lf 132506789388457) (lf 123705863938193) (lf 123705863938193)) (node (lf 26941055082509) (lf 100067102097452) (lf 26941055082509) (lf 26941055082509))) (node (node (lf 1400971) (lf 5369282628) (lf 1026937275756085332) (lf 1400971)) (node (lf 7896026205551489900678) (lf 122610245001371) (lf 972886381901168672) (lf 7896026205551489900678)) (node (lf 99517145063557) (lf 140203773485263) (lf 99517145063557) (lf 99517145063557)) (node (lf 16040452267) (lf 98967322066972) (lf 16040452267) (lf 16040452267))) (node (node (lf 1433735) (lf 112713566560397) (lf 17047568602) (lf 1433735)) (node (lf 120409073901723) (lf 9371954918370892693662) (lf 120409073901723) (lf 120409073901723)) (node (lf 100617059377319) (lf 1085498367650955440) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819325083) (lf 131953610522736) (lf 12819325083) (lf 12819325083)))) (node (node (node (lf 1335443) (lf 13624713411) (lf 15704998068) (lf 1335443)) (node (lf 10403111059) (lf 7584096337) (lf 972885280778911752) (lf 10403111059)) (node (lf 12819095707) (lf 15571132580) (lf 12819095707) (lf 12819095707)) (node (lf 129205167038635) (lf 94569275416620) (lf 129205167038635) (lf 129205167038635))) (node (node (lf 1237127) (lf 1026937276495052932) (lf 139654084329584) (lf 1237127)) (node (lf 7822230220957885309074) (lf 14295793812) (lf 7305631310497920057364) (lf 7822230220957885309074)) (node (lf 1008894837821505680) (lf 131957033566376) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 11611234445) (lf 123157383151712) (lf 11611234445) (lf 11611234445))) (node (node (lf 6346382602072256233604) (lf 120410282221763) (lf 125358956822628) (lf 6346382602072256233604)) (node (lf 119307280507017) (lf 14698496154) (lf 972886382303821862) (lf 119307280507017)) (node (lf 125905692565637) (lf 8855513644349823500462) (lf 125905692565637) (lf 125905692565637)) (node (lf 97318524526761) (lf 98967590600748) (lf 97318524526761) (lf 97318524526761))) (node (node (lf 1695919) (lf 112713499443340) (lf 114362497499206) (lf 1695919)) (node (lf 8043618172539944263818) (lf 6510215200) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8486322024707362447494) (lf 2089175) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1532085) (lf 139652205183060) (lf 1532085) (lf 1532085)))) (node (node (node (lf 9463472261) (lf 6778626117) (lf 139651668410444) (lf 9463472261)) (node (lf 99516071190675) (lf 132505178579089) (lf 7305604284502109274124) (lf 99516071190675)) (node (lf 14966841503) (lf 6912786470) (lf 14966841503) (lf 14966841503)) (node (lf 6862972516324592599178) (lf 12483739783) (lf 6862972516324592599178) (lf 6862972516324592599178))) (node (node (lf 92919001325701) (lf 1035941177349128326) (lf 123157786050656) (lf 92919001325701)) (node (lf 100615582834835) (lf 123709622509781) (lf 7305631313796454940698) (lf 100615582834835)) (node (lf 11476967587) (lf 130857655943338) (lf 11476967587) (lf 11476967587)) (node (lf 792728653582860428) (lf 125356540624996) (lf 792728653582860428) (lf 792728653582860428))) (node (node (lf 1187979) (lf 129207314800843) (lf 139653279072356) (lf 1187979)) (node (lf 720660063086346376) (lf 140202833862875) (lf 7674728336952530599984) (lf 720660063086346376)) (node (lf 8412490009117514285188) (lf 7584202832) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 132503030800529) (lf 14631207080) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 10805715085) (lf 14966989007) (lf 1900760) (lf 10805715085)) (node (lf 15944730714125) (lf 123709622460577) (lf 15944730714125) (lf 15944730714125)) (node (lf 128104447402149) (lf 1761463) (lf 128104447402149) (lf 128104447402149)) (node (lf 1482909) (lf 1144030865128063020) (lf 1482909) (lf 1482909))))) (node (node (node (node (lf 1138821) (lf 1144019321196232862) (lf 123157517598816) (lf 1138821)) (node (lf 14026940553) (lf 14966972615) (lf 972868788104249352) (lf 14026940553)) (node (lf 720662262378037388) (lf 123709555343520) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 792726454291169416) (lf 3178761) (lf 792726454291169416) (lf 792726454291169416))) (node (node (lf 11074117765) (lf 125908377247941) (lf 1026943872423198816) (lf 11074117765)) (node (lf 99516071190661) (lf 1080987069898653840) (lf 1044925282898968588) (lf 99516071190661)) (node (lf 123705863954585) (lf 132506789404901) (lf 123705863954585) (lf 123705863954585)) (node (lf 26941055131685) (lf 12080971928) (lf 26941055131685) (lf 26941055131685))) (node (node (lf 756688309946753158) (lf 4765294601) (lf 954875283671515212) (lf 756688309946753158)) (node (lf 6715326495144419672198) (lf 1008925627905638552) (lf 7674728328156437577760) (lf 6715326495144419672198)) (node (lf 125905424130211) (lf 132507192090831) (lf 125905424130211) (lf 125905424130211)) (node (lf 16040468655) (lf 17047437464) (lf 16040468655) (lf 16040468655))) (node (node (lf 1433739) (lf 8634058124478159274122) (lf 8486511196778003169364) (lf 1433739)) (node (lf 87421711769747) (lf 140202699612319) (lf 7674737351848366751806) (lf 87421711769747)) (node (lf 96218610196643) (lf 132506789224625) (lf 96218610196643) (lf 96218610196643)) (node (lf 12148048020) (lf 12483739816) (lf 12148048020) (lf 12148048020)))) (node (node (node (lf 1204363) (lf 4228259873) (lf 131953610621040) (lf 1204363)) (node (lf 7674638256168252833928) (lf 6510223437) (lf 7231979435594699227144) (lf 7674638256168252833928)) (node (lf 12819112095) (lf 6778552356) (lf 12819112095) (lf 12819112095)) (node (lf 1044931881915957384) (lf 3309863) (lf 1044931881915957384) (lf 1044931881915957384))) (node (node (lf 13221798021) (lf 1026937276964839618) (lf 139653279023204) (lf 13221798021)) (node (lf 117110136283269) (lf 119311307415701) (lf 7305604288900155785236) (lf 117110136283269)) (node (lf 123705863905425) (lf 131957033582820) (lf 123705863905425) (lf 123705863905425)) (node (lf 97318390292645) (lf 12215287960) (lf 97318390292645) (lf 97318390292645))) (node (node (lf 1663115) (lf 1663051) (lf 128657089052756) (lf 1663115)) (node (lf 7896026205551422750854) (lf 14899962058) (lf 1044928583044513828) (lf 7896026205551422750854)) (node (lf 125906229469349) (lf 140203773485231) (lf 125906229469349) (lf 125906229469349)) (node (lf 16040452263) (lf 1144026466007744540) (lf 16040452263) (lf 16040452263))) (node (node (lf 1695879) (lf 114912724033677) (lf 81373255860236) (lf 1695879)) (node (lf 120409073868947) (lf 9371950412022486253726) (lf 120409073868947) (lf 120409073868947)) (node (lf 100617059360931) (lf 132507124760752) (lf 100617059360931) (lf 100617059360931)) (node (lf 12550758555) (lf 17047142568) (lf 12550758555) (lf 12550758555)))) (node (node (node (lf 1597587) (lf 13624729795) (lf 17047175348) (lf 1597587)) (node (lf 84672462880915) (lf 132505178595533) (lf 127557845450760) (lf 84672462880915)) (node (lf 14966579355) (lf 15369535652) (lf 14966579355) (lf 14966579355)) (node (lf 129204361715875) (lf 12080971915) (lf 129204361715875) (lf 129204361715875))) (node (node (lf 1368199) (lf 1026937276964839556) (lf 112162669772876) (lf 1368199)) (node (lf 7822230220957683957892) (lf 14967054551) (lf 7674566191972782178324) (lf 7822230220957683957892)) (node (lf 1008894837821472912) (lf 131407411765419) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 11879686309) (lf 17047126168) (lf 11879686309) (lf 11879686309))) (node (node (lf 7526974222789667537028) (lf 129206375243971) (lf 17047437498) (lf 7526974222789667537028)) (node (lf 88520954912905) (lf 1826911) (lf 1044931881982099498) (lf 88520954912905)) (node (lf 125906229436549) (lf 9372026984762365821102) (lf 125906229436549) (lf 125906229436549)) (node (lf 132503030849705) (lf 12215287976) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 7600842271574581133446) (lf 114362968211596) (lf 14497218640) (lf 7600842271574581133446)) (node (lf 8043618172539877081226) (lf 123710025179345) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8486322024707295297670) (lf 2089143) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1532077) (lf 963869287847215148) (lf 1532077) (lf 1532077)))) (node (node (node (lf 10000343173) (lf 6778691653) (lf 139652205281364) (lf 10000343173)) (node (lf 117108257235091) (lf 132506252353681) (lf 7674539165976971395084) (lf 117108257235091)) (node (lf 1318945) (lf 60480052314150) (lf 1318945) (lf 1318945)) (node (lf 8633859947400709554314) (lf 15704998027) (lf 8633859947400709554314) (lf 8633859947400709554314))) (node (node (lf 92919001391241) (lf 1035945575395639430) (lf 125356809306212) (lf 92919001391241)) (node (lf 100615985504407) (lf 119311441764505) (lf 7674566195271317061658) (lf 100615985504407)) (node (lf 11476983971) (lf 15772237994) (lf 11476983971) (lf 11476983971)) (node (lf 3288719399) (lf 131953610391664) (lf 3288719399) (lf 3288719399))) (node (node (lf 1302673) (lf 129207314768067) (lf 139653413290086) (lf 1302673)) (node (lf 972861642219094152) (lf 123710025195679) (lf 972885283463266352) (lf 972861642219094152)) (node (lf 8412526040113556504708) (lf 7583957040) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 797232803100295312) (lf 123157383282784) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 11879456909) (lf 16040730831) (lf 7231844327605877866504) (lf 11879456909)) (node (lf 18143888187405) (lf 123709958062288) (lf 18143888187405) (lf 18143888187405)) (node (lf 128104984289447) (lf 139653413519542) (lf 128104984289447) (lf 128104984289447)) (node (lf 1417373) (lf 12483739828) (lf 1417373) (lf 1417373))))))
set_option maxRecDepth 524288 in
private def p11725 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd1c2d9c15904c116c606e82ca8b43017c2d044e186720cfc09e85a689bb0954138448d891a137412384e080d303a4034859705a901a616782d104c603a403445af86860ce22d6c0cf0b57169c19c43d985520f622d4c06100be081a064c37d0191169e19f83490339168e19f8509062909be01b806d0b4500a6014826e8b4b09f4151456d839e05ca260c28f05e9048e05e81e881cf039c04d8123020d028600d80a10565030e06181e8841b0e1c0c3420b841608342604129825215b22d1c03500d6081c0f44213842608fa2d0c06305dd167e11082b48b3b05140a6801a8b37018c176459980e60a8a2cbc28304c5165610d82a88b27002c00c82308317008c0c54319865a054418c40c7818e09ea064c0c903d1164608980dc8b1f0a540e942f3842a098a101c12105e505be0eb818680ff05bc10181e8804b009403f80548b1b0de4165458b865a0c4a2c4c1470629155e15882b3042a155a2c3c02f00560ad22c2c1f702b1160e21983770819141e28383708b030cb41b8457f85360c0a2bec29b05fd15ee0ee81d700ed056600c800d02b115e604681de82b3085418b8313065a05622bbc231062d15a613c8568850303bc1684217842e0a04131457584f20bfa2b9c04f05620acc10a80a1003508a604f8160837f013c15882b3042a06fa056c229015915c608183008adf0454103456d824601da001c285039a000a2b5c2150625000e0d28019000515a6142836e89df13bc0704567843e0aa22b2c02f04ed05560aa83168a73042c03b41018242040205bc093016d12f60f4837e86af07341ab4109810e0422175c4bd09d5044608885388413045c17540f3822e03ca0e4c11d0411015e0408056826b044409a41b3839606ca0d1c1c9034506e603f81b8817705e405d44ef819a13bc0714355850a073419b83548ac700ac05b450f80f6143a2b0c01f0122034c05944e9827a0572263c11701710bae14182cd05d5131612b833886a704ec0bb435186a201d41a9448380520152240c343064903ce16680f2836707ac0d941b98372077a23fc47f0906091424044bd848e13a2251c4c50492131a24ec49d097a03f4251449d81fe03e424e455f84b20ce22aec1af03bd156e01180448ab308541304557805a08ca2aac21d0615154e08782368aa3096413a4525862a0c4c01785248a9f0b0c159454d8052016a1d0c3a10a820e7a2a5c04f00960b4a2a4c04f009a0cfa2a3c34306d5151615e82b28a87013c024829b04e50afe15f82b28a83013c02684fc8a7f013c02582d4893f03fc07c849e8a7b0d141b7453b839204fc0b94529838604ec0bc817280af14a40ff80568a730be41764537821e01da29ac0890a67044403b4531838206bc297c13d033908de02681cb00ed044e0898095008d0816140823683e304540f881cb040914b60f882648a570a9418140b9812603c205ac0b9001202d211bc217007108be117800d046d14a604080588a4f00a41368525842a08c2291c25905a9148611383168a3f0a6c183451d85ae0b4228dc259059d02b605682b48a33065419d4517865a0c520cfc13d033d145613e829f00ed144e00481588a2300a402b4135811604d2287c01d00ad0b8e17182ce8a1b044c04a80f08207024c085810301e103d616780f48a1707140f1428983fa02ca143c2890071090e143824289fb0d1419e44fb80ea0a8a09ac2fb026913e608e82048273047409c4085810a0e1a27ac34700ed13be04880468273074409c4383803208ca104c38303a20822137c08104de0162276c08b0545042600f8386800304240004269852609a2132c04d09f906ce02681b284c3013c130405b8092016a02cc04900b105c601b817084c7013c131423d809e09920bbc03702ed05ce01b817282eb00dc0ba41a5809a06920cec04d0339067e026819e834301340d041a3809a13ba067c04d034500e601c823c819b00d40664047806a033a019c033008d015e024805680ab012402a40cb806a032a064c035019103ce02580f281e3012c078423f807208fa120c03904810e4610b84fa871f00dc276438d803a01ec1c340c7821a00d406880c6848700e4121438982220bba133c3450709010e0198042837f024c00d4165804213e20b0c0bd012d01e601184f4808300cc16080408063023413e8076800b01340e080768007013c133400180f206fc018800107220e3c0b2800500060582000c03107120e340004509827a0562283c1c706d1141602f81de817700dc05d4393822a071410340bb83861412037c07b0092007402a403b803e01ba000c03b000202ea1c5c04f04f201da1c3c033008103d602580f4818f02440634161817600ec1c58393070d056e0ad800b02c1141609d8170808b00cc0224503801a00640ac40f7809603da178c29505e1140615f80a5056513fe04481de89fb072c0ce42a784b209c2150c2a100c60a9a11dc009002e08c20d9c13d03660672058c0910161035e01c823d06f208ea037c0330106035c020406980d201bc00d44fb80720a0411d4139851601da099c13900be04ca27cc033010a060402142bb8112078a13dc2bb06f209ea279c04f042a13ca13dc27b0072084c11e44f78066021c02144f58066021c02044f384d609e413044f182ae052400d44ef827e06720e9c1d306bd13b609f81c902ed093614782390499) (ReplayFast.packedGroup 6 0x29e0a680a6818f151415e80c683ab0d141b441ad8156079a056c1d503b201da042c0ad0359012e0c68085031100d601a804a813f00d404f4393806a0e4a0ebc03503ad154e01a857a835300d40d444a7806a129a1c5c03507150bb601a82ec835700d40d541ad806a06b2018c03500610f2601a83c88a9b00d42db4539806a16720dfc035037d145601a8552800b00d40024237806a08da278c0350a2904e601a8138899700d42784077806a01da00dc0350035060e0c1836e896f0b7428d44a5868a157a1cec26706ee0b440f8806c85a70b74133837700da07c423640f581ea0b4a16dc2dd05b60a9218cc09903cd0c160f782d482f7016c2a68027062d05ce01a8319003503f611082b080d7091c265403580d600d40fa839c806b00d403540fb85820c1207cc0f901fa03ec25b40f988de03e4252404b809614e20b8c021027605ec021806102e60dec0b840f3802e03ca1a5c34b0ac514660ca82850a31177614f836e89070a4423b4037850a00da077c0ef012d05c6021806102e109c6139848304e1175e1b1833a8327064c2eb45d3807e061a259c2c3096506d60da81bb062e149c19f43ff83f607dc1be83fe8ab7052c18b434b86960ce21c6c08b02620c0203dc2c100f50b6615e82d90a8900ce1c6855b006609da2d9c29b06e115c61c78177039e0cea286c50d05a11476043818685b3173416c857081cb039428e409f813e02a400d44e184aa1382288c08d0b65007e069801e85d70a14175407d80fa14422e8c1f903fe17022aec2790ab90e4e08a8236833f073419b819e83db07b41c9459f81560afa063c0c7056108fe11f84ea854b022c15282fe896b0cb425a4563867e0ce40e6835883af075c1b842fd85fa13b229ac02d0a6914de031806106460d62289c5130ac5031e17f80c7060114ce0cd814089eb096425d44d78016005405944d184f20982263c4c70841131600c819d019e073426244ab81b60422254c29306b9129e1a484f4814f029c0f34003837a07dc00182728353013c1418532834f06a425584a7034e12a218fc239063d0e6e196839a832b065419f44cf84b20cfa0d6c59f0035020604080548357074429b41a98352135c0d584d0835306b40d484ce8b67071c1b281e286a30d441ac8285067d157613582a4838307042ae41c5838a13fa0d2c33703490d4e17b82e882e704ec0bd817285e709ac179417582ea0d4c0c84305824e0c122d4c5c30aef0d241b5457583da16a22b9c525045d048609084c0893b053c1ab4499893a126229ac2af0469138600b844185aa11041674155845a055226cc53b0675131e14a842283af075c1b444bb85aa131c167438380160e0a25ac14b062912ce11382b083af0a2c0eb44af865a0da2114c21b061501660778228803b007402c44a1805a0ac224dc09305a106960e681a481170bfc045830081ff03fc07e80f9094103fe24d80ff097512662578498895b12b407d84b2895f12d407d84ae89870d2c0cb833a8063170c018449780be01cc15242f384f20bca078c0f1016300240584441822e03c2066c11b01990f26017801b044a1102058c017046500ce0438032803f007c05843a5879204841d2446d85ba0b42065c09101950b6e16d8575059d1106017815e8737053c18a4399850609821b6c21f061d0d5e19483148633097c16742ed805e16da0d0c33903410bae19b835684eb0d141b5406d868a0cea035c39906ee0e6a01bc33704c500d6036806b006e00d40fa81e906ee081a137c3450671014e029827480070cdc0014251805a08ec059422b8156153a111c40d03ea11020ebc1c70a6904a616e830281d30864189406983fa07fc03440c58092013c13a40a185d6125a034c069076d01ee1be83ae80d301a42e8832d01ce07e413785d1065a0c4c0fc83a10ba20cb403482230b1201ec062801b08da03a416a852704d6094428380a080f701a42e8832d00f6039e1138312818b08ac18c407b8ba201a40fc832d0b120c4c18a822b09c2149c135825300f609bc050c04f0b6e039c03b812903ba174a03dc1d706920db2034c1ff00d215dc2e583b680d3174419685770222176c2c480a103f209bc062853f00d1016603d805884df09bc1cc4111844a0c4a062c46d014317442bb85db065a16241898315098602840fc84e104de15cc2db825d06fa0abc2e280e905da031404b40a18aee1744261853f065a0c4c11283150bb616241cc83af014207e400d80a50a0213842e280e904ba0444176810700be0162261c32d062a07e42d9420b8416136410884c28aef15dc0fc84608aef174419681f90aed176e11683188b23164408345d98ade07a22ebc1690281044e095810701c6037416081128aef14942bb45d5823a081a2e9c03f011d01a6034801a8137026c0b045d183fa0f922e7c3490b860dba2e6c2d905a1172e052854e8b6b0d0c19d45b38b6a14c42d945c983460e422bbc4e10aed16de02785b684fb09f417645c780ba019c0ef4391864a0de41c845c581d20b422dec0750b79170e0e081c7067517060e0819c8b33017c2cc45a3862a168c01783128a8f0c9c2a3450580e214122dfc5a9038a077a2dec06303bd16ee09e80ce8b6713842d98569868e15a419c45b985460dba289c0150a2516de10a801a8b4f08542b482608aef0ce42d3800b003215da2dac33b067e)) (q (ReplayFast.packedGroup 6 0x3c40388267030a04d4277418b85360a5c036852f04ca01c4174826682df0514252816f04be16aa0b7c2d3068a060c2a08539013a0e7417285ae80970d140c1804b02de03642d5806d04b614bc038835304ca0e120b7c29b0589036626885aa80970b4c162402581720014111834503ea0094025833b0672068c0cb843b0a820e7412e82e70aa6174c03b404b83fa07d40028345067609942e0826700960dba012c1fd03ea0d140b780190676079c19c81a301b2036c0c3818d004a0d9c162853504ee0b4c1cc830282df07d41a281e701b60cec0d1816f033905de2478538827f07440e5833a821315840c340b981720dec0fa818b0212050c0bb4109827e1184084853f031605340a2813f03fa005c2a281c704b2155a0e3c2ad0569070e29f80170036167c11583c70161062e08481e7015604fc1e1410983fa04220bbc30d08a904260fa810882d70a2c2b14109827e115c09f80818212117422880810452112a09fc3770171042622d830d089e050c18c82aa81cb17542b782d0817307d40fe800504460394084843b096e02e2084c0e5000a0dcc1118005087612dc197822f08e60c94226821b089103960fe81f501ca088c21d843f010309641858219054e1544040800b0aad03960fa843703ea039421d410387760eb42fa83b881cb088c0fa80e504b207f422080150aad03960fe853f044607d400b810301ca02ac15a832f070602c411980230a72070a081c373000903960fa83a3087e0c2c10c82b50132039421e40f1868a09d41b485c10032134205cc2dd002e0b441b9832f01e202e40818497025103c615a80f1070608cc03884e302ee062a000c22f0212121c05083bd06ce0f1409f84df092a000425c413f890a133412384c880d711fc251824b00d501be0a084d280b70d042af404b826a082a01dc4a70be50016002803b073605aa01cc205007200642d5403b800a0f0405582bf03f607d4111832b06fd0016002814f03c500160e7822303ce01bc02d81fb03ea001419c833f0ac617a40e381a304fe0a2c0c3803b06050016016804b00de016c0fd81fd03ea0854118826b04a60964002803b060e0c0c06d82b70591001610684d705b20cec09f8197030e138c00282bb060e0c0c16085a085b30bac1a88167028108362b8833d0921012e037805b03f607d4025832f0a92089c11281e7041a15141fd837f05b21352025c06f00b607ec0f380af0156083402585c9071e0cea0e7c2ff098a073c0f342ff8446079c05580af00de07ec262832f00960e3c19d85e9070e1722037c06f044508760128276841b02ac157803b0bf101be24e806f03c7050c186844480df01bc0f3416b888a159c221406f893a073c03782b5043205ac0a185e682d7079c037c1f500b608ac0fd81fd03ca0de4057820d098605ac0378445061608741dc406f815e08ac03782af06420ce42af825304d60bfc1c4830680df078c0378186841b0c8419d81a3033a1704030820c86430c8c190804a80b7016c0a7853702860db229bc05b029e07940a182b50432179a1e3c2590a3617ac13e859c855b02c42a685f680b7016c0f3421f89ea0f1a037c06f021209da02dc05b039e0c5c04c82190559073e04c821e80b714dc02d80ab0a4202bc197804b071e088c19d81cf091514de04c805b06ae087c0fa81fd01560f1c25d82590445078e01281e3011a09da02dc05b03cd0cf62e1818680b7088c02d833d062a0ca41bf433d8132087c0fa81fd01560b2c19e83c687f701d4031848b03c604fc0c3405b813207ec0fe83fb06f217fc18a821f015602bc025805b071e0cec0d38537038d17fe04c832f062e086415680ab078117f604780768bf717040c345f982120c1a262c14f062d095e26282568bef158c03a84908bd301840318358838f071c0f145e7861e11122e4c5c9039e179a2e4c3590bd205d22d7c2a309da00fc071436d888a0db422140cf866e033a156c2ad0885087e2228443043e0ab20e1c191038606322abc33f09120ce20c1c18306d1139e253833a867b155c25d428780c205da01cc039050e081403a833c86570cac2da85af06861722272c54d0b55005e00b848e89c701c402f81e289b7097c25d4491833a122a247c25f0881095e12b833e85c70974171424984921244123824b09cd0926272848f0492138a26ac5590ac5124e125824909b5124624882450925134e18b854d067d122e1a8833a891307340ce44878912121a059c017001a02ca244c4d3048e135221cc489048a122a206c1fd081910de21c843f045210da2fac29303a5080e0f8838482030ad404c80e58406039408045f38aa60dba0e1c1c302ed031e1be80c689b30a6c13b40fb85c203ea223c17f09b100c62a4803085230a440e943c5843e08741e24325843e087422342d580e20ba20c7c0ed05a905d60ba818e842f0c9410b82ce8be3168418140c785c2031a2f7c09f057d17b603482008bd703ac16a45a580c216922f4c06303c5179e0e3818e8bcb0cec19f834d04c1178e0a881470035178604f854e8adb16cc0db83148a7714ec2b6833a8bbf0d1c2ac45b7853a0a5c03b459d8b3609c219ec1a1067903c615a80f105a1166e02f859a89430d0c1b441bf894206fa2a2c0af0a89088615982b10442027a250c4a1056515ee27f8306831700bc0c54085814a02122a2c0a30035) (q (ReplayFast.packedGroup 6 0x145c078840e801b0014206807d000a034c2a4831707ae0ebc09585cb0b2608ec0fc8057001a0b740948173005200b4011811280af0c5c0fc835700de08ec2c9849100ea170c1a580570a9901f600281ff081a0c5418b806905a6032a037c38f0ae2059c24540578046061a002c0d307ae088c1ab8517000a02040698057080a09642af81950ac60a2c03980f480af088c00280d3080a005e2af83810a3500160698411010207dc1b982230246015c18b80d306ea020418a8549000a0cec19f806d069a149c19981bd03b202b42ae8017058a103c2418400802f0b9c00b81270a55001604080d3000a12d41eb400584460c5c02b823b0b26034c0918005058a0a84207840101fe101a002c2dd08820694002405786e6034c1eb80d304460c5c10c85170102048c08a851702aa0c5418b854905ba11b4167800504ba0d5402b81bd02fe02b4075806e80af015c03e8128824702040fb843a821b049c09784a681030c54040832d01a60f5a06fc3670b8615ea065c32d068a032a023c0e301be0434023411b84b2157c2b185e904fe09c205fc2a901b1020618b80810432034c1548402801b0c5c2c9823b017e0d3c006819d09a502060698411062e148410c80d3010204561118407081e1004078c2690952093c07840818206088c18b82250a42152408a82db0bca066c2f08080822b034c16183ae82130af41bf410381a6080207fc29308ed03c61a0833881b311a41fe829108c5034e18b821901a602c400082a907e9032e19c80cb06de16f42ac40d3835a033605880010755032e1b08184815717042eb4099815602640f340ab8156079a05fc33b0672067403a85588133026400082ab07d102c61bb81f5016102e600083ec816300041f340ab815602c2059c13503ad0016002833a816300041d440af891a124c21c40a783a20392051c13f01c902860b4816d0921027619f8339069e14ba01cc0ff095a11ba012c4d106d1005e16482da801b0034005834f069a0674130833e800b080c168400183f6000424e801703ea11841bb8004802f00040a7800503ce07f40fa8549098a145c016801706ee087c04e80cd02d205040cb802501a607a40728456804b065c1fd83590abe115a00bc14f03ce131401681fd03ea005c055809d0b26032c2694017829e079c2628377005a145c2a481fd04a2005c112854509aa018c1c383fa800b07d40fe8001044600140a781e709ea10ea002c1f503fa00040a782230a2e13140028025044a079c05582af00720b6c040c081054a01cc1c6408187020e6419c40398a2e040c1df40258002053c11184c5000a164c11d81e7005a134c2a6819d069e0ce2000c00106e60dec002400183ea0002009c007002500660ee82708003009423081f5007200640a681450102036405180250032050c0008081056a086418783ca807307d400c814501e202e40f282b501620282000c019029a051401280b9000207f401c80a703ea02ac15a81c3016602bc1a480bf01b3152406640bf817a176404b40af815e060a059c17902fa0dc4057c4f30b55029e01c80250002006405c81f5029a051405381e50026033405e809703d215d408a852d09cd029e1be814d02da05e40be817103ca16cc1b88013058a16dc05f80de807300041be8019029a051405c803903ea02ac15a80b109c900e600c81e5004a000400c80b903ea029c1a4803908ae07f42a480e5024605da050c2ed0b5500e60fa80190172029c000817902fa05c41b88039045e02841a382fd058a037414f80bf0742129a053c33b0172000400c81f5014e07f40128145009a09940f480bd02ee115a053c17902fa0daa00cc01903fa07d40f3802509ea115a00cc0a7000207d40f38025017203c405780a30a9204c400b80d90212006405941098b56153415884ab0bf6042206cc169034616ac2a6833b056212ac06c401783ce028c0fe81f5002e15140b48141032e046a098c00103ce03c40518025014e07f40fa80b90b9e04c40b484570237039406481e902361432098c1e701e2028c05780250a9207f40fa801b09b6115a084c1870bae0632078c1f50103009422b81fd03ea00940404013802608d406240cd84ae006a059c4d1019a0ce2053c02503ea02e400081e703fa029c055809d016503661b08511032102ce0598456819b0d8428881888197068c13285c1021207a2059c5490976097c12e801b02d205040cb80e503d2158405f8553030d012e00d825f067d00961bb800183ea088c05c8005068a00040c18145004a032c02580cd06ea02cc2d5821504b601b4297826500e20ac41a98266809702e4111802500960002066c3750315012e0a2800506ea012c036852f0a620994030807103fa04c410540cb83ca001425282d306ea0d140c1854103fa0e740bb80cd012e0b3427e85a50341000601280b9000a088c1a281f503ce07f4000833b034610ec1a2854106720cec0fa84db073a09742a282e7032e154c03b851d06dd00061ba8223000210ea059c34501b20dbc2e0806c8003032c05984d70a820d1416984a5073a04cc16382e705ca090c2a9836f05460a1c000402581720014111834501e200940fa80ab03fa079c0c182b502de0616279833882df150425280b102ed03c61ba8004804b009405c822303ea00141a28183028a07f4025816f031616ac036852f04ca) (ReplayFast.packedGroup 6 0xeaa015c2f3062500a60278029004200c413e82b7009e00a401580318b5213c2015c279062615642b982b3042a0c540108069005200c4166827d06d600dc0f981e5013100a613c83130ab20b7c2cc40218042099c1a2828300520c4c1b4836b0ab20b9c0184021804208541898029865a009600380b107ad00861318597050a0e1200dc00706fd0046012826e801300240e6803c80130024030813d03f2067429880288013018402c8053027a004400d8009005e0084015802700a207f40ad817d03660a742a8804d03f2067403880f7020e04dc02380c30809011e07b8107026e011c04282c4808f001c023401180c20164029813d00d20c440fc8345002217440d98569033a0dd416a838480c3014c030829b00a2006c19681fd0a110186029813d00c201a419681fd03f206cc28185ad0b76019c1c282d30731018600d80210056009c03081fd0b0e01d403d82c9000e164203ac0e300b9018609581fd00bb001c1d7405983f216ea012c3370049014e0fc813d033a14c42bb85ba80930124000813d038207d40ce85bb06920dba024c06103ea14ba01ec1f90a5d006e09e815f000213a200ac015003500460fc825900a6004201cc06109f5001e01c800703ea15241cf40398142001e01f8006804702c4056400786ee001c1f2400f8072126412280f9097e03e424f84b0800f001c024814b000a14842ad837704320aa420f400786ee0f94003800f004601241bb832d0b12015c20f80e90551003e1bb8049001e00140118059084a0dec03a814702a200f407f825f059a026c2f1400f86ee0dec212800f086501660248023000e016403e814700ae0ddc06c85950839015e16180570bc101661bd83770866046c212404986ee02a2008c31704b20272003c01107be0ddc1be80110842001c213805d08560dec19680490626086402c82c509d608e4154846680b3001c008842700ba10ac28b832d062616241da83c908b20164212401186ee0df4008401b84b21102008c3e5014a02a41968011058a11f2008c0a501520dec196858900d2176c088801b01ce00142128011013e02f402c8461014607a40b181710346037419d811f0682130420d831f083100461d8828f002102a6003842e814b017421a4067819e16b2032c5210009017602e83770859017614a81148093084c189401f827614ea009c4a706d100461d282f4801f146c12c80fe800f0c24082801f0022001c00780130152057402483a70512079a024c105003e02a41ca8309000e00440ae8049009a01742e3807d034e150c19a405d8612041400f8007002202a40ae801300ce019402e80a5016207d40f382070b8e04dc03e80c5055e082a009c01f000e00440828309015205741cb81ad002601f2054c001014b007c050c53f022501fe04680770532078200fc01f019a008c00fc37d003e00fe00080b103ea0fc200fc01f06ee034a00fc105061200fc0ad801f014a01fc16180b306f60cc203fc03f014a0f741ef830b043204041e6403f803e029405f8105007e0b0c14d82210a3e15f409782710352153c10080d100fd00fe18582190226007c05280bf020a0c2415a80a9014200fc0af813d099e160a050c16d02d2032426e84e104aa063c2db403f85620ad406d818d030e0d9c10e401f803e0f6c05f810506120cd4092837b01fa08e41f0401f820a029405f830902420b0c110816906f60cbc05082b30312063400f803f0a1607a2090c37b020a048c186814306120cbc090830b0472086418e82b1056a058c06d818c824b0f7c1f1858f07a9048e21184c703a60fda090c42907f2163c21840a5814a0ad410c830a820b07ec08240b380fa147c059857c81fb0b0c07e823e822b0d7c10882f482270ddc212410586ee07dc20b4035811200d201dc125025a0414139804f04a600ea028c0510ac903fe0b58338807b171401e405b81ea02c405f80ff081e088c185821900b503fe0588223094a101202dc05b080903d61f78001082103c61618306817302e4207405b854e0a3402d835c81a7159c20f40bf80fa02860a1830c80fb02fc002807d01420ddc21740bf816201f400280ad83ea1172050c00500fa102204cc3ff040101f603e8555016200041f9407d80fa0ddc2aa841c80fb01f404c83d680fb00042aa8400807b152c0b9400d84ba160a002c00506f60034069800500470ddc1db400d807a003405282b5043200f40068501000a07e42e58377004500f618b800d03fe034c01e800d00eb07e420a403d800a0ddc002800d0142034c03a8315043200f403e40a186ee01a203ec2a9076501d60fc800c807b0ccc2c9823b0142124403a85c30ac6061c01e854c801b00141bb80d3076e0014006837701a610ca006c00506ee03c407a800500fa0df418b8225045a086418a83330a9202fc00680ac817f02fc04f801b00b2058426a807503de122a07ac00506ee034c219807d0a920c5c11285e1000a0c54078833301a6064c05f820081e30014069851706ee0f92064c2b1056a027c16540bf82d214ca056c46508d604841e94081867e177c19d407d81a601f40fb8413062e0864154407d800a0c5c10c807d0a2e0ddc05f407d862e086406983d880df00540644057844a0ac2014c06100ea16e2011c453001b117c225824d08b1001600281ff000a103400680d3062e08641eb8401080e)))) (q (q (ReplayFast.packedGroup 5 0xcea02fc00b0a8e0144133802b0035014601a800b0a920bec024c36f0083043402e4035805e002c180830706c2010408e80348083002c2a3802f060e0d8419c802b0042006a01ac5690676177411b402f8016151c01582750035002e0058041005e0c541898035036601b419d808103da0b4400381c880830cb401b40318a2e00da005c0310082002c0fa81fb015501060fa803106c60cec0588327088e00040178531062e085411881fb01be14142e085bf058601bc084403180020c540a9802f006a07142b585c30b7a15e4130812906d207d4053402f8a920cfc19c834706c60d9418a81af005e154c02485a2805f0ce41b18315067e06bc2e1805f03be0ce4000834500a100ae2a4806300e200bc0158339032a0d1c1b183650b46154c07d805c805700bc2e180710a9200ac2e680ed05c607dc018855300fd00ae017807100c600ac14c8519068e12bc2de402b84c215640ac856b00560c5a017c07100c615a401780770082161413040418a92173407681ef09cd00be2a3800700e2018c2a4833f067206540cc8077094e01d41b083150626168c017817505c2010403c80c104f501d6031807480ef018c14f80758b0200da039c303056e0c1a038c37500d20264031c37500020df41f7403980720cea030c063099e018200cc01906e1019e1bb822280c70c1412c806183ea160a02ec0cd00b90136079804c803b143c0ff801c80b3001c201800107d1014e003840480a3001c208404f800e1022026c2cd0731012e1948524808f013c12f809f056900ae1b181af067500a602780290ad600ac11e826100c601cc009402b80520dc42b58035004200ac1048315008e0dec05d804b06860e42025c263050a085a023c525062a00ac01a8021041215ac02780470502132c2f18036808f0c54294802b006a00841048029009e0da4283828506b6059428385310b0e011c025849b01d6025403b808903d203741e04047836e05242f6403d82a600de00383d680570b4416683150052141c1b481b7033e013c01080350626085401581b70002079426581df012e0ae42cd402b836e0084034802a806b00a4010837106d2141c14283130ab2085413180310b9a128400d4031859a00d4181402b83e60802014c02104f200ac18983150052156410a8031053e15cc2d482d1071603b406380370b6a006a01bc037007314c41b5403180560c4c18a82790ab200a42b984ed05460b44043803102760bb40df8093012a00e42b880dd0b1900e61be85b08063001c0158313042a09e406b848100420dfc18a8031028e05241eb403180420c4c13c857306f20854151808d010e00e402785ef02ea) (q (ReplayFast.packedGroup 4 0xa6c2e7854909fe000419684af0076004c00c8201021e042c00d400380160a6c2a4857f0006003c00081db065a12bc0ee81d5002604e403481170032080400dc33703e5003e001800b0536173c0dc800300160a6c2e7800f03be0056005856d0362175a007c00b053609cc12c857f001e00942d0400f80160a6c0394003801615fc14d83070b9e15242b48581002a000c16082e1006617f2001c00b05360dbc007801504e6096400183370a7a01a42bf85690a9216841778139022e07cc08140158016003c18b8521053614f4034836f0afe09b40da833f04e201cc2d08061002a1222007c00b0b660a6c29e80690afe0c4415384d90376009c02a80730b41002e005800502a2055c01b400b805e0cb4020801b001600bc1968043010613dc29e802b0be2002c01585690a8e0904017832d0036007427b80430a7a020c022806901e20014188800f003e173c18381f501ca035425e400f800a1424289833f0606013400783cf0b2a0f4200dc035005e0cb400d82f705f2001401e800b0a8e00ac2b48241062202bc035853d00d20dbc2a4817b011e04e41078248808307ec01b401b805e152400d836100820c0a00dc00b0a8e00ac2b4833b067217740288267003501461c981b3062e0b442d34035801615a42a4803500a2017c04585150356) (ReplayFast.packedGroup 3 0x9bc0ac806d0012089c1bb800d01960042006c06d04de00840f881cb05a2007427c4009800602c4036858b062e161c28440038162000c2c5803680070dd42a48345016209bc0ac806d0006004c016803100120c4428485e3016a02dc13a80270122148c0068553030203840878028802702c41378159004a0d141378549065a145c2c584af004e004c13a85e304d609e40778553023200a2001c0030589009e2c584f3095d007e0588052803b01b413781eb0041006e003805a8033001c2054015800e03d2009c0390629003e00384068007001c00182228017001c20040038a92002c14d80030092005400180890016))) (q (ReplayFast.packedGroup 2 0x34008800505420d741a0833900261494025817d003208140044013802200340328147017200fc150805d001e0a5423c800105e20c4416b8047059d004601f8036801b006c011804e8003014c003800107d5002e02c800d0b2a02c4005400d86ee088c00b801e801311c423d831b08e9000e03380030162) (q (ReplayFast.packedGroup 1 0x1524000800b000a00240a3805700b9002e000800d001212cc02e400980160052000c03f0172003c14a800906ba0d042af8000801300fc00780b9052a) (ReplayFast.packedGroup 0 0x3800d0002004425a8003002900061118011001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11725 : (runProg 5 (evenMask 217) (s11725,get4 s11725 0) p11725).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h46 h52 h54 h60 h64 h94 h96 h100 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have u188 := (R (R u60 (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u61 := (R (R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64) u190 190)
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s11725 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u94 Z1547 94) u96 96),(R (R Z5316 u26 26) u27 27),(R u1 Z5 1)⟩,⟨(R u71 Z364 71),(R u71 Z2016 71),Z6786,(R u71 Z364 71)⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z2503 u110 110) u128 128),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1008,(R u123 Z3254 123),Z1008,Z1008⟩⟩,⟨⟨(R u65 Z64 65),Z1743,(R Z5383 u26 26),(R u65 Z64 65)⟩,⟨Z473,(R Z2077 u100 100),Z6938,Z473⟩,⟨(R u32 Z774 32),(R u123 Z2644 123),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1073,(R (R Z4420 u29 29) u63 63),Z1073,Z1073⟩⟩,⟨⟨(R Z189 u100 100),(R Z1816 u100 100),(R (R (R Z5427 u27 27) u29 29) u53 53),(R Z189 u100 100)⟩,⟨Z526,Z2275,(R Z7440 u44 44),Z526⟩,⟨(R (R Z859 u89 89) u113 113),Z2825,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u71 Z1158 71),(R (R (R Z4812 u12 12) u27 27) u63 63),(R u71 Z1158 71),(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1919,(R (R (R Z5583 u29 29) u53 53) u63 63),(R u71 Z321 71)⟩,⟨(R Z597 u92 92),Z2434,Z7713,(R Z597 u92 92)⟩,⟨Z916,Z2910,Z916,Z916⟩,⟨Z1231,(R (R Z5083 u20 20) u26 26),Z1231,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1604 u96 96),(R (R Z5321 u26 26) u27 27),(R u65 Z21 65)⟩,⟨(R u71 Z368 71),(R u71 Z2022 71),Z6831,(R u71 Z368 71)⟩,⟨(R u7 Z710 7),Z2560,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1018 u92 92),Z3357,(R Z1018 u92 92),(R Z1018 u92 92)⟩⟩,⟨⟨(R u65 Z68 65),Z1756,(R Z5398 u26 26),(R u65 Z68 65)⟩,⟨Z481,(R (R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58) u170 170),(R Z6980 u52 52),Z481⟩,⟨Z795,Z2696,Z795,Z795⟩,⟨Z1079,(R (R (R Z4753 u12 12) u20 20) u27 27),Z1079,Z1079⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u36 Z1825 36),(R Z5536 u29 29),(R u71 (R u65 Z221 65) 71)⟩,⟨Z541,(R (R Z2292 u100 100) u124 124),(R Z7464 u44 44),Z541⟩,⟨Z899,Z2855,Z899,Z899⟩,⟨(R u71 Z1167 71),(R (R Z4888 u12 12) u63 63),(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z5787 u63 63),(R u71 Z326 71)⟩,⟨Z632,Z2449,(R (R Z7813 u44 44) u52 52),Z632⟩,⟨Z945,(R (R Z2925 u118 118) u128 128),Z945,Z945⟩,⟨(R (R Z1388 u89 89) u92 92),(R (R Z5092 u20 20) u27 27),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u32 (R u28 Z1623 28) 32),(R (R (R Z5326 u26 26) u27 27) u63 63),(R u65 Z29 65)⟩,⟨(R u65 Z415 65),(R u36 Z2042 36),Z6849,(R u65 Z415 65)⟩,⟨(R u71 Z740 71),Z2602,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1022 u92 92),Z3756,(R Z1022 u92 92),(R Z1022 u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1760 u100 100),(R Z5409 u26 26),(R u7 (R u1 Z89 1) 7)⟩,⟨Z487,(R (R (R Z2183 u105 105) u110 110) u122 122),Z7063,Z487⟩,⟨(R Z805 u96 96),(R (R Z2716 u100 100) u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u94 Z1104 94),(R (R Z4788 u12 12) u26 26),(R u94 Z1104 94),(R u94 Z1104 94)⟩⟩,⟨⟨Z291,Z1899,(R (R Z5550 u29 29) u63 63),Z291⟩,⟨Z573,(R (R (R Z2344 u105 105) u110 110) u125 125),(R Z7520 u52 52),Z573⟩,⟨Z906,Z2872,Z906,Z906⟩,⟨(R u71 Z1175 71),(R Z5020 u63 63),(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1971 u110 110) u118 118),(R u61 Z6431 61),(R u71 Z330 71)⟩,⟨Z646,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),Z646,Z646⟩,⟨Z964,(R (R Z2930 u118 118) u128 128),Z964,Z964⟩,⟨Z1487,(R (R (R Z5114 u20 20) u29 29) u63 63),Z1487,Z1487⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1712,(R Z5364 u26 26),(R u65 Z33 65)⟩,⟨Z440,Z2064,Z6894,Z440⟩,⟨(R u71 Z748 71),(R (R Z2612 u118 118) u122 122),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1064,(R (R Z4254 u26 26) u27 27),Z1064,Z1064⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u36 Z1773 36),(R (R Z5421 u27 27) u29 29),(R u71 (R u65 Z127 65) 71)⟩,⟨Z492,(R u123 Z2234 123),(R Z7268 u44 44),Z492⟩,⟨(R Z810 u96 96),(R (R (R Z2766 u113 113) u118 118) u125 125),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u94 Z1116 94),(R (R Z4802 u12 12) u27 27),(R u94 Z1116 94),(R u94 Z1116 94)⟩⟩,⟨⟨Z296,Z1905,(R (R Z5571 u29 29) u63 63),Z296⟩,⟨Z585,Z2428,(R Z7701 u44 44),Z585⟩,⟨Z911,Z2876,Z911,Z911⟩,⟨Z1220,(R (R Z5078 u20 20) u26 26),Z1220,Z1220⟩⟩,⟨⟨(R u7 Z339 7),(R u71 Z2007 71),(R u61 (R Z6683 u52 52) 61),(R u7 Z339 7)⟩,⟨Z653,Z2487,Z653,Z653⟩,⟨Z997,(R u123 (R u121 Z3058 121) 123),Z997,Z997⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5203 u26 26),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1590,(R (R Z5317 u26 26) u27 27),(R u1 Z6 1)⟩,⟨(R u71 Z365 71),(R u71 Z2018 71),Z6788,(R u71 Z365 71)⟩,⟨Z679,(R (R Z2504 u110 110) u128 128),Z679,Z679⟩,⟨Z1009,Z3257,Z1009,Z1009⟩⟩,⟨⟨(R u65 Z65 65),Z1744,(R Z5387 u26 26),(R u65 Z65 65)⟩,⟨Z476,(R Z2078 u100 100),Z6939,Z476⟩,⟨Z785,(R u123 Z2657 123),Z785,Z785⟩,⟨Z1074,(R (R Z4736 u12 12) u27 27),Z1074,Z1074⟩⟩,⟨⟨(R Z190 u100 100),Z1817,(R (R Z5472 u27 27) u63 63),(R Z190 u100 100)⟩,⟨Z529,Z2281,(R Z7457 u44 44),Z529⟩,⟨Z864,Z2852,Z864,Z864⟩,⟨(R u71 Z1161 71),(R (R (R Z4825 u12 12) u29 29) u63 63),(R u71 Z1161 71),(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z322 71),Z1920,(R Z5716 u63 63),(R u71 Z322 71)⟩,⟨(R Z598 u92 92),Z2438,Z7769,(R Z598 u92 92)⟩,⟨Z917,Z2911,Z917,Z917⟩,⟨(R Z1232 u96 96),(R (R Z5085 u20 20) u26 26),(R Z1232 u96 96),(R Z1232 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u32 (R u28 Z1611 28) 32),(R (R Z5322 u26 26) u27 27),(R u65 Z22 65)⟩,⟨(R u71 Z369 71),(R u71 Z2023 71),Z6832,(R u71 Z369 71)⟩,⟨(R u71 Z733 71),(R (R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58) u178 178),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1019,Z3422,Z1019,Z1019⟩⟩,⟨⟨(R u65 Z69 65),Z1757,(R Z5400 u26 26),(R u65 Z69 65)⟩,⟨Z482,(R (R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58) u170 170),(R Z6990 u52 52),Z482⟩,⟨Z797,Z2699,Z797,Z797⟩,⟨Z1082,(R (R (R Z4767 u12 12) u20 20) u63 63),Z1082,Z1082⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u36 Z1831 36),(R (R Z5541 u29 29) u63 63),(R u71 (R u65 Z231 65) 71)⟩,⟨Z543,(R (R Z2293 u100 100) u124 124),Z7469,Z543⟩,⟨Z903,Z2864,Z903,Z903⟩,⟨(R u71 Z1169 71),(R (R Z4893 u12 12) u63 63),(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z327 71),Z1951,(R Z5801 u63 63),(R u71 Z327 71)⟩,⟨Z638,Z2451,(R (R Z7828 u44 44) u52 52),Z638⟩,⟨Z947,(R (R Z2926 u118 118) u128 128),Z947,Z947⟩,⟨(R u94 Z1475 94),(R (R (R Z5094 u20 20) u27 27) u45 45),(R u94 Z1475 94),(R u94 Z1475 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u65 Z1689 65),(R (R Z5330 u26 26) u29 29),(R u65 Z30 65)⟩,⟨(R u65 Z418 65),Z2044,Z6851,(R u65 Z418 65)⟩,⟨(R u71 Z742 71),(R (R (R Z2607 u113 113) u118 118) u122 122),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1056,Z3866,Z1056,Z1056⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1761 u100 100),(R (R (R Z5414 u26 26) u53 53) u63 63),(R u71 (R u65 Z115 65) 71)⟩,⟨Z488,(R (R (R Z2185 u105 105) u110 110) u122 122),Z7074,Z488⟩,⟨(R Z807 u96 96),(R (R Z2717 u100 100) u124 124),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u94 Z1107 94),(R (R Z4789 u12 12) u26 26),(R u94 Z1107 94),(R u94 Z1107 94)⟩⟩,⟨⟨Z293,Z1900,(R (R Z5558 u29 29) u63 63),Z293⟩,⟨Z574,(R (R Z2345 u110 110) u125 125),(R Z7608 u44 44),Z574⟩,⟨Z908,Z2873,Z908,Z908⟩,⟨(R u32 Z1197 32),(R Z5028 u63 63),(R u32 Z1197 32),(R u32 Z1197 32)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1974 u110 110) u118 118),(R u61 (R Z6623 u52 52) 61),(R u71 Z331 71)⟩,⟨Z647,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),Z647,Z647⟩,⟨Z966,(R u123 (R u121 Z3055 121) 123),Z966,Z966⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R Z5147 u20 20) u63 63),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u36 Z1723 36),(R Z5368 u26 26),(R u65 Z34 65)⟩,⟨Z467,Z2070,Z6924,Z467⟩,⟨(R u71 Z749 71),Z2632,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1067,(R (R Z4310 u26 26) u63 63),Z1067,Z1067⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),(R Z1813 u100 100),(R (R (R Z5423 u27 27) u29 29) u45 45),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R Z514 u12 12) u27 27),(R Z2237 u105 105),Z7299,(R (R Z514 u12 12) u27 27)⟩,⟨(R u65 Z840 65),(R (R (R Z2767 u113 113) u118 118) u125 125),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u94 Z1119 94),(R (R Z4806 u12 12) u27 27),(R u94 Z1119 94),(R u94 Z1119 94)⟩⟩,⟨⟨Z298,Z1909,(R (R Z5573 u29 29) u53 53),Z298⟩,⟨Z587,Z2429,Z7705,Z587⟩,⟨Z912,Z2877,Z912,Z912⟩,⟨Z1221,(R (R Z5079 u20 20) u26 26),Z1221,Z1221⟩⟩,⟨⟨(R u71 Z361 71),(R u71 Z2010 71),(R u61 Z6687 61),(R u71 Z361 71)⟩,⟨Z654,Z2489,Z654,Z654⟩,⟨Z999,(R u123 (R u121 Z3059 121) 123),Z999,Z999⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R Z5221 u27 27) u63 63),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1600 u96 96),(R (R (R Z5319 u26 26) u27 27) u45 45),(R u1 Z15 1)⟩,⟨(R u71 Z366 71),(R u71 Z2019 71),(R Z6789 u44 44),(R u71 Z366 71)⟩,⟨(R u94 Z692 94),(R Z2505 u128 128),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1012,(R (R Z3261 u125 125) u128 128),Z1012,Z1012⟩⟩,⟨⟨(R u65 Z66 65),Z1746,(R (R (R Z5396 u26 26) u45 45) u63 63),(R u65 Z66 65)⟩,⟨Z479,(R Z2079 u100 100),Z6941,Z479⟩,⟨Z788,(R Z2662 u113 113),Z788,Z788⟩,⟨Z1075,(R (R Z4750 u12 12) u63 63),Z1075,Z1075⟩⟩,⟨⟨(R Z191 u100 100),(R u36 Z1819 36),(R (R Z5498 u27 27) u63 63),(R Z191 u100 100)⟩,⟨Z531,(R (R Z2289 u100 100) u124 124),Z7461,Z531⟩,⟨Z892,Z2853,Z892,Z892⟩,⟨(R u71 Z1163 71),(R Z4849 u12 12),(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z324 71),Z1922,(R Z5724 u63 63),(R u71 Z324 71)⟩,⟨Z599,Z2441,Z7771,Z599⟩,⟨(R (R Z938 u20 20) u27 27),Z2914,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u94 Z1331 94),(R (R (R Z5087 u20 20) u26 26) u63 63),(R u94 Z1331 94),(R u94 Z1331 94)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 (R u28 Z1612 28) 32),(R (R (R Z5323 u26 26) u27 27) u53 53),(R u65 Z23 65)⟩,⟨(R u71 Z370 71),Z2030,Z6834,(R u71 Z370 71)⟩,⟨(R u71 Z736 71),(R (R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58) u178 178),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1020 u92 92),Z3428,(R Z1020 u92 92),(R Z1020 u92 92)⟩⟩,⟨⟨(R u65 Z70 65),Z1758,(R (R Z5402 u26 26) u63 63),(R u65 Z70 65)⟩,⟨Z484,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z7060,Z484⟩,⟨Z799,Z2705,Z799,Z799⟩,⟨Z1088,(R (R Z4769 u12 12) u27 27),Z1088,Z1088⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R Z5545 u29 29),(R u71 (R u65 Z232 65) 71)⟩,⟨Z544,Z2336,(R Z7470 u44 44),Z544⟩,⟨Z904,Z2865,Z904,Z904⟩,⟨(R u71 Z1171 71),(R (R Z4905 u20 20) u26 26),(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z328 71),Z1957,(R (R (R Z5834 u45 45) u53 53) u63 63),(R u71 Z328 71)⟩,⟨Z641,Z2452,Z641,Z641⟩,⟨Z948,(R Z2927 u118 118),Z948,Z948⟩,⟨(R u94 Z1476 94),(R (R Z5099 u20 20) u27 27),(R u94 Z1476 94),(R u94 Z1476 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u65 Z1692 65),(R (R (R Z5336 u26 26) u29 29) u53 53),(R u65 Z31 65)⟩,⟨(R u65 Z424 65),(R u36 Z2047 36),(R Z6859 u44 44),(R u65 Z424 65)⟩,⟨(R u71 Z745 71),(R (R (R Z2608 u113 113) u118 118) u122 122),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1058,(R Z4124 u20 20),Z1058,Z1058⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1762 u100 100),(R (R Z5416 u26 26) u63 63),(R u71 (R u65 Z125 65) 71)⟩,⟨Z489,(R (R (R Z2187 u105 105) u110 110) u122 122),Z7075,Z489⟩,⟨(R Z808 u96 96),(R (R Z2718 u100 100) u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u94 Z1110 94),(R (R Z4792 u12 12) u26 26),(R u94 Z1110 94),(R u94 Z1110 94)⟩⟩,⟨⟨Z294,Z1902,(R (R Z5560 u29 29) u45 45),Z294⟩,⟨Z581,(R (R (R Z2346 u105 105) u110 110) u125 125),(R Z7614 u44 44),Z581⟩,⟨Z909,Z2874,Z909,Z909⟩,⟨Z1209,(R (R Z5057 u20 20) u26 26),Z1209,Z1209⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1975 u110 110) u118 118),(R u61 Z6635 61),(R u71 Z332 71)⟩,⟨Z649,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),Z649,Z649⟩,⟨Z968,(R u123 (R u121 Z3056 121) 123),Z968,Z968⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5156 u20 20) u63 63),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u36 Z1724 36),(R (R Z5372 u26 26) u63 63),(R u65 Z62 65)⟩,⟨Z469,Z2072,Z6925,Z469⟩,⟨(R u71 Z751 71),(R (R (R (R Z2637 u49 49) u52 52) u59 59) u179 179),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1070,(R (R Z4314 u27 27) u29 29),Z1070,Z1070⟩⟩,⟨⟨Z181,(R Z1814 u100 100),(R (R Z5424 u27 27) u29 29),Z181⟩,⟨Z522,Z2269,Z7300,Z522⟩,⟨(R u65 Z843 65),(R (R Z2769 u118 118) u125 125),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1125 u118 118),(R (R Z4807 u12 12) u27 27),(R Z1125 u118 118),(R Z1125 u118 118)⟩⟩,⟨⟨(R u71 Z318 71),Z1911,(R (R Z5576 u29 29) u63 63),(R u71 Z318 71)⟩,⟨(R Z593 u92 92),Z2430,Z7707,(R Z593 u92 92)⟩,⟨Z913,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z913,Z913⟩,⟨Z1227,(R (R (R Z5080 u20 20) u26 26) u45 45),Z1227,Z1227⟩⟩,⟨⟨(R u71 Z362 71),(R u71 Z2012 71),(R u61 (R (R Z6695 u44 44) u52 52) 61),(R u71 Z362 71)⟩,⟨Z657,Z2498,Z657,Z657⟩,⟨Z1000,(R u123 (R u121 Z3060 121) 123),Z1000,Z1000⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5276 u63 63),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z1603 u96 96),(R (R Z5320 u26 26) u27 27),(R u65 Z20 65)⟩,⟨(R u71 Z367 71),(R u71 Z2021 71),(R Z6814 u44 44),(R u71 Z367 71)⟩,⟨(R Z700 u110 110),(R (R Z2506 u110 110) u128 128),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1017 u92 92),Z3351,(R Z1017 u92 92),(R Z1017 u92 92)⟩⟩,⟨⟨(R u65 Z67 65),Z1755,(R Z5397 u26 26),(R u65 Z67 65)⟩,⟨Z480,(R Z2082 u100 100),(R Z6957 u52 52),Z480⟩,⟨Z791,Z2693,Z791,Z791⟩,⟨Z1077,(R (R (R Z4752 u12 12) u20 20) u26 26),Z1077,Z1077⟩⟩,⟨⟨(R Z192 u100 100),(R u36 Z1822 36),(R Z5532 u29 29),(R Z192 u100 100)⟩,⟨Z540,(R Z2291 u124 124),Z7463,Z540⟩,⟨Z894,Z2854,Z894,Z894⟩,⟨(R u71 Z1165 71),(R (R (R Z4882 u12 12) u45 45) u63 63),(R u71 Z1165 71),(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z325 71),Z1923,Z5769,(R u71 Z325 71)⟩,⟨Z626,Z2443,Z7777,Z626⟩,⟨Z944,Z2923,Z944,Z944⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z5088 u20 20) u27 27) u29 29),(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u32 Z1614 32),(R (R Z5324 u26 26) u27 27),(R u65 Z28 65)⟩,⟨Z386,(R u36 Z2041 36),Z6848,Z386⟩,⟨(R u71 Z739 71),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1021 u92 92),Z3505,(R Z1021 u92 92),(R Z1021 u92 92)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1759 u100 100),(R (R Z5407 u26 26) u63 63),(R u65 Z71 65)⟩,⟨Z486,Z2177,Z7061,Z486⟩,⟨Z802,(R (R Z2713 u100 100) u124 124),Z802,Z802⟩,⟨Z1103,(R (R (R Z4784 u12 12) u26 26) u27 27),Z1103,Z1103⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1871,(R (R Z5547 u29 29) u53 53),(R u71 (R u65 Z233 65) 71)⟩,⟨Z545,(R (R (R Z2342 u105 105) u110 110) u125 125),(R Z7510 u52 52),Z545⟩,⟨Z905,Z2866,Z905,Z905⟩,⟨(R u71 Z1174 71),(R Z5011 u63 63),(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z329 71),Z1963,(R u61 Z6031 61),(R u71 Z329 71)⟩,⟨Z644,Z2453,Z644,Z644⟩,⟨Z954,(R (R Z2928 u118 118) u128 128),Z954,Z954⟩,⟨(R u94 Z1481 94),(R (R (R Z5101 u20 20) u27 27) u63 63),(R u94 Z1481 94),(R u94 Z1481 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u65 Z1698 65),(R (R (R Z5339 u26 26) u29 29) u63 63),(R u65 Z32 65)⟩,⟨(R (R Z436 u89 89) u105 105),Z2059,(R (R Z6879 u44 44) u52 52),(R (R Z436 u89 89) u105 105)⟩,⟨(R u71 Z746 71),(R (R (R Z2611 u113 113) u118 118) u122 122),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1062,(R (R Z4128 u20 20) u26 26),Z1062,Z1062⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1764 u100 100),(R (R Z5420 u27 27) u29 29),(R u71 (R u65 Z126 65) 71)⟩,⟨Z491,(R u123 Z2221 123),Z7077,Z491⟩,⟨(R Z809 u96 96),Z2761,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u94 Z1113 94),(R (R (R Z4798 u12 12) u26 26) u63 63),(R u94 Z1113 94),(R u94 Z1113 94)⟩⟩,⟨⟨Z295,Z1903,(R (R (R Z5565 u29 29) u45 45) u63 63),Z295⟩,⟨Z583,Z2401,(R Z7641 u52 52),Z583⟩,⟨Z910,Z2875,Z910,Z910⟩,⟨Z1215,(R (R (R Z5073 u20 20) u26 26) u27 27),Z1215,Z1215⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z1976 u110 110) u118 118),(R u61 (R Z6675 u44 44) 61),(R u71 Z333 71)⟩,⟨Z651,Z2485,Z651,Z651⟩,⟨Z969,(R u123 (R u121 Z3057 121) 123),Z969,Z969⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5199 u26 26),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u36 Z1726 36),(R (R Z5381 u26 26) u63 63),(R u65 Z63 65)⟩,⟨Z470,Z2076,Z6927,Z470⟩,⟨Z758,(R (R (R Z2638 u52 52) u59 59) u179 179),Z758,Z758⟩,⟨Z1072,(R (R Z4408 u29 29) u53 53),Z1072,Z1072⟩⟩,⟨⟨Z184,(R Z1815 u100 100),(R (R Z5425 u27 27) u29 29),Z184⟩,⟨Z525,Z2272,Z7302,Z525⟩,⟨(R u65 Z849 65),(R (R (R Z2770 u113 113) u118 118) u125 125),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1135 7),(R (R Z4810 u12 12) u27 27),(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z320 71),Z1914,(R (R Z5580 u29 29) u63 63),(R u71 Z320 71)⟩,⟨(R Z596 u92 92),Z2431,(R Z7708 u44 44),(R Z596 u92 92)⟩,⟨Z915,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z915,Z915⟩,⟨(R Z1229 u96 96),(R (R Z5081 u20 20) u26 26),(R Z1229 u96 96),(R Z1229 u96 96)⟩⟩,⟨⟨(R u71 Z363 71),(R u71 Z2013 71),Z6785,(R u71 Z363 71)⟩,⟨Z663,(R (R Z2501 u110 110) u128 128),Z663,Z663⟩,⟨Z1003,(R (R u123 Z3069 123) u124 124),Z1003,Z1003⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R (R Z5313 u26 26) u27 27) u29 29),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11725 ok11725)
