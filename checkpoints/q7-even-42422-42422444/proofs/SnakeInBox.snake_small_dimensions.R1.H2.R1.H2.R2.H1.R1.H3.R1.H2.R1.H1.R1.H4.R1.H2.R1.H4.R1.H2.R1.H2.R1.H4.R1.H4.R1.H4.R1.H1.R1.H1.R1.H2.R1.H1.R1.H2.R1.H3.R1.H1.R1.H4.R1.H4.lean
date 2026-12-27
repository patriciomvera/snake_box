import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s38684 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539285) (lf 90117) (lf 90117)) (node (lf 11476967587) (lf 1035913683047612444) (lf 11476967587) (lf 11476967587)) (node (lf 126457663258818) (lf 6272523563778688778248) (lf 126457663258818) (lf 126457663258818)) (node (lf 125909249589412) (lf 909828290133966874) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 352267) (lf 2684551175) (lf 352267) (lf 352267)) (node (lf 1053937981793255562) (lf 1026920777309929512) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 121510062301325) (lf 882780300735184904) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449960527) (lf 765703203097755686) (lf 7449960527) (lf 7449960527))) (node (node (lf 1543675923) (lf 1116992771199516679) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 7896161321232462676012) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530437) (lf 7453277316283856453644) (lf 119311307530437) (lf 119311307530437)) (node (lf 893021) (lf 1071961177267748926) (lf 893021) (lf 893021))) (node (node (lf 10537361555) (lf 3892641816) (lf 10537361555) (lf 10537361555)) (node (lf 12819308721) (lf 1035945568885194810) (lf 12819308721) (lf 12819308721)) (node (lf 14967005387) (lf 6272586621870053474326) (lf 14967005387) (lf 14967005387)) (lf 3195173))) (node (node (node (lf 1335435) (lf 3457381) (lf 1335435) (lf 1335435)) (node (lf 15369281699) (lf 7822239228152575868956) (lf 15369281699) (lf 15369281699)) (node (lf 14564270277) (lf 6272568599774962565128) (lf 14564270277) (lf 14564270277)) (node (lf 57731273498665) (lf 855785095008075808) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 6346382602072256233604) (lf 819740903416971292) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577771) (lf 954875276826345512) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449862223) (lf 6272559594774731063308) (lf 7449862223) (lf 7449862223)) (node (lf 15973843120) (lf 7674755353052736733222) (lf 15973843120) (lf 15973843120))) (node (node (lf 10182981044251920580612) (lf 1035937872303685643) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638307581975) (lf 1026920777309962294) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151126) (lf 909804097522712588) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3449251) (lf 8191264200311683235902) (lf 3449251) (lf 3449251))) (node (node (lf 88521223397525) (lf 1116987273641295896) (lf 88521223397525) (lf 88521223397525)) (node (lf 1663171) (lf 9150539933640156676168) (lf 1663171) (lf 1663171)) (node (lf 1810645) (lf 7969741119849947774998) (lf 1810645) (lf 1810645)) (lf 3391789))) (node (node (node (lf 9463472261) (lf 3309935) (lf 9463472261) (lf 9463472261)) (node (lf 127005338427555) (lf 9150485866255372320796) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980291) (lf 7453223270889304653832) (lf 13758980291) (lf 13758980291)) (node (lf 13355938164705535279146) (lf 6494001601647080685604) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1433745) (lf 112155286634507) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 1117018059967332392) (lf 7449485359) (lf 7449485359)) (node (lf 5436448785) (lf 7453160222693544607756) (lf 5436448785) (lf 5436448785)) (node (lf 135255098540210) (lf 7231979454286396899370) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 84023517546408279781031942) (lf 1117009265149542484) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 7896161326730020814902) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603593) (lf 6051252713483388846100) (lf 48934106603593) (lf 48934106603593)) (lf 3162383)) (node (node (lf 6375612447) (lf 918844280247222296) (lf 6375612447) (lf 6375612447)) (node (lf 112713432342723) (lf 8634040108973627719756) (lf 112713432342723) (lf 112713432342723)) (node (lf 5973352481) (lf 7969876227838769135638) (lf 5973352481) (lf 5973352481)) (lf 3473723))) (node (node (node (lf 22541666230281) (lf 3219847) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112224777) (lf 9150620974244193681436) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551661581) (lf 7453277314084833198088) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742765) (lf 855785095276511268) (lf 7315742765) (lf 7315742765))) (node (node (lf 5435957257) (lf 954857688331354156) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 1035922479140782124) (lf 16040583343) (lf 16040583343)) (node (lf 1745107) (lf 7453205258689818394636) (lf 1745107) (lf 1745107)) (node (lf 16712130743) (lf 7231979457584931782704) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143619751945) (lf 1117021358502264843) (lf 18143619751945) (lf 18143619751945)) (node (lf 11584825526706189451290) (lf 963880277192015930) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 66526426767385) (lf 855785094202769428) (lf 66526426767385) (lf 66526426767385)) (lf 3490073)) (node (node (lf 14966841503) (lf 1026938369496236056) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167502018) (lf 8486529212276024311894) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007331) (lf 6125057707475405668378) (lf 15504007331) (lf 15504007331)) (lf 3375437)))) (node (node (node (node (lf 155655) (lf 3539287) (lf 155655) (lf 155655)) (node (lf 12013854883) (lf 774704901707366428) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 7674476113383164837896) (lf 1646665) (lf 1646665)) (node (lf 61029942616103) (lf 7969876230037792391194) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1400971) (lf 100064886702104) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 109955995090984) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132676) (lf 909801898499457032) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503516619794991923246) (lf 792724800862027814) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10403094675) (lf 112159514787898) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 9150539918246993887276) (lf 12282388643) (lf 12282388643)) (node (lf 121510599237829) (lf 909828289194442764) (lf 121510599237829) (lf 121510599237829)) (node (lf 1941725) (lf 936859785516154954) (lf 1941725) (lf 1941725))) (node (node (lf 18143888236565) (lf 117653515862040) (lf 18143888236565) (lf 18143888236565)) (node (lf 104465954111648) (lf 1117018059967332410) (lf 104465954111648) (lf 104465954111648)) (node (lf 122060556353738) (lf 693636812966674454) (lf 122060556353738) (lf 122060556353738)) (lf 3227943))) (node (node (node (lf 1597603) (lf 3424615) (lf 1597603) (lf 1597603)) (node (lf 15369281669) (lf 918820090991296540) (lf 15369281669) (lf 15369281669)) (node (lf 14564270217) (lf 675614717875765256) (lf 14564270217) (lf 14564270217)) (node (lf 66527500738633) (lf 1071957877122252832) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7527046286980775231620) (lf 954848892238331932) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304007577765) (lf 1053954470104891432) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040730831) (lf 7231790286609372577804) (lf 16040730831) (lf 16040730831)) (node (lf 958563) (lf 7969930279830390702118) (lf 958563) (lf 958563))) (node (node (lf 10537312389) (lf 1035940071326973963) (lf 10537312389) (lf 10537312389)) (node (lf 101717107957927) (lf 7822320307239519846454) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577667287) (lf 5903633724897170210836) (lf 16577667287) (lf 16577667287)) (node (lf 3178761) (lf 909834883848290372) (lf 3178761) (lf 3178761))) (node (node (lf 121506840682645) (lf 954863182198259736) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235375299) (lf 8634103157169387765832) (lf 15235375299) (lf 15235375299)) (node (lf 14832803997) (lf 7453277321781414592534) (lf 14832803997) (lf 14832803997)) (lf 3178801))) (node (node (node (lf 10000375941) (lf 3391859) (lf 10000375941) (lf 10000375941)) (node (lf 126455515504802) (lf 8633995046589074866204) (lf 126455515504802) (lf 126455515504802)) (node (lf 15772246211) (lf 6494001586253917896712) (lf 15772246211) (lf 15772246211)) (node (lf 131407411962059) (lf 7969741127546529169444) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695883) (lf 125353654517800) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 819749694074175532) (lf 4228243495) (lf 4228243495)) (node (lf 14027448525) (lf 6051225687487578062860) (lf 14027448525) (lf 14027448525)) (node (lf 2023543) (lf 7969876238833885413418) (lf 2023543) (lf 2023543))) (node (node (lf 118209782210711) (lf 1117010363385823239) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 9150539923744552026166) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901719) (lf 7010483405318030360596) (lf 8120901719) (lf 8120901719)) (lf 3293455)) (node (node (lf 4228112407) (lf 1035937872303685656) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311491) (lf 9150611993433217990732) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585317652275527712) (lf 909809595080851478) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3277119))) (node (node (node (lf 79791760605864921497911300) (lf 3441021) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 900814488306286632) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 882806691161735176) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941739) (lf 101166076461092) (lf 1941739) (lf 1941739))) (node (node (lf 9731940489) (lf 1116987273641295883) (lf 9731940489) (lf 9731940489)) (node (lf 11215841098488869093392) (lf 7822320301741961707564) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134467) (lf 7453223273088327909388) (lf 14430134467) (lf 14430134467)) (node (lf 1117028512710705334) (lf 7969903263730184568880) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10330573015638421454868) (lf 819740897712504856) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 4094009373) (lf 954875276826345530) (lf 4094009373) (lf 4094009373)) (node (lf 136903762043081) (lf 7969849205141493235732) (lf 136903762043081) (lf 136903762043081)) (lf 3244315)) (node (node (lf 2214846489) (lf 1035953265466703896) (lf 2214846489) (lf 2214846489)) (node (lf 8412670172895966150788) (lf 9150639020528540401750) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 7453223280784909303834) (lf 1876069) (lf 1876069)) (lf 3490125)))) (node (node (node (node (lf 548883) (lf 3408225) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 7895981168451274506268) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333745221) (lf 5682263782215928414216) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911075) (lf 909811794104107034) (lf 16040911075) (lf 16040911075))) (node (node (lf 42334217805837) (lf 126450682494987) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538393350157) (lf 126450682773544) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854107422429315212) (lf 8191327221019652587528) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911055) (lf 936849888703545382) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013723795) (lf 125353654517818) (lf 12013723795) (lf 12013723795)) (node (lf 12013838485) (lf 8486529189186280128556) (lf 12013838485) (lf 12013838485)) (node (lf 990910679573217476) (lf 7453340366678639755276) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 210014640652350) (lf 114361558171728) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 18143888187405) (lf 136347495235608) (lf 18143888187405) (lf 18143888187405)) (node (lf 12349472928) (lf 7822338331533634011208) (lf 12349472928) (lf 12349472928)) (node (lf 122059885199514) (lf 7969714098252183502870) (lf 122059885199514) (lf 122059885199514)) (lf 3457321))) (node (node (node (lf 1409359877) (lf 3359083) (lf 1409359877) (lf 1409359877)) (node (lf 56628003282983) (lf 1035913683047759900) (lf 56628003282983) (lf 56628003282983)) (node (lf 119311039013001) (lf 828750301493461000) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282196222757368004680) (lf 882793494874718240) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 647185) (lf 1053928084040663068) (lf 647185) (lf 647185)) (node (lf 1062946280693907620) (lf 1035944469373550632) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1827023) (lf 8191020978444014092300) (lf 1827023) (lf 1827023)) (node (lf 679987) (lf 7010555475006696325162) (lf 679987) (lf 679987))) (node (node (lf 1237015) (lf 1117004867103031372) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 8633977046484216512566) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134423) (lf 675621314945531924) (lf 14430134423) (lf 14430134423)) (node (lf 3293449) (lf 972885278631592004) (lf 3293449) (lf 3293449))) (node (node (lf 990879889489084564) (lf 109955995090968) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55530505183301) (lf 9150639012831959007304) (lf 55530505183301) (lf 55530505183301)) (node (lf 778319) (lf 972878684648833046) (lf 778319) (lf 778319)) (lf 3309873))) (node (node (node (lf 13221666949) (lf 3375481) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663461) (lf 8634031075386093895708) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 747672311913824264) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071986469458690250) (lf 7453250307880231714852) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 927837191354318986) (lf 136348770959400) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11879702695) (lf 8412535047308448284716) (lf 11879702695) (lf 11879702695)) (node (lf 14027432081) (lf 7010456379322219577356) (lf 14027432081) (lf 14027432081)) (node (lf 8121147447) (lf 909820590197129258) (lf 8121147447) (lf 8121147447))) (node (node (lf 117659959279767) (lf 1035953267949748324) (lf 117659959279767) (lf 117659959279767)) (node (lf 16711622839) (lf 9150548930943806783542) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 7453223277486374420500) (lf 8120901717) (lf 8120901717)) (lf 3227925)) (node (node (lf 10805829783) (lf 1026932871938015256) (lf 10805829783) (lf 10805829783)) (node (lf 112713432342661) (lf 8412679184486756958292) (lf 112713432342661) (lf 112713432342661)) (node (lf 7181492323) (lf 6051252716781923729434) (lf 7181492323) (lf 7181492323)) (lf 3457347))) (node (node (node (lf 109960827576452) (lf 3359103) (lf 109960827576452) (lf 109960827576452)) (node (lf 90068884532267569981440010) (lf 1026915279751708712) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323595) (lf 101164197412872) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941733) (lf 7969876235535350530084) (lf 1941733) (lf 1941733))) (node (node (lf 10805715081) (lf 918834384642424843) (lf 10805715081) (lf 10805715081)) (node (lf 11879702701) (lf 8633977040986658373676) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 7453232280287582666764) (lf 1744981) (lf 1744981)) (node (lf 1693419988264583256) (lf 972874283515314224) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 32437673631771) (lf 954848888546885656) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341815) (lf 1053954470104891450) (lf 4228341815) (lf 4228341815)) (node (lf 136354006221012) (lf 7674755343157132083220) (lf 136354006221012) (lf 136354006221012)) (lf 3391773)) (node (node (lf 10805829789) (lf 774704900767809564) (lf 10805829789) (lf 10805829789)) (node (lf 14430101705) (lf 101164465954828) (lf 14430101705) (lf 14430101705)) (node (lf 107598678058756990325784612) (lf 7453232287984164061210) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3244369)))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 1204357) (lf 1204357)) (node (lf 10773348921001831055364) (lf 9150359765465805717532) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 48933703852041) (lf 7453151213295266594824) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 7453232291282698944544) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293082253) (lf 136348770959384) (lf 95118293082253) (lf 95118293082253)) (node (lf 90673421238057828838834188) (lf 1026930672914726952) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6376005711) (lf 5682263784414951669772) (lf 6376005711) (lf 6376005711)) (node (lf 16040960177) (lf 1071957877524906022) (lf 16040960177) (lf 16040960177))) (node (node (lf 1220629) (lf 136347495383047) (lf 1220629) (lf 1220629)) (node (lf 101167016476820) (lf 9150620983040286703660) (lf 101167016476820) (lf 101167016476820)) (node (lf 990910679573102740) (lf 7969876222341210996748) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3195139) (lf 7453367415764194721854) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736280084) (lf 954857684640038936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 7896161336625625464904) (lf 1614019) (lf 1614019)) (node (lf 761885) (lf 7969732112650693017622) (lf 761885) (lf 761885)) (lf 3260715))) (node (node (node (lf 2483134469) (lf 3506539) (lf 2483134469) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 7822320292945868685340) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175202411205714526218) (lf 6125057697579801018376) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 61030211084331) (lf 909815092638990368) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 647215) (lf 94567328481320) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 1035945568885194792) (lf 1433647) (lf 1433647)) (node (lf 44535523156041) (lf 6051207673089068548108) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023603) (lf 792726999885283370) (lf 2023603) (lf 2023603))) (node (node (lf 84022336846697872777953286) (lf 1035944469373550603) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642841239) (lf 8412634131997808754742) (lf 105015642841239) (lf 105015642841239)) (node (lf 16577650839) (lf 828747003763834900) (lf 16577650839) (lf 16577650839)) (node (lf 3244301) (lf 972888577166475338) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 125351036928024) (lf 1302559) (lf 1302559)) (node (lf 97926090784102505085681668) (lf 8634031101774372962380) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122609909481630) (lf 7969849206241004863510) (lf 122609909481630) (lf 122609909481630)) (lf 3522871))) (node (node (node (lf 188423) (lf 3473785) (lf 188423) (lf 188423)) (node (lf 57727649128487) (lf 9150548916650155622428) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388872717) (lf 7453250292487068925960) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071985919098699946) (lf 7010555471708161441828) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3288473613) (lf 94567328596012) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 918828887084318764) (lf 12819226795) (lf 12819226795)) (node (lf 5839167571) (lf 6125039685380314759180) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 855785096081817648) (lf 7986798647) (lf 7986798647))) (node (node (lf 48929945346069) (lf 1117018061242564708) (lf 48929945346069) (lf 48929945346069)) (node (lf 32439015923739) (lf 9150620988537844842550) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426865689) (lf 7453250299084138692628) (lf 66526426865689) (lf 66526426865689)) (lf 3227927)) (node (node (lf 12819095707) (lf 1026937269984591896) (lf 12819095707) (lf 12819095707)) (node (lf 125908377247941) (lf 8486529211176512684116) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 7010483408616565243930) (lf 15369789635) (lf 15369789635)) (lf 3162443))) (node (node (node (lf 109960827576452) (lf 3506559) (lf 109960827576452) (lf 109960827576452)) (node (lf 783720904639398026) (lf 100059450884136) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121509793849485) (lf 855758702970912776) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676909) (lf 972867686445547556) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027071633) (lf 1026920777309929483) (lf 14027071633) (lf 14027071633)) (node (lf 1450157) (lf 8412634126500250615852) (lf 1450157) (lf 1450157)) (node (lf 102762974726248130400632900) (lf 7453250294686092181516) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712122552) (lf 936853188446388286) (lf 16712122552) (lf 16712122552))) (node (node (lf 10404224882845128286218) (lf 1053928081825431576) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 11732412989545260630046) (lf 1035944469373550650) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14967087307) (lf 8781559987581718446100) (lf 14967087307) (lf 14967087307)) (lf 3178785)) (node (node (lf 2617548835) (lf 918820090991149084) (lf 2617548835) (lf 2617548835)) (node (lf 15503843523) (lf 909831586185822270) (lf 15503843523) (lf 15503843523)) (node (lf 125909316706469) (lf 7453250302382673575962) (lf 125909316706469) (lf 125909316706469)) (lf 3391829))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 1053928081825529884) (lf 12013838499) (lf 12013838499)) (node (lf 126458200129730) (lf 828739306377019400) (lf 126458200129730) (lf 126458200129730)) (node (lf 1062975421309026468) (lf 7453340374375221149722) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 614411) (lf 2684551179) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 1035927976698888232) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 7674755336560062316552) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960495) (lf 828759099599880230) (lf 7449960495) (lf 7449960495))) (node (node (lf 1812111379) (lf 1116992772475125814) (lf 1812111379) (lf 1812111379)) (node (lf 1499315) (lf 8412670155297269645356) (lf 1499315) (lf 1499315)) (node (lf 119311307530389) (lf 7969786150348663422988) (lf 119311307530389) (lf 119311307530389)) (node (lf 892989) (lf 909834889216999492) (lf 892989) (lf 892989))) (node (node (lf 10671579283) (lf 109955994943512) (lf 10671579283) (lf 10671579283)) (node (lf 12819308705) (lf 1117010363385823290) (lf 12819308705) (lf 12819308705)) (node (lf 14967005339) (lf 7010456384819777716246) (lf 14967005339) (lf 14967005339)) (lf 3227941))) (node (node (node (lf 1597579) (lf 3506533) (lf 1597579) (lf 1597579)) (node (lf 11611185285) (lf 8412535038512355262492) (lf 11611185285) (lf 11611185285)) (node (lf 13490495625) (lf 828744803935240200) (lf 13490495625) (lf 13490495625)) (node (lf 66527500755017) (lf 909828290536620064) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7526974222789667537028) (lf 85765799510027) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 95119232770189) (lf 963882476215304232) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 6493920523659648335884) (lf 14027448523) (lf 14027448523)) (node (lf 130857723101360) (lf 7969903258232626429990) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 10537312403) (lf 1117002668079775816) (lf 10537312403) (lf 10537312403)) (node (lf 11437512784544503578662) (lf 1053942375476838454) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564384979) (lf 8781559983183671934988) (lf 14564384979) (lf 14564384979)) (node (lf 3514795) (lf 909831585313407038) (lf 3514795) (lf 3514795))) (node (node (lf 88521223397517) (lf 100059450884120) (lf 88521223397517) (lf 88521223397517)) (node (lf 1728707) (lf 8412679177889687191624) (lf 1728707) (lf 1728707)) (node (lf 1810637) (lf 828755799991205910) (lf 1810637) (lf 1810637)) (lf 3457325))) (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (node (lf 127005875298467) (lf 7822338307344378200092) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206375243971) (lf 7969732104954111623176) (lf 129206375243971) (lf 129206375243971)) (node (lf 13355929156955920744490) (lf 828753601907441700) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1695889) (lf 112159514787880) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 1053968763756265512) (lf 3154468903) (lf 3154468903)) (node (lf 5436416017) (lf 7674521151578461880332) (lf 5436416017) (lf 5436416017)) (node (lf 991349) (lf 7453340383171314171946) (lf 991349) (lf 991349))) (node (node (lf 100615985488019) (lf 1026938369496236043) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 8412670160794827784246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882133) (lf 6125039689778361270292) (lf 66526426882133) (lf 66526426882133)) (lf 3211535)) (node (node (lf 2080595991) (lf 954873077803057176) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853827) (lf 9150548943038434689100) (lf 117111478853827) (lf 117111478853827)) (node (lf 1585318752055656528) (lf 7674755344256643710998) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3522875))) (node (node (node (lf 40134926082057) (lf 3375485) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128457) (lf 9150638988642703196188) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939109294114947140) (lf 7969786148149640167432) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693645) (lf 882806693040783396) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288604689) (lf 1026915282369413164) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 1053936877918699564) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 7969714092754625363980) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 7453340386469849055280) (lf 16577781975) (lf 16577781975))) (node (node (lf 48930482233365) (lf 1117021359777448042) (lf 48930482233365) (lf 48930482233365)) (node (lf 11584834533905444192282) (lf 1026930672914726970) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 103972048106303450790821912) (lf 909828289731313684) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3522841)) (node (node (lf 8191210140627843104918) (lf 1035945568885194776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7822338331541218279556) (lf 9150611998930776129622) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772442819) (lf 6272631660065350516762) (lf 15772442819) (lf 15772442819)) (lf 3391821)))) (node (node (node (node (lf 155659) (lf 3277145) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 7379472334386467536924) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852101) (lf 7969624018563054534664) (lf 48933703852101) (lf 48933703852101)) (node (lf 13208400242012188368994) (lf 7674755346455666966554) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 1663115) (lf 9328607256) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 112155286781992) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 8781559980984648679432) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943847) (lf 855785095410728998) (lf 16040943847) (lf 16040943847))) (node (node (lf 12013707411) (lf 116557561364538) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 8412679162496524402732) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237781) (lf 936849886958714892) (lf 121510599237781) (lf 121510599237781)) (node (lf 1933532) (lf 972888582535184458) (lf 1933532) (lf 1933532))) (node (node (lf 18143888236557) (lf 125351036780568) (lf 18143888236557) (lf 18143888236557)) (node (lf 12752191664) (lf 1053968763756265530) (lf 12752191664) (lf 12752191664)) (node (lf 122060556353690) (lf 828750302432985110) (lf 122060556353690) (lf 122060556353690)) (lf 3260711))) (node (node (node (lf 873787397950750852) (lf 3457383) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1026915284114751620) (lf 954848888547131420) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013061) (lf 5903651732698609958920) (lf 119311039013061) (lf 119311039013061)) (node (lf 66527500738601) (lf 7453340377673756033056) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 139275) (lf 1026906483658555403) (lf 139275) (lf 139275)) (node (lf 130304007577741) (lf 1117004865827602472) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695947) (lf 7453151215494289850380) (lf 1695947) (lf 1695947)) (node (lf 974947) (lf 972868785957175334) (lf 974947) (lf 974947))) (node (node (lf 14295474325) (lf 1053954470104891403) (lf 14295474325) (lf 14295474325)) (node (lf 101717107957911) (lf 7896107283534492270646) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384919) (lf 828744804740546580) (lf 14564384919) (lf 14564384919)) (node (lf 3211529) (lf 7969930296323065118788) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682637) (lf 1026920777309929496) (lf 121506840682637) (lf 121506840682637)) (node (lf 1613893) (lf 9150611991234194735176) (lf 1613893) (lf 1613893)) (node (lf 14832738461) (lf 7969786155846221561878) (lf 14832738461) (lf 14832738461)) (lf 3211569))) (node (node (node (lf 11074117765) (lf 3473779) (lf 11074117765) (lf 11074117765)) (node (lf 126456052375714) (lf 9150503880653881835548) (lf 126456052375714) (lf 126456052375714)) (node (lf 8634004080183119200394) (lf 828753600028393480) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411962027) (lf 747687705076613156) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433759) (lf 126450682626059) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 7379517379178834346028) (lf 7449468967) (lf 7449468967)) (node (lf 14027448521) (lf 6125012663782550487052) (lf 14027448521) (lf 14027448521)) (node (lf 991351) (lf 7674755355251759988778) (lf 991351) (lf 991351))) (node (node (lf 100066162565266) (lf 1117010363385823243) (lf 100066162565266) (lf 100066162565266)) (node (lf 9076653868811560468630) (lf 8412679167994082541622) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401625) (lf 7453205263087864905748) (lf 5973401625) (lf 5973401625)) (lf 3326223)) (node (node (lf 6375596055) (lf 1117002666804314136) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182403) (lf 8634112166567665778764) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859683) (lf 8781559988681230073878) (lf 1859683) (lf 1859683)) (lf 3309887))) (node (node (node (lf 79791760605869319544422404) (lf 3473789) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 58827831877675) (lf 918828887084204072) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344827939109294114897932) (lf 909828288926007304) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726117) (lf 7453340379872779288612) (lf 15906726117) (lf 15906726117))) (node (node (lf 10805715085) (lf 1116987274916986924) (lf 10805715085) (lf 10805715085)) (node (lf 1369121227842879504) (lf 7896107278036934131756) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430134419) (lf 7969732107153134878732) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 909823888732012592) (lf 2039929) (lf 2039929))) (node (node (lf 10330573015638421454856) (lf 85765799510040) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1564735) (lf 963882476215304250) (lf 1564735) (lf 1564735)) (node (lf 136903762026697) (lf 7453367392674450538516) (lf 136903762026697) (lf 136903762026697)) (lf 3277083)) (node (node (lf 2214830105) (lf 1117018059967332376) (lf 2214830105) (lf 2214830105)) (node (lf 8412670172896167501956) (lf 9150621013826612281444) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731139018789) (lf 738675008263716890) (lf 57731139018789) (lf 57731139018789)) (lf 3539277)))) (node (node (node (node (lf 548899) (lf 3440993) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 8412490002516081475612) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 5903624711100845686792) (lf 48933166948361) (lf 48933166948361)) (node (lf 15504007335) (lf 6272631663363885400096) (lf 15504007335) (lf 15504007335))) (node (node (lf 80999653353768227677749252) (lf 128652189450264) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926672416781) (lf 136347495383080) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898083468) (lf 972852293282758664) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911023) (lf 972878685722574886) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 126450682773515) (lf 14161207443) (lf 14161207443)) (node (lf 12416491669) (lf 8634103141776224976940) (lf 12416491669) (lf 12416491669)) (node (lf 990910679573217428) (lf 855760901994168332) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 210014640521278) (lf 118759604682840) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 33537319477269) (lf 819749693805658136) (lf 33537319477269) (lf 33537319477269)) (node (lf 1597507) (lf 8486421118188385828936) (lf 1597507) (lf 1597507)) (node (lf 1810525) (lf 720658410730946582) (lf 1810525) (lf 1810525)) (lf 3162411))) (node (node (node (lf 2483101701) (lf 3391851) (lf 2483101701) (lf 2483101701)) (node (lf 56628540153895) (lf 1053928081825677340) (lf 56628540153895) (lf 56628540153895)) (node (lf 972891882211803272) (lf 7453205256490795139080) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 13282128667113555558440) (lf 7674755349754201849888) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 385035) (lf 1116978477548142603) (lf 385035) (lf 385035)) (node (lf 1062946280693907596) (lf 1053958868151468072) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1958095) (lf 666609717644263436) (lf 1958095) (lf 1958095)) (node (lf 13651122103079349665842) (lf 7231916403891613597738) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 30238650343447) (lf 963886877818667092) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669479) (lf 9150485880549023481910) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577716439) (lf 6051225691885624573972) (lf 16577716439) (lf 16577716439)) (node (lf 3326217) (lf 8781623064364780814404) (lf 3326217) (lf 3326217))) (node (node (lf 990879889489084556) (lf 112155286781976) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55531042054213) (lf 7896161338824648720460) (lf 55531042054213) (lf 55531042054213)) (node (lf 778271) (lf 101165136936982) (lf 778271) (lf 778271)) (lf 3359031))) (node (node (node (lf 13221798021) (lf 3408249) (lf 13221798021) (lf 13221798021)) (node (lf 22542605918217) (lf 9150539909450900865052) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132458688581) (lf 6494019600652427411464) (lf 51132458688581) (lf 51132458688581)) (node (lf 1071986469458690218) (lf 7969759141945038684196) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1187857) (lf 819749693805658123) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 8633895976193365557292) (lf 12819243183) (lf 12819243183)) (node (lf 14027399313) (lf 7453178237092054122508) (lf 14027399313) (lf 14027399313)) (node (lf 974951) (lf 8781559999676346351658) (lf 974951) (lf 974951))) (node (node (lf 963870386419851410) (lf 1053967666459263076) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2039993) (lf 8486529194683838267446) (lf 2039993) (lf 2039993)) (node (lf 5973385241) (lf 828753600833699860) (lf 5973385241) (lf 5973385241)) (lf 3326229)) (node (node (lf 12819112095) (lf 1035940071326973976) (lf 12819112095) (lf 12819112095)) (node (lf 125908377215173) (lf 8486466160781729382484) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913024067) (lf 6125039693076896153626) (lf 6913024067) (lf 6913024067)) (lf 3195205))) (node (node (node (lf 109960827576452) (lf 3383707) (lf 109960827576452) (lf 109960827576452)) (node (lf 129204361732267) (lf 1035922479140667432) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724082829) (lf 1071957875511640072) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941709) (lf 7674755351953225105444) (lf 1941709) (lf 1941709))) (node (node (lf 11879456905) (lf 918834388870463542) (lf 11879456905) (lf 11879456905)) (node (lf 11879702701) (lf 9150485875051465343020) (lf 11879702701) (lf 11879702701)) (node (lf 46734814781461) (lf 828755799320117260) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693419988130267224) (lf 8781623053369664536624) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 32437673615379) (lf 963856087935844376) (lf 32437673615379) (lf 32437673615379)) (node (lf 4228341791) (lf 1117004865827602490) (lf 4228341791) (lf 4228341791)) (node (lf 1117012018962530504) (lf 7969903248337021779988) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3440925)) (node (node (lf 10805813393) (lf 819740897712603164) (lf 10805813393) (lf 10805813393)) (node (lf 15503843529) (lf 972859990736568342) (lf 15503843529) (lf 15503843529)) (node (lf 107598678076771388835266596) (lf 6494019610548032061466) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3293521)))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 1335429) (lf 1335429)) (node (lf 10773348923201055662084) (lf 819740897981153308) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 57729796874249) (lf 7969660047360073564168) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108016365720846502) (lf 7010528447911373914144) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 112710479126669) (lf 85764591550475) (lf 112710479126669) (lf 112710479126669)) (node (lf 90673421238059478307602444) (lf 1035937872303685672) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7449747535) (lf 5903624713299868942348) (lf 7449747535) (lf 7449747535)) (node (lf 16040730801) (lf 7453340380972290916390) (lf 16040730801) (lf 16040730801))) (node (node (lf 46731190542357) (lf 136347495383051) (lf 46731190542357) (lf 46731190542357)) (node (lf 11946721428) (lf 9150638997438796218412) (lf 11946721428) (lf 11946721428)) (node (lf 1761367) (lf 882782499758440460) (lf 1761367) (lf 1761367)) (node (lf 3227907) (lf 7969876249829001691198) (lf 3227907) (lf 3227907))) (node (node (lf 85837127663781805736280076) (lf 963864884028997656) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13624713411) (lf 8412670170690432434248) (lf 13624713411) (lf 13624713411)) (node (lf 6241820749) (lf 738672809240461334) (lf 6241820749) (lf 6241820749)) (lf 3309867))) (node (node (node (lf 4630618117) (lf 3539307) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 8412616103305648078876) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291179273090748661770) (lf 6493992579054663139336) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076604459) (lf 8781559994178788212768) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81605370723245044590002182) (lf 100059182333963) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 1117010363385823272) (lf 3288719403) (lf 3288719403)) (node (lf 5436465229) (lf 6124994649384040972300) (lf 5436465229) (lf 5436465229)) (node (lf 1859795) (lf 855785095679164458) (lf 1859795) (lf 1859795))) (node (node (lf 84023517438318590189256710) (lf 1053958868151468043) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642742935) (lf 8486421108292781178934) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571222) (lf 7010456383720266088468) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260685) (lf 8781623067663315697738) (lf 3260685) (lf 3260685))) (node (node (lf 2214846491) (lf 126450682773528) (lf 2214846491) (lf 2214846491)) (node (lf 97926681079912863791333380) (lf 9150539935839179931724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6376071249) (lf 8191210135125922136086) (lf 6376071249) (lf 6376071249)) (lf 3359035))) (node (node (node (lf 319495) (lf 3506553) (lf 319495) (lf 319495)) (node (lf 57727112241161) (lf 8486529180390187106332) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132727140365) (lf 7969759126551875895304) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941613) (lf 7453277329477995986980) (lf 1941613) (lf 1941613))) (node (node (lf 5435957261) (lf 918828887084204039) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 954857684640153644) (lf 16040452267) (lf 16040452267)) (node (lf 5704933443) (lf 6272613637970259607564) (lf 5704933443) (lf 5704933443)) (node (lf 7986667575) (lf 909828291610361904) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143619768329) (lf 1053968763756265483) (lf 18143619768329) (lf 18143619768329)) (node (lf 11584834534455804051498) (lf 9150639002936354357302) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 8120901705) (lf 7969759133148945661972) (lf 8120901705) (lf 8120901705)) (lf 3277079)) (node (node (lf 14966579355) (lf 1035944469373550616) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289221) (lf 9150611997831264501844) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789603) (lf 7453205266386399789082) (lf 15369789603) (lf 15369789603)) (lf 3195211))) (node (node (node (lf 1138699) (lf 3539327) (lf 1138699) (lf 1138699)) (node (lf 8633859947400709554314) (lf 900819985864507432) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871693) (lf 7453367386077380771848) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906480301) (lf 828755801064947750) (lf 15906480301) (lf 15906480301))) (node (node (lf 14027202705) (lf 1026920779927552054) (lf 14027202705) (lf 14027202705)) (node (lf 11879686289) (lf 8486421102795223040044) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400632852) (lf 7969759128750899150860) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905708208312) (lf 972881985465417790) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10404224882845061103626) (lf 1116978477548142616) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12819292335) (lf 1053958868151468090) (lf 12819292335) (lf 12819292335)) (node (lf 14967087259) (lf 972858890352525332) (lf 14967087259) (lf 14967087259)) (lf 3211553)) (node (node (lf 2885984291) (lf 954848888546983964) (lf 2885984291) (lf 2885984291)) (node (lf 15503909059) (lf 5460866824533992112136) (lf 15503909059) (lf 15503909059)) (node (lf 130307497435301) (lf 7674611231267590848538) (lf 130307497435301) (lf 130307497435301)) (lf 3424597))))) (node (node (node (node (node (lf 286725) (lf 3408215) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 1116978477548240924) (lf 15235063971) (lf 15235063971)) (node (lf 126458200178888) (lf 7231754255613330292744) (lf 126458200178888) (lf 126458200178888)) (node (lf 129757741613220) (lf 8191210137324945391642) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 1155211) (lf 9328459800) (lf 1155211) (lf 1155211)) (node (lf 26941055131685) (lf 1053942375476805672) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793800333) (lf 7969903241739952013320) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927759) (lf 7453277330577507614758) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812127763) (lf 109960491499578) (lf 1812127763) (lf 1812127763)) (node (lf 1466531) (lf 8486457131592242069548) (lf 1466531) (lf 1466531)) (node (lf 121510330785989) (lf 792710507210866700) (lf 121510330785989) (lf 121510330785989)) (node (lf 761917) (lf 936856486981271620) (lf 761917) (lf 761917))) (node (node (lf 711654513434574986) (lf 112155286634520) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12819243169) (lf 1035953265466703930) (lf 12819243169) (lf 12819243169)) (node (lf 14966939803) (lf 7453178242589612261398) (lf 14966939803) (lf 14966939803)) (lf 3162407))) (node (node (node (lf 1335443) (lf 3539301) (lf 1335443) (lf 1335443)) (node (lf 15369347237) (lf 9150404801462079504412) (lf 15369347237) (lf 15369347237)) (node (lf 14564335817) (lf 7453160220494521352200) (lf 14564335817) (lf 14564335817)) (node (lf 66527500754985) (lf 972878685319921696) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7527046280383705464964) (lf 85771235573788) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739125901) (lf 1026932871938015272) (lf 130303739125901) (lf 130303739125901)) (node (lf 1712335) (lf 828743704692031500) (lf 1712335) (lf 1712335)) (node (lf 15973613744) (lf 8191264187117543702566) (lf 15973613744) (lf 15973613744))) (node (node (lf 117108525670547) (lf 954875280517398604) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578646) (lf 1116992771199549494) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967054551) (lf 936825695286984716) (lf 14967054551) (lf 14967054551)) (node (lf 3547567) (lf 8781560010671462629438) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 900819985864507416) (lf 86322065875085) (lf 86322065875085)) (node (lf 1859779) (lf 9150548940839411433544) (lf 1859779) (lf 1859779)) (node (lf 1810589) (lf 7453250300183650320406) (lf 1810589) (lf 1810589)) (lf 3506477))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 127005875364007) (lf 8412634117704157593628) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772262603) (lf 738665112659066888) (lf 15772262603) (lf 15772262603)) (node (lf 131407546245323) (lf 7010510435711887654948) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1302667) (lf 116557561364520) (lf 1302667) (lf 1302667)) (node (lf 4228243499) (lf 1117019159478976552) (lf 4228243499) (lf 4228243499)) (node (lf 12396576851988690042896) (lf 7969669056758351577100) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958565) (lf 8781505956480817807402) (lf 958565) (lf 958565))) (node (node (lf 118208171532435) (lf 1035945568885194763) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925142) (lf 8486457137089800208438) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603545) (lf 6272613642368306118676) (lf 48934106603545) (lf 48934106603545)) (lf 3244303)) (node (node (lf 4228112411) (lf 963880277192015896) (lf 4228112411) (lf 4228112411)) (node (lf 125907571876035) (lf 8486529206778466173004) (lf 125907571876035) (lf 125907571876035)) (node (lf 1585318752055656480) (lf 7969903249436533407766) (lf 1585318752055656480) (lf 1585318752055656480)) (lf 3211583))) (node (node (node (lf 79790579942186610048679940) (lf 3391869) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920940892388331929636) (lf 819749693805658152) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 100344237589254090412032012) (lf 792708308187611144) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315693613) (lf 909828290805055524) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436088337) (lf 1035922479140667403) (lf 5436088337) (lf 5436088337)) (node (lf 26941189365801) (lf 1116987273641410604) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916691) (lf 720652913172807692) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 7969849220534656024624) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945329673) (lf 85764591550488) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094124077) (lf 1053952271081603130) (lf 4094124077) (lf 4094124077)) (node (lf 119311441764553) (lf 972878684514615316) (lf 119311441764553) (lf 119311441764553)) (lf 3162395)) (node (node (lf 1318945) (lf 1053959967663112216) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 8634112172065223917654) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772442787) (lf 6493992588950267789338) (lf 15772442787) (lf 15772442787)) (lf 3440973)))) (node (node (node (node (lf 286731) (lf 3318163) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 7527046286976412385308) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874309) (lf 630578721601978376) (lf 57729796874309) (lf 57729796874309)) (node (lf 108203214782563847118798886) (lf 7969903251635556663322) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1155085) (lf 112159514787864) (lf 1155085) (lf 1155085)) (node (lf 33538124898317) (lf 116553870164008) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707800064226900869260) (lf 7969930263337716285448) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943823) (lf 882806693175001126) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161191059) (lf 117657073008698) (lf 14161191059) (lf 14161191059)) (node (lf 12416606373) (lf 8486466138791496826924) (lf 12416606373) (lf 12416606373)) (node (lf 119311307415701) (lf 101164465848332) (lf 119311307415701) (lf 119311307415701)) (node (lf 7449862207) (lf 999910180299456586) (lf 7449862207) (lf 7449862207))) (node (node (lf 15944730714125) (lf 126450682626072) (lf 15944730714125) (lf 15944730714125)) (node (lf 12752191648) (lf 1117019159478976570) (lf 12752191648) (lf 12752191648)) (node (lf 122060556288154) (lf 7010483406417541988374) (lf 122060556288154) (lf 122060556288154)) (lf 3309863))) (node (node (node (lf 1089541) (lf 3309929) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 963856087936090140) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 7453178234893030866952) (lf 114912455598217) (lf 114912455598217)) (node (lf 57731139051561) (lf 7453367399271520305184) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 253969) (lf 1026906486276390940) (lf 253969) (lf 253969)) (node (lf 130303739076749) (lf 963886874261880872) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 7674512144379207122956) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 999890383721447462) (lf 974931) (lf 974931))) (node (node (lf 14295408773) (lf 1053954472319729740) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091751) (lf 8412616117599299239990) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967038163) (lf 7453160227091591118868) (lf 14967038163) (lf 14967038163)) (node (lf 3227913) (lf 936856481612562500) (lf 3227913) (lf 3227913))) (node (node (lf 121506572181645) (lf 1053942375476805656) (lf 121506572181645) (lf 121506572181645)) (node (lf 46734412128323) (lf 8634112164368642523208) (lf 46734412128323) (lf 46734412128323)) (node (lf 1826911) (lf 855785094336987158) (lf 1826911) (lf 1826911)) (lf 3244337))) (node (node (node (lf 13221601413) (lf 3539315) (lf 13221601413) (lf 13221601413)) (node (lf 126456052433063) (lf 8412670146501176623132) (lf 126456052433063) (lf 126456052433063)) (node (lf 1679437) (lf 7453232278088559411208) (lf 1679437) (lf 1679437)) (node (lf 131407411765419) (lf 6494019616045590200356) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695903) (lf 126453166161960) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 7527091331768779194412) (lf 7449600047) (lf 7449600047)) (node (lf 14027432137) (lf 6272586616372495335436) (lf 14027432137) (lf 14027432137)) (node (lf 8121147495) (lf 7969903260431649685546) (lf 8121147495) (lf 8121147495))) (node (node (lf 117658348609682) (lf 1117010364661170262) (lf 117658348609682) (lf 117658348609682)) (node (lf 1515703) (lf 8486466144289054965814) (lf 1515703) (lf 1515703)) (node (lf 66526426882073) (lf 7969714097152671875092) (lf 66526426882073) (lf 66526426882073)) (lf 3178773)) (node (node (lf 6375858207) (lf 954875276826345496) (lf 6375858207) (lf 6375858207)) (node (lf 117111747322053) (lf 9150621000632472748108) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913040483) (lf 7969930271034297679894) (lf 6913040483) (lf 6913040483)) (lf 3350935))) (node (node (node (lf 79791760605869320014209030) (lf 3506557) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 90068884478223274941366282) (lf 954857684640038952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082885) (lf 936849886690279432) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726093) (lf 855774096133701668) (lf 15906726093) (lf 15906726093))) (node (node (lf 11879456909) (lf 100064886734902) (lf 11879456909) (lf 11879456909)) (node (lf 1369121227842846736) (lf 8412616112101741101100) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1728707) (lf 738667311682322444) (lf 1728707) (lf 1728707)) (node (lf 13872496543863466164312) (lf 7969930285327948841008) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10330573015638421438472) (lf 900805692213133336) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 34638576148527) (lf 1026932871938015290) (lf 34638576148527) (lf 34638576148527)) (node (lf 1117012018962530504) (lf 7674728321559367811092) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3293467)) (node (node (lf 2214797329) (lf 1117019159478976536) (lf 2214797329) (lf 2214797329)) (node (lf 14430052547) (lf 9150639028225121796196) (lf 14430052547) (lf 14430052547)) (node (lf 107598678076773038304280644) (lf 6272640667264605274138) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178833)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 8486276978811053899804) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729259970569) (lf 828743704423596040) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 7453223284083444187168) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000833945388945089052676) (lf 136347495104519) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90671650296583557193433100) (lf 918844280247222312) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1695823) (lf 8781623031379431981064) (lf 1695823) (lf 1695823)) (node (lf 1076488969238724782) (lf 999900283486847014) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12013756563) (lf 126453166161978) (lf 12013756563) (lf 12013756563)) (node (lf 12349489316) (lf 9150611975841031946284) (lf 12349489316) (lf 12349489316)) (node (lf 972894631594852500) (lf 7453367388276404027404) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3162371) (lf 122058139566174) (lf 3162371) (lf 3162371))) (node (node (lf 33537050976269) (lf 94561892663320) (lf 33537050976269) (lf 33537050976269)) (node (lf 5033730115) (lf 8633995070778330677320) (lf 5033730115) (lf 5033730115)) (node (lf 761941) (lf 6272631657866327261206) (lf 761941) (lf 761941)) (lf 3195179))) (node (node (node (lf 4630585349) (lf 3441003) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 1116978477548388380) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 7969714090555602108424) (lf 1663051) (lf 1663051)) (node (lf 13282196222757367775272) (lf 7969903254934091546656) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 385055) (lf 1116978478823964700) (lf 385055) (lf 385055)) (node (lf 1062944631225090188) (lf 1117009263874179112) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845519) (lf 8781316788803793485836) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 7453277332776530870314) (lf 2023651) (lf 2023651))) (node (node (lf 47832447000599) (lf 1026937269984591883) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669463) (lf 7822338321638029361206) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967038103) (lf 6125012668180596998164) (lf 14967038103) (lf 14967038103)) (node (lf 3178765) (lf 7969930299621600002122) (lf 3178765) (lf 3178765))) (node (node (lf 990878240020267148) (lf 116553870163992) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042086981) (lf 8412670172889455689804) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967038159) (lf 1071957876451164182) (lf 14967038159) (lf 14967038159)) (lf 3408183))) (node (node (node (lf 7231862348606289805445) (lf 3424633) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112241189) (lf 8412679153700431380508) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336231399437) (lf 828755799051681800) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071986469458493610) (lf 765702103586127908) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1140957193) (lf 819749699509993516) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 9150404810258172526636) (lf 16040468655) (lf 16040468655)) (node (lf 941365585509941392) (lf 7969687071156861091852) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974935) (lf 972870984980430890) (lf 974935) (lf 974935))) (node (node (lf 18143619768341) (lf 1117018059967332359) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638710399019) (lf 8634103147273783115830) (lf 34638710399019) (lf 34638710399019)) (node (lf 66526426865737) (lf 7453232284685629177876) (lf 66526426865737) (lf 66526426865737)) (lf 3162391)) (node (node (lf 14966595743) (lf 1117004865827602456) (lf 14966595743) (lf 14966595743)) (node (lf 117111478853765) (lf 8634040113371674230868) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504023779) (lf 6272613645666841002010) (lf 15504023779) (lf 15504023779)) (lf 3227973))) (node (node (node (lf 13422895236) (lf 3408255) (lf 13422895236) (lf 13422895236)) (node (lf 129204227498147) (lf 1053936877918584872) (lf 129204227498147) (lf 129204227498147)) (node (lf 130305886871749) (lf 7453340364479616499720) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941677) (lf 7969903257133114802212) (lf 1941677) (lf 1941677))) (node (node (lf 14026940553) (lf 954863185889493046) (lf 14026940553) (lf 14026940553)) (node (lf 1450159) (lf 7822338316140471222316) (lf 1450159) (lf 1450159)) (node (lf 48933972254741) (lf 7010528436916257636364) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775325369) (lf 882809992917844030) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85231410240267290920763402) (lf 1026906483658555416) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228309039) (lf 963886874261880890) (lf 4228309039) (lf 4228309039)) (node (lf 136354006221000) (lf 8191264177221939052564) (lf 136354006221000) (lf 136354006221000)) (lf 3490077)) (node (node (lf 88521290514576) (lf 85765799608348) (lf 88521290514576) (lf 88521290514576)) (node (lf 15503909065) (lf 101166210785318) (lf 15503909065) (lf 15503909065)) (node (lf 107598678076773038304034852) (lf 828755800259641370) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3342673)))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 1597573) (lf 1597573)) (node (lf 11611185315) (lf 7379517370382741323804) (lf 11611185315) (lf 11611185315)) (node (lf 57730333745161) (lf 666607518621007880) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500755045) (lf 7453250305681208459296) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112710479093893) (lf 85771235426332) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292645) (lf 1053952271081603112) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 6051198665889813790732) (lf 6375989323) (lf 6375989323)) (node (lf 15906513073) (lf 7453367402570055188518) (lf 15906513073) (lf 15906513073))) (node (node (lf 10182728842672787832836) (lf 136348770959418) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12349374612) (lf 900819985864540214) (lf 12349374612) (lf 12349374612)) (node (lf 52232775720983) (lf 7674755338759085572108) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293443) (lf 7674755366246876266558) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663780156267462668) (lf 1026915279751708696) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14161584323) (lf 8486457146985404858440) (lf 14161584323) (lf 14161584323)) (node (lf 6241820701) (lf 828753600967917590) (lf 6241820701) (lf 6241820701)) (lf 3326251))) (node (node (node (lf 4630683653) (lf 3162479) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952419553286) (lf 8486403079600620503068) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12175328513094859710474) (lf 828752500516749320) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 13355938164705535475786) (lf 972865487422292000) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1187979) (lf 100064886702120) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 1035953265466703912) (lf 3288719399) (lf 3288719399)) (node (lf 5436465225) (lf 828744804203675660) (lf 5436465225) (lf 5436465225)) (node (lf 1859763) (lf 909828291207708714) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546404981246148614) (lf 1053958870366240852) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505322663) (lf 8633995060882726027318) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 7453178241490100633620) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 972891875701358672) (lf 3293453) (lf 3293453))) (node (node (lf 2214846487) (lf 128649974464536) (lf 2214846487) (lf 2214846487)) (node (lf 97926681115941660810297348) (lf 8412679180088710447180) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6376071201) (lf 7453367393773962166294) (lf 6376071201) (lf 6376071201)) (lf 3391803))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 8634103132980131954716) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162573) (lf 765686710423339016) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742821) (lf 7969786163542802956324) (lf 7315742821) (lf 7315742821))) (node (node (lf 2214731785) (lf 918828887084204043) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 963864884029112364) (lf 12819226791) (lf 12819226791)) (node (lf 5839151123) (lf 828750301761896460) (lf 5839151123) (lf 5839151123)) (node (lf 16712130791) (lf 972878686393663536) (lf 16712130791) (lf 16712130791))) (node (node (lf 48930482233367) (lf 1117019159478976523) (lf 48930482233367) (lf 48930482233367)) (node (lf 11584834534455804051482) (lf 918844280247222330) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5973286937) (lf 7453277320681902964756) (lf 5973286937) (lf 5973286937)) (lf 3293463)) (node (node (lf 12819095703) (lf 1053958868151468056) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311429) (lf 9150621005030519259220) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772475619) (lf 7969714100451206758426) (lf 15772475619) (lf 15772475619)) (lf 3244363))) (node (node (node (lf 106507) (lf 85771235328007) (lf 106507) (lf 106507)) (node (lf 1053937981860438154) (lf 918834384642424872) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 121510062301381) (lf 7674728314962298044424) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 7010528451209908797478) (lf 1957999) (lf 1957999))) (node (node (lf 7674638256168252833928) (lf 1035927979182309430) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450129) (lf 8633995055385167888428) (lf 1450129) (lf 1450129)) (node (lf 102762974726246480931749908) (lf 765688909446594572) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905708208312) (lf 999903583229689918) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 87421711769747) (lf 94560953106456) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819292319) (lf 1117009263874179130) (lf 12819292319) (lf 12819292319)) (node (lf 14832787659) (lf 5903651740395191353366) (lf 14832787659) (lf 14832787659)) (lf 3244321)) (node (node (lf 2886000675) (lf 963856087935942684) (lf 2886000675) (lf 2886000675)) (node (lf 15503909071) (lf 5682227753418909384712) (lf 15503909071) (lf 15503909071)) (node (lf 129757741859012) (lf 765696606027989018) (lf 129757741859012) (lf 129757741859012)) (lf 3473749))))) (node (node (node (node (node (lf 548869) (lf 3490135) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 6715389547731715719196) (lf 11476983971) (lf 11476983971)) (node (lf 126458200178882) (lf 7453115184498247565320) (lf 126458200178882) (lf 126458200178882)) (node (lf 1892455) (lf 7453367395972985421850) (lf 1892455) (lf 1892455))) (node (node (lf 1269899) (lf 94567328481304) (lf 1269899) (lf 1269899)) (node (lf 33538393350187) (lf 1116992771199516712) (lf 33538393350187) (lf 33538393350187)) (node (lf 130305886822541) (lf 8191264170624869285896) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927727) (lf 7969786164642314584102) (lf 7449927727) (lf 7449927727))) (node (node (lf 10134659219) (lf 112155286781963) (lf 10134659219) (lf 10134659219)) (node (lf 1466515) (lf 8634031084182186917932) (lf 1466515) (lf 1466515)) (node (lf 121510330785941) (lf 855785093665898508) (lf 121510330785941) (lf 121510330785941)) (node (lf 1711431637323710524) (lf 107764488405060) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1286173) (lf 116553870016536) (lf 1286173) (lf 1286173)) (node (lf 12416589985) (lf 1053967664244621370) (lf 12416589985) (lf 12416589985)) (node (lf 14161633435) (lf 8191048005539336503318) (lf 14161633435) (lf 14161633435)) (lf 3211559))) (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 900805692213379100) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027399305) (lf 7969669054559328321544) (lf 14027399305) (lf 14027399305)) (node (lf 57731273269289) (lf 101165808025632) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 7527046286980976582794) (lf 918820095219302428) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390243469) (lf 1035940071326973992) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 7010429357724455305228) (lf 14966989007) (lf 14966989007)) (node (lf 15839396016) (lf 909818391173873702) (lf 15839396016) (lf 15839396016))) (node (node (lf 14295408787) (lf 1026932874555457612) (lf 14295408787) (lf 14295408787)) (node (lf 11437512780695877238806) (lf 7527172402059630149686) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610110881943) (lf 972854492306014220) (lf 122610110881943) (lf 122610110881943)) (node (lf 3383707) (lf 7969903274725300846660) (lf 3383707) (lf 3383707))) (node (node (lf 88521223348365) (lf 918834384642424856) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161633475) (lf 8486529204579442917448) (lf 14161633475) (lf 14161633475)) (node (lf 14832804045) (lf 7969759134248457289750) (lf 14832804045) (lf 14832804045)) (lf 3522861))) (node (node (node (lf 13221568645) (lf 3359091) (lf 13221568645) (lf 13221568645)) (node (lf 100067236438178) (lf 8486421093999130017820) (lf 100067236438178) (lf 100067236438178)) (node (lf 15772278987) (lf 6272640657369000624136) (lf 15772278987) (lf 15772278987)) (node (lf 130307900137643) (lf 7453232293481722200100) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1433739) (lf 125351036780555) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 1117021358502264872) (lf 7449468971) (lf 7449468971)) (node (lf 114912858317001) (lf 675616916899020812) (lf 114912858317001) (lf 114912858317001)) (node (lf 958549) (lf 7453367404769078444074) (lf 958549) (lf 958549))) (node (node (lf 118209782145171) (lf 1053959969877868630) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 8634031089679745056822) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401673) (lf 828750302298767380) (lf 5973401673) (lf 5973401673)) (lf 3260687)) (node (node (lf 6375596059) (lf 1026930672914726936) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289283) (lf 8634103159368411021388) (lf 117111747289283) (lf 117111747289283)) (node (lf 1585318752055590944) (lf 8191264178321450680342) (lf 1585318752055590944) (lf 1585318752055590944)) (lf 3244351))) (node (node (node (lf 79791760533807327459983364) (lf 3416479) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920940888539839889416) (lf 94561892663336) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 100344827939109294114947084) (lf 855785093397463048) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315497005) (lf 972878685588357156) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436219409) (lf 1053936880133685292) (lf 5436219409) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 7527172396562072010796) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1761491) (lf 6272631652368769122316) (lf 1761491) (lf 1761491)) (node (lf 16577650871) (lf 7969876242132420296752) (lf 16577650871) (lf 16577650871))) (node (node (lf 48930482233353) (lf 774704900767711256) (lf 48930482233353) (lf 48930482233353)) (node (lf 4094124061) (lf 1117002666804314170) (lf 4094124061) (lf 4094124061)) (node (lf 136903762043093) (lf 7453340371076686266388) (lf 136903762043093) (lf 136903762043093)) (lf 3195163)) (node (node (lf 2214846493) (lf 1117010363385823256) (lf 2214846493) (lf 2214846493)) (node (lf 8412670170696942895236) (lf 9150621006130030886998) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8634112179769926238370) (lf 7010501423015074758682) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3457357)))) (node (node (node (node (lf 286739) (lf 3375457) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 7822194192156302082076) (lf 15235113123) (lf 15235113123)) (node (lf 44535120437257) (lf 5534689829625983565832) (lf 44535120437257) (lf 44535120437257)) (node (lf 13208400238713586335782) (lf 8191264180520473935898) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 24740957921293) (lf 116557561364504) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055082509) (lf 125351036928040) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 936823496263729160) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943791) (lf 909828290939273254) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403111059) (lf 125351036928011) (lf 10403111059) (lf 10403111059)) (node (lf 12416606357) (lf 9150548925446248644652) (lf 12416606357) (lf 12416606357)) (node (lf 121510330671253) (lf 7231979437793722482700) (lf 121510330671253) (lf 121510330671253)) (node (lf 210014640652382) (lf 111063023288394) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 33537051025421) (lf 128649974317080) (lf 33537051025421) (lf 33537051025421)) (node (lf 12752126112) (lf 1117021358502264890) (lf 12752126112) (lf 12752126112)) (node (lf 120960373571738) (lf 7453205264187376533526) (lf 120960373571738) (lf 120960373571738)) (lf 3326247))) (node (node (node (lf 872488965) (lf 3342697) (lf 872488965) (lf 872488965)) (node (lf 30239321546787) (lf 1026906483658801180) (lf 30239321546787) (lf 30239321546787)) (node (lf 119310502109321) (lf 6272613635771236352008) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500509225) (lf 7969876233336327274528) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 385041) (lf 1035913683047514123) (lf 385041) (lf 385041)) (node (lf 792728653582860428) (lf 1026937269984591912) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 7969660049559096819724) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 828759099868315690) (lf 811091) (lf 811091))) (node (node (lf 954848892909928580) (lf 1117004865827602443) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091735) (lf 8486403093894271664182) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976631447) (lf 7969669061156398088212) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260681) (lf 8191327254005001420868) (lf 3260681) (lf 3260681))) (node (node (lf 720662262378037388) (lf 1116992771199516696) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 46734412161093) (lf 9150620998433449492552) (lf 46734412161093) (lf 46734412161093)) (node (lf 778327) (lf 909828289865531414) (lf 778327) (lf 778327)) (lf 3260721))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981531652258) (lf 8486457122796149047324) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535388921925) (lf 7969741112153366380552) (lf 44535388921925) (lf 44535388921925)) (node (lf 129207851638955) (lf 7010528450110397169700) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695919) (lf 128652189450280) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 7822239236948668891180) (lf 11879702699) (lf 11879702699)) (node (lf 114912724066449) (lf 828747003226963980) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121147479) (lf 8191264189316566958122) (lf 8121147479) (lf 8121147479))) (node (node (lf 117659959222418) (lf 1035953265466703883) (lf 117659959222418) (lf 117659959222418)) (node (lf 16711622839) (lf 8634040096878999814198) (lf 16711622839) (lf 16711622839)) (node (lf 5973385289) (lf 720657311219318804) (lf 5973385289) (lf 5973385289)) (lf 3195157)) (node (node (lf 10805829787) (lf 963882476215304216) (lf 10805829787) (lf 10805829787)) (node (lf 125907840344261) (lf 9150639015030982262860) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181475939) (lf 972859989864153110) (lf 7181475939) (lf 7181475939)) (lf 3547567))) (node (node (node (lf 9664798852) (lf 3539325) (lf 9664798852) (lf 9664798852)) (node (lf 90068884532267570048622602) (lf 963864884028997672) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121510062301387) (lf 972878683709308936) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906726061) (lf 7453367401470543560740) (lf 15906726061) (lf 15906726061))) (node (node (lf 14026940557) (lf 900819990360948790) (lf 14026940557) (lf 14026940557)) (node (lf 1369121227708629008) (lf 8486403088396713525292) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1728659) (lf 828753600296828940) (lf 1728659) (lf 1728659)) (node (lf 1693419988264583272) (lf 8191327243009885143088) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1269787) (lf 918820090991050776) (lf 1269787) (lf 1269787)) (node (lf 34638576148511) (lf 1035940071326974010) (lf 34638576148511) (lf 34638576148511)) (node (lf 119311374647496) (lf 7969876226739257507860) (lf 119311374647496) (lf 119311374647496)) (lf 3326235)) (node (node (lf 10625473221738958618640) (lf 1117021358502264856) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15503794371) (lf 9150639029324633423974) (lf 15503794371) (lf 15503794371)) (node (lf 107598678076773038304280612) (lf 828753601236353050) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211601)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 10773096719422698307588) (lf 8633850931400998748188) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57730333810761) (lf 7010429355525432049672) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911015) (lf 828753601639006240) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017446539126980612) (lf 136347495104523) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651620) (lf 954873077803057192) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436465227) (lf 5534689831825006821388) (lf 5436465227) (lf 5436465227)) (node (lf 16040960209) (lf 101166210678822) (lf 16040960209) (lf 16040960209))) (node (node (lf 7748434236364146507923) (lf 128652189450298) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12349489300) (lf 8634112148975479734316) (lf 12349489300) (lf 12349489300)) (node (lf 990909030104334484) (lf 7674728317161321299980) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3187075) (lf 130854232637544) (lf 3187075) (lf 3187075))) (node (node (lf 85837127537679366701088780) (lf 918828887084204056) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11880144581317376901187) (lf 9150503904843137646664) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 761933) (lf 7453223278585886048278) (lf 761933) (lf 761933)) (lf 3244331))) (node (node (node (lf 1409392645) (lf 3457387) (lf 1409392645) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 7527172387765978988572) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829174317131) (lf 720650714149552136) (lf 58829174317131) (lf 58829174317131)) (node (lf 1925227) (lf 8191264183819008819232) (lf 1925227) (lf 1925227))) (node (node (lf 647199) (lf 94560953106443) (lf 647199) (lf 647199)) (node (lf 1062946280693858444) (lf 1026938369496236072) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1712209) (lf 5682272791614206427148) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 7969786166841337839658) (lf 2023635) (lf 2023635))) (node (node (lf 47832447049751) (lf 1026937272601968724) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642841255) (lf 7896125297933001785398) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804653068439) (lf 6272586620770541846548) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195149) (lf 8191327257303536304202) (lf 3195149) (lf 3195149))) (node (node (lf 990879889489035404) (lf 117653516009496) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55531042021381) (lf 8486457149184428113996) (lf 55531042021381) (lf 55531042021381)) (node (lf 14967038111) (lf 7453340372176197894166) (lf 14967038111) (lf 14967038111)) (lf 3424567))) (node (node (node (lf 73735) (lf 3449251) (lf 73735) (lf 73735)) (node (lf 26940786663433) (lf 8486466129995403804700) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162629) (lf 7010528434717234380808) (lf 59928820162629) (lf 59928820162629)) (node (lf 1062978719843958954) (lf 828759099465662500) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 2214731789) (lf 94561892663307) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 900814488306401324) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 6051252709085342334988) (lf 1728595) (lf 1728595)) (node (lf 974903) (lf 999892582744703018) (lf 974903) (lf 974903))) (node (node (lf 13745439023113) (lf 1117018059967332363) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576050203) (lf 9150611981338590085174) (lf 34638576050203) (lf 34638576050203)) (node (lf 48933972287513) (lf 7969741118750436147220) (lf 48933972287513) (lf 48933972287513)) (lf 3211543)) (node (node (lf 10671579287) (lf 963886874261880856) (lf 10671579287) (lf 10671579287)) (node (lf 125907571875973) (lf 9150548947436481200212) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772459235) (lf 828750302701420570) (lf 15772459235) (lf 15772459235)) (lf 3342661))) (node (node (node (lf 13422952585) (lf 3441023) (lf 13422952585) (lf 13422952585)) (node (lf 129204361715875) (lf 1116987273641295912) (lf 129204361715875) (lf 129204361715875)) (node (lf 112713566560397) (lf 7969849198544423469064) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 909817291662245924) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879587985) (lf 963870385144250422) (lf 11879587985) (lf 11879587985)) (node (lf 11879686289) (lf 7896125292435443646508) (lf 11879686289) (lf 11879686289)) (node (lf 51132995510293) (lf 7231889365801174908940) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712122584) (lf 909831590682116158) (lf 16712122584) (lf 16712122584))) (node (node (lf 10404098780955983101962) (lf 1035913683047514136) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4228309023) (lf 1026937269984591930) (lf 4228309023) (lf 4228309023)) (node (lf 136354006204616) (lf 909808495569223700) (lf 136354006204616) (lf 136354006204616)) (lf 3522845)) (node (node (lf 1335331) (lf 900805692213231644) (lf 1335331) (lf 1335331)) (node (lf 14430101699) (lf 101166479220778) (lf 14430101699) (lf 14430101699)) (node (lf 130307497681061) (lf 7010528444612839030810) (lf 130307497681061) (lf 130307497681061)) (lf 3375445)))) (node (node (node (node (lf 1204363) (lf 3424613) (lf 1204363) (lf 1204363)) (node (lf 125905692565667) (lf 7527091322972686172188) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399365) (lf 5903633718300100444168) (lf 14027399365) (lf 14027399365)) (node (lf 57731273498697) (lf 7453277327278972731424) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 112711552966797) (lf 774704907143184412) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292621) (lf 1117002666804314152) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 6124985642184786214924) (lf 7449731147) (lf 7449731147)) (node (lf 15973843152) (lf 7969876236634862157862) (lf 15973843152) (lf 15973843152))) (node (node (lf 83418980732527781374738436) (lf 954873077803057159) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1499191) (lf 963870381587251254) (lf 1499191) (lf 1499191)) (node (lf 12618104422856315822162) (lf 7969903243938975268876) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3318163) (lf 7969903271426765963326) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736230924) (lf 1053936877918584856) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15235326147) (lf 8634031099575349706824) (lf 15235326147) (lf 15235326147)) (node (lf 6241755165) (lf 7453232285785140805654) (lf 6241755165) (lf 6241755165)) (lf 3375405))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 8633977032190565351452) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175328513094792527882) (lf 7010501413119470108680) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13355938164705535475754) (lf 6272640672762163413028) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1302673) (lf 9328607272) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 1053967664244621352) (lf 4228259887) (lf 4228259887)) (node (lf 5436448841) (lf 7231799293808627335180) (lf 5436448841) (lf 5436448841)) (node (lf 1728691) (lf 101166479114282) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546408279848181766) (lf 1117009263874179083) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135802505322647) (lf 9150503894947532996662) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973401685) (lf 7969687075554907602964) (lf 5973401685) (lf 5973401685)) (lf 3326221)) (node (node (lf 4228128799) (lf 136347495383064) (lf 4228128799) (lf 4228128799)) (node (lf 97926681115943860034904068) (lf 8486466156383682871372) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6376005665) (lf 7674728322658879438870) (lf 6376005665) (lf 6376005665)) (lf 3440955))) (node (node (node (lf 13745036271621) (lf 3187075) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727649128485) (lf 9150611967044938924060) (lf 57727649128485) (lf 57727649128485)) (node (lf 51132458639373) (lf 828759097586614280) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315742797) (lf 792723701350400036) (lf 7315742797) (lf 7315742797))) (node (node (lf 3288473609) (lf 918828891312324652) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 1026915279751823404) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 7010483400919983849484) (lf 14430150867) (lf 14430150867)) (node (lf 16712130775) (lf 101166881767472) (lf 16712130775) (lf 16712130775))) (node (node (lf 48929945346057) (lf 1117019160754192486) (lf 48929945346057) (lf 48929945346057)) (node (lf 11584834534455803985946) (lf 954873077803057210) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 8120901657) (lf 7969786154746709934100) (lf 8120901657) (lf 8120901657)) (lf 3424537)) (node (node (lf 14966579351) (lf 1117009263874179096) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182341) (lf 9150639019429028773972) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007363) (lf 720660609754202138) (lf 15504007363) (lf 15504007363)) (lf 3342667))) (node (node (node (lf 221195) (lf 85771235328024) (lf 221195) (lf 221195)) (node (lf 1053936882281627786) (lf 963870381587218472) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912724033677) (lf 7969876220142187741192) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960551) (lf 7453250308979743342630) (lf 7449960551) (lf 7449960551))) (node (node (lf 1204243) (lf 1053942377691824182) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 9150503889449974857772) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400518164) (lf 7010555458514021908492) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16711876792) (lf 104465953521726) (lf 16711876792) (lf 16711876792))) (node (node (lf 10671595675) (lf 100059182333976) (lf 10671595675) (lf 10671595675)) (node (lf 105015575691422) (lf 1026938369496236090) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832722075) (lf 6051225692985136201750) (lf 14832722075) (lf 14832722075)) (lf 3277089)) (node (node (lf 11208532131) (lf 1026906483658653724) (lf 11208532131) (lf 11208532131)) (node (lf 117661570236610) (lf 5903588682303826657288) (lf 117661570236610) (lf 117661570236610)) (node (lf 129757741858980) (lf 7453277323980437848090) (lf 129757741858980) (lf 129757741858980)) (lf 3490133))))))
set_option maxRecDepth 524288 in
private def p38684 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34288bc0f703e940de05d90370275445616880d0a22721d438751118a364192887c3212029443625280d0a21709c40078174a213022c25180fb01a1441e2f4822aa20b00bc04b5103a0e21e5a880c2571f363ff287ed0fd017543fe42f87ed098943f63a2907100d11d2e3a580baa1f714342bb50f980ae056c09d443f8c7610fa86ec0bf018a437287bc31f048d43d683887f0a1e70a1417350f18e8202ea801d003047143be06f82ec9f373e6c17650ed8802102403450eb8256145a424c86710921aca874c6070809439e15e82eca1cb015c129803300c9438e17c838ea1c30d5c1bc50dfa0e21eb286ec47f0145436e1cc83fea1b3056c06e8257057a405286bc057006a1054033501580ae411c406878d046e003c0029014a08f015c398875d208d40d681a823c8f9320fc3e450d5820e0c5a869c80d0f35434616a8694a19f077c293814ca197071403f90ca8fab213c3ea50cd820e4012865c37902ea1f2e3e590c9901a1db2863c743017540761ab80bb203a05d2862c2d50d3d430e3a7811ca183061c0f75073a0e607ba815c1ff205542fe02b80d50126019c85ed0710e7142ee0828138a173425c132879110b1425e3619096a16f21d43dec8670f7942d681c877ca16720fc3cc50b180863df2857c7f50f9a1cfa856c26d2157024c854c79b101a1cf2853c08501da0a9c82d50a584260c6a851c2d1048d4286377909f8e0e214c43388648f2321143c8509d817e40fa84dc2d11fd942667d585c4a0fb0b7c83e50978d961bba84ad0390f2d215642b88548e931d2405d5093900e205c43c47f990ce1fe2848c0f3207d415e0fe90571ff9423e1388795211b21843d582eca1171b542d78712a11307641bf50878c3a3d62842d0810721420e180837106b9420607590308e9f1d3c430872aa0ff12a4068507d8c2e0932826c0e920993fd605f80c51fe940160ee9004a0f70c4c0d85079869a0dfa80dc0bb20361e523c9c85f0f251c5e05d87410e2e41de3d482eca0eb213c3c450738efa41c6427872ca0df06240f7505d80b6095c82e506d808641ae2148074a0d303a4037506782b607ba832c059017640dc0a047bb90e61eea831c0cd06fd41863ca904105d1417e0218f94a0bb00c4032473790c21cda7eec8710e253d7e3618fdd10e31c1c7af8870908f1acc423881aa0b7012c05050598102016c0fe904920af09b482ac78720a721843ca4071884e01c281ad0350f11414602d9048a09f06ec0c580bb012a1d0442f8734a09b021402080a0a0971d1405d504983fa08e2823c065000604e2822c1a1062d410e04982e70e6e410643087aaa07f010c037503d811640ee25180d0a06740cc05d5039909e1d6281bc759206b213c3a250338e8e3e4c09c47b181761d24175871f8e3e1ec2818c085034e3fd23aac85f0ea940be02c803301ba056c816c0651fef02ec7fb8728a0570b741968246a05320fc3b55011883e0f923c2d0110f09409e0e18138a04b0b9c7cd8236a047217c3c2502190c21d9a80fc0bb203b1d9c80dc8610e8540661bf82d30721405e083814a8eb71d6c41f878aa02b04e403290138eaa404642f8728a01f07bc08e877b201b21843a7500b808a01ba423c873108d40060449000a0131c7c3c6500790ea20ce4338832a00b0cbc0a550038f1a02ec38f8748a0030b6413e4fff885e01d27fec1fd046d3fee1738ff981761ea47fbc85f0e813fd602480a09fe702fc7f8c0c106fd3fbe16e8fed83fe091a7f5c3530df13fa616e8fe783fe09227b5c0471ed53d3e3658f4e9fcb0f343dcc5a70a211c9639287b89fc7082410586c0813716ac04d4fe18ad61bda7efc59903d61712393c8510e4e21c47eec6cb0e253eee7dd87ba9fb71b841a8c3510df13f660f283909faf0c0c18b4fd58dc20d4437d4fd3840600aa7e8c5c50d8e1364409876109f53f3e100804b04553f3636b87129f97137c2d48fc98256144a3d9c8730f653f1e06785b89f8b1fe443388108de31b0c3784fc38b461c2a7e0c13506493efe2d587fb8ce61c2a3b0c8570ff51c8e39187609f7b013c1154fbb90e62142390c7210f6e0c927dcc7f7100721cc4014fb785fa0bd4068409b83e6026c0d94fb58db6152c09a85209f670b6413c4fb185ae09ea7d7c66d0b4611142444fad8b863eae42a885710253ea62fe87090a213e9e00c802707c53e9668c828f1dcd3e8e29a852d022d3e86079806e9f3f2a845dd862b17693e761748f9b8f0a217c3d44f99818603340fa4f9788021b8c1ff4f9581e201c27c9c83f0eb53e46064802a9f1f1b142fa8f8d8e0e207c42b88688407080c10286c09f171b8c25584009f1312ac1ff4f87896a03427c2c6b50d7614ea7c1c6dd0df93e060788f7f83a207d27bec0f100dd3dee078842f00e13de6083812e9eef03cc0394f7583aa07d27b9c53b0dc63dc6252841f1edf0e642004f6d894a109c2004f6b81ea10b40384f69894a109c1ff4f6789d213ac35f83151ecb08a4110802a9ec71b442af86f09ec316ac3854f5f90e6218a7aec2db04f93d6e10382789eb31b0c37785ef1eaf214c40ec86710393d5614b8f538e0e1e8c422886a9ea3185c79f4f4f8dde3d363888f4b90a23d2643988709e8f1b0c367854d0de13d16361862f0ab61bca7a1c6c30da21bc27a0c4e309ca00aa79fc20705ae093a376c6c30dd9) (ReplayFast.packedGroup 6 0x1fc07f810702ea06346ae50318eb20afc88590311bf201fc8558e1d01c641a467c818b2312462e01680451ca209441479042a313460c0839187a13a052a8c1d183230b0964768518399f2356470e8df9031641ac7668163230306bc4b2517f8932109c765517d8cf60ac28bdc56922f31b7c37b5031857e02040fe90ab20d240c46698ddb051209b43ca88610f5645ac8bbc2591c2140c60fe82bf20623424711917581b20a240c5916ea2db45b41448d08a0630afc0fe9173206209440a580bf213a01bc8b8804520aa040c6a8517381fe041c82a9171a2e2062c0c48caaa2e333840c68d4aa0630afc04081fd06ae09c43ca88610f5640c41448ce101c60bb2818c2bf01020d5c138879510c21eac3cb884f0f0645ac67080d9206245be040835704e21e6c406873d20aa000c049516b857e45aa818cce1031a352c18990311c2945b63ca88610f560afc711916b81c60b9a8aec289050a33a282ac081038a0d5c82a8174a2170afc73f8df1010207141ab90ab1c32038c8348cf10512062c137879b101a1cf43b6915ca1ff02043bf877b107e21843cc8767221541068208794a157074487f47cba15609ba3acc7590f963a6c7718e031d860af403f81fd22c238ac07190691a220a240c5826d0f36203439e8093005a00ec8b4cf1922cf108c03a5161a26a34448b09165a26639aa8b0c2bd00fe07f4144826d0f2a21843d580d921c3094417450b5850642023e5c7cb1bfe3a1475a8da91ffb01fc0e28357059207f419090e08f970afc83487cb1ffa37e46d28cf9064203648128e51008a44cc70e818b216a057485dd06b1d9942d60e2878d216a07ba812c0d900b607e4128828f20493ff615f808103fa3ff46c28cc1038a0d5c06c828904e21e5c3cd884f101a1e0c39e876d2176363c0c5915d8126000c0ba50bb851207f48998d9704a240c601c82169ffb07f404082bf1ffa334c06c828904da1e5443087ab05d53ff619081c903fa020415f835721c11f2e15f8e7f1be2367c6788081038a0d5c082828904de1e6c406876d02ea062c0c68e19216235523c6c1c500b60c8485d47598f1a1d6474d8ee31c063b0c63a8db71dee037c0fe807f04ae0af47fe8e2b0f9606246b39057050a45723e5c15b020a070c03f805b02ee1da43b3884f10c21cb43c4874300ca01b411c80bb006a181c25e87ca9ffb037c0fe807f04ae0af40758ffd02ae359c818828320ad3ff608281c301be07f403f82bd1ffa09b43cb884f0e5a41748728d6722bb0c4c7354ffd81d6037c03f808505060a148408e6b1ace012c82e80a10e52061c3b2c85f0eca05da3b5c07f22b91d663c68ffd1d0a39fc6268df11b3e02041ab81c5020a1d648a6876b02f5423e1898e46a0b70204042827104de07ec141905b1c8d1dae08281c501be0d5c04082bf0ed21d9c3b5884f10c220fc3a8877b0f3209c4137800503f60a0c723908f1c32056c0f7818906263552847c04b010a03ac84080a11aaa061c0ab811c8eb304140e2835701020afc0bd805701021da43b5884f107e1d643cc90bb04de056c0ab82831c3242046aa4ffd8f1a0b247fe83211b0a36a46128da500fe095c06f835703fa423a8a8c285042d3ff6164805b22a230b46ff8df91b0a037c12b808103fa072486c8ffd202a376c3c48157109e34f43cb9081050609b28a8c2c900fe07148b09150a2b30c4c6ae5151838a0b2475a8da518b2436412b80df1c3a40540758ebd02be055c6ac81a71eea45623c6c78d22a1458e1c9851b0c0e1254203516186ae07f4870c2710f2a21843e290e0a2bf07e41478216a2a33a6c7718e031d8631d468882bd00fe43260fe825701be0a2482bd06104d91f2e78c8f711e391e36864878d1be230b46ff8cd31bf2016c164825700fa0a2482b478da1921e3403f81c522a2071403f82c90f963ad46d4835703fa04148aec17b20ab42cc13847cb859207143e5825701be1f1c82a90d9202a38740af81571d9a35648ac84b103aa455c0ea81a91f32456e29285b8a2b33b342c884e709c20d4c2b847cb838a01fc62c8c2506ae438408287cb02f5455e2dc915589ce163a82ac2c900b601fc6d28cc106ae3ff4144905504dd454e33782b2a19343246f883211b09432603f81c5219245467428e7f1b3e33c415f8357020a0a240bd826f216742cc3b550c980fe0b241908da9184a3694660825701be0d5c0fe828920c209c23c6ce011dee45343c68e8e8f8f0b2402d81c521c21f1c7fe478d8592016c0e2807f1d7a36bc8a78357020a3ff40bd90c90f191f1e3c4884f0f8d453e76d825718d54536747914b864236ba3efc7cd0fbd45262668488a28f217c3b2514580fa036414780390125450e08081550271450601383e8a27f0744068513d83fe08aa80dd01b04e13d760448f5ca277011403951398966034289bc0e7093202ea3a3c747017544d60208f7ca26701147be5131830e05d27d0c0451f4144be0208fa0a21b03ec886512d81f644ae25380d0a253108c03950ff829600647be4079808e01e2834c04120d11d1602b80bb00ae1d14427875921ee04e23a0c0bb21fe1d02880c0572201449e12b82eca24b02ec3ed8742a2471b0c7a75035a06a02ea890c2c31ff91f6e43087daa23f022416780d0a23b14ac0a6511b81da034288cc05701761d0442f872900d2001480142fb85f6)) (q (ReplayFast.packedGroup 6 0x1b1c27e44fb8d8e13ea138c08104e11bbe36186ee8de71b0c37944f98d8e13e2137c08104dd17d636285f48bdb1b142f645ef8d8a17ba414c85710511ede42b87b68ebf215c3af481f90ae207a41ec86710c51f8e43387e28f43219c3d0477190ce1dc238dc84f0e351e0e42787828ea3213c3a8481790be43c238ac85f0e291f6642f883c8f9f217c3ec47c38f9e1f0a3d3c7cf0f4d1dde3e787768ec71f3c3b14815902e2052403c817100d1ffe40b87fe8fd3205c3f44775902e1dd21cbc845072d20de42288369057211441547e7908a1f9a410c845104120c64398830904f21cc41347cd8f9a210a417c7cd105d1fd63e687f48faf1f343eb480d901a2102416c80d1059202e41f880a8eff20fc3bf471990c21c623e9c8610fa51e0643087808e0f21bc383486590da1c1a431c8650e0d21364318706909721ac38347d190d21c1a359c84d0d651c7642586b2872f1f441cb40158e3a005238dc71b00291c6638c80148e2b1c5400a502781ba015c8644fb386ae071416283789f63016c8904f89820a01648134f7b8376468a7bbc04d21b93d6e0448fb08f9702247d940a9810a02a2052c0850149112e045844a850302241404279811209e213dc08904f509f6044827c8f4702247ad427f811209fa051c0850145028604280a0814f02140534185810e06123cdc6dd0ded1d961d08f888eb301147bb472d808e3dea05dc75901763a6c7718e031d860af403f81fd0eca38ac071872d1a220a240c5826d0f36203439e8093005a00bc01d916918e91cb677187651c56380c0dd8ec300fe41a463a876d0e5a359a3cac77d03dd1cb608380e30296053c0ef8f210e5a1d0e1428e6b06263bda396c25703fa0af402d826d20b21e5c3ca8607109e21843968743226e3c747b8852b1e32466c78f476d837644c23b2cec303fa380c03f8ee3057a42346b387651a2203641448037031a42b23b2d08d1ace380c89a8c7500623b8c06f810303a205448c381870eca071c79085271e3e05943d147658eca05943b3c52b1e3d1d9606f810300fe41743b2872881771d648188767017637fc6308e851d6a340403f81c505920d5c0fe80d504e21e6c406876d21563b6c8858e1f0316468c8b78d5d05160c4c72d40bb857e02ec3e58df1185a334c6fc8ddb04ae01f414481fd04da41048b547cb857e01fc0e287cb2092316467c8e1d01be095c017818b2262410c6ac828f1ca20c4c75e50c9a0e60192824c07f057e0d5c0fe919522e609c40a787970f2a213c430872d0f56412412b916d2192095c06f917523420a2417451a199c2059c8bec52b1a3d45d602d90e500ca00bc876c31319d143266a58cab051245aa824c2bf186645d460347cb80fe0afc73f8c4d1c3233c41ab80df031600bc14487ca817702ec6fc8cf918b242346ac81d102a241240b291a0a093063473f8c590f13037c01881030f4502ee15f8081017637c461690c919a502ee84681d1057e07141ab917d02960afc040835703fa09c43ca88610e861e5c42787890e5a016c0e2802701fe41548d480df04ae02ec82484950c0e46ac01890eca357181c24a8cab005e43b28d4cc19031a301a8bec08119e235541448103031a09bc8598174a11b074480b47678eb21d9c6ff8e851d6a01fc0e28357059207f4138879b101a1db476d908d1c3e468c6ae810700fe052c8be818702f1468e03f8103031205d2846c1d1029603fc8c64767a0621d643b38df91cfe31640e2908d1c3a44c48d18d58a34f178c01551a3820e052c8d1814ea34b0c4c72851a383be3b3c2de91a18a563b32898c0df02c20624839905ca11b074473f918703a2052c0838d59030e03fc0a8852b1d9a059401880df0f47430c82e477b908a1e8a3b3d0310eb242343b381fd226230b46ed919d1a7a041c0a5814f1c0206fc06f8081057e45f40c3877b10c21e541368285233f0c4c6f4477b8ef607bc0b3852b1c1945f605f8049010a3fd4051831322f9467612b80df057e058482e91978e5a213c3d682eca26307f402d8081057e0d5c13887950f36218440687430f561db48ca9131020e052c0a7919701be095c8cc519b806a104c0345199857e0bb28cbc1df017e041c02481c5057e02146439137190605e42958531030e04bc05190dd0f71465615f808103fa0d5c138879510c21d0c3cb884f0f121cb438d81c500b6040c82a81891866037c12b80310176412400a8069092a181c1c98409080144c615f808103fa0d5c138879510c21eac60c80df224d1d9e04082bf189a37c470c80df038a0d5c8c78d55020e052c05f81df1d4a465443087670f2a09c482d800f2261465602b87430b6202ea8c7c161031243fe87f81eea11b40c43ac918f2119464e06f905ca31f07f40e882bf029605440128019004e03fc083918d1a7a463c0e685351c1d463e0e89187035630b4018825701be07f40758081057e02148c7826d05060a140528de923231c2c33b822aa31f016c04087970f2a213c430872d0f121d0c0349049017610243038495080146360759055030e07d2846d0310eb231346f881d1029642348c4c2631d4d423607f8357038a037c04082bf230e061c0ba908d0ecd461e07581f4a0631d648188dff1d0a3ad403f81c506ae0b240fe82710f3620343b690691a0242ac8858e1f0316415408191871ab9442e0e8814aa157) (q (ReplayFast.packedGroup 6 0x7f415d90ad04da35443cb9071232502ee3a181fd21f202ec670828901b2418205dd18301ce03646038d1d1ed634540fe82bb22664574674826d007e02ea8c1c1fd2306457c6035189862631028c1c0f1201607f48ae9060a2df0b840688495096a1d240e38c86a2db1294203516b890602928b4c66f05614586670915f8512418289bcce122e244dc6a5514385c244e289bc037012544c6840828310dd43e687c9121a0d230ca882c4cd0d4d440e213913aa20302942d581b0a1f30054834838318d543c6336870aa1df07f4830c2bb20c209b286ecf8d0be542fe0888316a15719dc7b0505b9f621d6c7c4504985c203423a1c0150e863864824905b2312313282ec74d0239416e74780e3057641a467882890316415c7238045215601d482d8d55219a41746cf505b82c6416a855c2bb01c641a467882890316415c723804500ea42ac049803b08463a72855c1bb0e76423e3bf81eea0931d0c70c8015209231348478e8ea15306ec0c490a8a11f42ac6aa90cd1b3e42fc142908ea1b303bc23f80a4a197106c75350c9820a06ec39490c3a28e05da85fc2bb01c6056c84790ad83f600cc136910300c942ae0dd818902c242a60189026a0931d0c70c906919e2062c74782bb1c32038c678828920ae391c02280152092433403a8d9f20b241760ae905b88523a8a82cc98f22a625f282bc03903f6413e04990a904d941266788289035e280c8a989f08a83047c2a0813aa06b03e40fa5031873e0e7436042ad80960ab424380a4a05f071c40b4ee380ca404c7c447438e863a3a3d5c49b09891d0e1c1801484df430c03240bb8f2e1e0c10b401581760c7c13780151dc512e60c68348802b1d0c137801509721eac75e486d90ca20542e147ab99f238746fc818b0f5639444368c590eda40d2436ccf91c3a37e40c587ab1ca2036403f82bd23160c4c8c147ab857a094406c8039051e21b225cc01504de0af43a181fd0972414c3d5902f1bb6334c06b828905d540be13780bb063e07f415e874309721e5c83a823704b21e643e48fb31e4540961898e14897309b4818828919a500561379049002a094412b8e512266316200ac0bb04de41246fc874319f20054761831f204a316425c8ebc8e2f400c0a644b9805e03640e2807f057a016c38b878720121cdc398874900d21254204902f1ca2413c04a844d09723b2c82ac0f909a940be01787870f02457a38bc2bd063e08dc11e81f91ca240d406c81c500fe0af402d8717005e036415e919700d2019481781651d99413e0c6903586263562812d02522663942812c0d9057a07e41478f9d046d0056761831f068236948128c5904ae0c7c06c82bd038a01fc082902518b240540ab8d59005e40d402d82370f1640247c987310e92050424a851b00d20054204839307fd409615e9133204a3942824c26f057a1d0c05d831f03fa4124669828904da1e5c83a823704a2095c6f49133185941260fe82bd20621e5c3cc90750f9208dc12b8fb322c231d2818c27104da0d5c1448d108e8709bc05d87432061410e0ad8f88a0630c7c771cee3206237fa820c103231940c675a87c586ae0b140fe87c48e8702ec3a19030a06b07e48d25031869a3af2817c4950c0e1024295840490e7069c8c3474384de0af483480bb063e07f4439902f18ea380c71582570eda3ec46b3878720a61d0c136502f83fa0af418f902f04ae30b41ab87c59f6609c482987c4a05f07f404082bd00b60c7c7d887870f164024829877f04e209b41ab8283050a30b46ed8de901be467442081bf1a7a36143a48107205e061c0f781670b6238348678e0ea05f041c7fa8311029a0c4c801c6e7068521ce0fe8081057a016c18f80eb10e631d4701825701be3ec43c3900920ea414c398826d05060a148408e6b1ace012c081803123260294050871900d2055c0b285ab1b6e3c7c817904b038e3c8480190cea05f10241c984950a560ffa439c1fd057a0c7c43981d1205e095c6169187034e46340818c18a05f07f415e8fb10f0e408c82987a904e20d5c8778c2ca00700948c8487383fa0af44398257185a30941ab81c51f1704143b5487383fa0af47d887872012414c138826d06ae0a0c6168d852102037c0e4904702ae34f21a4c10310ad0d061a086b9069109be05d831f1be23a6c73f8e8506ae0b144398cf1051209bc3cc87c91f6521ce6f88e9b038a39fc16283571d0a02ec18f9069189a037c7c58e1906f221cc3e28d5520a609c40fd8e4706263a3a7c5cdf1038a0d5c8018f8b034e35527c5cdf106ae07147c5900381d60b1482d87990f920de27c5cdf102060b141ab8187219521ce0dd918e90df0aec82b486d80fa410a435c05b200521a602d903490cf035c8274863857a4402430c1bd205d217e7c5853a90af0b1482a443f810610fa427c07d217d21160de9142908706f487c4841837a436241fc07d220901a602b806880cb015c032406b80ae01aa033c05700cd01b602b806c8be31b142f845f38d8a17ca0bac07f02e908de02d8236812f01f404b426d810209b20bbc07f02ed05ee03f817a812701f4049443b810610ea0bcc07f02f108ee02d823a847f016c11f423980b608e211ec05b0479050602c81408277016409d413d80b204f209fc059027d04e602c81388873020c21c443d810610f204ac07d012913fe36384fe89fb) (ReplayFast.packedGroup 6 0x41e47814d5d84ae038c7849161050602840c390c90b7e01940368f0d006a102478183990a4a340625883fe98c3095c38c804901c643bc14180a1014a061c864806500da00d420c8f0308fe3c2238cc76d1ac510be79d84a11e6d02ee00a80bb085e3a146ff8eb51a020b0c1c18e1f0316035c6908e5b1aba31848ac8da90e3135766808e85058637fc70f818b01ae348472d83131a023a141618dff1c3e062c06b8d211cb601146ae8037209e058c03a84291dd1413e0dd810321864172690c28b20ad1c6638c886e8a8341c43a890390a82019a644c02f01aa413a437c18d020600bc06a826e885f02ec00a8743191210bc6fc8cd303fa0a2404080e322ee21ba217c42f1a4233e482d816102b635648668da4a0b700bc0c5825720b306ec8134f3982060472690c2bd03fa348401790249a43095c3b68cab219a33040ad918321d910be2178c591a423ce46d290cd200a356400c816321753ce60aa815d1ab241b47664d21885e46146904f2988b20252690c42f19f2062c0f28cf912ca06bc82c828f234910be690906b005a10bc85f8f29006e423c12c8d77219a3722794d05b1982058c8668caa885f41ac07182bd02aa10bc6038c190512062c82b9188885f0574016905b0076423c12c80751e7210bc794508f81c60a24877506b83fa0af48128c0720d6330419781dd219a0544655816322f941ae15e81fd204a0554655804302ba416e8358d1e9a43423c15e81fd04b2038c82d8d20a17f301c6128037219a306282dc2890316416c136508fa11e0c4c157915d12f94096071818b2049423e0f2917123014096144904e9913005488080150f120e0c70e47439be21d0c73f40bb802a41a405d8e851bfe3ad463083831c3e36a46444eeb894a0ffa6d4c16102b635748668da8991303740dd8c891b5243346ae87192151322638c810500fe3224019803122b2396a644c2c303fa016c03287290eaa408c40b8715226204ea439c4a509a91c6612d8eea817741a400a80bb1cfe37e462c82bd00fe095c06f8c891ab243346d281c3020a21cc70e91a502b6016c0fc90e500662184394872b0e3212543aa9023072604ec8c8823890e7074c4394c899bf20e0c3b68e1c817741a48478c890175310607781ad0902028a05dd02501de423c834801506d602ec6209136a0931eec4264c41a04a02ec071908f002a310482490cd217e056c877828521f142fe866804901de460c8b08283014a11fc87c91830376038c0fe805b0576020408290bf006a019439487552046205c38a88432263458c82850bf862639ba83cc03500c94126824816102ce056c6b991311a594126824804b03ca03bc85f82830142029424081b0a04b005481280c1017e41e28cec39907c5465618f837ea31b00a41f2516f81a60aec20d919700d9458607190eea04b423c83490251913095c12c8c88a29f080c1155025a11e41a400a836b0176409489bcc2d226e34f48668d8502b6460c8cf513783fa0aec0b080312326460c394872b1bd2408c3c9900d009608dc828826d04e21b641418287060202841ae81870f7e04743db81010649409605d908f002a310481280190092012c802904902c2056c69650f98626365a824d18321f206246a85025a04a43348248dc902b6460c1898e76a09343340dd80e303fa016c15d8081010a44dc0ad8dc30836418414180a5089a1d0424a849b0932372c8248dc6a26f43340719183217e0a0c0508187062639cc6cb841b219201b2812c1e5204a42fa05dc015017644061c18dda9f3b0af43048f9d0471423e3a18df0a0df13d408f4c418f121d0c00a8c4120de030405f80e903fa0aec1bf831f1f621e1c829908ea0df00543a18789188241bc071918903fa4632847c26d050a4622824c1e1209141be024806ea0b706ec8478798a04b0a0c8374c41988202fc07480ef1832320c812815502c63094642832f02a2149c2df8c86a04b02fc060837f063e0cbc82d8c24988307940fe82bb204a44041368283050a3102880c08501c606ec0fe805b057602043cb905321a641d48638237063e41a460c815502c6309464281dd02a2149c8b78c870942322a812c1fd05764094136828505060794620d0691882012c837d1010141409607181bb0f321dfc834906f18311e263a181fd0576005405d82510f1240946708e151c460a2406c826d21a61cf41899136a04b095c12881fd204a42c46208313229d44861cc8406a04b0aec1c18d091ac60a2406c818d006e413a3c4c25722420e0c89a914e81771d0c0fe80bb01be1e248129160a2bf33a41898d08a17f037c87750258e8607f405d8015204a1e241c18d08a04b037c8af47898f12388c3c480150e8602ec85f9195204a352a8cdc1fd05064182812c0df21de0a14812519582ae05946c78e231c6a44c619781dd0a56054285fc789017642fc8988e22a323146c3038406a263460c81250b382ea42cc13850bf8f1202ec8c18e1500961d0c0fe82bb002a352c081919300621ca439590230f26403411b826d063e0a0c08e81871fe602823c4c0bb01be1d0c0fe8081002a1e241c191311ac6055c6d781d3217e0ce418b518fa0e201a28c6c28520c1462e2598f6ea30f037c20c87aa8f13074c1c18788a17f42fc0a5478990e6461c6b181870f11460e06f82bb050a42b287cd0f9050a1e246a850f981be)))) (q (q (ReplayFast.packedGroup 6 0x25422684bf09aa35c2359c2ad058607f41ab82710f321f2400a807102e2094c12d81731d3a174e1c384dba26e34221d6cce9097235420b9cf23058607f41ab82710f3240a40b98178872f077c0a54173830e429c73b417180e20ab416181fd0102016c00a8d23026239bc0e290cb17f21acc688802f00ca1ca439590230f261cdc8068fb120a209c418f86d906b205c40b9908d012a1c546b385d3023e136c1d683970e391ace0e28bf921960b0c0fe808100b641b48408d67020600c403287290e56408c3c98715201a3ec482882710ba61b641ac8171023e136c359872506493456161808100b61e5c829907120ea431c032806d20a2125401a802f0812181c7b78d149cdf005415680711cde348a78cc66d0cad09be0818031031209ba737d07b1cde3c646888e5b1c553c6616181fd06ae432413891710f2e41c4032802f22ea3422737c2c31cde38ac8548f191acd39be16181fd0102016c1ab90c904e2061c3cb9053214e41c483a90c721ca01940369051092a00d420486071ede39ba83dc38720f63bdc0fe87c7063e342484691378972358a83dc38720f6429c153804b014a263c898c66d1ec141ee77b82c303fa0d5c1388e650f2e41c48724d97a14e0a9c02580a50b5641ea691cd231b2d21be43783131acd365e16181fd226236dc1ab90c90f8e09c40c3914b0f2e0e1c8388d8f21ca396c6cb90a7198144c6161901506423bdc1c38e2b2152359c72d8d111e333c64836c283054e42b47354f19809202840528187035a409c3858035090e3c62038c2ad002a01c4836911d87023802836d06d22030e0463550bf98821c2a836d0bf20d932263348c88a1ff401487cc01900dd42fe1c282c3070242ec69090bea1df005c03750ed8bae17f285fcfa11cc942ee0c58e22a0db41a41c08d08a0b306ec0e18d8e80e30ab416181fd0102016c00a807101e603b407b80fb185a31d46198c072196320c1ab818b216609c485f800320a61cd482c90c680e30ab4161801500e230b482d8ddb225e334c8368191207e34f2836cd211f4237a282dc3871c0101c615682c303fa0054038906d219642ec82d82c31a4243b47d08e6aa1db0b0c69081fd097240fc7d08d50a17702340c59171207e30ca836c2c303fa413485d8c7506ae12e48368270a1770b0c690916503fa12e47d090b11aa1413604682c303fa06348268c75235241ae1ab827121761e62826d04d2162359a826c2c303fa0d5c13887990f920e1c74e8d6280e30ab416181fd00e241ac865904d20b731d41ab82710f3240a40bc504d855a07f482d904ca0d701c415682c303fa00548358c7506ae215c138810320db1e6485d8c18a0d701c415681fd226a41366888857020640fc6554ea79dee07f442b81031ac501c600a82ad058607f4040805b00e23a9c865904d18ea301c1ab808504e21e5c8299039218e1e3424a8c2501a2077c64384990942320c82ec69b19154136897906c9d4f01c415682c303fa020402d8ea718ea301c1ab81c5010a09c43cb90532072431c3c68495227e3092753c2ad058607f4040805b226a34441ab81c504e21e5c8299039218e1e3424a8cc103a2222c0684d23838a070c6db4071830e0ab400a82d520ba01c463a8c0706ae41ac1558ea680e3348c8269171008601c2691c2d5058607f402d904d1a463472826c18705e64132865c1c5037638aa836d03f22e141ae0c3904d014230cc02481891831417600a82f1070e34248268c6a9a4702046888d2306ae071424d901aa0b312ec04a42ad802a0ab41c08e8e9db71a7438542ada0da31341568cf101aa39fc6f88e9b058a0d5c82e90591db6386282cd06d189a39fc74d82c5055a33c406a905d005e37c485f872900ce1cd404a90591aaa432c7508409089a071402b807f002a41ac24a874721771f2474e506b81ee135282ec2ad1be233c400a818b20d6386274ec3871f660c7c846914c855b41b4626801501da0ab474e8e47209f429c025904ea0b3040c85f905c9d4f19544de4e9d84c23a9a156c01501da41b46268df1211e386485d9059006600d40188e471d3a355485382ad035a1c2a864d0bf0e520194001800510ad42fe1ab82c5228e1e4c0ba800f04e142ee07681870312355402480a101460aac7e1417586ae07140ba508fa0d6005283cc3851d3541b66f8801520b641ac70c8e8f19e2035c0c58e7f20da0e0474d506d858a34847d08e46a0d70e1c747505ba25e005282bc2d303c244b2827c2a71f7e0292812c1e11bfd3e1e097810b06293c0e2ee86569dd3159426f8fe49db706ec87f4eb58d1a034205dc06f12ca010c0d740158176005476d4e85829a009c1ff40158176005475e4e5b805e062c8134e1f857a18243444dff85c23e1a6d4c4b10a6a1012644c5d70cad1e263a887388e871d6c11e47198cd2195a00ac0bb1c021d0c0fe82bd002a0a2405d878903164094644802d007631ac8b38f02802b02ec70080bb1a121e243a180bb002a41a4635871902c2059c0ad8f0b1ac636bc0ee8c61820e447238cc1bb0e3231846d781dd020e36a40778f090b8244747854da984ae01240718da91e12466c05080a5030e11fc7818035204d36a608385bf1e1a17048678f0a98c3095c63080ef1e1245bc7874d5d857a465a630c2570e3201240718c611e1635748b08283014202940c3847f2192) (ReplayFast.packedGroup 6 0x6ec0fe805b19e212646438ffd184a041c0ef8ce98a6a05321a4c3211f6502ee05d910106910eb66b18e2302c63c2a0b9c0150156424416181731f42376c69e8de9225e334c0c88d2082e73e8416181fd02e641a48b88d1082e73e84897917102e60e041d64c4d81560b0c0fe8015189a42c468a8c2c989b33a482d8387189934561c2906b18e934466848d211cc9313683483851a290eb66888d211cd505ce42b83ad0206348465540ab80e200546f880ab189a015c8478e1901ba05840b3815b1d1e35547518d9f020e43348678e9b1d4a05cc24a84991d4214ac212814f07fe3a9e19583351d3b0e94723c3a30d8105ce70c81bb19e2003c0fd8e511c8e061c85381729cef420402482ab217d394604082c5203902ae00a9091015533c604082c506ae406a055c01500e23e8472381fb01e637c46aa8103015638640aa81891d1e367c42b90ff1d3502ae00a8fa11c8e35546f881fb226a33c425c907880e3005403880ab1ca2316406e8bf91c3939ce3c282388f1b0c843c6875b046d39460558071002a394470e80d71cb744bc67c4e51815600545fcc3871d79174e24081ab014502ae038801517f20374055905b1bb50ab60248d51217d02ae0388bf901aa037405782ad002a02ac67085d31ca207f41ab82710f2e40e483a878d1982423418f8fb104a6457a2e9c5d31ca30e1468845d383fa174a055c07117f203741568015015639cc7288e5a9ce7094c12d8e3921020a9c73b4e5b815601c45fc80dd055a02bc00a8e5b1c5639be1ab89809cb707f4840828304da1e5c83a8fb1063e42341c3914d1ded02ae0388bf9002a02ac06e8e51870a38b61c08e228e37021420a8e2d1eee4432055c07117f2038406e82ad03fa02ac05680af00b6005472d8e2b1a9638cc1ab8103006209c48598797030e41c483a871b214e0e4c70a825300d639448284e5b97f20ab40fe8071015a02bc00a8e5b04a60e1c77b8d631cca0d5c08190a7030e42ca72dc07117f2038405580af055a005470183871ac6040c0188ef703fa016c1ab82710f2e41c483a871b00d641441c98e518812181c7034e1183561c2a703c4a50801380e1c38f0897f301c400a8bf9185a034c8978cd301b6382c60cc42700ed2fe6038801518322fe26cbc42508093546155916a983330641c08385190934766a880d701ca34726a8cce101b638ca642cd0901ae388a60cd06922012fe60388015183235445fc9091180e035c6194bf99aa230641568071015e00548978c3303fa31d41ab82710f321f245fc81071f660c7c0a5814f03be321c29585bd1909354660c8015070e42c46354ce9870e31aa60cc2ad03fa01c400a8ce9069230648978d239a46040c42b8d1101ae38aa691cd4b01ae32aa60cc2ad002a33a460c8ea69a2b3bdc0fe84da98330e1c00a434998ea0d2460c4ce999d245c489780ba99d341341c38d09226a31aa5fcc1fd18ea30941ab878d212a09c205dcc19031230ca038c01500e202ec1c08ebc817701c475e8071055a02ec00a8bf904b63b425fccdf91d860714164910f1b4a2fe467c802f19d2348c6ac8d51063e34526a8d08d1cb63872691c0650e56403479c4ce983160e1c70e4bf99d8637e40e28bf919d134568d281f921ca1e1411b4ce9870e387481390a9006646946ac4bf981da061c85383871ca238740fc803321ca06243958d590f0201240508283042d12f60c6818b1ab242c470e426f86060c520bac42900e502ee00a807118b20ab405d817504aa3b4205dc071002a316405d8ebc82eb3e8472841718cd2195205dcdf9212235648978cf9031a03cc1c380ba80e30ab400a807102e244741378175037606e416984bd070a338401780650e52408c8ca8fb090df12c420344bd82ea0e140768085038e06ec16990591c6e12c41b9417582ea09be12d83811e1d05d60ba83850702342472d8e2282eb0e140ba872f0efe09bc12983811cca388c86090a684df0b0c0ba872903fa1e4c13682830e5e1dfc1c08e23097a09bc6b144bd81da012486080a086e70774068417581da43941c0904f1cc905c603882ad058607f400a81711c0612f443781750e521e4c1b9827082eb334c017817500c921be0388171002a0ab425e817519a600bc16181fd1a2a09b41458de91c020e1c6ed9027032221ba25ece03097a05d40df8ddb17f21ca487280651bd200c485381a71a792fe616181fd20461e4c7d8836f04e112f6076905b1bb612f41298de91b2e380225ece01097a41cc87280651bd200c4437c3131a7912f607682c303fa061c8538de9215a4394141872b01421e040268e071c2200cc2f5821882eb096c708417180e20ab400a817101da03dc07d81751a2238ac25e873d84b63c8a38ec02f081e116438ac0670d6742f404a44bd9dee0b0c0c58d2110de39aa0bad0cb058607f4040805b06ae09c43cb879920a634548389029218e094c0b981750006040c03386b30e2a0c4c25e8f088e2b12f473946b3897a35c20b9c71d22e105c603882ad02e2096c0b981c51e4505ce03882ad02e2096c7918015055a01c40b8825304b605cc16181fd0102016c1ab82710f2e1e6482990d320e240a4863873d092a1acc38a871d02ea000c03384091cee0c4c6848095089a12fc26a8f088e3b1c7418990bb1a111c76674818b1c291c568b881750006040c0338cab0812)) (q (ReplayFast.packedGroup 6 0x338632d8ce09a7b020c03e85a50b4622bc494836908ce239425b8d2385f21a9a690d09f0dd93476100827a9a2b19b433b895b129e334e041808119a5344632d808300fa02043828597125219ec336867711ca256c4a785cf0c8620ec3d38d098532340610a88ca99f307941c64cf190aa1bc2670c083010219c4334894f12b6334e2e78642990f0c041b88362990b020c24f881698b3021407580d0813716ac04d80d1010a06ca626c5a30b1d30ce1cc842107fd30b602680a2984b30b40e18c24985b30b46c181cb1c0930b60e481c5039a361a612c1c7038a36ea5fcc1d501f244aa422c03700b2035c3e2884510af1d5439a47c58322024a3c1c03501be098c20a80688ed71774328476781b2115401d80968e7b0104051471b8b6a139c2c444db83ae043c0c244bd8cf612421d6c11503090de60eb814a855b0724190813882f304240e781a1030905ce1158305062d01c61cc85351a01018606d803b08b2025a02fc28503f6418200ac01500e2017c73f806118b22fe470e816102ce056c75e8d591d9a36940838173085e3b2a0b9c107219e16fc76740bb8d321c2a030c0611c3a03cc8488d5900ee058c2148ecc80c302ac765806101b6396a055c0f3183101866fc8ecb01e601fc02d91351efa33e41c28017005a011c25e80771d863b1c16481c508b2025439a8817092a45fc24d8ecf1da607546b3405f80e20054055817301a602ec03080dd01c2017c06a81791c66338471182c303fa0ab46ed8d211a96059471a8379070238aa1bcc10306ae215c13881870f2e429c3c18e15042e0a0c0508019085d05e670183871c020e1c1bc8e771a1102ee0b98015189a02ec6168ddb01ae44bc66940bb989a05cc0558071002a05e405d80d3212230cc06b82ad180d02ee0fe80bb09b61c6c21883ac8e37034c03980411909136e89791710702348a0bccc4d02e6005468e8179225e039464144b9886201da1a4c51d028105e6619912f1a3905ce038817309b605e46ed816102ce056c7008d3d1c1a361408383491c1610be2958425029e3a9c775434982c234f40ad8d8502ce383408390cf0b7e383a0bcc4db02e602ac038801509720d240bc842f0e36041c86681dd029a14ac6aa471b858607f404090590e36056c6e38dc904b634444358609190d1c6e82c82c303fa020471b8e3904b61a6c71d84a10c1221aa217cd630e350cae0f085b882f3005403880ab02e6136c1a484b90586016c04090cb02f21d9c06681e3020e30940b3842f1e3e3bdc790832b0e92402439e8fb1063e0cd6295814e86571284792852b084a053c2028eeb066a0cac3088e46885f0d2425c876703c6041c6128167219607f402d8cf10f8a0c7c0a7852b0d3610ba3b3c76b020e052c0a6831f184a059c3e28766984b432c0fe805b1c5638dc67884a11ae91dae86581fd00b61dac6788c2502b634520bcc4db2196005403880ab02e60d2425c8d7303be1dac61281fd05860d5c1388799205207ac0bc4d778bca469a6b9cd7319d3041c6744d758d3638ea6b9d0cb0ed630940b3815b1b8a129c8ad4c2583fa0b0c1ab8f8b1b1d0d261a484b9184a35cc8668f0d1c4616fc7844d739c5a056c6e185bf1b8d30961a484b9184a358e08390cd219e355671181671e1530961a4871b9c5a056c1c08dae869312e4865871b0692041c0ef8c2503fa016c67887c51aea0c7c0b3814f0a563cd424c8f36869312e438d80cd058607f43b581e306ae09c43cb907120ea0d240b3815b1b8a14946b190511aaa181c01a8407073236f26b1c25b1b913556161905100d234b63038409080931ae013810b021a101c3e4c6110c2a1b021a4c1fd05860d5c13887990f920d246c7471b8e36041c0a5814d063e14d43e28c259e3a38ac2df8f208e37432c16181fd00b61dac1ab8cf10e363e2c612471b8ed6432c38d476b9c56056c6db471b858607f402d835719e209c424a87990f923ecc1908d8f02ce456c6e244b99aaa31ac1c082c303fa016c696835704e21e5c838876b0196358c0818161006212e442b8e3919c2061c12d871b00d1358e0fe82c31a5a0d5c138879720ea432c02d8cf1092a34846a58d7702ce096c6b990510a561094874476ba19634b4678849506ae03ec6908d6302c2059425c8e3519c21dac0428e3701a2128416a8e3a9ac7432c6968cf1092a34846a581671ae614ac2128e848ed7433c07f876a98d7016c0fe82c31aaa0e0469090cb1a5a33c46b181df18d605846bace33093238da6b1c4951ac6058425c8e3319c2126c04280ed1c76359e16a80d09ac712546908d4b1ae231ac0b3849b1ae635e486782d5003e446c8b94d559ac605847114c6b98d635c2696cd6702c238aa690cd211b1e05846964d2182ae056c6a544db802a416c00a80ab09b60de268acdc71a231284643c69b1b95136e16181fd070a136a63ac5e70d81136e1c3906b1ded0de61c283871dee07f426d81fd05860d5c13887990f9207141bc914b1ac607448204c6b893235d2612cdc30932371a0b9c0ab03fa00546268173185a30cc05d8c6b185a31d468882c3037607f402d835719e23ff41388c250f2e41d46438d14991716a43854c8783fa0b0c0838c8b092a03ec04280d103be321c250905c9917032c16a814b19160c7c342823e9a2331ac6418d1118eb0e0463a4d15980e062c69091889a23) (q (ReplayFast.packedGroup 6 0x251444885af03d63f7c0cd8771102111ee3548cd3054a11ec2d389290cc6197c4a7895b0bae0f4c2fe447b854a340441d894f0cc611ec49483cd0a311aa66808ce110ca334c3d2808301021aa44728dc89a03121c2cc88ae91cb338403e80810d8a253c2eb85ff0426089414c88e499c3121c70c4cd3890e22bc32d86711a2a253c49486c519a6167c4ad88650cde0da44724913875613e241dc2a50ce20f4c28887eb8d7617f23f2c6df1fd5161e2708fe4890f16942438d110e15121e2d2870b0cb619d43388ce111ca253c41b89130d8a212a23dc08300fa1c2c32d86750ce2338433988e5129e20ec41c89290eee1fa42438d6308d111d6334870a87d70e8420042a592420a946dd85a112710a96152879f11c90a961f582a508f624e2152c913054a046449087e508ea161a3cfc6750e1511ee270851087d70fac3cf8939054a143c23d88e50cf61c2a3cfc3eb08f6239433d8e65124111ee49082a507d611ec49c87e512261e7a3f2cdbb08c91e7e49083ab054a04642c3c6c70b2a153c2abcdc709fd11ee28783d90aae253c332847b0cca01f40408d0888f71e7c4188dc487d70a9449483eb08f6167c2c347e18ce21a9a23dc2a512520fac23d850f0756020c03e84690fc21fac41887770fca0f2c4a78cd312b6121c472866f0e15121e08c807f00fa121a3f2c2a507d6143c0288d5507c9121e243855786d2161a243c19d0b0d11ee28784658cb61c2a1f5c929054a0eac08c8921010601f449c859b1c761f943b0855709fd0a964658465054a39ac338867b07c30f8400e83ea854b248446589391b760a9423ac3b31aaa253a152c921119624e4232854f1b7601f40408d191d920a9438544659242232c49c854f0b2a36ec041807d0102239473f894f0766199423a8f271a323b24385808300fa11ec323892912b612fc2328e0f19a511d673f8921119624e42a7808300fa3404735805307d611d42438d1e9a0339fc4a78921119624e4472854f1a02020c03e8ceb1cea013423b83ea9cff19c4735c921119624e4732cdbb0e15396e1cd83e29c731af43014dc78ffe21926e2cd150e15155e2ab88909b77164c041807d0a9e169445785a3125212fc1d784650fca1d8427f8d3d82362242465c5a109c2144a0cbcd3d10a6425c0cb88cb129d35d632e8cd29a7b065c4a78d3d0cc624a42d1883319c21c2a69ec83319c21c2c3f186c30b2634f441e4d738ff220742f686af09f13556338870a88cf138428b4457844a0c6a0cbcd5510a620cc3f181971c7224e43388dbb075635cc49484570cbe371a22bc3ab0b2a19c4041807d08ce17f42e584569ae736ec1d58d5510a6065c3f18e3912721654338855110b620542d18d751226239470c809f1ae5244e1b289129aeb36ec1d58d5510a6065c3f18e391272165433886c3107a35d447286611b8d35d66aa885300fe065c3f18e391272168c2ca867110b620543fc87bd0ee2020472d88af013e37146ba4e5b8b2a38b603f807d1c06066a6ddc0831aaa214c03f81970fc638e449c85950ce215444288f4910661fe43de808109f2135c35786b11cb624a4716895b0c861c0c6dd4e2d8b461b2c2eb84450b1238b43284e5b832e355442987e31c7224e42ca8671010601f4234865f0cce256c47285d71c8f08942ff4e39810601f471c84e10b42145c1d583d307b224844948e3b897e119271cc5930b2e24a427083d90a2d35566aa89210d96156c3784e378dce0d126aac6cb1aaa065c36586f10aa2152449c89451c6b0f4c719c4df0a2938b633e85ad0e1d38ae42588370c85388e26f8512919718ac4654197832e388c2ca89389c4704ac4578599032d38664578e0586ce244a6dbc5ad0b15367e2eb8650832f367c49c85510232363c08c81971b3e24e42a88e05010601f404085c30b5a36dc42987bd0fc61fe441984fb0d5e1ac470c870308ce190c494895b1c3b168c22285889c3301fc0408dba9b6f367c6db89389c2b1dd44324e0f90621f82702c4d709ce13ec4a287f90b5e20442e14d9f9b3e04ac4578e0383d622426cfc1970d9622442af85c91f561bc20cbc1970abe2242220c3d31f51065e6cf89390d961104376885310b620540cb8df10b0d065e6cf89390ee2046403f807d0b7e065c2c3c12b115d11066cf893900fa381470185ad0b5e16fc4a284410b4213842c585890a1a161c0bc8ce28b0f042402881a508ee028c05f8184888312dc03d807f010616842c385030b1616240848565124212fc3148929129e19cc24984410bfa0124706c5db0055380e25b86cb1c061bc22c3cf271c12161c2884e059b3e24e41d58e051c1713842d085109c0b10344908d9f127212dc3658565112225142d78f471c07214c42888331e921c3c33e8ce10d3d37c67ef88909bd31ffc6edc85b0de1372e3b084fa9b3f046448985510d96367c25b807f010602043de87f9106613ec27f86af0d620eac22b836112521c0c7d78dc98c86256a22bc3ab0106020422b83b50c86253c3388dc7a1da256a6e2c6b11b770d844894db78aa236be36586f09b4b0eec3e987ee9b3f214c3784d8f9022204c3fc8d8790aa13ec35686f09b0b176c2ec802a9af320c44264d758aa213ec27c8119075635ce0db849303ca12dc2e44d6789c216226b1c3b512710bee17982fa9ab321547a14d558a7a1bc26a5c12b0635) (ReplayFast.packedGroup 6 0x21c7278e7d1bee33d414782551d6222741c3818b1c3521fe1ac87091eee0d4c45a80210506022c0428017011209ac43f8381125a322432a822b0d1632dc1ab8cd112a2232430e88cc92a31894315895099a3344c1458e6c996f0a0c01080170456031c1238085010e32dc45e88fb0c5608546f54cb7996e0a2c6bf8de6996f32dc665832119a121fe7bb8353116a231406380c510fe3782496c59306ca1b0c47f86d10b42168c7d4892d19b7199c629ccf10fa10d667bb8353116a0d64462887e987f094c1288c52928f0a2c1428cfe90ff031405e81f486b33ddc1a988b5118a0d943618c3f06b2251c1898d4510fe22847b1830110a61ef41b8835a918735a467388a0912702140448215113a221446181eb0122336a1acc28304d60d5c1ac8893128d34de06480c50116021c7e485b90b19251e04580870b1e355c35f8da70635224e0458017011200841158c89112623fc2af8fc91a9204d44a34c3f9a6e09ac1418085002e0084043870b0ce619a4338892d1162233c1158c3f12a534de0638021048e022c0428089010e33346c08ded1bf234dc6f1828f1be60e0476d870b1bee19cc6fd832108a223ca69bc089010e37541898d451a6e055443f4e138b9e17ba6f0c37f071d351604490371bc2062c0c68d449bc340dc04280891942062466d4ce7810a0224673818b1c2530fe04882151991231605e801700de031c1b280c9018a02140438de1111a16ac04d81b520b60e1c1c1811902561c2c32d86771b0e031c0108247118a23d449b8215187d361e2ca8d869bc30d9436186670b2e37842d489250aa239163e88de590aa36ba6f0c5970cce0d940428087036a04640958d959b0e24926accd590fa1361e361855110ca1f443ff8d86924b1b0c44788f5213e3d8a446c3650d860214043888d11e63d8c42a89270fa2164c2ca81b502562492493c08b011219843328926987f02246f28d6906ae391461f82571cb135a67278d95064238fa6abc08b010e168482e4c17982e057c1908d56982f305c0af8d68998b1b6c7e0490389b2151427d48b59eee031c06280bd002e008466288b5120616844a08da7113201bc0fa824711a2046c0f58d431826096c6a749039eee331445a89030116021c7e4858d0b1e25342d684d709c2250444c859d0db604d42a2811b0a423ee427d4da7803e005c0974cc59bc21694481905911d6021404381b502563f2444c89410aa60214044894d0ae204d46628d990516369a6f2c0850112021c6648de30512379282ec4e10b1d416e0428087062606d282cc0850112021c15782b5070e1c240d94de1810a021c18985a5036935fe6f083211afd413e0178064a09b19d415947c1906e1f02820c84b104217b281bc0850112021c6668dd5032234da80ec22505693f961b888a09af335e431f4f6f90e21c42107c365041d249e4968c89124d34ee35e831a99bf337c69d4d498da23f9266fcf6f1a92063466f501b8f7a1ed2390c72110ed34ee69d8dd89ffb02140438dd7199e064469c4fe5864a1bc442ec72510b93ebe04580890cc219947d788fe9fa316b41b88f5e9f93022c04391549f6700bc03390bd107d3ebe64488fa9f53154449e4f8b8aa223d237dc6df0df53dde00f80c50295372e6e587d09b8f371c27c4d218d86348269dcd3b032233427b7c1890316329a671c18d19c53d1e16b820704913ce686b8f35a02604e2282cf2703fe428c372822b0ce217542fe838506061c2c3608317068a14140d48f789e4f0b447f34f25809a0292791caaf15420ec454b420f8cc209ac42687bb06b50836106820f0d813c8604082bb0e913c760828d089e1b112c2d184869e17020c24e88169e13098c74b4ed385920734825421784a607e410b4ed182be04fa767c0ed053e0292766c1d903093b2e36987109d9303dc763c1d301a13b0e07b8ea783aa0342752c4b308093a861678ea09d470a0c8834ea1853a3a6e10082789cff1b8c2ef861a9ceb3d5c3774e6b89be3f22732c5cf0be538ee228844f195138b6657815f192d386607c80eb1959381631d805e9c0710642078dc09be3185c1274dc9a1ea13126e2c81510c936ee07084971a11358e01e906e9a7b022416c80d09a3f0b74123474f882613d43a780669a2b04040828c988e9f1d3c08f4d11890619d40524d0980b240da680c053005533e62ef8ce18dca1b02669c2bb03f60a14136495d819e030c124801b00e5256e295894f83ae043c0a949458a4a12c420243eb89560faa49cc6ab0e1d0aae155892981da0292490c38d03521c2a472c3711e863d2c38948af85a60dfa448cf490e1d20e638285af0d5220e441dc36b19f120e6382853f1fa1209e2e685ee8f4b136429f84fa8ee7209c40d46a989b21aa23afc81510f11aa629f908b09f61d8443b448789ce162a23dc1090309065e24388af1c0a065a152c2f90721065e0cb82a51071065e6708197054b34043ba875e832f340423d89390d8e065c6708864832f11ec49c87030d521dcc3bb8819054a121c457819712ba45ec4a285af0a7e37c23b9cd010ebf121c71688ae8d531c0c6808487115e01fc03e86a91a7a0672354c487115e380c3bb88190ee61d843af853d1a02121c457819712ba17142e485af128a15a44488921023613fc207816c88f7340424388af032e257403f807d0d521c0c23d853d0ace))))) (q (q (q (ReplayFast.packedGroup 6 0x49c18d48ed8cf6027c15948e1878a0f5c01548d980324502452c04d0151227604580891e05224e33f860c911f2314047428d9ce601a2047c359011e223c48e86c311da236444988bf113a2384429883d06d22294146862b122223be33888eb8b4a1c2a146c08501123afc1468d0c91c316546ab890a91ab1b0c2ad859918a523463fb88030a41229e04580890d6a1c62444c59d0236240a047cd57011e223c453888906b2022c042867311a2168c24748d1928223ac0458089099a234464488b112c523464688923128223ac0118017004225641f3822b07662352458c5950d8e0dba453c08f111e23ac44488a711de258c13585c7126225042ca86c706ca0c041ac88e1116223cc1718f5491e71a84338838b12b20dac1da85cf06b617cc40f87be91630d6406380c50d3622c2477c9311282031c062808b010a008c00b8089191219a44ac83e906fe19541da83710d363b0468782891dc123860478931128223ac44480c7018a022c0428023002e02244708963191219a44ac83e906fe19541da83710d36251c76048e1811e24c44a088eb06b202140118017011209ac47086710d3a25641f483b51d660a3c67b48e184262384473c5ff0d7a0c52453c359011e223c47585c712820d940458089114e23444708c890ce2258c353826b05c6239c75f829704aa39ea473c5950d8e3d4a470c8d1126225044758023002e00844ac83e904560ed446ac2151cc522d610a85f491431b7c37c488f86b2223c45048b186fe0e2a456c8ad1986113c65f48ad88a211546df48a98dba1be2453c0c70042091a450c6f90192031404580870d6e16e42c8488986b2022c04388d506ca3ebc6ab88f50d8e165443287ff111e23dc44487a50b5a04642c8889f8d7e0c5a447c359018e031405e8fc90b4a0dfc446c1f5071922267d783650b2a1b1c43287ff010a021c29f84d908ca079427d8119035e22840c48ffc88cb37142e2436f86020dc4107409b8d5e0c7408c84fc811f11940478d5706de1b0c04580871112026c2c98595111e3d8c7e4858d0b1e214449985ad09ae200c7da409b86ca026c44f85511119227e0458089124a1984332893d191224da446c1e506ca1b0c0458085113e20542e484b71e86214c41e865b0cce249c2d5848e81370d9406480c7018a021404381af0136046444686671b2922261ac836f115216542a8889f102a222445381e506020d94361808b01120e341b5820f1162322445686651ab1229e2a885950116021c2e285ad0b19222645485950aa21b441b286c30b46336c45345c78cce249a1b7c3650d863ebc45088c91f1623d42ca8865102a0214043836f03ca239a1b7c595122d023e444808f1aae23d2047c8890b3211941b286c306b23ddc0478665107a214c6ab8f430a9224cc045808709ce3f442c8408f8da216641b286c30116021403d8089010e2384432883d102a214c7b186f10a92023c4778c891169023e180859904d6083c6fa8da319e63af41b7836d011e062c78e8497093a171a477cd571f51238604580850112196c3338661124e22d4644893d0b4e0f6424848b59aae24da444c59908ca0d943618359011602242a888b511121b44378885310a220f47a4865b0cc219944a9865511f619f438848899f5e361c08d8888919f1a2c35048b58116022464485510b320d9436188b5119e3d0c429883d0cb61984496870a919f022c0448c8906ca1b0c7d788ff0e0e09ac3d38ebf0c5e189447788fd0ce217542ff85fd04260f3c14c809111e5233641e88bd90a61bca45ac5990aa20d9436188b5107a214c7a188bc916b022c0448c890cc2233a44fc3650d86216c4328f431f5d221e6a38d39031632921acc353116a0d6446688c508cb235448a889f110e0d9c2cc84651219221e36888871aae2382471c08b0112238a443c89f180215644434c018b2637a4443808b010e046c27d84d70b2207ac2d68d8f0b89245646a86d1119223842ca85510de2216c40a891503ca245e2e285ad0b4a022c043858c922b021404388e78b4a06ca471c6630cbe238c64488e6921b1b0c41e88531ec6221a482c085011219e480e48cd86b22364462c08501120be482648c38e120aca1acc353116a0d6447688bf118622744648853118a242a464c085010e16a409581b4918b1fe42ca8085010e16940da8fc902321e9448648c3912622fc36188a506d2166484f889d8da23d0c7a286ef0a922414312890d07ea2452449c08b0112198433289171912244243fcd41031632721acc353116a3ddc462835910fe224c44e808b0112322406280bd11860c4c0fa8d45114222c47f283010b261b0c10748c39192031c0108247011238fc4618e4d04b23952461c0870112378c0638021048e0e041c388c29193031c0108247011223244668c01188e09847404c01810a02241298c3f184230041c0838718ae30bc190818b1141233605e90ee919302240438ded04aa37f244eccb71139224e43f83591eee0d4c45a88c5119a224c1418021002e08ac4648215115a32de06280bd0b42369c0fa8d449193022472a48938506008400b822b018e091c1b280c5017a022445e88c90602199465b835b06d635a42d181f5112532de2c986c32091254636183711e9d23361418021002e08ac0638247018a0dfc46688fb0c560dc445e48fb86e223ea466c0850112) (ReplayFast.packedGroup 6 0x3d5c37651cb8c5629f2722c6c31c89472637186c0a38f19743308a12a38b16642cb8a4aa387165c2cc8a449ffb1b947fe51c18b421384029804f0a2d46fe338869ea23b19d488e4e758cba39d448a5007a342401c8dc51bd8cca20f28d4c70f2352170a8ddc663076a371a8dcc67f0da61c3a8dbc3b51ae546d610a8f58a2e302440cf50c5a18a45c28d9c4af0d3d421e2d7870e9c1b1734366908691ab198446a43dd8c0a17fc1ee8e0ca36319f48d150c5a18a1a9a868d0d10d4d46be37283469b8f1b1c6e351ad90021d8c0b651ab899a1a7a8d4c4b7234f19f434f51778d9a45da8d2c04b0151468e17186a4985f0e9c61751998cba46628d0c5d10cfe18f28cfc81f1bb9466e8cd86650cc62bf28cdcb130cce2f1a8ccc6610cbe2be28c7c70701221ddc0cf51899ea60a623f4c09110ca1fa42344a438b2a16642cb8a42a30b012c0514a5394a6167c5dd51838cbe19745e4518181de028a8bfcf570de545662519158a2fb128c22551778c3a1bba8bac5af08c945ce1d084ab089545c62578694a2df3e342f74abd8c5e188c55e475f8ebe170a8b6c55b0abe271a865c6cf219545ae07a8072a2cf133c068516589d200aa8b1c6ab0dd945861d4839b0bf944d689a8876a2bf0f3c47e50ef902a1722779c8530ddd385670a819e9ddf154c8774ee59dde3bcc3868ee4a2bb15242ad8b98a2b713ac3605159895e1a8a8a6c55109fd452e17b82b69f573eac37951418e4e1bc289bc5af0b8944d642a9096a25f073c068511d85f21a8a88dc83d10a6425a882c5cf2209441e2a78551175544163658f58a203214c3764e2b8d8a38aa87fc20705ae0a0287ac54f0aa214fc5d250ef8a9e14fc4e250e98a92275a869c36b071d38ae32e85cf1c55432e2a48c5291eb167c47a48e58dae2392728c1c51ca1048601e81209f8312bc7e049278c3a249a6edc0e31bb5336e1ca8cda98af01f462b50c981ce0bb2769c05b1da51e36164878c98d712cc6354f9d84b23e72431c0df10c5377632e8ddc9bff02146ff40978072025a860c1c702f523fe2d188fe8693072c1a44d1181de344210bc033042d3ca606d8f289d930b4c76450bf83aa16e23e2c0370f8942ee33991048e3b036c38e50b381c64662856c49f087d213e017884ea0df08248374fc9892e3f22758c0371d6142a60e8814c9be30b7c6f847a58b2a1e921bcc10f06f135460778d508ba703ac2e9483f81aa20fa7b1c6c31ec5367e3358d9e91c7199c4714c41809231023d1c2d70f45427e25a82db01a1425625885251865423e29f84f8a0f7159428850798c4208543328826a0e70b44126412189ea0482837c329049541b60ff824aa0d742f403450618bae19ac2ff505d82b637e282dc0ef014d30860fe8c209ccb3c3c78b863b1d7d37761da8e6499c725c44b6855512f5335666a8ce31bb9416637386e5080541461da83b3152937fe0748dfea09b1d6c09f473d81d21cf281bca0d14260ed4507501d840208aa7ffc4e10b153ff636090311fcb178401548918d9622427e8c3991dd53f261ca844f08713f063268f0c9eb7081c7ad403f807e10342f583ba9f73043c8024faf8cda178c22186509f531e043c34f8b809a02827bbc01d07fd3d3e33185ec924f1b342e689270ddd3d163318f589bb706446ed4f1d8b4e145a781c1a301453b863878f4b0de137166e285c89d8306f40718d0899ab06440c48cd49d7b11b4759c8cb07c5376e1478092900f07246fc451f8d9e147c4038dda9d63064406b80948f1300dc06b87889cfb17f435d85169ce70c844204097851e025a736c67111f9398e36786f09cb706a40fa4e5981be095c15e88171a121ca400180649caf07f44354e4f85864142726c727212d320e83a82389813320c22a8c0891231bb444888509c7f173c32e85ee9c3717542ff4c6598ca3142433c07f10cd37ee2e685ec9bf30b248874df78b4e388a6f9c02f20591e260c887889bdb1d5409c4deb8d961c3a6f3c4450ca130ae2d490ea9823070c78e4bff8b421c2a5fecbfd18262fec0c58c1097fb2ff45ff818d18552ff60c8818917f91e2604a8789023d378e33986690895375633885fc9b7f00d40338da78776368e3e9872a916b199445a4d9589b213e2631c25104a6318a6c7d0df05d1361e3e983b89b0331bc0ae8c229aff05546114d479a8e056c0b08d2a9a8f351c0ab8d8a9ad308fc3ad81409ab319cc26a4c6584a23192407c80f1f69351623e870a9a73095c1298e56901f200c4074d138036091a687c2bd10d5084635d86bf042133fe0fc82cb047133de8c787f092a701044a94cf5808e3ffa678c01d004600a4673cf410a29336e24b844f19a310e41dc8cc38faa1f7265fc4b3080132de06180c10d29315e16080d92095311e7f18246987f070c0828140985f0ea43604c21858608fa600c1130a62054a4c9c1a508f525a60e4814092a703a4039494784da1e743e68688927b053400f80d0926f092401080d0925b264c0488968924f214c40e85ec924b137c491c6e70d8124463318910923b45b42194917808601d248ac5cf0bd924461d886290bd917ce0e98d3c89e71abc27985f28d53165435448f586d223d2486c709121706cc0d88049014923fe222849091fb17542fe48fb88c6208e3f4882291ef17fc2fe80531cb523d6333809110961f9c23548f3860e)) (q (ReplayFast.packedGroup 6 0x4abc29d52f9a4fe4a3297bc6930d4903a607480a4a5eb17641e585fca4cb169493251fda3fa181295ad0210e5549563659254a4cb49942c7871b03b603428ffc59523fd3bbe95a8eeea43f0f7c90f50cb8b2e432a10fc5db043e17fa979d0ff0c364bc6345869305014bbe0e981ae93af1b9c4eb52ed9cf2324c1298eaaa5d70ad415b82f305014ba61078be89ca708a494a4d7f836e06cc0918e5299f30c0c67c4d479a8e30c46bf8c14a5cf0f2c8adc4e30a2d3cde333866116e13cbe34586529d6f1b8c8ad4e53810e00aa6c8c5950b2e2eea681cf2f1e3533ee0458d9099d733ac75b8d0305163972675cceb050a0a3c67d4ceb99d60a247294f1f9e3e3cda491d27f124545568aa858d1e77129c2dc4f1f9e761c3478f52e58b2a1722799c5ad090d3cbe797870d1e654b8e92d87649247139c49152e1a4b60ffa96fc2cf05aa194a96ec5d70ce2386c34592db9d42194a96cc2cf04f14b5e135835aa5ab19c496852d3808e01d290ec0bf24394b469408cb70d414b3e0eb814c919f19c446752cd80a617f2965c6710bfd3ca601d8f28a593080413f52c785ea09f26c8c39b005534be6c88d4d1836056c69752c5820204ea961c2f9056d4b06170837ea57f19c46454e098aa226d26c8cc35184e05846c84c3582aa055c61a476d9c5e3a7c63f8ee71ade1db470452bd85f20ac41c792bb85b20a0295cc63b04d94ade1a3834303ba053295ac55b2535486e953928d24353b766378edd04ae3a4a92ac6d524a94ace16e8248a2bb45742c752b185c21a52957c4b108014ab665b86a4a557077c08b48cd8d862332876c67121d94aa62eb86711b3e195c100928a8e2f0c0c38b52a78606248a952c36521051c5e38b8340a547381c65f86a4a53f16942778181253e4a86906858ea53f1694932858b089606047c8529d82fe162a94dcb290aa22cca940c6a725021a8294acf65250a4a5294cc6e524fe1b0294bc671044a386a94ac123062d47ee2a891faa52716bc5c152918cce0a6a69cc3992509317e62f8c3d1a72390a947c34702261b02946c6e722b54a2e32b868f04f14a262ff86bd0bb2176c18d9287824600aa942c305060e00aa90fc3cb243d49fe184927ea1b3013486c5283819a1002938c4e724c9317e9388c5ea50312a426a527f861600aa93ec4a709a949ee34a86a4a4f30b7c12449c38aa2157c4e14f4d8d963d32770c6cb1dc1396602d8e58a4ef1ab427c521f825649ca8fec3e30bb217fa8fad1fd243e47d293ac1810b1d49ce479831b060a00aa938c25d04a2312a937c12b06393b7e6388edf04ae3a5a0bec17d035d49b62d48f4100560494289526b8b5a37aa8fbc225056d3bbe8fb8b488a8f3bbc2a34c5f9d0634e462f52698f6e21da933c10b021a1b02925c6cb2495498e9318e8304b6317a25ec5ab097949962d285889c8f175c3378e46a26b12fc89a526384b2098c6255135875e153c7954deba26a37aa92ed25d0a8615644f252618aa22e7c2b089dca4bf497c2a185591335497e580854d133149765ea854d13b911c6238870aa4b71b8c30d525996122c3c2a289a08c8709a432152578d6e144292ac6d317cd190e21a8642a4a70e64201463d8b9e18f2928c6e50c350ece1da83b2a49f20842fa4fa59f4a39c2926c6d521261c3a925c6d50dae2d42924c3530719491e3ed87ee87670ecc5cb5245876218b445a52438a92157c4f052418a922f42865c6c3219548fe7db8390a47b1b8c3608fe58bbe3f928a4c673079a452291dc6d1236948e626f8e230a2e159491bc05307ca48d6014822aa127424c29051b58b9e19748da523381ca1d02918c7f9235145063659140a2ff45fc2f74de5a116379443b4f578cba3d5a917c5651c4548b6029914ea36b18ac8da522b8cca197458d4e13842a384c379519f8d8a467a7abc6ed1c273d5c709522982aa1482424c5cd109124e649c863ea44f173c31f522585321e9c41251678ec62062306c2330c19131e2639166a33f467c3e8519ba0620f928ccd19923352e6674e840691a30eac6ea46db8db604d4481853f09b223422a3c5471732152c4e15223818616e27a6cf4d0de148863ff885b1b5d487e2ae8ba0a43b033426a521b89d23d92407c80f0b8548660aa85c4a353204443a91a893af13a436045478a8e15744eb5217825208a418d52158df21bfc36f856ea3531b542d791a8a42723842fe521187ae1802907c6b70b1d444e41e9112a41b12b4225520b90a21bba8f8c20123e148262ea8600a40f19c470d52058ce218127d6c4bf1f5a1bc2901d2030cce197c58352039772198457a5201836206d407580a499c3175467051ff8b2e2e428fdd1fb0c46189454b51fd8aa647d28fdcb9d0c5e2ac28fcc6d10d9a2d128fbc54f166547d64e5854f13bd457625685b8a1eb43d48ae91f4a29b16548a651f597ae151c5d04c538d86314a875c5a90ce217f435d90eaa3e726842a58b0e938b157c2a4855b138936ee0418dbaa3e30b3c13d51ef8736112a8f6d1ed0cbe198457f51ed9636199c5e751eb83e60e3a8f4c61b23cf12cc1ff515f8cee457a448c5af0a9222428f2c3a90bf9478e2d78fdea3c316642cb8a48a3bf07ac23251dd8a7a14520ccc1eb0331476e33e86a0a3b329743328a16a3af0b4435051d58dca178436051d3897e170a8e8d0990de1473e1d58516a39b) (q (ReplayFast.packedGroup 6 0x4fe631d87109cb7137c8e449338aa215244994d7f89b2150c27d4d3f9cb635fc9a4888e99ab335469f53f787a641ea9fac55f1c89396e44793430042231400b822b111e4d246aa80c5017a396a6bfcd57010a008c00f8017004204bc2d28d7ea35719cc8d553f386a622a26e8c67b1ec1350633486949a67055c6b0487f90fe34ca66bccd71ba206346a04e4184b6098c1308e40a7e3063466c53ef993a17ac65453ed8116022438c53eb869a223a9f4c4e70b210f7633b83dca7cf1ae418a53e58cbe167c41e53e3a6f616228e6d1cd12293226044808b19114f861b4859910794f7e1da8914a7bb3e841c851938202072c09d4d5d81be095c6ae9192847707e4129823aa7b719fc4f753d98b2e2732423c8470bd94f5e39b8eb0a7ab1ca403253d388fe30b29e8c0e12615441e8838b9aa79f157c4ed53cd89a61a9a980c69326014f2e34986a09ff3039c7fc53c98dae0dc41b38f6ea78f169c878460d8db218329e2ce971b660c8477f53c3842a38fa9e0c5250ec94efe16e8c46a77b0d0c1a381dd251e24940a64d739ae644028c6c01b23194eee02480a8a7730b741968c46a76f0c1418a53b58cf217fa9d9c0f103e94ec62078ee6a643169c1ec8510a5f34be401552fd896a4bf2744c3710da21894725885d212d392e119932098cb392c6328c449c97392c12b82531cbd392e725825d1d114ebe06f826326e54ea69c2825d1b1d424e36a90930e254d3e26c86d5211616bc29f9092998716a49a743bb872a10ec66183ba81d301040744f2f86e20c041ad4dd78bba3cba66ed3a91bae33729d6c6770c094eae2d48516a0f7137c83d476b8d161daa9d4c19119b9332e0c8818919954e9e5f389ed0a8a2f729d2c2c9047937f6040807f1bf9369e01a839508aa369c9d1c0d500d14e8616d8280a73f1294202539d87623d3a6a6c6c70b3a20f269acd35193d350e00e80729a7f32bc69f818b1a9934d669a818b1a85337666e8189199d375e0c68dd69bbf06440c68ddea7370c4c1c8538580664e129ccc26300d936066c0816702b636c29cbc25726114e56126824906663f8a9c9c02307c94e460178092a71f041409d538d820a05da9c5c20d04f14e2614482bb05cd4e1e10687ca9b0706fc6c1538584ba01929c1c1871d994e0620f8fd0a6ff00bc03351ef894647ba9bec09113414dd600c937486bb0c041ae537b83b606129bcc1df02a14326040807f19993fe61608ff921914dde4ea8bc3026a2cfa9bac02707c94dce15d82ec8e7f1f5c39f44b981ea12e29b8c6790bf94dbe10382d7048d06c60e881b0a59f043c967536d97b215445f5536b89560e842035369a27a4d9e181834d009e0c5a417c60919fe1e3c4178632a6cb0e6c90653638942126c2e1532d8cd64cb29b0c675056131362228c4ca6bf041c0a7535d83ba054294ac0df1b1e01a2910c497098937962a48de4a34f167408d84fe86a3237c53591a706a24d7457f862b0c5e2be457392071cda08a41d583c507a64a1494a8af5141a167418b8119132e156491084fea6bb0d4445491a686a3469c53583510dba1b8c57f935f15ed0d468d38a6b06a22b341a98aff0c5618bc57c8ae70baa481c73683d3061a0eac57a89970ab216547b188530ff213e426b86c0a34f29ac1a88acd15f61894313862115fe2b9c57c835322f62bdc33886f90dfe1ad429e856b1baa2bd44cb85af0856136409a91a724990d461a88fdb15fd0d4653586250c562bec57c92070dca29ac9ae8af706a22bfc9afc62b0c5e2be45738e6d07560f4c57a859526314d76535830311be3f6c57f862b15f2175490d535b82563f5a387c6cd0cfe1c3a1d4c6bb0b16163c1d4920ca35b46b427f53598d7e1ae429d53578256232a9aac55f0aa226629a9cb090aa6268292cd25f24b14d462ee861aa69f3d042885159a2b21a34328534d8cfa44729a5c2d906fd4d261a68fd6a68f0d9c41e53458d860d9c2cf911aa6870d34137534181ce12647fd533f80a633ea99ec1eb06ce371298cc543263236ba390c6d70e423f3299dcbed0cc62f3a81dc1cf010e03e481d5339839e061299bc0e7098943f602b90fca56b00c4081818901ba05dc95a8066807f113c01f506fa0de101c5cc80290666092a99ac1cb0a3a4b12895c0f503c244aa999c08905ae0342998c41f00e11c5620984550e291d3e018874ea65f070c09d532d8bae194a7ffc5a11ffd3bee74983211df54cae06f8068a6531cbc03353278daa1c8484553258b2e20f226ec10109ba1482991c64d08954c861808322a63f0f4c6ea4f8d9f1a3d3a8e8c5950aa2474298ec15702aa30da0b5c0e101ca05aa98dc67505f21a8298cc853262f1fe46ca53158ce24c4e1e988fca6230834140530f8c2e49e26edc0371bb5432616090c8a61b05549864f2f8cd23cba25ec09f097918f632e863ca44f197491351498b4e452248ac65d122937fe0f08dfe812f036404b48ff8cda23fa3e2c0d70f89087e33c821ea067041c854454182b2150260bc059206512360ab8c1689171234384848aa61b06f4962530b881e00d403353098f161cbc03280050471304603f8c10a37b1b148de530780a23e9c0975305808601ca981c05107c54c0607c907ea5ff084c2fa52fd85aa3b0a868d0d10d3d35966b28c6f02ae36c2393c7270de5452e04c914a892302140458490a5f7) (ReplayFast.packedGroup 6 0x7540e78c97196232641908d1506921d74804926103f208dc12a8cb2869330fc1a4851b195e10a47ca948b803a479a8a1cd3f0c12450c65a5261a2663272073c2d7194202041688ca305be32d402c82b901ce126c3a590c70f9a4084344863b0e1a32ac6588585193234541ab817a8d0332d41fa870d196214943404df7839201641908d692096419483a800f047d35a6005800d1ad11a064658caf0f360cf22a7ccb50942127c6588cab0a4a32bc6eb852507ea45cc6fb879b0d0249845d8854f17bd52260de81bf192e0cec65350f3857643ca3c2c78500d1082606980f317f603dc64d9489193e03041048248841716e4658420981a603cc5fd80fb195a03dc64d9489193e082410580290186101c9aa945aa913056c0de82531bf2521e6528381194d52160ad94838296325aa40c2bb050a4ea2a3fc2e3096e0794a3a80fca8fb14d4658547b8812034c6568e1901ea109464d8bfb195e32cc0b39398a8f3126c656458383c24d2a19bc58303c20b6419b837ea8ef0e0465243379e8e1b9419b86130d8151d60788c9b01ea32b4a39c42928b544ae89584b103c234f406982d900b2020c24b874b0fbe170465790950a4a32a471d83ff072a10ec014863705011e2e28d80f5084e12943c5947313871824659478b8f0e1e2c3c08f93027e04ec19080031a2a329c043913b03b234f464e80d119420b4c4e18ca2a8e733fc89d8c9ca7ff003c11c4251884e03d40398045193a09449ff8ca2a8e303cc068546f830e0612a36c1bf057e205aa35c081058a412aa34c0b1016e125c24c849b195632c465a808b26d64bf45fc8ca2a8cf12a42dc546587423da2a31d0311a0151869c28065193a00b40ff8035005640c4654545f994a0cc464b545d83be0532a2dc5c1195d51660ff820906350abe6508c9d19460abc1429458a8a7006c014820b0412514c07880f528ad516612f8a70a8af32bc65694558b82326aa29c42926aa0ffc0618072a8a30384034544f994651361c38ca4a897193434a50e1850a4382a24c3311949511e7f68c9ca88b10243b24947858e251aa21c32d194951061ca8ca9287f108c03c4e578102395aa1ec259196547be23691eea877038c0e08f9ca87303d4a18cd3f204915ee2bd8ca11c9e1e3c3e686890c7644ae2c28caa8af712c40f082d91a7a03c42c18c9b037a325c29a84db129e15ec19f809927153e6e056860904b2393c3c787cd1f3618eca188caa9f37096469f82bd1c3e126c2508cad19623e6c00281fd19420b648958bfb232e01a27cdc60904b20af47cd82389f3b182412c82bd286e02040068ca11f3a08e416c82830f1e09f43e686370d1150de15e805b10d63fec0fb81fd05061f2c65054118c120a34a08543184b206e405b83a9096e440c70c8c9b03760704a1851038956182412c82bd1a7a32840fe8e4f1f3a1e3c81182850f9a1ca464e86890c6e45cc2368ca90f06440c5fd43a9a8660ea46535433839a0714a18ccb10b0a32621d4ccad0742182405b81b91a7e0af4a188c990386071c64b8cb10a6a16042bc936b029a054400c831f253208f42ee878f07521fd42269336a863161465881cb192e3ee67dc8ca4980332b430382bd051a34fc02e82e32232126c24c8cb519622fe464d80fd204a329c7398c9703be14d46008764851b0004006828c97f3181c0ea84b10c2e327c65982bd04b234fc3498bf901a232b40788bfb083650d46559433286150d60418497223130061f783f51a7e0964308860718020c7c9d290230e5201a4016814d02264a62a19c3f5096242faa18c4b103aa32cc69f869301a203c45fd8617193e096415e93c10eca14d4887942f994e0e0c6524c0182a6300408887c8a21f325c716910ea85b097464e542b8706329a8faccb304aa3e8464e51518a6a35063868cb0938707ec8a84099813206da486c67312190cf68fa855b1385052630b82df09660524203936b067905260a4861705be12cc1f58401067b0e9438c86948293052406283ed20fa0cb419e84eb1a8200ac0ff826ea85325c42a8897aa84f0c547eb9425809e04ba19ec33d20f9508e4ce94218cce2742a0fc663132d0cf60a48337067a507c3604cdd8aa62df2443ccdd110d4d5629485230d81389629685331fc5362e7128c3102be362a0a4c1491a83006c987414985be185c6a0936b02920932694c15f02ca059c6944149874203149428149069a38da833c0dd20cd4d4e9aa9352a83314e4360529d8b4a4a726b6ce3b1ad935c6a0c8d7108aa32b2a0cc459089e32aa6a0c61705be12cc6a09418a83f082c987541d86ae09c267bc0e119ee504a1ddc44f0775506616f9418a837056c09f54198c2e12cc987820b0cae1a52a0bc4b3261e185c0148406a82b00742004fb381aa3eca3f7c44f282618ec3f787db0875504e2279220a8230b2c12d9118952f154454b540f97ce18ac55c50afa15e1312a06c47322e5502e36e94098d164d4276fcc3d1cd23a5c1298c70987b3b7c12d825518793b7e721826118953906839936f1bad31969318ede989303bc240927c987741546f04c3998ca31247208c3918754f662ca93d8987731946248e411875501e07a9304a80b17ac5cd4c4998ca097c1308255189130e612c8c38a5bf19a496f868f0d41500e1a986fea803198c57353ff81e601da9fec8f707c14fee2ce859f176d)))) (q (q (ReplayFast.packedGroup 6 0x32a412d9495006a32d487e808101063284a258caa9a1f16fc64d47cd83be52323c6cca703c252320a4c14917f6109c0a48bfb047b02fc03b4149996602ac64f825b047a037464d81d1039e074c64b8c99194e0c843e681490f1a1d747c9800520121cbc768860727491f3611e80df1946450c34d8cb4885f404c036423d8156327c12d905d196208f40dc941d1956020ca4e87cd22864f5465a886b194e3b4c83a8d0f192e14ac8f38027085e3292687c2c9064221a411b8607001e4444752486b83a6077464d815b192d1f36a0e8cab010602ac64f825b20ba32c411e81b90f9a32d4a4f90d721ca01946548c9d000a3dc4303886b1a1e0b0ca50549f8156327c02d81b90e521d14785532f8156327c12d905d19621074997549da83a32ac04180ab193e096c82e8cb1047a10242128caf27aa4cbe036872920e21d547698ca703ba076464b8c990a3a3454997541d8156327c12d823d037250742048425083e32a401a9495196a3f043a2c2bd0e893f069ea80ab193e016c0dc902d00fe32640eb81d91f81525612d82cb282150761d080ab193e096c06680cb07d61d947cb8607292a32a401a841500d21ca48118e4f194250742739310a83b1774326861a847b02ac64f825b01624174658849d195608f42048415293908f6a0e8cb501624174658823d0e521274655806d00d24f5401a8425293b32a4a4ac46d243941760558c9f0372077c0f081d5192e4174653541d816202e40558c9f037212849468cb103be07847e0d10f194d08f68118755017202ac64f8fc10c0e393c11c823d194207dc007941d192e0c8465381d303c2326c6588843093a146c28e8cab0eca1094657541d8196077c658849d195619341404fc18eaa1e4c05880ab193e06e4a0e8ca71f8232c40ef81d5192e417682e8c9aa83b074c0ee81d903c2326c64b8d151962210c24e851b26d632aa7e0c0b1017202ac64f81b9019a16b424e8cab07d60e849b58425221e075c64c8f0d1f8218dc65081fd2839516638486a6a207038c06f90f79936344c5fd507d85820bb2768c06500d6038420a8cad1c3f3dc4654414983a2073c64b8f89193102be0e981dd03b2326c87b8c96815702aca24907c815702ac8818e1e815741f40a48c9700b2032ca2c824901561b943098ca3194a32d41608d131936038c05781b9065a0ca465386c121661ea46428cab0e1a16046584e6fa886329a70fc149196a325c05781b917f6450c73780dd1c3e32bca4e8ed11f261cbc036841d196505260a4930ea89b106c070849921f939be64d81d3194e07546588e6f261e5132737cc9b03a6329c0e78c99015e081c7378ca09c3f2fec05780dd02b6527c65a930f03fe327401980650e521d5470f81b903b2525468a813aa93f2fec0ad80dd03724a34881949f0002000c0198c17193a0b0416394a199463a84650549f82b602bc88180dd0372527c032800b1e69527e8a18057015e06e406e91031dc640b464c82cd03b2329aa4ecbfb195e4f5428e8cb1293a32ca7bbc0cd017e10a47bb8072815f527c5fd80af228632d4a4d81ff261d527e05f8cb30156328c12f900b193902be6598bfb019609841318c9d194a328c7f68331065a325c0578387193552760ef81e103aa325c0578c9a8293081c0a4549b993a098465953d5995e38b40b381d11935450e8a1815b192e077465381df1a814a36250849b093e32c46568cab084a4f028a1cc9b03a6329c0ea8d40a2070c7c83ec0cb28b2091a70fccb3015f2fec0578cb520fa098470f8c9ca0fb02bc65a9103063e41f2881c0af196a2fec06e81b9019a440c64e80331dc6019464c87290e56076c3aa87d31962506c09c851b0a3a004465786171d4a30cc9b58425195232ac01f8caca20702bc70f8cb4a1ef410c64c40af97f6037465380af1932076c6a0486190c23e6e9b780811941387e06586171fcd1d1634d8ca2815f0794098816f03c601fc05780cd17f61d1401481ff1c4a327420382610c3221847f1849f0b0232aa3a2c105015e032c5fd87450936127c6568cab1c3e0e840dc80cd019634fc5fd8fed063e3ce465480531ee2107c67d927f0c264a341ff4745820a01fc0dc80cb0e8902be06680bf01962fec05782c7059a0b046508ca71946081c2f981dd03b2326c64b8c9902b63a8470fcc9d0066098487b8ee28f9b015c165860910d6205c00293d48f1f34fc0688d3d05720b741698ca1193e328c04081fd228608e406f8d0f0f1e3e6c3e6841b1c3e32b431d910319555266165825b096212942558cb1195a32ac20d80e10b6650d2a4bc0e121f9525630b851b0052524e259840684130b1c65a82bb1946185c1045491857e0b346518cb501f612a488a548fa6de3282055c0ab1a2603cc03b94578852515aa46c5bf1961498607b913e8877125c1ca843a9a270d240788d131962075469f84b101a20b7c88a8077084e1a92689d2611a2551363868cb49edb109c6a18f6ca4c30d24a2c930e9a2732d41a48d13105f1c346534349993e32cc0788349196a49846518fa100ee01bc64e8409008e09544175261996609640788077226610242118f95993a20be9f7882e8693327c65980f1289a0d2403b913308464fbc90282ae9a27329416e832d1a263df23a1c743027d30fe204841508020e646544349896603c404485f305b6329c068913f0592) (q (ReplayFast.packedGroup 6 0x32d45fd8ca30753327c12b80ab067f1e3c6594271821e3264013801f0156186464f8fc101a2417419f8cb520fe32ac8728c9b01f249846518271038e32c429a83ff08120ea46594271803e02ac7e080d121ca326c70c833f196a4984651849b20ba034c1388ca70c32327c0878c9900fe43dca1b50e5867e32d400f80ab1f82034401390e50942126c6588cad0a6a134c77550f7867e32d430c89c3193d43960878c990376186464f833f196a270c30c8c9f021e326403f82f7003e02ac7e080d101a6417413890e5194d41fe0558271194e41fc0a3837ea0ff0cfc65a849f20ba007c0558fc101a2034c1388ca70c32327c0878c9905ee009c203860721ee082a19fc0ab04e2329c0898111004e442419f86c106fe051c83f433f815609c419f8ca6a223044408987c8a2133f041388ca7022604443e492b0a1ef01fc0e390e5a32a21a283fc5dd2925417600f8fc10c32413664f90278f3232ca19fc33f06fd3f060878113096212ac2c84539894a32b2138c271022604443e485388f3302ac12c825b194651c45fd4539804e09c43d78271021e3264013811102261e6481480ff004a32c4860835719420a0432586c10a72524a737c44b0b46162a324d4930c9250623d7c53529251e661388799021e32640e28619193e016c03f811302220bdc013801f01561cbc3a3849501a239bc65887af092e32ac29a87c926d51ebe0138111022609c4397810f1932071403f82f70c32327c02d87990e8e007c055849501a239bc65887af195a44b407a8ca3224e2fea737c499195a03ec3e48cbf28f6328a3ccc01f0156034c11880d1095232b2138c01f015632d413880d30462034465684a71a8109c665a827122a23504013886e898f044408784a1093e32c46558fa326d509c605582710dc61b940a84271996a043c64c81c50c32327c02d807f0226044417b80ff004a1b042ee8281194207f41ab879904e218ec65584c71cde1d1a263c111021e009c00f80ab092a128424d844b196232b42638fa31dd51e6607f87991cdf40a40bd4619a89239ba309c6130c321b02737c025048d0bde17b82b9004a091c17b8fc1196a0b347374fc185ee0ae401287458c2e092217bcc9f057a328c055801f05721d141648ca701a20b0c650802505ee1f2a3a2cc9f0e8a32b415e8ca30592329c1658cb5096a32c41c28d0e8e8b0b2c3a28cb48c9312bc3248f0c9f730e0c64d4f778396071c0e68c9719323ee46534ed18156053271dc6092931203601280ab2906126c11886070052016471d8ed1193e0b441038619188e328404082c70e92205c40687ed0d1218dc31d8cab0956112c273844d288a1312768ce3b046207dc01080ab05963b440408083194232ac167820109563274a3880d117f603dc1298c9b0472056c811872921c93b461658059093608c40fb904b20ea08fc19094869c7700840e581bd039232c464d8ca709623b226a1c49b093e32b48848caa9383056c0de80ff00063454a37902690d707248388059046251ac65087290016205c1648c9f0c2e3d1a3c5c1c900b208c40ad878d10d61ca48388755283604e428d800b0f16505c65a486b84621f3605780668f1b072402c82310002000c0198139193a40e47938617196a1e2e24d82cd20951d0e12b932a869312cc05582d51a7e51c201fc2bd03f208e43c387d3291a12cc29293c1212a0ffc6558ca9072600fc65942af85aa41fa128c0dd02ce019a0a4c2c7257102ce65980b307420e646548149195a122c6b8840d1381052605980f51a8502ce2588d1319364abc1ff8525195e02cc64f85c1029232b211ec0ab05720b041a44149996634fc05580f51ed644ec999911524124fbc15740b3996609440598cad0962344c64d80ab1a7e052411e82b9057a0d26a388ca2847b4abc30384b107fe146c29a8c97037a08f465382311cae3044650912b193109460598cad1a26326c25883ff0a6a325c0de851b255e181c05580b9093632d46598149047a329c17091950e8508f6190904d2749052612a8259193a1d6465140b39a26326c25883ff0a6a325c0de851b255e181c05580f5016632d4a1c8ca71a7e0c84068813f05b61d746509009184102ce6898c9b192e06f4128878a815702cc5fd80ab081208f2059c0ab029232b4057c41b196502ae0a48cad046202ac64f80af093232c40598bfb085e4172059c149195a02bc24b8cab093232c40598caf08524f02059c149195a02bc24c8cb103aa5152057c149195a0d2464d878d029232b411880af10d62fec1a48c9b01661f3464b40b38156327c02d8149195a08c405981b90592412c83a83211bee08fc28d800f1eee305c0ebc15d195d02ce0a48cad046202ac64f80cd010601fc0598cab19320e840eb81d903b6325c6538cb11bee146c28e83ff085232ba435c3491936052465682310156327c659825b20ba52321a4c149195a08c405780ab193e06e41a481cf03a62fec64c8ca700fe0b2488c842f84b632ca118c0e101ca43da057c607029232b40578bfb1a26326ca398230846b080414e827a8463033405f8d43080102be3038149195a02ac64f805b037203340578ed108020fac1cc8cab010638ec3a040af8156327c16482350462329c435842f015d3b4630380ab193e3b4465793d51966096c99780011f813b460558c9f0372033406584211966) (ReplayFast.packedGroup 6 0x328c88a8c9e847f091c3ae420b841602c405b8495027a181c1388c9705ee03fc013806d08120ffc28d813b1f264c2464f8617196a32cc9468ea28417017405b8495022a09c464b80ff0e521d54811813b0a36082c656849728d232ac2c08c9f19660c8412d823f194e32941c080fc8417009c24a80ff016e09c464b87290eaa04ec28d83ff01561094657851d041508fe09e8607022a09c464b80ab0642393c6538d3d194104f61388c9701fe009c09e84070802146c1568cad084a109c5fd8e2d047e02dc058813b2026408211fc027027a10041568cad084e2fec20f8ca9006a10941388e2d19661024203851b192e03fc00f80ab0b0632c40e5813b047e3e4c06980df0e5e0344651806b05a2096c64f4583855a32b409e811504e2325c00f80ab0b06328c82b80fb194e44541908c9e8b07009c09e8401055a32b42138bfb196609c464b801f0156440c131823f037a072464d8ca71c3240943c78cb4855b009c09e8401080e045418f8271192e007c1568cb10a4a1d145fd8e2d1a1e06f40e48c9b194e3b24651858319422fec118840919664e64398871f275d343e013813d080e0ab4658852504e21d145fd8e2d04621004204851b192e0bdc07f813b047e36ec7c98cab0e5e1604036875d885e327a3a2c027027a101c1568cb10a4a32bc6899454855b08c41388c970396126411f8bfb1a26343a11fc027027a100420484070a3609c464b82f701fe08fc09d8d091f260004994423f822a0c7c1388c9702b6329464d823f049f327c190942a847f0094125413d822a0c7c1388c9705ee03fc00c8025019e030c24a84b109561294259824f196232ac6568cb5193e072c04182310642329c652813d1a1208fc039838317f6056c64d423f992e10240eb863317f504f62528cad046209c464b8059092a12c465881cb05ee12ac6558083102e1ca408a80270a3604d428e8403195e10842148ca926162fea08ac115096232c41388c97092a072c2528cad046203fc17b84ab1956020c2d79064822b00647ca823f195a04548b58bfa822b0ab4651823f195a009c7ca83ff09d6146c2008271192e03fc055813d0a4a32c40e581411f2604540ad8c9b1c3213547df81f4822b440c3038271192e0bdc9cb8c9f0c26185c08a8cb519321284608413d855a328c88180271f2a0ffc2758f9704e232bc29d8e2d027a3e4c3978cb3083a4e62156c23f195a009c7ca840107fe007c05582ad01f60abc88f854e847f009c7ca84010c0e0ffc1388c9705ee08c46b48cb10a4a32bc80f8bfb1f4604f4716841919461d747c9874520121cbc64f8067000a08fa80fcd130166057464d4fa3804e3e541ff8d69196214946578271027a3e4c71684190e5e41726b4c231004e3e54200860707fe13ac28d8271192e0bdc07f81cb0932419403f8d691932327c08a86129f2b09c42048f951f261cbc80f8bfb1f46327c3a28ca320ba38b421084c7898e32a282ed103273232ca810c425083e38b465990d71951160613880250936126465a8cb11be20c2c2c28581022d1d1601280ab055a0b443a24fa3a03e2fec7ca8f930e5e1d74804840905ee3f047d18ca301620ab280fcd13084e515a7d1c40905ee10bc7d180689f83095c3a18fa3800a08da7cac271192e3e540e581bd1962326c6898bfb027a3e8a19fc33f196904f61388c9701fe146c2928e2d02793e8e05585b89f2b3e8c653840904e2325c17b80ff004e007c0a081390a36075c2038bfb0c0e38b40ad8425193632b46598ec9046251a47ca4fa3881209c464b82f701fe009c0e489690272146c203860703ae2fec716815b084a326c6568cb328d208c41568f958c92327c3e6c6170d49192612d828d10d1075e689842903ae326a156c271192e016417b80ff004e1f3416a82d105a60b3c65a8c9f194e32840e480810c92412c1188cad1f2a1094659860918424024213875d17f638b41564f9587fe100428d860712d21d6c61047cd84e2325c17b80ff003e02ac068910d28e2034c07b8cad17f6326c0ad81bd0272305c7c980010e5e1f323a2cd430e8a32d23ccc0f7193632cc0ad87992029192681c907502824644610461997f6131e3c18cb284e30bdc07f8027021e04440898c9900fe09c430c84c7196a0b5417082db05be328c6538ca1193e440c1ab805b1f2a1ebc65886491956430424e901e9f2b131c8888cb4898f09c42638ca3059e0b446508c9f1f2a1e1c7d186071c9e47d42178bfa9f4709c42638ca3021e0b4c6538111019e009c2038fa31a813e560878c9904e2131c65182d3194e0b3c65083570c3203fc810817a898f09c406781130222009c01284c7193e184c203814704953a161318cb2898f50f4881861904e2043c64c807f05ee131c65884a11d0a2fec4e18d131936016c88187490e3e395c65082d92166329a742c61904e2033c055863308123a14659852b1d4710746574633a92a32ca263d10305ee009c00c80251f82126c24f84c7195a32ac30385351dd64cc4a32840919522fec65987831f2a1cc438f882d05d23a8c3194fc180b6440c30c810f193201fc17b87490e3e3f04653905d17f6344c8598c9aa0bb18640878c9900fe0bdc13880cf004e14d420383ff0c0e102488c4fc1a2063e74659461984e2033c060810f1932007c05b81c7037607146588c9b194e40946898ec905ba))) (q (ReplayFast.packedGroup 6 0x32a402983990055093e1278cad0156129469f80d0849f016c17180ab196634fc068858100b612dc17187cc80b7328c02d8cb2847f329c1909482847b00d42078cf684770cb464d4231a90a326a039c0d10046100202dc03f17f634fc039860700b6327c2c182d1007e2fec118853880b701cc69f80ab0c12016c65a41f7847600cc3c240739a7e00fc5fd80ab00e607dc12d8261193e327465291152056329c65a84b11a8107de0398cb51a7e00fc5fd80ab047a327c16581f7223e0344650823f05a602047278ca720ea408c394834900da093c64b8e2d03920c849468648869300fc5fd8415083a32a46579095251a3b4c658423d847a01cc65a8d3f015644541688d3f003e02ac88684b107f20ff41f98cad19620d240168f91048620321a4c03f17f60b4469f80ab221a32b420d94510e6220b431a86eb0b7615d4657423d9a7e00fc5fd80ab047a327c168910d046232b212fcfe3049108f60398cb51a7e00fc05581f7223e0344650823f05a6393c65390230e5200fc5fd8c3f007e2fec0368069006a093c6548e2d0732108420041f7807e38ec5fd40739a7e02ac02dc2d5227100fe0398cb500b600fc0fb8c9f28a649e20fbccb300e632d41a48ca303ee327412f823d0fe61c7c88190e683ef07dc02d423d807e32cc0398cb50692328c02d80f5195a440c259823d28ea100221fd47d192d08f61cc83a1195232ac2069412807f08f46508073196a0d246518cb30c2e327c12c86150c0e016c07a8cad1a7e344c64d801f28fe329421f8c9d007e516a21fc045040200ac1868e9c847b01cc65a8349194632cc30b8c9f04b20af4303805b2206393c83a87ad21c232740fbc04528ea01d202dc073196a0d2465184b3196634fc6898c9b0156034415c82df05b60b8464f8ca1194e09640fe805b0c0e08e483a87ad2165016e6898c9b00e632d41708ca7037e0b6c65080810692328c65982df193e096402d82b9220608f465690b30f5a1ea483a88171f62125c24c8321195632c464b83a10f5d01ce65981f70c12327c30380730182514c1244073996607dc303823d195a182464f8d13193651cc039895d282908f607a8f6c83ef07dc6898c9b096232c425285bf195907de6598d3f003e07dc11e8ca304b2097c64f8c9d194a01140ff802b07460e9418686130d82092c373906e847b07dc69f80ab01e644548fa8c9e83ef34fc05581f7193e08f465180f3222908f68d880f5183107de0fb8cb1105e12846598d3f1a26326c055943b19460b4ca3841f79a7e08f46898c9b03ee02dc0df81bb194e15ec64c41f7996634fc11e8d13193610fc651910303ee42cc3ae8ca7192e3e7424d928d195a32bc213901e83ef016c69f801f0f5a1ea483a8c85047233fc65581f7193a0e84022802a887f34fc05580f3223e51c465082d3194e10fc190824f192d10fe72787870fb603cc3e38c990b0a32ac24f9441087d1d766898c9b003e42cc653900519491d1600f8ed08b03328c88184b3095632d4655824903fe081c64e8ca104be3812118c13f19623c9c64e8033046212ac6558cb30836098467b8ca9073216ec65784210806148c9ca8ca4846316040558936827f02ac258813f05a2160449b413f8e8a32bc20c84b1194608c4203851b0a6a389464b8e2d20ba1ca43aa824b04920c7c16e813f0392329a118c745195e1064118802907260e641d08ca91956125c7a3927919421fbc65a47458962425405785251952101c9b58035004632ac65985831946098c67b45838156160488a43318b06522418f8ca32206007c05594430e8a329419883330652325ca3089c11e691d166538ca1010e32641ab88be8b07056ca2f4581a0e603dc64d80fb195a0cb6652831f06620cb464b878b194d0bde12b82bd2206007c055907120ea01b47e08e2d063e052a157c4b704ae0af48818607286a32ac6008cb2855b325c0e4910e84e3175c301423f847e2fea127c01f015645440a6423f81ba326c881944e81cf0b44073420b8cde0ada0ebc0ab0e621c7c69f80d1222a0b7c6518cb52206098c83e413d81f60aba08acd3f0156045416a912c822b326c5fd8ca3027a327c64d8bfb022a125405585b90c2e3894124413d822a02ac4208e73063e0dfc653411585be0b8464f8e73194d039ea218246803f04541388c9701ce327c1908ca7194a007c0de8fb8803f09c464b811501ce327c6528321194e007c059c3811945007e17b80b3027a181c00f8bfb04ae09c464b81150642329c881943705da003464187ac81cf007c5fd80b3022a0c7c1388c9700b20094851936f048e32cc6518ca105ba440c1318ca703923c8438f9372803f04f43038115063e09c464b80251a26326c0de801f194e0c8464f81d7048e109c0738cac803f075c1388c971a26326c0de80b3027a007c05583f3084e51d46568cb301a208c417082d305ba32d46518f9d193d075e00c8074816709c464b801904162fec11f8ca703ae02ca11fc20b17f602dc09e8607022a0c7c1388c97004e00941908c9f0c2e4dbc123854f01ce3da465640b384162fec24a813d004e007c05580b301a234f4170854f196a3da4a3c40b3a8ea03d40598cad093232c20ebc1d700e9082e08a831f04e2325c012823f041638b40ad928d194a326c65a8df1049d08fe24a8115063e007c01280ab047e0304659826304b6) (q (ReplayFast.packedGroup 6 0x4cc64e81ff193d003601680d3007e2fec02b805b192e329c0e4800d209641d481c88170e52002c061805f195201a464f832110d204dc303800f12d2146c8904069801600fc5fd806900663274057c1ff005a030412340698016016c64b8ca7039200fc5fd8057005a034c00688170e52030400f80ab205a521464d8e191fda01a464e405f807e2fec01a80ae801b002c653805b192e00b4060801f0102020c000800d194232ac02f8c9d04024cfc6548133015e1ca481181371fda327a09bc321046d04ce01680c1007e2fec12b8247193d02be01680d3007e2fec00f80ab055e019470c823080bf002c02d8c97194e00fc5fd825d00be327c19088ba80bf3e6c005c05b192e329c0e4802d01a600fc5fd801f063e017c64f81370102020c0058ca11956081c11d8ca9267e32740578cad1c3203ec64d8ca302b604e2057c01f010232841038083195600b499f8c9d0016000418f805b192e072406980c3007e2fec0998ca3027238b403487290eaa25a428d8c3280d300fc5fd825d005a034c0578068827304e48099384847704dc0058001063e016c64b81c9005a034c01f8bfb0476328c07d80f7195a326c207815b1e6a019a11dc1370102328401680d3007e2fec11d87310e3e32cc13182e905061e8a11dc03f0c3104de18f805b192e072401680d3007e2fec02b881720961ca43bc9039047604cc09b84c7194508ee02d8c97039200b401f8bfb003e02ac70c8c9b20863264a379066826f016c64b81c9007e2fec01680d3017a007c0998ca3194a0ca41998137193a00cc12e80af21f904de0ff9462826700b401f8bfb01ee08ea02fc05b192e329c0e4802d01a600fc5fd805f018f10bc6fc405f863e016c64b8ca7039200b406980c3007e2fec716815b1936386407b8ca304ae017c0638c331951031e01a82af081e43f4394800d204608da02fc05b045a1b9c181834a80b71d1429a8cb10a5632bc02d85bb1959016e3a28535196214ac657802d01f216f464d402d847e00b42588f77196100b611f805f193e016c01f8bfb01560a3464b81c9194e34f4650802d018e218a016c03f17f6016c02f8c9f04ae08fc1468c970392329c0558d3d194200b4099872920463ec409b8988851b00b43a24133805a04cc656803f17f6016c02f8c9f04ae440c157806d1952102486d402d851a329c11f802d007e2fec02d805f193e095c05582df192e070c0e58c991962021c812833e85bf04cc656852b0a6a32bc2dd8cb0851b08fc0e481cd087d08fe0998cad005a016c02f8c9f057a00fc5fd82572206007c05582f719420a346548035081e0abc87e8729010600348118cab046e12ac18f8d3d047d0a3617b8ca1011200b402d805f193e0af401f8bfb04ae440c02b80ab07320b7c8258083195612ac69e80d1194e0b6c65a83490c0e1a04a22828c8693017c64f89c3032d0b7e17b8ca1011202ac16f8349080234f406883ff194e0b6c3404349807e2fec02b805b2206017c64f82bd095632ac12b84b119623c2c83b42f7826632b4016805b00be327c15e803f17f6095c88180570102395c825860720e20abc654839905be32fc7fc8cb485bf00fc5fd805b00be327c12b8133195a41c41578ca90812108417b42af806a103ca284133805a016c02f8c9f057a00fc5fd82572206015c05584a5026632cc69f80d105b6328404082af2096395c83886070f06387a157c133094a02ac69f80d105c20aba16bc1bd193504ce6598133195632d4252802d00b6017c64f82bd007e2fec12b910300ae02ac3c782af190a1ea483e42af994e129405581c9039a325c658824f8a6a16e2099ccb5005a016c02f8c9f057a00fc5fd8257220604cc653824f26d60fac204842519660ab4a088535039a32c2127c05f00b632d40998ca7005a327c01f8bfb2206181c1278409286618ca127c05f00b632d40998ca7005a327c15e803f17f6095c88187650a3637dc64b852b0a6a32bc65881cd19661074a084133894a00b401f8bfb00b6017c1d4402d80b6017c64f82bd007e2fec12b9103015612540168133055a38b46538d3d1942093c65682af05ae32d47b88ca9006a01943948cb320461824727424f849e32c402d805f193e0af4881803f17f6095c0168133055a329c24d8497196a32ac045902485af02ac1578cb5093e32ac24a805b00be327c15e9103007e2fec12b802d02660ab46538d3d1942181c2a78e4f0eca408c3949020855f093c658805b00be327c15e9103007e2fec12b802d02660ab4a188ca6849f016c02f8c9f057a440c01f8bfb04ae00b409982ad194e02ac24c84a1093a32b465a8cab05c240f2099c0ab251a32d40998cb1093212746568cab084a40f434983ea82674a3465a802d192e02dc02d9103007e42542928ca9026632b4212811517f23a92099c03f17f602dc02d805f193e125c2078cab055e4daa016c03f17f6016c02f8c9f04ae007c055814b029a0c7c298852b0a6a32bc6588499094212746568cb5195632cc69f83a1207a107416d8ca11f62408c39487430f0600b4654927f1ffa3dc2063c31f003e02ac099948280bf093c16f805b2346093c16b8ca105be32d402d9103007e2fec6598263018e327402f90f30c6e18ec3d68cab20e247bc3c18ca8818f031c65941d79bae0faa063c1ff00b600fc5fd824f019e031c00f81d70f06) (ReplayFast.packedGroup 6 0x358a420c161256920be293937890471af41858309101b23846ea47f3879e4eb23f7c36906ce2b922abc6c70aad1fa663e845118f51f1e4568dbc8f831f043e38aa48fb73a741ff47cd8036009409747c79e461f041d78a988f83414479147af81d6029a249c5a30925098613085eb00d6368c1de474f82061d3a21cc49d08711eb6027804b03691ea608691648c7f18fc3e0835a8763197c1d8861f08d6208c48a47a38cea2ffa3cccd8526e11e3e67284551c611e3602491808f1703ac3c3c04901451e16183814e8edf197c31483b10b9e23ec9ce42378e1208dc71c831a8ebb13bc2768f648e8b4a1436047438cda379a340c02904f209fc16d8fae8c93154469046358cea2432319c025003208aa30cc04500e9160e1b38c528b033614300457b8b4e1fea2a7c6751a4514e63478eb48a0b4a1418d44c79a76180221fc3b51e9d0f6e1ed8f1c885f175490843f9a6ce4d0a1d4c303062a38dc111814700550d2e37981690e46216a1a4c30326860d349a4838b071a0d0c0278504867f167408d8dca8667157c19943378aa24f3a142c08b095a3a9a005c00b1a0a33b41428cfc8667152c2a98bd68663073c9d9432d85ee277c29f89e6865335941948d2b02ca308a194c15f02b2305217bc55121d10b7e4e6855113a90b5e065824885770be41c542af992232543868c76855b1494258832a851b0b0c72b423f9b02362a11dc4e10d96232c28b853d0756473211bc3cb07be143c9394231860e048c22b420986d2199c3f4420786d2199c048859f231105d61e985150d76375209fc6790c0504e633e932c826f1d4408f41338cfa4c6a08ac371060204d42a68d48821709ac180837106ca0d6a07ed2a506e205bc6db914081cf150c05740c786360eac97f40b584d63b52059c5750a2502be26c83b50b3613e2055c3cd0ae9029600c8123240102662228f1880db088c096831a80d31af435a834280bf0c5418e810b009206b405185a7025d016e24c81cd102d00fe1708ec6805b03b402580a51ec2429a00fc04302e9001e24c80db08a205dc3b790290fbe1cec21c80070129002e0058eb90516397a005c28f05123952002c1d925dd000e9a4909a8003001418f805f193e016c64b8001005a000c84d8c9d0412523a002c00300be327c000805b192e00b40368ca7000a32841048c9d03fe039a002c06d194e017c64f800b00b6325c01f8bfb000a326c0ad802d01a6007c103806919323b8c0198c9d053a1f2a036c02d01f632b402f8c9f0016016c64b803f17f6001464d815b000202e405a80d3059a1e3465a80650e5221ac6f640699d9a1f2c2d2809880bf329400082c9194e0af4059400b805a030c06080bd209a001464d8001005a02f401f8bfb015601b465382bf2922328c656832d00d1001601680f70007328c00082bf194e0aec65082c1196a0af464f94431ea1000602d802d01a600fc5fd8001000a000c70c94690932031c6588c9f0a4a0ab4a174005822a328c01f8bfb04ae001464f4003800200fc08a802d01fa002c6558c9b00b6325c5fd8133193e000c39487552046134c3b283eb0a36181c9ff88428017016c64b803f093e12740054003993604cc64f805b192e00fc5fd815b022a00b407e8ca3015e034c032805f2042000c6548f711fa2181c28d93971f26210a099c0af005a0304a23805b192e00fc5fd815b022a328c01680d3270a04cca408ca082671cc438f8115194602bc01680d31ea241f465a4005822a328c000803f17f60014a164115800202dc02d8c97005a034c06180c1017a00fc5fd80fb01ee32b464d80c702b6327c6528381194e409c6fc40af800202dc02d8c97005a034c06180c1017a00fc5fd831f015e327c3cc8001063e02bc64f8115093232c425b80b700b6325c01680d3007e2fec65180fd04ae51a480a85251c59045602d8c97005a00fc5fd8cad1c3203ec64d8841194502be18f80b700b6325c01680d3007e2fec0578c9d018e32b470c80fb1936328c0ad825d0272411c1988d150e3e081c08a930f1969045601680c7195a03ec6518e19193612848598cb1066e329a063c03f17f6126424d8cb1196a185c09f40af805a0304659800503fe016c01f8bfb0492185c65a849b251a32b46578e2d083a134c4c1400b996a0454658400583fe00b4060803f17f609240028e851945001601680c10156350c30b8cb48003002c0008c9f000a01b6a21803f17f63fbca4d40058016016c64b803f17f6001402d8c9700da0b5c016806d00b6325c0e18c990016007c0f98ecc80db002c0008c9f00da016c64b802d01a600fc5fd8057205a000c0198c17193a0c7c057406d8102020c03f8ca11956326410387cb21fe19bc006c57f0e150006005803f17f6016c64b8001000b32940ad8fb88003003401680d3018e328c8cb800d005a034c01f8bfb00ca01b4000800480db00b402d8c97037a326c70c81cb1962034c01f8bfb261601b46548419212a32ba002c0c71946003402d8c97005a034c061803f17f6015c40b904b205a39643949075000a146c0368d2d0471031ea3b800a801b00b406180c1017a409a005c05b192e00b4069803f17f6329c0e4800d194603dc64d815b0016031c64f400b80b6325c01f8bfb005a003465180f71936002c84d8c9d10c201a601f8bfb2136526a006c00b007e2fec006825d04ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16b42d78b2aa0bb4a6c8a08de50b5a2cae6628b2a938f271c08a8ba296c32d84662c5a510bf139c24392710aee0de442f83fb07d51c8609a830106e21c84662504f86e23d243dd904f1f99414609a93268e431ed439087bd209f16b41ae816f1ffd41369b792e299c728e42ac8ce2a08f2d7c2ac89b0841b083413f50418d8a4102821c20f0b2e2e5a81cc5991d8d40de0298f40974f18945d3502f8af628da815c4df2479409e520855f12d940868b68baa981316645134a378b32165c51b4c078a2e3d3c27284e30446087401547e98fd230242278459180d407e9419016a02b1f3418d40ed81da029a809c4350b212bb63cf8aeca0231994a004aeb8b3a166c51b40e795e62b9c0738aeaa0130cbc9ae4ffd9b022b2a7fccdc70d5a314a7f1c62b151119ee64a9100813f19ec04f82b49fa70d9496b4a9b8c56187454d48bd992a22f272acd770d81393e72a8e4e9fa319b47e147b9878e1ee27e7c129250d3f061219250980b041c0a647e98fd230127dcc4d9192d3ec6112867911cd3ebe75086a09e9f3d3c18d4fab8256352c35f93aa9f4704ac6a586bf0a253e761b48ec69f3722bc1c64f9582324d227c6ce8b18ce096c77f4f8b825e4d227bbc12f063531de613832118ed3db61898d2e9ea706a41524f518eea067a6fdc6211bf5119e2d084669e9f1afc28b4f3582563b8a3cac5490f293c8e04f867b056d3c868098caa90c3198c4304efb8cc617347c64baf9df636c244fc12b113e4eaa12ec25d189d2b161b283671431187e30f8ac517d618b45d74ac58c4e18845d5461f953e2b0430f8ac49e3b014c0b94f0b86ca0d9c5054f0985b21d6a781c0cf06fd286e5648369143539f633b83d90b4e39f2771c5a90a31110635a86b70ad61102664c5db03fe17fa43fccc910fd335e043912e9993335c0c8818919913b4e1f383e30cee386a768c08719811aa65f186a917b5370e36286c717b533e67a0851693af275c97c432d86660cb2238c46f08e10ef627a803d0779330636088ad89de13b401543a7874e33e23e3c8ad0f8e370c6604dd9808a01bc0608fe70c2e37626e1c4591b853b2e19982de9bb3011403780f51f421a926c6d267269112162428c2c9b0707f4161826c9afb10841f541c39afa070c0de81c91bb135f66be81bb038a36326becd831af934ce6998c669d8f1b0c8504eb9895e4c8a75ac4ef022d3a9e7c2925a9d47022484f4d8f80fe40ba6afc1d90759098e06f82631b1e1e0a38dc71b140a1874500471b8c4218ac5304449889210041f586550e121c6a6add2af1f09294e0008d5b0512357a32cca530b3a166c52544498bc6112432c4e858b3a40da739c36915b5398e0ee8e5f83a20e3272cc5dd26a9395e2d281b69cab146c4e2854b1395089e33c8227043e2382727c9c513ce15745d2448f8d721af430d4489891e3e2c2444e4b9c962f243338b149c9719943318afe9c7748ac58a866117d938e6332866306a138de50f8663144538d600b93929c631b3431286ee9c5b28f431289f69c4b095c3e04c0f82ba303a113c2270bf938861348dd6844f361411386049c3f087c9094e1981aa413a702c599145137e67a48eca9a9f353c98e8d929bef1af418592129ac3358471081551b590b1616482c51cf51d6e35c86bf26210d6e1ae835b19561d6c7274df38d7a1ae435f820d25e537c69f1858e9bdb0dc48454de786e23f3264ac663192912a607c84a891271b4c44948418376210217bc55f05ed372e0f094669b7b1b548434dbb81b24e226dbc0df273136d624d93369b4719a48ac4cf7804a33da6c5c2571e1132d62128cb49b0319ec7e14d7385463f3a6b4c0d526fd359e17c93609acb00bc9d14d4382b24cd26a0c5651c6934ee33a92c29a5b16846b3478b834e1e2a695c431280d1dae334876a9a4701f48644d1581de4f4a689c6752579150608085409a1f0c2c9474d058cd24a2a67fc67525d533f6331919e891b01742464cf780324a7a61ac159186933b618491d4957b18a455e4ce58732456a65ac4a520a932ce0758c2c9963107c4394caf81d63c0a656c04f1fa532ae0e1938e805b0a9c0164ca985124e42653c1d91a79329616d864d1a39328e212887292230e6480848d1a14a17d2430c597076a15446b948138abe3eac7ef44f98ab621844088813103a21548b1891089af135c35d88d109f1159e36f85670ded1ede3db83228db31b647254ca185fa19c49e64c9f8b5e0dc47ee4803826a326a3cad0991cc5148610093a089bb136436785510b2a1bc48e8885310a2216c3fc8803102a35fc6ca852109ba170c01e81bd02aa047407287510f293276890843299370dc4180932699330c046624c978d8e372a64ac59b236d0cfe363833e99231b0c88d4c838b9a1832254c4a9007d31ee1ec8e6c987f13848e0914e983338a46da815b18e5305e03e805701aa37ca449c5d111251c9e0e081bf0e4d111e932844701a230562db929c85370da4048859f1ea60a6a600c66727c12fee1e78dd4864f08cc09a832684bf0d141a382dd04bd2fe670b8d9d02b6312a4e1ce7b06ae3a2a4e0c5cd087d25a61cc83e492bb0c0c90d42718cd609c249bc37115c924562738e1c8e7f00ec1dc873f012924368bd89b08133026435d8c4c91f7157c6d748bb80d2186a435c53f015d21a67db838e90c3165c8e9484382c6) (ReplayFast.packedGroup 6 0x35361528d3f2636153c25482ba963b0d1c58e834499934acc793838a97a317646ad4b1d99924aca121c0251cda481c02985d50dca19c469f8bd11a9a4bd48f48243163935366a68e6d240e014c8ce4d4d9cda481c02985d50dca34fc1e491e9048636340154d498a9e11f46aa4bd19cda481c02985d50ce234fc5e88d4925ea137c94c4d4987f60f8a5e8cd3f1cda481c02983c90baa248a45dc8bb0aa22f424edc97513a202444ce454d9a922f4c2a689da9a9315642a189e299ff166c5234ce38b2a165c5db4cc58cc62efa4ecc55113b130561e1926c9813198c99242fb9a7e19d417d86a6972f1bac361861d0c561c6c5cb8a91267a26325d5cbab0c3a18ac5d8c55f13192eae2af8ba49217242c2d78b9a921716bc4854ba995361e725d3c029003a08aa5cbc61d0c56198c5534b918b3e2ed2012cb91172e009469f84c9127a153c1fc9343045600a410294931a7e248a5d2c98b0c4a27a25c8c34d17212e6e55b862517c12e4615d8b90972f2e5c1be931b004a1bac69f84c9127a1a7c352867305fa0e047db83f926864d24115802900de2e6c9ad8ba388f63ffc2568b6697370fa421983f10ae12e5e98d8b91869a4d0c9a48b91071a4da43738abda0660d0254dc61d0c562a662cb8aa692171bac30e940e82ff07c42d2817f12152a262738c1494770cdc312861d0abe262a268c1f10719132655e8a9b157a2e9c54c434994762a22012c02506921b94264867309a22d741be8b6317230c0c1a6934326d20d0a5b1c37d069a0aea012cb6306fa0d2490e834d057600921a4c54f16c60df4372834896cf13842d08b659be204242c74b6396ca2e445b386e516ca2d8c5c8cd3f26364c041a682a496cb153c5b28b678dca34fc181834d26860fe431993691fca0d1c30d85310f912d96372854f16c51a4633e86910d263d347db80d106d647aa5b1c303069a4d0c1a4936916c30cbc1a34b5f85fa1a9a012c6e5069a4d0c1fc936904560fd40124b5d9a7e3edc9e580d0966702fc9114b2b8cd21a2c34f4b298abe15244f0862b1311050e3728142927b0df41bd8af282870d0c1a28245028624f22efc4e10d81145669f861b0d7617842ef89a5084a107c28a4b1d9e824a62579c4cb09a60342576d31710e92bae2a88ae90c564902574c5491559290600d8a40952f07942e44a4184460c6c0248cfe84c70abc68182631dc90cbe181832f21aa05324d2c12d134928fe0ed858e947b27d43158a2e947718a454745558dd61554883862b152d155631786290aaa2aba51cc7090d41282e6568516804b009418492b68fb712943ed49c7869a4d6a26ec5af09b926c6333829a934b049c015433f89b20cfa45dc54d0a8627623f1c6bb0c351f7e37282d305aa22ea3cec5970b2a2ed202dc2bf00b513a6083834688c7343c95b44498b5e1524770443d89d248f21d9c109025d0d8e2ca859914710a3651e836915dd07f600a8bab16662d9c36281fd14820d9c2cc828d0f46413c579866510990a3600a8bab16662d9c0fe8a4117420dc42cc83670d8a1b5c1468af306c622c464f884d1fba2ec45d287bb0b5a3f44273908307662e5c0b7901304110a363628d81172e198c09993c883fb00545d58b3316ce0c04362837103fa2e842d4847517621e8c2bd904315e507f62d284750f3e2ec44588af281cf074c04ccff103e9005607386c3051a005404c81fd087a0d9c81087a3209e0d8c817884c887b157c4d843638cb63f0c80841fd81ce0a3400a9027013336bc428809903fa0d9c82741fd813236bc4298b63181213043d18ad6813336bc4288a270f463c2c8274015851a039c00a8ce3208e441c87a859906020dc429e86d10d86154404c87b510a621d4192832322ee3f343888131045a2e742d6867d1f0a0ff473f92e081330d9c3de934721063cbc331865d02de09a45c88099173d005614686d101ce36bc42988510f7a3d243d9836308c60dc418088e506ce3d3419190831e5e05bc224859903fa09a411684a10da2160c83286630cba360c4a3879d0c0e1f7c21e83eb002911263de83671e5e09a433e8b9b1a9a37b431c8ba31752375c224446381ce0a341b18daf10a61fe45b18b5f0b3a13042318ad689830da48de44638b3a26c408d84ff076a36045ae43639b5e214c51d8a2706e23d3433e931b14721ef47858a0b21063cbc13591bd02de09a451f809915d50a360738b2d051a0d8c574428d8d96287458e8b290b3a3bbc2c186630cca3ff459340e781ce0a342d4853d1cd627121b1c55f13490a365748aed138e0dc46d7885106021ecc365832311ca3d342508d49039616b442987e30f7a16a423a812b09c2413c3d180fd1ffe34b42bd85170e061c145788ae702de10d41d5867f04760d8c231862b09820a32576cb630b5211d45b2812b1fc608ea574cdaf10a62cb458e87a30af62b2c59383650b2e46f2073c33d1656039c5b049c79b5e21447a488530f7a37b45d185a509ce03f457640e791ca16b44e385a511ca16b46d7885310be1fe43cf870b0ce647fc83280e715d1271e66289c696c32cac3688b6316be41746f2836b16c137968718ad7151218ac8da88bd16ca44c45ae4b61a28237942d68b60a0bb2d7c0f291d10b5a16bc5b04b2b965a2c74594929b1b5e1654429905d06d6419456590e303ca2caa832c36523792cae3658b2923a2)) (q (ReplayFast.packedGroup 6 0x2fc06181f306fe21a246ac8d50da227243784a9d8ce63d8404c43638b320d8a4f9c3490c5627ca04cc01501322a7498a857b15df470c3158acb8b2e16644fc4a9d8132282e4118a4293e724b47cf859f149924b62ce859b1489208e3398fc28ef71fe441e8d952405026604c801522be34fc9038e6d07ae0f141f9844b0ce232845ae822107ea4084942893d0ef60c4c3aec75d03064aac2c8477b844219c400a8d3f250a24f46358316853724b44d3428d862a2a7418b409981320a5c04c828d05361dec51e86c3209e21323bdc099051a0a6c14b86d10d8620f462988530dd63d8ca14429ba38e476214bca3d208e0d943158a12851b00944f9862b144502665658099141615ec8cc828d0da2314c29e829b0626232a04cc29707160e440e9802501310a5e00a8a0b0af60a3414b8aef0537466400a88f30da2314c411812d061e34fc8158b28852f0b8c10991990d8620f4426884b10a61dec14b904f15090a5e361829b052e2bc41358aa90c562f1a578cf6313652bbe69f8315063a0c14573c3ef1349282e5058acb86d20d9c5424a9d8c665092542ca670c562b7a505ca0b146f196c7e19198944f0c1480a4a0b851a1b4400a8c5313930fd4575428d851a0cbc33083690d8620f442988d5804a235431588fb135523569fa897e904734fc18d86bf07de1b2c9428c5307aa47723f5c02514f218ac5904623804a472c59c43c994720e2c35384a907210d8e2cb8a1e86a30d4459a859f14410d462ce859b143d0d26808859d1ddd0cbe0128ad10c562992146c02516aa18ac5424015802a0f24311828d002a23543618e2d065e282c1a4862514d230044298f630fd50d2600a8623065e0a345058e2d11aa1b0c5778c0110a63d8c4e4428d804a005446a862306920d4414686cd0c4a0d8c5348e2d144e47ec1b49012851b0d8c5978823051a2e74368855118a5188e00a88d50792188a46acd3f0cea1324112821f276a481435e85d908ae01444d28d4923f90d462d3867307b239f4902812706a118be333865f162d188e311862f002a235453988f586d2280246ac8f50da2005446a48f58c4618bc00a88f4944f005454e86251759090e36186f10486214a46ac6230c5e2b0c53988d5140123d60128a82879323bc26442b187920ac21a4c01509910cbe0128a7b0c4a2cba00ac0250dd60d2419792970029155607582b289cb16a409592e71f46144c2728f64865f15547dd8e6d07be34fc90382211e8219c497a9285069231ec47a821307561bac47785d5004a0cbc51b86d11596314c7858a26959747247274a1d96ce232a197c8ef0d860cba47ac8f515ce197c57848f58cc2199c5ca432f96622b2c50e8b270cc20a6c47a82e3065d3eee1a490588ac30f2c18289a486930d2494b85609e8703bc1594b2d81de46122b0c3490c5218bc4c58b2d0ac2419a4feca6f13fa23d455143498692155456bc67117fd0d262ad86290c5e2cb47a18fbb0691289e56b8f0b06d2289a33bc6771f8540869c0869e8aab410c2aa92071cda014c338802504424174810870b233a11f430a869ea0bb426c9e58246a08734fc2aa86e3240e39b402985d50442410c660504786ce0d944f8434994e22afc08583488aab155401286eb002a4174596862f208e419e98d867d1e9a0dc4547505d804a1bac3148014a0b300943758014965b0094540862f1659411e01286eb002a18bc3148349208e2abc55f88b114e1411e0128a7b0c522a02821cd3f07f64a12817c10728b914062fc8500a04f499c09750218baa0e648f448718b2e21c46de50138cc2314a808caa10b3e27ea777c59b13f1387e33c91f6999317646ad41dd8cf2387a034c6b50d7a1aec12f8107029a032c0ee806895d315445744b939b5e214c3618c531b06090c5e588f5162d2c764d2851694172a543128b9290472eb43308aee86a34bd469f85fd0d761ad45054243907a4f943308350804b3bbc0128823048524f669f8b1c904719c469f83f9069a4d249a182211992208c49e8b1d91c236142fe493d9a7e009c0838fe3127a0d02411d3431a7e208c33886e7163a0fb47b24ffd99c616542cb862515413fc63fc883d09fe480a7f1d4930d3d0926124927923ad3e9e19b86251f1715442af898680d3176c1248068955b2f4c3128aac9ddf00941218d3f104619c447e86e5240e17541eb822119812dd62a48b749cff1b9434982450c3539ae05090a725592c761a69349020e2c726c6c4b32561360e50a8667148d140628086c0879346141594243804a19c469f824325ea4d0c9a481271ec9090e1a68242865f12dc3f042438792009447782431f4e4d0c0298f8a8487009447782430792360c33885fd0d7a1ad42ed8eef06fa36341974d838ce2360c6ea83031f4e509a6f2c36b0702476c7a64d838d7a37923f5c7eb0c4a18bc4e447eb9306188c4c643c9869a00943388d830fd639ac12183c9004a494c73f4eef86860924772c2f5071539fe33893ad0bfa176c664806906fa053408393488fd70f643f593209cd7090c01288ef069a19c41819427163a009c82c4de58d6a2c721e4cd83048600943388d3f1bca051c1e48df19eca17644ae4de58ce234fc5e8895d0bfd0f76862869e879334fc30283c907b93636373834d0606509c0a38b1c9b071bac01286711a7e15dc97a83d91cfa17f46adc5db1349) (q (ReplayFast.packedGroup 6 0x1f42130c057205900ce01982608413167c10446498b2a192238ac03b0e2915060188540888f139c223474f82ca1d3a5d1c0e328d907de12981f6800f071c003454d8a9a4e9a5cec0df27512e6e2cd8cfc8f3324143cc46439ca6235204fc09f0c8612f25cbc0511f0d2dd65ba83671ce52dd65158365141d28ce5ba836906ca28ca5cac367140d2dd65718367142d08e6464921e842f2dd42a18559136d07e66dc8d991b56368461382bf03f208e410b4b9396ce112c0668ba297230cb47894b5fa06201441f442399f5208e25aec06d23352d164648b3b9f5605f46a54b3182ae373a597c2130626473c2fa43db860a26941ed928496530dc464c4b2797aa04d44ee4aef802a3242575c01511992b0e82389f506d2299a556d13327b92aa65548a2f06d22b7a554c36506ce284a54ec99d06ca26e2197c5a9065d2a6e2cc897482ff02fc0bf4a978b2a165c550492983c222ba153c2a712512a460a8935d1cbd2a1669f8a52885f08a42174a5387de4a124d4c5510abe26a23aec75d27f633fa520ca4114a2166c5244a418b3a167c5dc451593fe167c55244cb9672167c51142fb81de0ac2121c1eb0b91005600a8d3f03260bec12185a90256301c1ea83c324e60874936842b0a9d090e0c9854f002a064c28a84d30996090a518c5651c6527261e992048a2b064c2a782fb0326005469f85150b5204ac20f8c068a2b064c00a82fb004a0be428a48698d7e1ae4623848e8a2b134c266867505624dbc6f98a4101460adc10e92f10a2a1b8c51c88690d6a1452434c4250c364e0492b42fb85f600540c984cd0a9d0bee0c9854f05f6064c00a84b709963ff498d86cb25623e9c37890e310b6079487742fb8326005451881930a9e064c94b82fb0cea005426982f91a9a272459342fb802a21a42698193018602fc17d4869832600544348a318996153a434c193002a294c51886cb032600542a784cd15d621a4378885b102a35342a784b70cea379454b90e294a734fc1138019043e19d417c931b0a9e13340518a4da7420aca518c1931652090e69f8243263527f630e89e093e7134c5af49d99a6a332c9f88dd2927b0e2c1c681f11f6d24b633884cd0fe60f3c85d90a70925083e1078c528ef724b43bd420f8d5a1b4436691f9167646ec5a941938132064c33880151a7e083c13192172512088449e8977804e33da1eec6611795098e35e8305060e2032107c0992156064a04cc977013214f49ab81928133064c4bb8099002a0f7413185a9002a242c1b88301041e2e9408a8b9b065f04ac917420f8d8618743158a9b14e6083c56142638d964664197826318a525de0c980990d9628ec7df9199175236bc6298851065e1ecc485836506020dc41918f4d0c1229cc3158b109217242c547861d1521242e3158625170921a637589f28fc7296c1b48b108ef72e44526475da7f6293a121c6952562032c43441938326026400a82430a7a2eac0bacd3f0ce24c7c97a8d5b02e9090e1218ad7032516e62dc8a1506ce2b822dcc36906ca28c2121c193013200541ee82430b7245042d6890b0b421f8a121c0150132064c1ee8aef0d96090a1eec673099a0f748a444898aa22d12121ce45091218943ae82431552199c53a475d93f2197c50145b7809639aa14bc55f13b1064e0c980991f4d064e04c82970ce2064c34f84b321a112266c1862f04862f2a0c9c015099612dc24482970ce2026452986cb0de2216c40a88530ff232845218d3f1bca21a4065875d0d2a0eac8f7842b1ed616dc3bd86c30b8617242d685af055e2ab44fe84ff0c4a064c0b089768ef71bc442986c30ef62e4c31289fc8b6f139c2db859109b63dca434c1f510d11d7669f92051baa08a4189830d0bb236148be875c94a732843388d3f11ce08a4110893d004e0c1c18b8109021a294c34f90d1096a12bc2c84a53899645f42c88f75247e07841c642978912290c04c86cb2332294c38486f11c8a216c2dc88151e9a19f434f84b70b922e5c5d281eb052d294e04c84891486466472285b9228216b43f1890a947b00a4013801d04563dda3f1c4e722e61622311cd5f03b211ec18b44898132005433984cd21761a7c86882fd095e168c24445b9865e0dc451e8369150913de095889f062e05f61ea83c32509026600a809902fa114e09593570842119a131c5970c4505f60be9207002a39b41e2809922be34fc67b8f6482fb05f44e480148483165c2ca8b3482fb00541f986eb004a005404c8a9d02fa2ca42b88d3f15e205fc2c98fb701a216e415c86930d4a1f8c7ad824105ba21a42c98d3f07de45cc20f8f691f9e455478f8d0304c6068c2298a5309ee3e7a54ec17d0b261fea46ac315063a04a494246999f9e0c6a348cfcf250a0c5a0beca9d013200540128d3f15e21a4433883f31cda481c5ae83c51e4a07c41108f651f9e05f2348c099153a00540128d3f15e2272446a83f3165e2cc433e86910d323d340f890d29663026469f802515e200541f986a502fe3eda46acb290132235419786d1004a0054378885b102a132c25b8d3f15e22a7459886970d3a2a5c3848d3f0c6a0e3c19581d901a20b743f1d1730b121adc3f14b31804a005404c84cb1a7e2bc454e8b2f82fe2d72594c3f500292c9e5ae8de50fd707c41c7432f865e0d943f548d5953a466400a86c3107a214c46a4af18182) (ReplayFast.packedGroup 6 0xc341bf8fed0cd21a7c74d932d18850f9e00183e7091f1a2c75243e785f2000c3348ea1265a194c35e828c86ff3c74752423585b609e20fcc6530caa022c6bb419386a60e42001c00303f2254c69d8a272686397c48b807706a60c6c05f82fd01e215cc87a83ad04fe0e3c66a8ceb06d6259c50c8a07142228240c986d10dda217464c41f986fe000c47381f90ce21f843ed860483f3000c9a18a270ba60dfc12388e7187243d42b981fd07ce07e41f086731a8907e61bf84a90706000c9a18a270ba6276c12388e7187209fc2b990f5091e1a5c752870b206a181c11a81d119d607e45328a6f12f912a647380032686289c1bf89db048e223c5cb838b0952123a473c0032686289c1bf89db048e0e1c631867111cd091e735824693b7359c9d0931a86ff000c9a18a2708fa174c87a85731a2609fc63481fd184a318c1bf83e78d4e19cc1f087c118b50dfe00185d30ae643d44ed9343144e11f46898c6918c60e3c804827f06fe0f841f387fa86ff000c2e9857321ea276c9a18a2708fa344c6348c63071e4024447848f1dd6129451e82e1003a0c3c1bf8d2f017e028460b4c638006174c9a182fd18c531a60018671240e494c3024c63944e09fc87a857303fa30946218c6307c20e6433991e72041318e3b28c5b0f8219cc245869f2916028262dcf311e56106c63f4c438d363b6c785848f894a10142478a3c984b4bb4316819317122fb458a89eb04d6018c62d49db944e344c9a1847d0ba6346c76f823f1e26064c4c845d386a64f9c37c447da146347c1c7425d84ba318c62182571cb90976743825d1c910f9e68a847d19d64c1c18d8d2f1abe33544b3428180a20f9a11ac2352069000e30c80030502174c1868387184a000c14085d313b60c3451eceeb094a10147368a3c93b7014c78187db9aaa40d423e921c8ba7000c14087db0ce20a34182822b003a174a3edc7db05021a7c4ed91e71d4a0e6473649db851a0c14a45822a8fb70a043ed86710d2e1a74146838b0d7e1ae418193bf091e4e7a3edc00305021c2c81a80cb03a648741c5847d0d361f6c736939e8fb70a341818869273d0a0600182f90a9e087411182810f3d174e7cc83fe8503174c7358281118502d635c828c800702d418680030fb6276c612c7e10d4a28f48f34c1786d619f417080d103b233544bd81932245276e9cf8003071e3d3c05a87db061a4d2460b8d5513b5305e51c82e106fe02fc78f89db947a3baa3edc38f0a9e087411186750f3e4aec159848123010a6e95d837f056608d6240921c800702d41a990f50ae63d3c9a482f90702429c17a8003046a1f6c00c801d00a608a40a781fd1a5e1d948f38eeb07fe122c75480cd092a12c41578ec5030a30946348cd513b60a6c60b897b12f248ec4b347db8fb602d417c83530ae643d47a793491a2e39f43388ea50d3d345e3ed80b5061a345c3388f1d0d3d345e05a87db05f23d3c001830d045628f410291e90d6e1d948f383ff0d3e12c438485888fb702d417c830d0d361a743ed90211dd61ad46ea8a3c80cb345c6a382bd00c9351e9d88eec816b3d3c68d82a51a8e0e441c68317214e3c246af86b90df215cc87a8cd512f625e44b58967032602d27a7c04f025e009c20183130622013c09782a5051a19c47368c6b204139f678184c91cfa07f278fc6711cda1f846aa847d25013c768f386151d393aa67548c4e9e1711f41f04f05809e080c3608cad0bb208aa754ce9f081e3aa2237ce4319de0a2c73d42ed88de45f2032c0df04ae0bb486f80649d8b0b0c16582c91d893c0e91a83e69ddf426c7f7838a9cfb3cc4649840f273e3cf2739c027003a04ba4b8c40f1dd63cf24b6c58306d226521d7ccd50eda25b44b883af12dd39ae06080cb03e934961b389949a372a441818df2853b0a748f84b6186061b941a1837d06061b945b04d17806200bc0004c6d80a2014c18e4c6998d2103c20d8d1a98d3349420a8d1687b731b41ed841b081a31a21edcc71081e3c1a1e3c50d078e0f6a1acc34d06b249ca72fc9170c320c72729c9a5062d393e09a8aba9c5b2f5c09a8b489c27033c831432b83c23c0c1954df3862a0c5c6e9c04f1ef1325e26c8839192d31b67888c6d082a3c126e7c1351b392e5e5cb831c9b870ed42f64a0f941e167c57a4db996da167c5174dab89c2360c1cd858e8157232c0558466977316545dc45ed903a1fe42f686af09f9150e2a1867a856b022404282b48c73254431c8f2e813f173c73a809f1c7d36862d093f69b33197c56c43dfa5ce3d3c1ef92728a0b087428243db87b60c5a6c1c4e125423ffa6adc3ab1f553526330865f132d266e2a4899a92e715244b94799844a0f4c3cc4d35809e4072681c2691e5d33fe3308e1299fb175472d4a6f826a29ba67bc89f11920f2c3214ccb930e19ec4c248938466224a654d26f02563c7444f4c7b842a2b625dcc59717711d6e3ad831a97a30fb49424231920a19e42ff86bd0461253e330865f1599027e10983ab013d06c60a8894f26be06c2118d2172511089e4828231044d2f2e33093e0917b3cdc571479991e61e6409f86bd00d91c5606a871487b71afc1ed47df8baa2f42168c2d10fbd187e2a888bc8993132430f44f98c5213e25e3c0d5195108e611c90ea89ef232427b44e5919213922f0c5e11f812eb62d48fa297571b0c6e14ba98d8a)))) (q (q (ReplayFast.packedGroup 6 0xc2a792390e12434212bc00b027e3e6482a800306260c342a784df1f3233f482a9237076104fe0058003061a04fc67e83c725a904fe1e3800b0626000c09f82570cea4b4212bd2390e124b4209fc00300160c349f586e3027e4dd48c69462827f002c189800309be04fa032c3e11fda0e0c3198ba70f5e442c22582af03fa3aa403282571a8d0f7e33486a6855f313c2478c1b18ee287c4d3811b166901961578ea907be01942468157079629f21efc48f18ee29f21e3c353078e0cf42bb800b069a0f7c114919d21d90f7e1f083df20da13247558c931de2389479843df8bba305a1edceb7087a00aa1e3c00300160c341ac83c70cd64bd41f58cbf1b3d0f2e6b88d6d1ad50f1e005830d06264fac1e386b507962d74603866f14724a04353864b1e850f2e35a8c3e878f002c1a68313078e19bc96f8da325021a9c05f8c3a878f48dc23343598bba396a123c099048e104c2058c8e848f320420c8f2c80c71af42ec87df203e0c6a005c82306a6002c18d86bf060e018c2bb82471f324ce482a83590763516428b4237846e0f7a123c247071e002c1a980630aee0c6c6af83598a1211d46d5424786a6018c2bb800b06361afc09fc517069a0e3c38486a714724874960406380160c6c182830706a60d340018063067a290c09f83b11cd63e64885824726b209742d681d518b2387c13c8ceb14ca29ac53b835914d10ec6001834d06a6002c18d830700c60cf4521838f0d721afc1c1900527724d64697825d0b5a26444bf898513060d663688fac827f0cf41f0813f048e0e3c12e8f9922161f0482a8c7f1ade3cac78d8dc11d3e03840ab8806827f0f8435c86bf0706357c9dc876d04ba1f02031c8cb00174fac1a98003001639ac7cc905500c615dc285812d11e6137c09f82c98dc60fec7f2874480c7002c7cc90550f160d348468e6b07060d4c031833d144e4c1c123825d0592387c138827b19d629b4535913514d10b2612e87c118fe34647d28f2b1e3637047738e9f00ae01f416481c906424d0453d8a7d150e13e4540406380163e6482a8e6b27d6000c26f88f3025a018c6c28b97057b1444384860280c704b44798003061e4fac1a6902b049a30e4031850f027f11d493d406386a60d340fe80990aba156c4c8400b869a0e3c0058ff30f0d002e1a980630aee04b4479850b0006137c87d838f061e4fac385923d06b2131c2648c390cb60e3c69d8475152a34ec0058d8d0d49002e61c84b7001625944c5898f131a26144be859f01220ec2005cc39027e4004005413f93e229c45358a7514ee167c0f5878f0edd018e1c790cd06a60d340018063067a289c983824704ba0f1c02480a905060af43e087df027d0af66e08c7f1d3e3b9c15e8e2e878f0d4c19e825d260e433400183c70f821f7c30043c79b8231fc74f8ee71c5e3e9415ece71057a056c5ce4063825a000c1c790cd00c61f7c965435985ba4e52031c4df0b4225a4288400380c6000c48b807712a607cc72b42af9b9a380c61342ab841a0f8471a918d02562eb481b851280d31754034409998b60264206840f1925026664684151e79018e00180990aea0d4c0318cf72429018e0318003013215d42b7820d06a6232493783c70f3e48da106c5a90b560f8204cc06300060264477820d02562eb46058512841b000c47780630ff60f8204cc7db00c7018c001857506a6227c2b74063800623bc0318d4d013208349b48ba716c2100a106c3cb0006500c031870b1a9a23bc04781fd07b619cc1ac40998796000ca018063113e43d438586731a9a11d44779343062a07f4182809918b643d43e08edf10ba0aaa031c0030796500c477834d00c60c4c77190f50f3e2e9c0fe887f1dd6479c1ff8c5b11ce12c420a8381055d018e1a680030796500c47784751f561c2c3cf867303fa018c18d86bf0d720c14106809921ea316c3e0885d184a0aae85186a4813319cc9cf88730d2e030443440638006500c7d583cb08ea23bc1a6879f0e1607f49f5812921ea1d94339835918b61f0442e86a5258e0aac61290a3005221fc04c862d00c521767ae941718490f2e2d2800286b32bc4439400387960d4c2ba83cb06b20c4c465800286b3000c1e5885d27d60d4c2ba8359142231442898c6387322692123c24708f9314642e87db8e120e643ed4c43a63a30a242ec00307960d4c42e4c178d161dac8268dd69817138c029857b07c90d662bd801b005246341ac8b978a1e355254fc9911c9e2a1a54aca9514d22a7c4fb859f12e30da4648487f9e6225c4649458190fe094c4ec44c7898e04b42c0406395822f244f580630fd129be2cf84c0947b30a41908c5094231afc27189a50635276e6aa84a891cf479c3524619a14e42121e5cd4d00060f2c9a18315063a0c14047812d0ae60e641e580031c16174c2ba43cb800615ec6a6861900a648dc6aa82210796143c2b99349011d1866001861910bb15d470547db9dd6479c34f46198dfe353400186f90d721ad418b850d1baa2e9c45484028ae74a1472944a987b607f2247cc7f18161164646415f9d26057c6ce43e7a92e43f406a8d0a86ff186403b9343018202fc17e80f11bc1000e001847506fe123c51c437f86fe000c83093430cd20be41f3869f16563a921f3ca272146310a1bfc00308ea19a41bf8a390d4e1a2c9cf437f80060be417a83e7069a) (q (ReplayFast.packedGroup 6 0x123e2478bec87cb1aec2f183e50a2d15865c98c2f16cd15762a98bda8ab715c45c8453b8d560b22294ca090b3a2b6a244c6cd0da21222289c4e10b4204ac5b2420f841e46f43318ad88a2316644b3450f8e42296227cd3630b623b82279c11b148913262cc897a898f2e244f58b5719322f8a1e5c3cb0fd2055c3e342af855e310c60e44a98306045a247cb8904d62c52246c84b0aae371c41084f288fb178c3408286887b1b5c38887b710ed100e20186630cca2bd2201cb030cce2ed21fec5c711c6237a1fbc59321e2290a1d7cb8325d22c3a1c1c66528410bb62c585910e120bb48d98e6e87034fb429c81f886ff16bc5f3433b8d7a1afc2b082bc85931b148b742ab8cd2341432842a98d7a0a1c942429b9266250429f894c85172af41c4428788863c6212bcb8706ca2c4a123d15d0b1507661438e8082b727b42a98bdc80c7293c1b48b0480ab31c4713815b1b65002e1b4836512d5000e1bf805511de002c02a8063269207f49a183f903b2000a0fecf530f3d000e03180030dce0fe4181805500164d240919343227a3c14298834683b30084115406380aa002c031879f05f20a9415d81ab118607c49a5407391aa0874111869080c70154477808f00aa002c031838b072207cc709803f0d423564352406380aa002c001807303b20bf4123831702523c0c45081fd00c621cc2d58eda848f002c02a808f00e60c445d392850096091c06686b90d7e18cc0ec800302960ff4450857725f5091e7db8005127908361b29049254907fe6998dac83b301540058ca880e7023c02a800b000649bc18a88d50d720bd417e83f707f601cc49e837303c24d6437c857683af227409f41c386060a32064cac50fde28d202ac82300aa002c450800280ab002c001805505f20bf40e1934326920fe418186e7019215dc6f9828d0fbe409a064c6e70606137c492812704063c1411580c90ce233f42eb84d521a1070e02a82fd0016070c066888d0386033445780548387070c02a82f9011e0bf417a800b0006034473181d7062e07641c685771d864d620ecc1e10aee4d620ebc05500160be417a82fd011e034473181c3000607641c685770f9a073c7619359051a4b647b381d70b21076602a82f505fa0be404780d1000607840ec93e909ce0e840eb8f97270d070e02a800b038603347cc8f9a8387015400581ff05f2023c0e183170d7a08346ea800b095108366368d3883af075c8b941c380aa002c17c82f505fa023c0688e63000607fc106838d1d86070c26f93591f0a14ec18a8f97174e0e646ea420d80aa0be417a82fd011e083406841c38386142c4ed420d83b207847ff41ff80aa0bf490e81f500aa48740058f9a80ab002c1c5839103a607d405e800300aa4d0c9a483f906061b9c0ff8f79028e0cec26f93bd074a32b20ffc6e7068e07fc3d48e9d0c264a8a02ac00b0716039c1c8400b80163efc02a406380c615dc12340999af62cc46494055801623bc0058055041a0f8400182ab08ea14948b98d2c80ab002c02a8353000615dc031c4df185501560058353069a000c7e58055067a02640fe405590e6002c9f5834d15e1002e411800a8073089435e93b48017018c01c800b06a601542fd870b0a1215da02ac03900c6015400541c38a1a4c1a02ad2cb1aaa1af42ec850926060c6a01cc00b00c64fac0018055061a08a4110829b0a524d5474e85f71c0e32fc34f400b80c6002c16483e10a121c2c01c82a9246d00e600582f90016018c16483e10a1a0c6c35c8381000614ac8c692d9114a1af41a6838708fa142426f93750a7a0d4c23a80bb22e6186c9f184c90386095c01c828b075e100c4bf428b92ea259c4bc896519fe25ea01ccd9b1b2630a46988d89198e00e406e8ddf0919095e12b82af188a0e0c1458c5c8593002c17c800b069a015484d830d0006018c21e93eb0c662e9c29485230a5614949aa82030591100e4ec832119bd0b261648cbf0bce19a434f42c987020e1ca0483fd0f9245cc7db869f03c61c249f1405580160be4031800b05fa029c00185230a4a01541f583531a5a15da02ad3eb06a6000c2bb88f3059204b402a4063a7d6000c201848f098e018c1868229044217ec14d918b0d3d018e201834d000619c403144c7891e100c00593eb069a000c76d870900c60c34114822105363dc2031c5ff1c36018a247c43d00064fac1a68403091e0c341108229053619c46ea869f0bb232fa247c6012412018a246c103201d100e0058353069a123420188cb07c1100e0fe8403048d12369f5848d07c24634631448d887a0d341a9824703f910f6005840381f621ca1e3c36901224a421d8ca4514922834525923b143d0ebe2c08bfc855f0abc6a7438398f230a460e8c0d186e28f442242af82c2056c698400b9046002a123c24701321074208841718f9095e000931d198d04fe2ee83da80cb262c66589908017002c1898353069a0f1c09f82571f3241543f08f9920aa39ac19e85770a9e019212bc353027e15dc19e83c700160c4c1a6825720da4b542648e3d192635ec7788eab02c2357212bc00b061a4fac00182570452088414dc5d507b5095e1a9813f078e002c189834d04ae0e3c10e854f263619d43cf86930535095e8d2863307c20cf42bb838f1fde40146978ecd075d04fe09f8f9920aa1f8412b800b027e3e6482a83c70626) (ReplayFast.packedGroup 6 0x2ce2117c371045d0af600186c315860d24086820f109a0ebc30e842f098e0af41fa8a82857b1b0c38387c30e4a391436583711ebe0af47b744c787ea242a217c00307ea242c8278a82875f1b0c38387c30e4a213472286cb151e2a044ff837127923d7c82782bd8b5a0af21a4c0030e02164c1a4851520f60eac1fa892715310d466dc877b209e132a117d09710a21ecc42987bd2246393425086cb0c6e3a241808f2f064609a41178dd706a2251a1adc3f516220d463338bc486772db43338ade857b14f433e851b06020c8c192822d0c1204c41ad8ea70ab22ac2107ce390495043636590971d8e214c12591bd0cc629aa057c0a9015e0af4107810d0d961bbc429833b075e0ec464883511d121d721d8c2f31d1216e21d7c7f9000641849018263240a0c6c1d5811922990cee365810d0dde21644158853015202bc15e820f0d8641841088a43107a0bcc51988930b710af600186e30baa217421790270635084645e8f371b31083e1a48ac3021a000c36586c30dde3244429906104c64814901831b075604647f88559114904368308014815f000c26f83d311e635042b283f5057a0cec35a82108153083c08683b1015203245d58e4b0cb221943ff850f0d7a0bfc35f80c91756392c32c88650ffe1c1c3e187252496230c40383711e5e420c7ee8f6f064a131c134816f0b5a19f49bb858b065a1c240578653075d143e51a8b7d170622244df43b1821a083c72580c907621b144f58b5717c61c845c443b1a38a213443288150762413c2878b51061e26ba1d8ca35137e2e0c187c54b23c5092e53886671549083e054810d0496083c28986cb061e14a42ef83b124b246d492e43b18762290c62943b18c562dd433d83b08a53144c1a48ac31d8e177c00a45138bbe4662107c2ff041e0c3c289875d06920d447068e89042a14a2289c6cb0a262dd445082f28a27314c763861d0a990c3e554877b11763912107c6cb0e061c04201832d0de2214c18786631c72199410787db15f60c9e7448acc861f1bc442d881528460c3c71b91e316950c3ea1186f110a21ecc7a48701061e1e3c08d8326861f2a3c6f68ab68497092c0548003060a05f45738466849702a40868003060a05f4183814f0496119c18786cb05ba144c38282f315522b0c2dc8e0d04661db410a8d9d0d2e04d47448adc8a271b2c2838acb06c6470c2b0904f0c56482a283cec718a6490c31586aa85bb196c5ff410d8152098c00140a985ba144c2b7865901920064054831b0232041c2838003020e0434084865901920064013906123da481c457832d05da15c42d685c70bce12dc436456f8d96144c16e80270636046408686930d5a177c32585930add22be84e8f7d207e42440608de08d5b144c16e8019004e0c6c34988d90dd21ab2450cac30b72249c7068e89076a31ea356c0030ae22282349d061002a04643658d55240a164c1d5832d0dda214c3fc84ff16ea480c356451391e60b7616e831b0a2622bc32c80c9277604640a792070a0f392c283832d17561c1c349872511851a4e7dc85570d262f8a461c9df17ae2ca45a448af8a260c6c16e86cb023204bc001842f0bbe00543258a4106921dec73a91b51d0a283a325c0150dde214c8cc8ec716ea2aa45618dc30761177e2ee8dd725be2112289c31b0b42144c385866922e5143e4bd850f144915862cb8e048a0f2c9451a89bf17122e0c5728b73152604d410a809119710b7618d86e905ba141c5af8003025e39cc02185711239141e374831b05ba22bc00142dd825a177c6bb856084e311d42838e54842304b46c2800307a609c436082dd1e82084413e92c72002192a457ca2711c24812280cd4b0a0230fa0ebc66f03ad22966a4898e9143228448e46cd8d9a47ca450c06f01862e62355c6ab1322152c55d489f940a2aac0488a76913b4daca4986548f5b080c63a45058f5a4802052c5a5030202921eac8c90256301c1ea83c30a0a00aa446c5970b2a2bd243fcb1106ca2e12153c04b054d21ce2af8e0890d341e49a942398c6623ca059c003025608e42d484e50aca02ca430c90b14f22a3c368885e8a0308e467b84e521d60c34280485f951a21845454489891223323b0d183267512262448ec68903157ca1442438abe090a179ca1b06ca2e5216cc67501820bcc16c82b10566120435146938d262f5a356c6c30fa234843b086ad0d9e1b4427d8b4090bb10bc52943b187620da41b38ad890933b74186825c908b09e474d8a26901b0854164480796a2289444489ae8ff700545aa8b470c3e2cf2242c2f90cea000c1128ca11c3e121430247e9849641b49db47df8abe25ca3edc6c30cf61bb45518aa710a6136442447c7937232544d947c1876a3bea193ca5b14aa0c9c4ba457380da0c5410e85728f6f157c2a489b68f5f2bcc88e47a9961e02445e1478f8de2214c3fc8d7f0f1e2c2c57b862b19291e3e332866717791dbe11086728edb490c10a86cd8abe266a355c55f0a92262234bc96d12cd0b76839824d05ba192a349c3b517851a065748abb0a7e2ad2339cd851019192e735838e8c5b43b400a40b3844208a467c8f4107a602ca309c5a507ea217a301c59914c518065ef859d14c517de2cc8a188bcf1b1c5f98e2d13bd060e0c18eb48b8f12c464e458194c2167c5e6456f96ca112c90680cd08f6162a28bc6c521b9))) (q (ReplayFast.packedGroup 6 0x27e45658a6b069225c2031c06300be090c10e82230f46000c31581d71b5e216c40a862b0c3a00542a785ed096e263455885131401075e00a86eb14761a0454281d68487018c315861d002a090c10788f50a1d090e00180630c562b2c314861d0cc614a4368862b0c3a1bac722850707ea2ec2031c0630ade090a2fac2f90cea08742a7931b165a2932121c67500be198c10986cb212e3d14429885b0b9e207440a91e10bea0ed45ff8a510a9e277425b82428adf11d42c9866300be084c84b8c911c1a214c40e85f5076a16842b785ed8d164c6a031c06300be198c10986cb1e8a173c8f08a331921018e23a85930cd2017c1098663212e32447068853103a17d41da8bff041e018a2f3ca47268e2dba2efcafb06d2291a2a2c05f04261b2c2a28f5906d2173c57e45db85c626c22b7ca4f06ce2de22b0c8271bf2206a2a6c43504d2195a2a1c6cf0a8513f61da84fc8a8b1b2c52489f9236a283229dc5dd253114a653d8a8307ea432c53f45158b32291a289c1eb25c9138e08c85ec89bb188464144c78b42360a118c22504610a1e2f182868883138c3dc433f88823f82185c6bf1da1050e185814286131b1442343058daa327a11dc545067d08be2d0823a81530c246fb4033882a00ca02fc0a9007208bc18284c7002a000c5a2805f26361a2c51d44c7807218ac30e801526861b0c565931b0cfa1a2c4858a01154e2a0c33193c8890313745e0445f8a92157c4f2430581520c1498d8d3b1ace19f416d912306d6438c3c5875a860b02a417c86750d4234ec6b382730cfa1a343268deb224616b41b590e301d61e2c66b831b0d7e1642117c0a9007208bc0018305168a0a5c02fc05f00290c1605487a301520054012803905f2359c69d931b26de09d439e867d25e228ec61c8f4d12160dc4540422fa68608bc001803916722a9484b88511e922db47448ded178a0fd45de422f845e1e8c054422f815208bc05480391a760a5c02f8305063606b43cf43059a7619d41828e111a25017e33a914b1a7611d4708805f1bca438a117c03905f2359c69d826926de023439e822f090200e4381865f08be2972117cd3b0e7a02346b3936f04d20be401c822f0903120461c89fe8903359c9b782f900724d1461c8a8e845f00e4381845f13fe288c1178a2e88bf00e43ce909710a61ef43b884811e5e2d0c22f89aa890300e43ce877116ee15443e3845f82360e0e0f5819e867714ec76340fd8b360ed493b867a81534d0c05480fd002a083e2ee8dd70cd24b7c5ff88eb108903f6001820f01f904363348bfe81fb02a407e833b152e00e400186cb021a144c1b2885e867703f454b803914e204341b28a8e81fb023c00180a9212e214c3de833b098e0e0c22f8b35139a157c240859316d2045407e84e71765120684b885320ca2da222fd09710a6207426388b50cca1b2c8da82150f4212043828bb908be388414c4481a12e214c26386cb236a1204832842f16f5120610a80030dd6290c260848114a22cac2128e788707425c429881d116a0ed41c18595030e425c429906507ea13745b544c7811e1bac9a984c7159e26641c18adb11ca04542d686131601131e37593530d9619ec566899707062b6447281150b5a184c57b433b811e02a401c879d0a2a0cec20184c719210cee054808f0a2a00e43ce83830a522ce419d8c9106ca2db2294c187000602a401c866719220d941fa84dd16fd145601c82970dd62b444ce838315be239408a85ad0c262c2a19dc703233208bc19d451394d629b4365867b07ea497a287ca710c3a29ca107c08f16760e0a054c20f0dd6000c0478b3b01510ec623a9198841f00e436183b1002a19a438585930a1e083c51d8e451b5e214c289861d154e29cc60085a51401144e53883651215143e00a86690e16164c01c862b0c4a2c445e28bd913d2199c2ac887f1c890ec636583b11f1600e42878a97212e214c289906510c1144e535867b14d9143e01c8a97021a29c41b288608763425c429881d00721bac1d8829710d20cda1d8d09710a60ec4287881d0a262c145bc8ce320c9144e83c8acf1d122b6a287d09710a6325440e850f19c62bec8328b6e8a1f41e41938ad8898f0d945bb43b180721e740478383075e122484b8859105621fc1d883651642224c12b842f8cd223aa1d8cad11d122b7a1d7c65b11d5092e1a4824a81db03b482d80a70d4a0f7c65b43838dd602a21b1d4230706507a12fc14704bd0d6e8f08a49268e2dc215eca1d1196382c1cd8b92815f167c2344039815e241415e835b007202ba1adc0af0636000c69d8ca10fe61e1a15ec2bd259502be0579204857b1af42ec85db0d3102be9a180af011e000c1eb83c5250a0c6c0918d85259502be9a1808f0dd602a43f98002815302a405782bc86a3198c3328acc8693198c3328a6a857b000c15e83490c561894554835b075e0d444288362875f1b0c41e885306c7000c1fa88fb13d10d2615e800306920d8c1d783f507610ebe84b8853103a0ebc5ba842f15b232542ac8994885f0da445a83b514510ebe381909710a62074001856507ea16e46fd83ab1c150d8e1a4909710a61ef436583af1d8e15841b186cb1d8e164c84b88530f7a0dc48418e4d02de3cca1d7d1990cc6199456c8acd1e5e3a241348dd715f50d2684b88510d962aa41a88ec723320cec1178ad10cce) (q (ReplayFast.packedGroup 6 0xb5e1a786e100061f94454851305ad14ce2d7875f1b7912be35d86bd022d12a60f585990b9111a62288d0c87ef07ac3ca43e783c234f2191c6d7064649a47e64387844a00e2161c67f0cba15820f1c3710db105161b8863e801b18a400687e081772b943338b72801b19c40068671028a17fc05d81458ce2458435d85d7241a0bb205dc67122c218a40458dd500a6194c257844b0c962ffc59588f71f6e0fdc05d86290ce2458415381b908123c9c7508d2301163e8423481451f1a0b0a0a2c38703c605147b242c398ce3bf475d8e8b1a0e3be4161802f09320f9a234c6711fc50fde595867112463f8a05dc08b0ce245843148dd50756014c329867d0c9623ac5ff84af08960fdc05d857d165623dc6508fb71eca098c3a2854f1e4e0b5415384351f4214cc254917b24920d4c0f2913f062e046431582f30cda195433d84ff0ffa20043f3877708d2067c3338a068cf728845a0819f0ee246a232ac65514420244567465589fe1fe440892e508ba155a315c3710cf61954315809116d60ec45b4462b95ba0ec456d44a99e4e0eac10982e30dd205140f184a903ca0e1c08c862b1afa2eba315c2f30c5628845a48acf166a1b0c4d8462b89fe20043ff877710b636bc5128ad522e22cfa299c53d193a45e431585331352154c5a4462b86e221cc66e862a8cf732f41908cee8cdb2cdc1d88b348cb324dc56a4657829a248c0a54655945a0ec451546538ce218a434f464b8af23552314c64b0ce218a420f90ec8c9719c431490ed0bae2b5c9fe462b86e226fa314d17d23de4792309c50f21c516762279413072a36922b4d0ed22e501d62ce856900ee01d405f801902950f7e1ef927a8c1f009407e460d82564d2407e4279840209e475092c90d1e19a4350446b8cea0be41598d67223a19542398b2c811b198c1da8ddd0426153c98d8d671a7612dc33e8269011a489c707846a8beb14fc2d7859509b236f4926887510f21fe440a9219120517c610a8a868bcf268413589be8a6f18842e6860e8a6726a44d7452f8a5e14dc101452d8a6614b410145df8bba4b6a2d5c23f130516760a78151003202fc037456f9a5e34a42b78c3502c6307a2b7cd29181e304a2aac9650b3a261a1d6c0bf07590f0635b83c08a8b00948914529811239944b1425f9fae013c110825f12b914569a1820503f9144e2b58fd484bf1aec2ec86e724fe097c015450f8aaa0ac2283d36b1a5913e6855892c89d3175c3a144dd8bfa17fc02989d687530eac28b42718dca0ea2102cd4d26d107f69a4814703fa4d0c1fc822b174e0814491414786061b9c1a381472692000c1fc8df304e2159477482bc86830d04819838c89a328141b38a9286871b1460442d786060d0c7eb82d7043a09ba25ec7a51f8a0c3a248c6d30daa2ae2246c5af0daa45d441d8fdc868b1b142464343860612441a183190c664adc7f48fe7068a032c0a64491860609bc7eb8129024644f495b43438f9a0b5e16b92b309d24ada16bc34506860b5c6024481930a0ed44c34463934207ac50c43d1a4aa1c4a04ec3d1013a23fa221c37d09a10f0635d86bf08c50ede362859b0f810ec65768dbc875f168427082468017002c6928966875346bc08392b682830f040a0435b8dce0c0c18a821d1fae39cc6f983a91fd20d1a1a5c5390f5d0cee95d90ff0685090e60a8cc283031aec6bb81811899050633685ab092212f4221807281fb018c07e842f002903f603180fd0a7a4d5c07e814100be084c12186631c1a0d2a0a0c00310e626a40a0895081fb000c03180fd09ee2d1436586ed10a620741d785a909c22cba07ec063085e018c7df805f0426000c07e833b06a319d4475433ba12e214c40e86cb1eae2ee42f49199104e32441fa833a81fb17a40318fbf00be084c0c386cb0dda214c40e87f91c7e1fec07e8b2717aa326c5bd40fd81fa12021a5c6eb00060cb41fa833686933db411f406589ce019219dcb8b06ca2c5a16fd0190719090e375855f05bd075e332880c82db166464841418cfa46aa031c82300c501963a18e1d0cfa49aa031c5e900c6075c032861d0c5600542f68aa680cb050402f821300ca1c0c2f480630d8a1b2c84b8f5910a6173c1ad414183ae017c10980650e06383438285e900c61b1484b88530bda179a032c05f0426019419d859308ea090a032c1d700be17d40eb85ed00ca1e8c0eb406580ca17a484b800303ae0a0c031816d02820d2c1a48bb68697425c42d881510a61fe43b8870108120a0c2a884f90692274c08d81eb09fe067c2e480db00c342bc030434990b220ac2e681330c19050684b885b102a214c3fc87710e02269c4d48b3502363f7c18781eb03320d2c27f85b3033e1724082814110ae01820b6ca1f148e3a245144065a12e216c40a872310a61dc440e86cb0e0217a4001840900be075c14186eb0426018c4fc8aa7154217342a885f100ca0edc08d81eb033e05b42e480db20d601820ebc5e900c6075c30e862b002a083c55341d78bd2018c0eb805f042617a48cc82430a8a0cea121c05f042644148f041d78bd2083c031824303ae0d2402f82131922383428a43498b420ec2121c05f04261c0c70685de83af290c03181d700be084c84b8c9110b2216c332835108061e444158815141a236c46e8afb0aa2137411984f90d0e42e413380df06c61ec42d98fde83af) (ReplayFast.packedGroup 6 0xe5a22dc0c3018202f4745848519de116c70b80f11d863a0c15f85251d2614840e485351b391486625802f00ae01f40c7826101a6205c87e872918be35a40b283111aa5116e077845b1d2112160778e9101d6117670b845b8a4a10762e08e92831f1214749818f19de03ac20bc5611c2d063e0c780bd0186105c060857d1c2e3b0c741852118961214749826101de3a4422d8d691f661ccc141828f05121fd47218e7b230e347474c864d083a125c747445b882e148462584851d2602fc0af816519d2354a0c7c0bd0186105c060857d1c2e3b0c7418521189601f402b85ad04c203bc74880d317ea1134228845b08ba11647478e8d07364d942c286371bde15e474c849b058216046b487290fb2205c34481c50da63f74148818f109d16062908c4b090a3a4c05e815f02ca354c0288581020e35da2bcc44d082e03bc74884511d1e116474693650af219143854581817e02f402881070cad15f62428e930ac303bc293c5c11d2114862428e9301de3a4407885138b82385a173ce1705ce312a242c4170a4a2ccc20bc0ef1d22030c05f80c11d2a12642df8e1701e2316407b8c4b19de3a0c20b841d84c203bc74880d31b92103220bc0bf0182030c0778e911d2a16fc70b8c5919de16ec749844d08a211647478e8d22e630cc72c8d7c882b41c4206cd8b1ac909860778e9104c23a4c1e8c4171d2d09860778e911d2e106c2068c4b1d1a03c40ded0951c2e03ee2df8e9481f34b4c74640ef81f603bc07a8e8319de312c28980f91b16386207cc51304c23a6407a8c4b01f2385c0778cef01a602f41e88409037a070474985271aa610542868f7107324e0402886150c223b4c2918484882b3a3420a8e968383107474b41bd838206f42908e951b3a3a4c209852da6623a321e8c72b0e6e03d462580f91c2e03bc67780fb1d0603041e88d530322376c3e28bc71c860a0c74d8e7a87a30f442b044cf9f66025c14182891c86329473d43d18a5a03d407c80fb099e1d9463283d0899f0e84398871f04c23a6407a80ef19de03ec74184cf18ca3ae46dd8e7a8ac31cac39b80f5189603bc67780fb1d063a3c001841f18ca3a3422a87671b4e025c14182890bd2390c69a8e7a87a33a4c70b85ab0a6a0f42296c0f91c2e098474c852101a603bc67785130a4e354c397877f017e07bc0c3818b08f637ba293c72f0efe06440f74521838206fc0de8e951d1636742938dca8a2b16146f7451381ea312c07c8e17017e059c5fc81611d2631846a942e797f20584293902f1aa509861738e9304c23a542928b3284c3098474680fb1d0603d4625805701de33bc07c8e170942070462b90710f063a5a173c2611d1a03ec74182c101ea312c02b80ef19de00bc03e80f91c2e034c20982510e520b9c74a84a10382205a173c0d301f603d40778cef01f2385c1308e8d189600bc209825105ce1cac39b81671d0603042898def03161c545e380930e9e3a3c73d82831aa63474027864f0c8e17f480e45138e561cdc39482611d1a03ec74182c101ea312c02b80ef19de00bc03e80f91c2e034c28a8ba3102e3a2c0de8d9d021e148422a85128a434e0c04a4515893e144e2c28e8e890b499c65642e78e621c7c74182c11c860a3c62f82e684c303ec74182c101ea312c0778cef005e01f407c8e1701a6030c05e841f07324e047cb851b090a425429585231d2a36745fc84a1038209847608c5f01fe080c6804485a702107c06183991f2e3dc407d8e83058219f407a8c4b01de33bc017807d01f2385c7498167090a01c46ce8513093e3a3c9a891ee8a2706f428d839901a602f41308ec118be03fc2968d00890b03e470b8e9307a316f474a433ba16e3cba120c48504821bac19d85931aaa1e7407e802507a2214c40e8475152e4f0c5dc42418482208c6c842418b2612146aa83531152338c3f28a0b06760a0c052817f029a2a5c16b82410fd208cc2ca859727b2373c5d944859f7e282a19dc33b1b0222342c9879e87a3425c6c8437f915a49d4015434f9e461484476433b94163efc4464227a4fe400a085c10b1719051e00182270909042e08581470cf20cec242870a8677042c11881478216051c3d18bdc828f042c19d866f0b2a2fac362814716b23f444758bcd14c2198c1b393c9109a19f43dd8d0308d50cee1bf833b17ba2fbc5f5810b0cea0d3c3df887707a20d9c4758a6087a3051c5ac83710dae4fe4797437f86762f745f58bef02160d3c41a81330c790d3e0858675103e3f0c4758bcd0b02023219dc7a30217042c4118bcc82170cec0858a610b322c641b486670122000c4f681eb15ae2fac36283430e0e20443bb830f033e2f9c08c856511950cee5ee86c7021629842cc8b1906d227b408d81eb10462f34333918e82b7219408d81eb1ea1042e58c814716b2000c2178bef171a22c41b8810b17ba1f0c197887b06fe0f42055c00302560cbc055414786762f742ca815b2686051c9a48123069a3e544af85a50e16196c64b8be71be2145219dc9c7028f208c5e69343067608945f586630d8a0d340018b8d14c20d9c4af82bb040a0df41bd8af3223a19f40a3887117cd0cee9a18213269204641a688230b022f345c68a6106ce2c649dd809117e20244333870713621ddc1718fd9033d0a762eb8bfb00050a2e87f830326920d349a18201053a0cec95d86e70515))))) (q (q (q (ReplayFast.packedGroup 6 0x664f189fd13cd001e0698e170032312c079815f03a23a4c0b28d53211a041c38b80d31c2e006462580f31d2605946a9805b02be07440fa81a1035242340038e9106f640f48aa40f3800e3a442128002818b1a6c7414019800e3a4425c80d31c2e00648588d5280333a4c0698e1702b236747c085a5000e3a447b5811901a6385c74981591b3a3e047718019036a0de47ea8427067900660038e91018a120c0698e171c220062062c0d31c2e00640d38d53000e3a440628c4b02ca32d474940c59a9a03a200cc0d31c2e016c0fa90691896015c0038e911a2a3a340698e170372073c0ea81d303a237bc74a8e8b1b3a01fc0ab8d531cee1e2c741844d08e6037c15f8e8f072a12748928438800f001c834800701a6385c0628d53034e016c7bf800701a6385c0628d5321020a0c0d38c4b00323a3401a80e100ae016c6ce8f751d2a3a5c24c81cb03ea073c0e98def1d1601fc0798e8318ca0afc7fd40f3a14e0a7c76f82c52899031662580191d1a103c07080d31c2e055c0b28d9d1d2614ac8548027018a4daca498e8f1d32113c7e492470f5503160698e171896055c6ce81d102ca3a4c2958151022242a400183c1000e021425b805b07e6050c3e480619d921a9200cc00701a6385c02d80191aa6055c0b28d9d1d2607442958421212a054496783c10eca164200cc399034e42040fa81d102be10842868fb10501001e0308e8d0032367400380c5019a03cc625815f02ae354c028850d0732108461982811f2e100429185d50e8903ce0308e8d005f016ca1f4007803236740308e8d01a6385c0038e9302be05646258d530846417a003c02f01a6385c00c8d9d00b601847468cf51896055c6a983851d16016467780db03ea061c0d089211bde041484a8e950932001c7288e8f1cf6191c16782a104f900660698e17003240cc6a98cef259e37bc0c681d1029a03fc0308e8d01e6108421181631d2503ce03887651d2a001c747401981a6385c0e880611d1a016c079814b202e00646a9852b1d2605948948c4a81e703cc9a4416382ca312a079c0611d1a00bc0698e171a7e03cc1ce839f254d03ce0288385044d00be02d80611d1a50fc625802f012f106c74b402f812e061c677805b00c23a34a1f8c4b005e3a0c0798e4318be451485e945081e7025c0c38cef00b60184746943f18963a0c02981631d1e022c1cd840d0e561cdc5e380f31cf5058e04b818719de016c0308e8d287e312c0178451092e0222079c2010d21025e74b805b00c23a34a1f8c4b1d0633bc06d80d31c2e498c04b841b081a27dc39887330e3e1fd47ba8e950932131404882ee812f018474684211896034c70b8e9302be05942dd8d531d2a03cc819408981b642bc04a406180b60184204840f00ee312a030ccef08b20eac25b80d31c2e058c04b8061070a0222030c0d31c2e03ac22c80db03160a0c030418b81a6385c075845901b6062c0c390af1e51062e0698e1701d6312c22c80db098a1fc43fa90711aca034c70b83851d16312c02b807d222e06e43a582c504f23b7a044ce8b010e02240458def1cf6122c1ab8908812f058c6258e8319de105422c87390fba1fc441f80971b6a0a0c1448e431d3239ec1008ca505b609ec74786370875058e6778163008a010c7218d531d2e17ac07784590076062c3ea8429077e13d4749418b81a6385c39c8f2902cf061c0c683311bdd05568548d9c81d7126c24c8e9925fa3a52069c05b01a6312c0758d9d02aa40fc6a9416380b601ba0aec4590e7d03ae0698c4b00b603ac6a981631d2643e48678e9501de10c405f40f1a0d233ba077c05b00ed03ae0698c4b00b640fa069c1e500ba05840b38bf91aa63a4c08382e71d2a034c2958335029a09c40668405084a02fa069c05d03ca059c74981611aa62fe40838303066902fe2df8e9080b702fc0c786bf01de3a4402d80d31bde162c38485a301d633bc0c5818d1c2e354c07880f71d060574027805118be390c15b8e8d051e1164535415d831e016c0698def01d633bc0c68d53017e3ffc0c386bd0d72409a069c18f00b6061c1d6405b81de3a4405f8e950932063c13080d301d633bc03e83891c2e03c407b8c4b1d06015c01785bb1d2607340888d9d05ca4e346f7815d0672024c745805b0e690b96017805700fa1da481490710e761d1c6b282e501250ce607b8e8301e2312c0c782611abe05740d0884f02ae354a088c1110a5642a20e6c0bf1d2a03bc74885bb1d26063c0e381cb039a37bc6ce8e8b0672256a1c4c0ef1d2202fc07d40eb81de3a4405f8e9501d616fc70b41f382ee04146ce40bf817e2cca0aec18f0d721afc060845a817f03bc748851b017e3a340ae81f318964f4439487550f9e14d46ce8cab1bde16147e48e8e83e703bc74880f108b905760f980f11c2e149429a8e9302ba36720f9cc4b01e7149429a815e817f105c05c90951d2607cc05f80f301e20e2205fc18f0d721afc13080c3017e030405e8c4b0ac2385c62c8ec319de3a0c632802f252a116e1418289271639ea0f9c535212a3a4c2428c4b02be07ca20bc4170a4a3a4a20bc45b031e14f42428c4b082e059c0af81651c2e0ce48468d52890b063c05e8047073249fc7f9441788b6312c0f9c4170a36063c13080c3017e030462c8cef1ad21ca43aa84851b3a32ac6f781f31abd12160c783390222) (ReplayFast.packedGroup 6 0x49f2021c0131aa6063408187290e56451c39b804302ed05960098d531bde063462580d5000e016c746871d0e9e3a446518e928087004c6a9818d00b6071c0e28e951d1612b42f98ec9008505660098d530312040c0038e9302b2358c62581651d19069e0098d53089a11cc7588cee8343016c81e84a30026354c3b48f7b03423a0c88f82d3138506860dd80070275062e00382d502763a0a0b2c39b008e10b475e41598026354c2e08e91028603742de874f0a5a3a520a1c1bb0026354c0818d9d0286312c06e85410ed205da0a1c0131b3a354c08180071ed63a346b1874d0eaa32ac28d94648277038c0f74077885201da090c2d1004a31944c840b998964f44395900d024102c62088e9680bb00d4128405180f2312a027cf6b18950126a1f8c4a808739ec5e38e8280773a4462584190a563a4a00ccf6b1d19004e003813b081201440588e8d0086004c0c38019089a11cc677803b0286007e6b480d50d6500660288043009233bc00980b11d1a04ec00c8007009e385c0d081a900ba42c437f8e931db637bc2048007189631946b486810e52146c24385350eaa007a02ecedb1a5615a4632805c809f01440218049002604ec0f284251d2616942de8e950b0a06ca024c05100923104688870a8027010c028805b002611cc3c3401380b605646778013009e04ec00380b11d1a01440218019099a15a402ec4811315013e0848def027610240038d690e521d540838d9d1956146c013805d00a2010c2518c651dbe133434d869d0896177c9b5401380ba006400994251dbd004e74b8cef027610240038d690e561e0406a80b11d1a00ec00c812f009e390c4b285eb0436086404880131b7d010e02181651d25010e02180b903be07440798e94817302e467780190086062c0288043094a02e467781a71c2e16f41278e94831701247bc40b99d2e016c00c8043207e02c409d8c4b1d1a3a3c1ca8409000e1c5406a8455030e36fc2f58dd31c85010e74780b11d1a04ec2048e9702ca3a4c05c80490086013c6778c4b1c863b7c2f58da682cb0144212813a81733674028813b003202e428d851d1d2a129c21381650a7a39cc1968f83080d0596625853d1d1e02c474680510032001c0c3871519de31040d2832d241e1bf205cc0510276109c6ce8e8f01623a3409d84090032001c625803501720414394875519560ecc6f741059896001c0358d6918ca3b7c8538cee817302c474680350276102400381870e2a33bc0d381a51c2e37bc79082508163014420f813a80a3006474881051d260594746805103163a542e08e1703aa02c40838f79211a40cc0d081a90dce0c0c137852f20624cfc7c89156816334fc6ce813b1d22059474681051d26170470b80b103163a5425881cf0a3642fa058c409000e02e4058849b092e12ec0758e991d1e3a0c2118e9718ca312c6db872b0e621cdc38f84cf05d242d467741cf83163a540ea81651d1a3a4409d800700b6108c2588c4b1a7e038406882b9182205e46f741cd9d2606d62dd8e9083173a4408285bb1d2505960828e931d22034c0c58e17216205920c7c8571955059602d818b1c2e07547488c4b02ca07d20c5ce91083a0416748805b020a056470b818b01f6006473985250ae222a4437418b800e062c746805b030e1c7467781a5035a058a0c5c42102750416748813b020a10847464105820a42c46254105800e016c02b80e127a21ca43aa914702ca3dd40fa8e95037207440e781d3093236746f78e8b020a3e240bdcd8f06da05ea0b2c007030e069c0b2413b8032485409d41658e3a33ba0b1c6350e15052e86b8e96827704ec00c857682773a4c00c833d0df63a4c00c8546824b146c28e83ff09623a52069c5bb1d29006600c8002803f32ac6ce4019803e3a4c0698e911c160f4c0928423027600641f985c10b76385c85f8e9480333a5c7498007193a171c00c80cd1d2a301428e8d9c82773e0c2e38506824b034c00f8e931d22049402d85c10b76385c7ba8e94824b007c37d80d30276382c1e183d300a23a5c69f8e931d22001c092824307ea0fc40a581631d1e1144677878b0a25058e69f805b22e62a242238d7704ee378c1c0414b93a2275430e89d28277161c00fc0d31d2213c402d850d0a063a3409d85650296113400f8159a07e312a00fc01f000e038401a93d10e561ccc3e987f507720efc1c983951d1e3a5c045936b0f5617ac74c8e4318d61854656413b81a63a4409d844d02b104ee0698e910a1a3a3400f84f1000e016c9828c4b006a4f44394872b0eaa1f4c1dc8011072a3a3c3b293c10a3614ac74a85b30276367200fc05b081e007c62541598a1a3a3402d81588297052c2868e8d01a63a44003805b0aca273c0acc45919de04ac3c3414b81a63a4428d814b0ad610242868e8d0a0613c4003805b0852312c74b80e1006a4f4469f87290e561ccc8a387d30fea056422c844f19de3a3c3c580490f0e0e848b9936b1c2e061c0d281250a7637bc7ff8397037607ca0acc00713aa0efc3d580150c3a3a6434589d28297143474680d31d2213c4003805b003e1d946258e8f081e00d4088d3d1089e0e546c3872a81a7000c08880d31c15050e2138c4a81a7050c281850b0aca034c69641438af6016c25184d5028610947494143822214f470541118af6016c65840f38b7a385a069ca3f1e75)) (q (ReplayFast.packedGroup 6 0x11e39987f5282500ee4a288a90a4a15d200fc5250962109426a83ff128a168c67288a90ad900760098d53003a007c70b803b19de06440088425008e4f0474a4047803e385c01d8cef0026354c0c880110946007402d8425008e05dc3ab873701a5014662580438812254a01dc01d0076149401d801f1c2e00740098d53288a1d942c284291bde2104625403b803e385c01d80fb1d2100ee00e84a30742503421283eb1f2e502200fc01d003e33bc01d8473196900ee0218e8d0116001c02d8e9100a200ec625805701c24f44394914700a612ac9b58e9700f2367403080d1050a335c0dc81d31d2a37bc79c8e8b093205ea030c05b000e022c7488051007612ac9b58e9700f236740218e8d18964f4483880cb1d22312c070805700b6018474581c925ee03ac88f946b1cf50186170806080f307440a8913f11520482029c0131aa603fc080815480a3010c746800700a21ca49e8803b1895014600e87550a4a05dc74a403b81e2007e00e80131aa6007c25c81670021007e00f80431d1a00740038c4b01aa149474a81771f261cbc0a5401fa88a004c00e80431aa600ec6f7818d002212e46258e8d007a001c00f844d02c900ee2c28e950076011e00e84350eca0254044403b803a00ec6ce85851d2a072c0098d5300b201f40218e8d007a016c748801101b6061c24c84ab0eca335c204842905723fdc0824043803a01e40288cee8077043c854401d802600ec67780430082007474684770846011a00ec053030e03646f7801d1d2a071c0098d5302063a4c0038d6321861d32029c03b19de010c020801d1d2a3a4c02d80a308e606d2021c01d1d2a00ec677843500a603cc04b401d9a9a004c6a98e93007633bc00e84771d1a13d401e84731d22102c22680d91bde040c003805b008602840c38d630ea61f5c1df85e902e6004c01d8cef003a11dc746805b1aa603646f78103089a11cc74880430142061c0038e931ac600f420584f50ea61f5c1dc839301162352021c0131aa63a4c0038041017100760098d5301b237bc081803b19de3a4c003805b02b23a3400e80a701d2061c6258d630e9e1d3405690c2803b004c6a981591d1a00f406c8def007633bc749800700b60a0c021801d0082012c9068c4b1c8618dc20988411c2e0a1415c82731cf607ec136879720e24f440338097812e3a42021c1591d1a00ec677805b0146061c0218e1703561e7a021c0131aa63a4c06c8def0206001c6b187510b823a4402181df0285056601d807919dd03660c780d9039903ce62580e100a503662bf803b19de11cc06c879f20b5036601d8cef0b0a3a5474981a301e500ee01d8e17026e3a5428a803b1c2e04dc74a80131aa606440088e930286077c021875102b1010e3be81a0807710d40ae80d91d2a312c749851501aa004c6a9818d0e9e010c01d8e8c82bb0574077c42701dd05760178e8d09563a4c0098d531d22004422c8187031a37bc7c08d9d02ba063e2c28e9482bb036c24c851d036504de2de8e9281b3312c06a8052812f3a4c0098d5300b611cca0688cb012e107c2138e8d1d2e43b462584f501be3a0c1538e43187a17ac557409788e612ac26a40958b5a12ac02d84250eca05dc3ab8737012a025c70b80d3834e135204bd03b196a11cc67780d905ea3a0a04ac3a1095610947cb83eb0eca50247864089884a109c029ce931d1e06d474980131aa6312c018800700b6128c23884d50812019c394872f0eaa1f644058d431b3a32c4251805b09aa102474980131aa63a342b484f522e6232c0798e970c6e022c003805b227e0ae43478e9909421a24303936b0a3628ec2b140498022013c00880131aa600dc003801f1ad2213c226872b201a012474180530d3624442fc841f073212949708f7080930a0c02980131aa600dc00382891cf6407410085fb0bf2047411a827f01fe33ec328404787363aca008ce9101b6004c6a98037000e011c74980491d1a102c27a8f2902ba1ce400881368093011c7498e910026354c01b80491d1e114424b83d1011101260238e931d22034c0238e931d22144c01d805b0092010e04580071ad216140218dee808f3a4404b818f01b6004c6a98037000e10a4292852b1d2a36740bb81010eae1cdc8068f29012a047c746844d09e2011c8ce418f812e3a4406d80131aa600dc21487651d1e114404a87350f9e063c39681bc831f10a43b28e8f1d223f2474640979d22004c6a98037000e312c38e8e8d012e007c2288e8f00a301442108764812f3a4404b8c4a82ef004c6a980070a3614ac8c98d9c80f3016c23b8c2d01160e6c0398f2480a3108428d80131aa6001c01d93c10a563a546ce81cb258a3e4c3978d6919ea312a01dc40900b600ec0bb80508077102402d8e95007601e40c7403b88120e6c255876500b606ec2bf803b09aa3a4201dc51b00b612dc24c803b1b3a130c2df84bf0366385c67781a3185900ee20480130a5600ec711804707c506ee20487650a3612ac02d844d08da11dc7488cef01b612640d98d9d00f200ea0d9c07d0026354c003805b0202072c68492c505721d5c66b87371d62385a0c7cc4b02ee10243b2851b0026354c01880071bde06cc226846d08ee3a4401d8cef01b636740c6818f012906ce1f5839b09561d9478685dd1ffe121c1f0870911ed05de204805b27823a4c20c8e9108da) (q (ReplayFast.packedGroup 6 0xf4c8764061a59a17fa02ec6611921016e2cf86670fa1014e4ea937d12f501463348faf2659013e96e88ce809b17c45ab404986ca212a023c3671095010e3628f8f10ca410410987ff013501061d5862c807b08cc003403b8ce237541d28fe2806f000c9a4834d00d24c7a019c09d03020192018c7e9000d00762e8867f003900be1a680190ab5007e37b84211cd90076330826b0602051200cc3f5002634fc12f4013a0c2481490386711ee20fc48684011a532311a007c00f08464812007c00f194250fa007c3f5008a01bc7d080f521da4ab2004c9ef17be046c531400780b6001c0098d53003a3a3c0048e170032312c01880030812003c746841f07323a440708d3f00ce1cac8068011089a11446778f251966061c0d5804d195e37bc081811f09e20fa410f837e8023001c00c8c4b000610240098d530062003c746841f1d22038403387330fea00749108e8e801f004474980030812004c6a98019189600c40048e17003a3a3c003839509ea04447488e970066390c00f872b1ad201ac0828cef18ca012c007401f8026354c0088e9309ea001c00c8c4b003a3a3c1ca80030062102474b80331c86002470b805b0fa640341dc844d08aa33bc8c28187034601846b140118006102400c8c4b003a3a3c003842508423a440088e8c803300bc00c8e9301de3a4400e8e8f0026354c746803d081613d466d401980b601da008d3d101c2011a007cd511c21002600480bf0006002421281368013007474780131aa63a5400f8e930012125c748800f0022312c01882510e521d5400c8e8d083e01c41cc8d9d024a4c3200cce95003e00747478009092e3a4424f8e99001e3a4c0098d530022312c01882510e5e1dfc39587d30e521e4c05b849500b613d41ca83b9089a115421b8cef108202146f781db1d46034409e8e7b03163a0c0c38cd3230a390a008ce95003e00747478009092e3a440078e930026354c2138f6b1d1a13d400881df0a6a36a47758f83004e33c474b8ba1004a054a008c0131aa63a4c27a801d1d1e001c6ce810112a60174677400f9d2607046258f6b01623a32004c01f1d2600240e08c4b001e00440218cee801f007c74980090382312c00c801f1d2602c4004c0091d32012474581bf003e3a4c74a801d1d1e020c0098d5300b6003c625803101ba0944043872f057e0b143bf8e831d4600dc0ed8cef0b8237bc14f8e9103121d3c86c8e8c801f002474c80491d16007c7498e95003a3a3c0098d5300b6013c0078041057e0b147418ea31f42076c7218def0206062401d8f6b1d2e3a342f5839510860ef43eb8752801f007c7498e95003a3a3c0098d5300a23a440088cef001e3a3427a844f00f1014602c8d9d0a6a3a4c0098d532662109c7758e8d19e213d448f404f81ca038c02740419d2a002474c84b500923a2c0df801f1d26007474780830026354c02d8749102e1c7c3bc803719de02140208051030e06240508def0506076c06882d505d63a0a028c1bf003a3a3c04188170ef2001c09d85c1009f3a0c34d8e90806f06fc0098d53000e0644008813b018900260248e8b037e007c749801d1d1e020c0098d53059a0024746805119de00dc06b801100a6013c043c057010d014e0098d5300a233bc0c880d700123a340248e8b059a06fc00f8e931d2a007474780830812014c6258057209615040388d9c80a7102400480f880a30024746801f1d26014c028805b08323a4423f8cb080a7012474582cd037e007c749801d1d1e020c0098d5300a6312c02b803101ba021e7fb825080a70024746801f1d263a5402d85c11d22129c23f842d09a9003e21189528013012474582cd037e007c749801d1d1e020c0098d53000e0eac27a80531896003c004805d19de010c03c844d089e1cf47488ee3084e247a03cc01d1d1e0e540098d53007a334202ec4550f11003e00e8e8f0106007c74980491d1606fc16680531896004c6a9800f008633bc06b845527ae431a007c01d1d1e020c00f8e9300923a2c0df82cd00a6312c0098d5309ea0eac74a800f01ca035c0718e9119de3a0c0208d511d2e109c3ac8c491c86181428c9404801f00747478083037e0b340298c4b072a004c6a984f5007a001c82590c7190a1d443ea90530ef20ee4226845519de010439e80e9030e0a0c09d8d631d06003c76781491cf5014e02b841301ba3fdc02e4049803e3a4c74a801d1d1e004c6a9805b03c200ec2538d3d1cf60124746803d09ea0e540298c4b08260174394872b0f9e1f4c1dc845519de021481290ad1d31014e0098d53003e3a4c0248e8d09ea3a5400e8e8f000e016c0298e991bfe4094677808708aa1e24030c1031bdd014e0098d5300923a3401e8e9503c2016c01d84a71a7a39ec00f81e5003a3a3c163805320ae021c0428def035e221c677887d08aa219a029ce7b003a3a3c31d867d0026354c7498e8d09ea3a5c2088427147214640b88b9e809300ec027801f1d26070406e80131aa600c474a81e100b600ec2538d3d003e3a4c128872b0e6e014c67781910126012423740538e56403439487930026354c01881e100b6129c69e8e7b003a3a3c003808521b234548128283030e3a640a4800f023900ee00f85271d25007e00f8e948023004c6a981910021007e00e8e8f0026001c02d90951d1a007c74880e5007610242148c4b27a2) (ReplayFast.packedGroup 6 0x4f7c73a82131ab626d2036c00b137e03bc84b885301fa26cc18180f1136a04ac2d4806d065e034c49240f18cc620742cd83b509c62342005c9bf01de425c429881d111625ac0318303001626cc02f866314de084c4ca8e3f104e087411189bd027e26ea005c9bf00c60c0c077909710a6207444580f10016000c1a6934307f23ba41ad8213043a38fc09f89bc81e326fc4b580ef0d9640e432e8fd1137903be30e89bb01d70fd400140dd806e15d2059c3fb05d901ce039865d0cbe208c6a4838713a101ce059881d0c6e00540398e3f04264d0c07e4073816601cc06e899d0ce223ac059807301ba1b0c288800b1079037633a88eb070e02cc36180dd13a2165c075897481bb02cc361838701ba25d454d80eba68e26e206ec63700060be4266834f223902ce3658637002a3bca039c6c30cc201cc1b2883d0b2e2f2c059882312dd02ce361866100e60d9441e85970482164c69b80dd0dd602cc2bd89d081bb18dc00a812b045d01ce3618bcb103a19843658637002a1bac445896b0b4a01cc32489b5016618344dc4073850618dc00a80452786355454e406f843a0ada022c0451f7e01ca022c0dd132201bc022898b130a0d0c42980e9814203f206ecfeb00e601bc022898b0d8a1b7c3708fbf131225fc4c286630b2e0c144c0407381ba4fcc06e80730aaa01bc022898b1322018c0128c910cc619744c2898f088a1daa06ec0730aaa261c03780451316263406e89910c3a32441db865b1f86261206ec073008a031e1a980b58df2024e6a680b480e7000c039809306a62642049c073008a262c1a6806280e701144c580931322018c0128072812700dc37f4073812600dc022898b00c60c0c0394093806e25942cf8587130901ce84b88530d9601bc022898b110a3b1c8de866312fa2614220857280df01144c58703000601bc4c3803700e62644049909710a6207404f896506ce260204fcb4509ee3cd4095830d018d01ce001806f130e00dca01406f808a13c40398093132201bc1a986f90d723efc6a6828c80df01bc022898b000601cc049899122f6262427884810e0a19d427880e90a7e48c2049c0450c1e262a039c003008a262c049899100e626142a18989212e214c40e89c107ea2632039c07300df01bc4be407381262644022898b01fa02844298833103a1b2c0018703110a26041b38965069a027c0398141131d024e2788703008a262c3f282d727e626244bf898d092213642e6898106ca0d9c180897d12ca0c246e88480808b011404980dd0fca2622049c0930482261c022867122f2262437b84d90a7e1ad48d485fd0ff2244a049c045067e000a022c885008a024c355800300f23502049c9911b5e214c02289910d86221401c8387044208a4059896512fa22146008bcb130a263c23e8092808b26440228f8b048226444c280eb070e25f2075c9910cce3914037c365130101160378003008a0f3c2668989001e10ca037c9911f1636bc42c882b0d9615dc8af83cf131a18b45fd90ed0b96263c33f860a808b264428d86ab1106220420480eb04820114226915f079e263431686cf0dda216c40a9137112216bc39386870d0a48cc2e14045932203ac367851b0d5601141d58de901d101164c88039130a146c07585710d9e1aac31686ed10a61fe40748e6d1baa176448e9069008a349c037845909a63cf2075c03702e903a64c3824109b2423a072ce6d0842000a071d31500050376338853d1fb6000c19f80870482174c1a9888f042602fc112822104521be438580270d221ad40628dd505c60eac215869f0cfa46a41d887a1154229b41e389fa81b7166c27e40d98b520f5206bc905011d035617082d881a7175c1f240c58e120f2205fc2290edd02f62af855c8173057c62540b7817a2bc2058c599033100761b2801c815b0dc4797871104d219f423540a78cba027a050c025212d02760289060813741b479f8d66810f45ec04340978c4241e43b98892812b081c2a6820881270f642d38f411639022e9a1834d1fae000c14583f9155a048c757876f18aa44f46c5405b86d2016a01ec7e900790226334868b281639043504087879e457c266803a80e31ea452c406b970626fc09a8b24809b013456a403780d600dc0958466806f00dc2b58071010e2684332866113d601944f7408780e215ac01b879913d6198c32e89d5278e27ba038c7a3006e15ac264897b0aca279c2d786d51322226444b88950a7a10244d0836900e201e44f586c5042a21b42328fdd2226126c07281e503ce0dac166838f0bb61d0203cc127025a1dbc4e4407188ce01ae2b5803711320eac1e685090a1a0f4c215817d13aa27ac2cb866300d625ec2a78475063626844f7821306d2173c28b406b8856153c2b5803707a627ac36283cd13aa198c2cb89a1137e0d94426904f138e26ba01bc565006e009400a806700d6018c4ba89e1135626e41b38ba51372375c134833b00e101ae01b80150cd2322a01bc06b00f2159401b406b8a7a1bcc429806b0d86021c54d897513720b749a34087938e01e6035856500f22b5c4f0407980d614f456b86cf0dda21447a489ab00e337b44dc406b81fa271c035853d0f461bcc429881d00e201de71f8213268501c64bc899f0b321302035c6690a7a1bcc4298c8b0d964f1c3d185e906c6002c81c834312dd019e1e9862c80cb)))) (q (q (ReplayFast.packedGroup 6 0xd345fb40af8126272483093db015d031e4118003044a32841189205185a34ea057c9df240a004c1d589e7065a0ec2040c10d0101024e26482410107020c001408d9342002c2f383651ea901fe00189a100fe27542cb86c5008a268433380a710ca042c3ff808313be21ac1fa89e6810700dc9ab4081934201f403fc365001501f602289d50b2e27ac4f785cf0cba1b14425882100fa277c03f89a1042a491428b89cb075600dc705407f93d627bc4ea807d13be03cc06e9357057901f62cb865d0d8a212c41080451736085404689a080f716c43428dea80b7000c03e882300f6024c02d90971c6200540cb85ed041d01ee04986c300f6020446388c1070e00e405f88b704260294103889a80fb016c074809280b7024c03d807f00fa214c40e87f91066016c41180c701fa35d41a6934326920814041866911d607f4057834101de0a8c3118cce8107024c07e934902324d0c10983f9004a24ac33180890106209c49d822b032e138467640c78f7a1dc40498081121e031c47c8025069a03b41458ebe81db4d2408c9343069a081403d807f00fa19a423a8bff11d6164c0fe89351156067441c894280b7024c429885500b6009400183f9070e4d0c9a4822100f619cc08482791bf9016e04983870f7a1e8404986c301da235c33888eb1146016c411890681db024c0018039042603b406388d281db01fc03e808106ca0d8414c82950602199c17190bb11e1031e03f8081190d020e049802500f601fc04183f9069a0c0c9a19349043a084c41385ef032e172c37286c1018e0c2c70040c78dca499c1d3802a815f17a403f807d01020fe41a69343269240746798df5132606947fa4093815e031c33488eb01da0d4c7f58bff012503b633488eb20c2013c03d807f00fa020400183531046098c11280bf01da0c5c13c81091999031ea01807f00fa020407a800306a64fcc7f588230ad6353435c80ed018e174c18b92c904520ecc66640f59f7e16943cf817f1aaa0b5c1a987e51fd60b7c35b86b9208a091a057c0af1166169423a8823125e165c05788b30b4a020c04089611aaa1c2c4ab86751c5623a41b2891a815f208c49780f511d203e42cc808300fa19d438587a3028e24fc4ab8bab076a02bc3f3884b06ce246a07cc823125e197c33189611c8e255a07ac0f50cce208c49740f586d2166403f807d01ea24fc36387070eee067408d889681eb000c2cc807f00fa168444b81eb03361ddc40c8707061e1b144a593f712ad014602891330131034e7eb935b040a0d041be8623075d018e07a80fd138e03e407e80a110a603d40318665050617a4361805f042638340019349069a0c0c9b480fb04e20d6406940fb8b724c9452340f981fa009436580f500c6199414185e901f24d0c0019349069a0c0c10993691dd238347ac82710fbe295c35785af0a3d03e607e89c701eb03f414185e926864d241a6821326d20464181802501ea090433286cb014232447ac8e0d10a60d9435787f9042e13ec1388b7881eb090433280fd004a4d0c00193490426046407a8e0d06ca21cc379917f10a61abc3fc84fb07ea2de207ac025048219946484063830e018c3328369004a05b2079c0db000503be33a82f90a1e0a9206dc54f083e159470540c38cea0be430940c1a686030418180c30006034e37384df07ea0fb43d640c38606115c18189250cf2089415a8cc881834d2426f92a70bc6179446289a4814f173431081d6813f2c3c07e8b0a811310fc35780da810f41a480582b680e7030406184d305fa0f7a036c06d0a7a005437582f700e6117c92184e5070e1f7c366866112e101ce22f865d05ee14f400a89c500e6425c429881d013d01ce32e806d002a32443ef83670f6d01b6120853d0abe165c2a480030b0e273a028c1b720d20aba019cad101fa2b5200fc54b101d002e00f80330016014436e86df0dc21bd44dd89a3136e16bc02282330fd23ab4195882f278900cea01800a803f007c005804500060cfc01b89b90c421e6c4dd401f80e626d403689b90a7e090401989bd0016000c04389b30cbe007c4dd85af0cfe401c1d8844f0a65007e00586dd003d01ce00587e5136d01b602286211376002c36e80519fd6002a019c00b006626e40228621000626ec3cd8425165500ce00580330dc243b41d59061136a011402780510dee09044dd867d0a7a189c1d8890d136d00ce87683ab20c226d40058045011201444dd82410cfa189c48689b70a7e0ec2005c00b136e26fc019806d10a23d2405380731122422c4de867d06d6367c274800c814f00cc0368853103a002c4dc80a701de265406989bb01e30c0c1a693430dca18cc10292b681df26e4019800b136e26fc03989bd1fa21e8c4d985431369034e83c8044814f03f44df4033937e009401980fd137100ce4df8387137e00540228625041e26ea005c9bf001626e40198015013a1a2c4dd8625008900ce0368853006626cc00589b9137e1b0c477896b18020e1c4ca406da12e26fa019c9bf006601cc4de403380160a744dc400b937e01b400580ef212e214c419881d0d9600cc4ca80d3014e26f2069c00b226201b2019c9bf00da002c02280ef212e214c40e888b278626f4019800280db002c02289bf01de425c429881d1366034c0368995116a000c1da832f1369034e4df909710a6207436589bd1c7e) (q (ReplayFast.packedGroup 6 0x36bc4288f4910a61fe43b886cb0482061c0018039070e135c110809b01560054022811b234e204c0cc83ab0b5a05bc2b4859081574aa4006836b0f9604e43884095830e090403186c3155e19c40018039070e084c536809b00ba2a8455985d7012a43b2044c5ad1229010646680411ff101de04d800280c703f4030806301fa17a49a1934907f20d349b486330456407401080770cd207e433e81fd0a8a0dac1a0407781fa17a403b802515c6022458389c71046285c8cc934515f9022607e9349023201dc05088530ff22074012808910462bf202cc0591202252464d8918806b00d45f180ab16ae2e24180837120a227aa055d34902324d0c1a680ab040a0d041b5837d015e1aa201ac4e7006a2d5c373934307f201848a74035971202ac52f836715820dc418080eb02161b6411987b50e4a00743de887b06ba3cbc0b782691f9a10f42d6867d0cfe3ffc5f6846b006900f618f803d021502ae1a880bd0156038205ec351017a2e22070c03513d502f65e48597162a392c05e8b5701c22eac00189eb065e200c5f140e196ae1b5c1b88365041a0c147ee816f0b4a3ccc5f140bd93d6271c01ac8231c962f245ed859517562c5401a8a5f01220da40ad4035806a16bc5f185ad1c962f6c2ca8bab162a16949388b89090e10d41b2816f109a1eec418847517da123c320870d06bd00d658a8bab17b6165405e8e4b01c2297c5e4895912aa16945c48365107a2134232886d10ea20c40f481ed096e12fc25d8de702fe11d45ab8bed091e46e449c810b0cfa1a0c01a85e10d4a20b413f8fb70c623b5c76a85b50ae103861b491de81bb087451340d596b60dc45c740d385820b2c132409f813e118c2fb9174815f11ec1d740a9957603f455b40a3942a224c503409b8ce21fcc2668bfb22be0f3c2eb85b7092502561d5809480bb18dc00a836500b901de31b80fd0d9600543778853103a01da049c5590236469c2308000811b0d34001870b057603541b5837d0a8a2bcc9a6408b89e62ed2042c3b50689020e08d84bc80fb17342e88bec80ab3f6ca01800322f601f42e9888f017e009c02a407d81ca1e6a037c6a705f60aca02ad493084a46fa024c23d18cd006e15893a10036028c0374043808602144f18ab91fb601245a683530fd22a4412d807d18ca308c1908f8d070a30c40f580f514ad010e5c0808500063f6c5a694030ad62f4c1a9804317ca22c46a68b0c808702144f18fdb169a0d4c3f48a9100862f84335807d278a015447580e680870214a0180030ad6010c52b808310463312021c0852806000c2b5824117a60d4c8988bbf0cc60ed4021836511d619bc586408581162f8456b808b17c2042c3618bd3048215441c38b0d1b5e21545c083650fa2199c042408b821603f4012808b17a6187c042408b81fa17a41a680d32685020e041808590462efa041cbd3076a020c085940f0c3d020e55c85e904822f4ca0182d713c614f402481eb0236469c8d687fd04a6096c9274061869a353202dc05b102d00d602d8748805b016c3d840118baa3754372826f08460f140088d3f07ae49fc67080250baa10847c180831ec9004600885d50dca0fbc30b8d0f005a32247b29060805b175401684211ba900b601a801122be45cc78780611e221b942ea86171a1e3e0c01681dd010a11a4498402d9cda181c2118c710812004430b8007063e018478880e103ee39a42fd83d31e263e0c1fa85d51cfe0ccc3408d1d18ca3afc0168c211a1a408c3948d6880c317540304011806a1754372861b0bc20914008808b00c3107c6ea401187de175430d866b19120184456801081173c441f785d50c36457c8b9808d0842108c045408d9e1e457c2ea93711e0e3d6c2278e6511522f3a045c5d50c363e0c21983d70a52004447080838226499c194801c806b006404585d50072457c37283f307de185c0418d0f1e2200d40368c891ec900d620485e91e26108421490ed1e0e31c4225803501c21674787408b8baa00e48af84090bd21b9478b861b0bc237641f983ef010631c4788849b01163c4c210937121da3c1c7ad844b006a39941dd8f0e811714f403684330cd632241eb80a91981020e212841f1e2643b40364081a45a0c6a03fc3db0baa08aa03ecaad0ba5014e5b3846680930d4c9f98030808f2a0c55c813520a216bc35890928077355c03c83d31a8208dc110822919f2339c3849313084a00ea00ec0451046275400e89eb008e042c02489a1010201fc10a89df00a601f410789ee80fb002c4d083650cc6179c9128ddc8093011c085801d1046002c2f6867500fa0d9c475897a808f011430380472686012469d82f9013641a461c4049803a27ac02286210016208c4ea89a101020d941db89de808f00744f580450c42208c4ea86630d8a002c10988271042011c4ef859b010601244d040838016020c1b3835112f5020e00e89eb1046275402286210cc6084c4138821008e277c2cd881f1751011e41189d5003a27ac33186c50016020c4bd859f008d007641189d5018e268433380030016011444c8093003a042c9039315009e084c4ef89ef0d8e22c42f3808d040e26bc171808b12f5007600180c71342208c4ea80af044209e400e89ef00ca10bc2eb82ab21da277c4bd843507561b1c104401d8126002c4d083651046275433385e70ba2007433f8d79135e) (ReplayFast.packedGroup 6 0x2892017c001156900968b38168801300045c7802f14c60d9c012860117be1b1c0048ac7018e0be433a8823006a1d845e783b5109620846fd810b263601bc06e92f0805f0d4400440258f4600260008b1b171e0d94001802514c60074017803b17be180400486c70cee2f3c8f6809103d63852017c001004a298c5638b8f163600d410a802f021641e440d88250f661e9c0f18b5b26860fe49a4834d051644f430c8aad000e208c5e78091078e33cc4318c02805f00040128963005e4d0c1fc9349069a0c0c372913d0c663f949de812e805f0004012860300022d6c36b80d5006a1b1471d8b1b171e0d94182820d1fba2fa40b785ad09ce02ca012c001003a23bc0008ac700062c6c5c78365006a38ec10a8823179e002c2298bde8017165c2a9808480030004217800a80030004005866900ba002c334882300be000401286eb069a1c2c2d0802f1912175c4ae855a805f070c0004027804e02fc5d340018006002c01b86cb000200e41c3802f1c6221447a4802d844200b2017c001007208841c3800b005e1b2c001809b00ca0cdc6d78f4b015500b604d80aa800300043d1800b000200b401b86251fa200c41b58133224500c60058001005a00dc718805f043a231411188ad0062090442d88150d96018c15d80c321c60c4c6b981e522660a5c2e485c5096e16b488e864d0b22136c99c88d9006626e41e58b6c806738c442987f900c63a242c18b391686024c4d5403180c6288c7448a2e805b018c0178a5b0002000c2cc802d01b62f844f485af07ed00b6031802f14b60004375936d1b5e216c40a854f096e12a44f440019046018c8e1802f006e00043128b11178a1f8c3338e450abe27a2000c03300c600bc01b86c3212e214c000823314b62c446008bc4800300dc016865b00c600bc84b88530ff2017c8d28213006242e4189836317fe100c02086670526022c000404180be46940318af90126284a016c063005e425c42c879110a600dc02f91a520da18cc10991c3006632443f1807b046600c485c82670626015c06f804114262674409855f0b6600b406983751e99010603186c327c20a444ba800102ae058465d910b19b100ce01786cb006e018c5688b531672288c26586250cce3e72017c02f041e002a017c5ed0015005612d8c6e80170054005803300060d349a4931f003201a200ac03300164afc019800b000600e400a86eb111e0f4c6d0805308ce088418889a50dd230ba00ac03301c6002e019838700ce1c0c019802f01ae010403b86eb000600e411083f500da457c00a82410d8628cc03c88fd0e1206c42b8855b06261414028816f0016267c10689ac80f325dc4704067806600bc02080770d96000c1fa806d22be005437788530ff20904575865b0422480c47e83ab00ce36545a74077806601042ea802f0482005403b90971922214c3de800317f6084431c894e80ef01dc0198015212e214c02082410d8619c40018e6d075623ac5ba931907ea28b45e58adc80ef00cc020802f002a0d941b386710006019c4758a0680cf39b433889510cfa0fd48104041808200cc1c38061a15601da020c02f048200cc00a80370072084c8368671018e4b2484b885310b22144419882b1e92010403080670cc212241b2867f23421c3c4498449086a16b458f927105e5019e12086cb002a019c79b8b23091208cc0ec90b880cf00541b28ec70cce3a2459e4061802a01845698e8915c5018684b88591056090403383270cbe0182033c8931591018684b88591056214c361934711d6028a020c01500822b8457d862f268a23ac50a404184820054020848911d616e2020c62f07b900be01980150dd600bc001403380c20104411805f174e131c02088230066017c319937b00c234b402080331046017c5d38633089603340c2406180660184020824100c600545548c9080c3010451b405d918a0232020c6750066000c17c90bb263627cc00d403386a228dc0198fbf00bd00ce02080030dd6018c00a803708a6090414b8c911b5e095c54e8859105600cc7df805d06260fd42ad405d8b4a1bac001804108a6018c14b80b720160054282837907ea0172019c0630dd601841b280331d122c42030cb2111262e1202ec571013101064e380410142214c3758063006e1b0c1208297107a2a749a4934307f20d3409193690456110c5568717004207f42b8814d1dba0e141a440418cb63d848cc4037806e01041c392bf1586000c41192bf1596019c1e9838719220ff403c8466806f01040318a8f006e018c4ff800310462a942cb86cb0dd601142af88fb0b06216c125881500c2036c18780a8806f000c0318a8f26ae0cbc01b8ab7022a271c540404180c6090404a804113fe2a3c55788230aa20174722835104950176031836506a229c2020c05d012a010441188bf070e00e4052800280bb025402083870072000c02e83651172208c052405d80720e1c0018241215601741fe80a5814a02fa02ec6cb007208841c386c3107a2bbc43a80aa80830e1c001824113ea27ec56189f10aa201740208a030cce175c5fd89f8812b018c0c3809515860d9c1c38a8e812b061c1208063012a2a3c5468003070e15447228a670cce026c5454095830e090403186c3012a154405786cb1b5e391442988510f7a3d244118aa504964f940308abf015a2a02057c0950aa2))) (q (ReplayFast.packedGroup 6 0x14001800f194213e4009801907ea023c6aa82631ece02fc062831702460424083800d071a08fc49485911afa15a2006c0e71eea00342c8400180020d34036802f000a01a49f580030482006c02f805906ca007c0988051006a029c015405184c6004c05f831307ea13ac08b80c902de078c80d9082803f0c041b286d7005a0c943da87250f7a20f443d8fd317561c44004867d0139006e1a6806d003a0254401805e80031b1c00e834d00060014016859500a2046c000801b006201dc05780570e0e1c941fa81e30191006e02d8fbf00c2014408c80050b2a1b1c1a680030bd2006c109804d06360bfc1fa80c90cfe01941b7837100fe00da00dc01d000a0d3401680eb0192019400f80d3003600da032c06300ca025c029401f8b2a1b1c1b7800b86ca002c0424001869a492c00e80510236154c2ca86c70006001401680010066007c02e806301260d9426c85af107a45d44029228803f001400f8041011a22c402dc42f0011007e2a9859509b217d409a934f0b5e3ed41668377003e2014404849b0ff21d8c6ca816b00b61fb406b83b500c316946aa8034806700c4019880300ad01460308051003a0d34002802d00de019c107800880df165403180d50db60232033c55300ce0104401805c80cf1654363836f06ca3ee4049406180060fd4028c5950d8e0074002802d00a201840c381eb0106208c038804106d23852030c01d0aa60144064834d104616543638005005a018401880af00ae0c140194051819200742a985950d8e0d34002802d00a2208c0308031015e01dc02b87070e4a078a030c6d30b2a001401685a508ea3554004803500fa018427f83b500ce01ec458808480c319fc36387fd0fee1ffc41088371e92219405092270e2218841aa805280a30014064801d005a013e0f580a50aa616543638dc50e0e155c23284e70eee0eac2d680b1033e05bc22c858b0b22168c2b4807b00a2029c01a402d80c2001405483fd0146175c016866700d200dc032842f00de010402790610192257404e805d01a619f4180807f846610f2016c061000a02a4477806100a2001405180a90bae0ff432d800320c2098c6ea83d7017e08841d584ef0d821b2401687f9011601fc06080bb01560324042926903c50186001800500c200d433280890cba0024898804100d201be06d806e8113001406e8061006a197400483f50192199403280d300ba00dc180823301120c8a06ec061006a1974004800522620c0c1a6828c80c3001403040db81060072045c08b04823b2c6ca8078818716b47ff40c18bae322426e40a1887e17bc050807a8103000c01d83f50ace036c2b28fcb015e159c2b28fcb010e00d406486c51046036c05480810186084c02687070fa21ddc40f882901ba37ec69f85651f96036c411856701be05f4060831a81bf15947e580db1046159c71980c1803a046406040dd8ace15947e586d301b6208c1d58e33003a046406082330a6d030604380c100ed030e2b3801d0aca3f2c04380350192173441180db01520ea42b385651f96021c01a80c90b9a1b1441180db015238cc08c870705921ddc310871b0183030c1c1408195ae1b9c06084df010204b48a7934281031b9c06084df0606000c0408a3081230174048808481af102426240cd894a365a063c595192d02f62298002805b21d4001802d20c1028610a8050810f208c050405980da0dc402f402b87ea032200dc6210585001600187a3000a0be400d90bb01b9006e00d800900b200ac13980d716c6021c06690e319ae075400e854f099a019c042880301c201e2043c0c7006a198c226801b001217b40158f4700b209cc06b80cd04ea231417c8675000a037487182bb19ae07540e8801d010e03842b8832d0dd202f412e884904460c4c0c188ad1ca902f603b802f017a08ec01c40dd8036002402c802b04e6035c06685ed118a0be433a83e706e6329c0e9808701ba037c070d3e90c9a4c6a06fc01d0ae20cb42b783490f1a082a06ec6a30c9a16449f484ed080d001600d800900b200ac13980d7019a11d446282f90cea1fac0f8808706e60e4400280dd0d4d001615183130009037600e820b035a10942b740d7918a0d2a025c051005e198c005402b81ae2d8c17c801b001245a410e80d7019a032c8a9804b00b211d4462867501be133414382a908f21a8c01587190d76037487182bb19ae44fc189811681bb00fc1b990892736037206fc2f900b219d41a882b081bb12bc6bb40d780b2006c00488c50a720d4423540598cea27ca00dc3510cea27cc98d82f9217618dc00d40018002016201ec001007900d60008034813f000404f407d800201f206ac00125250076000801c809b00040264071800201c2035c00100d502ee00080ba81a7000432c40c98002042a061c001113d02f600084d0816f000423140b380021d82057c001019102b60008a9e8153000472540a580021fba051c00123d9028600091c4813700044a640998002250204ac00117ad024e0008b50811b00045c1408b80022eea042c001167d01ee0008afe80f300045e1407780022812037c001143101b60008b4880d30004584406780022dca032c00115c9018e0008b2480bf00045be405d80022b5202bc0011469014e0008a9280a30004555404180022c3a01cc001157500de0008a768067000452c40318002) (q (ReplayFast.packedGroup 5 0x4d74004935f001a003a00bc005055a3bfa00ac607000e00140668429002a005c78086091dfd005e00380190c12005c71340199c52005e1c286a4802b079400a860918e6306412d8044802b3c542df8f108017000477282d30fca064c0058e6b000216949f987e50df21adc9b5858880273bfc116825504b23e347308fa11db1003e002800e802322a4000400580024fcc3f2936b002200040019403000a15ac05a401180020dac1c5838d0022033c3f282f127e6000ca018421080e174c37c83a3074a2e9c35c85fd062e1c240bc858e802300041b5838d03e20044447838b01ee034425886f90d720c5c0bc81a90b1900467ed8000801f3e34022400d862e1e140ff91331ac100260a7935f060e0c62002c055000300040408003104600ec004934326920d341fc935b000a03c45d3901d17260204334889c801300140018001010200243748013002a02bc01d8823015200d4362801d001e0034008401580022d1406c84f7061a1402009c001000600ec0028238801300040868008802307ac0438001010221344328f490eea20540cd830f02de023404980c31bcd003e00080810065003600080030076208c054808100e200742a580010006208c0408071010e00ec01a801d001a1304408830e801b000400e8003104602040388091026a00ec01a86c5016e027c1878195004900260028001000600ec05e80af010e023c01a80090b9e208c059800f08ce05f4006400f8002000c41180bd07de2e4a006c31b08ce084c1d4400b81963f1a000c02d0002002c006831d0232003c0178681018e00e2007c00b065a000c0029343011e0c5413180350016007454885711b62399c035804d042a200c020400d8002002c0018005001a023c7778027001e004432182631be600742b88aad017236c46378f1304b602b2008c001001e002c1208005005a2eac0088037007212341b28052802300040068eef000e003c0058571155a00542ad400f80160cb2006c00b065a002c1208005005a003c034802f012a00345d5848d06ca017a007d3490232084c0058241000a00b406380390082003401a808d06ca0d141da882300f10036001800b269204640068671044202fc0088107049200742b88aad0ab6005405c400d805a026414d80c70135002e002800d0016008400b888f045609ba005c00d000a002c9a1934906064da43738fbd068e14c4101400b803a000c0058315063a0fd408c8bd10252003a005c00307ea208c002801d001a00d41098013005a00f4036805d0016018a009c005006e014c1b2804a801f0324002802d001e00f4036804f0061003e002802d005e013c03b400d803a) (ReplayFast.packedGroup 3 0x41a980011fb600040058003000a015445486ff0df215ac35c8e13111e01cc6a680d1051a42240e985a502c50016000800b002209340038003000a45ec00980110012001402280430a96011a004c003000245ec00086ff0016181c126800d0012003c1568014801f001c0028f010c12005c00a400d8016181c1268005001e001c303800c801f0004303800b0df2384c007869509a61a6c453803f0325003e000800b0df21ad4259936b29261a541ef802900461c6476482a504690036009936b084203342148ef71dea012477c40098002002c126800500ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38684 : (runProg 6 (evenMask 217) (s38684,get4 s38684 0) p38684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h48 h63 h64 h76 h84 h90 h93 h94 h96 h99 h109 h112 h116 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u35 := (R u99 Z1765 99)
  have u45 := (R u109 Z2295 109)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s38684 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3715,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R Z4916 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6719,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7356 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z3977 u76 76) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1075 u93 93),(R Z5096 u84 84),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1965,(R Z6861 u116 116),Z1965,Z1965⟩,⟨(R u63 Z2839 63),(R Z7576 u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4361,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),Z5268,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2164,Z6986,Z2164,Z2164⟩,⟨(R u62 Z3191 62),(R Z7740 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u109 Z632 109),(R (R (R Z4754 u76 76) u84 84) u93 93),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u96 Z1637 96),(R Z5554 u93 93),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u109 Z2332 109),Z7176,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z899 90),Z4956,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u99 Z1846 99),Z6752,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2670,(R Z7444 u28 28),Z2670,Z2670⟩⟩,⟨⟨Z294,Z4064,Z294,Z294⟩,⟨Z1106,(R Z5138 u84 84),Z1106,Z1106⟩,⟨(R u7 Z1997 7),Z6889,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z7618,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z464 u26 26),Z4495,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1358,(R Z5425 u93 93),Z1358,Z1358⟩,⟨Z2212,(R Z7025 u116 116),Z2212,Z2212⟩,⟨Z3333,Z7784,Z3333,Z3333⟩⟩,⟨⟨Z679,(R Z4782 u76 76),Z679,Z679⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5670,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7223,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z956,Z5000,Z956,Z956⟩,⟨(R u109 Z1902 109),Z6800,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R Z2743 u61 61),Z7490,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4147 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R Z5181 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u48 Z2045 48),Z6911,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7652,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z519,Z4584,Z519,Z519⟩,⟨Z1388,Z5464,Z1388,Z1388⟩,⟨Z2244,Z7068,Z2244,Z2244⟩,Z3382⟩,⟨⟨(R u7 Z714 7),(R Z4838 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1739,Z5721,Z1739,Z1739⟩,⟨(R u48 Z2472 48),Z7268,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3594⟩⟩,⟨⟨⟨Z158,Z3868,Z158,Z158⟩,⟨Z986,Z5049,Z986,Z986⟩,⟨Z1943,Z6833,Z1943,Z1943⟩,⟨(R u62 Z2781 62),(R Z7522 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4216,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),(R Z5230 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6940,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u121 Z3048 121),Z7697,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z557,Z4715,Z557,Z557⟩,⟨(R Z1472 u61 61),(R Z5523 u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2262,(R Z7128 u28 28),Z2262,Z2262⟩,Z3437⟩,⟨⟨(R u71 Z751 71),(R Z4870 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1759,Z5802,Z1759,Z1759⟩,⟨(R u121 Z2548 121),Z7307,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3724,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z851 65),(R Z4923 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,Z6726,Z1818,Z1818⟩,⟨Z2620,Z7373,Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3992 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R (R Z5103 u84 84) u93 93),Z1079,Z1079⟩,⟨Z1971,(R Z6872 u116 116),Z1971,Z1971⟩,⟨(R Z2848 u56 56),(R Z7586 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4380 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),Z5275,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2173,(R Z6995 u28 28),Z2173,Z2173⟩,⟨(R u126 Z3207 126),(R Z7754 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z653,(R (R Z4759 u76 76) u84 84),Z653,Z653⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5575 u93 93),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z7186 u116 116),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3787,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u90 Z910 90),(R Z4968 u93 93),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u99 Z1853 99),(R Z6762 u116 116),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2680,(R Z7452 u28 28),Z2680,Z2680⟩⟩,⟨⟨Z298,Z4084,Z298,Z298⟩,⟨Z1115,(R Z5144 u84 84),Z1115,Z1115⟩,⟨(R u71 Z2013 71),Z6893,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2935 57),Z7623,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u90 Z483 90),Z4535,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1369,Z5444,Z1369,Z1369⟩,⟨(R u99 Z2223 99),Z7038,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3351,(R Z7806 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z691,(R Z4803 u76 76),Z691,Z691⟩,⟨(R u65 Z1704 65),Z5694,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2393 126),Z7242,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z966 u67 67) u84 84),Z5008,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u109 Z1914 109),Z6807,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2757,Z7497,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z326 71),(R Z4168 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R Z5208 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2059 120),Z6918,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3018,Z7663,Z3018,Z3018⟩⟩,⟨⟨Z538,Z4613,Z538,Z538⟩,⟨Z1392,Z5471,Z1392,Z1392⟩,⟨(R u48 Z2248 48),Z7073,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3388⟩,⟨⟨(R u7 Z722 7),(R Z4844 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1744,Z5741,Z1744,Z1744⟩,⟨(R (R u48 Z2480 48) u64 64),(R Z7281 u116 116),(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,Z3610⟩⟩,⟨⟨⟨Z164,Z3876,Z164,Z164⟩,⟨Z1023,(R Z5061 u84 84),Z1023,Z1023⟩,⟨Z1949,(R Z6840 u28 28),Z1949,Z1949⟩,⟨(R u126 (R u120 Z2800 120) 126),(R (R Z7529 u28 28) u116 116),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4247,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1205 u56 56),Z5248,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2123 121),Z6953,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3069 u127 127),Z7719,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4736 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u62 Z1520 62),(R Z5532 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2276,Z7141,Z2276,Z2276⟩,Z3445⟩,⟨⟨(R u48 Z765 48),(R Z4889 u76 76),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1763,Z5812,Z1763,Z1763⟩,⟨Z2560,Z7314,Z2560,Z2560⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3759,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z859,Z4928,Z859,Z859⟩,⟨Z1832,Z6732,Z1832,Z1832⟩,⟨(R u99 Z2651 99),(R Z7386 u116 116),(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨Z267,(R Z4031 u76 76),Z267,Z267⟩,⟨Z1090,(R (R Z5110 u84 84) u93 93),Z1090,Z1090⟩,⟨Z1975,Z6878,Z1975,Z1975⟩,⟨(R u120 Z2857 120),(R Z7592 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4400 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 Z1322 90),Z5298,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2183 u122 122),Z7003,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7761 u28 28) u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z663,(R (R Z4766 u76 76) u84 84),Z663,Z663⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5653,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R (R u109 Z2347 109) u125 125),Z7198,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3801,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z924,(R Z4974 u93 93),Z924,Z924⟩,⟨Z1862,(R Z6783 u28 28),Z1862,Z1862⟩,⟨(R Z2687 u56 56),(R Z7466 u116 116),(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R u7 Z306 7),Z4108,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1124 u94 94),(R Z5152 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6898,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z2947 57),Z7634,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z493,Z4548,Z493,Z493⟩,⟨Z1375,Z5450,Z1375,Z1375⟩,⟨(R u99 Z2230 99),(R Z7051 u116 116),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3357,(R Z7813 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4814 u76 76) u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1724,Z5703,Z1724,Z1724⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z7253 u28 28),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z971,Z5017,Z971,Z971⟩,⟨Z1928,(R Z6816 u116 116),Z1928,Z1928⟩,⟨(R Z2766 u125 125),Z7506,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4184 u84 84),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1161 71),Z5216,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 Z2072 120),Z6923,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3022 57),(R Z7676 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z4676,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R u96 Z1427 96),Z5479,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u48 Z2254 48),Z7089,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3415⟩,⟨⟨(R u71 Z736 71),(R Z4853 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1751,Z5755,Z1751,Z1751⟩,⟨(R u57 Z2518 57),Z7293,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3627⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3880,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1049,(R Z5067 u84 84),Z1049,Z1049⟩,⟨Z1953,(R (R Z6846 u28 28) u116 116),Z1953,Z1953⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7542,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4327,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u96 Z1210 96),Z5254,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2136,Z6965,Z2136,Z2136⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7728 u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z602,(R Z4741 u76 76),Z602,Z602⟩,⟨(R u63 Z1566 63),(R Z5538 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2291 u76 76) u112 112),Z7158,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3452⟩,⟨⟨(R u96 Z787 96),(R Z4904 u84 84),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u99 Z1796 99),(R Z6061 u28 28),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2584,Z7326,Z2584,Z2584⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z888 u26 26),Z4935,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1836,Z6742,Z1836,Z1836⟩,⟨(R u99 Z2659 99),Z7417,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z287,(R Z4044 u76 76),Z287,Z287⟩,⟨Z1101,(R Z5132 u84 84),Z1101,Z1101⟩,⟨(R u7 Z1986 7),Z6885,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2908 120),(R Z7596 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z440,(R Z4413 u93 93),Z440,Z440⟩,⟨(R (R u90 Z1338 90) u122 122),Z5305,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2188 u122 122),Z7012,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3319,Z7770,Z3319,Z3319⟩⟩,⟨⟨Z675,(R Z4774 u76 76),Z675,Z675⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5663,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z7211,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3808,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z940,Z4992,Z940,Z940⟩,⟨(R Z1893 u45 45),Z6793,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2723,(R Z7477 u116 116),Z2723,Z2723⟩⟩,⟨⟨(R u7 Z316 7),(R Z4124 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,(R Z5160 u84 84),Z1129,Z1129⟩,⟨Z2031,Z6903,Z2031,Z2031⟩,⟨(R u121 Z2957 121),(R Z7641 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z514,Z4571,Z514,Z514⟩,⟨Z1379,Z5458,Z1379,Z1379⟩,⟨(R u99 Z2235 99),(R Z7058 u28 28),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3375,(R Z7838 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z705,(R (R Z4820 u76 76) u93 93),Z705,Z705⟩,⟨Z1734,Z5713,Z1734,Z1734⟩,⟨(R (R Z2452 u112 112) u127 127),Z7261,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3862,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z977,Z5027,Z977,Z977⟩,⟨Z1937,Z6823,Z1937,Z1937⟩,⟨(R Z2771 u125 125),Z7513,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4200 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),(R Z5224 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),Z6933,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),(R Z7688 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z550,Z4688,Z550,Z550⟩,⟨Z1464,Z5501,Z1464,Z1464⟩,⟨Z2258,Z7112,Z2258,Z2258⟩,Z3425⟩,⟨⟨(R u71 Z745 71),(R Z4862 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1755,Z5774,Z1755,Z1755⟩,⟨(R u121 Z2541 121),Z7298,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3885,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1070 u93 93),(R (R Z5088 u84 84) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1959,(R Z6854 u116 116),Z1959,Z1959⟩,⟨(R u126 Z2816 126),(R Z7562 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4347,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5262,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2157,Z6976,Z2157,Z2157⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7736 u28 28),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z623 u45 45),(R Z4747 u76 76),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R Z1574 u32 32),(R Z5546 u93 93),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u109 Z2323 109),Z7162,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3469⟩,⟨⟨(R u1 Z814 1),(R Z4910 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1803 99),Z6577,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2596,Z7337,Z2596,Z2596⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R Z4917 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z6721 u28 28),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R Z2611 u122 122),Z7364,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z3979 u76 76) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R Z5097 u84 84),Z1076,Z1076⟩,⟨Z1966,Z6869,Z1966,Z1966⟩,⟨(R u63 Z2840 63),(R Z7578 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4364,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5271,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2166,Z6988,Z2166,Z2166⟩,⟨(R u62 Z3192 62),(R Z7742 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u109 Z638 109),(R (R Z4756 u76 76) u84 84),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u96 Z1638 96),(R Z5557 u93 93),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u109 Z2334 109),Z7179,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3782,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z907 90),Z4960,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u99 Z1848 99),(R Z6754 u28 28),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2674,(R Z7447 u28 28),Z2674,Z2674⟩⟩,⟨⟨Z295,(R Z4067 u93 93),Z295,Z295⟩,⟨Z1108,(R Z5139 u84 84),Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z6890,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u120 Z2928 120) u128 128),Z7619,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u90 Z472 90),Z4508,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1363 u28 28),(R Z5427 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u99 Z2217 99),Z7026,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3337,(R Z7785 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z680,(R (R Z4799 u76 76) u93 93),Z680,Z680⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5674,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z7228 u28 28),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z958,Z5002,Z958,Z958⟩,⟨Z1903,Z6802,Z1903,Z1903⟩,⟨(R Z2744 u61 61),(R Z7491 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4148 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R Z5183 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u48 Z2048 48),Z6912,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7654,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z531,Z4599,Z531,Z531⟩,⟨Z1389,Z5467,Z1389,Z1389⟩,⟨Z2245,Z7069,Z2245,Z2245⟩,Z3384⟩,⟨⟨(R u7 Z716 7),(R Z4839 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1740,Z5723,Z1740,Z1740⟩,⟨(R (R u48 Z2475 48) u64 64),Z7278,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3596⟩⟩,⟨⟨⟨Z161,Z3873,Z161,Z161⟩,⟨Z989,Z5052,Z989,Z989⟩,⟨Z1945,Z6835,Z1945,Z1945⟩,⟨(R u62 Z2789 62),(R Z7523 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4232,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,(R Z5231 u93 93),Z1182,Z1182⟩,⟨(R u121 Z2117 121),Z6942,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3058 121),Z7699,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z559,Z4716,Z559,Z559⟩,⟨(R Z1473 u61 61),(R Z5526 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2266,(R Z7131 u28 28),Z2266,Z2266⟩,Z3439⟩,⟨⟨Z754,(R Z4871 u76 76),Z754,Z754⟩,⟨Z1760,Z5805,Z1760,Z1760⟩,⟨(R u121 Z2550 121),Z7308,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),Z4925,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1829,Z6727,Z1829,Z1829⟩,⟨(R Z2634 u35 35),Z7383,(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z3996 u76 76) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R (R Z5104 u84 84) u93 93),Z1082,Z1082⟩,⟨Z1972,Z6873,Z1972,Z1972⟩,⟨(R u120 Z2852 120),(R Z7588 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4384 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),Z5279,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2175,(R Z6996 u28 28),Z2175,Z2175⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7755 u28 28),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z654,(R (R Z4762 u76 76) u84 84),Z654,Z654⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5577 u93 93),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z7192 u28 28),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3503⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3789,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z913 u84 84),(R Z4969 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1855,Z6764,Z1855,Z1855⟩,⟨Z2681,Z7455,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z302 7),Z4099,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1118,(R Z5146 u84 84),Z1118,Z1118⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6895,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z2939 57),(R Z7628 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u90 Z485 90),Z4539,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1370,Z5445,Z1370,Z1370⟩,⟨(R u99 Z2224 99),(R Z7043 u28 28),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3352,Z7808,Z3352,Z3352⟩⟩,⟨⟨Z693,(R Z4807 u76 76),Z693,Z693⟩,⟨Z1712,Z5696,Z1712,Z1712⟩,⟨(R u126 Z2394 126),Z7244,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3839,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z967 u67 67) u84 84),Z5010,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1920,(R Z6808 u28 28),Z1920,Z1920⟩,⟨Z2758,(R Z7499 u116 116),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z330 71),(R Z4171 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),Z5210,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 Z2062 120),Z6919,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7673,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4615,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1393,Z5475,Z1393,Z1393⟩,⟨(R u48 Z2249 48),Z7076,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3390⟩,⟨⟨(R u7 Z723 7),(R Z4847 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1746,Z5743,Z1746,Z1746⟩,⟨Z2507,Z7282,Z2507,Z2507⟩,Z3611⟩⟩,⟨⟨⟨Z165,Z3877,Z165,Z165⟩,⟨Z1032,(R Z5062 u84 84),Z1032,Z1032⟩,⟨Z1950,(R Z6842 u28 28),Z1950,Z1950⟩,⟨(R u126 Z2803 126),Z7533,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4248,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5249,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u121 Z2125 121),Z6955,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3071,(R Z7721 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4737 u76 76) u93 93),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1553,(R Z5533 u93 93),Z1553,Z1553⟩,⟨Z2282,Z7146,Z2282,Z2282⟩,Z3446⟩,⟨⟨(R u48 Z771 48),(R Z4892 u76 76),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1764,Z5855,Z1764,Z1764⟩,⟨Z2576,(R Z7318 u116 116),Z2576,Z2576⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3760,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,Z4931,Z864,Z864⟩,⟨Z1833,Z6733,Z1833,Z1833⟩,⟨(R u99 Z2655 99),Z7399,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨Z268,(R Z4036 u76 76),Z268,Z268⟩,⟨Z1092,(R (R Z5113 u84 84) u93 93),Z1092,Z1092⟩,⟨Z1976,(R Z6879 u116 116),Z1976,Z1976⟩,⟨(R u120 Z2858 120),(R Z7593 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4403 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 Z1328 90),Z5299,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2185 u122 122),(R Z7007 u116 116),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7764 u28 28) u116 116),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z664,(R Z4769 u76 76),Z664,Z664⟩,⟨Z1659,Z5658,Z1659,Z1659⟩,⟨Z2348,(R Z7200 u116 116),Z2348,Z2348⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3803,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,(R Z4975 u93 93),Z926,Z926⟩,⟨(R Z1870 u116 116),Z6787,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z2689 u56 56),Z7474,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 Z309 7),Z4115,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1126 u94 94),(R Z5153 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z6899 u116 116),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7635,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z499,Z4556,Z499,Z499⟩,⟨Z1376,Z5452,Z1376,Z1376⟩,⟨(R u99 Z2232 99),Z7054,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3359,Z7814,Z3359,Z3359⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4815 u76 76) u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1726,Z5708,Z1726,Z1726⟩,⟨(R u63 (R u48 Z2411 48) 63),(R (R Z7255 u28 28) u116 116),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z973,Z5019,Z973,Z973⟩,⟨Z1929,Z6818,Z1929,Z1929⟩,⟨(R Z2767 u125 125),Z7508,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z334,Z4195,Z334,Z334⟩,⟨(R u71 Z1163 71),Z5218,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2075 120),Z6926,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7677,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z545 u67 67),Z4680,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z5494,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R u48 Z2255 48),(R Z7097 u28 28),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3420⟩,⟨⟨(R u71 Z739 71),(R Z4854 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1752,Z5756,Z1752,Z1752⟩,⟨(R u57 Z2521 57),Z7294,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3633⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3881,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1053,(R Z5068 u84 84),Z1053,Z1053⟩,⟨Z1954,(R Z6847 u28 28),Z1954,Z1954⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7552,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4328,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u120 Z1212 120),Z5256,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2145,(R Z6972 u28 28),Z2145,Z2145⟩,⟨(R (R Z3097 u28 28) u64 64),Z7729,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z611,(R Z4742 u76 76),Z611,Z611⟩,⟨(R u63 Z1569 63),(R Z5540 u93 93),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2292 u76 76),Z7159,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3454⟩,⟨⟨(R u96 Z798 96),(R Z4906 u84 84),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u99 Z1797 99),Z6217,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2585,Z7332,Z2585,Z2585⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z890 u26 26),(R Z4952 u93 93),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨Z1837,Z6744,Z1837,Z1837⟩,⟨(R Z2661 u116 116),Z7425,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z288,(R Z4051 u84 84),Z288,Z288⟩,⟨Z1102,(R Z5133 u84 84),Z1102,Z1102⟩,⟨(R u7 Z1987 7),Z6886,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2914 120),Z7599,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z453,(R Z4415 u93 93),Z453,Z453⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5308,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2189,(R Z7014 u116 116),Z2189,Z2189⟩,⟨Z3321,Z7772,Z3321,Z3321⟩⟩,⟨⟨Z676,(R Z4775 u76 76),Z676,Z676⟩,⟨(R u65 Z1692 65),Z5666,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2365 62),(R Z7213 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3809,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z941,Z4996,Z941,Z941⟩,⟨Z1894,Z6795,Z1894,Z1894⟩,⟨Z2735,Z7478,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z317 7),(R Z4131 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z5163 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u48 Z2032 48),Z6904,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 Z2961 121),(R Z7643 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z515,Z4575,Z515,Z515⟩,⟨Z1384,Z5459,Z1384,Z1384⟩,⟨Z2238,Z7059,Z2238,Z2238⟩,⟨Z3376,Z7839,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4821 u76 76) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1735,Z5715,Z1735,Z1735⟩,⟨(R u48 Z2459 48),Z7262,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3863,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z980,Z5042,Z980,Z980⟩,⟨Z1939,Z6825,Z1939,Z1939⟩,⟨Z2772,Z7516,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z338 7),Z4209,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),(R Z5225 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2091 57),Z6934,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3034 57),(R Z7691 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z551,Z4695,Z551,Z551⟩,⟨(R Z1469 u61 61),Z5504,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u48 Z2259 48),Z7114,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3427⟩,⟨⟨(R u71 Z746 71),(R Z4863 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1756,Z5777,Z1756,Z1756⟩,⟨(R u121 Z2542 121),Z7301,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3663⟩⟩,⟨⟨⟨Z194,Z3886,Z194,Z194⟩,⟨Z1072,(R Z5090 u84 84),Z1072,Z1072⟩,⟨Z1960,Z6857,Z1960,Z1960⟩,⟨(R u126 Z2818 126),(R Z7568 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4348,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u120 Z1224 120),Z5263,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2159,Z6978,Z2159,Z2159⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7737 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4749 u76 76),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u96 Z1584 96),(R Z5547 u93 93),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u109 Z2325 109),(R Z7168 u116 116),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3470⟩,⟨⟨(R u1 Z817 1),(R Z4911 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1805 99),Z6713,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2605,Z7338,Z2605,Z2605⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3718,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R Z4919 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6723,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R (R Z2612 u116 116) u122 122),Z7367,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z3980 u76 76) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R Z5098 u84 84),Z1077,Z1077⟩,⟨Z1968,Z6870,Z1968,Z1968⟩,⟨(R u63 Z2842 63),Z7582,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4376 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5272,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2167,(R Z6990 u116 116),Z2167,Z2167⟩,⟨(R u62 Z3193 62),(R Z7743 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4757 u76 76) u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u96 Z1640 96),(R Z5572 u93 93),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u109 Z2336 109),Z7182,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3783,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z908 90),Z4964,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u99 Z1849 99),Z6758,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2675,(R Z7449 u28 28),Z2675,Z2675⟩⟩,⟨⟨Z296,(R Z4068 u93 93),Z296,Z296⟩,⟨Z1112,(R Z5142 u84 84),Z1112,Z1112⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z6891 u28 28),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z7620,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨Z473,Z4516,Z473,Z473⟩,⟨(R Z1364 u28 28),(R Z5429 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u99 Z2220 99),(R Z7029 u116 116),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3339,Z7786,Z3339,Z3339⟩⟩,⟨⟨Z683,(R Z4801 u76 76),Z683,Z683⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5678,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7232,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z961,Z5006,Z961,Z961⟩,⟨(R u109 Z1905 109),(R Z6804 u116 116),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2748,Z7492,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z324 71),(R Z4152 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),(R Z5185 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2053 u56 56),Z6913,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7659,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z532,Z4603,Z532,Z532⟩,⟨Z1390,Z5468,Z1390,Z1390⟩,⟨Z2246,Z7070,Z2246,Z2246⟩,Z3385⟩,⟨⟨(R u7 Z719 7),(R Z4840 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1741,Z5738,Z1741,Z1741⟩,⟨(R (R u48 Z2477 48) u64 64),Z7279,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,Z3608⟩⟩,⟨⟨⟨Z162,Z3874,Z162,Z162⟩,⟨(R Z992 u28 28),(R Z5058 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1946,(R Z6837 u116 116),Z1946,Z1946⟩,⟨(R u62 Z2790 62),(R Z7525 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4235,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1183,(R Z5233 u93 93),Z1183,Z1183⟩,⟨(R u121 Z2119 121),(R Z6944 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),Z7701,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z561,(R (R Z4733 u76 76) u84 84),Z561,Z561⟩,⟨(R u62 Z1509 62),(R Z5528 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2270,(R Z7133 u28 28),Z2270,Z2270⟩,Z3441⟩,⟨⟨Z758,(R Z4872 u76 76),Z758,Z758⟩,⟨Z1761,Z5807,Z1761,Z1761⟩,⟨(R u121 Z2551 121),Z7309,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),Z4926,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1830,(R Z6729 u116 116),Z1830,Z1830⟩,⟨Z2635,Z7384,Z2635,Z2635⟩⟩,⟨⟨Z247,(R Z4008 u76 76),Z247,Z247⟩,⟨Z1084,(R (R Z5105 u84 84) u93 93),Z1084,Z1084⟩,⟨Z1973,Z6874,Z1973,Z1973⟩,⟨(R u120 Z2854 120),(R Z7589 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4388 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u90 Z1316 90),Z5280,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2177,(R (R Z6999 u28 28) u116 116),Z2177,Z2177⟩,⟨(R u63 Z3231 63),(R Z7756 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z657,(R (R Z4763 u76 76) u84 84),Z657,Z657⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5579 u93 93),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R (R u109 Z2345 109) u125 125),Z7193,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3505⟩⟩,⟨⟨⟨Z35,Z3799,Z35,Z35⟩,⟨Z917,(R Z4970 u93 93),Z917,Z917⟩,⟨Z1857,Z6773,Z1857,Z1857⟩,⟨Z2682,Z7462,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z304 7),Z4100,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1121,(R Z5148 u84 84),Z1121,Z1121⟩,⟨(R u71 Z2018 71),Z6896,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),(R Z7630 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u90 Z486 90),Z4540,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1372,Z5448,Z1372,Z1372⟩,⟨(R u99 Z2226 99),Z7047,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3353,(R Z7810 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z696,(R Z4809 u76 76),Z696,Z696⟩,⟨Z1717,Z5698,Z1717,Z1717⟩,⟨Z2401,(R Z7248 u28 28),Z2401,Z2401⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3841,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z968 u67 67) u84 84),Z5015,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1924,Z6812,Z1924,Z1924⟩,⟨Z2761,Z7501,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z331 71),(R Z4172 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),Z5211,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2068 120),Z6920,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3020 57),Z7674,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z4616,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z5476,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2252,Z7078,Z2252,Z2252⟩,Z3412⟩,⟨⟨(R u7 Z725 7),(R Z4849 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1749,Z5745,Z1749,Z1749⟩,⟨(R u57 Z2509 57),Z7283,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3613⟩⟩,⟨⟨⟨Z166,Z3878,Z166,Z166⟩,⟨Z1046,(R Z5063 u84 84),Z1046,Z1046⟩,⟨Z1951,(R Z6843 u28 28),Z1951,Z1951⟩,⟨(R u126 Z2806 126),(R Z7537 u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4316 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5252,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6957 u116 116),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R Z3092 u64 64),Z7723,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4739 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1564,(R Z5536 u93 93),Z1564,Z1564⟩,⟨(R Z2289 u112 112),Z7147,(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3447⟩,⟨⟨(R u48 Z776 48),(R Z4896 u76 76),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨(R u99 Z1793 99),Z5858,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2581,Z7320,Z2581,Z2581⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z877,Z4932,Z877,Z877⟩,⟨Z1834,(R Z6738 u28 28),Z1834,Z1834⟩,⟨(R u99 Z2656 99),Z7405,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨Z269,(R Z4041 u76 76),Z269,Z269⟩,⟨Z1097,(R Z5127 u84 84),Z1097,Z1097⟩,⟨Z1977,Z6880,Z1977,Z1977⟩,⟨(R Z2877 u127 127),(R Z7594 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4404 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5301,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2186 u122 122),Z7010,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3317,(R (R Z7766 u28 28) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z669,(R (R Z4770 u76 76) u93 93),Z669,Z669⟩,⟨(R u1 Z1666 1),Z5659,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z7203,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3805,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z935,(R Z4977 u93 93),Z935,Z935⟩,⟨Z1871,Z6789,Z1871,Z1871⟩,⟨(R Z2691 u56 56),Z7475,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u7 Z314 7),Z4116,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1127 u94 94),(R Z5155 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2023 71),Z6900,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2955 121),Z7637,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z503,Z4567,Z503,Z503⟩,⟨Z1377,Z5454,Z1377,Z1377⟩,⟨(R u99 Z2233 99),Z7055,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3372,Z7833,Z3372,Z3372⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4816 u76 76) u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1729,Z5711,Z1729,Z1729⟩,⟨(R u109 Z2438 109),(R Z7256 u28 28),(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3574⟩⟩,⟨⟨⟨Z87,Z3860,Z87,Z87⟩,⟨Z974,Z5023,Z974,Z974⟩,⟨Z1931,(R Z6819 u28 28),Z1931,Z1931⟩,⟨(R Z2769 u125 125),(R Z7510 u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z4196,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),Z5220,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2078 u112 112),Z6928,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7683 u116 116),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z547,Z4685,Z547,Z547⟩,⟨Z1449,Z5495,Z1449,Z1449⟩,⟨Z2256,Z7101,Z2256,Z2256⟩,Z3422⟩,⟨⟨(R u71 Z740 71),(R Z4857 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1753,Z5757,Z1753,Z1753⟩,⟨(R u121 Z2535 121),Z7295,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3635⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3882,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1056,(R Z5069 u84 84),Z1056,Z1056⟩,⟨Z1956,Z6850,Z1956,Z1956⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7553,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4332,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z5258,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2151,Z6973,Z2151,Z2151⟩,⟨Z3107,(R Z7733 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z620,(R Z4745 u76 76),Z620,Z620⟩,⟨(R u63 Z1571 63),(R Z5542 u93 93),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2293 u76 76) u112 112),Z7160,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3456⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z4907 u84 84) u93 93),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u99 Z1799 99),(R Z6409 u28 28),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2586,(R Z7333 u28 28),Z2586,Z2586⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z895 90),Z4954,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1838,(R Z6746 u116 116),Z1838,Z1838⟩,⟨Z2668,Z7428,Z2668,Z2668⟩⟩,⟨⟨Z291,(R Z4052 u84 84),Z291,Z291⟩,⟨Z1103,(R Z5134 u84 84),Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z6887,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2920 120),Z7606,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4416 u93 93),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5419 u93 93),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2196,Z7022,Z2196,Z2196⟩,⟨Z3325,Z7782,Z3325,Z3325⟩⟩,⟨⟨Z677,(R Z4778 u76 76),Z677,Z677⟩,⟨(R u65 Z1694 65),Z5667,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2367 62),(R Z7217 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3818,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z942,Z4997,Z942,Z942⟩,⟨(R Z1895 u45 45),(R Z6796 u28 28),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R Z2740 u61 61),(R Z7484 u116 116),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4132 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z5178 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u48 Z2035 48),(R Z6907 u28 28),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u121 Z2962 121),(R Z7646 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z517,Z4576,Z517,Z517⟩,⟨Z1385,Z5460,Z1385,Z1385⟩,⟨Z2242,Z7062,Z2242,Z2242⟩,⟨Z3378,(R Z7844 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4822 u76 76) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1736,Z5719,Z1736,Z1736⟩,⟨(R u48 Z2461 48),Z7266,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3591⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,⟨Z982,Z5043,Z982,Z982⟩,⟨Z1940,(R Z6827 u116 116),Z1940,Z1940⟩,⟨(R u62 Z2777 62),Z7518,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4211,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),(R Z5226 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2099 57),(R Z6936 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3046 121),(R Z7693 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z553,Z4703,Z553,Z553⟩,⟨(R Z1470 u61 61),(R Z5521 u93 93),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u48 Z2260 48),Z7122,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3428⟩,⟨⟨(R u71 Z748 71),(R Z4864 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1757,Z5781,Z1757,Z1757⟩,⟨(R u121 Z2544 121),Z7303,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3898,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1073 u93 93),(R Z5091 u84 84),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1961,Z6858,Z1961,Z1961⟩,⟨Z2825,Z7569,Z2825,Z2825⟩⟩,⟨⟨Z386,Z4352,Z386,Z386⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5264,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2161,(R Z6980 u116 116),Z2161,Z2161⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7738 u28 28),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z626,(R (R Z4751 u76 76) u84 84),Z626,Z626⟩,⟨(R u96 Z1585 96),(R Z5549 u93 93),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u109 Z2326 109),Z7173,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3471⟩,⟨⟨(R u1 Z823 1),(R Z4912 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1808 99),Z6715,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7341 u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3722,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),Z4922,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6725,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2613,Z7371,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3984 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1078,(R Z5100 u84 84),Z1078,Z1078⟩,⟨Z1969,Z6871,Z1969,Z1969⟩,⟨(R u63 Z2843 63),Z7584,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4379 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5273,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2169,(R Z6992 u28 28),Z2169,Z2169⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z7746 u28 28) u116 116),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z652,(R (R Z4758 u76 76) u84 84),Z652,Z652⟩,⟨(R u96 Z1649 96),(R Z5573 u93 93),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u109 Z2339 109),Z7185,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,(R Z4967 u93 93),Z909,Z909⟩,⟨(R u99 Z1851 99),Z6760,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2676,(R (R Z7451 u28 28) u116 116),Z2676,Z2676⟩⟩,⟨⟨Z297,Z4080,Z297,Z297⟩,⟨Z1114,(R Z5143 u84 84),Z1114,Z1114⟩,⟨(R u71 Z2012 71),Z6892,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),(R Z7621 u116 116),(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u90 Z476 90),Z4532,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1365 u28 28),Z5443,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2222,(R Z7032 u116 116),Z2222,Z2222⟩,⟨Z3341,Z7804,Z3341,Z3341⟩⟩,⟨⟨Z689,(R Z4802 u76 76),Z689,Z689⟩,⟨(R u65 Z1703 65),Z5693,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2391 126),Z7234,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3833,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z964 u67 67) u84 84),Z5007,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u109 Z1911 109),Z6806,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2755,Z7495,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z325 71),(R Z4167 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),(R Z5188 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2057,(R Z6915 u116 116),Z2057,Z2057⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7661,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z535,Z4608,Z535,Z535⟩,⟨Z1391,Z5469,Z1391,Z1391⟩,⟨(R u48 Z2247 48),(R Z7072 u28 28),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3386⟩,⟨⟨(R u7 Z720 7),(R Z4843 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1743,Z5739,Z1743,Z1743⟩,⟨(R (R u48 Z2478 48) u64 64),Z7280,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,Z3609⟩⟩,⟨⟨⟨Z163,Z3875,Z163,Z163⟩,⟨(R Z994 u28 28),(R (R Z5059 u84 84) u93 93),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1948,(R Z6839 u28 28),Z1948,Z1948⟩,⟨(R u62 Z2792 62),(R Z7527 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4240,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1203 u32 32),Z5247,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6947,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z3060 121),Z7708,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z564,(R Z4734 u76 76),Z564,Z564⟩,⟨(R u62 Z1510 62),(R Z5530 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2271,Z7139,Z2271,Z2271⟩,Z3443⟩,⟨⟨(R u48 Z762 48),(R Z4874 u76 76),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1762,Z5809,Z1762,Z1762⟩,⟨Z2556,Z7311,Z2556,Z2556⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3758,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),Z4927,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1831,Z6731,Z1831,Z1831⟩,⟨(R Z2637 u35 35),Z7385,(R Z2637 u35 35),(R Z2637 u35 35)⟩⟩,⟨⟨Z261,(R Z4012 u76 76),Z261,Z261⟩,⟨Z1088,(R (R Z5109 u84 84) u93 93),Z1088,Z1088⟩,⟨Z1974,(R Z6876 u116 116),Z1974,Z1974⟩,⟨(R u120 Z2855 120),(R Z7591 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4399 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1317 90),Z5283,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2180,Z7001,Z2180,Z2180⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7757 u28 28) u116 116),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z660,(R (R Z4764 u76 76) u84 84),Z660,Z660⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5582 u93 93),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R (R u109 Z2346 109) u125 125),Z7196,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3800,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z919,(R Z4973 u93 93),Z919,Z919⟩,⟨Z1859,Z6781,Z1859,Z1859⟩,⟨Z2686,Z7464,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z305 7),Z4103,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1123 u94 94),(R Z5151 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2019 71),Z6897,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),(R Z7633 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4547,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1373,Z5449,Z1373,Z1373⟩,⟨Z2228,Z7049,Z2228,Z2228⟩,⟨Z3355,Z7812,Z3355,Z3355⟩⟩,⟨⟨(R Z699 u94 94),(R Z4811 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1723,Z5700,Z1723,Z1723⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z7251 u28 28),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z969 u67 67),Z5016,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1925,Z6814,Z1925,Z1925⟩,⟨Z2764,Z7503,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z332 71),(R Z4176 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),Z5212,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2069,(R Z6922 u28 28),Z2069,Z2069⟩,⟨(R u57 Z3021 57),Z7675,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z4675,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u90 Z1424 90),Z5477,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u48 Z2253 48),(R Z7080 u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3413⟩,⟨⟨(R u71 Z733 71),(R Z4850 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1750,Z5748,Z1750,Z1750⟩,⟨(R u57 Z2512 57),(R Z7288 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3620⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z3879,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1047,(R Z5064 u84 84),Z1047,Z1047⟩,⟨Z1952,(R Z6844 u28 28),Z1952,Z1952⟩,⟨(R u126 Z2807 126),Z7540,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4324,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5253,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6961 u28 28),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7727,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z599,(R Z4740 u76 76),Z599,Z599⟩,⟨Z1565,(R Z5537 u93 93),Z1565,Z1565⟩,⟨(R (R Z2290 u76 76) u112 112),Z7148,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3449⟩,⟨⟨(R Z779 u32 32),(R Z4899 u76 76),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u99 Z1794 99),Z5864,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2582,(R Z7322 u28 28),Z2582,Z2582⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z885 u26 26),Z4933,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1835,Z6739,Z1835,Z1835⟩,⟨(R u99 Z2658 99),(R Z7413 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z270,(R Z4043 u76 76),Z270,Z270⟩,⟨Z1098,(R Z5128 u84 84),Z1098,Z1098⟩,⟨(R u7 Z1981 7),Z6884,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2907 120),(R (R Z7595 u28 28) u116 116),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z436,(R Z4408 u93 93),Z436,Z436⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5303,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2187 u122 122),Z7011,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3318,(R (R Z7768 u28 28) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z674,(R Z4773 u76 76),Z674,Z674⟩,⟨(R Z1680 u35 35),Z5661,(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨(R u62 (R u48 Z2362 48) 62),Z7209,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3806,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z938,Z4991,Z938,Z938⟩,⟨Z1874,(R Z6791 u116 116),Z1874,Z1874⟩,⟨Z2719,Z7476,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z315 7),(R Z4123 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1128 u94 94),(R Z5159 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2030,Z6901,Z2030,Z2030⟩,⟨(R u121 Z2956 121),Z7639,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z512,Z4568,Z512,Z512⟩,⟨Z1378,Z5455,Z1378,Z1378⟩,⟨Z2234,Z7056,Z2234,Z2234⟩,⟨Z3373,Z7837,Z3373,Z3373⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4817 u76 76) u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1732,Z5712,Z1732,Z1732⟩,⟨(R u109 Z2440 109),Z7259,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3861,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z976,Z5024,Z976,Z976⟩,⟨Z1936,Z6820,Z1936,Z1936⟩,⟨(R Z2770 u125 125),(R Z7512 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4199 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),(R Z5223 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,Z6932,Z2083,Z2083⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7685 u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z548,Z4687,Z548,Z548⟩,⟨Z1461,Z5497,Z1461,Z1461⟩,⟨Z2257,Z7103,Z2257,Z2257⟩,Z3424⟩,⟨⟨(R u71 Z742 71),(R Z4859 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1754,Z5759,Z1754,Z1754⟩,⟨(R u121 Z2538 121),(R Z7297 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3641⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z3883,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1062,(R Z5071 u84 84),Z1062,Z1062⟩,⟨Z1957,Z6852,Z1957,Z1957⟩,⟨(R u126 Z2815 126),(R Z7555 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4336,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u96 Z1222 96),Z5259,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2154,Z6974,Z2154,Z2154⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7735 u28 28),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4746 u76 76),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u63 Z1572 63),(R Z5545 u93 93),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z7161 u116 116),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3458⟩,⟨⟨Z811,(R Z4909 u84 84),Z811,Z811⟩,⟨(R u99 Z1802 99),(R Z6453 u28 28),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2593,Z7334,Z2593,Z2593⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3778,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z897,Z4955,Z897,Z897⟩,⟨(R u99 Z1845 99),Z6749,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2669,Z7438,Z2669,Z2669⟩⟩,⟨⟨Z293,Z4056,Z293,Z293⟩,⟨Z1105,(R Z5136 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z6888,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z7608,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨Z462,Z4473,Z462,Z462⟩,⟨Z1341,(R Z5422 u93 93),Z1341,Z1341⟩,⟨(R Z2210 u35 35),Z7023,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3326,Z7783,Z3326,Z3326⟩⟩,⟨⟨Z678,(R Z4780 u76 76),Z678,Z678⟩,⟨(R u65 Z1695 65),Z5668,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2368 62),Z7221,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z943,Z4998,Z943,Z943⟩,⟨(R Z1897 u45 45),Z6797,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R Z2741 u61 61),Z7489,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4136 u84 84) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R Z5179 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u48 Z2041 48),Z6909,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u121 Z2963 121),(R (R Z7650 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z518,Z4583,Z518,Z518⟩,⟨Z1386,Z5462,Z1386,Z1386⟩,⟨(R u48 Z2243 48),Z7064,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3380⟩,⟨⟨(R u7 Z713 7),(R (R Z4824 u76 76) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1738,Z5720,Z1738,Z1738⟩,⟨(R u48 Z2463 48),Z7267,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3593⟩⟩,⟨⟨⟨Z152,Z3866,Z152,Z152⟩,⟨Z983,Z5045,Z983,Z983⟩,⟨Z1942,(R Z6829 u28 28),Z1942,Z1942⟩,⟨(R u62 Z2780 62),(R Z7520 u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4212,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),(R Z5229 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2112 121),Z6937,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3047 121),(R (R Z7695 u28 28) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z555,Z4704,Z555,Z555⟩,⟨(R Z1471 u61 61),(R Z5522 u93 93),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u48 Z2261 48),Z7124,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3434⟩,⟨⟨(R u71 Z749 71),(R Z4866 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1758,Z5784,Z1758,Z1758⟩,⟨(R u121 Z2547 121),(R Z7305 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3976 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1074 u93 93),(R Z5093 u84 84),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1963,Z6859,Z1963,Z1963⟩,⟨(R u63 Z2836 63),Z7572,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z387,Z4356,Z387,Z387⟩,⟨Z1235,Z5266,Z1235,Z1235⟩,⟨Z2162,Z6983,Z2162,Z2162⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R Z7739 u28 28) u116 116),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u109 Z629 109),(R (R Z4753 u76 76) u84 84),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5553 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u109 Z2330 109),Z7174,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3472⟩,⟨⟨(R u65 Z840 65),(R Z4915 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6716,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R (R Z2608 u116 116) u122 122),Z7347,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3713⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38684 ok38684)
