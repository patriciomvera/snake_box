import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s19026 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954863182198292534) (lf 155653) (lf 155653)) (node (lf 91880723694654925561987088) (lf 9150639022727563657306) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128108474179749) (lf 3441021)) (node (node (lf 1812111379) (lf 1035933474257109050) (lf 1812111379) (lf 1812111379)) (node (lf 106115288670369) (lf 1130522264463933472) (lf 106115288670369) (lf 106115288670369)) (lf 1974385) (lf 9150359765465805717532)) (node (node (lf 119857237680274) (lf 7896161332227578953792) (lf 119857237680274) (lf 119857237680274)) (node (lf 14698586323) (lf 1044942874816839688) (lf 14698586323) (lf 14698586323)) (lf 761917) (lf 9150611967044938924060)) (node (node (lf 1026915284114751620) (lf 126458199326806) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50033349713947) (lf 107764488454212) (lf 50033349713947) (lf 50033349713947)) (lf 3244331) (lf 7822239236948668891180))) (node (node (node (lf 1409359877) (lf 7822320307239519846454) (lf 1409359877) (lf 1409359877)) (node (lf 12013838485) (lf 1130491476527284232) (lf 12013838485) (lf 12013838485)) (lf 16577781927) (lf 11543085067)) (node (node (lf 10537312403) (lf 15033172026) (lf 10537312403) (lf 10537312403)) (node (lf 117111478853827) (lf 138000118448170) (lf 117111478853827) (lf 117111478853827)) (lf 13651122103079349665842) (lf 1026906483658801180)) (node (node (lf 720662262378037388) (lf 9150611986836148224064) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 119311307530437) (lf 101165002522644) (lf 119311307530437) (lf 119311307530437)) (lf 17248952513) (lf 981884780365135912)) (node (node (lf 26940786647049) (lf 128658162139236) (lf 26940786647049) (lf 26940786647049)) (node (lf 14832853149) (lf 127557845057616) (lf 14832853149) (lf 14832853149)) (lf 3424597) (lf 1035922479140782124))) (node (node (node (lf 73735) (lf 8265096208204882935862) (lf 73735) (lf 73735)) (node (lf 1107986125593821334) (lf 1130488178797658132) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1117024664621449416) (lf 15301640199)) (node (node (lf 118209782145171) (lf 1026940568519524410) (lf 118209782145171) (lf 118209782145171)) (node (lf 1892553) (lf 16844980298) (lf 1892553) (lf 1892553)) (lf 8121147495) (lf 7822320292945868685340)) (node (node (lf 53328528777233) (lf 8412679177889687191624) (lf 53328528777233) (lf 53328528777233)) (node (lf 1777753) (lf 84668704178202) (lf 1777753) (lf 1777753)) (lf 3244301) (lf 1053947873035026472)) (node (node (lf 33538393350187) (lf 8486484175180238897236) (lf 33538393350187) (lf 33538393350187)) (lf 12986944728738600517712) (lf 3424613) (lf 8633977040986658373676))) (node (node (node (lf 10470137988) (lf 8412724203990356328502) (lf 10470137988) (lf 10470137988)) (node (lf 3959775259) (lf 1130493676758532122) (lf 3959775259) (lf 3959775259)) (lf 7584194661) (lf 864776894657396764)) (node (node (lf 14564139157) (lf 8043681241621995257920) (lf 14564139157) (lf 14564139157)) (node (lf 15638012041) (lf 6125039683181291503624) (lf 15638012041) (lf 15638012041)) (lf 2039929) (lf 8412670146501176623132)) (node (node (lf 15235063971) (lf 8634112164368642523208) (lf 15235063971) (lf 15235063971)) (node (lf 136903762043081) (lf 972878685722574886) (lf 136903762043081) (lf 136903762043081)) (lf 3277079) (lf 1117009263874179112)) (node (node (lf 3288719403) (lf 8634058128869695373398) (lf 3288719403) (lf 3288719403)) (lf 15772459235) (lf 3482023) (lf 8855392013067104190508)))) (node (node (node (node (lf 548883) (lf 1026920777309962294) (lf 548883) (lf 548883)) (node (lf 12886352044) (lf 9150612004428334268512) (lf 12886352044) (lf 12886352044)) (lf 1062975421309026468) (lf 3359103)) (node (node (lf 14161191059) (lf 13422362682) (lf 14161191059) (lf 14161191059)) (node (lf 140750441808032) (lf 137999715909668) (lf 140750441808032) (lf 140750441808032)) (lf 1657386792662171696) (lf 100066027552796)) (node (node (lf 1286173) (lf 9150539929242110165056) (lf 1286173) (lf 1286173)) (node (lf 14430134467) (lf 972852293685411848) (lf 14430134467) (lf 14430134467)) (lf 2056413) (lf 864785690750451752)) (node (node (lf 88858040197222780681601030) (lf 123159932829786) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 137453719216338) (lf 118759604551760) (lf 137453719216338) (lf 137453719216338)) (lf 3391803) (lf 8412535047308448284716))) (node (node (node (lf 2483134469) (lf 9150485880549023481910) (lf 2483134469) (lf 2483134469)) (node (lf 101167016476820) (lf 1130500272620437512) (lf 101167016476820) (lf 101167016476820)) (lf 128108608659657) (lf 1026920777309929483)) (node (node (lf 14295474325) (lf 16107044922) (lf 14295474325) (lf 14295474325)) (node (lf 117111478853765) (lf 138000521052208) (lf 117111478853765) (lf 117111478853765)) (lf 2023603) (lf 1116978477548388380)) (node (node (lf 990879889489035404) (lf 119860189937736) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 990910679573217428) (lf 882806692101259286) (lf 990910679573217428) (lf 990910679573217428)) (lf 3252619) (lf 109955995090984)) (node (node (lf 32438613270563) (lf 131956831289446) (lf 32438613270563) (lf 32438613270563)) (lf 1008927827197329564) (lf 3424599) (lf 7379562415175108132908))) (node (node (node (lf 9740205138888510980100) (lf 8043744286519220420662) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953526455) (lf 137998642298900) (lf 12953526455) (lf 12953526455)) (lf 61030076604459) (lf 1026937269984591883)) (node (node (lf 12416376981) (lf 1117012562409111610) (lf 12416376981) (lf 12416376981)) (node (lf 15503909059) (lf 16845094992) (lf 15503909059) (lf 15503909059)) (lf 974935) (lf 116558702215196)) (node (node (lf 10625756967207516225552) (lf 8265123239698251857992) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 53332287348809) (lf 127555698163744) (lf 53332287348809) (lf 53332287348809)) (lf 3211535) (lf 1053952271081603112)) (node (node (lf 90673421184014633310388236) (lf 8412724220483030745172) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 123709823844512) (lf 3424615) (lf 117659287601196))) (node (node (node (lf 1140957193) (lf 9150593966940080570422) (lf 1140957193) (lf 1140957193)) (node (lf 4094124061) (lf 138001058578458) (lf 4094124061) (lf 4094124061)) (lf 15906726117) (lf 6715389547731715719196)) (node (node (lf 14564139145) (lf 8633977051981774651456) (lf 14564139145) (lf 14564139145)) (node (lf 58829979607107) (lf 6272640657369000624136) (lf 58829979607107) (lf 58829979607107)) (lf 141303956185305) (lf 8265105201110486532124)) (node (node (lf 12013887651) (lf 9150639012831959007304) (lf 12013887651) (lf 12013887651)) (node (lf 15101272277) (lf 101166478917674) (lf 15101272277) (lf 15101272277)) (lf 3277083) (lf 1117010363385823272)) (node (node (lf 7449468971) (lf 8855446079352376918102) (lf 7449468971) (lf 7449468971)) (lf 15504007363) (lf 3375481) (lf 8486466138791496826924)))) (node (node (node (node (lf 1335429) (lf 105565330604086) (lf 1335429) (lf 1335429)) (node (lf 1466419) (lf 9150639026026098540640) (lf 1466419) (lf 1466419)) (lf 65428391780391) (lf 3473791)) (node (node (lf 46731190509587) (lf 1008916274136809530) (lf 46731190509587) (lf 46731190509587)) (node (lf 1614019) (lf 138001058676774) (lf 1614019) (lf 1614019)) (lf 140753663525096) (lf 8412535038512355262492)) (node (node (lf 18143888187405) (lf 8265123235300205346880) (lf 18143888187405) (lf 18143888187405)) (node (lf 8043744303020015894674) (lf 882806691430170636) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140754267504860) (lf 963864884028997672)) (node (node (lf 127005875298467) (lf 131956025983066) (lf 127005875298467) (lf 127005875298467)) (node (lf 6510321755) (lf 127557845844056) (lf 6510321755) (lf 6510321755)) (lf 3547567) (lf 864785690750566444))) (node (node (node (lf 11074084997) (lf 123157516910646) (lf 11074084997) (lf 11074084997)) (node (lf 3691405351) (lf 1130522262853320712) (lf 3691405351) (lf 3691405351)) (lf 136905372803301) (lf 119852807700491)) (node (node (lf 10537312389) (lf 1008922871206674490) (lf 10537312389) (lf 10537312389)) (node (lf 954873085387358340) (lf 16845832266) (lf 954873085387358340) (lf 954873085387358340)) (lf 1859763) (lf 7896071240443822080028)) (node (node (lf 6375612447) (lf 7896161336625625464904) (lf 6375612447) (lf 6375612447)) (node (lf 1761367) (lf 828755800259641370) (lf 1761367) (lf 1761367)) (lf 3482023) (lf 125351036928040)) (node (node (lf 90068884532267569981440010) (lf 136355548954736) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 6510338079) (lf 3440987) (lf 8043645201829859950636))) (node (node (node (lf 221195) (lf 8855401025763917086774) (lf 221195) (lf 221195)) (node (lf 16711688377) (lf 1130496975025029142) (lf 16711688377) (lf 16711688377)) (lf 137454793089250) (lf 1026940568519524363)) (node (node (lf 14563942551) (lf 1117018059967332410) (lf 14563942551) (lf 14563942551)) (node (lf 48933703852101) (lf 16846225518) (lf 48933703852101) (lf 48933703852101)) (lf 7986667575) (lf 125354795368476)) (node (node (lf 15101075617) (lf 9150566955237920948296) (lf 15101075617) (lf 15101075617)) (node (lf 66526963769429) (lf 7969786163542802956324) (lf 66526963769429) (lf 66526963769429)) (lf 3326223) (lf 15033172008)) (node (node (lf 97318390292621) (lf 8634103163766457532500) (lf 97318390292621) (lf 97318390292621)) (lf 1859683) (lf 3441003) (lf 126455380754476))) (node (node (node (lf 2214731785) (lf 8634112154473037873206) (lf 2214731785) (lf 2214731785)) (node (lf 532539) (lf 137999044821018) (lf 532539) (lf 532539)) (lf 15906676909) (lf 94568469331996)) (node (node (lf 972878685320429704) (lf 117660629778496) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 62128917192777) (lf 7969759126551875895304) (lf 62128917192777) (lf 62128917192777)) (lf 1153058410315055288) (lf 8634058096983858167836)) (node (node (lf 55528357437477) (lf 125358553464916) (lf 55528357437477) (lf 55528357437477)) (node (lf 136904298930377) (lf 93464797249578) (lf 136904298930377) (lf 136904298930377)) (lf 3211553) (lf 1026943867054456872)) (node (node (lf 1450033) (lf 8855491115348650704982) (lf 1450033) (lf 1450033)) (lf 1876069) (lf 3473785) (lf 8634058105779951190060)))) (node (node (node (node (lf 1597603) (lf 8486367065097252634678) (lf 1597603) (lf 1597603)) (node (lf 1466515) (lf 1130480481410842632) (lf 1466515) (lf 1466515)) (lf 15638257891) (lf 105557411561479)) (node (node (lf 1243039678052057092) (lf 1117002666804314170) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1859779) (lf 137999850258470) (lf 1859779) (lf 1859779)) (lf 140753663492272) (lf 954848888547131420)) (node (node (lf 85837127663781805736230924) (lf 9150566950839874437184) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 102762974726248130400632900) (lf 76972122783756) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17249018097) (lf 1035922479140667432)) (node (node (lf 15436529831) (lf 128657893703776) (lf 15436529831) (lf 15436529831)) (node (lf 6510321693) (lf 15570763886) (lf 6510321693) (lf 6510321693)) (lf 3178833) (lf 963864884029112364))) (node (node (node (lf 13221601413) (lf 131953610063926) (lf 13221601413) (lf 13221601413)) (node (lf 1107986675685277862) (lf 1130500272888872972) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 1117024664621465828) (lf 1026926274868150279)) (node (node (lf 10256777031044682629126) (lf 1008923970718318650) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1646787) (lf 16845832286) (lf 1646787) (lf 1646787)) (lf 958565) (lf 8486367050803601473564)) (node (node (lf 6375596055) (lf 8855392028460266979400) (lf 6375596055) (lf 6375596055)) (node (lf 14564384979) (lf 101165405126682) (lf 14564384979) (lf 14564384979)) (lf 3227913) (lf 981890277923356712)) (node (node (lf 15704883371) (lf 8634040113371674230868) (lf 15704883371) (lf 15704883371)) (lf 53332690018385) (lf 3490145) (lf 8855301941074556616748))) (node (node (node (lf 9887580933094851559428) (lf 8486484158687564480566) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4094124075) (lf 1130522263792844822) (lf 4094124075) (lf 4094124075)) (lf 1941613) (lf 1117021358502264839)) (node (node (lf 10805747849) (lf 1117021358502264890) (lf 10805747849) (lf 10805747849)) (node (lf 15638012101) (lf 5682272789415183171592) (lf 15638012101) (lf 15638012101)) (lf 16577781975) (lf 136349911810076)) (node (node (lf 2886000675) (lf 8855446071655795523656) (lf 2886000675) (lf 2886000675)) (node (lf 14564384981) (lf 1044928583178731558) (lf 14564384981) (lf 14564384981)) (lf 3277077) (lf 963886874261880872)) (node (node (lf 1062946280693907620) (lf 8855491114249139077204) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 7181492323) (lf 3375473) (lf 7896161321232462676012))) (node (node (node (lf 5436088337) (lf 954868679756480570) (lf 5436088337) (lf 5436088337)) (node (lf 4362575921) (lf 1130496975696117792) (lf 4362575921) (lf 4362575921)) (lf 7449960551) (lf 8412490002516081475612)) (node (node (lf 85231410240267290920763402) (lf 126456722931776) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5839167571) (lf 101164197216264) (lf 5839167571) (lf 5839167571)) (lf 2056411) (lf 8634085118581622439964)) (node (node (lf 11611185285) (lf 136353669906516) (lf 11611185285) (lf 11611185285)) (node (lf 9150593986187843240136) (lf 127555698294832) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3309863) (lf 819749694074175532)) (node (node (lf 62125695672361) (lf 8855446081551400173658) (lf 62125695672361) (lf 62125695672361)) (lf 13134604257418382180388) (lf 3219847) (lf 8634112148975479734316))))) (node (node (node (node (node (lf 286725) (lf 963870381587251254) (lf 286725) (lf 286725)) (node (lf 91882494582086001678942224) (lf 9150666044325327929434) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1062977070778040516) (lf 3473789)) (node (node (lf 1812127763) (lf 1053947873035026490) (lf 1812127763) (lf 1812127763)) (node (lf 106115221553312) (lf 137999447474208) (lf 106115221553312) (lf 106115221553312)) (lf 62129856946257) (lf 819740897981153308)) (node (node (lf 14631010459) (lf 8043735284817523802176) (lf 14631010459) (lf 14631010459)) (node (lf 14295916739) (lf 972852292208902152) (lf 14295916739) (lf 14295916739)) (lf 1711431637323710524) (lf 9150638988642703196188)) (node (node (lf 1368103) (lf 128657222615126) (lf 1368103) (lf 1368103)) (node (lf 12765570287955625000986) (lf 12348686410) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3309867) (lf 7896026213243641315372))) (node (node (node (lf 2483101701) (lf 7896107283534492270646) (lf 2483101701) (lf 2483101701)) (node (lf 12416491669) (lf 1130493675550572552) (lf 12416491669) (lf 12416491669)) (lf 1108013067185963174) (lf 1026915279751708683)) (node (node (lf 117108525670547) (lf 15301640250) (lf 117108525670547) (lf 117108525670547)) (node (lf 125907571876035) (lf 138000118562858) (lf 125907571876035) (lf 125907571876035)) (lf 2056439) (lf 1035913683047759900)) (node (node (lf 990879889489084564) (lf 8855473088855513284672) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117112149942421) (lf 127555698065428) (lf 117112149942421) (lf 117112149942421)) (lf 17248821441) (lf 1026920777309929512)) (node (node (lf 1333091880732508196) (lf 131956697071716) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 15101305045) (lf 7382745168) (lf 15101305045) (lf 15101305045)) (lf 3490133) (lf 1053936877918699564))) (node (node (node (lf 188423) (lf 8486457137089800208438) (lf 188423) (lf 188423)) (node (lf 12953526455) (lf 1130496974890811412) (lf 12953526455) (lf 12953526455)) (lf 1925227) (lf 15435874315)) (node (node (lf 117659959222418) (lf 1035947767908483130) (lf 117659959222418) (lf 117659959222418)) (node (lf 15503909065) (lf 138003205521482) (lf 15503909065) (lf 15503909065)) (lf 8121147479) (lf 7896107269240841109532)) (node (node (lf 53330676293661) (lf 8634040106774604464200) (lf 53330676293661) (lf 53330676293661)) (node (lf 53332287348821) (lf 1044953871141240858) (lf 53332287348821) (lf 53332287348821)) (lf 3260685) (lf 13422362664)) (node (node (lf 26941055131661) (lf 8634058127770183745620) (lf 26941055131661) (lf 26941055131661)) (lf 12986944728738600517664) (lf 3457381) (lf 8855337969871575646252))) (node (node (node (lf 11543879812) (lf 8486511180285328752694) (lf 11543879812) (lf 11543879812)) (node (lf 11584825526706189451290) (lf 1130494776270176282) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 7584194605) (lf 10469310492)) (node (node (lf 12416458889) (lf 8265042170506912530496) (lf 12416458889) (lf 12416458889)) (node (lf 128107668906181) (lf 828750301493461000) (lf 128107668906181) (lf 128107668906181)) (lf 1693419988264583256) (lf 8486457122796149047324)) (node (node (lf 11476983971) (lf 8855473093253559795784) (lf 11476983971) (lf 11476983971)) (node (lf 14564384969) (lf 101166210596902) (lf 14564384969) (lf 14564384969)) (lf 3162395) (lf 981902372551442472)) (node (node (lf 401455) (lf 8855419057754612645974) (lf 401455) (lf 401455)) (lf 15369789635) (lf 3359091) (lf 9150539918246993887276)))) (node (node (node (node (lf 548899) (lf 1035927976698921014) (lf 548899) (lf 548899)) (node (lf 16107577516) (lf 8634112177562782056544) (lf 16107577516) (lf 16107577516)) (lf 1062977070777794724) (lf 3383707)) (node (node (lf 10403111059) (lf 954873077803057210) (lf 10403111059) (lf 10403111059)) (node (lf 1153027619828400288) (lf 137999716040740) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 1657386792527724592) (lf 7822239228152575868956)) (node (node (lf 18143888236565) (lf 8043744292016778559552) (lf 18143888236565) (lf 18143888236565)) (node (lf 14430134419) (lf 828755799320117260) (lf 14430134419) (lf 14430134419)) (lf 2105581) (lf 900814488306286632)) (node (node (lf 88859811084653856798556166) (lf 125358956118106) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1126020867820241050) (lf 15570763856) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3350935) (lf 8633895976193365557292))) (node (node (node (lf 4630618117) (lf 116560447045686) (lf 4630618117) (lf 4630618117)) (node (lf 11946721428) (lf 138001058430984) (lf 11946721428) (lf 11946721428)) (lf 136905372803303) (lf 475143)) (node (node (lf 1220741) (lf 16643981370) (lf 1220741) (lf 1220741)) (node (lf 125907571875973) (lf 138000521101360) (lf 125907571875973) (lf 125907571875973)) (lf 2056419) (lf 7379562406379015110684)) (node (node (lf 2214846491) (lf 123158724870216) (lf 2214846491) (lf 2214846491)) (node (lf 972894631594852500) (lf 101165136740374) (lf 972894631594852500) (lf 972894631594852500)) (lf 3285391) (lf 475176)) (node (node (lf 58827831877675) (lf 136354877866086) (lf 58827831877675) (lf 58827831877675)) (lf 53332690034775) (lf 3490135) (lf 105564659515436))) (node (node (node (lf 79791760605864921497911300) (lf 8265105215404137693238) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 136902151184567) (lf 1130488178931875862) (lf 136902151184567) (lf 136902151184567)) (lf 13355938164705535475754) (lf 1026938369496236043)) (node (node (lf 14563860629) (lf 1026943867054456890) (lf 14563860629) (lf 14563860629)) (node (lf 1892567) (lf 16845226064) (lf 1892567) (lf 1892567)) (lf 974903) (lf 117658213859356)) (node (node (lf 12953329821) (lf 8412697192288196706376) (lf 12953329821) (lf 12953329821)) (node (lf 66526963769431) (lf 1044953871543894048) (lf 66526963769431) (lf 66526963769431)) (lf 3244303) (lf 14227767336)) (node (node (lf 90673421238057828838834188) (lf 8634085149367948017748) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 140752589652128) (lf 3457383) (lf 119858310889516))) (node (node (node (lf 2214731789) (lf 8634103147273783115830) (lf 2214731789) (lf 2214731789)) (node (lf 4362575917) (lf 1130511268944838682) (lf 4362575917) (lf 4362575917)) (lf 15906726061) (lf 774704901707366428)) (node (node (lf 972865490509791368) (lf 8855337980866691924032) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1486237360089219082) (lf 747672309900558344) (lf 1486237360089219082) (lf 1486237360089219082)) (lf 136904835801273) (lf 8634040082585348653084)) (node (node (lf 15235113123) (lf 117661971955796) (lf 15235113123) (lf 15235113123)) (node (lf 136903762026697) (lf 972878685991010346) (lf 136903762026697) (lf 136903762026697)) (lf 3293467) (lf 1008926169741606952)) (node (node (lf 385063) (lf 9150593984532266614870) (lf 385063) (lf 385063)) (lf 15504007331) (lf 3408249) (lf 8855401020266358947884)))) (node (node (node (node (lf 1597573) (lf 7822284278442500816950) (lf 1597573) (lf 1597573)) (node (lf 3959873587) (lf 9150666047623862812768) (lf 3959873587) (lf 3959873587)) (lf 1612353545167495266) (lf 3506559)) (node (node (lf 46731190509573) (lf 1026930672914726970) (lf 46731190509573) (lf 46731190509573)) (node (lf 14161584323) (lf 137999849963558) (lf 14161584323) (lf 14161584323)) (lf 1153054011597586608) (lf 8486322014807327686684)) (node (node (lf 51129505521677) (lf 8412697187890150195264) (lf 51129505521677) (lf 51129505521677)) (node (lf 1744981) (lf 101164465602572) (lf 1744981) (lf 1744981)) (lf 974959) (lf 981879282806915112)) (node (node (lf 12215181474) (lf 136354072559706) (lf 12215181474) (lf 12215181474)) (node (lf 6241869909) (lf 118759604731992) (lf 6241869909) (lf 6241869909)) (lf 3178821) (lf 900814488306401324))) (node (node (node (lf 13221568645) (lf 125356540198966) (lf 13221568645) (lf 13221568645)) (node (lf 3691405335) (lf 137997836861448) (lf 3691405335) (lf 3691405335)) (lf 132506789388489) (lf 125351036928011)) (node (node (lf 14295474325) (lf 1026937269984591930) (lf 14295474325) (lf 14295474325)) (node (lf 1026930679425286276) (lf 16845832272) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1728691) (lf 8043645193033766928412)) (node (node (lf 2080595991) (lf 8265096218100487585864) (lf 2080595991) (lf 2080595991)) (node (lf 52232775720983) (lf 765696605356900378) (lf 52232775720983) (lf 52232775720983)) (lf 3514795) (lf 136347495383080)) (node (node (lf 129204227498147) (lf 8265105231896812109908) (lf 129204227498147) (lf 129204227498147)) (lf 6376087639) (lf 3318163) (lf 8412580083304722071596))) (node (node (node (lf 352267) (lf 9150548930943806783542) (lf 352267) (lf 352267)) (node (lf 2039993) (lf 1130500273559961622) (lf 2039993) (lf 2039993)) (lf 137454793089194) (lf 1026943867054456839)) (node (node (lf 12416376969) (lf 1053968763756265530) (lf 12416376969) (lf 12416376969)) (node (lf 44535120437257) (lf 5903588682303826657288) (lf 44535120437257) (lf 44535120437257)) (lf 16712130791) (lf 126454307012636)) (node (node (lf 123158188531868) (lf 8412724213885960978504) (lf 123158188531868) (lf 123158188531868)) (node (lf 66526426865737) (lf 127555698196516) (lf 66526426865737) (lf 66526426865737)) (lf 3178773) (lf 15301640232)) (node (node (lf 95119232770189) (lf 8855464092651374805076) (lf 95119232770189) (lf 95119232770189)) (lf 6913040483) (lf 3285391) (lf 128654404042796))) (node (node (node (lf 3288473609) (lf 8855491097756464660534) (lf 3288473609) (lf 3288473609)) (node (lf 532535) (lf 137999044952090) (lf 532535) (lf 532535)) (lf 62129856929895) (lf 7822194192156302082076)) (node (node (lf 972878685320413320) (lf 119859653066816) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1513262256791027728) (lf 765686710825992200) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 1121531562716496056) (lf 8855419025868775440412)) (node (node (lf 11611185315) (lf 126458065109076) (lf 11611185315) (lf 11611185315)) (node (lf 15101272265) (lf 882806693846089776) (lf 15101272265) (lf 15101272265)) (lf 3244321) (lf 1035951066443415592)) (node (node (lf 35737416622121) (lf 9150639020528540401750) (lf 35737416622121) (lf 35737416622121)) (lf 13134604257418382426180) (lf 3506553) (lf 8855419034664868462636)))) (node (node (node (node (lf 106663500726404) (lf 8633941017687197483062) (lf 106663500726404) (lf 106663500726404)) (node (lf 12282388643) (lf 1130484879457419272) (lf 12282388643) (lf 12282388643)) (lf 128108608643239) (lf 327691)) (node (node (lf 1243039678521843716) (lf 14227767354) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1613893) (lf 1130500274902138922) (lf 1613893) (lf 1613893)) (lf 1153054011597586608) (lf 963856087936090140)) (node (node (lf 88521223397525) (lf 8486511185782886891584) (lf 88521223397525) (lf 88521223397525)) (node (lf 102762974726248130400632852) (lf 1044953870201716748) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17249018081) (lf 1116987273641295912)) (node (node (lf 26940786663461) (lf 131956428636256) (lf 26940786663461) (lf 26940786663461)) (node (lf 6241820701) (lf 127556502814788) (lf 6241820701) (lf 6241820701)) (lf 3342673) (lf 981879282807029804))) (node (node (node (lf 11074183301) (lf 136351656640566) (lf 11074183301) (lf 11074183301)) (node (lf 1107986675685277846) (lf 137998105133068) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 1080992019110461640) (lf 1053947873035026439)) (node (node (lf 84023517546408279781031942) (lf 1026938369496236090) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14430052547) (lf 16846225592) (lf 14430052547) (lf 14430052547)) (lf 958549) (lf 8633941003393546321948)) (node (node (lf 778271) (lf 9150539933640156676168) (lf 778271) (lf 778271)) (node (lf 16577667287) (lf 101165405175834) (lf 16577667287) (lf 16577667287)) (lf 3260681) (lf 1008911876090232872)) (node (node (lf 128654404575394) (lf 8855401042256591503444) (lf 128654404575394) (lf 128654404575394)) (lf 53332690018337) (lf 3514795) (lf 7822320301741961707564))) (node (node (node (lf 9887652990688889487364) (lf 8634058111277509328950) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4094124059) (lf 137998776385558) (lf 4094124059) (lf 4094124059)) (lf 7584194667) (lf 1117021358502264843)) (node (node (lf 12416458901) (lf 109964048269376) (lf 12416458901) (lf 12416458901)) (node (lf 13490495625) (lf 5903633718300100444168) (lf 13490495625) (lf 13490495625)) (lf 16577781943) (lf 7896161312436369653788)) (node (node (lf 11208532131) (lf 9150593976835685220424) (lf 11208532131) (lf 11208532131)) (node (lf 123709622509769) (lf 7969786164642314584102) (lf 123709622509769) (lf 123709622509769)) (lf 3162391) (lf 981901273039798312)) (node (node (lf 1062946280693907596) (lf 9150639019429028773972) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 6913024067) (lf 3408241) (lf 8265096202707324796972))) (node (node (node (lf 5436219409) (lf 981890277923356730) (lf 5436219409) (lf 5436219409)) (node (lf 4362575905) (lf 1130500274231050272) (lf 4362575905) (lf 4362575905)) (lf 7449960495) (lf 8486276978811053899804)) (node (node (lf 85232590831888008332066826) (lf 128655746220096) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6107603027) (lf 972878683709308936) (lf 6107603027) (lf 6107603027)) (lf 958525) (lf 8486529180390187106332)) (node (node (lf 15369347237) (lf 119861129461846) (lf 15369347237) (lf 15369347237)) (node (lf 1794139) (lf 107764488208452) (lf 1794139) (lf 1794139)) (lf 3408169) (lf 7084369473998944649260)) (node (node (lf 62126769446957) (lf 9150612001129799385178) (lf 62126769446957) (lf 62126769446957)) (lf 128108474425541) (lf 3375485) (lf 864791188308705334))))) (node (node (node (node (node (lf 548869) (lf 981884780365168694) (lf 548869) (lf 548869)) (node (lf 91882494649641645491159056) (lf 8634103170363527299168) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 1062977070778040484) (lf 3506557)) (node (node (lf 10134659219) (lf 1080969471201902650) (lf 10134659219) (lf 10134659219)) (node (lf 140750441873584) (lf 137999447605280) (lf 140750441873584) (lf 140750441873584)) (lf 62129856716849) (lf 7084369465202851627036)) (node (node (lf 119857237680274) (lf 8265096213702441074752) (lf 119857237680274) (lf 119857237680274)) (node (lf 14295916691) (lf 127552476282888) (lf 14295916691) (lf 14295916691)) (lf 2105595) (lf 819749693805658152)) (node (node (lf 30239724216359) (lf 131955757547606) (lf 30239724216359) (lf 30239724216359)) (node (lf 12765570287955624935450) (lf 12348801098) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3391789) (lf 8043600165833586163756))) (node (node (node (lf 4630585349) (lf 8265042165009354391606) (lf 4630585349) (lf 4630585349)) (node (lf 12349489316) (lf 1130494775062216712) (lf 12349489316) (lf 12349489316)) (lf 132506789404901) (lf 1053936877918584843)) (node (node (lf 14295408787) (lf 15435874362) (lf 14295408787) (lf 14295408787)) (node (lf 125908377182403) (lf 138000118693930) (lf 125908377182403) (lf 125908377182403)) (lf 2023651) (lf 1053928081825677340)) (node (node (lf 990879889489084556) (lf 8855491103254022799424) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 121510330671253) (lf 81370169294868) (lf 121510330671253) (lf 121510330671253)) (lf 1157561459784024256) (lf 1116992771199516712)) (node (node (lf 1333091880732491784) (lf 136354743648356) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 15101304989) (lf 3359063) (lf 1080958476085575724))) (node (node (node (lf 319495) (lf 8855392018564662329398) (lf 319495) (lf 319495)) (node (lf 1515703) (lf 1130500273425743892) (lf 1515703) (lf 1515703)) (lf 61030211084363) (lf 16107044875)) (node (node (lf 10805764245) (lf 1053962166686400570) (lf 10805764245) (lf 10805764245)) (node (lf 1761475) (lf 16845094986) (lf 1761475) (lf 1761475)) (lf 8121147447) (lf 8265042150715703230492)) (node (node (lf 10625612834976808796176) (lf 8855401035659521736776) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48934106603593) (lf 882806692772347936) (lf 48934106603593) (lf 48934106603593)) (lf 3293453) (lf 954873077803057192)) (node (node (lf 59926672416805) (lf 8855419056655101018196) (lf 59926672416805) (lf 59926672416805)) (lf 12986944727638820388896) (lf 3506533) (lf 9150485875051465343020))) (node (node (node (lf 11544002701) (lf 8634085132875273601078) (lf 11544002701) (lf 11544002701)) (node (lf 4362575931) (lf 1130496975293464602) (lf 4362575931) (lf 4362575931)) (lf 7315693613) (lf 981870486713860124)) (node (node (lf 14563942537) (lf 8412616123096857378880) (lf 14563942537) (lf 14563942537)) (node (lf 128106595131529) (lf 720650712538939400) (lf 128106595131529) (lf 128106595131529)) (lf 206716307161204) (lf 8634031075386093895708)) (node (node (lf 12013854883) (lf 9150620998433449492552) (lf 12013854883) (lf 12013854883)) (node (lf 16711885015) (lf 127555698212902) (lf 16711885015) (lf 16711885015)) (lf 3195163) (lf 1008923970718318632)) (node (node (lf 3154468903) (lf 8412724221582542372950) (lf 3154468903) (lf 3154468903)) (lf 15369789603) (lf 3391859) (lf 8265105209906579554348)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053942375476838454) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16107700401) (lf 8855473106447699329120) (lf 16107700401) (lf 16107700401)) (lf 1892455) (lf 3408255)) (node (node (lf 12013756563) (lf 963880277192015930) (lf 12013756563) (lf 12013756563)) (node (lf 1597507) (lf 1130496976098770982) (lf 1597507) (lf 1597507)) (lf 132507057856689) (lf 7896026204447548293148)) (node (node (lf 18143888236557) (lf 8265105220901695832128) (lf 18143888236557) (lf 18143888236557)) (node (lf 14698569923) (lf 765688907433328652) (lf 14698569923) (lf 14698569923)) (lf 2105565) (lf 11543085096)) (node (node (lf 88859811120685952419553286) (lf 126458467762266) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 137453652033690) (lf 12348932176) (lf 137453652033690) (lf 137453652033690)) (lf 3408193) (lf 8855256905078282829868))) (node (node (node (lf 9463472261) (lf 117659958689846) (lf 9463472261) (lf 9463472261)) (node (lf 12349374612) (lf 137997836697608) (lf 12349374612) (lf 12349374612)) (lf 132506789404873) (lf 475147)) (node (node (lf 14295408773) (lf 963886874261880890) (lf 14295408773) (lf 14295408773)) (node (lf 125908377182341) (lf 138000521216048) (lf 125908377182341) (lf 125908377182341)) (lf 2056371) (lf 105563585773596)) (node (node (lf 2214846487) (lf 126457259802696) (lf 2214846487) (lf 2214846487)) (node (lf 990909030104334484) (lf 972878684648833046) (lf 990909030104334484) (lf 990909030104334484)) (lf 3318163) (lf 119852807700520)) (node (node (lf 90067113590792198824411146) (lf 131957099724906) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 6510338139) (lf 3359067) (lf 7822284272944942678060))) (node (node (node (lf 13422895236) (lf 8486466144289054965814) (lf 13422895236) (lf 13422895236)) (node (lf 16711622839) (lf 1130491477466808342) (lf 16711622839) (lf 16711622839)) (lf 13355938164705535279146) (lf 1053959967663112199)) (node (node (lf 10805764233) (lf 1053967664244621370) (lf 10805764233) (lf 10805764233)) (node (lf 126458200129730) (lf 138003205570648) (lf 126458200129730) (lf 126458200129730)) (lf 7986798679) (lf 119857237147676)) (node (node (lf 15100813469) (lf 8634058121173113978952) (lf 15100813469) (lf 15100813469)) (node (lf 66526426882121) (lf 7969741127546529169444) (lf 66526426882121) (lf 66526426882121)) (lf 3260687) (lf 14362001448)) (node (node (lf 90673421238059478307602444) (lf 8855446078252865290324) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 140752589619360) (lf 3359083) (lf 123156845821996))) (node (node (node (lf 3288473613) (lf 8855464076158700388406) (lf 3288473613) (lf 3288473613)) (node (lf 4362575901) (lf 137999044657178) (lf 4362575901) (lf 4362575901)) (lf 16175177957) (lf 7084324429206577840156)) (node (node (lf 972878685320429716) (lf 9150485886046581620800) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1486246156182241290) (lf 7969741112153366380552) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 1153058410315186392) (lf 8412697168098940895260)) (node (node (lf 8338730055520019054755) (lf 119860995244116) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564368585) (lf 101166479032362) (lf 14564368585) (lf 14564368585)) (lf 3391773) (lf 1080983764853276712)) (node (node (lf 7449468967) (lf 8634103164865969160278) (lf 7449468967) (lf 7449468967)) (lf 15772442819) (lf 3424633) (lf 9150548925446248644652)))) (node (node (node (node (lf 1335443) (lf 8043645207327418089526) (lf 1335443) (lf 1335443)) (node (lf 1499315) (lf 9150666049822886068324) (lf 1499315) (lf 1499315)) (lf 13208400242012121219110) (lf 1026906483658555403)) (node (node (lf 1243008891726479364) (lf 1053952271081603130) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 15235326147) (lf 137999850127398) (lf 15235326147) (lf 15235326147)) (lf 132506990739632) (lf 864776894657544220)) (node (node (lf 85837127663781805736280084) (lf 8486484164185122619456) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 51132995625029) (lf 101164465651724) (lf 51132995625029) (lf 51132995625029)) (lf 909407) (lf 1008900880973791272)) (node (node (lf 15436406946) (lf 125359358771296) (lf 15436406946) (lf 15436406946)) (node (lf 6241869853) (lf 15570763870) (lf 6241869853) (lf 6241869853)) (lf 3162443) (lf 11543199788))) (node (node (node (lf 10000375941) (lf 126456051843126) (lf 10000375941) (lf 10000375941)) (node (lf 3691307031) (lf 137997836992520) (lf 3691307031) (lf 3691307031)) (lf 136904835899593) (lf 128649974464519)) (node (node (lf 14295408773) (lf 1035944469373550650) (lf 14295408773) (lf 14295408773)) (node (lf 8412670170696942895236) (lf 118759604789336) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1126035161941164210) (lf 8265006121918684200988)) (node (node (lf 253979) (lf 8412670170690432434248) (lf 253979) (lf 253979)) (node (lf 12618104422856315822162) (lf 1044928582373425178) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3178761) (lf 900825483422728232)) (node (node (lf 11544125602) (lf 8412679184486756958292) (lf 11544125602) (lf 11544125602)) (lf 1843297) (lf 3408225) (lf 8486367059599694495788))) (node (node (node (lf 614411) (lf 8265123229802647207990) (lf 614411) (lf 614411)) (node (lf 16711688377) (lf 138001058545686) (lf 16711688377) (lf 16711688377)) (lf 1126029664987136170) (lf 1026943867054456843)) (node (node (lf 14563860617) (lf 1080990361923141690) (lf 14563860617) (lf 14563860617)) (node (lf 48933166948361) (lf 6124949611188743929864) (lf 48933166948361) (lf 48933166948361)) (lf 16712130775) (lf 128653330300956)) (node (node (lf 1335331) (lf 8486511190180933402696) (lf 1335331) (lf 1335331)) (node (lf 66526963769417) (lf 972867685371691044) (lf 66526963769417) (lf 66526963769417)) (lf 3195157) (lf 15704342568)) (node (node (lf 97318390243469) (lf 9150611997831264501844) (lf 97318390243469) (lf 97318390243469)) (lf 7181475939) (lf 3309935) (lf 131952938975276))) (node (node (node (lf 5435957257) (lf 9150639002936354357302) (lf 5435957257) (lf 5435957257)) (node (lf 483383) (lf 1130493677161185312) (lf 483383) (lf 483383)) (lf 7584211051) (lf 7895981168451274506268)) (node (node (lf 1269787) (lf 123158187999296) (lf 1269787) (lf 1269787)) (node (lf 1513271052884049936) (lf 828759097586614280) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 1153058409375531192) (lf 9150566931048665137180)) (node (node (lf 125905692565667) (lf 128657088397396) (lf 125905692565667) (lf 125905692565667)) (node (lf 16711950553) (lf 101166881570864) (lf 16711950553) (lf 16711950553)) (lf 3211559) (lf 1117015860944044072)) (node (node (lf 62125695688745) (lf 9150666042126304673878) (lf 62125695688745) (lf 62125695688745)) (lf 13134604257418382426148) (lf 3539321) (lf 9150593961442522431532)))) (node (node (node (node (lf 1089541) (lf 9150449851752004452406) (lf 1089541) (lf 1089541)) (node (lf 12282388627) (lf 1130485978969063432) (lf 12282388627) (lf 12282388627)) (lf 16577798375) (lf 125351036780555)) (node (node (lf 1220755) (lf 14362001466) (lf 1220755) (lf 1220755)) (node (lf 55531042054213) (lf 138001058709546) (lf 55531042054213) (lf 55531042054213)) (lf 974947) (lf 981870486714007580)) (node (node (lf 88521223397517) (lf 9150593972437638709312) (lf 88521223397517) (lf 88521223397517)) (node (lf 102762974726246480931749908) (lf 828753600833699860) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 17249018049) (lf 100059450884136)) (node (node (lf 22542605918217) (lf 136354475212896) (lf 22542605918217) (lf 22542605918217)) (node (lf 15101305051) (lf 1044953873959813188) (lf 15101305051) (lf 15101305051)) (lf 3375445) (lf 1008900880973905964))) (node (node (node (lf 13221666949) (lf 7896161326730020814902) (lf 13221666949) (lf 13221666949)) (node (lf 9076626847213796245654) (lf 137998105296908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1117020816129425608) (lf 1053952271081603079)) (node (node (lf 12282159251) (lf 1080981565829988410) (lf 12282159251) (lf 12282159251)) (node (lf 15503794371) (lf 12348989550) (lf 15503794371) (lf 15503794371)) (lf 2023543) (lf 8855301932278463594524)) (node (node (lf 1318945) (lf 8043744296414825070664) (lf 1318945) (lf 1318945)) (node (lf 14564384919) (lf 101165405290522) (lf 14564384919) (lf 14564384919)) (lf 3178765) (lf 1026926274868150312)) (node (node (lf 15704875170) (lf 9150548947436481200212) (lf 15704875170) (lf 15704875170)) (lf 53332689952801) (lf 3375461) (lf 7896107278036934131756))) (node (node (node (lf 95118293049477) (lf 8855419040162426601526) (lf 95118293049477) (lf 95118293049477)) (node (lf 3959840811) (lf 137998776516630) (lf 3959840811) (lf 3959840811)) (lf 7315742821) (lf 774704900767809564)) (node (node (lf 14563942549) (lf 7822320312737077985344) (lf 14563942549) (lf 14563942549)) (node (lf 15638143177) (lf 5903651732698609958920) (lf 15638143177) (lf 15638143177)) (lf 16577650871) (lf 8043735265026314502172)) (node (node (lf 11476967587) (lf 8486529204579442917448) (lf 11476967587) (lf 11476967587)) (node (lf 136904298930391) (lf 882806693175001126) (lf 136904298930391) (lf 136904298930391)) (lf 3211543) (lf 1008922871206674472)) (node (node (lf 1062944631225090188) (lf 9150666041026793046100) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6913024035) (lf 3441009) (lf 8412670155297269645356))) (node (node (node (lf 1204243) (lf 1008911876090232890) (lf 1204243) (lf 1204243)) (node (lf 4362477601) (lf 137999447310368) (lf 4362477601) (lf 4362477601)) (lf 7449927727) (lf 8633850931400998748188)) (node (node (lf 85232590957989897410068490) (lf 131954281152576) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 6107619411) (lf 127555697967112) (lf 6107619411) (lf 6107619411)) (lf 893021) (lf 8634103132980131954716)) (node (node (lf 125905692565637) (lf 123159664394326) (lf 125905692565637) (lf 125905692565637)) (node (lf 51133398212635) (lf 972885284000301124) (lf 51133398212635) (lf 51133398212635)) (lf 3457321) (lf 7379517379178834346028)) (node (node (lf 62126769446953) (lf 8855473103149164445786) (lf 62126769446953) (lf 62126769446953)) (lf 128108474425509) (lf 3391869) (lf 900819985864540214))))) (node (node (node (node (node (lf 286739) (lf 1008906378532044854) (lf 286739) (lf 286739)) (node (lf 132504104607917) (lf 8855464099248444571744) (lf 132504104607917) (lf 132504104607917)) (lf 1044961022799544484) (lf 3539325)) (node (node (lf 10403094675) (lf 1116998268757737530) (lf 10403094675) (lf 10403094675)) (node (lf 140750441873568) (lf 1130496975964553252) (lf 140750441873568) (lf 140750441873568)) (lf 1657386792662171728) (lf 7379517370382741323804)) (node (node (lf 14631002258) (lf 8412670166292385923136) (lf 14631002258) (lf 14631002258)) (node (lf 14698602707) (lf 1044953869933281288) (lf 14698602707) (lf 14698602707)) (lf 2056429) (lf 94561892663336)) (node (node (lf 56628540153895) (lf 136353804124246) (lf 56628540153895) (lf 56628540153895)) (node (lf 12765570287405265141786) (lf 15570763850) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3178801) (lf 8264961094718503436332))) (node (node (node (lf 1409392645) (lf 8633977046484216512566) (lf 1409392645) (lf 1409392645)) (node (lf 12349489300) (lf 1130496974085505032) (lf 12349489300) (lf 12349489300)) (lf 136904835916005) (lf 12214255627)) (node (node (lf 1286293) (lf 15704342586) (lf 1286293) (lf 1286293)) (node (lf 125908377215173) (lf 138001058758704) (lf 125908377215173) (lf 125908377215173)) (lf 2023635) (lf 1080949679992553500)) (node (node (lf 990878240020267148) (lf 117661166649416) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 990910679573217476) (lf 828753600967917590) (lf 990910679573217476) (lf 990910679573217476)) (lf 3162371) (lf 105557411708968)) (node (node (lf 1400875) (lf 128658296356966) (lf 1400875) (lf 1400875)) (lf 14832803997) (lf 3408215) (lf 1116987273641410604))) (node (node (node (lf 9740061023700435124228) (lf 9150539923744552026166) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16711622839) (lf 137998642003988) (lf 16711622839) (lf 16711622839)) (lf 61030076801099) (lf 16643981323)) (node (node (lf 10134659209) (lf 1080983764853276730) (lf 10134659209) (lf 10134659209)) (node (lf 1892547) (lf 16845226058) (lf 1892547) (lf 1892547)) (lf 974951) (lf 8633977032190565351452)) (node (node (lf 10625756950164884652048) (lf 9150548940839411433544) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 66526426882133) (lf 101165807829024) (lf 66526426882133) (lf 66526426882133)) (lf 3162383) (lf 963880277192015912)) (node (node (lf 90673421238059478307651620) (lf 9150566961834990714964) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 140752589652184) (lf 3359079) (lf 116559775957036))) (node (node (node (lf 9961448981879765155846) (lf 8855446061760190873654) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 4094124077) (lf 1130500273828397082) (lf 4094124077) (lf 4094124077)) (lf 16175177963) (lf 1008892084880736284)) (node (node (lf 14564139169) (lf 8486403099391829803072) (lf 14564139169) (lf 14564139169)) (node (lf 128107668906121) (lf 7969732104954111623176) (lf 128107668906121) (lf 128107668906121)) (lf 206716307144792) (lf 8043744272225569259548)) (node (node (lf 15235080355) (lf 8855491107652069310536) (lf 15235080355) (lf 15235080355)) (node (lf 123709622493385) (lf 101166210727974) (lf 123709622493385) (lf 123709622493385)) (lf 3244315) (lf 1026938369496236072)) (node (node (lf 385067) (lf 8634085150467459645526) (lf 385067) (lf 385067)) (lf 15772475619) (lf 3252619) (lf 8412679162496524402732)))) (node (node (node (node (lf 1204357) (lf 1080963973643714614) (lf 1204357) (lf 1204357)) (node (lf 131954281685164) (lf 8855491120846208843872) (lf 131954281685164) (lf 131954281685164)) (lf 61029808365607) (lf 3441023)) (node (node (lf 1220629) (lf 981894675969933370) (lf 1220629) (lf 1220629)) (node (lf 5033730115) (lf 1130500274633703462) (lf 5033730115) (lf 5033730115)) (lf 141303419314353) (lf 8043600157037493141532)) (node (node (lf 15944730714125) (lf 8412679173491640680512) (lf 15944730714125) (lf 15944730714125)) (node (lf 14698569875) (lf 765688908775505932) (lf 14698569875) (lf 14698569875)) (lf 1941725) (lf 954857684640038952)) (node (node (lf 88859811120685952352403462) (lf 128657491050586) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1810525) (lf 118759604600920) (lf 1810525) (lf 1810525)) (lf 3522881) (lf 9150404810258172526636))) (node (node (node (lf 10000343173) (lf 119858981978166) (lf 10000343173) (lf 10000343173)) (node (lf 1499191) (lf 137997836746760) (lf 1499191) (lf 1499191)) (lf 136904835915977) (lf 119852807700487)) (node (node (lf 1745045) (lf 981901273039798330) (lf 1745045) (lf 1745045)) (node (lf 1026937276696404162) (lf 138000521347120) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1859795) (lf 7822284264148849655836)) (node (node (lf 270367) (lf 136352864600136) (lf 270367) (lf 270367)) (node (lf 990910679573102740) (lf 127555698081814) (lf 990910679573102740) (lf 990910679573102740)) (lf 3350935) (lf 123151745237032)) (node (node (lf 90068884478223274941366282) (lf 136355146301546) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6510338135) (lf 3391835) (lf 7896071249239915102252))) (node (node (node (lf 106507) (lf 8634040096878999814198) (lf 106507) (lf 106507)) (node (lf 1581241) (lf 1130494776001740822) (lf 1581241) (lf 1581241)) (lf 13355938164155175485482) (lf 1053959967663112203)) (node (node (lf 12416458903) (lf 1080989262411497530) (lf 12416458903) (lf 12416458903)) (node (lf 1646665) (lf 16845226078) (lf 1646665) (lf 1646665)) (lf 7986798647) (lf 123155772080156)) (node (node (lf 123708011454621) (lf 8855419050058031251528) (lf 123708011454621) (lf 123708011454621)) (node (lf 53332287332425) (lf 7969759141945038684196) (lf 53332287332425) (lf 53332287332425)) (lf 3293455) (lf 14630469672)) (node (node (lf 97318390292645) (lf 9150593983432754987092) (lf 97318390292645) (lf 97318390292645)) (lf 1153045214430691488) (lf 3391851) (lf 125355869110316))) (node (node (node (lf 5435957261) (lf 9150611981338590085174) (lf 5435957261) (lf 5435957261)) (node (lf 4094009373) (lf 137999044706330) (lf 4094009373) (lf 4094009373)) (lf 16175177901) (lf 7379472334386467536924)) (node (node (lf 972878684649324680) (lf 116561118134336) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12175328519691862294538) (lf 747672312316477448) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 1153058410315186360) (lf 8486484144393913319452)) (node (node (lf 1351717) (lf 123159530176596) (lf 1351717) (lf 1351717)) (node (lf 16711885013) (lf 127555698245674) (lf 16711885013) (lf 16711885013)) (lf 3178785) (lf 1117012562409111592)) (node (node (lf 909359) (lf 9150611998930776129622) (lf 909359) (lf 909359)) (lf 15772442787) (lf 3449251) (lf 8486484153190006341676)))) (node (node (node (node (lf 1597587) (lf 8412580088802280210486) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 16845283422) (lf 1466531) (lf 1466531)) (lf 1612353544697692198) (lf 3892641803)) (node (node (lf 10182981046450943836164) (lf 1080973869248479290) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1728707) (lf 138004279902246) (lf 1728707) (lf 1728707)) (lf 140753663525040) (lf 10469457948)) (node (node (lf 85837127663780156267462668) (lf 8855419045659984740416) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 48933972254741) (lf 127555697999884) (lf 48933972254741) (lf 48933972254741)) (lf 210014640652382) (lf 1026915279751708712)) (node (node (lf 126456052375714) (lf 126458870415456) (lf 126456052375714) (lf 126456052375714)) (node (lf 6510321749) (lf 12348932190) (lf 6510321749) (lf 6510321749)) (lf 3195211) (lf 954857684640153644))) (node (node (node (lf 11074117765) (lf 128655075131446) (lf 11074117765) (lf 11074117765)) (node (lf 828762948696850582) (lf 1130488178260787212) (lf 828762948696850582) (lf 828762948696850582)) (lf 136905372803273) (lf 12885426187)) (node (node (lf 10256632915856606773254) (lf 1080980466318344250) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1026937276696404100) (lf 138003206307928) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 991349) (lf 8412580074508629049372)) (node (node (lf 253975) (lf 8634031099575349706824) (lf 253975) (lf 253975)) (node (lf 103367511432038939215151126) (lf 882806692369694746) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211529) (lf 12885426216)) (node (node (lf 128654404575394) (lf 8486466160781729382484) (lf 128654404575394) (lf 128654404575394)) (lf 53332690051153) (lf 3440993) (lf 8633941012189639344172))) (node (node (node (lf 80999653353768227677749252) (lf 8412697182392592056374) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4094124083) (lf 137998776221718) (lf 4094124083) (lf 4094124083)) (lf 137454725906602) (lf 1053967664244621323)) (node (node (lf 14564139159) (lf 1080992560946430010) (lf 14564139159) (lf 14564139159)) (node (lf 48933703852041) (lf 828739306377019400) (lf 48933703852041) (lf 48933703852041)) (lf 16712130743) (lf 131951865233436)) (node (node (lf 2885984291) (lf 8634085142770878251080) (lf 2885984291) (lf 2885984291)) (node (lf 123709622509781) (lf 972867686848200740) (lf 123709622509781) (lf 123709622509781)) (lf 3227925) (lf 16107044904)) (node (node (lf 130304007577765) (lf 8855473099850629562452) (lf 130304007577765) (lf 130304007577765)) (lf 6778806307) (lf 3342703) (lf 136350985551916))) (node (node (node (lf 3288604689) (lf 12885426234) (lf 3288604689) (lf 3288604689)) (node (lf 1581121) (lf 1130494776672829472) (lf 1581121) (lf 1581121)) (lf 7584211047) (lf 8043555121041219354652)) (node (node (lf 50031738724379) (lf 125357211287616) (lf 50031738724379) (lf 50031738724379)) (node (lf 1513271053890756624) (lf 7969786148149640167432) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 2056427) (lf 8412724189696705167388)) (node (node (lf 15369281699) (lf 131955623329876) (lf 15369281699) (lf 15369281699)) (node (lf 16711885001) (lf 101166881685552) (lf 16711885001) (lf 16711885001)) (lf 3227943) (lf 1080989262411497512)) (node (node (lf 35737416605737) (lf 8412724223781565628506) (lf 35737416605737) (lf 35737416605737)) (lf 13134604253569890156580) (lf 3187075) (lf 8855464070661142249516)))) (node (node (node (node (lf 872488965) (lf 109963377180726) (lf 872488965) (lf 872488965)) (node (lf 12416606373) (lf 1130488177992351752) (lf 12416606373) (lf 12416606373)) (lf 15638257831) (lf 819749693805658123)) (node (node (lf 14295408787) (lf 14630469690) (lf 14295408787) (lf 14295408787)) (node (lf 11953940559313576148996) (lf 138000118399018) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 811091) (lf 1008892084880883740)) (node (node (lf 86322065875085) (lf 8855464081656258527296) (lf 86322065875085) (lf 86322065875085)) (node (lf 102762974726248130400518164) (lf 765693306822017044) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 17248952545) (lf 864791188308672552)) (node (node (lf 26940786663433) (lf 126459138850916) (lf 26940786663433) (lf 26940786663433)) (node (lf 14832853205) (lf 6308888650) (lf 14832853205) (lf 14832853205)) (lf 3391829) (lf 1026915279751823404))) (node (node (node (lf 13221798021) (lf 8043735279319965663286) (lf 13221798021) (lf 13221798021)) (node (lf 1107986675685179542) (lf 137998105427980) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1117024664621465800) (lf 1053952271081603083)) (node (node (lf 14429905047) (lf 1008926169741606970) (lf 14429905047) (lf 14429905047)) (node (lf 1761481) (lf 16845832302) (lf 1761481) (lf 1761481)) (lf 991351) (lf 109961632350236)) (node (node (lf 53328528793629) (lf 8265105225299742343240) (lf 53328528793629) (lf 53328528793629)) (node (lf 1108004270019068054) (lf 127555698114586) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3195149) (lf 1035933474257109032)) (node (node (lf 1417261) (lf 8412697198885266473044) (lf 1417261) (lf 1417261)) (lf 53332287299617) (lf 3391845) (lf 8265042159511796252716))) (node (node (node (lf 94568470126724) (lf 9150566945342316298294) (lf 94568470126724) (lf 94568470126724)) (node (lf 3959840795) (lf 1130491477735243802) (lf 3959840795) (lf 3959840795)) (lf 7315742765) (lf 85765799608348)) (node (node (lf 12416360585) (lf 7896107289032050409536) (lf 12416360585) (lf 12416360585)) (node (lf 14564270217) (lf 6125012661583527231496) (lf 14564270217) (lf 14564270217)) (lf 1117028512710705334) (lf 8265096193911231774748)) (node (node (lf 12013838499) (lf 8634103157169387765832) (lf 12013838499) (lf 12013838499)) (node (lf 15101272279) (lf 101166210482214) (lf 15101272279) (lf 15101272279)) (lf 3227927) (lf 1026937269984591912)) (node (node (lf 1062946280693858444) (lf 8412697199984778100822) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 15504023779) (lf 3457393) (lf 8486457131592242069548))) (node (node (node (lf 1543675923) (lf 1026926274868150330) (lf 1543675923) (lf 1543675923)) (node (lf 1441187618913386528) (lf 137999447359520) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 13503521126143666995246) (lf 8855211860285916020764)) (node (node (lf 10470252690) (lf 136352327729216) (lf 10470252690) (lf 10470252690)) (node (lf 14430150867) (lf 101164197462024) (lf 14430150867) (lf 14430150867)) (lf 892989) (lf 8855464061865049227292)) (node (node (lf 15369281669) (lf 125358687682646) (lf 15369281669) (lf 15369281669)) (node (lf 52232909840411) (lf 127556503666756) (lf 52232909840411) (lf 52232909840411)) (lf 3195179) (lf 100067101294636)) (node (node (lf 62125695639569) (lf 8855491117547673960538) (lf 62125695639569) (lf 62125695639569)) (lf 125909316706469) (lf 3416479) (lf 12214288438))))))
set_option maxRecDepth 524288 in
private def p19026 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x160c58051008204d464080670a9217e42cb8231000a14541758ac4800b01040c58051026a320403382310a9217e42b2804b000a0b5c167854b0bce15dc1468009001603f405d8331059a103413a818e817702ec28a8a5b159a0cf406880d6846315242fc857f0aca04d40288ac704620ba4177404b952a145454c40058a9217e42cb800500960bbe2a485f90b2e062c02882eb158d012e09a818b00a214540258ac505de2a8a002c5470bee14d400240d7895a128c20880c301ae08e2208c13500a213dc00a807d010a06f407e80fb04c2290a207c5650afe165c20740bb826a014405d400580820012207c13500a2323213cc60d0a2d08c62a385f70a6a2a9462b8a9918f62a2a102c1e303d62a3a05dc083046a02ea0c5cc83031601d4564418b99062b146418acf00a2010409a81ef00ce15242fc85650afe165c0c58c57191a2a8a0c5cc83159e014409a804103de019c2a485f90afe2a540c58aa3089209840ac81b08317320c54a8acf00a204d402081ef00ce0df41c08c99155a067c0c581c5890a2b220c5c1ef00ce152c2f385770a8e17dc2c38a1709ee08141018279037e06ec0aa815d031606245448411081e08c40e28bb69933151c2fb853d1906014427b81d1037228f40df8c97803e016a641c37f0a2a2b1a025c04109ee315c0de8a9502ba07ac0258a88947301cc0348a3885eb166417a4a3b9476076c0e18c828097019c0ce80230a9614e40254c9599262b1a002c005009115462a88066992714545624c9194b60dfc52b4c8f959e0dfc5634c8d85d211241764c87990e2a92521ca790216290a645cc5114ca29ca177c44905dd305e0f38c1685d3079c1308009001603f417481b0991314545564c878a2a2a8a642c54700cd320e13e82610f2132060f781eb153114b622488c4831714b40c545e581660cb22bcc5ff0bca12822a2c5450af11c76138871c98ef09cc63b4c7f89f231f640a827510f531ee020819d0046011a545caa518da2a2a63cc05300aa2a7a60bc1ef1549063660b818c98ef13e463ac271100931ce28a8aa497f7019c5fd8148987330e444145838b66160a636c15d18d9074627b81d1037131c660f806698df17e42a480669787019c1798bc30a8d31b627b81cf037531ae29c854098d3020c05b41ad84c206b2633c39105fa0eac1c14c6598be0832631c0530359318662381a30afa17c2623c4b7188d317e28285070921317613581f704fd316e28384f718b306f40ee4c5789ee313a628c10318a2091460084ad094608ea2c4c5ff0b113156121823a98a7160c2a2c5b30a893146081824514d1166e0ea805e8a5f14bc2cd4c4f82c606f2626c4e51897140c2f585ff0bf915f62f0857c98930a1406d828881b3141406c80df050d03260648c3d818a0a1a081cc39187a093c27c850514d2040c14345338a66168a623c4bf09c931161278224988718342d7c5ff0b5d040e0a581028bdb17bc2f6454f8a9e019a620c08f044d167e2ff859e987f029c1134c3b849e0a1a61cc27709ee30ec61c4c3d89ee220c61dc27509ee09c440d4c3984e6203261bc4f7037130d627c8c33810e047c08245558aaa17e429b4a6594ca11245364bbd977a287a618c223143530be53e812d14ad30360338c0d0afd30b6016804c9857179c2bb4c29816e2942613c07300da2862612c19b033e288a29cc5e70a712ff6022819f17f9308e03b8c2314ed02ee0218067183202ea611c07301c62892610c07700e62882438c4f710e611dc4384bfd8042011a29fc5f90a7d080e5fe8202976f12842818bb70bc5300e1fa84a1180616f202fc03700bd15d62ba85f90afd305e60b8576983f151c2fb853c8a5f019c2978550983b00540de4c1b982229ea295c52b00cd24962f3855e924713dc4928479124530662af8c178bce152a295c52b0a993056028805314c9304e2fb855a8ad3174c2b4452b8a56158405b4c11823a3022607c15d037930362fc8548981705140338bfb97f615ba604c4f90205301e0a280950ae230162fc85549807182c2f145cf8bfe173a296c57900ce14b42a74c0189f22ffa294c5410a52155c04a4bff8116041a100c20117fb019c2c38bfb8bee151a2efc15b032514c629885de97b713e4083416786aa0bc45ed416582ca059c25a4bf9885e13b2299c5330be508f605f823c97ef08541134bf589ae091c2784bf389ae147412584f097d72fac1e14bf19796006a5f7c3c309760be42db85a106351fde0fe87f697db094c1134beb8b3e17fc2da4be985fe0d645f3c3a701520ca25f2c24f17c702bc1134be189aa0d945efc51d17bb094427845a18bde16822d6c60b0b59182621b84ec8b4b182c2d245d98a2e121c304860b0bb12f6e2718bd9878217b42f785b697af100c287832697ab12ec1a282f906312f4e28d84f497a3146c28f84408833106420e84b4979f12e41fc8bcd8a0617042f786009797057c0b084b49793147427a4bc789a613ca5e2c37109e92f0e2fb8598978302745dfc17300352ef6516837f14652eee184830b096608945dcc17f02ee006a5dbc60b0bf52ed60b181b4976712dc27283f5176317ac2dfc5ff0b7d2ebe3058608975b146c1268bab86ea13c25d4cba9139a0d1c4f44ba986960d444dd47b984da09bc3dc46bd8d7a09ac33f4ba786060c1400d44e3896e138a5d2c2f11339) (ReplayFast.packedGroup 6 0x128c105820902ae0a0400880fd03250496071812482af0a0425684a3019a08ec0cc844518bd049625684a30bbe03f6066823a80530074011800518ae289c0718a9c804714140148289003a315c002850709ee008c5168aa914fa2a7c207827d04c200b44418ac708ea11e44428881088a124a05dc15b0301008e00e80290a0a0a2462b825f004609845568a8304fa0492014cc95026a007462b8c15031602ec1068c570a0a141c01484910062056c2228194817704d462b8c150a0a0a1c05d802982ae03f454180790051055e5648023154100a628285090796305c27b802901fa2b3c55182610892055c31a8c0d036103f60118c72805313e45438a8914ea09841bf8028817709242ef401d803a02ec534800501c6287a00ec01d0176298c1028a6714be01dc5368055025e011403385470bee15bc13e8a7114be01dc07e8a6e81af00c402640cf89ee09840c640bb81ae02ec00284108177071406b801d000a02ec1de8a32817712b4251837f0662033c05d41c58a0a007414280d701c6062a0c4c2710ffd049627c84f710f6062444140d7992a0074223801d01ae062c01684ab09460714118842281af14141448509024a062c06b8a850a2a2a0a06bc4f909ee09f4101837d142e28f408686b30d2a035c35d420389f22b3c51f837f021a1aca0e2c505051214242838497079607145428a8314fe0dfc17441c58a0a141c24b827d04060df40e28922840713e45658203159d111e2828289000a28a4556837d895a128c1be4411882228b2222c42d009910460718ab0881f2a7c554850714750ef60718ab887031414071828486fb0dfc19880bb01a60902198c4ad0946141411c828501750bbe1778aab14fe01dc03342ef80ce01ec03c8a7a84bf141428483cb09f22a6c53c8aa3154209f4101c37f077a24420f5c10d0da906362248c3880470dfc28a802280971c7438f4029877a22fa00ec01d05de29ca00ec051003a13dc0de8011037206fc0e88c6d095a128c09a8029031a0904101825f0a0a141c248804b03d60cc411a8a96866320d423c887083d72a6411a81ea84bf0044118c2e10099080e160804c83d713e4647882e831b007427b81bd002a004425684a301a608e406182bf009900a60028a25008a00a20c5c005146a1454519404b89f2324444f8275105d00a60028a25145e288c50c81eb005201bc638805a803b007409a818a803b305400e8c8b190e325425684a30482080c25684a30482012c118818d017614541408abe84630dfc64882351529080e13084f909ee2014406818986fe112456741558d0609cc34a40d784be096c1c0837d0a26111c2228bb6803b321c645801d019a321c1018c8b182a035c649826109f213dc2248635118a0dfc2078a830bf2152403380791591035e6478023959e142428283cb00462b2a025cc950a0a14241e5820300962a545678a831592011403c8c6f081d012e1bf8231004713e41308515117e0ef4542401d800a13e427b8a2d146a09842248bbd1189002e2e98558800b0014628801d18ae008c600852d003a315c01184f9020e01f400a800b0aca300460b80410096295c54f805300ce01042a585e70abe035c05b404b803a315c01184f9020e021c03e8017002a002c2b28c01182e010402a8067000a314462b84850082152c2f3855f0096112461480d7845e064a025c54b0bce157c2a385f70a6a01045248021009202e4167833115a2107c166401d800a062c640800b003a30042b284f9020e005403e8410803b0014539802314ce29b453180550316067c039800518a2010427b80670a8e152c2fb85e70a6a15dc00e8a4b046a035c0c4847302aa012a00ec19f00e6001400e808517fa290200ec005008231ec0238a61003a00940ae801b052229aa2c3c27d028912162428a5c8aff2aa454d8449155d104627b84108acb01c40398c1b147108060f381e31535008e0028c8a8017001462880230016315c5658aa108922b02005c0050046062c27c84f7190229bc6008107002a01f40de800b0401008e00284f90316159462b8c170046041c00a819518ae0014628841f190e2b442248c928acb00140c58c8100ea13e427b80231802041c00a807d082306f4100c00518a20104100805300ce152c2f3855f0aca1124549841114ad15960208a5d08222a62100c04104022a345288055046a019c60c8c28804701d40028c51008213dc5398a6514da31b40e881b900aa298451b81bf00ce008c60f805a8a5b04dc52e8a57090b11245284411846a02da177c51514e1080e0f381eb1519080600284f909ee29b454f8c1d020d062e09b813b14b6300453840cf819e0902002c005001701d400540bb98ee31fa025c1bb037e080a002c00518ae305c09a80510082019c2a485f90b2e15fc2b28c570175001609a8005190213dc17781bd037205540df804b00a20104033854b0bce15dc0c5819f040206241178c7685df014402080670a9217e42cb857f0aca02ee0c5818d0a2a2b1c05d8aa4800b0014557800519110ba624284f909ee27fc23c89fc84632b2c28a818d89f213dc5518acf04c214b45624005826a001462b8c1700a20104033818b09f2141428384f7046214545518261118a11d423c88c71186107c24840fd877a052206bc18d00cd02ee17482ea800b0014005cac90a2a2b2a004c5f90b2d)) (q (ReplayFast.packedGroup 6 0x94c61f45ff82a20a1a2fec3a30a2117ee26b84310a3213ba2fcc08701fd17de2548bec8bdf04f42ebc51d0bad179e19384af0805178e18083268bc3119c28845d784a20a1a15bc5190a210abe1578013056d17560c585310915174e25884088ba30a040d845cd89aa2f722e5c3ad07220f0a2e4c39f06020ca22e3c59f0b7e0f2c24f8318870f0ecc1c3444d88b611322e1c301065917060bd822a8b7710cc20145b9849e08b22d9c4dd047516ae1d7834b078516a6153832e879f147c1e742ff85fe0ca22d1c2150451168626e80bf0475113623a844c8b2f147c288459587c2037a2c8c523029e0a1a2c7c2a717ad0e161d683848ac315842db458b8502161e2f984e28b0b168418d45818a4214422bfc49d079515de1f283e3003515ce18080f48ae305bc2b7c0b3045515b662584e2828b0dac0a241b782ba06da2b2c5ed0ba1158e09e82868ac317b4271455f8a4614422adc03900c115661f380de8aaf0e94094454d811603fa1e6c37307930f3428683c88a97023407f454997922f4c0a94137826e08d405b4547860e0e7407a4535810e046c07f452d8302085c113405b80de00ac02d44e788d2139a173c03105ce0132067c3ef019d14a61d3851085330a6414b84b48a4f08541124513803e0b4c0248c6b00b114261f084028a0700dc2814035806a0182283c261026a03e2281c1d500c513ae04280c2828f051c02c853f0ae1139e1f0812489cb119c09244a385220ac2250c019056512165e5818085eb0df417a445788c2066216cc29105b20ad222ac59905e5114e01b806288a3154c04a42958a52015a149c295052612d2223c1b105d20f02170c2e101ad08fe275843e846f08dc254823e888b02ac5e041ad80a606b2208c04f192d011e02080468093010402443f789720fda07cc05101f1016e027805a835f014c0d740fb80a203ea02bc04f00ad0bb602a82ec831f01140c740b9808602e205bc043016d0bae02a82ea80b3013c02c431f89760c7a18ec4bb06390c6e25d831a881f12dc27243f9896e139a18cc4bb06310fd63dc86bc87e712e41fc43cb89720fca1dfc4b907e90ef62f785c8871b17bc2d4438b8bde17020ccc5ff03310e262ff8584870317fc2b6437f8bce155a1bec5f7190900362fb800c866317dc2ca42ef8b22163a174c5bb0b710b7e2dd85aa850316ec2d1425f8bc2172a118c5e10b8505263058148840b182c2e642038c16171a100c58b0bad07462d985d4838b181c28141b18c0a140a0ccc5fd0a0506362fd85028317180c28141578c02140a0a4c5e309410036293800c828b1464304412589ee1152081c4f9071503d627c838881d313dc22940e389ee115a06fc4f708a1036627c838c800b001451840cf87da006a03ec5810bce157c033c135008a08d463440298bee158a00ec01d0052019c25684a3180208ec282828503160492033c029003a001403380e3145a0154604811b021230446008005145228746138a191436078c0218137004e01f4638805680fb00140df81c3186e289a033c029003a00140338a2d155229f406f807704fa03a45618c0114ae291c03f804314fa30bc6048109028a15cc2f3855f01720ccc56240678052033c62b8201003a052406f80e9003a00a462b820100ce04dc02184f9020e01f406c80f502ae02e207aca8106662a0a06cc01d181204240148c570402019c09b804300aa036403b827d1815036600e80430052315c10080f5148a15fc081822f01b2055e2b085d30a9a0662033c0550052315c1008505051200746008a4d14a609f40338c5709ee121431d4149980200145148c21143a288409b827d000a300450e804300aa30240848c0a819f007460080cf005200140ab8a2d15262aa46178a7d14ae037c11a807704fa291c06c80e90ab62b0c2fb856f02920efc5604157803a00a460084ad09460904282828902ae03a460080cf040a015403381370332300406784f91812041c084807d0319066602a82ee831b04dc2a3854b0bee179c2b7855f016e08d45478a771846161a033cc01149a294c097807704fa019c2a385f70ade052452c83bb14b5055e02a82051802033c0028a251452308450e8a21046a04dc13e80670e3e152c61285e70abe30c406cc07f016d00a6014801d180213e425684a301b2041c00a8193032a08ec140841f18c903660148c57003a300407a84ad09461414283818d050e08ec10481030bbe064c0ee80d9002230d40ab418d80520074122818b8046064a06cc02918ae00145168a27089228d2014c01d0052300425684a30482302408d8c01095a03641134189800a28aa06cc28101c600145128a1d046a03f2014c01d180212b425182410052142427c84f70312074406c4189803a300425684a3048214140c5828701ea040c6008ab1090a062407e418b8052037c256822b0a0a00a42838031049e08341188490831308d45468449153103660de8015020a04a406c80df024b295409280fc82af03b416f804c824b08d454840fd83122042067c043008a293a014c0f50206001427b8a2d146a112451381bd004700545ed401d803a315c6458029004612b4251818b01fa038c066823b019e2afa07ec02303160e0401184ad094600a40c580cd01c608ec55f80fd019f033c55840fd803a008c62b818b024a141c07e81dd005a052c03040fd895a) (q (ReplayFast.packedGroup 6 0x18141e045618ac20f0a55fc355069a279a2b6c4c30ad9171614085c482bb05ac0ae840495732ac4535ca6b0c1d04660a181189563131c23b851683372214244819b0829258e23a847912c5283623a8479141924c61a5835512612abe18584b4917b22f457d44eb89d603c2438c45d10e1113e1ec8479089d2ab61d783c2955709c44684aa9871a0cd2552c29d17a92a8e53e896695430d3c1a1894294eb081c53a471d82861c720e2c46103892a7e1ea8564953b12fc5144a9b869e0d444b445d583fa17522b2c4bf176511362b2844c822b050c08a4a99869226e24a3c34f06a20d0c4a34a9788b61174503456d869615b2000c1e30001051e035814694cf131c5334635899218d204bc081012d2a560378058870f0bf41c3438587220e1224dc51f0935144e0378512835b079c0d64a2b874628aa521c255148518ee1cb863a8b9b0d942e64a938a362f12536c05100aa29b22cac4690b290c6620d831886bb146c1ae4a91814e2962312ca910c4611a43124a9188e211ac32b4a8f82e211943494a8d82b6065a545c3e108d21012275c4eb01e512660ac8498950b0e4c5424a89970e2e642248b6e950f2a1c544846113412a264d68a8788b611744d14a8587361b32541c3a306512a0626e84db059929fe2308885077e0f544d34a7d88ee11d44b04a7b853a1d0a525ca4b091129e60ae818094ef0fac00d4603897e180a53ac521092d0bae14782ea94e71464538c25309dd29be104846f0419298e28f8a62808f008403980468c130f4c44284770c110c6625284ab095e05940ca42fb87260bec18c4147804e051a38ec71d078929ae2f68c4694d32e5c5c2844916d9161e19a82df0b0d090626e8240812f009c08780968acf0dfc2b341478222051a297c0e702510bde29782f694cf11dc209408380e2020a05bc4c309c5020e04180b694cb2c6c0868b4294c711bc2884a2587262892301c4e30c0617a205bc10d016d24961ea845d077d14e61ef8404830b110421f83df081102de027801f00b2150429e8539124a0df40238185016d298625f85168bcb0e9c2f24a5f873e144251ec4651479092e26b824b14891c7e17c83188b0707f413f456b8336067457b4569948a12a428e828701ba2fb22a1c3a10a2107860bd820882db11c40bd80fb8ba6089207cc4af096605b2003c3a10251000e040810f01f5000613081c3000603e4000800703c1000e2b585690b06150c0d6800300ad07860f0871e893307940c74495892a142c24c447f823e17e2100c20108fd07460e8847e94bb137425a42b386060aca52dc3d5079529661228bf694830f7c5204a57843202941154a5585460aac00d4a5388ca09ac0b881f7039929461b485c8949f0a140f88488949b11e420a4a4b87161772524c18716c9291e2698a458a3a13ba521c51d06de13c2520c429080528fe2908284947b05c41f94a1f849e147450f4a3b89a613ba51cc4b3044d28de38e83c286bb0d7426a4a3589860d1c2b6428b82a20a2a519c523049e17fa18ec49f045a023c18e4a3188da1442517c199145b17ac1fc4a2b86ce0c9a2a7c4c5081d07460e8854e945312dc6264a2787aa0efa512c2fb0635288e0c582310795032628680c8944305640064411803e01246358410943f052c14345338a660c6a26ac4d509e12876298818a8b0b16140ab45d18ba20c6250dc4b70ad928660b18194942f22fc0ad819309b6085411380c50475248e01c806282d305a40b584b4917f056c0ca48bd96fa0b4c5c448b7839e22ce0ae81b4910b1184349487187aa2eca403c3f30f732ec4207479d8aca112a3ccc4890a6217c2397cc4307051c7e0e1805718a6318a38ec2e90361155616a83170092155404b46bd811a041a34fc3e90d37136c25a468d867a022e04580c2846712a41198bec8c6b140431d83af0b3a180e5d7851689f70dd45e94257875e158c12b42338c06135c26a84bd0952094c30080af044a05bc119863504ca09a413386af0d0a1ac4336821305f205ec27d86b68c6b05540b784ff04da09bc3fd879102f61c9c43f818707a61a4c2de8203082d095e280834317dd08ce2548253044a02bc301808f09aa140425e851d04ae09bc13482330c6a1a343cc8343075e18ec2cf82870b6a04f41e1468d897a13543018253015e12a4112851d04ae09bc13482330c6a05bc26b84d302e605ec0cb828503e2081c28e808f09fe0a1c06e868d0d26202445d834316c2061c398469387a60efa346c50109fe17142df82810bb618ec45e8477091118ee17c8343063518d60b784ff115a1e5c0bd83af11660f4c1df85bd175e145c23b8285040e22da119c25704d2147412980af046617fc4584233897a135c30182530952089428e825704d209bc31d868d09a6135411988b902a218d2346c5ff100d08ce17c8173032e05ec0b782530c6a0544062872f1196061c27d8233164d18ee28e85ff0f3918d628e82868c1711dc5b342578a3a094c12b82868c13105410185bc84af02bc25486010c06023c26a8501027a054412b869b0d321a7c17c8343075e2fac18d4257895202bc30084d704ae09d434542578952094c112860109ae135425e825704ea1a3212bc2f904ce05bc13a866902f61a4412b84fb89fe13ec303c3d31805180e26b84d30952180c134860104ea1a4a302c2e90c25180e26988a48c03) (ReplayFast.packedGroup 6 0x41e10a869e8147028c0838cb308da165c22988e3152209cc484459788da2244229c597095a114a448c1071966238c1388890991f323c1a3835311bd24ee02680ea820f041c236801d0b2d041e08380a388da32e4059893b1926220c09482ad194a05dc56580e7014532661828bb899270a9462bc30306592f3622f88a695ef117c47d4aaf89b22aba083ccb3020e32da54acc5707c610124f5c979072e267240dc46d15ed041e0838a950929049e64c8404820f029c4418cb9179a32cc2128595024e2a4440d810718fa2f044f58c92820f041c07a8bb8979b32cc2368c73096612c410a840905362f3265dc27304e21de21e2c3970789315e202840b0962315c1584cb988da2a542868496996f2a4440e4cb583ee069254accb3041100ae0158a949967052c517c521187527ae25b83ad13d6227c3e58267145d324e4e78c93114132c61278946912332c44488353116132c61a88cb0992712dc51782670f992bde008801915ed02e603f80b898e312b461f493b865a12bc181830517721022410c93b06aa208252eca5d195a31c2441c883006e324c0314883910611b42048c99896231ca52ec21514b903d618680f49927324c258817b18e5324e2368883192531f618780f490432084412835110512b2e5dc8ca918f9220e4918acb1105325e26d87f509692b2e236817b1595207664c881c98fb028411347fd84e21ff243ac27510e92f3607a8c7c8e4f0a44654404b8e4e012a40dcbcd103531f664b8c7c99630d544454caf915e09c44814cad89ba2aba655c0a1003532a610b82190035329e25b8a2e8feb086c65347c58f8a1fd41a787e2860f0c1c07a4ca7843a006a393c27304ea1c9a40ec88704ea2072441c883054a2fa41664ca5854a02a4651ca570456085c00d48838072128a40dc603103609d4441481b903611e440c4883910611e44404bcd988e17a41388273175e20345e6880a994302cc1164c9f95fa2de40cf8b6486171374185821d0969028e1d38ba70036028c1944597874a165a64ec107024d256e0bd81de847b137411e4947814e08b248ec4b3047124264ad884691c7238c4768909069e2472471c94706a60d444714c7d99360fe42f5859f05f631f24e6c353111925664e689e9068a256264dc81304ea21e264cc2731075325e1fc82730bd609c42cf880105f62012265c4bf099514be1d3852f065103d61d080f4992b0bc44944c9382f61022535ca6b14c1114e1d2814d014e08ac2298128992332441a983471285324649b834d1371323e46e834d12012d5e26c842296ab022c0754b4f969e2d542248b56991b0a441664c8b8726263a644c4750f320fe21e7c373079d0e0e1c1818c89971324265885297f3134c28d837117f11cbe26483b305fa1cbc28b4c87874e0ca2225c3d9089532161a589b48adb12dc2b64a7789b212d41f4c3e914ed320e1f5801a990300640c04a2788ba05c45134bc587aa11745e24c7f80f20bd25d8c34b06a21f62228c45d144d003600684508237046c14145338a660fe2513c4e31762289a63dc38b11092df628c84d7048e2df263bc03b0175278e1d683af13c52c9e1ea844a882b061c20a431180320c4257dcafb164d2b1625c8ac48b8b17141f94c73814e08aa638c309177131be0fe87a8937b118c23b89bc98db07ec0fc8738987f093c61f4c6b886a314a634c1f90911319618484b498c711d460f4c5f87820bc44d845ad848e2fda1c1c5ad0705315e058817f0455314e1bb8255179131461d78ab08b9b14741a1834f0b9a2512626c1fd0e251c660fe8718989729542014c43849a13ca2ddc2ab080d09e60cc82788b2711b42dd429f801a164c14f4c3188da2b2a5e0cbc1186130e622f877e848302fc1204c3788ea121a61ac01100320ac2618c96f072225b234dc3df0d3527ae4c7845f0f95273e4cc845f0f991e763ce840e937b07e460f49b383f2071a4adc869069e20a24a3c90506aa237249dc84106a62092498c95b128e24c449d495b936626f44ad49b39366273c1a68932937b0d1c1a9893e92b7256c1a289ea927726f41a4893a985f0e444174c2988ea298260bcc1708be116c3ea4c27984e27fc22f87f2984f116c23187f0984b26bc22f87d69847117c22d878c98430e9c054836d065d307e3cc8c46983b11dc2434c1b875e0d2c3014bc786ee2f1a2c6c58d04fd305e60b89ac98330e6436a4c1788c61f4a60ac391131d04561cc811498230d2c1aa8942981b217c139891887d7136c1f584b498170ecc1d689ea981323d41c888f298070e4433246b58d660e4435a4c019762138a5fec46d07be10942014bef8db20e644ce4beb86da0ca25edc99507321b425ecc8f507321ab25ebc39f060200fc01d832c968711b45a14a7588de29d2537ca6f09292f565ec83f88f7311743dc8a5a97a711940cc4bcd88f2131c28b4bc582e22eca5e0c393072e26225dec3af0a2d2e5e1e984c11765174625d85d0970b137405f833e96fb10ac2774b6d8982103a5a1c519086212424f2c34706a2279257dc45d15f52c9e4d084650fa52bee22f87ce95ef1024202843305612b4656886c9073225ba568c39707361b3a567c03700c12b360f881d8945b117436845c78b8e28b2565c3df084a101251bc3af146d2b26139883e8dd30d1c3744ac7868e279a562c3d508ba2b0e5e683be9583)))) (q (q (ReplayFast.packedGroup 6 0xee43828343077a066c3de84350fcd066e1de8be1033606e4385843504e61e221dec253077a0d0426a851d0bba066a385c2730ef917760dc8cba877b11841a187bd0e22094c21787e907a611dc24485db0bba16fc1de8885082a05bc293878283371ea4217819b0f691c161dc81330f8a1eec21a842f0fba1f7c1e9846108ee12242ee83bd14cd0ee61dc83510e0a1e0413a87968e0b0ee40dc8bb08c17029c07944cf88d22d921dcc7e306861fb40dc84cf0f1d04ce3e2813306a20d0c1dc87ed0c1606e43c7460b82661f141dc8351099f09d43d343b986820ee4269842f17be1ea40fe870a87730d0c1a083b90f7a1fa421a87e70e2207f43d78bf317be1e0c25481870c1205bc62243b997c20ee438c87b48773066c0fe870b086a1c5c129846108ee09cc38284cf0bb6183424383b91561133e2df888502de149a0cdcbe106821ea421a87b30e1211841e98253098e11dc0cd8ab107722084243877b0bba0ef420a41338f8a0d0424087bb0e1e04cc3d6860b086a10bc3ee87df17e61e042678be10fb2314423b819a8c1734a43f18bb103721e043ef870f045e061c3058a8d032e085c622460b849e182a694c7c50f761f8c1618bb08f8b0d3c1da8355059e1f141a487d917c234a43d64c7798ee149a694c2710f2d349e4f9835913b5112e23c844a86cb0d9426a40b7869602da692c5210bc119ae692866d04ca19aa692c26b04ce1a52691c26f04d21e9a53dc75314f61d2a690c475164d347e2198a8a835b0c5c04d407d82b201f40d6451396362e845ce8513160d320e10a8107820e320a68ec46f14bd346e2bb817b1a01346604381009a2f0a64166450f82f60c9628783250ba7174c1154c958a3e17825b9cc9513212bd657a8b7505a62dca68ac015001e0602525c46308ee292c5474d1388ce15622f0c4f70bc113ce1bb84d709e53446654822a8b770f7c21485ba86330c642d04229842a091405582289a1f09142934241842a0902686cb6f04c22cfa50bc2150b42090c1438a170471342e13682650d39342628582849a0f278c4fc4d05894e12cc11d4ca3840e0a1217fc35905fd0c9615282ad064a328a681c21901421702257c2a7065612bc2c94d0188e21022249c42d092523a625484a701662cd4115829b11d133fe1358b8499fb05e405a822a86fb04ec1be4cfb8a1a04a267cc5df198a0822480c34b06a224020eec1630bbe077267bc8bf0bbe109466a4b6587c21022449c27111250b6e16d80329033206440b827510fd2066139880984e22022405c81904e6202a19dc33b067212d25a9ccbb0ef609d43c8452b80fe14aa208c06908211c76136871c833b2d4c5b2819d15f91ff613987fc8227044c529472984e21ca2337c26b04da19ba405c271101500ce019804c99eb0e6c4b943cf874a05341e745a3848a168a679c2f9068e0c6a2fec51f0bf933c61d183670b512bbe1b38a828e3b0e6438e4ae995d211245774cef88ea316a600c4a90449296e6008a5a99db0e641cb86e099d733ac1ca83930d3133ae34e839b115d1ad635a8399072a2442674cc151331339e137839903310d6e1ad83c699cb05441bc480788c2201a5e9c07517a5338e61680ea96af2d5c1618440882b133c20a45fb848e17ea3cec3d908e61e72566c1a7159933860b88924894300442504cdf842e089229cc47102f614e256dc4710809220e441801a82671c3c0fe87e0825704cc0958ada94bf13e452f4a61875a2982016c02d00c513961f384e48113021c0448102966b0e9c196491d894e2472440c05300a22cd240cc88104ea20622a8c12f00f2154266ec4bb0736066266dc16903693366270844099af007c024416382c6064a66ac0bb06330854121803b044d0b8e18c88bf081108fe171823e99a732a400d809d044d14ce17c83470a6506e610a81b899a302bc1b6832a999f02cc5fb4ccd898211e428b433f896612a419f4ccb81661722527c4770d2616fc465c5db149d2186465827510c118463088c1e99930f9c2114cc7974e0c9a0c1c183047133161218bf6998705ec3254cc1872a329613481988b43090c293433388ea12fc1ec8c470be2097c209428988ea0a240f88c1e837309142d04165868e32941fc413982ca065a05cc139066602e20b5c1b9036a05ac06f45558042155265fc23516c132f607b8c6697d70e9c0548bea99730db42e44cb7854e164a656c36d1759124e2378521040e124a652c5eb0b3e1c7a308c1f10509066e1e984610c1a183c30885bf077a14c40cd4c5b83f2118c60f4bad854e178a08ac26d022918262638608964f11745934a5b88ba296a0bac47102e9178e1cf85e28107135c5d640438086020a295c0430a552fc629185fe97a70b4c0128048806300c45f84b8589722f4a54ac4b903310ac601e82b09213030c10c822691d305bc1f948e786d22a0a448c14307320f0a441c7f51959208605f8b85096616ca40dc3e3054a100a000c06d0001123e473847911d1077e25884a50475057641089088147220c051817b1122077c0ae83fb855a32920efc3a708da028c0bd8883152a22441fd881b0b2a31620bac3e502ea10120aec46d03ba22440ef840502ba0f8462c41df88da077c1fd848f1036316c2884c6587ca206a565c19d16c1224623681dd08120f941f081bc8b2f13746324447875e111a229c17f1595) (ReplayFast.packedGroup 6 0x153459d808117ee08b4113815f043200045ba859b116e177c58a8b6916be009c0878159008a002c02b8af9001a0a3400d803f16f6030c19e85551711003604080510019002e035806915f203345a34001845a2c8400380290a9a2cec010800b162a043c00088b316d10086116800700522c84023854d167604d40f8808100422be40668b470506042c03b827d0d2a301c130802716d2074c58a40218102008403980490a6e301404a810f159e2c52014c00700522b3c1164029845a2c8458a8027165601fc0038029037e089c10c80ff1676043c0188b7500da0a52018c0070052089c10c80ff16762fdc0df8b2b03ae073c0ee8b6900fa2d7a014cb21162a009c595807f000e00a45ba8cf916be04dc2ae8c0500620252014c8b3162a2c840038b69005200c60878b3b01fe02341134029838601b45908027165601fc14a400b80be001e003800b045a00a403380ec800f00a40188007024100c60148b47044e0864559822d001612cc2548bf7006230b406a8beb1712026459d81230a1a0e9414384f1005a074c0ea8b6916ea098413e8887071a21f204cc2bb0115002e116802917ee04245908af900420264595800b0d1a03ca04cc07f012a154c60981370bbe2d7a014c0570051019e1738b8a80af08b41708b8a80532be40148b210042089c1168109001604740688b151712015c3f68537180a06b45bd8041807e1c9a014cb2115f200845fb8109165601fc02080951676154c60980290132019c5af409982c6141c5b4404196420084084807f012a0dfc2a0811d162a01a402c400b96422cec0408051004201041138219045a057c08480950aa6002c0348073162a2dd401b81d519f222dc00d8b5f16d20a34510400b964200840848b3b01020254005853b17ee089c10c822d0092015c04c8b8880af0b5402b803f16f5001e0038bfe808f2fdc116822704320b3c0b98047062605ec590809b15f203545c483170b4d026e113822d02f22fdc04d45a7855e2dea04dc0571712086404cc33d0185015e16a872716f5011e59082cf01ae2be4010804701360264084807f01022cac2a68b3a808f06fc16780d715f200841bf800b0a8214ec0238b1500d2015c084810f01fe2cea023c2cf01ae2be40ea8b75008e067c5c58b5f083e065a0bec471086605f40ba8a548af3269423287d687570eac2f5456186a22892201c2f10e3905f60be8402892b117454e445188c2228a0bec57702fa102a206c175189505560aa827104ea1a121d5c59f14490e361a88878866b22841cc869684f725d422d897684031d4c230875683a321b422e887282cf03fc0814003842e000a030c2fd07660cd2001c4b1095212b42598a3500060da41b6835906de027c13d81d108a20d04100897d097e0b341a083ad124e0e440b3898500c229d44bf87c9144e1d32100c2cd081a02b44f389430c9a193c1c884bf075a059c10041d1859a10341a08313092a196c69389690cb2284417e83910756132419a85a705be0e342d786130b6e319c4d985cb078207bc09a807905e2074224ac99d130e0bf4166834107220eac2648335071a16dc24a806118be24ba24ac4950972269224ac3ab05fa084419a85a70af20f544d2427b859a0d0424a85e50c06161c1a08391097e0eb449388f102ce2614030897f08ba329c13d85608d7b09c444646039306161e26182fd0756161a2f2c8ff04e222aa24ac99d12fa11461a080ad89860bf41d98586800702b41ac836d013e15cc166836f06d20d040018949127a254426185e51a262534030894b08a205bc10a85b90ffa2382030c4b109522ff461880a3084a11b41568061084612543fa81dd19f117962b98a41129e253423a8b731745000e1b480030ae62622001c36f015a0d04525860306b20db41b780ad059a28045258573097e344c04f834109660c4c0de8b190d7a2ccc58f87f50bca2c3c09a80028bcb179401c805d065a0e3c2b0810b0d992c7e2b98d1316321af459984b3062604d40018b0f0bca29d452e45e5924617940324b19963e2d945924b0f96322d945874b3396662d045b2c449131d29764178a4d84e623ca525c573132528062b98a411496280450182f108ea2e8a525c4bf0ae62dcc5cf8ba3149611240de8b70949730540b389fe815b0d642b983690159290625884a9095a12cc51ac0df08d6336c07140ad93120ebc4bd409f813e02b400d470f898e1c3a4d9c4c91779208623380de800304d4000455186da15423dec51d0f7913ce2908d1c849b093427947ed80d2335a2b9c39f0ae5142623485088fd312ec51a452f88de3162021c12d00850fae054852e8437086c1f545a98522315a2b3c93d075e2522001c0030ace025a255c4a5096212ac68b43bd8a3a0ef217fc0af05fd14a61b685a8882f11bc29443dd89a20f4c0c38416853f0f4c1ee829e8fcf10bc52347e386022faa2a8c0ad05520caa100c35507f217cc174860303de2f541e182010aa1161625d85848fbf0a841934383872a03dc1c147998f32103a3ecc36717591f1614d8a408f7b134c5ee441588ee0f4c20a47bb84da055a3d3c42f178d1e2627c830117ae12123c1c52119451e0623189b28e33116c6444711848a334c0558bf68e1f0f64526470b83f2292a382c43108da10122eec2470a4d0ef612883b9844a12a4278419b842a2972099c7c50266)) (q (ReplayFast.packedGroup 6 0xa4c19182b09443206448fc46516a50c5604f8a2a829312dc1ea87b9062a05222dec91f13a616f437f46e593960e643724a198e4e29da509c95b04e62f62500c39107321bb2494c92907360e4c3474929907e0e54345490188ea232a433c93f04e62542154c6d5072a263a150cc191331027e15482a1013e2e9c57747079202197c13787068f3f219c350826f0f3d219e13382690cf11e9643386a104da21fa353c7a50d4e099c33f47a584d209bc3d2486784ca09a435b46bf8d7e1d2a1c1c0b306d62cd40bf892885fb0bf41d983828b7705fc2dd484b8f861b42420c86710962102433c351069620f2422c86706a22112033ca8500ce0e544b649e593ca198a4fac3910d9d27961ca874e93bb33d436949d58daa0e6c4ba40678a02019a486c90d12ed0216079808501e10db65d3836c8fbf02bc115436d86da0ca41b687df013d26e61a8834b1371212e1a3884a929b05f40bd87a110c7027411547b5929a25c2346c9e50d19076e26081da8f67117c4d347a18962085c10c879194aa164a2f3c5e713291a8e3c887b30d6d19ee351867b04d21e82351c26f04ce1a8a32ec9050cc209ac32e46b98f6a19ec13586b88f6b09b413787b49087218c1a888428bf317e411349c985520a8465449b598fa2ee24c6c831072e20aa058c225045a02c4654438d871a08aa4bec38d1952089a3fdc7fb04d609943bc47fb8ff6099c3bd495b8d120e64418495191de0e6c356494f8ea20e64331494d87361b424a5c27510ed25260578cb8928302ac654493f90560e6c344493d8e960e6c331493582863172426c82708be1df20edc4c3098a21320ecc1db03b124ce1d182fe925305dc5d34359874e02cc649835919320ca2493c6d7072a2642407c395105d1ece13787b28f870e544c5478d8f1a099c40747c18f82259c22f87c28f83116c23187c0921b0e6c36b490584de09b4384490184d2099c32e43ff869a0d4c4da40e181ba0384143432187fe0c820efc08503bd22c60c88238911b00dc01d8128911311c42af466b8cd6265a443c977072e266a441c0170e2121ce28582490bfd19be238895a881b11c4206405f80be19ba436c39513190c2e27b83e106151ff61a8834712f91fb650c81248fcb0a9c61047db915a0d2c45846e9920224341a389048dbf1ba436f4321864212d20edcacf03b51f5e00183788f930f9404f479184d609b433c466b872e25ca309c36d0b92184c2f1464f8cd6193c134826f0f211e7600c801303011e1e1438cd50ebb031411b474d9822255a38ec21518a90e7e180839f02ce021c08146bf872e1d42355c4670921154e67e85528d2b13e418084b48d1b32144e4466f8eb20d2c3ae465b98ee089a32cc941068e24d2327c26d0cd519361218cce8c270a8404f460387360e4c37645e7872e25c2034c0691905111610a8a59048a111411245bd84da3372184c30914ed12be25785bd0d81172e2aa86be86af0e8c1ab83c68b8713e41ce855e8b7b12bc1cc89328b6f099c5c245a98ace0eb41d9893e8517148c14545a7849e16422d2c81f04ea22222d1cca50bd506ee1d2814d0aae048c6168bff01d505a60b481ba8b2f12e4511458f873228a22c3c03f174d0c0e1228302840b16f41028b268aab0e54494432d815e168a181c0af17ed0b8619682e1060a0c0c0bc8bbe8aa705cc5d342b3874e02cc1ac812b150600fc1594551841e2de229dc4c31451141e33786ab04de1ea2276c16f124912be1cd83970d89129e2f58b6c86230054188442184ce28a21edc0af0b910e360588caa86ff0be42c242e185c208aa1b5c0b30ade12cc59a4359816615bc259832886571484518430f845612cc541430d873a3252173c39f0b850b86259832c857702cc095429f88d6144214ac4c108b611cc3cc428d86da09865f384b30add077665f8b2c83af02cc51c8b3483a70e6c0b241c389a613c20d6c51f092d06861ed829e82bf06845764137815e2942082c26704d21a02030c45901be2bea020c26704d209d4334400380e60d641a080af17ca12cc47380410952290c1278bf7000616a4286839f050e04f413a84cb10760fe441785f305d217a42d285cb00c2212a039c0af0b722f94259832b007e0ca41278be70432172408280410952290c09b807300360a940af81ac835f00fc29641ad8a1a110414288b71a19057e01f8783030101061278bf117ca12cc02088a10952290c45580af065a0e7c1958359068222742c3889e808302bc2dc804117c905663bc826f0d0501ce2a88cd3054201ca09bc21717c904b621a82a706d613b4285850d0bcd04ae1d3832e82431294253836b0b1d04761b684ae822309d43c3410f97621f941a387da821700bc02640ed81be316206ac2290099034e1bc80d192622e42063cb1702222d22061c06d1a31026e25c84bb13a90266029804f00aa2c3204ac367011b0e8c19740818b2e220a03bc15b00ee031c0698227042a064a03fc2bd195101f626d804880ef22fc2ef842100930914024406d89f201b2039cba719a101b625a8069861e0c3400d40678d921b643658a850fd1017e1a383510ec9015e12782828093085411d404789821e72018cba9142627d41a189dc805305640f281ae804f04ac56e812d15b1008623583ef03660492006c6d70732266a005c97907361b62003c26f0f2d000659080070052) (q (ReplayFast.packedGroup 6 0xd04001855717be0ef40b78c53086a1e9c5f08369097208cc0ab838b14fd0da64e8834313d907460dc81d0827b04f44d742358006276c1cd858483a321d446c413d849e314c1bb87a7086a28cc127851d17ea0ee45468b610006155c127851d09e212a41138ab517ea2f84143813d018a2cb411a8233109e21940e88a36846323ec001823106d2276c54d8375946628421b4c00317c228cc187c30f128624dc1a18956861f0c3c550834513cd0c3e54c89ca846301cc4d7409194660de2039c09106de01ca048c51d049e02445e48a45012712a407082268123093c04887bd077a2e4c21d840101ae22f4551409197c2147412783750aae02440498957128624dc4b3895f08c2068404785ad112a09d441341a185f2095c2c2409381220dd42ab8be1049e0c3c116816f000226b417889e713962814230829d0b8a2a92048c3750aae2f8428e824f084e0da411886c7128624dc31e863f104e25843a484bb05f213440c380e1044e08b444a8211080205ec546826916ba1f0458e8bb7012602440d0436981c23312118c375049e0c3c000823113590c3e28e80e084630bc44cc418b8976062c118829d0796127c2e842fb88e6104a159c97b072a1b2a14ac907068e243a0ddc671072a1f2a0c2c89f072a1a5a0aec8f3072a1ab20a6c6af072a240a094c603137e0e543704127872a1b3a04fc667072a1daa02ec15714520e2c2bf402d805a252c41b404782de0fda016c05d1296011c094815d013e1384016893e80bb252c093818500ba12fc159405d808e04a404f84e1005b01740164127808e057404f894b09c2049c49f84e1008e027c093894b029a174c36f414d9296011c04f846d02ba253422984bf02f6103c2f5859f105620bc1d0881e825304a40ae894b127e0a52094c295071e027c023808b06820534053812907460bec4a588110efe06ec41c42fb852a057404f80471296138424d80a3127d0a564a5809f02ba0a5417d85d3187220ac3f4882c85f70bec0c2830f105a130c1b4430f907a1a2c29d42fb82f630c40ed882b081e17ac2cf82fb10590ace2c58a28852b027c023894b09c205341d280a7011604a41a0837301460e8c61187fb194d06ee0fd871882bb027c023894b02ba1a1428781371872203c54e418588b620e20aecbe90a51027e4a5804708ba027c49f894b1066029c023894b08ba027c40883d509fa12fc2078bb30bd205bc1158211029209c4400409f826e203c49982b2808f252c3418047071e26344ad86690152152a023c94b061e17e44a58683061e011c2708ca707f2116422d8c390bd620e4415817b0b3e06ec1158c65030a12c4297882f1a02027c2ad4047861e1a0c4a584e10dca21040ae86f90ba611c40bd894d058621144218295008d1be63fd80a714851b961fc894b0dca162a345c81304da1a2a372c5eb0b3e0c3c341894b09c21fec238817b0dca09944008185013e2012372c94b10210c3e18786831296143c36fcc3915390c3e341894b061e1a1628785d2861f252c054830f0ff51a0e4a5845d131a256c5f480a9105a130c33485c905ce0d0414d8a5b106519a661788308bf320ac1a888308ba719a4342458b8d06204222ec58b1296117454e458b9296204413287fe88bb117441945578dca0e5c1cd86f88a970fec64989b4879f25d41cb899887430d4c0c24369868e162c1b4431f86a20f1217dc34706d106ee04780ab013a1b7c18f4185944a0bec047829b0ba5048e1cd8a4a81d7152c2fc402d86be05341d280a70aae048c01680eb0a8e2ffa093c3cf014501760bd847106be053468180a70376049c6398557148610fc25984ad00ba28640c2409f82f6029c11584ad148611c41d0851101461492045c14d014e155c091808b013e338a33ac26d04d619cc1a386748a1f02bc187406789fa019a0ddc453014e0f3c0dd43a382f6340c02e8d110522346a1b4c17b0a1e1c7a159c3a306d202bc0a682b30252048c04a802d16a91bde4fb83950ded252e139894a915b222c1a688ac92d725bc1a5896a8cb326ec1a6893887ff0ffc32c4a4b87261aca49dc17b02da089415182ab1951143e679829b011e143c680449b929a11b4219820909351b7e14d8d1a8a1f12c42e0430f8a1e05ec36f85c119260ab4654409f814e0e940a6812906e624ea04ac095013e05cc187493b81d6290c0164529874a053405483690a52048c095808b055a24ea521c17b1a061704258821714aa3402520ccf311e1114e27c839d14c506be0eb81ae854b32a411241d783ae0a94229470f830e1c3a51cc2a5195106be65080b3035e075a14acacd052928d6132826b0f2927d63d5886b84ce21da093c471024d19ce136826b0ce505f6681817c901f203c344468384da0994341466984da09ac33447af88be339a3d6c9f50d991b7e52b8d1b1a0212c467e46db840e33da023c45b008d0fee1fd8382824310d4090409b896e026a229c453016107460e8846108b621aa352c6df06a20d2c36d40078d4a09a400346a58d32099c339467d8cfa09bc13386a48f2f09a4334467d8f4609a433e477b8ef61eb413388788ef709ac13287968d0b1a14137877a8d631ebc13786b08f6f1eb413786ae8d7728d43db826f0d7528d6135826d0cf928ae515887704d21ab2518c273100128ae13682650d2d289e23785fc94470b246544323896a) (ReplayFast.packedGroup 6 0xb2c16280dd045a089c10c803d177210f404840dd818a0374055809d05620cfc00d822502ee10f407685a4807b00f439340ff8b8205ec2588ada81f7128c07640f389ee0f9c5578309003503b607680f305aa0b4458240f396020b5c5cd40ef8ea20bc43ab4005800a029c12780ef01ae08b2077c005143e03bc00285a70fad03be077800481c7038c15784a1016609842c3832881df093c0a5860a81db2e745d082d3160d038e1d382ae81b3052c61d400580060012069c26f153903260b184e6812308c42d240738a3a070a002c005049e01ca035c4e509ce10f2002c00500d6119c048809981323112048c0c9049e14845178ce5012200ec1428467040e03a42ca8a7881a306d409240c9849e14842338a2f0192037427884a501bd03262338bed013312c406f407d94f203a2035c24f00d605a4002806b0b2a1102035c06b0b72147403e40938b522e3a035c09900d6024c2094099849e0264035809301920a2c1fb40c9813203c42a6806b012600142cd88b709ce22dc079803b019213ac15a80e910e624c42898a651695032645b846b01d10266035809306f2148c61d409384a215a45e4406b849e01ac0498ce5088205fc0bb8005087e13dc16c8090812701ac04982510a3a0a12049c005116e139c220809301ba1ef4273843a81272fb425880e280d7015c00288b70bae139c220404384a230045224027804e15ac573819f16a1009e5ad815f169900161278073000a009c021824f044e12a4539806a8087093c013804301ba15240684027849e009c039c0d70215009e12780050a420a141278027000a08b40558225042e334c039848d0e4e0b1c07d843c81232fdc0694027800a009c1278a3e804f01cc127802700d72fdc519837901a5009e002824f0a4230f40028207004e1b6c039824f0086054406e8931095e08dc0ee88290efa1a1c4128823109a09bc2b64043945e0012013c005013a123400e8581019203fc03980050db6081c01d80930b3606dc127848104ee009c0a880dd01dd009e04c80f106f20ed40b680450086009c04880d900d62b5a06ccad315ca01bc17b404381b2038407682d31652010c59b40ed81da043436a416d82da08cc5708ad503d62b7a0b6cb5d05a62d7a09ecc3d046d03be49888bc81c307445a340d996220b4c58a409388020ad2035c06b17f502460f281ed15e501ce12780050a4201cc116807d81c20ef2039c005086210ac0398bdf09522fb401d8a75030200641664073800a10ac2188073049e01f42968013059901f6002852101c101ce1278783000b093c002810b01ae001202dcc9113e6276c1a28968800b024c02d80911466155c1878005012619f42dc808f182e329c38189f313b60be411a400581260014039830f079500160398091049e110421f807d000a034e48480ee800b01cc0488441087e05fc0bb8093061e001416c4085926e14cc4b4407d80fa0212048c09304ee138409e405b849e01cc048805b1466036422080d281b3311410b824f01b205b202dc073012205ec2208413037e28cc02b859b055e016a048c24f077a2f243de817b087501ce0398090856b320415a40738682024c03942fd84d20bf216cc221013a0e2a06cc4710ab63162049c093049e0e8c08540938126036412784e102d328cc06940d98742054404984e1074633645688931049e08b406e8225042e12c425484ad0966149c0c980d902d2305c25f8a1b169e0b6456587068743093c1d180930892093c270837907410e8e04983ad07720e8a068c15101a10e8e519824f07450ee61dc817f02ee024c270843f049e0b1c6694085887e05fc127817701e608844988005010a0e2a224c523050d104e0a8837907ef24c41e5c24f17210ee6519824f075a024c66c83a389c2034202dc93116360e8c5ce85370a7e016c5d043ad81261384048407d998a031403e41cf839e06da1d1c93106f22e745838bd31741042e085822c8743149c275438b883a0dd614c801a86d3136c11c42d995e22c242248b0284672ba4575403d807a00fc116423197162bf41698b7e826727bc1d989fa81db2e345c1844916d103ae101859c812728cc04940d9849e05b4238817b0ab630d40764093849e024c4d88379126211d45c94093849e147404983bd0f7a05bc06b80d9141a2e4c55e8aff12b2116c07584af12aa1b14527890112a606640bd826f0f7d03ae16a8c8d17010366127851d01260ef45ef84a9044e023c3de8bc901b2116c07584af14fa2e4c55e843b02f604cc62481f10912176c3d781990d8618d436040eb85e22e241a78349136e11cc5c640d9849e0ef406b87bd1792036449c89630b9a2e4a06cc24f01b222f4200843a81b30d3c1a489ba812714741278093148e08c407085d7050a089c11680e5116e03ac259842701b229a411982d906d224aa16cc03f05b10da623a8aff17020b4c5c6423393d20ecc6834231849e14740708285044e08b445b80eb0966000406c8a6913c60bc41d685668127147412780930a3a093c277843b0bae0374116817b04160a12086cb3b021a2c520e8c2d3168904f647d823106d204f411981d086d3000c09e823313b627cc1a183748467000c5f08a330466283c4f8834313b108ce629843517c2000c119846106d22812119c341077a05bc6298435049e1e9c28e82331416293c5024233849e))))) (q (q (q (ReplayFast.packedGroup 6 0x184a192c4bf0daa198c5e2867085ff343c17f431587ce325a17fc00701f9017625b805c85131f1c1cd8670825b147c18a41278722049a090c1210259030e25980c2842f116c144409988c2293a003ccb10132009c1928a87188e17ac00384b70006093c2dc8c45042e28cc01a8d0903e20ce463182fe86732b4425b8338806b00d462c4099800e11ac04c43398dae32944544329850a118413a88a88517093c145432594ea001a0f5c1eb1451001e2d08006846b16fc11a866b0fa216dc4524235951e08d2191c0fb0ea50c860b88a7a800f13842dc80a7000d0c561ce835a861322b41a389cc85cb13e41808c968183030411d427b85ca0d1c13d42ff85421b5465288a685f72afc3a642f795ee1eaa172c2e508b6260a172c27b068e261216cccef12790b5e22d8c628493092414542d5866619ea169c745069a1d620afc3b7090d009e013815f05570004127893a82bf343c2ca802c804f009c5488947049e00b40af84b107c60f941c640279a1e009a151c209092d010635c86bb06660fd2013c4e1000f001c013804081f71194386406180061ed2020c0fd00c2000407d804104571e54137869681f702ac62385eb0b7e12fc07d8a29045609d449f895b0a460d5a115c3350f2a148c1ab8a8f0586277207dc465046901863838061000624f2055c8a300ff09d44194061988e17ac3a98b850e19009e00380fd004e01fc0308041153a09d449f4061800203ec0308c1680ff12fc20785f104be17ac00380fd004e01fc05584b701f606d4115819902b219f4387867a80ff000403f8c4484572b442a38cea836b2f343ca40fb8002133c15182ab19523112055c93d0e0e000454e820b00c31e846224027815e0c9417f4007800e22ac13a883a800f02ac0da82190b72009c04780fb09620184003421994662b42003cc470bd612dc54e80070a6622740edcca50d9506d607d80ab1442193c4338a9c815703ec01384b3000602bc473864f144202ac54e40fb804e086410b84b1036a03ec000824f00fe29543d084cf0812305c0ed850b0bfd03ee01381b5005a133c14d80fa836b06d4001802c82db09d43bf40ab92b609d419a402790c6009c622881c804f1f7c0138c4510ce311401680ab1a26193c0b5c091153902ae234816b09cd009e622822b01560e7c013864f02d9009e622802681b72774486833313a9009e14384df015608ac1cf84f907c2133c19182251a3e036c1e68026815731143ef822b09be0a1c27b80ab019e12d4188837483af15bc0eb878885a31c2422f8740805315d401442cb813a02ac00d423388c607260fc81c8843f118c1194205840a2492031c3970f8d00de0318923006e0daa0ebc3fb03ae0d641c1821f0641067e653819f145105660ac82670f2d0b260c388c2858f118447b42c58db20e544c942b5885214e203fc5bb00fd03b60b880ec8563081c237800102f610cc337855b0815065e0cb8a8d19bd08fe11f899c855b211c1568852850b118441c41db95a2076c14241b5836a133a157cac713950a1625b828503ca1a942d1840e850b138c2f8825f14521a9c33d867d07b20bea064c1770525009e143881d151610fc064820f03b6103c2f682af004e0a1435242af95a2193c02f820b14350ab61a188688417082c3ab405f80be1dd43b483430ec10a4e2bb8790850f00b440e423f8686261a013c4cf047e0b940134285896e2b4437480310f76118c11ac77f04ea1e52119c1f90f31088650086f68417118c3864039807232720e0cc7b02ad037e06780de814b029405a801b052607020f6c1830c11064e32c834706a62512086c4e1021a064c1a386b083d7127407641e58fb60d1c1a888b8833f13042628842807300e40cf41dd90fa0e5c43c41d388ca1f320e8c4650f5505a64b4847912c905564ee8477121903ee0aa816901f6074c40e41c3816a04120b6c8191442219c0b641c1816a331a0dac2ad147103f64a580fc833f018c64e414d89f2150a085c10b029a28520ceca3513e9064e33a826b04da1a020a6c4611361048e091814c82db20744058a95094d05a664d82711461058e5d2892e82bf11a406f413986de0ca428684f0821b19cc3db410b88c22692082cba7062903ee416827311e103be1cc898881db12e456140e181c22b8a074c8b701d103763ae8282816307045ac40918122118c23087ce8123268c23287d48003093c00080d70216000201ec0b102e605e44be40019466093c0c48000800b041469186a8800300040dc8004800300145f0800101ba00f41278227045a00141058179058a32a201ec00101da0374001803d00760274105800502e60b1400d403d887e093c1128091096203bc01e840681db0374127800509b203b411682270bbe12c4211824f045a089c002810d08810246112819d042e064a000c0dd049e03ec1168091087e2a3464f80010e85024612780fb044e08b400180dd000a0244086c17f1445024622082af012103ee06e800301da093c055810d087e2a3464f80ef0442027400285770e860cec07d410d887e093c11284b3095212c46548139193e03bc148840681df0abc2d28a7b01de2e6a076c00301ba093c002809d015603b41108a77177611042d2833901f503b60558225042e334c1648004800303bc00040dd800a2f84290800501ba137450b40dd8a42093c0028003050e) (ReplayFast.packedGroup 6 0x58c1c141dd87320ebc1cf40b7877209a41cc8cad079203dc65e872f0b6211d42f680b7135607744d743c9875e0e7c4c943b984d20e6423b8c51062a183430785af0bda32f405b83b90792264c4d28cad12f10f2623b839904d20c54628860d077216bc65e83c9079a09c447743c987920f36090894913150f26635897083c30784138800111b507860f08271000223e21c1c349078107861a481e086ff13ec2098448822709ac232838902262a521b7c4b908ad0d4e22d8c47097e11d416b85f10b1e29ac0f1853106a6121a1b5c1fd05ad078617884c9075e0782097c4c309c617cc17485e9175e2ab460d8c51075e04bc23e8c7f0781087e0cd822481172a44045409586ce0252032c4c5043d00de01b806486bf116c480408b874a022a0ebc4f903ad03260bf80c8850f0d2c1fb40d3988e17c42988ab9050e30742c780d286a701ec2294337848e0d4a069c13b03c6034a195ccf312dd0c76662824305c71484170c36b02790b7e0cb81cc806b05d407f8a8b00690a9e21385388273094c09c428788ee307a140c47507e907be32681d483d30f8465b41dd854e07720f0c38309fa0dba0eec4290a1106d613881b4835b09c447c415182a20a040d683c9084a0774236835f03c207ba0d6c46d0359078600081e083bb0f340a8c1e903ba2d0c0a88245050d05460f4828108da10940a8840105c607745a185e5005a1d745fb41e983d20a02152c45f15390a06236851f092105460a887050862147c2528a7082a3009c0a88d0f103907be64684ab081107a6219800083bb0f8441041c38f5209c43c941b1804e207203cc4c9075e0be41a184bb146e0dfc22381b104f204bc03c82df03de14ac19b40b589722f3c0d8859702de0a0418e401986ce025405a81c3003205cc15241cd830e03d20d4c4d71885069e28c84d4830707f42308a950af6060c0d141a5832e03d20c6c2e1008503b61e980ec82bf093c00b801519a500f6215803c81eb2d8c28a8b6680eb12e4230818c807b146451d401f83ba057c44380f5007a140435f81f9003e07544c685e70a9e009c2f5816f07121e040d384e705ae0f3a00fc15f110e00f435f81f901ea1384568810909fa14041178473000e11542f585f102de0e242be85310f0206940e681a30846122c0f481a900ea007c02c8541185611dc0c7415f81ea13845e084f9007a0e3c290832b0bce11cc2f585bf0bc21afc67083ce81eb27ac50f8ad0814313f423a815f1851018e12887e7000100f60ee806317822b44050825101ea00f2050c9eb08ba2f0456884fd0816168418c8cc50bce05bc0b980a1172e01a4335445d83aa102c2f341dd88ba0772239cc4713d511765488ad088ab22841cb889a83bb263413a827303b9114e1be845485c310d400042b1874e02cc170417d800205f415841cf989e331412185a1039e037212ac2550f4d0fd61d78ac1136504e605783f50271112628d8baa8847118c634441389a610ea205c17b004d101e00088eb04e2225a201c001112623920b4c43d02d209145cc416987ee13240b4840f0bd616fc201895d07f22582201c001091e11e4138889487f705bc00343f78d7a0fda1fcc92502de343a1fbc00111bd0fd62598bec87cb1fcc0fb876c860b23b41388898847f08fc4bc412b9a262a441e54039874e1724643812b060a00e21e5c1d50059074e0e98994838311840e042e785f20b9a1e2c8b309cd0ee617c84c7075e0d0c4d98aa90c1d0ede0b88724875b0004394873486230c445e543a1815e33c20cdcbf7007605dc1d0819a83f707ec0fb87f683f71c5c0fd8776875705ec293435386a62fda1d1c14307890e861f180c0849710d412540c189ba1fd4060801a873f15b460d834b09062f5208ec46d086632dc08e881b0f910e2e231847707150e3621a824c871728746344383875e0f043028ab086df11dc2ec436b8f0633521adc4db09ca2ed4664435782e601b21a9c4d70a3213c40658048867f2fcc19dc37700010ca62b18a36864b118420143158972118418a418b88c2062a18ac4cd08ee0ebc13c406380c61f320b1c16313610b9e25c8606824f1ff44b540ef8f5a049c07742d385a60d1c1a9874685bb13dc18a406989f201a214fc4f7053d0abe23585588543313c11c421b89f2086a142c29d11dd08d64dc82ae83ab001c11a800d014e052c06c8cfb03aa015a11ac3f1001a001c053824f02960364296850d111908ae16e84228403234c13387f881db119407640fb988a25042dc40d380f62f0a023c29b008d027e04f83991805003607e84b9001a311c2f580d305fe05bc27f850100022e5c19d817902e60d6a006c2ff02de0d5c10081eb071e049c56880fb1a4a12fc006880705360b9c077833e84030004069820109260ca2100c3f105fe2a3423080d309c208041278783135210e4524828484030fc40698a750401034e17f816f06ae08ac069864f123e284c0f5422b85fe05bc1f88afb01f60c940f540fb85fe05bc54f82a081a7000c17f83f101a60d5c0b780fb15a207ac115826704d219c207dc0010122148421686aa81a7000c1ab80d3188e08d42f540d38cc6253c38680fb01a50b9e1cf82e686b7093c15e8cd286af28cc07e433f8d1209d434b433b8da63294452432585fe05bc25f8325176609bc1ea87d2851707c4145433987560fe210dc3010436)) (q (ReplayFast.packedGroup 6 0x7541c283190486331406088a08393075c18e81d504ea18a208fc2e1198903060288053074a34643c18a791661021e0eb85eb0182000418c840b0b4233140bb8645052610cc04388b3110103060eb840b0b1218b406082750c3d0306028805304ce098c1098626804718dc01181d703aa0304061c62904ea18ca060c1d7081618842f5838908c603040b781c90c35030600381d6804718dc2f585bf018211840e5802300a201540278319048608542d08cc502e605bc34983bf0c860f4426d84b516722c4c08f80c2804713dc01141cb87e2014402780530632090c2d08cc514f22c2c23f8b30818317ac1c481d70182102c2d0816f0c42013c02984630392072c133861681830e2402780530b4218740b7823303ca195c27b8cc5011e168410a82430632188c312817303f2330c04083ed018107e62d7859f00a201541c386510b86195431d80030c9107260278053039107960eb805500a6113462341c5897207120ebc1d903ae18da0ecc2710c59008e5368023037a31e20ebc647039b0cec03941af809202b60658bf6813f075407e405d869602b201bc0370006017201bc1cd013e01740df81d718120c040d7803707d5075e0e6846510ee099c54e41cd84e2027c25f840f0bd616fc02e846511d209ac51481bf04e607340eb82150ffd073645083911522201204fc465097e06fc3278a29013e1ab4138833480bb07340ea85a1198a05bc047805d003e027c23284bf188e2a745d985eb04ce127c2cf81e506362a4434c405d837e0fc402e81cd042a16841218cd5047907360ec826b10d5017600f846507e207340fc805d064207aa0fcc1d509c209ac471801f08ca06fc2d282850b8e1dea0f0c4651539073616181d5039a076625f801f08ca28a20e6c46504d623e45cb81710e6d027e084800d08ca027c137816f039a2a7204fc10904de11940df83f103d6076400f8003013d0766006826f08ca07ac0e6c32d003d027e1378465001a07ac5cb879d188e0e6400f84650bd617d42df82ef077e0f4404f81130d6a073448d41138226317204fc01f013e1dcc0e6cbd705c9065e5ed86a31539043636c88ff02862672054c30317d2016c40e409988de081c0ec408d8a42105a039c2510a3a13d40398437000101ce51981f9077a05bc086851d03c2026427a8001086a01cc5f9819709aa02340e68766811b07e41de816f021a14740f0809909ea000421a807317e6065c0468003043602a40e6875e843707343b841f9877a05bc086851d03c2026427a8001086a2fcc41941e18006078404681f91466266a0fcc0a912ed0786086851d00e613545f98851032e07343ab41938332232a086ca330a3a13c42548227021a064c057896e8327064c28e84f5000210dc08684f1095201cc0f089d70c021b8c03c88b483c3147427884a917c5064e086851d00e6135400189b6821b147403984d5130201cc04680a91466265a054c63b0b3e16d41cb8343075e17bc1e1408d8a3a13c42548c4080d70d0c5c7405b801a2062018c06b088100560468031068e25d400a82ff02de00c42618870802b00c41a3801512e100c64c1805b0062086c016405b802a25fa018ca330061005602d803102a209ec00a840b1466043454e405b80b600c604680a909c208d4498805f032600b41e5868d0816009c0bf810f02be33bc064803083272a446878c470d4a05bc2f5826f0b7e043c492840b0d1902a600a80a90816023411a84950d1902a60468015046a0a94087408d815e000c52c802c81172a44016401581520054032ca910b4e00b202dc3410115005600a805b09c2019a02dc065002a02a41a0805b09860aa43dc829b015e023202dc01500b601941ea800d09fa0cb40b7856480cb0054159801501520d1c1a68065072a25b42aa83a10f85019636485cb0742212a02dc6eb072a278200ac34109c2005403283db00b5019627e806507aa159406dc16f05fd019600a80a9000207841698c8f07fe0dac0a88192802b02a409b80a909f207e44ea87b502a2243423a8065188e00542f889dd04be0f64533406582a224341c7802d127e2224032893c802b0f7c26d80db002a003c10e806c8437311c2f585bf07f107e627e82ff13aa05bc54f406580ca0a2206dc1f90852036a0fcc90d13aa07e41ef80da83f3103416c8288815302a4077801f03c30d041ed40a9803e0d0466580a9003e078400f87e5184233a425f829b0f7226520f0c39106aa0d2c1fb87e312f502a6077801f071e0d0417d80a9065e07841aa828683c312fc14d87b9003e0d041ac899483bb0eb420381f918dd06b60bd822482c7061c4cf40b784a61e9a03cc0b704e201e205bc0b702c60ee40d6827504aa20d41bb8bf2835b058c1dc80b704e203f447c842f0499058e1348399035a09c40b141ad83c2018c05b416391ee236c16384b905e20d242234079816e0e6403c816311b60bc41a482810b2a23ea0b1c06303c101e605b83b900f231ac0d64079816e058c03c827104aa18da0b1c12104ea09c4415824b11dd02de13481dd0c8e058c10d83b9135601e405b897880f309a41cc83af09920d0c17e85b50c1a0f0428b848304ea01e217ec59f19ba1c7c22c87c4843709a40ee8271000223fa0b1c26903ba191c1cc83af09020ed44d2810b09720c541b7827505fa26ac2da883b132601e44bc821b125e) (q (ReplayFast.packedGroup 6 0x3e413882f680cf045c03380dd00df227c13888f280cf004454e838f022a311c2f585bf00de019c64a811f85fe13b4154406780222a7408a8067124e021443686ee80cf045c0088a9d022a311c2f585bf042a002403784e105fe05bc0bc8173124a0aa4079810500cd045620580110232102c4608115022f102c08b411990962a72037c40b00de045e006885704ea2302037c40b096e311c2f5806f11821bb41108ca5022b09c406e891280df0c0c08b8c470bd6004400f836f003e004452c808f13121b3462385f505de17cc17485eb0702002416782710286045408c862f0e5a22bc13f831f026a01bc0f98030822f0044181801f153a0374479410d90b633bc3c241018002002407f81510202041e39c82730e4104062058c470bea0bbc526868f102a1e1449a885481ff245c139885c81f3009c1f081510b2603240f4829b01de25b40b2897b06162972076c24f12310046685810704d21cb443d80ed11920cfc008806305922012076c10704d204044608d0b10f603fc07c800d0b4203b4462846b019d041e07f8d0b0202140427f86b30dda041c37a84bf001a311c10a8cc50b420c642f5808f02de05cc2df8bb3172e24941e886ef0de203cc26d84f70dce12d429980970db9041e332833f0022018c34781870ddd040668580ff081605ec08082690d66063437a410190f6063446440ff81f219dc134879a81f3099c137869c81db311c2f585bf02de2494460840b0f3503ae13382a481d31fc419987ee81bb168406e817b01d5037622c80cf8b42090c662831900ae033c3f680e901b9033e0ef80ce80af33142d083e709b61c7409280c5116e015a075c1cf01322a1a072c98b08ca1f2a070c22f001a08bc40c40d78b060bbc0e240d580121692057c001001200b203dc1e300f600c2056c0ad015d034e093823e81970e540cc40bd88a2233a057c17502f603fc20283e3059502b60bd8433001205f421881b0805300a424c40a5917e04f2049c247001210bc5bc408587a6311c2f8825f14cd020e16080088103081c1244013859e004a029c2430f0501264f28cef0551001e00380d2808b001c1a9403f800e0df2018c00705e900261228215044a002401d8bf6801300c40ad819509b608540188077031200240ad841b096a2e9c0368215037201240098001044e023c0228271007d011647688e1191e0ce446e403f9132223c4458309067100c61208215001201240188369007d00c65fb80130002014c0248a9100620c140138403006e070a018c0070026000402985070076023c1fb80f5008a01240048215015e0de4498801f156e00c448e869b125e24b4097892a806305bc2018a79158a00c404240538092002410a83ab06d210f2024c21509ae08e4024852700ee06240048173042a089c01d83ab09ae004c029850d17a2146427480a50876106c157808100da0a8404985a914d20c3a029c4d7042a08ec26b80ad09e1012602484d7042a196c11c4049802600042fd81dd041e2a9c07c80010bf6083c00981dd042a089400484d7002608540bf817707fa01b404185a916ed002610a8245044a091410a8227013a00ec18180cb0026014c203804903522a441d68001157600245c88afd017a06fc0b980d516f207f447683e90102323a06ac59b08222c5a065c053009206a41228013075a085400081b9001202f40bc817b044e05a404e80cf08d61fb41068c9e817b083c0ee8b7880a706e402481a9048a00041818b911262147c06a4049809209140d740498092091410a8227048a032c11b404989b622fa01fc43d02a210fa009c01305222a04024805300260b6c1488a81042a091405e818906ea00fc11440538026014c1488a81042a091405f88b11919014e1488a810091004e0728013042a007400b8297020e014c14c84d7097a00041228a910462035c21e81ad0b2a054423682090546054c57a850d0c9e059c070827d01de0c0c08688e305ee286a072c24500a608540c4823101d603940768215087a087c16640ed9502085428c8b7d17ea0b3419e823a81d708c40c480eb01da10ec16680f983361772076c23103120854072c0e5083103ae1188189042a10fc220869b01cb107c48e40d789ae107421f40d594de1242066c3dd01d62a92063c139015e17da007c00f02bd030e1f28916818331b462687b081730ddc039409799fa2e9a026c173032206cc07c4033830e00be12981a48057093c0d2401184a2018c0d24009972a0134017800f006630b400880c116fe2c8c5c88317162e00ac0668b2f017215740048c05012e2cfc080837b05d62e1a015cb2317222c5c5a481310776051a008c04d005e2c8c0198011185a0394063802a818304240268033002230b4015cb7f162e2e1c5c5828f005614f419882ed088606f45444087867e32ba02ac26f01d9014e06b80d480a30e6409f83b10785013e22f844a800f0764003402388b60662003c007188e075a003c63703ae17ac01180870c8a1484003804f03aa090c08f85a0809f00042e7838100aa014c31982750c52090c0278657039e113c5b7842d0c85013e662808f04861484028804f08ce34941868a5f029a0e3c32a81b90c92185408b82570c95001e2f585af03ae001c0eb80c10392075406141c980a2013c0298243198a073c5858c33166103060eb805100aa34940e486330c62) (ReplayFast.packedGroup 6 0x75462385eb0b7e00a402c89248053019c01b802503aa311c2f585bf045e0fc427080430b420c64121816f19aa060453c888501ea05840148b6f0872136c001803d16ae2dac519810e80cf00dc01281d5198a023c548867f00061f841cd81b90a661faa02cc16f0b4100de01b8a33004b019c01283b5006e1e540338025076a09c402c40679522027a02cc0370f5500e601c8042804b01bc0338043004a0d9c17f816f00b201c462385eb0b7e12dc1f9829b0bc6032c008407188ca01dc0e840598d5a00ce1388696804b01d4012866d12a201ca012c07507e203840338671188e17d417785f10afa17ac1c485bf08ca01e40b88a3d151e31740fb803314a60efc0e381a3004a01c402c83d703ce15140c74079988e17ac32f893d0b6d01d662385f505de17ac03a8079022624f467f407980ea01de138879480eb23bc1cd87ab00e7019c0f0406f806e1f32034c9490085019e0338a910c9d019e3fd822f03aa252a01cc367007100be01780bf048a0904004836305fe01dc078402f8372019c034806f049e01cc006802f058606940b1875280e70034419406f801a038440b4069801a09dc070880880cf052c548809f1031018e46880670372018a033caab124201bc4378cc50486019c099801111a22a443808d1901ee2cf2033c07300ce01bc43740679556248466282430b4201a403385230149019e5558921198a168412189ef00ce01d438040699556248418c85a10486331410a80670e0201e41ce836902b602240344079955624842d08243198a27bc03ac8d1141201e41718a1480e701bc0dc886e80df09d4468406b845e0b7c4d5406780ce234201cc0b305760984643803901c627242a940679522018e13a886e8047110c25b845b188e17ac2f885e90a622ebc45182d7014209c40f88023194a096c12c88f70da2090c66281cf02362cc202ac30313a5013e3f28043801200d201ecd1501760fa41154035805e1654057402f813e00760008818802301bc0008011003a00f41b0807311e5007600880b5007a004400e890b12220ebc063825306ee01ac477401d8172004601780430022007401a802c808700bc00e809e807b0074080403b988e17ac2df83fb12490046008802f003a0752008c011006b262c017802700760f12008c98b007a00440178c470bd6173c01d80350fe627fc0d58001009e0b044fe4011805e311c2f6803b002212dc2408c270086148c0a782170fe2099c0ab80031916270a021c98f005e311c2f48baf0be214c401d847504ea010c3b58713014203aa021c02f188e17c4298803b0846043404180e8807b262c01d802f007a23143968cef0f3500f64c58011118e028c3d08c3e8077102c017403599660042017c011119209d4548885e803b2a44008c02f007a02e401e80c700220074033803b007a00bc0218bf9006a015400f8a4d0e421e1440a885503ee2e140a1858c80ab018c42b4043807600d405b804300ce007403a8087122a048c02a87b0810f01d4021803b00ce0074139878510b224a402a40758076041a021c0c7007900ee00e803d006a0cdc123820f00862a9c06384d70bba16b401d81b906220602033c01d007a00d433286ed0d6619dc0fb82730d1e0cdc10786f30e16024c377401d806a00744c5406380c602b200ec03d0022019c00e80c101de01d419f824709ae17740b78991042a12e43a781830382245203ac74f0202019c00e80c1010e03bc0088075040600f401780b9102a105448a4087810e00f2060c03d005e02d61b8851b17ea01cc52e401d807a00bc21b801d04a62a4a00ec03d003a031c1d4401d88de0072033c03d005e134c5fc8067028a11bc1d4801d803a0ada033c03d005e2fe4077806300221b343a788f3132226240a180d6807b019c4c9403382e232d2017c06701f2035401a8011018e094c060834100660d141a7803d005e277c1ae89f6807b1d8c1ae876a805f094c00480b5007a069c4c0802f030e212205ac0d5053a094c1bf801f13f2118405a403384a6031c000800901aa00d4008875b137e23bc25c803309a600f422489c5003e25bc23082f10ba9030612980c70002002406a8035018226fc47786dd006612e4269803d08922714192896e80671d6c41f8033138103063a780010012030435982730d1d030606a80c104a60004008839b01ca09cc06183651216033448a84d3007a21ec224891700f22442072c009105d030e28c818b122d03060008009006a02de42b80ad84e6244a021c0c1018500d605b850f016e11c40338035008602b450140438086002401a80b716860a9c043c75713fa00cc42e4043816e24ec1298035016e019c4a68a02806b045403380b702f6021c01a8042810f116c4c9898f086a2a2a021c0b702f6019c4e38087086a010c4774035816e0ad449d811700ce004425d81990bb600d421a876f135611dc24481fd01d900d6238817b006902de0338993022a039405c80b7071a03fa05bc1150242045c00881270f621ce447784bb071602dc48a4127822a09c4139838d1009021e0438ac8822f2a144b64115800223cc004810184e631d207cc00900023032072c0671686264a033c067150a0614138896d00060572033c06700222a72033c06701f2039444f40f99322118c3e540e580ce0394240810100ce039417f817f02ee0a4c0af806701ca)))) (q (q (ReplayFast.packedGroup 6 0x9c0bb80290086008454e4023805a004a00ec013081600741c78023153a00b6205819c804706d417b401d8116004c2058015003a010c0138177005a220c064401d89c2149460b851109f2193c0778a9c802b004c0a884bf00ca0054011802d003a305c0188a2901060102018c1bb0092249a00ec023002a0194009800700861f6401684bf02a2020c00e8c17008228a2011c4bf000e004c03280150046054460b8a290d4e12fc003801300ca00540118151182e28a414582d70cf9008e01381770052010c0a881050512243467789d4803b0a240aa8c5b121900562058013803a0054009803d00d2003457d8118803b0054009803d001a000c3514015802600f4006879f00460054009803d000e00cc54e8007007a004c00a802300620034094839b0dfa19e4677801d0dfd00ce018800d0fba274454e8cef025200744e94031803e00343cf8a9c8047004c57d401d825a010a00ac013007a00343cf8afb002a329c00687b48033010c04a801904460bfa009c013001a2682009c007007a004c00e8043188e17ac00684b7150e008c008802519821b42012c00d1145008e543800d073a008c467803308ea148c30883c701ce085a011c2cf001a008c1b5802514661ada012c00d04d219040224023801a268a00ec01d14ea00b200ec0130102003401288a2802700344ca8023007a004c01682ff181e0262009c023003a06e4240801500a6311c2f982e9001a004c45d827111e1004e0288399001a0ebc60d85ab11220f0423d81410c72004c018401d8046311c2f8825f007a001c0068039003a00b4348870f09261bea01cc03d145a003401e80230d4200e454e80530f4900e60068ced044209c427986b68047003401f8039004600f401f8039188e17ac006804b0626011c54385bc808f003437f8399188e17ac25b80dd008d012e00680550071011e65288ce807f00345038a9710c2311c2f48baf1852001c16b81f5001a194c2f88531186e07fc01f859900260bca01eca9100730034055403781b230fc0a58cb10a0a143425984a9111a1212019c00d119a233c1b5887e804b003413888f6800f00cc012840b009e1c1c0218007076a013c4a7840b153a04741054025804a00ce0068752804b1cac0128663081600cc133870c8067009c0bb80290816010c00383b5003e00cc54e80c9002e25f41e2827105ee09d41218c390ea900ce2058007076a007c1058a9c804b003408480250e0e09a42058730804b1cac0848007076a007c006874b06a2009465382710e7a0c8c06e82750e45009601287570e9609c40038351076a007c6538043004e102c01481770526165400782d0804b001c0068481004a1d7c20584bf0416163a012c00706a212041da801f194e00343a9840b0415001e003804b0086003c0198027081605fc0bb82930eae28cc38a84630006007c0128a9c806700345198770800f001c662808f0006311c2f5859f037228cc3b2801f0655001e5488043059e0034019873d0c321cec330840b058212fc0a889050e121cfc3ab8463000d00ce006803304e21cc2019ca910086102c32e875107420544105893d153900a60bf8026804b099c4504021871e0db400f400d801a000c014400d806e118401480250072003417f8a2b188e05bc2f581eb0b7e0efc1e8802114fe047c26d821519fa0d5a010c029004a00cc2598021012d00ce012846b09ee00dc230803905fe05bc62385eb0b7e0fcc14d8a2b03d60e3c2408029064e144427080330a4900e604f8215007100ee27b869f05b900e61f88029188e00e42f585bf00520e9c01284e1006e1204292829f0076019c47d403b8ae2249201bc0370052009401d8be9007a11bc095804711e223e462385e9175e015c2fe857311ea0174008405789ee13e447d801107663332023cc71011900f6014803b006e07bc47e403b8076003201bc271006e13dc01480251152289c01483f109c2009413b80a9113a22a462385f305d217ac2df88a1075e0d2c4488697025622941e980430562011c146403780ce311c2f585bf006d00ee1818028806f036c492403386ce010a014c09f006e00a401988a9010a22941578024806f00a41f88a87188e17ac2df8033006e036c1df403787aa229a019c025006e13dc235803b007a00cc62385eb0b3e009425b8cc5152206e404780dd19e6076a01ec38f0abe007a01dc029006e0094235827111fa02142ac88f8806f00cc0148c470bd6173c2f683f1096e2a1c01b803b007a055c13288fd04b2348201ecc470bd612fc2f485cf029209c447e825d1a4100ee13888fa806f00a4019803b0b423314047802502e6090c18c821507e22a1c62385eb0b7e05bc1df83d10b3e12dc4d68085134e136c03680110ac233044cc85910da900ce44d803312ea09c401d88ee80670094235802912ee226c042897304e2015c4774029805200cc4778271113500ce5488481007a01640198043059e311c01b82710c55016601e83970052311c2f5859f00b100f60148d0f188e17ac548859f007a254402cca590372023c520403d988e17ac2df816f124a016436a86cf192a0e3c01e406784e2229a02cc39b007b09c462385eb0b3e29640dc808f19e6227201bc26d0bea0bbc2f982e906a2050c44883a304fe04ec03d402980a6009601280290a4207541f885a1198a090c3c34029804a) (ReplayFast.packedGroup 5 0x1aa027c00700c5012e00382ac8093001c4d54047800e0eda022c0070589010e003810a800b001c002400b800e002a020c0070af100fe0038c24807b001c6054039800e2fba01bc00710a500d600389788067001c41d4031800e261a017c00711fd00b600389b08057001c4ce4027800e211a012c0070ee9008e00388688043001c455401d800e1e3a00cc0070e65005600387688027001c38d400f800e1d82006c9af000f0034205803d000d003600a800f001a20cc00a8007001a09d4139803710fd003e54880078026001c23483e105fe05dc20580d0800f0064003800f188e17d41778025004e0bfc0b9804305721c4200cc023004a008400e84e1087200340078c470bd6010c25b87a50332024405e8019037209141b98b9104e20a52011c02500420074270843905fe010c00687b511ee008c00c81fb04461542012c00d188e17b400984b7004a1164235879f00c2055a012c013019e003a010c025001e0084009846714b2027406f4027801a00b2012c025188e17d41778007001a009c015802d806a074c3e786d1126a23da015c2ff001e00a402140278026119c17f800f00860c64013802982ee005c388402785fe01f40094017802e03243ce40258026119c17f800f02a21e74459812507de1c4200dc5a1198a14843c3400f808600940138029001e05dc15c801a801f003c07e4025804a003400e800702c6016c00e802a804b003441940238f6a212c1b385c8803b003400a801d00fe009200ec2150046005400e802d012200bc0188032806b00340cb4033801a2a443518bdb12fe15b44ca4031805e0054011802d012200740068a91000608643cf868d194d00be5198015005a0034011809100260f9c26d8c470bd612dc54886a3005e1a543da8198805f0034351884b02d500b6011801306b610b4021402380860af4222402182f20bfa00ec02f002b1654009c01d0006004c01082c10069004e0108015003e00740098007004e05bc5468023006a05f421981b7005a311c2f885e904be2ebc01880330072117c0cf826708f21c3c5308c1b1006056418380108073007c01c8bcd101a067c0c380b118c100e613a8836806700cc3c582750f4500ce62385f104be05b4387877880631f4400f87b3033e099c452402d897e22844e784210221008e00f84b7188e17ac01181990816311c2f8825f005a00c419989bd0fa500c63c6803104ea235a018c70f0f1900b6100802d11aa09d43c6402d99de1f42011c40b182d0086548804300260b0420580150042311c2f5801f096e008c60b8198804719f416a86a6804300740098043004e003c064401d802a004c00e84590046)) (q (ReplayFast.packedGroup 4 0x33ec28182828017002c02a85a7003d003601a800700aa004c662808f002a00342358039001e005c519802f005600c406982f90c6a161200bc0550b4205ec027816f042a090c00384dd007607b40244015800e015400985a102f6013c0b78475040a005400f802104b22b1200ac00700aa004c2d0817b009e05bc49285bf0486148c1af401380a200ca007c47700a5001e02a802d0a4200bc020803f0086004c116808f000e003c012805f008a0052003c055000229d42d082250f42013c10880430996001c15e80fa800f00bc0248007004e00dc00e804705cd004e016804100aa000453a8017002605dc0bf8cd2802700b4020803f0096010c00f80550a4229d4017809b0036004c01280150652099c00c401b805a010401f801b008600a401b804d004500a602a8029000101360168055008200fc025809b0a42007c53a802f06520364002404b80aa000400d80430096017c014c2c1000d006e02a8a75003601540008a750051010e02a82bf00010106127805480770c6401d403f9466015201dc21500760134079402f805e00fc2ca8040805f0084138804314ea00ba021c0550556010a02ac02104e200ba008c103002100e61898038808b0e5c0d04039803e0e4c2e180108017011400581370071014e2ac804880a309d40104007800e) (q (ReplayFast.packedGroup 2 0x94c00081cd000203f400487a7000203f410a84d7047222fc2ee400180aa000c02a8001000e004c12182c1009211dc55e80070026015400082430582012423b84c7042a3314006800f000a002c017819904f2064c2ed850d0a4612240f88283018a14d42d98d05007a0042007c055049e32c40a580a701b2) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19026 : (runProg 6 (evenMask 217) (s19026,get4 s19026 0) p19026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h31 h38 h52 h63 h64 h76 h84 h90 h93 h94 h99 h102 h103 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u104 := (R u103 (R u99 (R u71 Z2010 71) 99) 103)
  have u101 := (R u103 (R u99 (R u71 Z2016 71) 99) 103)
  have u111 := (R u103 (R u99 (R u71 Z2021 71) 99) 103)
  have u119 := (R u103 (R u99 (R u71 Z2022 71) 99) 103)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s19026 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5421 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1203,Z5833,Z1203,Z1203⟩,Z2602,Z3876⟩,⟨⟨(R u1 Z392 1),(R Z5516 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1649,Z6336,Z1649,Z1649⟩,Z2878,Z4935⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5608,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u121 Z2115 121),(R Z6861 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 Z3193 62),Z5045⟩,⟨⟨(R Z913 u84 84),(R (R Z5720 u38 38) u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2313,(R (R Z7747 u28 28) u119 119),Z2313,Z2313⟩,Z3521,Z5212⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5444,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z1322 90),Z5972,(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R u99 Z2659 99),(R (R Z4211 u38 38) u102 102)⟩,⟨⟨(R u90 Z472 90),(R (R (R Z5535 u38 38) u93 93) u102 102),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1740,(R Z6476 u104 104),Z1740,Z1740⟩,(R (R u57 Z2948 57) u61 61),(R Z4973 u93 93)⟩,⟨⟨(R Z699 u94 94),Z5641,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z2164,(R (R Z7132 u28 28) u104 104),Z2164,Z2164⟩,(R u126 Z3305 126),(R Z5094 u84 84)⟩,⟨⟨Z982,(R (R Z5739 u38 38) u102 102),Z982,Z982⟩,⟨(R u126 Z2384 126),(R (R Z7844 u52 52) u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3710,(R Z5230 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5466,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1393 u95 95),Z6108,(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R Z2718 u84 84),(R (R Z4529 u38 38) u102 102)⟩,⟨⟨Z535,(R Z5560 u93 93),Z535,Z535⟩,⟨(R u103 (R u99 Z1797 99) 103),(R (R Z6656 u101 101) u104 104),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,(R u57 Z3020 57),Z4992⟩,⟨⟨Z773,Z5674,Z773,Z773⟩,⟨Z2242,(R (R Z7385 u101 101) u111 111),Z2242,Z2242⟩,Z3375,(R Z5123 u84 84)⟩,⟨⟨Z1078,Z5763,Z1078,Z1078⟩,(R Z2475 u64 64),Z3778,Z5254⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z5488,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u31 Z1461 31),Z6240,(R u31 Z1461 31),(R u31 Z1461 31)⟩,(R u62 Z2783 62),(R Z4908 u84 84)⟩,⟨⟨(R u76 Z588 76),Z5590,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u99 Z1854 99),Z6780,(R u99 Z1854 99),(R u99 Z1854 99)⟩,Z3071,Z5015⟩,⟨⟨(R u65 Z847 65),Z5698,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2276,(R Z7593 u28 28),Z2276,Z2276⟩,Z3427,(R Z5155 u84 84)⟩,⟨⟨(R u7 Z1132 7),Z5792,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 Z2538 121),Z3830,Z5274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5425 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),Z5841,(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,(R Z2611 u122 122),Z3880⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5521 u38 38) u93 93) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1656 u94 94) u95 95),(R Z6392 u111 111),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,(R (R Z2900 u52 52) u64 64),(R (R Z4955 u38 38) u102 102)⟩,⟨⟨Z652,Z5615,Z652,Z652⟩,⟨(R u121 Z2123 121),(R Z6880 u119 119),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3198 126),(R Z5060 u84 84)⟩,⟨⟨Z938,(R (R Z5725 u38 38) u102 102),Z938,Z938⟩,⟨(R (R Z2342 u101 101) u111 111),(R (R Z7759 u28 28) u104 104),(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,Z3591,Z5216⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5452,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5988,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,Z2695,Z4347⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5539 u38 38) u93 93) u102 102),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1753,(R Z6512 u101 101),Z1753,Z1753⟩,(R u121 Z2957 121),(R Z4977 u93 93)⟩,⟨⟨(R Z704 u94 94),(R (R Z5655 u38 38) u102 102),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z2185 u122 122),(R Z7249 u28 28),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3322,(R (R Z5103 u84 84) u93 93)⟩,⟨⟨Z1028,(R (R Z5744 u38 38) u102 102),Z1028,Z1028⟩,(R Z2396 u102 102),Z3719,Z5235⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5473,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u76 Z1426 76),(R Z6168 u119 119),(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2735,Z4567⟩,⟨⟨(R u76 Z575 76),(R Z5564 u93 93),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u99 Z1805 99),(R (R Z6680 u104 104) u111 111),(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R u63 (R u57 Z3030 57) 63),(R (R Z5002 u38 38) u102 102)⟩,⟨⟨(R Z783 u12 12),Z5680,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z2247,(R (R Z7451 u28 28) u52 52),Z2247,Z2247⟩,Z3384,(R Z5134 u84 84)⟩,⟨⟨Z1099,Z5768,Z1099,Z1099⟩,(R (R Z2502 u104 104) u111 111),Z3787,(R (R Z5259 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5492,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u62 Z1510 62),(R Z6256 u28 28),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u126 Z2803 126),Z4922⟩,⟨⟨(R u76 Z592 76),Z5594,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1888,Z6806,Z1888,Z1888⟩,Z3114,Z5022⟩,⟨⟨(R u65 Z854 65),Z5703,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u76 Z2281 76),(R (R Z7647 u28 28) u104 104),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3446,(R Z5163 u84 84)⟩,⟨⟨(R u7 Z1145 7),Z5799,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2547 121),Z3858,Z5280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5432 u38 38) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1235,Z5848,Z1235,Z1235⟩,Z2631,Z3884⟩,⟨⟨Z447,(R Z5525 u93 93),Z447,Z447⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z6412 u28 28),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R (R Z2925 u104 104) u119 119),Z4960⟩,⟨⟨Z663,Z5625,Z663,Z663⟩,⟨Z2131,(R Z6993 u28 28),Z2131,Z2131⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z5064 u84 84)⟩,⟨⟨Z958,(R (R Z5729 u38 38) u102 102),Z958,Z958⟩,⟨(R u62 Z2351 62),(R (R Z7764 u28 28) u52 52),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3620,(R Z5222 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5457 u38 38) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u31 Z1352 31),Z6016,(R u31 Z1352 31),(R u31 Z1352 31)⟩,Z2703,(R Z4391 u93 93)⟩,⟨⟨(R u90 Z483 90),(R Z5544 u93 93),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1760 u102 102),(R (R Z6548 u28 28) u101 101),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u121 Z2962 121),Z4982⟩,⟨⟨(R u7 Z714 7),Z5663,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z2189,(R Z7333 u28 28),Z2189,Z2189⟩,Z3335,(R (R Z5109 u84 84) u93 93)⟩,⟨⟨Z1049,(R (R Z5750 u38 38) u102 102),Z1049,Z1049⟩,(R u63 Z2411 63),Z3737,Z5239⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5478,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u90 Z1433 90),Z6188,(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R (R Z2766 u101 101) u119 119),Z4627⟩,⟨⟨(R u76 Z579 76),(R Z5575 u93 93),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1829,(R (R Z6712 u52 52) u119 119),Z1829,Z1829⟩,(R u57 Z3034 57),(R (R Z5006 u38 38) u102 102)⟩,⟨⟨(R u76 Z803 76),Z5685,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z2254,Z7518,Z2254,Z2254⟩,Z3390,(R (R (R Z5141 u38 38) u84 84) u102 102)⟩,⟨⟨Z1105,Z5775,Z1105,Z1105⟩,Z2507,Z3805,(R (R Z5263 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5499,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z6284 u111 111),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,(R u126 Z2816 126),(R (R Z4926 u38 38) u102 102)⟩,⟨⟨(R u76 Z597 76),(R (R Z5599 u38 38) u102 102),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z2047,Z6825,Z2047,Z2047⟩,(R Z3120 u122 122),Z5032⟩,⟨⟨Z877,(R (R Z5711 u38 38) u102 102),Z877,Z877⟩,⟨Z2285,(R (R Z7679 u104 104) u111 111),Z2285,Z2285⟩,Z3470,(R Z5172 u84 84)⟩,⟨⟨Z1182,Z5811,Z1182,Z1182⟩,Z2560,Z3862,Z5288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5438,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5956,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R u99 Z2642 99),(R Z4137 u84 84)⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z5530 u93 93),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z6448 u119 119),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R (R Z2929 u104 104) u119 119),(R Z4969 u93 93)⟩,⟨⟨Z678,Z5630,Z678,Z678⟩,⟨Z2157,(R (R Z7024 u101 101) u111 111),Z2157,Z2157⟩,(R u126 Z3301 126),(R Z5068 u84 84)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5734 u38 38) u102 102),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u62 Z2364 62),(R (R (R Z7768 u28 28) u52 52) u119 119),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3689,(R Z5226 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5461 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1389 u95 95),Z6060,(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R Z2714 u84 84),Z4445⟩,⟨⟨(R Z515 u12 12),(R Z5552 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u103 (R u99 Z1792 99) 103),(R (R Z6560 u28 28) u111 111),(R u103 (R u99 Z1792 99) 103),(R u103 (R u99 Z1792 99) 103)⟩,(R u62 (R u57 Z2970 57) 62),Z4986⟩,⟨⟨(R u7 Z723 7),Z5669,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 Z2217 99),(R (R Z7356 u28 28) u101 101),(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3353,(R Z5119 u84 84)⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u93 93),Z5757,(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R (R Z1073 u69 69) u87 87) u93 93)⟩,Z2459,Z3762,Z5244⟩⟩,⟨⟨⟨(R Z269 u38 38),Z5483,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u31 Z1449 31),Z6220,(R u31 Z1449 31),(R u31 Z1449 31)⟩,Z2772,Z4713⟩,⟨⟨(R u76 Z583 76),(R Z5582 u93 93),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u99 Z1847 99),Z6748,(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u121 Z3058 121),(R (R Z5010 u38 38) u102 102)⟩,⟨⟨(R u1 Z823 1),Z5690,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u76 Z2272 76),(R Z7576 u52 52),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3417,(R Z5148 u84 84)⟩,⟨⟨(R Z1124 u94 94),Z5783,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u57 Z2518 57),Z3826,Z5268⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z5511 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u31 Z1608 31),Z6304,(R u31 Z1608 31),(R u31 Z1608 31)⟩,(R u63 Z2836 63),Z4931⟩,⟨⟨Z620,(R (R Z5603 u38 38) u102 102),Z620,Z620⟩,⟨(R u57 Z2086 57),(R (R Z6843 u28 28) u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 (R u121 Z3156 121) 126),Z5038⟩,⟨⟨(R u90 Z907 90),(R (R Z5715 u38 38) u102 102),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2289,(R (R Z7695 u28 28) u52 52),Z2289,Z2289⟩,Z3505,(R Z5208 u93 93)⟩,⟨⟨Z1195,Z5820,Z1195,Z1195⟩,(R Z2586 u52 52),Z3868,Z5303⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5422 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1205,Z5835,Z1205,Z1205⟩,(R Z2607 u122 122),Z3877⟩,⟨⟨(R u1 Z398 1),(R Z5517 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z6340 u111 111),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,Z2881,(R Z4952 u93 93)⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),Z5609,(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R u121 Z2117 121),(R Z6870 u101 101),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),Z5052⟩,⟨⟨Z917,(R (R Z5721 u38 38) u102 102),Z917,Z917⟩,⟨(R Z2318 u61 61),(R (R (R Z7754 u28 28) u101 101) u104 104),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3524,Z5213⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5445,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1328 90),Z5976,(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R Z2661 u119 119),Z4231⟩,⟨⟨Z473,(R (R (R Z5536 u38 38) u93 93) u102 102),Z473,Z473⟩,⟨Z1741,(R Z6484 u111 111),Z1741,Z1741⟩,(R u121 Z2954 121),(R Z4974 u93 93)⟩,⟨⟨(R Z701 u94 94),Z5644,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z2171,(R (R Z7135 u28 28) u52 52),Z2171,Z2171⟩,(R u126 Z3306 126),(R Z5096 u84 84)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z5740 u38 38) u102 102),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u126 Z2386 126),(R (R (R Z7847 u104 104) u111 111) u119 119),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3713,(R Z5231 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5468,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u90 Z1421 90),Z6124,(R u90 Z1421 90),(R u90 Z1421 90)⟩,Z2719,(R (R Z4535 u38 38) u102 102)⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5561 u93 93),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u99 Z1799 99),(R Z6660 u101 101),(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u57 Z3021 57),Z4993⟩,⟨⟨Z774,Z5676,Z774,Z774⟩,⟨Z2243,(R Z7393 u52 52),Z2243,Z2243⟩,Z3376,(R (R (R Z5127 u38 38) u84 84) u102 102)⟩,⟨⟨Z1079,Z5764,Z1079,Z1079⟩,(R Z2477 u64 64),Z3780,Z5255⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5489,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R Z1472 u61 61),Z6244,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u62 Z2787 62),(R (R (R Z4910 u38 38) u84 84) u102 102)⟩,⟨⟨(R u76 Z589 76),Z5591,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1858,(R Z6783 u28 28),Z1858,Z1858⟩,(R (R Z3092 u52 52) u64 64),Z5016⟩,⟨⟨(R u65 Z849 65),Z5699,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u76 Z2277 76),(R (R Z7594 u28 28) u111 111),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3441,(R Z5157 u84 84)⟩,⟨⟨(R u31 (R u7 Z1137 7) 31),Z5793,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,(R u121 Z2541 121),Z3833,Z5275⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5426 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),Z5843,(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,(R Z2612 u122 122),Z3881⟩,⟨⟨(R u65 Z424 65),(R Z5522 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1658 u94 94),(R Z6400 u119 119),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R (R Z2904 u52 52) u64 64),Z4956⟩,⟨⟨Z653,Z5617,Z653,Z653⟩,⟨(R u121 Z2125 121),(R Z6972 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3201 126),(R Z5061 u84 84)⟩,⟨⟨Z940,(R (R Z5726 u38 38) u102 102),Z940,Z940⟩,⟨(R Z2346 u101 101),(R (R (R Z7761 u28 28) u52 52) u104 104),(R Z2346 u101 101),(R Z2346 u101 101)⟩,Z3613,Z5218⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5454 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5992 u28 28),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,Z2697,(R (R (R Z4377 u38 38) u93 93) u102 102)⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R (R Z5540 u38 38) u93 93) u102 102),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1754,(R Z6516 u104 104),Z1754,Z1754⟩,(R u121 Z2958 121),Z4979⟩,⟨⟨(R u7 Z707 7),(R (R Z5656 u38 38) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z2186 u122 122),(R (R Z7252 u28 28) u104 104),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3324,(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102)⟩,⟨⟨Z1032,(R (R Z5745 u38 38) u102 102),Z1032,Z1032⟩,Z2402,Z3722,(R (R Z5236 u38 38) u102 102)⟩⟩,⟨⟨⟨Z164,Z5474,Z164,Z164⟩,⟨Z1427,Z6172,Z1427,Z1427⟩,(R Z2741 u61 61),Z4599⟩,⟨⟨(R u76 Z576 76),(R Z5566 u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u103 (R u99 Z1808 99) 103),(R (R Z6688 u104 104) u119 119),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,(R u63 (R u57 Z3031 57) 63),(R (R Z5003 u38 38) u102 102)⟩,⟨⟨(R u76 Z796 76),Z5681,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z2248,(R Z7484 u52 52),Z2248,Z2248⟩,Z3385,(R (R (R Z5138 u38 38) u84 84) u102 102)⟩,⟨⟨Z1101,Z5770,Z1101,Z1101⟩,(R (R Z2504 u104 104) u111 111),Z3789,(R (R Z5260 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5495,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u62 Z1515 62),Z6264,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u126 Z2807 126),(R Z4923 u93 93)⟩,⟨⟨(R u76 Z594 76),Z5595,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1893 u38 38) u39 39),(R Z6812 u101 101),(R (R Z1893 u38 38) u39 39),(R (R Z1893 u38 38) u39 39)⟩,Z3117,Z5025⟩,⟨⟨(R u65 Z856 65),(R (R Z5708 u38 38) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2282,(R Z7648 u28 28),Z2282,Z2282⟩,Z3447,(R Z5165 u84 84)⟩,⟨⟨(R u31 (R u7 Z1146 7) 31),Z5800,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,(R u121 Z2548 121),Z3859,Z5282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5433,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1248 57),Z5850,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2634 u35 35) u52 52),Z3885⟩,⟨⟨Z458,(R Z5526 u93 93),Z458,Z458⟩,⟨(R u65 Z1694 65),(R Z6428 u101 101),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2926 u119 119),Z4961⟩,⟨⟨Z667,Z5626,Z667,Z667⟩,⟨Z2136,(R (R Z6995 u28 28) u101 101),Z2136,Z2136⟩,(R u63 (R u31 Z3229 31) 63),(R Z5065 u84 84)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z5730 u38 38) u102 102),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u62 Z2354 62),(R (R Z7765 u28 28) u119 119),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3632,(R Z5223 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5458 u38 38) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u31 Z1353 31),(R Z6020 u111 111),(R u31 Z1353 31),(R u31 Z1353 31)⟩,Z2704,(R Z4399 u93 93)⟩,⟨⟨(R u90 Z485 90),(R Z5545 u93 93),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1761 u102 102),(R (R Z6552 u28 28) u104 104),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u121 Z2963 121),Z4983⟩,⟨⟨(R u7 Z716 7),Z5665,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2196,(R Z7340 u111 111),Z2196,Z2196⟩,Z3337,(R (R Z5113 u84 84) u93 93)⟩,⟨⟨Z1056,Z5754,Z1056,Z1056⟩,(R u63 Z2413 63),Z3756,Z5241⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5479,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z6192,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,(R (R Z2769 u101 101) u119 119),Z4649⟩,⟨⟨(R u76 Z580 76),(R Z5577 u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1831,Z6716,Z1831,Z1831⟩,(R u121 Z3046 121),(R (R Z5007 u38 38) u102 102)⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5687,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z2256,(R (R Z7529 u28 28) u52 52),Z2256,Z2256⟩,Z3412,(R (R (R Z5142 u38 38) u84 84) u102 102)⟩,⟨⟨Z1108,Z5776,Z1108,Z1108⟩,(R u57 Z2509 57),Z3823,(R (R Z5264 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5503,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z6292 u119 119),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,Z2826,Z4927⟩,⟨⟨(R u76 Z598 76),(R (R Z5600 u38 38) u102 102),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R Z2052 u38 38) u39 39),(R Z6828 u119 119),(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,(R Z3121 u122 122),Z5033⟩,⟨⟨(R u90 Z895 90),(R (R Z5712 u38 38) u102 102),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u76 Z2286 76),(R Z7689 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3471,(R Z5173 u84 84)⟩,⟨⟨Z1187,Z5812,Z1187,Z1187⟩,(R Z2581 u52 52),Z3863,Z5289⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5439,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 Z1276 121),Z5960,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2643,(R (R (R Z4147 u38 38) u84 84) u102 102)⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R (R (R Z5532 u38 38) u93 93) u102 102),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1712,Z6452,Z1712,Z1712⟩,(R Z2930 u104 104),(R Z4970 u93 93)⟩,⟨⟨Z679,Z5633,Z679,Z679⟩,⟨Z2159,(R Z7032 u52 52),Z2159,Z2159⟩,(R u126 Z3302 126),(R Z5071 u84 84)⟩,⟨⟨Z971,(R (R Z5735 u38 38) u102 102),Z971,Z971⟩,⟨(R u62 Z2367 62),(R (R Z7810 u52 52) u104 104),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3696,(R Z5227 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5462 u38 38) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1390 u95 95),(R Z6080 u101 101),(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R Z2715 u84 84),Z4453⟩,⟨⟨Z519,(R Z5553 u93 93),Z519,Z519⟩,⟨(R u99 Z1793 99),(R (R Z6564 u28 28) u52 52),(R u99 Z1793 99),(R u99 Z1793 99)⟩,(R u62 (R u57 Z2971 57) 62),Z4987⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z5670,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u99 Z2223 99),(R (R Z7357 u28 28) u104 104),(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3355,(R Z5120 u84 84)⟩,⟨⟨(R (R Z1074 u69 69) u93 93),Z5758,(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,Z2461,Z3763,Z5248⟩⟩,⟨⟨⟨(R Z270 u38 38),Z5484,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u31 Z1450 31),(R Z6224 u111 111),(R u31 Z1450 31),(R u31 Z1450 31)⟩,(R u62 Z2774 62),Z4715⟩,⟨⟨(R u76 Z584 76),(R (R Z5587 u38 38) u102 102),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u99 Z1848 99),Z6749,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u121 Z3059 121),Z5012⟩,⟨⟨(R u65 Z840 65),Z5691,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2273,Z7584,Z2273,Z2273⟩,Z3422,(R Z5149 u84 84)⟩,⟨⟨(R Z1126 u94 94),Z5784,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u57 Z2521 57),Z3827,Z5270⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z5513 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u31 Z1609 31),Z6308,(R u31 Z1609 31),(R u31 Z1609 31)⟩,(R u63 Z2840 63),Z4932⟩,⟨⟨Z621,(R (R Z5604 u38 38) u102 102),Z621,Z621⟩,⟨(R u57 Z2089 57),(R Z6844 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 Z3190 62),Z5042⟩,⟨⟨(R u90 Z908 90),(R (R Z5717 u38 38) u102 102),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2295,(R (R Z7743 u28 28) u104 104),Z2295,Z2295⟩,Z3509,Z5209⟩,⟨⟨Z1197,Z5826,Z1197,Z1197⟩,Z2589,Z3873,(R Z5418 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5423 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1207,Z5839,Z1207,Z1207⟩,(R Z2608 u122 122),Z3878⟩,⟨⟨(R u65 Z415 65),(R Z5518 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z6348 u119 119),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,Z2888,Z4953⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5610,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u121 Z2119 121),(R (R Z6876 u52 52) u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3195 126),(R Z5058 u84 84)⟩,⟨⟨Z922,(R (R Z5722 u38 38) u102 102),Z922,Z922⟩,⟨(R Z2319 u61 61),(R (R (R Z7756 u28 28) u101 101) u111 111),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3528,Z5214⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5447,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5980,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,Z2693,Z4239⟩,⟨⟨(R u90 Z476 90),(R (R (R Z5537 u38 38) u93 93) u102 102),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1746,(R Z6492 u119 119),Z1746,Z1746⟩,(R u121 Z2955 121),(R Z4975 u93 93)⟩,⟨⟨(R Z702 u94 94),Z5647,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z2180,(R (R Z7160 u101 101) u111 111),Z2180,Z2180⟩,(R Z3315 u127 127),(R Z5100 u84 84)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R Z5741 u38 38) u102 102),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,(R u126 Z2390 126),Z3716,(R Z5232 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5470,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z6128,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,Z2722,(R (R Z4543 u38 38) u102 102)⟩,⟨⟨(R u76 Z573 76),(R Z5562 u93 93),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u103 (R u99 Z1802 99) 103),(R (R Z6664 u101 101) u111 111),(R u103 (R u99 Z1802 99) 103),(R u103 (R u99 Z1802 99) 103)⟩,(R u57 Z3022 57),Z4995⟩,⟨⟨(R Z779 u12 12),Z5677,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z2244,(R Z7445 u28 28),Z2244,Z2244⟩,Z3378,(R Z5128 u84 84)⟩,⟨⟨Z1089,Z5765,Z1089,Z1089⟩,(R Z2480 u64 64),Z3782,Z5256⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5490,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u62 Z1504 62),Z6248,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u62 Z2790 62),(R Z4913 u84 84)⟩,⟨⟨(R u76 Z590 76),Z5592,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1860,(R Z6788 u104 104),Z1860,Z1860⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),Z5017⟩,⟨⟨(R u65 Z851 65),Z5700,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u76 Z2278 76),(R (R Z7595 u28 28) u52 52),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3443,(R Z5158 u84 84)⟩,⟨⟨(R u7 Z1141 7),Z5796,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2542 121),Z3835,Z5278⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5427 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u87 87),Z5844,(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R (R Z1233 u72 72) u84 84) u87 87)⟩,Z2613,Z3882⟩,⟨⟨(R u65 Z430 65),(R Z5523 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1659,Z6404,Z1659,Z1659⟩,Z2917,Z4957⟩,⟨⟨Z654,Z5618,Z654,Z654⟩,⟨(R u121 Z2126 121),(R Z6976 u101 101),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3202 126),(R (R (R Z5062 u38 38) u84 84) u102 102)⟩,⟨⟨Z942,(R (R Z5727 u38 38) u102 102),Z942,Z942⟩,⟨(R (R Z2347 u101 101) u111 111),(R (R (R Z7762 u28 28) u104 104) u119 119),(R (R Z2347 u101 101) u111 111),(R (R Z2347 u101 101) u111 111)⟩,Z3615,Z5219⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5455 u38 38) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z6008 u101 101),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,Z2698,(R (R (R Z4379 u38 38) u93 93) u102 102)⟩,⟨⟨(R u76 Z481 76),(R Z5542 u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1758,(R Z6524 u111 111),Z1758,Z1758⟩,(R u121 Z2960 121),(R (R Z4980 u38 38) u102 102)⟩,⟨⟨(R u7 Z710 7),(R (R Z5658 u38 38) u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z2187 u122 122),(R Z7253 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3326,(R (R Z5107 u84 84) u93 93)⟩,⟨⟨Z1044,(R (R Z5747 u38 38) u102 102),Z1044,Z1044⟩,(R u63 Z2404 63),Z3733,Z5237⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z5476,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u76 Z1430 76),Z6176,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R Z2743 u61 61),Z4605⟩,⟨⟨(R u76 Z577 76),(R Z5573 u93 93),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z6692 u111 111),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,(R u57 Z3032 57),(R (R Z5004 u38 38) u102 102)⟩,⟨⟨(R u76 Z797 76),Z5683,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z2250,Z7497,Z2250,Z2250⟩,Z3386,(R (R (R Z5139 u38 38) u84 84) u102 102)⟩,⟨⟨Z1102,Z5771,Z1102,Z1102⟩,(R (R Z2505 u104 104) u111 111),Z3801,(R (R Z5261 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5496,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u62 Z1516 62),(R Z6272 u101 101),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u126 Z2809 126),Z4924⟩,⟨⟨(R u76 Z595 76),Z5596,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1894 u38 38) u39 39),Z6814,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,(R Z3118 u122 122),Z5030⟩,⟨⟨Z859,(R (R Z5709 u38 38) u102 102),Z859,Z859⟩,⟨(R u76 Z2283 76),(R (R Z7649 u28 28) u111 111),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3452,(R Z5169 u84 84)⟩,⟨⟨(R u7 Z1148 7),Z5803,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2550 121),Z3860,Z5283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5435,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5860,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R Z2635 u52 52),Z4099⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z5528 u93 93),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u65 Z1695 65),(R Z6440 u111 111),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2927 u104 104) u119 119),(R Z4966 u93 93)⟩,⟨⟨Z675,Z5627,Z675,Z675⟩,⟨Z2141,(R (R Z6996 u28 28) u104 104),Z2141,Z2141⟩,(R u63 (R u31 Z3231 31) 63),(R Z5066 u84 84)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z5732 u38 38) u102 102),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u62 Z2358 62),(R (R (R Z7766 u28 28) u52 52) u111 111),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3661,(R (R (R Z5224 u38 38) u93 93) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5459 u38 38) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u31 Z1358 31),(R Z6028 u119 119),(R u31 Z1358 31),(R u31 Z1358 31)⟩,Z2706,(R Z4405 u93 93)⟩,⟨⟨(R u90 Z486 90),(R Z5546 u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1762,(R Z6553 u28 28),Z1762,Z1762⟩,(R (R u121 Z2964 121) u122 122),Z4984⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z5666,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R Z2210 u35 35),(R Z7341 u52 52),(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3351,(R Z5115 u84 84)⟩,⟨⟨(R (R (R Z1070 u69 69) u87 87) u93 93),Z5755,(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,Z2454,Z3759,Z5242⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5481,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u76 Z1439 76),(R Z6196 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R Z2770 u101 101),Z4651⟩,⟨⟨(R u76 Z581 76),(R Z5578 u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1833,Z6718,Z1833,Z1833⟩,(R u121 Z3047 121),(R (R Z5008 u38 38) u102 102)⟩,⟨⟨Z811,Z5688,Z811,Z811⟩,⟨Z2259,(R Z7553 u101 101),Z2259,Z2259⟩,Z3413,(R (R (R Z5144 u38 38) u84 84) u102 102)⟩,⟨⟨Z1114,Z5777,Z1114,Z1114⟩,(R u57 Z2512 57),Z3824,(R (R Z5265 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5504,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z6296,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,(R u63 Z2827 63),Z4928⟩,⟨⟨Z599,(R (R Z5601 u38 38) u102 102),Z599,Z599⟩,⟨(R (R Z2053 u38 38) u39 39),(R Z6829 u28 28),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,(R Z3123 u122 122),Z5034⟩,⟨⟨Z897,(R (R Z5713 u38 38) u102 102),Z897,Z897⟩,⟨(R u76 Z2287 76),(R (R Z7692 u28 28) u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3500,(R Z5176 u84 84)⟩,⟨⟨Z1189,Z5814,Z1189,Z1189⟩,(R Z2582 u52 52),Z3864,Z5296⟩⟩⟩,⟨⟨⟨⟨Z35,Z5441,Z35,Z35⟩,⟨(R u121 Z1277 121),Z5964,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u99 Z2647 99),(R Z4167 u84 84)⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R (R (R Z5533 u38 38) u93 93) u102 102),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1726,(R Z6456 u28 28),Z1726,Z1726⟩,(R u57 Z2939 57),(R Z4971 u93 93)⟩,⟨⟨Z680,Z5636,Z680,Z680⟩,⟨Z2161,(R Z7097 u28 28),Z2161,Z2161⟩,(R u126 Z3303 126),(R (R Z5088 u84 84) u93 93)⟩,⟨⟨Z973,(R (R Z5736 u38 38) u102 102),Z973,Z973⟩,⟨(R u126 Z2377 126),(R Z7813 u52 52),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3707,(R Z5228 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5464,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1391,(R Z6092 u111 111),Z1391,Z1391⟩,(R Z2716 u84 84),Z4497⟩,⟨⟨(R u76 Z522 76),(R Z5556 u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u99 Z1794 99),(R (R Z6565 u28 28) u119 119),(R u99 Z1794 99),(R u99 Z1794 99)⟩,Z3018,Z4988⟩,⟨⟨Z758,Z5672,Z758,Z758⟩,⟨(R u99 Z2224 99),(R (R Z7359 u28 28) u111 111),(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3372,(R Z5121 u84 84)⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u93 93),Z5759,(R (R (R Z1075 u69 69) u87 87) u93 93),(R (R (R Z1075 u69 69) u87 87) u93 93)⟩,Z2463,Z3775,Z5249⟩⟩,⟨⟨⟨Z290,Z5485,Z290,Z290⟩,⟨(R u31 Z1458 31),(R Z6232 u119 119),(R u31 Z1458 31),(R u31 Z1458 31)⟩,(R u62 Z2777 62),(R Z4904 u84 84)⟩,⟨⟨(R u76 Z585 76),Z5588,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u99 Z1852 99),Z6764,(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R u121 Z3060 121),Z5013⟩,⟨⟨(R u65 Z843 65),Z5693,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2274,(R Z7589 u28 28),Z2274,Z2274⟩,Z3424,(R Z5150 u84 84)⟩,⟨⟨(R Z1127 u94 94),Z5786,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u57 Z2522 57),Z3828,Z5271⟩⟩,⟨⟨⟨Z387,(R Z5514 u93 93),Z387,Z387⟩,⟨(R u31 Z1614 31),(R Z6328 u101 101),(R u31 Z1614 31),(R u31 Z1614 31)⟩,(R u63 Z2843 63),Z4933⟩,⟨⟨Z625,(R (R Z5605 u38 38) u102 102),Z625,Z625⟩,⟨(R u57 Z2095 57),(R (R Z6846 u28 28) u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u62 Z3191 62),Z5043⟩,⟨⟨Z909,(R (R Z5718 u38 38) u102 102),Z909,Z909⟩,⟨Z2304,(R Z7744 u28 28),Z2304,Z2304⟩,Z3512,Z5210⟩,⟨⟨Z1200,Z5829,Z1200,Z1200⟩,Z2590,Z3874,(R Z5419 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5424 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1223,Z5840,Z1223,Z1223⟩,(R Z2610 u122 122),Z3879⟩,⟨⟨(R u65 Z418 65),(R Z5519 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1655 u94 94) u95 95),Z6356,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,(R (R Z2899 u52 52) u64 64),Z4954⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),Z5611,(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R u121 Z2121 121),(R Z6879 u52 52),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3197 126),(R (R Z5059 u84 84) u93 93)⟩,⟨⟨Z926,(R (R Z5723 u38 38) u102 102),Z926,Z926⟩,⟨(R Z2321 u61 61),(R (R (R Z7757 u28 28) u52 52) u101 101),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3545,Z5215⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5450,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5984,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,Z2694,(R (R Z4327 u38 38) u102 102)⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R (R Z5538 u38 38) u93 93) u102 102),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1752,(R Z6496 u28 28),Z1752,Z1752⟩,(R u121 Z2956 121),(R Z4976 u93 93)⟩,⟨⟨(R Z703 u94 94),(R (R Z5654 u38 38) u102 102),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z2183 u122 122),(R Z7217 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3317,(R (R Z5102 u84 84) u93 93)⟩,⟨⟨Z1023,(R (R Z5743 u38 38) u102 102),Z1023,Z1023⟩,(R u126 Z2393 126),Z3718,(R Z5233 u93 93)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5471,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u90 Z1424 90),(R Z6148 u101 101),(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2731,(R (R Z4547 u38 38) u102 102)⟩,⟨⟨(R u76 Z574 76),(R Z5563 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u103 (R u99 Z1803 99) 103),(R (R Z6672 u101 101) u119 119),(R u103 (R u99 Z1803 99) 103),(R u103 (R u99 Z1803 99) 103)⟩,(R u63 (R u57 Z3029 57) 63),Z4998⟩,⟨⟨(R Z780 u12 12),Z5678,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z2245,(R (R Z7448 u28 28) u104 104),Z2245,Z2245⟩,Z3382,(R Z5129 u84 84)⟩,⟨⟨Z1098,Z5766,Z1098,Z1098⟩,(R (R Z2501 u104 104) u111 111),Z3784,(R (R Z5258 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),Z5491,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u62 Z1509 62),Z6252,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u126 Z2800 126),(R Z4914 u84 84)⟩,⟨⟨(R u76 Z591 76),Z5593,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1864,Z6802,Z1864,Z1864⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),Z5021⟩,⟨⟨(R u65 Z853 65),Z5702,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2279,(R (R Z7596 u28 28) u119 119),Z2279,Z2279⟩,Z3445,(R Z5159 u84 84)⟩,⟨⟨(R u31 (R u7 Z1143 7) 31),Z5798,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,(R u121 Z2544 121),Z3854,Z5279⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5428 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1234 u72 72) u84 84),Z5847,(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,Z2626,Z3883⟩,⟨⟨Z440,(R Z5524 u93 93),Z440,Z440⟩,⟨(R u1 Z1666 1),Z6408,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2922,Z4958⟩,⟨⟨Z657,Z5619,Z657,Z657⟩,⟨(R u121 Z2128 121),(R Z6979 u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3207 126),(R Z5063 u84 84)⟩,⟨⟨Z943,(R (R Z5728 u38 38) u102 102),Z943,Z943⟩,⟨Z2348,(R (R Z7763 u28 28) u111 111),Z2348,Z2348⟩,Z3619,Z5220⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5456 u38 38) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1341,(R Z6012 u104 104),Z1341,Z1341⟩,Z2700,(R Z4389 u93 93)⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z5543 u93 93),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R Z1759 u102 102),(R Z6532 u119 119),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u121 Z2961 121),Z4981⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R (R Z5661 u38 38) u102 102),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R Z2188 u122 122),(R (R Z7255 u28 28) u52 52),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3328,(R (R Z5108 u84 84) u93 93)⟩,⟨⟨Z1046,(R (R Z5748 u38 38) u102 102),Z1046,Z1046⟩,(R u63 Z2407 63),Z3735,Z5238⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5477,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z6184,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,(R Z2745 u61 61),Z4607⟩,⟨⟨(R u76 Z578 76),(R Z5574 u93 93),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1818,(R (R Z6708 u111 111) u119 119),Z1818,Z1818⟩,(R u57 Z3033 57),(R (R Z5005 u38 38) u102 102)⟩,⟨⟨Z800,Z5684,Z800,Z800⟩,⟨Z2253,Z7508,Z2253,Z2253⟩,Z3388,(R (R (R Z5140 u38 38) u84 84) u102 102)⟩,⟨⟨Z1103,Z5772,Z1103,Z1103⟩,(R Z2506 u104 104),Z3803,(R (R Z5262 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5497,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u62 Z1520 62),(R Z6276 u104 104),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u126 Z2813 126),Z4925⟩,⟨⟨(R u76 Z596 76),(R (R Z5598 u38 38) u102 102),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1897 u39 39),(R Z6817 u119 119),(R Z1897 u39 39),(R Z1897 u39 39)⟩,(R Z3119 u122 122),Z5031⟩,⟨⟨Z864,(R (R Z5710 u38 38) u102 102),Z864,Z864⟩,⟨(R u76 Z2284 76),(R (R Z7650 u28 28) u52 52),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3469,(R Z5170 u84 84)⟩,⟨⟨(R u31 (R u7 Z1149 7) 31),Z5805,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,(R u121 Z2551 121),Z3861,Z5287⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5437,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5942 u111 111),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R (R Z2637 u35 35) u52 52),(R (R Z4135 u84 84) u93 93)⟩,⟨⟨(R Z462 u12 12),(R Z5529 u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z6444 u52 52),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R (R Z2928 u104 104) u119 119),(R (R (R Z4968 u38 38) u93 93) u102 102)⟩,⟨⟨Z677,Z5629,Z677,Z677⟩,⟨Z2151,(R (R Z6999 u28 28) u52 52),Z2151,Z2151⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5067 u84 84)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5733 u38 38) u102 102),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u62 Z2360 62),(R (R (R Z7767 u28 28) u111 111) u119 119),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3663,(R Z5225 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5460 u38 38) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1388 u95 95),Z6040,(R Z1388 u95 95),(R Z1388 u95 95)⟩,Z2709,(R (R Z4427 u38 38) u102 102)⟩,⟨⟨(R Z514 u12 12),(R Z5548 u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1764 u102 102),(R Z6556 u28 28),(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u62 (R u57 Z2966 57) 62),Z4985⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z5668,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z2212,(R Z7354 u28 28),Z2212,Z2212⟩,Z3352,(R (R (R Z5116 u38 38) u84 84) u102 102)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5756,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,Z2456,Z3760,Z5243⟩⟩,⟨⟨⟨Z268,Z5482,Z268,Z268⟩,⟨(R u31 Z1448 31),(R Z6212 u101 101),(R u31 Z1448 31),(R u31 Z1448 31)⟩,(R (R Z2771 u101 101) u119 119),Z4679⟩,⟨⟨(R u76 Z582 76),(R Z5581 u93 93),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1836,(R Z6721 u28 28),Z1836,Z1836⟩,(R u121 Z3048 121),(R (R Z5009 u38 38) u102 102)⟩,⟨⟨(R u1 Z817 1),Z5689,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2269,(R Z7563 u119 119),Z2269,Z2269⟩,Z3415,(R (R (R Z5145 u38 38) u84 84) u102 102)⟩,⟨⟨Z1115,Z5780,Z1115,Z1115⟩,(R u57 Z2516 57),Z3825,(R (R Z5266 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R (R Z5510 u38 38) u93 93) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1606,Z6300,Z1606,Z1606⟩,(R u63 Z2830 63),Z4929⟩,⟨⟨Z609,(R (R Z5602 u38 38) u102 102),Z609,Z609⟩,⟨(R (R Z2054 u38 38) u39 39),Z6835,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,(R u126 (R u121 Z3155 121) 126),Z5036⟩,⟨⟨(R u90 Z899 90),(R (R Z5714 u38 38) u102 102),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u76 Z2288 76),(R (R Z7694 u28 28) u111 111),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3501,(R Z5180 u84 84)⟩,⟨⟨Z1193,Z5817,Z1193,Z1193⟩,(R Z2584 u52 52),Z3866,Z5300⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5443 u38 38) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z1316 90),Z5968,(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R u99 Z2649 99),Z4195⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5534 u38 38) u93 93) u102 102),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1735 u38 38),(R Z6472 u101 101),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u57 Z2945 57),(R Z4972 u93 93)⟩,⟨⟨Z683,Z5640,Z683,Z683⟩,⟨Z2162,(R Z7115 u111 111),Z2162,Z2162⟩,(R u126 Z3304 126),(R Z5089 u84 84)⟩,⟨⟨Z976,(R (R Z5738 u38 38) u102 102),Z976,Z976⟩,⟨(R u126 Z2380 126),(R (R (R Z7834 u101 101) u104 104) u111 111),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3708,(R Z5229 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5465,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1392 u95 95),(R Z6100 u119 119),(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R Z2717 u84 84),Z4499⟩,⟨⟨(R u76 Z529 76),(R Z5559 u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u103 (R u99 Z1796 99) 103),(R (R Z6568 u28 28) u119 119),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,(R u63 (R u57 Z3019 57) 63),(R (R Z4991 u38 38) u102 102)⟩,⟨⟨Z762,Z5673,Z762,Z762⟩,⟨(R Z2238 u111 111),(R (R Z7360 u28 28) u52 52),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3373,(R Z5122 u84 84)⟩,⟨⟨Z1076,Z5762,Z1076,Z1076⟩,Z2472,Z3776,Z5251⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5486,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u31 Z1459 31),Z6236,(R u31 Z1459 31),(R u31 Z1459 31)⟩,(R u62 Z2781 62),(R (R Z4907 u84 84) u93 93)⟩,⟨⟨(R u76 Z586 76),Z5589,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u99 Z1853 99),Z6766,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R Z3069 u127 127),Z5014⟩,⟨⟨(R u65 Z845 65),Z5694,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u76 Z2275 76),(R (R Z7592 u28 28) u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3425,(R Z5151 u84 84)⟩,⟨⟨(R Z1128 u94 94),Z5790,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u121 Z2535 121),Z3829,Z5272⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5515 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z6332 u104 104),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R Z2848 u39 39),Z4934⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R (R Z5606 u38 38) u102 102),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R u121 Z2112 121),(R (R Z6847 u28 28) u119 119),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u62 Z3192 62),Z5044⟩,⟨⟨(R u90 Z910 90),(R (R Z5719 u38 38) u102 102),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2310,(R (R Z7746 u28 28) u52 52),Z2310,Z2310⟩,Z3519,(R (R Z5211 u38 38) u102 102)⟩,⟨⟨Z1201,Z5832,Z1201,Z1201⟩,Z2596,Z3875,(R (R (R Z5420 u38 38) u93 93) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19026 ok19026)
