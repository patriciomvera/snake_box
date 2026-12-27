import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s23150 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8855256894083166552088) (lf 155653) (lf 155653)) (node (lf 1368229) (lf 1053941275965554740) (lf 1368229) (lf 1368229)) (node (lf 7449731147) (lf 9150621008329054142554) (lf 7449731147) (lf 7449731147)) (lf 3490077)) (node (node (lf 1400971) (lf 8264952078723155656732) (lf 1400971) (lf 1400971)) (node (lf 132503030849709) (lf 9372062982216054931510) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232909840411) (lf 7010501413119470108680) (lf 52232909840411) (lf 52232909840411)) (lf 3342681)) (node (node (lf 14295670941) (lf 6863008545114027376684) (lf 14295670941) (lf 14295670941)) (node (lf 12819325099) (lf 1053947873035321408) (lf 12819325099) (lf 12819325099)) (node (lf 2040009) (lf 828750302432985110) (lf 2040009) (lf 2040009)) (lf 1080947480969019403)) (node (node (lf 10805829787) (lf 9150638997438796218412) (lf 10805829787) (lf 10805829787)) (node (lf 55531042054213) (lf 8634112166567665778764) (lf 55531042054213) (lf 55531042054213)) (node (lf 2023543) (lf 891813892698193962) (lf 2023543) (lf 2023543)) (lf 1080973870792310856))) (node (node (node (lf 1597575) (lf 8043681219631762702360) (lf 1597575) (lf 1597575)) (node (lf 129204361732267) (lf 7822284278442500816950) (lf 129204361732267) (lf 129204361732267)) (node (lf 16174932173) (lf 1144046255204073572) (lf 16174932173) (lf 16174932173)) (lf 3244331)) (node (node (lf 81605370723245044590002182) (lf 9150449837458353291292) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824099) (lf 8265096210403906191418) (lf 12550824099) (lf 12550824099)) (node (lf 140202833862863) (lf 7231916385199915925512) (lf 140202833862863) (lf 140202833862863)) (lf 3408231)) (node (node (lf 819742003801809030) (lf 9150422824656682041388) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1417373) (lf 954873078876897352) (lf 1417373) (lf 1417373)) (node (lf 62129856929895) (lf 7010483408616565243930) (lf 62129856929895) (lf 62129856929895)) (lf 1035922481624170540)) (node (node (lf 53330676293649) (lf 9371783757939645825076) (lf 53330676293649) (lf 53330676293649)) (node (lf 12027736546106338197510) (lf 1053958868151599188) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712130745) (lf 891820490707484740) (lf 16712130745) (lf 16712130745)) (lf 15436177510))) (node (node (node (lf 1122437) (lf 136349643374616) (lf 1122437) (lf 1122437)) (node (lf 1351106279510458380) (lf 8486421108292781178934) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1080987069697327248) (lf 6272523563778688778248) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 3359035)) (node (node (lf 1187857) (lf 119857237147676) (lf 1187857) (lf 1187857)) (node (lf 105015642841239) (lf 9150639005135377612858) (lf 105015642841239) (lf 105015642841239)) (node (lf 6913040483) (lf 6051207673089068548108) (lf 6913040483) (lf 6913040483)) (lf 3252619)) (node (node (lf 85232590831888008332066826) (lf 112161729380396) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7084410014100092207262) (lf 9150566955237920948296) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 140203773452463) (lf 891813892027105312) (lf 140203773452463) (lf 140203773452463)) (lf 1144013269854748683)) (node (node (lf 2617548835) (lf 9150485879449511854132) (lf 2617548835) (lf 2617548835)) (node (lf 13490495625) (lf 126458467762266) (lf 13490495625) (lf 13490495625)) (lf 1148553160883421374) (lf 139646433263627))) (node (node (node (lf 1630343) (lf 9150666008041444212760) (lf 1630343) (lf 1630343)) (node (lf 7449468967) (lf 136351656640566) (lf 7449468967) (lf 7449468967)) (node (lf 14295916741) (lf 8191029983444245594120) (lf 14295916741) (lf 14295916741)) (lf 3211591)) (node (node (lf 1237139) (lf 8634112140179386712092) (lf 1237139) (lf 1237139)) (node (lf 16711622839) (lf 9150539929242110165056) (lf 16711622839) (lf 16711622839)) (node (lf 16040911075) (lf 7305676342096147333132) (lf 16040911075) (lf 16040911075)) (lf 3359103)) (node (node (lf 88521223397517) (lf 128654404042796) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953460897) (lf 116561923440716) (lf 12953460897) (lf 12953460897)) (node (lf 974899) (lf 7305793448880598712356) (lf 974899) (lf 974899)) (lf 12885426187)) (node (node (lf 10773132750418740527108) (lf 119858847760436) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8634058124478226456714) (lf 128658296356966) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3195149) (lf 8264916047727113371672)))) (node (node (node (node (lf 548875) (lf 102264782405656) (lf 548875) (lf 548875)) (node (lf 1450149) (lf 9150620987438333214772) (lf 1450149) (lf 1450149)) (node (lf 1695947) (lf 1053965465221365856) (lf 1695947) (lf 1695947)) (lf 3244321)) (node (node (lf 42334217805837) (lf 9150395794262824747036) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686353) (lf 864793389747929146) (lf 16174686353) (lf 16174686353)) (node (lf 122610245066955) (lf 6272640657369000624136) (lf 122610245066955) (lf 122610245066955)) (lf 3318163)) (node (node (lf 954862087519273106) (lf 100067101294636) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 105015911276715) (lf 9150620994035402981440) (lf 105015911276715) (lf 105015911276715)) (node (lf 1630363545429098538) (lf 6272631657866327261206) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 10469212171)) (node (node (lf 10671579287) (lf 6863008549512073887796) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289283) (lf 9372026965513663807564) (lf 117111747289283) (lf 117111747289283)) (node (lf 8523800679) (lf 855785096081817648) (lf 8523800679) (lf 8523800679)) (lf 1080976070084001868))) (node (node (node (lf 1335443) (lf 9150485864056349065240) (lf 1335443) (lf 1335443)) (node (lf 129205167055019) (lf 9150449851752004452406) (lf 129205167055019) (lf 129205167055019)) (node (lf 15101173961) (lf 9372063008604333998182) (lf 15101173961) (lf 15101173961)) (lf 3522861)) (node (node (lf 1433745) (lf 900805694092541980) (lf 1433745) (lf 1433745)) (node (lf 1387172460461703204) (lf 119859250413626) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1144037465621479630) (lf 882806691161735176) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3441003)) (node (node (lf 2214797335) (lf 864785693166534700) (lf 2214797335) (lf 2214797335)) (node (lf 69823350956091) (lf 9150539933640156676168) (lf 69823350956091) (lf 69823350956091)) (node (lf 110620845065368920025317422) (lf 7305703371390492999706) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1116987274648551468)) (node (node (lf 87046201075363972919787536) (lf 8265006135112823734324) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1035941177416278150) (lf 8634112170965712289876) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 69826438225983) (lf 999907981276201030) (lf 69826438225983) (lf 69826438225983)) (lf 16644104312))) (node (node (node (lf 13221601413) (lf 9150566928849641881624) (lf 13221601413) (lf 13221601413)) (node (lf 11879686309) (lf 954863183272247350) (lf 11879686309) (lf 11879686309)) (node (lf 6107603027) (lf 7231754255613330292744) (lf 6107603027) (lf 6107603027)) (lf 3522875)) (node (node (lf 2214731785) (lf 128653330300956) (lf 2214731785) (lf 2214731785)) (node (lf 135802505322647) (lf 7822320312737077985344) (lf 135802505322647) (lf 135802505322647)) (node (lf 15504007363) (lf 6272586616372495335436) (lf 15504007363) (lf 15504007363)) (lf 3449251)) (node (node (lf 6862900449933387776138) (lf 116559775957036) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9371810785588483047582) (lf 1053952271081832520) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9372026984762365821102) (lf 8191210140623480274976) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 1080963973643681803)) (node (node (lf 11476967587) (lf 8486421107193269551156) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 139652607492186) (lf 58829979623499) (lf 58829979623499)) (lf 3318163) (lf 1144040758518464614))) (node (node (node (lf 9740205138888510980100) (lf 7527046286976412385308) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745452199) (lf 8486484158687564480566) (lf 11745452199) (lf 11745452199)) (node (lf 6510256153) (lf 7231817306008113594376) (lf 6510256153) (lf 6510256153)) (lf 3342663)) (node (node (lf 10403111059) (lf 9372026939125384740892) (lf 10403111059) (lf 10403111059)) (node (lf 16711622837) (lf 12885721152) (lf 16711622837) (lf 16711622837)) (node (lf 16040911015) (lf 855785093665898508) (lf 16040911015) (lf 16040911015)) (lf 3473791)) (node (node (lf 1319069) (lf 8265123224305089069100) (lf 1319069) (lf 1319069)) (node (lf 13356277955) (lf 8855392030659290234956) (lf 13356277955) (lf 13356277955)) (node (lf 13651122103079349665842) (lf 855785095410728998) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1053947875249963072)) (node (node (lf 12148056197) (lf 128654940913716) (lf 12148056197) (lf 12148056197)) (node (lf 42336231399437) (lf 131957099724906) (lf 42336231399437) (lf 42336231399437)) (lf 3244303) (lf 9150359763266782461976)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105563317338136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450121) (lf 9372062981116543303732) (lf 1450121) (lf 1450121)) (node (lf 13893198023) (lf 1053968763756265572) (lf 13893198023) (lf 13893198023)) (lf 3162407)) (node (node (lf 112711552835717) (lf 8043600157037493141532) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959857203) (lf 8265042167208377647162) (lf 3959857203) (lf 3959857203)) (node (lf 122060489244826) (lf 7231871349203642138632) (lf 122060489244826) (lf 122060489244826)) (lf 3539297)) (node (node (lf 84022336846697872777953286) (lf 8633895976193365557292) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1532085) (lf 112163608428616) (lf 1532085) (lf 1532085)) (node (lf 131407411765419) (lf 6494019608349008805910) (lf 131407411765419) (lf 131407411765419)) (lf 810742494416699403)) (node (node (lf 14966579351) (lf 100067638165556) (lf 14966579351) (lf 14966579351)) (node (lf 7822338331541218279556) (lf 14227898452) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16712130791) (lf 7231979457584931782704) (lf 16712130791) (lf 16712130791)) (lf 1117009265149542484))) (node (node (node (lf 1089541) (lf 8265096191712208519192) (lf 1089541) (lf 1089541)) (node (lf 8633913990596238000266) (lf 8265042165009354391606) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16174915729) (lf 9372063014101892137072) (lf 16174915729) (lf 16174915729)) (lf 3260721)) (node (node (lf 1695883) (lf 7822338307344378200092) (lf 1695883) (lf 1695883)) (node (lf 1482931) (lf 131953878499386) (lf 1482931) (lf 1482931)) (node (lf 1144037465621381278) (lf 1071957875511640072) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3375473)) (node (node (lf 10268893321) (lf 8043681230626878980140) (lf 10268893321) (lf 10268893321)) (node (lf 140200686117039) (lf 126457259802696) (lf 140200686117039) (lf 140200686117039)) (node (lf 140203907735783) (lf 8191210137324945391642) (lf 140203907735783) (lf 140203907735783)) (lf 819754091852234763)) (node (node (lf 123705863938193) (lf 7822320306140008218676) (lf 123705863938193) (lf 123705863938193)) (node (lf 40136939708425) (lf 8855491114249139077204) (lf 40136939708425) (lf 40136939708425)) (node (lf 1720444884026638398) (lf 8781532989073698357310) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 17046790270))) (node (node (node (lf 1105927) (lf 1035911484024848408) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 9150539923744552026166) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 5903633718300100444168) (lf 14295916739) (lf 14295916739)) (lf 3440961)) (node (node (lf 10805715085) (lf 8486484144393913319452) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925142) (lf 900825485301841984) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1053968771877191842) (lf 7010483400919983849484) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3219847)) (node (node (lf 8043618172539877081226) (lf 8634031084182186917932) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926223028256) (lf 8855473093253559795784) (lf 175926223028256) (lf 175926223028256)) (node (lf 202317723713584) (lf 7010528450110397169700) (lf 202317723713584) (lf 202317723713584)) (lf 12483354682)) (node (node (lf 12013854883) (lf 116560312827956) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 131956428636256) (lf 120410282221763) (lf 120410282221763)) (lf 3383707) (lf 7822122132363240767512))) (node (node (node (lf 13490135177) (lf 8486276978811053899804) (lf 13490135177) (lf 13490135177)) (node (lf 16040583343) (lf 8634085132875273601078) (lf 16040583343) (lf 16040583343)) (node (lf 8120967241) (lf 6493974564656153624584) (lf 8120967241) (lf 8120967241)) (lf 3457357)) (node (node (lf 12147957907) (lf 98967589650476) (lf 12147957907) (lf 12147957907)) (node (lf 16711622809) (lf 8265123235300205346880) (lf 16711622809) (lf 16711622809)) (node (lf 16175128777) (lf 7305766414088694906892) (lf 16175128777) (lf 16175128777)) (lf 1105931)) (node (node (lf 2214846491) (lf 9150566939844758159404) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 136353133035596) (lf 13624729795) (lf 13624729795)) (node (lf 1859795) (lf 999900283486847014) (lf 1859795) (lf 1859795)) (lf 954873077803057163)) (node (node (lf 10847144907794593103878) (lf 981883681524891700) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 182524098150412) (lf 139654083887216) (lf 182524098150412) (lf 182524098150412)) (lf 3227927) (lf 8264952076524132401176)))) (node (node (node (node (lf 1335429) (lf 8486367048604578218008) (lf 1335429) (lf 1335429)) (node (lf 58827831877675) (lf 8043618185729653817398) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714439) (lf 1080992560946430052) (lf 16040714439) (lf 16040714439)) (lf 3309863)) (node (node (lf 7527046280383705464964) (lf 7379562406379015110684) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 9371846811632964010042) (lf 12148170899) (lf 12148170899)) (node (lf 69825498701915) (lf 7231889363602151653384) (lf 69825498701915) (lf 69825498701915)) (lf 3457381)) (node (node (lf 100615582834835) (lf 102266124582956) (lf 100615582834835) (lf 100615582834835)) (node (lf 1581229) (lf 8855355999663247949896) (lf 1581229) (lf 1581229)) (node (lf 130857655943338) (lf 891813891356016662) (lf 130857655943338) (lf 130857655943338)) (lf 900814492534374444)) (node (node (lf 35736342732825) (lf 7084387492795500675124) (lf 35736342732825) (lf 35736342732825)) (node (lf 1630279) (lf 136353669906516) (lf 1630279) (lf 1630279)) (node (lf 16577781943) (lf 891817192172601406) (lf 16577781943) (lf 16577781943)) (lf 15033524320))) (node (node (node (lf 2483134469) (lf 10201366552) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 9150485880549023481910) (lf 26941055131661) (lf 26941055131661)) (node (lf 16175079569) (lf 1071978764957499486) (lf 16175079569) (lf 16175079569)) (lf 3424565)) (node (node (lf 1433759) (lf 954848889621086236) (lf 1433759) (lf 1433759)) (node (lf 34638307581975) (lf 1116994970223149114) (lf 34638307581975) (lf 34638307581975)) (node (lf 193520556818464) (lf 7305793433487435923464) (lf 193520556818464) (lf 193520556818464)) (lf 3482023)) (node (node (lf 12416393353) (lf 8855337969871575646252) (lf 12416393353) (lf 12416393353)) (node (lf 140200551866543) (lf 139651399532616) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407411994799) (lf 7010528447911373914144) (lf 131407411994799) (lf 131407411994799)) (lf 1080962874132037643)) (node (node (lf 8265006124671624773784) (lf 900818888232075316) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 13490512069) (lf 9372026969911710318676) (lf 13490512069) (lf 13490512069)) (node (lf 140204243271902) (lf 8191264204709729747014) (lf 140204243271902) (lf 140204243271902)) (lf 128651921014884))) (node (node (node (lf 581639) (lf 8634112137980363456536) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 12214632502) (lf 7449485359) (lf 7449485359)) (node (lf 981901281160872082) (lf 828744803935240200) (lf 981901281160872082) (lf 981901281160872082)) (lf 3178821)) (node (node (lf 11879587985) (lf 9150593952646429409308) (lf 11879587985) (lf 11879587985)) (node (lf 12416639157) (lf 7822338327135587500096) (lf 12416639157) (lf 12416639157)) (node (lf 1603345245796859940) (lf 6272640659568023879692) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3441021)) (node (node (lf 156132798865434) (lf 119858310889516) (lf 156132798865434) (lf 156132798865434)) (node (lf 106115691389089) (lf 9150639012831959007304) (lf 106115691389089) (lf 106115691389089)) (node (lf 16175194289) (lf 855785095276511268) (lf 16175194289) (lf 16175194289)) (lf 1116994971498381370)) (node (node (lf 8338730055520019054755) (lf 8634031088580233429044) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129207314800843) (lf 15704342628) (lf 129207314800843) (lf 129207314800843)) (lf 3260681) (lf 7379472332187444281368))) (node (node (node (lf 352267) (lf 7379508363183486566428) (lf 352267) (lf 352267)) (node (lf 62125695672337) (lf 1144014369366769718) (lf 62125695672337) (lf 62125695672337)) (node (lf 1549291054011318296) (lf 7305631303900850290696) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 3473749)) (node (node (lf 12147957893) (lf 8633886968994110799916) (lf 12147957893) (lf 12147957893)) (node (lf 1414164371814629418) (lf 9150566950839874437184) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1892553) (lf 7305604289999667413014) (lf 1892553) (lf 1892553)) (lf 10201653272)) (node (node (lf 2080595991) (lf 1116987273641754668) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 1035940071327170636) (lf 15235375299) (lf 15235375299)) (node (lf 991349) (lf 7305793449980110340134) (lf 991349) (lf 991349)) (lf 13422911560)) (node (node (lf 12282355879) (lf 1008905279289163828) (lf 12282355879) (lf 12282355879)) (node (lf 112713499443340) (lf 8855446081551400173658) (lf 112713499443340) (lf 112713499443340)) (lf 3195163) (lf 100065759117336))))) (node (node (node (node (node (lf 286725) (lf 9150404799263056248856) (lf 286725) (lf 286725)) (node (lf 1450151) (lf 1116991671688265780) (lf 1450151) (lf 1450151)) (node (lf 6375989319) (lf 9150639022727563657306) (lf 6375989319) (lf 6375989319)) (lf 3522845)) (node (node (lf 1663115) (lf 810733701544968220) (lf 1663115) (lf 1663115)) (node (lf 16174686383) (lf 7379562422871689527354) (lf 16174686383) (lf 16174686383)) (node (lf 1558297154224275530) (lf 7231862342004387381256) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3359067)) (node (node (lf 14295670917) (lf 7379517379178834346028) (lf 14295670917) (lf 14295670917)) (node (lf 12819325083) (lf 1116998268758032448) (lf 12819325083) (lf 12819325083)) (node (lf 136355549855944) (lf 7010483406417541988374) (lf 136355549855944) (lf 136355549855944)) (lf 1116976279800709144)) (node (node (lf 10805829783) (lf 9150666019036560490540) (lf 10805829783) (lf 10805829783)) (node (lf 55531042086981) (lf 9150621000632472748108) (lf 55531042086981) (lf 55531042086981)) (node (lf 8523817079) (lf 7231979454286396899370) (lf 8523817079) (lf 8523817079)) (lf 1117002667811340360))) (node (node (node (lf 1204363) (lf 900803495069286424) (lf 1204363) (lf 1204363)) (node (lf 129204227498147) (lf 105565330604086) (lf 129204227498147) (lf 129204227498147)) (node (lf 15101190345) (lf 1144050653250650212) (lf 15101190345) (lf 15101190345)) (lf 3391789)) (node (node (lf 1187979) (lf 7822320292945868685340) (lf 1187979) (lf 1187979)) (node (lf 12550824083) (lf 954865382295502906) (lf 12550824083) (lf 12550824083)) (node (lf 140202833862815) (lf 7305703361494888349704) (lf 140202833862815) (lf 140202833862815)) (lf 3424615)) (node (node (lf 819742003734659206) (lf 7379562415175108132908) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 864793395117523100) (lf 8486457146985404858440) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 69826572574827) (lf 7305631313796454940698) (lf 69826572574827) (lf 69826572574827)) (lf 1053936880133685292)) (node (node (lf 87045020344130017658339344) (lf 7379562419573154644020) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 927851487757353094) (lf 1080980466318475348) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16712122552) (lf 999906881764573252) (lf 16712122552) (lf 16712122552)) (lf 15704612970))) (node (node (node (lf 13221568645) (lf 139648178307096) (lf 13221568645) (lf 13221568645)) (node (lf 1351104630041640972) (lf 9150503894947532996662) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1080987069697294480) (lf 6493884492663606050824) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 3440955)) (node (node (lf 1140957193) (lf 123155772080156) (lf 1140957193) (lf 1140957193)) (node (lf 100617327796375) (lf 9150666026733141884986) (lf 100617327796375) (lf 100617327796375)) (node (lf 7181475939) (lf 6272568601973985820684) (lf 7181475939) (lf 7181475939)) (lf 3375481)) (node (node (lf 85232590957989897410068490) (lf 8486421102795223040044) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9371810785588751548590) (lf 8486511190180933402696) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 9372026984762366017742) (lf 909828290536620064) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 900819990092513334)) (node (node (lf 2885984291) (lf 7822338320538517733428) (lf 2885984291) (lf 2885984291)) (node (lf 13490495625) (lf 128657491050586) (lf 13490495625) (lf 13490495625)) (lf 3162371) (lf 1053968765970890854))) (node (node (node (lf 1122313) (lf 9372062965723380514840) (lf 1122313) (lf 1122313)) (node (lf 11879702699) (lf 139650191573046) (lf 11879702699) (lf 11879702699)) (node (lf 14295908548) (lf 5903651732698609958920) (lf 14295908548) (lf 14295908548)) (lf 3227975)) (node (node (lf 1269907) (lf 9150620974244193681436) (lf 1269907) (lf 1269907)) (node (lf 136901614297241) (lf 9371900858127027437632) (lf 136901614297241) (lf 136901614297241)) (node (lf 15504007367) (lf 7453250294686092181516) (lf 15504007367) (lf 15504007367)) (lf 3383707)) (node (node (lf 10537361549) (lf 131952938975276) (lf 10537361549) (lf 10537361549)) (node (lf 4765294659) (lf 8043735291414593568844) (lf 4765294659) (lf 4765294659)) (node (lf 811091) (lf 828755801064947750) (lf 811091) (lf 811091)) (lf 981890281211904064)) (node (node (lf 11611185315) (lf 123157382692916) (lf 11611185315) (lf 11611185315)) (node (lf 8634058123378647646346) (lf 131956831289446) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3244301) (lf 774702705502683160)))) (node (node (node (node (lf 286739) (lf 8486340027006813945880) (lf 286739) (lf 286739)) (node (lf 1515685) (lf 9371981916323250487348) (lf 1515685) (lf 1515685)) (node (lf 1695943) (lf 8634112177562782056544) (lf 1695943) (lf 1695943)) (lf 3277089)) (node (node (lf 80999653353768227677749252) (lf 9371756723147742019612) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8855301943827497320592) (lf 9150449853951027707962) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610245066907) (lf 6494001586253917896712) (lf 122610245066907) (lf 122610245066907)) (lf 3408225)) (node (node (lf 954862087250788484) (lf 8043600165833586163756) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 105015911211163) (lf 9150639008433912496192) (lf 105015911211163) (lf 105015911211163)) (node (lf 1630361895557480490) (lf 6493992586751244533782) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 10470121500)) (node (node (lf 12819095707) (lf 7084369478396991160372) (lf 12819095707) (lf 12819095707)) (node (lf 117111747322053) (lf 9372062994310682837068) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523800631) (lf 882806693846089776) (lf 8523800631) (lf 8523800631)) (lf 1117004867103031372))) (node (node (node (lf 1597587) (lf 112160387203096) (lf 1597587) (lf 1597587)) (node (lf 6862972516324592599178) (lf 7822320307239519846454) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16174915785) (lf 9150666053121420951658) (lf 16174915785) (lf 16174915785)) (lf 3178801)) (node (node (lf 1695889) (lf 8633977032190565351452) (lf 1695889) (lf 1695889)) (node (lf 169332575739954) (lf 123157785346106) (lf 169332575739954) (lf 169332575739954)) (node (lf 1008928926708908190) (lf 891813890416492552) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3457387)) (node (node (lf 1677910025) (lf 9150449846254446313516) (lf 1677910025) (lf 1677910025)) (node (lf 69823350956087) (lf 119860189937736) (lf 69823350956087) (lf 69823350956087)) (node (lf 140203907735787) (lf 882806692369694746) (lf 140203907735787) (lf 140203907735787)) (lf 1116987273641295883)) (node (node (lf 123705863954589) (lf 9150449850652492824628) (lf 123705863954589) (lf 123705863954589)) (node (lf 1035941177349128326) (lf 8855473099850629562452) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1720444884563640414) (lf 1071965575314260038) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 16643981323))) (node (node (node (lf 1351813) (lf 1008889886126374936) (lf 1351813) (lf 1351813)) (node (lf 11879686285) (lf 8486457137089800208438) (lf 11879686285) (lf 11879686285)) (node (lf 6107586627) (lf 7305541231908302716936) (lf 6107586627) (lf 6107586627)) (lf 3350935)) (node (node (lf 3288473609) (lf 131951865233436) (lf 3288473609) (lf 3288473609)) (node (lf 135801968320663) (lf 109964048269376) (lf 135801968320663) (lf 135801968320663)) (node (lf 15504007331) (lf 7231817308207136849932) (lf 15504007331) (lf 15504007331)) (lf 3473785)) (node (node (lf 8043492070650799079562) (lf 8265096202707324796972) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581121) (lf 1080973869248708680) (lf 1581121) (lf 1581121)) (node (lf 9372026984762097385646) (lf 7305793446681575456800) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 1116992772475125814)) (node (node (lf 12013838499) (lf 8633995059783214399540) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 15033204832) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3416479) (lf 1117021359777448042))) (node (node (node (lf 9740205143287027277830) (lf 7822194192156302082076) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12819226795) (lf 8855419040162426601526) (lf 12819226795) (lf 12819226795)) (node (lf 8120868937) (lf 7305604282303086018568) (lf 8120868937) (lf 8120868937)) (lf 3162443)) (node (node (lf 12013723795) (lf 9372062967922403770396) (lf 12013723795) (lf 12013723795)) (node (lf 12953526425) (lf 131954281152576) (lf 12953526425) (lf 12953526425)) (node (lf 16577781959) (lf 882806691430170636) (lf 16577781959) (lf 16577781959)) (lf 3506559)) (node (node (lf 10805813389) (lf 981879283478380588) (lf 10805813389) (lf 10805813389)) (node (lf 13624713411) (lf 9150539935839179931724) (lf 13624713411) (lf 13624713411)) (node (lf 2023651) (lf 882806693175001126) (lf 2023651) (lf 2023651)) (lf 1116998269764829248)) (node (node (lf 810742502000967812) (lf 131953475846196) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 182524098199620) (lf 136355146301546) (lf 182524098199620) (lf 182524098199620)) (lf 3293455) (lf 7379508360984463310872)))) (node (node (node (node (lf 1106053) (lf 8043645190834743672856) (lf 1106053) (lf 1106053)) (node (lf 1515657) (lf 7379535399074901999670) (lf 1515657) (lf 1515657)) (node (lf 14966972619) (lf 1080990361923141732) (lf 14966972619) (lf 14966972619)) (lf 3211559)) (node (node (lf 112711552966797) (lf 819740900799725596) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959873587) (lf 900822186766958650) (lf 3959873587) (lf 3959873587)) (node (lf 122060489179290) (lf 7305658325498614562824) (lf 122060489179290) (lf 122060489179290)) (lf 3375461)) (node (node (lf 10256524826167014998022) (lf 9150404810258172526636) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1532077) (lf 918844281857867848) (lf 1532077) (lf 1532077)) (node (lf 129207851638955) (lf 7305703369191469744150) (lf 129207851638955) (lf 129207851638955)) (lf 819749699241558060)) (node (node (lf 14966841503) (lf 8043600170231632674868) (lf 14966841503) (lf 14966841503)) (node (lf 918844288368394372) (lf 126458065109076) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16712130743) (lf 7305766433879904206896) (lf 16712130743) (lf 16712130743)) (lf 14630838362))) (node (node (node (lf 872488965) (lf 9150539907251877609496) (lf 872488965) (lf 872488965)) (node (lf 8633913991695749628042) (lf 900819987743703094) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16175079625) (lf 720652914045222924) (lf 16175079625) (lf 16175079625)) (lf 3309873)) (node (node (lf 1302663) (lf 918820092602056732) (lf 1302663) (lf 1302663)) (node (lf 1515701) (lf 136351925076026) (lf 1515701) (lf 1515701)) (node (lf 1144036915530023070) (lf 7231979435594699227144) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3408241)) (node (node (lf 12416393367) (lf 8265042159511796252716) (lf 12416393367) (lf 12416393367)) (node (lf 140200686117023) (lf 128656283091016) (lf 140200686117023) (lf 140200686117023)) (node (lf 140203907735759) (lf 7010501426313609642016) (lf 140203907735759) (lf 140203907735759)) (lf 900818890580885556)) (node (node (lf 123705863905425) (lf 109963242962996) (lf 123705863905425) (lf 123705863905425)) (node (lf 4899528713) (lf 9150639019429028773972) (lf 4899528713) (lf 4899528713)) (node (lf 140204310388959) (lf 8781541996272953114686) (lf 140204310388959) (lf 140204310388959)) (lf 1035947770391609434))) (node (node (node (lf 73735) (lf 1053925882802765848) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 9371900852629469298742) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 6051207670890045292552) (lf 14295916691) (lf 14295916691)) (lf 3473729)) (node (node (lf 1187981) (lf 8855419025868775440412) (lf 1187981) (lf 1187981)) (node (lf 9076626847213796245654) (lf 8855337980866691924032) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1603345245797105732) (lf 7305631306099873546252) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3375485)) (node (node (lf 1286173) (lf 8855392013067104190508) (lf 1286173) (lf 1286173)) (node (lf 175926222913568) (lf 9150620998433449492552) (lf 175926222913568) (lf 175926222913568)) (node (lf 202317723713584) (lf 7305676355290286866468) (lf 202317723713584) (lf 202317723713584)) (lf 12482723851)) (node (node (lf 15235080355) (lf 8265096207105371308084) (lf 15235080355) (lf 15235080355)) (node (lf 129206375243971) (lf 136354475212896) (lf 129206375243971) (lf 129206375243971)) (lf 3178761) (lf 85772107743256))) (node (node (node (lf 7379382255801213173892) (lf 8633850931400998748188) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8781505959783715651750) (lf 9150593966940080570422) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510157849) (lf 828750301493461000) (lf 6510157849) (lf 6510157849)) (lf 3490125)) (node (node (lf 14295441555) (lf 8043591158634331406380) (lf 14295441555) (lf 14295441555)) (node (lf 9150449853405433594008) (lf 981890278594658368) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1974503) (lf 7305793435686459179020) (lf 1974503) (lf 1974503)) (lf 774702701744422923)) (node (node (lf 2214846487) (lf 8634085127377715462188) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 9150566957436944203852) (lf 14161600707) (lf 14161600707)) (node (lf 1859763) (lf 1071957877524906022) (lf 1859763) (lf 1859763)) (lf 13422362631)) (node (node (lf 11745419427) (lf 8486484157588052852788) (lf 11745419427) (lf 11745419427)) (node (lf 13758980293) (lf 139654620758136) (lf 13758980293) (lf 13758980293)) (lf 3277079) (lf 6863008534118911098904)))) (node (node (node (node (lf 1597573) (lf 9150449835259330035736) (lf 1597573) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 837769592960401462) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040845519) (lf 1117021358502264932) (lf 16040845519) (lf 16040845519)) (lf 3326247)) (node (node (lf 7527046286980976582794) (lf 105563585773596) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550856883) (lf 7822338323837052616762) (lf 12550856883) (lf 12550856883)) (node (lf 123710025195727) (lf 7305676339897124077576) (lf 123710025195727) (lf 123710025195727)) (lf 3506533)) (node (node (lf 100615985504407) (lf 8043618180232095678508) (lf 100615985504407) (lf 100615985504407)) (node (lf 1581213) (lf 9150503904843137646664) (lf 1581213) (lf 1581213)) (node (lf 129207784521898) (lf 7305766419586253045782) (lf 129207784521898) (lf 129207784521898)) (lf 11543830572)) (node (node (lf 53328528777241) (lf 7379535397975390371892) (lf 53328528777241) (lf 53328528777241)) (node (lf 56630151028807) (lf 139652204838996) (lf 56630151028807) (lf 56630151028807)) (node (lf 1144050661371723958) (lf 909831590682116158) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 1138788))) (node (node (node (lf 4630618117) (lf 126454038577176) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 9371846809433940754486) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069697327304) (lf 5534653800828964536328) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 3473717)) (node (node (lf 1695903) (lf 8634031075386093895708) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578662) (lf 1144016568390025274) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101321377) (lf 8781532959386884407304) (lf 15101321377) (lf 15101321377)) (lf 3539313)) (node (node (lf 828750302635278472) (lf 9150485875051465343020) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 140200551866527) (lf 981894676641169480) (lf 140200551866527) (lf 140200551866527)) (node (lf 140203773485263) (lf 7305703374689027883040) (lf 140203773485263) (lf 140203773485263)) (lf 1116991672695062580)) (node (node (lf 8265006124671624773776) (lf 8486403092794760036404) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1646791) (lf 9372062998708729348180) (lf 1646791) (lf 1646791)) (node (lf 140204243271870) (lf 8781560015069509140550) (lf 140204243271870) (lf 140204243271870)) (lf 131948912345099))) (node (node (node (lf 1122439) (lf 9150620972045170425880) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 126456051843126) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 7010438362724686807048) (lf 1744981) (lf 1744981)) (lf 3195205)) (node (node (lf 1319057) (lf 1035913683048103964) (lf 1319057) (lf 1319057)) (node (lf 136901614297269) (lf 9150503900445091135552) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892455) (lf 828753600296828940) (lf 1892455) (lf 1892455)) (lf 3473789)) (node (node (lf 156132597514252) (lf 123156845821996) (lf 156132597514252) (lf 156132597514252)) (node (lf 106115691323553) (lf 9371999941716876279880) (lf 106115691323553) (lf 106115691323553)) (node (lf 1974449) (lf 891813892295540772) (lf 1974449) (lf 1974449)) (lf 900825487650652224)) (node (node (lf 1351717) (lf 8855392017465150701620) (lf 1351717) (lf 1351717)) (node (lf 129207314768067) (lf 16107044964) (lf 129207314768067) (lf 129207314768067)) (lf 3293449) (lf 7527046284777389129752))) (node (node (node (lf 614411) (lf 7527082315773431414812) (lf 614411) (lf 614411)) (node (lf 62126769446929) (lf 9150620988537844842550) (lf 62126769446929) (lf 62126769446929)) (node (lf 1549304248150851608) (lf 8191075019440519381000) (lf 1549304248150851608) (lf 1549304248150851608)) (lf 3490133)) (node (node (lf 14295441541) (lf 8855247897879028072492) (lf 14295441541) (lf 14295441541)) (node (lf 1414164371814629402) (lf 1008911876358930496) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16712081609) (lf 6051252714582900473878) (lf 16712081609) (lf 16712081609)) (lf 10201686040)) (node (node (lf 4228112411) (lf 1144008871808630828) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 1053954470105088076) (lf 1613893) (lf 1613893)) (node (lf 958565) (lf 7010555475006696325162) (lf 958565) (lf 958565)) (lf 109960223293512)) (node (node (lf 15503581351) (lf 8486511179185817124916) (lf 15503581351) (lf 15503581351)) (node (lf 1695823) (lf 9150593986731289870426) (lf 1695823) (lf 1695823)) (lf 3244315) (lf 8043600154838469885976))))) (node (node (node (node (node (lf 548869) (lf 9371765728147973521432) (lf 548869) (lf 548869)) (node (lf 1515687) (lf 1144013269855141940) (lf 1515687) (lf 1515687)) (node (lf 7449731143) (lf 9150666044325327929434) (lf 7449731143) (lf 7449731143)) (lf 3178785)) (node (node (lf 1155085) (lf 8486313007608072929308) (lf 1155085) (lf 1155085)) (node (lf 16174686381) (lf 7822284280641524072506) (lf 16174686381) (lf 16174686381)) (node (lf 1558297154224275482) (lf 7305649318299359805448) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3473755)) (node (node (lf 810733705035399300) (lf 7527091331768779194412) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12550824107) (lf 1144019866924908608) (lf 12550824107) (lf 12550824107)) (node (lf 61030076604459) (lf 7231844335302459260950) (lf 61030076604459) (lf 61030076604459)) (lf 864776899690758172)) (node (node (lf 12819112095) (lf 9372026947921477763116) (lf 12819112095) (lf 12819112095)) (node (lf 97926090784102505085681668) (lf 9150639015030982262860) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8121147495) (lf 8781505956480817807402) (lf 8121147495) (lf 8121147495)) (lf 1144024265575612488))) (node (node (node (lf 1335435) (lf 8486403077401597247512) (lf 1335435) (lf 1335435)) (node (lf 129205167038635) (lf 8043645207327418089526) (lf 129205167038635) (lf 129205167038635)) (node (lf 16174932169) (lf 9150639029324633423974) (lf 16174932169) (lf 16174932169)) (lf 3440941)) (node (node (lf 1187975) (lf 109961632350236) (lf 1187975) (lf 1187975)) (node (lf 6863008549520194945170) (lf 9150539925943575281722) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 140202699612367) (lf 7453277314084833198088) (lf 140202699612367) (lf 140202699612367)) (lf 3359083)) (node (node (lf 1253401) (lf 105564659515436) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 8634031099575349706824) (lf 1564735) (lf 1564735)) (node (lf 69826572574823) (lf 828753601236353050) (lf 69826572574823) (lf 69826572574823)) (lf 1080958476085461003)) (node (node (lf 87046200935750735069642768) (lf 105565196386356) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8486430125394151096454) (lf 1117009263874310228) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 3113076) (lf 1071964475802632260) (lf 3113076) (lf 3113076)) (lf 16107233392))) (node (node (node (lf 1155205) (lf 981868288362102808) (lf 1155205) (lf 1155205)) (node (lf 11879686315) (lf 116560447045686) (lf 11879686315) (lf 11879686315)) (node (lf 1080987069563076752) (lf 828739306377019400) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 3473723)) (node (node (lf 2214731789) (lf 10469802012) (lf 2214731789) (lf 2214731789)) (node (lf 105015642742935) (lf 9372026955618059157562) (lf 105015642742935) (lf 105015642742935)) (node (lf 7181492323) (lf 6493929530858903093260) (lf 7181492323) (lf 7181492323)) (lf 3408249)) (node (node (lf 120409073901723) (lf 9150503889449974857772) (lf 120409073901723) (lf 120409073901723)) (node (lf 9371810785588751548574) (lf 8855446071655795523656) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 9372026984762366017710) (lf 7231979448788838760480) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 12214919222)) (node (node (lf 2886000675) (lf 112162266251316) (lf 2886000675) (lf 2886000675)) (node (lf 1646729) (lf 131956025983066) (lf 1646729) (lf 1646729)) (lf 3187075) (lf 1080990363735162982))) (node (node (node (lf 9739988966106397196292) (lf 6641602571436743295004) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819243183) (lf 8265123229802647207990) (lf 12819243183) (lf 12819243183)) (node (lf 6510256201) (lf 6493947543058389352456) (lf 6510256201) (lf 6510256201)) (lf 3260743)) (node (node (lf 1466515) (lf 9150638988642703196188) (lf 1466515) (lf 1466515)) (node (lf 12953526453) (lf 119859653066816) (lf 12953526453) (lf 12953526453)) (node (lf 16577847527) (lf 7010555458514021908492) (lf 16577847527) (lf 16577847527)) (lf 3408255)) (node (node (lf 1286299) (lf 136350985551916) (lf 1286299) (lf 1286299)) (node (lf 5033730115) (lf 8486457149184428113996) (lf 5033730115) (lf 5033730115)) (node (lf 811059) (lf 828759099599880230) (lf 811059) (lf 811059)) (lf 105559827677195)) (node (node (lf 12148056227) (lf 12080414772) (lf 12148056227) (lf 12148056227)) (node (lf 8634058124478159274122) (lf 136354877866086) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3260685) (lf 8486276976612030644248)))) (node (node (node (node (lf 548883) (lf 9150422813661565763608) (lf 548883) (lf 548883)) (node (lf 1351817) (lf 9150639001836842729524) (lf 1351817) (lf 1351817)) (node (lf 1827023) (lf 9150666047623862812768) (lf 1827023) (lf 1827023)) (lf 3195173)) (node (node (lf 81000833945388945089052676) (lf 7379517370382741323804) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 7822320309438543102010) (lf 1466419) (lf 1466419)) (node (lf 122610245001371) (lf 828753600028393480) (lf 122610245001371) (lf 122610245001371)) (lf 3490145)) (node (node (lf 954862087519223940) (lf 819749696892747820) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 855786745484361882) (lf 9150666030031676768320) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 131407411962059) (lf 828753600967917590) (lf 131407411962059) (lf 131407411962059)) (lf 1116978478823964700)) (node (node (lf 14966579355) (lf 7379517383576880857140) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289221) (lf 119860995244116) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798647) (lf 891813893100847152) (lf 7986798647) (lf 7986798647)) (lf 14228217940))) (node (node (node (lf 1597603) (lf 9150503878454858579992) (lf 1597603) (lf 1597603)) (node (lf 8633859947400709554314) (lf 109963377180726) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16175079629) (lf 9372026982006338224234) (lf 16175079629) (lf 16175079629)) (lf 3211569)) (node (node (lf 1302667) (lf 8855337961075482624028) (lf 1302667) (lf 1302667)) (node (lf 169332575739940) (lf 12483067962) (lf 169332575739940) (lf 169332575739940)) (node (lf 1144037465621479582) (lf 909828288926007304) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3285391)) (node (node (lf 2214797321) (lf 7822320301741961707564) (lf 2214797321) (lf 2214797321)) (node (lf 69823216705591) (lf 123158724870216) (lf 69823216705591) (lf 69823216705591)) (node (lf 132507192090831) (lf 891813891624452122) (lf 132507192090831) (lf 132507192090831)) (lf 1116987274916986924)) (node (node (lf 123705863954585) (lf 9371810779537410097204) (lf 123705863954585) (lf 123705863954585)) (node (lf 1646665) (lf 9150621005030519259220) (lf 1646665) (lf 1646665)) (node (lf 1720444884563640382) (lf 1071978769453793374) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 16644137080))) (node (node (node (lf 1613957) (lf 9150593950447406153752) (lf 1613957) (lf 1613957)) (node (lf 11611185293) (lf 8634031089679745056822) (lf 11611185293) (lf 11611185293)) (node (lf 6107586579) (lf 7453115184498247565320) (lf 6107586579) (lf 6107586579)) (lf 3375425)) (node (node (lf 3288604689) (lf 136349911810076) (lf 3288604689) (lf 3288604689)) (node (lf 7010591510958326464662) (lf 8043681241621995257920) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15772442819) (lf 7305604284502109274124) (lf 15772442819) (lf 15772442819)) (lf 3539321)) (node (node (lf 8043618172539944263818) (lf 954857685714108460) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356162593) (lf 1117002666804543560) (lf 35738356162593) (lf 35738356162593)) (node (lf 1974385) (lf 8781650066171335786528) (lf 1974385) (lf 1974385)) (lf 1144014369366392843)) (node (node (lf 15235063971) (lf 9150503893848021368884) (lf 15235063971) (lf 15235063971)) (node (lf 120410416455883) (lf 126458870415456) (lf 120410416455883) (lf 120410416455883)) (lf 3449251) (lf 1117024658312331376))) (node (node (node (lf 10268778629) (lf 8043555121041219354652) (lf 10268778629) (lf 10268778629)) (node (lf 16040452267) (lf 9150566945342316298294) (lf 16040452267) (lf 16040452267)) (node (lf 5704851481) (lf 6051252706886319079432) (lf 5704851481) (lf 5704851481)) (lf 3195211)) (node (node (lf 14161207443) (lf 6715425585324827770924) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 136352327729216) (lf 16711688377) (lf 16711688377)) (node (lf 9076870067985174806694) (lf 891813890684928012) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539327)) (node (node (lf 1286285) (lf 8486484153190006341676) (lf 1286285) (lf 1286285)) (node (lf 14161584323) (lf 9371900864724097204300) (lf 14161584323) (lf 14161584323)) (node (lf 2023635) (lf 891813892429758502) (lf 2023635) (lf 2023635)) (lf 1116998270033264704)) (node (node (lf 1368103) (lf 136351522422836) (lf 1368103) (lf 1368103)) (node (lf 182524098199564) (lf 139653681234026) (lf 182524098199564) (lf 182524098199564)) (lf 3162391) (lf 7822230218754297856024)))) (node (node (node (node (lf 1138821) (lf 8265006119719660945432) (lf 1138821) (lf 1138821)) (node (lf 828759099600830600) (lf 7822257256844736544822) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16040714443) (lf 1117019159478976612) (lf 16040714443) (lf 16040714443)) (lf 3227943)) (node (node (lf 6346382602072256233604) (lf 8633895967397272535068) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282405043) (lf 8855337977568157040698) (lf 12282405043) (lf 12282405043)) (node (lf 120410617757850) (lf 8191102041038283653128) (lf 120410617757850) (lf 120410617757850)) (lf 3391845)) (node (node (lf 10256632915856673923078) (lf 9371765739143089799212) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1532061) (lf 8486421118188385828936) (lf 1532061) (lf 1532061)) (node (lf 130857656139978) (lf 855785094336987158) (lf 130857656139978) (lf 130857656139978)) (lf 819749693805658123)) (node (node (lf 1318945) (lf 8633895980591412068404) (lf 1318945) (lf 1318945)) (node (lf 954873085387358340) (lf 128657088397396) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 17114783975) (lf 7305793455477668479024) (lf 17114783975) (lf 17114783975)) (lf 14630871130))) (node (node (node (lf 2483101701) (lf 119856968712216) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 8486403093894271664182) (lf 1417261) (lf 1417261)) (node (lf 15101141137) (lf 855771897982861344) (lf 15101141137) (lf 15101141137)) (lf 3375413)) (node (node (lf 1433735) (lf 8633995046589074866204) (lf 1433735) (lf 1433735)) (node (lf 1482917) (lf 139650460008506) (lf 1482917) (lf 1482917)) (node (lf 1843297) (lf 7305766411889671651336) (lf 1843297) (lf 1843297)) (lf 3441009)) (node (node (lf 10805780617) (lf 900814490185564204) (lf 10805780617) (lf 10805780617)) (node (lf 105015911309471) (lf 131954818023496) (lf 105015911309471) (lf 105015911309471)) (node (lf 140203907735727) (lf 7231862355198526914592) (lf 140203907735727) (lf 140203907735727)) (lf 12080021515)) (node (node (lf 123708011454617) (lf 8043681235024925491252) (lf 123708011454617) (lf 123708011454617)) (node (lf 4899512329) (lf 9371999948313946046548) (lf 4899512329) (lf 4899512329)) (node (lf 140204310257855) (lf 7453376426261984362564) (lf 140204310257855) (lf 140204310257855)) (lf 1117012563684425818))) (node (node (node (lf 188423) (lf 1080947480969642008) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 119858981978166) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 6124994647185017716744) (lf 14698569923) (lf 14698569923)) (lf 3522881)) (node (node (lf 10805715081) (lf 9150566931048665137180) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651826838) (lf 9150485886046581620800) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1603345245797105700) (lf 7010501415318493364236) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3391869)) (node (node (lf 18143888236557) (lf 9150539918246993887276) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575609) (lf 9371981927318366765128) (lf 12953575609) (lf 12953575609)) (node (lf 24696987696) (lf 7010555471708161441828) (lf 24696987696) (lf 24696987696)) (lf 1053944576715079738)) (node (node (lf 12013887651) (lf 954862083760619572) (lf 12013887651) (lf 12013887651)) (node (lf 129207314784459) (lf 139653010145376) (lf 129207314784459) (lf 129207314784459)) (lf 3211529) (lf 702645111464624152))) (node (node (node (lf 106507) (lf 9150359765465805717532) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 1035927976699265078) (lf 1450033) (lf 1450033)) (node (lf 8120967193) (lf 7010483398720960593928) (lf 8120967193) (lf 8120967193)) (lf 3375445)) (node (node (lf 14295670931) (lf 810742497637990444) (lf 14295670931) (lf 14295670931)) (node (lf 1531963) (lf 8486484164185122619456) (lf 1531963) (lf 1531963)) (node (lf 16711999689) (lf 5903651740395191353366) (lf 16711999689) (lf 16711999689)) (lf 774702708119928856)) (node (node (lf 4228128799) (lf 9150593961442522431532) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 1008918473428697164) (lf 15235342531) (lf 15235342531)) (node (lf 1728691) (lf 7231979452087373643814) (lf 1728691) (lf 1728691)) (lf 13422878792)) (node (node (lf 12282290339) (lf 8855419039062914973748) (lf 12282290339) (lf 12282290339)) (node (lf 13758980237) (lf 1008926170010091610) (lf 13758980237) (lf 13758980237)) (lf 3293463) (lf 7084369463003828371480)))) (node (node (node (node (lf 1204359) (lf 9371810764144247308312) (lf 1204359) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 9150422830154240180278) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893214409) (lf 1144042956669141092) (lf 13893214409) (lf 13893214409)) (lf 3162411)) (node (node (lf 7527046286980775231620) (lf 8043645193033766928412) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282388643) (lf 9150503897146556252218) (lf 12282388643) (lf 12282388643)) (node (lf 140202833862875) (lf 828759097586614280) (lf 140202833862875) (lf 140202833862875)) (lf 3539301)) (node (node (lf 711652314142883974) (lf 837764095402262572) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1482925) (lf 116561655005256) (lf 1482925) (lf 1482925)) (node (lf 1071985919098699946) (lf 8191210135125922136086) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 11543085067)) (node (node (lf 53330676293661) (lf 102266661453876) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027628456416746422278) (lf 8855446078252865290324) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2039929) (lf 999903583229689918) (lf 2039929) (lf 2039929)) (lf 15436144742))) (node (node (node (lf 4630814725) (lf 128653061865496) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 7822338321638029361206) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008919579920498832) (lf 5903588682303826657288) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 3522869)) (node (node (lf 1695919) (lf 8855392004271011168284) (lf 1695919) (lf 1695919)) (node (lf 105015777091763) (lf 9150620990736868098106) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101313184) (lf 8781541966586139164680) (lf 15101313184) (lf 15101313184)) (lf 3359091)) (node (node (lf 1269787) (lf 9371846803936382615596) (lf 1269787) (lf 1269787)) (node (lf 140200551833775) (lf 8634058121173113978952) (lf 140200551833775) (lf 140200551833775)) (node (lf 140203773485231) (lf 855785095008075808) (lf 140203773485231) (lf 140203773485231)) (lf 1116991671687872523)) (node (node (lf 8265006124671624741008) (lf 8633977045384704884788) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13490512009) (lf 123159932829786) (lf 13490512009) (lf 13490512009)) (node (lf 140204243140798) (lf 8781650087062056714310) (lf 140204243140798) (lf 140204243140798)) (lf 136347495727115))) (node (node (node (lf 1237127) (lf 9371981900930087698456) (lf 1237127) (lf 1237127)) (node (lf 7449468971) (lf 128655075131446) (lf 7449468971) (lf 7449468971)) (node (lf 5704933445) (lf 7231799291609604079624) (lf 5704933445) (lf 5704933445)) (lf 3342661)) (node (node (lf 1450129) (lf 1053928081826021404) (lf 1450129) (lf 1450129)) (node (lf 136902151184567) (lf 116561118134336) (lf 136902151184567) (lf 136902151184567)) (node (lf 61029808136231) (lf 7453232280287582666764) (lf 61029808136231) (lf 61029808136231)) (lf 3506557)) (node (node (lf 156132798865420) (lf 11543543852) (lf 156132798865420) (lf 156132798865420)) (node (lf 12953526449) (lf 9150666034429723279432) (lf 12953526449) (lf 12953526449)) (node (lf 974947) (lf 7231979450987862016036) (lf 974947) (lf 974947)) (lf 918839886428602432)) (node (node (lf 55528894275619) (lf 9150539922645040398388) (lf 55528894275619) (lf 55528894275619)) (node (lf 8043708269824413548682) (lf 16643981412) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3326217) (lf 7822194189957278826520))) (node (node (node (lf 1155211) (lf 7822230220953321111580) (lf 1155211) (lf 1155211)) (node (lf 11215908654132681342992) (lf 9150639002936354357302) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1549304248956157976) (lf 6272631650169745866760) (lf 1549304248956157976) (lf 1549304248956157976)) (lf 3178841)) (node (node (lf 14295670937) (lf 9150395803058917769260) (lf 14295670937) (lf 14295670937)) (node (lf 1414162721943142426) (lf 9150593972437638709312) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 2040049) (lf 6125039690877872898070) (lf 2040049) (lf 2040049)) (lf 83569594793995)) (node (node (lf 4228112407) (lf 8634112148975479734316) (lf 4228112407) (lf 4228112407)) (node (lf 46734412161093) (lf 1117004865827799116) (lf 46734412161093) (lf 46734412161093)) (node (lf 958549) (lf 7305703380186586021930) (lf 958549) (lf 958549)) (lf 1035937874518523976)) (node (node (lf 15503646887) (lf 9150593965840568942644) (lf 15503646887) (lf 15503646887)) (node (lf 5302214727) (lf 1035947767908565082) (lf 5302214727) (lf 5302214727)) (lf 3375389) (lf 8264961083723387158552))))) (node (node (node (node (node (lf 155659) (lf 7084387477402337886232) (lf 155659) (lf 155659)) (node (lf 1368201) (lf 8634112153373526245428) (lf 1368201) (lf 1368201)) (node (lf 7449862223) (lf 9372026973210245202010) (lf 7449862223) (lf 7449862223)) (lf 3211553)) (node (node (lf 42333143932933) (lf 8633886960198017777692) (lf 42333143932933) (lf 42333143932933)) (node (lf 132503030833297) (lf 105565599039546) (lf 132503030833297) (lf 132503030833297)) (node (lf 1558295504352788506) (lf 7453223270889304653832) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490139)) (node (node (lf 954848893111255172) (lf 7822239236948668891180) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12550758555) (lf 8634112159970596012096) (lf 12550758555) (lf 12550758555)) (node (lf 1630363545429098570) (lf 7305631311597431685142) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 10470088732)) (node (node (lf 14966595743) (lf 9372062976718496792620) (lf 14966595743) (lf 14966595743)) (node (lf 117111478853827) (lf 9150666036628746534988) (lf 117111478853827) (lf 117111478853827)) (node (lf 8121147447) (lf 7305793452179133595690) (lf 8121147447) (lf 8121147447)) (lf 1035940073810214988))) (node (node (node (lf 1597579) (lf 8855337958876459368472) (lf 1597579) (lf 1597579)) (node (lf 129204361715875) (lf 864791190724673590) (lf 129204361715875) (lf 129204361715875)) (node (lf 16175079631) (lf 9150666050922397696102) (lf 16175079631) (lf 16175079631)) (lf 3457325)) (node (node (lf 1302673) (lf 8265042150715703230492) (lf 1302673) (lf 1302673)) (node (lf 1482805) (lf 9371900854828492554298) (lf 1482805) (lf 1482805)) (node (lf 140202699612319) (lf 855785093397463048) (lf 140202699612319) (lf 140202699612319)) (lf 3391851)) (node (node (lf 18143619768329) (lf 8043645201829859950636) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356244535) (lf 8855392028460266979400) (lf 35738356244535) (lf 35738356244535)) (node (lf 69826438324327) (lf 6494019610548032061466) (lf 69826438324327) (lf 69826438324327)) (lf 1080958477897957420)) (node (node (lf 87046201075363972919820304) (lf 8043645206227906461748) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1035937878814244998) (lf 1144030862041186388) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2089087) (lf 909835988728627270) (lf 2089087) (lf 2089087)) (lf 16107266160))) (node (node (node (lf 11074117765) (lf 8855419023669752184856) (lf 11074117765) (lf 11074117765)) (node (lf 11611234469) (lf 8265096208204882935862) (lf 11611234469) (lf 11611234469)) (node (lf 1728595) (lf 7010393326728413020168) (lf 1728595) (lf 1728595)) (lf 3506491)) (node (node (lf 3288473613) (lf 126454307012636) (lf 3288473613) (lf 3288473613)) (node (lf 135802505322663) (lf 9372062984415078187066) (lf 135802505322663) (lf 135802505322663)) (node (lf 15772475619) (lf 7305586270103599759372) (lf 15772475619) (lf 15772475619)) (lf 3424633)) (node (node (lf 120409073868947) (lf 9371864818334892130348) (lf 120409073868947) (lf 120409073868947)) (node (lf 9371810785588751483038) (lf 9371954905720602493000) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 8855513644349823500462) (lf 7305766425083811184672) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 12214255627)) (node (node (lf 11208532131) (lf 918833286741590068) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 136354072559706) (lf 1663051) (lf 1663051)) (lf 3252619) (lf 1117019160754192486))) (node (node (node (lf 79791760533807327459983364) (lf 7379472334386467536924) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040468655) (lf 981884781036519478) (lf 16040468655) (lf 16040468655)) (node (lf 8120967253) (lf 828747002958528520) (lf 8120967253) (lf 8120967253)) (lf 3293511)) (node (node (lf 1728659) (lf 9150666010240467468316) (lf 1728659) (lf 1728659)) (node (lf 12416622745) (lf 123158187999296) (lf 12416622745) (lf 12416622745)) (node (lf 16040911047) (lf 7305703363693911605260) (lf 16040911047) (lf 16040911047)) (lf 3441023)) (node (node (lf 10805813389) (lf 139649520484396) (lf 10805813389) (lf 10805813389)) (node (lf 5033746499) (lf 8634031101774372962380) (lf 5033746499) (lf 5033746499)) (node (lf 679987) (lf 7305703377987562766374) (lf 679987) (lf 679987)) (lf 1035933476472012864)) (node (node (lf 11611185285) (lf 126455917625396) (lf 11611185285) (lf 11611185285)) (node (lf 1679437) (lf 139653412798566) (lf 1679437) (lf 1679437)) (lf 3162383) (lf 8855211858086892765208)))) (node (node (node (node (lf 548899) (lf 9371783742546483036184) (lf 548899) (lf 548899)) (node (lf 1515697) (lf 9372026952319524274228) (lf 1515697) (lf 1515697)) (node (lf 1958095) (lf 9372063005305799114848) (lf 1958095) (lf 1958095)) (lf 3227941)) (node (node (lf 81000834017446539126980612) (lf 7527091322972686172188) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 109963645616186) (lf 3691421747) (lf 3691421747)) (node (lf 122060489244874) (lf 7010510420318724866056) (lf 122060489244874) (lf 122060489244874)) (lf 3514795)) (node (node (lf 954862087519273092) (lf 8486322023603420708908) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1581243) (lf 9372062987713613070400) (lf 1581243) (lf 1581243)) (node (lf 131407411962027) (lf 7305658333195195957270) (lf 131407411962027) (lf 131407411962027)) (lf 810742499986800684)) (node (node (lf 12819095703) (lf 7822239241346715402292) (lf 12819095703) (lf 12819095703)) (node (lf 954875284611965122) (lf 123159530176596) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 17114800375) (lf 909828291610361904) (lf 17114800375) (lf 17114800375)) (lf 1080980468130512980))) (node (node (node (lf 7158066364012550996100) (lf 116558433779736) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695816810634) (lf 8043681236124437119030) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 15101173905) (lf 9372063010803357253738) (lf 15101173905) (lf 15101173905)) (lf 3244337)) (node (node (lf 1433739) (lf 9150485866255372320796) (lf 1433739) (lf 1433739)) (node (lf 12416622771) (lf 126456320278586) (lf 12416622771) (lf 12416622771)) (node (lf 9371954918371161129118) (lf 999900281473581064) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3342703)) (node (node (lf 10805780631) (lf 109962706092076) (lf 10805780631) (lf 10805780631)) (node (lf 140200686117047) (lf 13422592072) (lf 140200686117047) (lf 140200686117047)) (node (lf 132507192090799) (lf 7231979445490303877146) (lf 132507192090799) (lf 132507192090799)) (lf 1144008871808172043)) (node (node (lf 123705863938201) (lf 7527172400960118521908) (lf 123705863938201) (lf 123705863938201)) (node (lf 4899528773) (lf 9371981933915436531796) (lf 4899528773) (lf 4899528773)) (node (lf 1720444884563509310) (lf 7305793463174249873470) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 17046683659))) (node (node (node (lf 13221798021) (lf 9371954879332323426328) (lf 13221798021) (lf 13221798021)) (node (lf 792728653582860428) (lf 8855392018564662329398) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698586323) (lf 5682272789415183171592) (lf 14698586323) (lf 14698586323)) (lf 3408193)) (node (node (lf 9731940489) (lf 981870487385358364) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925158) (lf 8265042170506912530496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15772442787) (lf 7453178237092054122508) (lf 15772442787) (lf 15772442787)) (lf 3187075)) (node (node (lf 8043618171440365453450) (lf 8486457131592242069548) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 175926223028272) (lf 8634112164368642523208) (lf 175926223028272) (lf 175926223028272)) (node (lf 24696987758) (lf 828753601907441700) (lf 24696987758) (lf 24696987758)) (lf 864793392365174842)) (node (node (lf 11476983971) (lf 9371864822732938641460) (lf 11476983971) (lf 11476983971)) (node (lf 129206509478091) (lf 128657893703776) (lf 129206509478091) (lf 129206509478091)) (lf 3482023) (lf 6715317487938654404632))) (node (node (node (lf 10268844169) (lf 774704904525938716) (lf 10268844169) (lf 10268844169)) (node (lf 16040452263) (lf 1008906378800791606) (lf 16040452263) (lf 16040452263)) (node (lf 8120868889) (lf 6125039683181291503624) (lf 8120868889) (lf 8120868889)) (lf 3440973)) (node (node (lf 14161240211) (lf 7379508371979579588652) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184537) (lf 139650862661696) (lf 136902151184537) (lf 136902151184537)) (node (lf 16712081639) (lf 7231979437793722482700) (lf 16712081639) (lf 16712081639)) (lf 94567060045835)) (node (node (lf 1302559) (lf 8855419034664868462636) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 131955086458956) (lf 15235326147) (lf 15235326147)) (node (lf 2023603) (lf 909828290939273254) (lf 2023603) (lf 2023603)) (lf 954873077803057159)) (node (node (lf 10846928735012479320070) (lf 139650057355316) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1495237412451287052) (lf 136355548954736) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3211543) (lf 98966247473176)))) (node (node (node (node (lf 1204357) (lf 864774698050256920) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 102266795671606) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 1144040757645852772) (lf 14966972615) (lf 14966972615)) (lf 3260711)) (node (node (lf 7526974222789667537028) (lf 7379535384781250838556) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12148170915) (lf 9150485882748046737466) (lf 12148170915) (lf 12148170915)) (node (lf 1826911) (lf 6494019600652427411464) (lf 1826911) (lf 1826911)) (lf 3424613)) (node (node (lf 10256632915856606773254) (lf 7379535393577343860780) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1581237) (lf 8633995070778330677320) (lf 1581237) (lf 1581237)) (node (lf 130857656139946) (lf 882806692101259286) (lf 130857656139946) (lf 130857656139946)) (lf 864785695783780396)) (node (node (lf 35736342749213) (lf 9371765743541136310324) (lf 35736342749213) (lf 35736342749213)) (node (lf 954875284611965060) (lf 131955623329876) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 17114783927) (lf 882809992917844030) (lf 17114783927) (lf 17114783927)) (lf 15033491552))) (node (node (node (lf 4630585349) (lf 123155503644696) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 8855337975369133785142) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174882961) (lf 855777395541000234) (lf 16174882961) (lf 16174882961)) (lf 3391797)) (node (node (lf 1695879) (lf 9150503880653881835548) (lf 1695879) (lf 1695879)) (node (lf 1499191) (lf 9150566947541339553850) (lf 1499191) (lf 1499191)) (node (lf 6510338081) (lf 8191210127429340741640) (lf 6510338081) (lf 6510338081)) (lf 3457393)) (node (node (lf 12416458905) (lf 8486403088396713525292) (lf 12416458905) (lf 12416458905)) (node (lf 140200551866551) (lf 136352864600136) (lf 140200551866551) (lf 140200551866551)) (node (lf 140203773485287) (lf 828753601639006240) (lf 140203773485287) (lf 140203773485287)) (lf 12080734260)) (node (node (lf 7084274890716363292816) (lf 8265042163909842763828) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 13490512069) (lf 9150666041026793046100) (lf 13490512069) (lf 13490512069)) (node (lf 140203773386943) (lf 8781541999571487998020) (lf 140203773386943) (lf 140203773386943)) (lf 1035951068926492768))) (node (node (node (lf 319495) (lf 1143997876692353048) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 123157516910646) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 6493929528659879837704) (lf 14698569875) (lf 14698569875)) (lf 3547567)) (node (node (lf 1187977) (lf 1008892085149630492) (lf 1187977) (lf 1187977)) (node (lf 9076653868811560468630) (lf 9371846814931498893376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 13134604253569890156580) (lf 7305649320498383061004) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3416479)) (node (node (lf 1279039888305635340) (lf 9371900847131911159852) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953575585) (lf 8855491107652069310536) (lf 12953575585) (lf 12953575585)) (node (lf 1974511) (lf 7305703376888051138596) (lf 1974511) (lf 1974511)) (lf 1116994970222805003)) (node (node (lf 15235113123) (lf 8486457135990288580660) (lf 15235113123) (lf 15235113123)) (node (lf 120410416439491) (lf 15435874404) (lf 120410416439491) (lf 120410416439491)) (lf 3227913) (lf 9150287705672744402968))) (node (node (node (lf 221195) (lf 9371720694350722990108) (lf 221195) (lf 221195)) (node (lf 62126769446957) (lf 1116992771199893558) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120770585) (lf 7231844327605877866504) (lf 8120770585) (lf 8120770585)) (lf 3424597)) (node (node (lf 14295474329) (lf 8486313016404165951532) (lf 14295474329) (lf 14295474329)) (node (lf 34638576050203) (lf 8855419045659984740416) (lf 34638576050203) (lf 34638576050203)) (node (lf 2040039) (lf 7010456384819777716246) (lf 2040039) (lf 2040039)) (lf 819738698689216523)) (node (node (lf 6375612447) (lf 1035922479141126188) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 9150593979034708475980) (lf 14161633475) (lf 14161633475)) (node (lf 135255098540210) (lf 7305766428382346068006) (lf 135255098540210) (lf 135255098540210)) (lf 13422362635)) (node (node (lf 15503515811) (lf 9150566944242804670516) (lf 15503515811) (lf 15503515811)) (node (lf 13758931085) (lf 8486511200076538052698) (lf 13758931085) (lf 13758931085)) (lf 3326231) (lf 7379517368183718068248)))) (node (node (node (node (lf 1335431) (lf 109961363914776) (lf 1335431) (lf 1335431)) (node (lf 90068884532267569981440010) (lf 7379562420672666271798) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15101190349) (lf 1117024657037197412) (lf 15101190349) (lf 15101190349)) (lf 3195179)) (node (node (lf 647199) (lf 864776897073512476) (lf 647199) (lf 647199)) (node (lf 12282388627) (lf 116560715481146) (lf 12282388627) (lf 12282388627)) (node (lf 123710025195679) (lf 7010555456314998652936) (lf 123710025195679) (lf 123710025195679)) (lf 3359079)) (node (node (lf 819738705199775878) (lf 8855274919476792344620) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1482909) (lf 8043735289215570313288) (lf 1482909) (lf 1482909)) (node (lf 1957999) (lf 7305793441184017317910) (lf 1957999) (lf 1957999)) (lf 11543863340)) (node (node (lf 53330676293657) (lf 8043618184630142189620) (lf 53330676293657) (lf 53330676293657)) (node (lf 98531217785703672605851654) (lf 1035944469373681748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 206716307161204) (lf 1071961177267748926) (lf 206716307161204) (lf 206716307161204)) (lf 15435874315))) (node (node (node (lf 9463472261) (lf 131951596797976) (lf 9463472261) (lf 9463472261)) (node (lf 1351106279510458404) (lf 918834386253217846) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1080977173958426768) (lf 6051162634893771505672) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 3424567)) (node (node (lf 7600842271574581133446) (lf 9371900838335818137628) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015777091735) (lf 8855491099955487916090) (lf 105015777091735) (lf 105015777091735)) (node (lf 1859683) (lf 5903633720499123699724) (lf 1859683) (lf 1859683)) (lf 3424627)) (node (node (lf 50031738724379) (lf 7822338316140471222316) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200551833759) (lf 8855419050058031251528) (lf 140200551833759) (lf 140200551833759)) (node (lf 140203773452495) (lf 882806692772347936) (lf 140203773452495) (lf 140203773452495)) (lf 1116991672963498036)) (node (node (lf 8265006124671490523280) (lf 8855337974269622157364) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1646789) (lf 14630551642) (lf 1646789) (lf 1646789)) (lf 140203706269886) (lf 136348770959460))) (node (node (node (lf 1368199) (lf 9150638986443679940632) (lf 1368199) (lf 1368199)) (node (lf 4228243495) (lf 131953610063926) (lf 4228243495) (lf 4228243495)) (node (lf 1531287650685304900) (lf 7305586267904576503816) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3162439)) (node (node (lf 1812127763) (lf 1116978477548732444) (lf 1812127763) (lf 1812127763)) (node (lf 12416639129) (lf 8265096213702441074752) (lf 12416639129) (lf 12416639129)) (node (lf 13208400242012121219110) (lf 7010528436916257636364) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539325)) (node (node (lf 10805813403) (lf 126455380754476) (lf 10805813403) (lf 10805813403)) (node (lf 12953526433) (lf 9372026963314640552008) (lf 12953526433) (lf 12953526433)) (node (lf 974931) (lf 7305766427282834440228) (lf 974931) (lf 974931)) (lf 12886007872)) (node (node (lf 55528894341157) (lf 9371900851529957670964) (lf 55528894341157) (lf 55528894341157)) (node (lf 8634004080183119200394) (lf 17046683748) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3178765) (lf 94568200896536))) (node (node (node (lf 1269899) (lf 8043591149838238384156) (lf 1269899) (lf 1269899)) (node (lf 11216124826914795126800) (lf 9150666024534118629430) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1794139) (lf 6493992579054663139336) (lf 1794139) (lf 1794139)) (lf 3277145)) (node (node (lf 14295474309) (lf 9371756731943835041836) (lf 14295474309) (lf 14295474309)) (node (lf 12819325107) (lf 1035933474257403968) (lf 12819325107) (lf 12819325107)) (node (lf 1974473) (lf 6493974572352735019030) (lf 1974473) (lf 1974473)) (lf 83572212662296)) (node (node (lf 6375596055) (lf 9150620983040286703660) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 1144026463994675276) (lf 55530505183301) (lf 55530505183301)) (node (lf 958517) (lf 855785095679164458) (lf 958517) (lf 958517)) (lf 1053952273028038728)) (node (node (lf 8486322024707295297670) (lf 1035926877187637300) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989323) (lf 1117012562409193562) (lf 6375989323) (lf 6375989323)) (lf 3440925) (lf 8486322012608304431128))))))
set_option maxRecDepth 524288 in
private def p23150 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a3c30046ab8d721aaa338c6b90ce11a6635c86988ad31b8c2b446a58dc61a9234fc6e30d3d192e32586ae8d03192c340465d8c96197233fc6ad0cfd182e356860a8cb71b4432d460d8da218322d2c6df0b491b6e36e85a48d7b1b6c2d245698d7a15a272cc0df00aa396273ec57f1cf9383e0408e0e889b020422645c38102170a705c0811c15379606b8de49be7036c6f943dd81060f7204ec07d0139026603e809887bf020c1ef43e381060f8a0ffc05f03fd08ce040823284570204115422d810208b2117c081045d37560408dd48463020411843a580c20e92091c05d024501ce02d8072812f01f404b409580fa025204dc07d0135047602e811c9b9701fc6e5414b80fe052a0a4c07f0291053e03f814e874f01841d343a980c20ea26fdc3711bf5370602f8dc09d6f16346ec413382663ac275ac12d03493ace266802e9d63038408fc05d023d3abe29e82729d5b090c31d86278d72189a755c18302430174090462d84ae03341a6827c8c3f18b430f4e8582f6015c15c8e849bef12ec6fb4ea9863206da1d5c06107553a9e0c384b29d4b061c2584ea38a5616fa750c0db087d3a7e03a80c7047a00e40454e9d81c600ba74dc183017d375e0408dd69bd3010c6f441f180ae07c2735c05b1cd53a6606e8e97881a02fa308c611011d3a5614180be9d27197c2e9466d8d76195c32a83528cc31984368866c9d23020413180be87c3020c1f04e69850e02fa1f2c08307c9045e0bd8077022d394e15c85f4822f037c15c81168bcf00cc04740a18bce02822f5c5eb03e11a26029868880d7014c0354689806a019230cc127019209542fac0530bea1a2430c81ef0016000c72945f580a6176c2fa8e688bf717c42fd4e8f831e0b3a746c0e11d1701740c8811c8cd3192c33446118c220282744c0530186022c0338e878bae178a742c0df02213a0e1328346843701e410d4e818d8e194273fc59f0dab169436286d70da938b61dd843e8c8338b432046c78d921b1a73ec291055519361a7864d0c8139ee14882a98afe0aa273cc5790b06167a73bc4c11ba539d6149832d05f539ce20780be8b8b033c2e2461d8d9e187230ac6c10c29397630485d78d82175a08bc0550142397408b4e718dc6190271ec57f055238f42cf4e078082381a2f0c6d10bc118ae315827e9bb315a42d28dd90d7939b637085ae9c8315e47204e4f89aa15a472786928c2737fc26a421d80f2015c0e28e6d043a184c368861e8ccf05c40aa80a1011a18462f386cf0bbd1726063823d04fd171603e803f0129001630886190b8a17242e98667000917a62f480a0800b001403446638d82198a15fc18f00ba0afc0904e6f8c321a243334e6d838a07c2735c3c500e539a603280010221399e13e8e658bc218b6368862c9cc7020c730c409017d397e72e80a08be31b042f84e5d8be21b042f446338b9218ca002c005073d17b636785ec8c2f015430b4e4580ca028472285d29cb70edc1c94e5982f2044272bc6cf0c2117e636885f89cab104c259465f8d9e197a302c0a11c8a18120a6c07f0299185e06f85c7814217a42e385f1022517ce2f986ad0c2d394e08880651ca317b436785d29c9f1b8c35e4e4981023922726c4c30ba3141c2e886a49c971b94353c6d70d4d17ae30c80a10b9217aa724c26b045d054603f80e902a1391e13e862b814218ac722c6cf0bcd1ade2a885cf8b9e1ada6e8c6e10b590d162c18dd086870d1405c83429c8714c42dd4e298716118a0e9ce290c8107460e881d30aed39063708e3e82b304fc0ac4e3f8b0616ba6f0c6c50b97172c36a8de08d871b0c3204e3d8d8a18de36b86368b9b1b1c2e68651069d38ee06d81ba9c73064c1a380bd096138ae2d284b91c561b52370c6e10ba31744369c6d30b4938de2c982dd0b4538d670f868a9c67072c017464d8ba21932718c57f1c4938be2c585ae9c5b174432683508cef19dc2e686d98db21692715c6d70d1518e631c83510b9a1942714c6e30c69389e1558dfd8b4a37f431c4e25833a388e1a88e218c9e387e2e586d50b49387617685a28d7f1afc2b44e1b8bfe386636486769c2f163c2dd46838dc61a0a361c6e30d8538562ff8e138d9218e2708c02900561342707c1d704da08b22e1c26b04551136134822c8023112422683850022196436785c29c1b16ac2a784458dc21b8c358443b887602ac22242bb8b160cac15d4e0b8392091c1154de786e2379a704c0a7015612aa1d1c0610745381e02d80d5026a01ca702c66509d71ab42f944e389c613ac2bb4e03816202dc0174e018af613646ffc5a50d2e37f636486d88397072c0e685769bf7018420883a29bf3039c22c4df7881a061c25541bf893212e20dcc1bf014e06e26fac58f0b4537ce25d8df1881a110a6f7c3611bdb03641454deb8b1e16542814de7810610441ee44ad81060dac6f344a9895a02ec2544de5881637926f4c05b01ae0f040394de787e610241ee4de5877a110a6f1c5a5069e1b5436b864e9bc315e42d24ddf879237762418ddb8b4a1a0c6ecc6e30da5375e136822e9bab073c1154dd38af2167c26a86c50d2b1b5c34a44878792121a211c423086a02fa6e8c59f0b5a1b0c6e7c6e30dc1373617185a29b9703bc0a54dc997a2119c5cb4dc788a2114c0174dc584ee15526e1c293064e0be26e0c1cf04d207fa6dfc277047d) (q (ReplayFast.packedGroup 6 0x169436986490d4a0bec283813d078e124a241c58517c6161c52f85610abe15e47d28325067a0cfc19b8ab116de125c25085b71bbe131c2d286d30c921a0c17c8483042e0f1c28e4ddf8f4e1e946ef4b6f8f4e1e942c085b90a3e14fc29b80bf17d22dbc2ae83c90ba13e7635585068c8f3e743234fa58abe16042c28be30f4e1e942bc85bd0b76125c25184a10a8214dc6efcddf017d1a1635586849bbf2fa46ef8b6f885e2dba7d1c021002610cc7d0c42d07253e7e362869509a53e7634384849c37022470d4f9b8a623e662ca85b89f2f164c17085a29f2b0e047c9c4c309a53e462cb832f0b7938f61bf84d28d971b2c34c84d50aba159471e46cb8c761b2c15485610b3d3e2622784bb1dde1242375c4990dd6158c2af85071c9616aa375c4990dd63e227c7c3d507f13e3626084d307d63e2e339869a8ce3022435e867107e13e2624c84829c37057470d845e9d93020c0408ec89963369465883b11b5535562bf8d548d6b19ac35a4f878986135478ccf190d393e162c38e7e9f07125c25c4f818b1a13146ec4e438b2a390a7bfc581064a16ea7bec4c10af637627bdc5871e1d3de66e785ac9edb020c03e8027002a3db27bbc51f0b7d3dd61c184d29ee712ac2df4f718a3e16b27b7cf4b0d893db61fc842907293dae26a8f698d3218ea7b3c28f05550b9617582e49ecb384c73d42e585ca0412672c23b046e33926aacdfd1cf5335666a82391aa93d8e041807f093a124a7afc08300fe3d7a7b0c4c304320f242854f5f889e1252270c4e10aed3d7635e85cf0a9d3d6e35586449eb31af434c84d28dbf0a4c36f46b78d6e1af27abc08301023b5a7aac4c309a93d4e2248ddb9bb61212366c63d0d991b7e09f86de9ea30a447134e878066019c74385e69e9f0c9c7114f4d8b9e1af2366c6cd0b3d3d2e2bf8e1e9e9308643698e7105f107560ea81d70aed3d1e04c8321012d3d1606e84409e8735140aa8d2e9e83031c0668c3c83c307040f04f3f83160c2c0a44f3d8b1216b279dc185017d3ce606c8f37830e02fa79ac41907510d6e0e4822a84cb35046c68d99030a09941ad83409e67130c26b4f3184ee378a797c5cf0d953366129825519b13cb6743808a9e57020413580be8b8f01542e3404f809e00ba10dc1c30476086a78fc4c90b3215da30fc25304fa187c10d4e659cca09fa72fc4111e3d04560b98e5f02293ca60c5830b04d60d02793c59305b6168a375c6870dd61a1435585230a0e15742d546519c2619426c2c2190a463612792c4c109a9393e2608e4e8d1b1a34375410f81c60522084c10f002e0422791c44f1c513c8622784629e3f0dc41d246778cee117a1cbc66b0d510e3e1c7801b072d3c7635e85cf0aa9026606980989e370a3c78cc63d05513c5e17885a28ccf199c1f74f158aae1452789c6bd0d56142a788c5831e1f15e473f4f0d87aa123a785c26b068d39a6227848e85030a047344f099d020d42783c1b1035602fa120c277048117f673885fc9e0b089428b4f038c061692780c57f0da60a4473882fc9dff0a4417e4efd839208b277dc6c70d513be62068ef7887202fa77ac4150a8d3b3e03e80d1017d01260248096873f036c7674069873e3a4c0344ef3898e14526cac3b3076a3652778c18901d205226e5c48b1b953b0e0458ec3034904460be82b902213bbe071818102be0522077c149029a03bc2474eed831e0472759c4cf1d653bae23f84aa9dd310342584ee782d206da772c4d10aed3b8e132828a9d0b165c2dc437586ea0dcc2bb45f385723a142f981ee8a6714cc2dc4ee1897606f276fc0671dbb3a1c0464edb8ab6110276cc53b0b713b5e29585189d37017474d4ed58982135a769c0c300660192768c0bd08793b3e25d81ba9d9b064c1a04e9984ca064c74c4ecb8a961524764c4c70a353b1e1b1839c9d8b03840914ec38bc2181a760c6af07293a2620d8e889d7f0b241608576882f105c1d54ebd882e0ea275dc18f05a93ae620b83a29d1316dc3674e6f85220be236bc40b0dad396620583a29caf0aa431b864f069d1b8e205843c8dbf0bec36ece710da51b5e1b483a28da300b41c946cf84e2152a364c16d01291b0608985fb028118760c984aa849b09341a0421f838a395c30e81ef043e0adc17a83408d7f063c090424d84e216e20b5c0bd0681011e02380d1049a05aa35cc36907291abe1b7836d0aed18860328e511cb1183e0f0860f0c411ab606d843c8ccf19cc36d42d581c204720b5c16b01290b36166856f05a91846737839e8bd701d4308405780ae17aa225c0c50ccd00462258010800b0164002411784be045a351c0751d1118660b986188bcf01d42f3421d84b60872034c05300d10196029806480cf014c03344d78af6135a0f7c05703dd023e03a808e828301dc0a0414380ee050a1cfc059073d022e03a808a873b01641ce43a180b20e82089c0550225045602a81148223015408843cb80f60f2a046c07501190aae2bf82aa855b15fc156445f8afa117a10fc079043d167e2bc859e89b315ec26c44d38af6134a26ac57b09a91a5e36486be8d1f1b24351463f8d9218fa335c6c90d2d188e36b86228c1f1b0430740a18d9e028232bc6cf0cd5195632b86548c93195c324463d8cae18f2314c6570c51180e32b86028d1b1a3c34646878d1e1a1a33dc68f0cf519ce34786728c03) (ReplayFast.packedGroup 6 0xadc1324115841e125c1d680b7016a029402d801d0026156c22184bd02d237bc383831d062604347c48eef0ea21e4c09f8c66801f04541d9800e86bb0c5c08243558026007c10fc2b503d5045e0ef82ad1ed21362007cfb7074212ec02e805b001e04ec7d586f8801f04541da8fb7074212ec08b835d06aa3e8c0658557085a12ec05b80b50166018402f805d0042352c68f8d791b6e049c30c82b904aa1b2415b8daf19e6003c1a08033093a0c0403283dd1b0e174c6da8505043d0d56030805f00ba3e8c6a58d1f1af2186415c83551b5d0d762ad80611f46365208bc115076a3edc1d084bb00c2045c6a5835d041e36521aec06100ba347c02f8d790c320adc15c8daf06aa02d4059834100c2007400982b3062a0c4c18081050c0a185c6c3823919e5045e05283ad016e10fc1f38fb7022a0e8425d820b07e60fdc1ae81171f8a0eb408b82750566082c00e8013021a041423082f10a063f0405b80b50166007c189824f16de08cc24a8ef30a6e12ca08bc2b3003a004c08b435d856602cc030805f00ba007400985e7061e0c6c1aa835d16de04146c98d671a2634ec6738d29024a0ae406480330c41179e030805d041e344c69d8ce71aae04ac06480330d1217542f085e7011a08d411d815302aa35f419183071a510e860308da905bb12f409b801d00260acc0b48104822b3edc16e805d00b612ec08a8c5905df31cc09d8662822b3edc16e82ef022a0eb4030805b07421b343648c4b075e31221d0c3ad00c2017c02d802100260e8464983af072632421d0c0a5075a02dc21f86ef07411c3e11e862a874312ec030805b0ab6155c1d082b30e1e32e426e8cba8e1f018402d83af0e1e328a1d0c4bb00c2016c2ad855705660e84389cca1075e328a1d0c08500ea018402e805b00a209547a0870f1972317463b8cbb025205cc20285c7000e00341d0470f80b602147a0806100ba0ebc01d8c5f18f204a40b9870f1d8608f41058c848e1f02cc030805b003a004c0a98155021a31ac6e584628ddf0eb4366c02100260e4a364c0a500263d1a1a5c255038208f41a54605814a004c364434b8bd6023c1cd85e30c2a07c208ac2ef1f6e0b7408a820b0976018402e805b0696317c63c8c85197204a401e805b00c2083c65180cd00be324c12a805d18be05cc64281c105661814377815302da0c5462586cd1d851bbe02d8061041e328c052801d0026041404a8c4b047a185a302c2b300be018402d8c9300ba317c05a80b3003a004c18c831306422dbc0828c6b05be17cc1a08cb4869712ec05a80b300be017402d801d00260ebc6488c5d18ee320c0e08129041e328412a82b306960c64189832116de041463482df0be60d04659434b814a016c009871b047a1b24624411786360bac082411587ee0fcc1f38fb705ba12ec17780b300c2017c02e805b04160454187834b06aa0d745b78c9f1946322c6388c57194a310c63283fd018a045a1a5c34b06321b3402d8f41016a018402e8051003e08ac377870f0e2630ec6428c5318da321c0b9872907fa181261dc0391cce023a394c12902e606a2389c05f00b609541298c888e1f016c7a0806100be01740288c4b187a313461d8cd902e60ff472346cd816a016c00f823504563f0c61f8237188104561fb83f31f6e10b416e84bb003a004c10782b3192a0c541898105024a3f0408a46178e1e0bc416f87290e26161c3668f66822b018402f805d00b601446518c8b18e2315c6528c4302e601ec1fe80c5022a327c181830118ca325c12d8616992b0eb47db82dd07e60fdc2168c951f6e0b740598b6f041e082c25d83ad0042004c1ca8fbd1bd63f04159801d00260c8417881049bd702cc5b78fbd1bd6140c7df8fc586423f027e1c239047a31f27e0c7a50ebe09dc38d4fbf856602d4059801d0026007c082832305be093c1a082330a6e16ea7dec05d00b631c462b8c4318ca198c0aa80f70e0d32560598b6f016e3254230849509653256010801307290b7602d8caf00b6017c64a80b3014a12f409b86f908ee1ea416e8ee69f7715841554fb785de1e5a7dac3150295198e09486f8800f199433184eb0bd2001c08942ef896a0bba225c40504c201dc01c844a9f5f37f47b34fa987aa145208ac2b904be0452177c2ef08e21ea202bc1c100ad38fe1948e3e80d30d9c1e5400f816a02cc1aa83488007003c00180689f030a3c7c04e578982134a63dc4fd0f490b6e2c982db1f5131861478e5685df3ed417882ee86b33c6479242ef8a021be43cb84730ee90b7602e805b18c20bbc16e86f90e8a04a47d7835918f53ed602d8fb5195e3ed47db4fb98b1238362928e0c9f6f01846d483b30a021dd27dac0b70166168c2c784b09f6704a462c4fb1820e0c7c0854faf80ba016c63082b9196d36b66d484dd1b593eb61a786550dd93eae030805d00b6346465581271a813ea602f805d052a0b4a02bc25500ad001600281f09f4f15c42ba81d8845b08cc189822c9f4b0d8c1d7839c819f09840f8403f807e033c039441988320e926efc36b07b9192e2cb85ba8c37096406385e88a530de42bb4279814a028c1b5804d005d04be097811c843b12346f341c580f614140e2805703e2087430d82790c9614a25b7c165021d120e2c285870b02297c5f18483178a12742de85b9064a0cdc28f853715622fa42bc85610aba))) (q (ReplayFast.packedGroup 6 0xf1c5d0857f0db619cc1f7837f164a337427d8bb28c33086c18983c70c3223242bf88b30afe0f1c35e86ab1fb225fc4328ba509de2e7a4bfc95509de253a464c9df13aa27742bd8e4d0a4e13bc4eb46198af2186478888b392ae2e9c432c1df1f9518662bc89c313be27542618e4d0db2149c33589d71c7a13c44d8421b862a086c30c88c88ccf15f436c866b09ae130427788e08c330c4c18a821b0cce0f1c18a861910c9223e459888f118b077c437c28f055118664378619118921be2be85a50c7a3fa44594865862a21a44a3886e8ccf21941e3888710f6220c30cc3830afa1b6c36c8c6b0ce619ac1f7823b0c31086e189821b0cce0f1c4bf46898afa1a22589c4fd170914a61bb852892ff15f44b0897f01121b6c33983ef07062f624bfcb7b12f7077c64a4667878e199a4a1c9871fb225fa1f6c6bd0d563f6210dc21b06262c4c4a1857d0db619cc1e383ed0afa1af435585a50c7a0f1c4bd8fd91fd22df42778b7892f7169431e8b7e928715f435e86ab078e250c4a3897b12f23f642778976928f15f47e849438d7a1aac1e38947128a3f642778942920b15f44824b139fce15f436d8673078e2c4c1f6c08907d92c4e2be85a50c7a2dd4156846b03be10cc5894b7f96fe3fa60ef82ac96eb119c15681df16e93f9e7f48fe6920b24347e889049fd315f46514fe78afa25ec7e889469fb3131429385069fa30e0c4e7c4c31eb126be33584d28c1f0e0c04483ee810f15f40438c6a84370f1c7e882f513ca26bc043c3830afa1b6c36c8e4d0ce619ac12e83ef0c32022404381c30c1e086a4d7c9e5078e15f44e78fd90db219ac2788f95135d3c6e78d85a49fcb105405f4fe389de280a7f0c5990ce1199e2be88f91402272c1c180890ccd3f7e00087429fbb101c3154fdb89863dd231cc32b0c71159e36d8dfd055619ec2b3845e9fb3271c4e485271c993f5e1bc84d09fab0cdc7e9c5970b792cce235843316653f462be8c6b13c93f3e5018c7714193f3628f8e4c9f97130c3094fc987e610242318451089e0f927e3c40908853f162c884ec9f8706740cc884a9f8310241f24817902e227a7dfc0bb06913a76041846306d63a727dec0e302093eee2bc857b14053ede77784bc8697031c1a5478580021e123c1c0010f051d6e000875a9f57062c1a34fa38056006c0854f9f88ce2f2a05bc021016d3e362c5832b0b593d462c3859e816f02dc1f24f4783a639ba7a0c57f1ea11b0e1948e790d8639ba796c67b0d353bfe2ca84ec9d8711ac5994eb588ce2f3a742c46b16692d16233846b168939ae0c480e90295399e06d84428c7318e47b34e539c3e1b643628e131f76167a723c46717d538be781815c9c1f19ec22f4deb89823d626eac5890a4a16aa6e5c44909820a3c75b4bb1976214945d44db59c260ab26c0c5230a4e2d425d5c5230a4e2eaa6bec499171931ee2348c7a9acf11c458e4d5b9bf215da694c4c31a523e526abcec5027534ee77f81d31cf534a61cb850a9a3f14845d74ab186522ac2689c329157117ee2fd8b5699cb373c65c4cdd8afe328a66cc6970d5133562bc857d13b932e62928f3c994b060405f4ca39c3e1b1473c4ca180021cca64acdfd0559205e0cd881684d3073c1348232991702a4053823300520522644c58f0b79321e2328467166d31ee232881e98ef15ec635c4c31e2531a6136854898cb119c4f64c4d88ca119c4e04c3b818a3b0a5aacce519a9186e03a861a8f4b0dfc7c646eb81923ad205ac0390169078629186ea806b00d40f046a380661a8a1a2c57906891e5e0c682b6825f060c097475f865638ba3a8c0d31e8d0e7e0c3839e8e5306346e5471b8a1e383a383c2691ba9000e26e80028de301dc03c8efe8ddf106c13680be8d9b131478946c983be090a344c3830ccd19c614d82ce8cc70cbc325409b81a6026a002c41504da14442a3400380060012310c04b021918661c18f328c2f0e0c33846058bf62d542908b5a8bf714942918b4e8beb2eb41c18b8280cb00cc03245f38082038409881068bcf113c2484545831a043a2a1c5770d5e1416265802e89b3139c20c444d81ae39aa1d0c1cf089901960618f2d00c90d761a38e8506810b0e26683d30a290746041805d05960b0c0e8857706f200ba0e3c1c703fd0d562a180bd0a89050e2fd81428087010c1e1807285bb161416e42ef851e376216ec4c11f3e167a067c4dd019d0ade246814a84cb01d403d8cdc84b711642bb424b8ada15d416b4249863207ac10a417f82fe044a0dac27706a504560cb827c816b08f404740518432370a007c52506563cf2000c00f0002096c12440018492000408a8061001e02d4059805f00ba016c1d98d8d1a3235b4065817f025609542fa8e530df2085415b8d99027606d41a0831306a9000608a800f075a02dc052806100be017402d8265193a32ac6468c5908060ebc12a817f19520924125843f0f4a0fdc62282ef07ce02cc052801d002605a4000835d036d00063788051024a06d43af827704f617ac00085c684cb0924007825b892e0b72125c02100263e82124c3ad016e029422187970a9a11c463d87a8822b003c13a8497075a02dc05a80b3014a018402f805d022a083c2ad8443097a06540b483611bde06dc12283130492092c0928eef076634646b68d5b1b0233b469680350382096c06186210be6) (q (ReplayFast.packedGroup 6 0x8601083cd9f92021a010c087089e124420483df005a008400d8e9c816f1aa434784de810f13f404380b7062627645d98cdd176a3e6c7ea83cc87c315fc78d42dd8656378a0adc5271fb2392c79e40b789fa13c433b808702b60c4c7cd83e1078e02dc28f82dc816f102405b43e187c214cc2c0857f1cfe2e622e6c5cd0b3d19de344808709e219dc5dd857f078e393429384f3175919de043867709e11a2604384f1174e33745d2467789e615fc3378cdd175d19be2c28e7e89e32744043c4fd02b619dc0ad84f11f363f54043887b0afa19bc3448c2514fa372c601468989e2021c3378fd51f36391c605868914e119be3378c1a90f728045068a070d122652043c15b0cee021a17fc449178d021e2788fd51f360f1c043858f0b72147c17f857d1c9a15f436985a50d4a18f42838f67098a29d217fc58f0b72147c2ce8f9b0afa0f1c464408790f6056c278808708123f547cd857d078e02dc28f8e4d116a23e205bc0b7010616fc19c82fe90f70c3c27883131faa3e6c1e3831509fe22ec643888090e70e0c1c08b168cef102433b486b8a4e16242d5486583fa3f8233bc42d07c119be2338c088ad30e0c33b4567811205721e6c95113b22e845d48a4d1766077c2c68e76872f15f42b3415b90ca0f340ad8fd51f360c4c447857f121e147c7ea8f9b078e15a464483030922111c435828f10e60e5c5cf84c50cdd21ce4a6894f098619be2c6866e90d70f1c4838397149115a61e382dd85ba15a23dcc145067612442e8c56d0b790b762bf839705ba2e7a1cbc4c303be141c1cb8f548ad325344aa894f0986186477d8506879b056c432890f0a3e3e6c1e389d913ae131428386a90d8e3e6c4eb861909fa27720adc865062a3f547cd831302b60f34443887311ba23844418894879b243c28f8315078e15f47cd8e4d0afa236c16ec4c50ba1056e432808706260b741e3830f02b63f541e680830ad213f47cd87b903be2414612887b14f91ee64c0842d122915a6487853510d61ee460d8c8905ff0cec21880be82b715f4487851f1faa3e6c4768c8905fe0c0c248844702b615a2337ccd90a0d15a67268aff1f02289a0adcfd51f3615f4726815b0cde25dc4868635098a0a3c2c6856891f3305453b84c511f23d9a476c57d1c9a23b2487c5bf0b7215b4181849091db15f44888faf14ed0b767cd88ed1402281c27e8a0d05ba0e0427f89bc91db15f47cd83c711da16742c785b90a3e232672688c891db0c3c7ea8f9b078e10b445dc8bb1356119c4d448bb917615f436c866b1c3e1b1432788ed13fa280c5048fcf033a3c9411b835291db167c2c2846713f522ee47e88f511ee1a2447648858d8a18dc15485651ba5219627e831309e2221443289d091173da41564865972a15fc4a48cdd10ca2e92442c9df176a255c4598ba690ef1664169487188d62cb2333c0b9036d13ee3358f9489e322ec278831310e221dc18a888710e623940ef8667070213ec4554877862a2372438c8bb09e20c4c4878315078e221443881df0afa3f2a438c57d10ea21dc726852709de21c2442c57d1112222c726852709de2212487c31509fa237a278c08709e2243c27e8bea922b119c4b9490f88ce10b45e7486b88d610ac5a444f18626021c435857d078e22ec4a3897f0db21af4709866b0d563fa42788f67122a3f64277890e92ff251c2be83c70db21af470986ab1ece29dc53c8fd909de29d24a3c57d078e251c36c8e13061e25fc7f484fd125525fe2be86bd0d561b64335829b02b613f427849438702117a278c94309e23e5449d4947928e0c3c27e8b02928f0a6c1e3894702b715f42d286030db2384c15682ab0aca3c4c10b823b046e056c6f1813d064a0c324a3c4fd12f1244621688b49177021c435857d1ca522d62be84671f5e29ba435c86b13d1224e13a8de285130a2474a486b878e21ac449857d1c9a1b6433588b509e23e5427789c0916b22d42938a0909f63e544dd48b589fa2842449c467085a278a435c57d078e281435e86ab1fb227fc7f1859d085a280c23389f890d3077c262886e8437163c2dc40878626086c0438fd51f3621a4435888f92a22ea45268ba11107077c43dc4c110df3dac437486b8afe3f541e3886b10f615fc72686d90a3e384c2dc858f14a223144aa487b9f360f1c5cf88bb174921ae2bf8f9b10d61b6472686c70a3e16e42c0859e90d72e7c524858d1e1d21a610d80871faa3e6c1e389d913aa275c4c7857b0d1221ac4ee46898b1a0fbe2bd8e7e810f0c4c10d83151faa3e6c04383ef0d1222d443988e1112a23741c181df09820a3c78c84d68d133f5418a86890afa1b644a38e13111e21a2344c57d1f5e224a1f7c57d062a21ec4438fd11105021e10d8fd50626021c1f789050afa0f1c4bf8b131bfa3d9c48880890d1125fe27e8c1a920b2ccc75a43ef8626086c0438fd507dd23e67ce863a9173077c484466f9ece24321f7c57d0b4a18f47b389051fd22962043cf9b078e021c4e588f91402281c1c1808909820fbc4d7866e810f3e6c17a83c7010e15f47cd88b9128e23264ff8a031177131435e858f0d5616e428f8506917327344e3886b8b1e3f342dc40878afa387c362886b010e18644ff486b939218662c2859e84370c54189821b0c3221f443588b9117622ce2bf88648c330c4c10d861912a22d9c0448bb513b2) (ReplayFast.packedGroup 6 0x5c803500985260bea30fc18d029104860c881208387070c11b861ea00f00ac1c942a5805a00ac15286ae807f140401f4fad81d23eb2085c04102151046208837107551f4e803819f033a1f4a803c8110336226a802c3d50929400e24e84908937126c204848e9c2b38540ac45ab8b0a149c2d543798ae2124424a83791401400610b85188fc3104c1ee47dda0021f8423387dc92eb25544ba84690fd1400623a846f1295389e71389648d6b153c35a84d29fff2ebc3624ffd9b8e118a7fdc443079e0fe2296c4090a5a1452730c18100fe036c7304ff9830205220b0c1610302052400e8ece9fef058c0a54fa588063e9274bc0d700b6064c74b4ff587fa0d9c1ce4edf876a0fa476f41d7845e08ac0eb85148dd712dc0bb86ea9fe703a43cb4c698a2231a27f8c0d308120fd404b801b07b93fbe29585169e0b131c7824fed9b3e13746cc40cf880a07040674fbb83be3c92175c2eb02753cbe797859e9b9b15cc2b582d28127024c1fc40b5818e02d246dc57f1f7504be070812e8c23164c6e642ef8afe0bba1a5c0590695001e02a8006819f137430880ce86a7387c36c864f1c26236c1a94e1d8b1e38727f5c04100e515062ca85410b750e4602683909fd3036c7394fe782b2385473e4f099e12167a199c333066202fa328c6511945152605c80bb0a913f8e28b870709d93f8603e808307f13f5603f808309293f4608c82d29f9f15cc2b582d09bfb07d40ec477988ee1de26d1c5831bf91fce19487f2939f064c1a349c7938e273a587c04d02152a065408b0e9af70a5478f423f843208fa6a8cadd08d62b2a0adc3c902b5337e6cb8da30b5236925aacb551af6337c11e8d509f3b020c7ce450b8432142a4cbc327132d098e131822e9f9b098c13385169f97098c1154fc184320be253ac0a714e93eb60c4811c9ab33624674823d1ab13e761b5802e9f0f0dac550c40907b92a467c38a9108d62a827c3c4671f0d3bb61bb83dc94570b4c77682ce879b0f345e349c7938e11c45154cd9814e336266ac57f19a92a0656383271501328e19483509463328c5e34a2b945628c42338a389e5b16647aa85769df73bec79649518652284a4a7c951129d3e1e2388a8c81db0b4c07685769f0302a405383469ef3146c297822a85330a5c14c802e9eab0a747aa4f6b927625d423289549ed3064409d4f55853e00ba79ec40d0879071613081c49e5b2a2c1968a289e370b4c78d82ce9afb35f45c74f1b84d6063c1a34f199582149c55e4e959d2a2bb2789c575059d2b3e194832b142d273e4e78a509393272456a8ae108ca2bf24e4c9c908d6119c5674c7b8b1229ea5bfc32905f1203e193880e950b2dfc41b4a1198f62842510ca85065a288277dc32b06522872761c0e501ce15da75ac0ab017606f2756c185068d26661948cb89317262c19689989d3b2e6c59c846d10853a5656e846f102139fe22a83de9cef2e64420846d166d392e725846b08de1f62725c92d08ee1f72723c46b08ee20ba713c94908de1f7a5cacec317292e365c6846b165538362b684629bfb16245f24de3851608526e9c26304290d2605480a70691372e03982149b6b0da41d345078986141a6b3c4970ebd33762248ae496370e0c58d490584ee241266cc0ab09651b8619586e119712c6e1c08b1a994711245cc4c878a423022342c42f083e02fa243c685090d141623a8838899313242824887910e00ba635c467129127e614789f8989b0c947114c0b83ca07a401746238c46193a604c57b1c3e1b4c7e586b30d4a154411b88f897b311bc41b4b19833e388a524c38307022c62358cf790d611a7634e86950caa1acc1a78a490aa12f3e2bd8f3093f3077c4fc4baf8af6387a5d3c57b19292dfe24c883491f3130c284424383be23e41214b7b83be3e1a4bdc57f12f52dd613b866d8cda155256fc2771b8a2b7c1a746518ca20aaa599c02d08b12c5e22f8f2d1f2513ee27d86d8962715ec7e54aff8b9e3712508ca111639291e5238b2c932b265424a4adf8b9e194a53ac0bb087929ce23689b694e3147c24b821a949b09dc5264a6f8b2a16ea526c6b71bc6292628f83251c2d1ade13b86b6948f11b441b4a1188e620ba506c497064a3222504c5891661281e24b8c889403104c1ef49ff8892121a4fdc2770b9927e675682a893b3161c2c28a4a939f29cc2328a389393272456f49cb939627044fe846513b9272e4e58c4d08e226c24e5c9b708d6274a4e4c4711591271e523846b1461270e13b8f1c937b028c058844290e321c46438d67173126ee4388c8712a22e62438cb8f10e22f4a4d7c11d059926ae26285210a1126a62c38990932b104c258497f936611cc3f7497393c611d43f7495188ea11c440f494f906e11dc59642a3851e22ea150c2a1054600ba415c83d079220aa4a3cfc107f124562c38a56922302f4255490f86d60f7a0f0c3c903c1243637085aa920f160c70649059f5a16b247ccdb50c4923b628f855091c309dc2a845438b2a150a46ece2106a5236e11e82ac910b077c2c18884919309dc0ef8c60910b221473c48bb8afe389a45ac57b139d22560cc8638911f077c1f048878b32132c2bb43cd89322f4a043c579194627ba010c021079a021a440c58317910f8e2c28be6810f0f8c1b5837708c6021a43dc44f08c61a261b58677809a0e4a278c2df10c9)))) (q (q (ReplayFast.packedGroup 6 0x338a063c0c70e1d396e13685111df914ce0638e6501150da61b48e5a894b12942994fb385e237d27d1c11d0c22048a6edc13f1bb53e4629285890d613dc62d4854e89cb3c842728e689eb7103c4074f538af613046ff8e3c9863155c2df4c2b9e5e10fa474cc07027e23a2613cc31184e149c6154c318a4614946124c29985230c42908c2e8f6f1edc65343e58b2e0b3c1f282d29db715ec2be8b209c8f2e6c23788429987146c28a826d0a951ac6358854e948f149435a4a119c8e207c2378b1c92eb28445238b8e86bf05a41af81b8810b02144ba8cc29d0f0b8c6fa41279a6e34340938c8c8bfb0c9c58c4159827e066419381590bfa4022672c56d0566168a349cce50d25397609f90088dcf3b6c2338e5d0dce2592347c4c10d1d24f61bd8dea926f147c74346e789ee1b9c28089368dcf11a4373857d0a020bc46fa893d1e7714947ae46e78a021f62347c6e50dce1a54347904c9db73974496850118d62552743cf830b81397623289489a2314044974d09897e15747b8851699cf3a1c2b8900496d33acc28d4a4994922c9c1bf8b68834b05cc0d24ce19e6e13447088019020914fe2ca84a10a7e16e266bc04d1f460e52042c08512ea342411e8d1099a70dd41d14ccd803200a408346678152199a0e1ccd719ce33346788cd303863382722c403096e0e74825847895af16542de424d849a16f217bc327065a2b5a0e1c0cd069a0bdc0e146eb876a1bac72e8cc89af702ec0538eda84ab014c12a8e44935708644d545098a123d6c17c4887852a35ec443414b81c6052a5e1c0e30302052a068c0d1012f011404b4881959e288a161c02d045608c413682c28f2b0f5476b47938a5616ea365cbbd069f22047a9834f13c2161c52a85810ac216ec2c28bc10b72128c19b832f15ca07f418e82d90d9620d44ac83250af203f47988f3b09fe2e32365c29505a6256455483250af2049408e80ed098e3d245e1434f8b0a2f041a7883508ee3eca1a7c58711023d4c52a82df0b0216e425187950f2612842dd833d017e01bc1978ae50b0a2f045df81fd064a158415586370c9e0d3c13a821503b61b2a7a9c58317923d4c2988f911e753ece27c8b2a9f23147c2bc8f5c9ea716145e04f3b89062fe279bc02b003604125eccbd908de11d45c74f038106017c1378fe49df7020c2098f3697b32f4c2348b989063210477d8bd910613bee233882e9c5f15b42ba82d0816f3f6426280b6986730cc71746b589821ad21b7c36f0a293bde6218ef698ff3ecc63f46c181be1b02765c21920513a1e1ea851a9ce70fe4726c0d30129344e2be8f528ae715cc2b582ce901f09c479d480781c63fda3f9c7f3101e0cac19688068ab3099c2ac828a9a170d542a584150a3534062338adc99c70fcc21f43b986d20ee2271c0dd19c501ae035811283df0ae40f743ab89c60eaa671c2671ce53326064812d00cd001e003839c80d739440354cc587e629d2660c18f0245071620081c4957705d412b80a094f30eec72c404f8d5e013a005c00b03dd243e13684150a220f7c016822c86ef104c1bb462d82360b42272c3f3121d069e316834d02ea069a270c4e509c10ee61dc84d8944f344c5814a1b94f22c141938aba903b2074513832d1511207619583291435203e3f9880f10391fce3f9880498ff31cc0958d0095033bec540497592ea08ec11b8cc492eb330411c8d0a8fbb1f744ba45f58bea3052621c4a10a6531060618e86987f01140864ab5809a04322e3c5c7000e0036006839c8feb06b425e47f38fe61fd24a8c4c71f891e6606b8fea8f1b0cac4a8476994a62a9c1938ae28e2f2ad4531832715dd1a3600c802d072906fe34681be8e0b1c1438b476385260c9c7a4475d8f1a119c3cc474f8432193613b864c8e0b1c143b487630eba1d3c3aac219010601f4040807f0112338c66483c9027e1d5246ecf0302b11f2624b8f908f8b15ec72647c39d9614623dbcd3d024e3452328c2910ca11ece0ce88dc8f0f31043c38c3f046e310a3c3c239047631fa0f0c7c50f6e1f0c3e487b303c21e1a82ac285049d325e04180810a3531f60aa81a49883310463e823d192d414e01584550c3f125430f848ea0a313e46fd504f84e2145a826cf2509be076c0f68214a097197c33e4e939d263fd2824c1df06b107c60e0825503e101261fb8048a08f07fc10a5045832612f2821c4ff10e13c262c38f08950b2a1442150418b320b5a81fc4c70a2d40f626385370a2d40ee071879687cb0cfc08e437786ee12241f25039859e0b4c0c780ed023940de2bd8dfea06b12542a2848ea067077c36546d180321b42818c5370cc540be1d6894ea05b14dc10d405580a6015402c8c5e9d33086c74c8e16a05701342315029865a0a4c17c502787ea011404c502581c6039c2484fe9810209b47f44f138ada3c4a001c4050005151e1aa8547083616f2811c26d0465408620583a88c9b370c193864ca03f0ccc2de4f2f81b612f2558caeb15622fc22aacf2f0aa9069e0d386318c1618c27d9c12d1f65315e096812918ad314e096812918a540760148104a03700cc045501981be044a80bcec30209050606f8140a02b14e41138516a0270754115501188fe052a1b7c36f0725403e0ea85c299ef05d467b46d7876e1b5a806c03300cd313e0968129189d402e05380bb087d243e204890ea00f) (q (ReplayFast.packedGroup 6 0xc9418d81d2915f16042ca8e4f16a5224e44985ba83a722bc09f8e7b03a64022453c2910cc6224e0ef8b7b06b22d6429b8b528f0b130c6048f491bb2147c7bf45c19db6120c59a866f12a2198a241c4831639135631386991b7e135410b84bf0a2d120e76d8483167e2d045668e530d7a26d42e7831d1b8a24c2241cedb0b822a3c2418b5d16b22b542d286490f0a28e44a88b1b112622ec4e048938b2e1124538478585260c9c8068f49027e415c49d44838f0a3c3c2418b448f0b2a3c76d866f1ca625442cb844911b919be7bd8a2c8b8317045c68b408b83112476d8569165e2a3c44985970b4a1924337878516a6131c71085370a2e0f1c10b8ddd092e17041928b1b05f11e165998b4d0f0a394c4e5478588ce2d0c18f8785027e229a5a6c0011eda192c19e833f0d092cce29b8b308cdf19bc59b4b1b8b2e112414889c114e316e418f84971bb622ba4a8c51f1eb923762dc89b3092e0c7c6ed88a49127112444985a50c9223744a88d5115a925466e182171ef640f45a948dd946a388429b83c71bba125c7cc48938892130451682931d6d1ea60008ef88f3b09ac0eb8781201d033e76b80cf1fdd1a5e2c686968f0f13dc59147859a26125c059478380522cca3c0c56d1dda41bc76c477f8d6e29c46ee477d85d237d22b4cb1116563b6c5978b1d089215a23bdc4c70a6e14723bace210a051d6e1c190768e8b0e0c6f5474396522c6c5a6473b893a15c42b5848f0a1a1542399c87903be22a2278c33709e11c662c786e88df3000475946e9800212747b18f5b0aa11a3e29b8f048aa312742dc43618602146216dc00103ca302c266906a84c323845d786b284930ce429e85ba819f13343f040b38a6e3e6202fc49d0979007e0c0815f036d0076000807d187e00bc6e380138712118a000c0010636004c00e801f01660412001c261000501761b1838480b70d8c067401f803e000402e805b06c20baa00fc001063602cc000805f00b6004c00f82db04910bbe2bd88dc85cb40dc79242db8002007400982e481670c5c000408598e204ac67f40618f0e04ac0424001800201843ce84f90ee9018674087a90a023a0403080010f061dec17482e119421d0c147835903be1c6419080b3003a004c08240b380c20b7c059428d89820bba059c74500c20b9c1788f7b05461cea052ce510271018605286f90eb601842bc805f00ba016c09d81950166018483a8f0e80c301843d440b3989a0b32052c05d00b631fc05980a5024a3b9a030c75b00c20b6c2c9805d00be0b4c1468001059a0c9402d850109ee1dec399877d0af60d640ed88930429018627e8c510a021d6c02d87850b1600043c0877b00c23e3437485cf0aa209d427b868f0ef90186030805f0a3e1494291877d12a21dfa3c2cdf50a021e12628c5011fbd1dae2c885a28ecf31441d88d068eb71d6c3b385010ed51d9e3ad8e8109f21d9a83bc57b1bd541d62c3874496932d247a48934a0e73b0c2308e32994b0cdc3c94c6b98d6256a5cec07f1949171e6068b45173900266a88aec800f171c0048006999f01d403d8ccea0e315dc837c48908263bb2836c0ad06220d1a5ecc57b0afa2e92418cbd9106141ae2bb906988ae1154017506794fe2c341938ac2a0cb16ec25945398a72330a7adc5bd1eb612f2831c5930b45348605d83dc99ef37245f74cf5899e088c28b406b825601aa0bdc17b02f205cc0be8d2082f733d40b8817b1a0533d667b8cf49f6b3ed41864b798e0e39241674b6580fa093c38f46ef81021bba58acb1516ca0e045bc40038186000a830c0a70176110a82fc499167139a60108e689ed73dac373846b08ce24ca82ec46b1291413e135904e9c0b13341ed851c985301c42814357830a0d5c0db4c279c0a04e24a5c0dd08851b9e4a586e712a519866138c2880d301a43308ff4a0b7253c4208b3708e62f4a82cc57b0b49415e19088cc9c7b130471e50538446133c6fe4d238b2e12742de4a7380de08522a0c33d0a811fc666984ec8b5f162424c85ae8c8304fc32047ed8fda348c53989d28fdb1fac3f884650fd9413609f900c9a4711cc23489b098c7348c1d98c62a0973d9c0e9900c8c830c9c320900c9ca715e47294e818af219ba54cc78d1531388629b8ef29acf0ca474046dd827e1b72651ce21194518e631c8f67032a18d425e8dcf1acd40a60c2824c9e130c9c784501b80fa093a80cc271068d3a061a88e811cf1405601181049ceb00ac00d810c8a7314e47794631827e112431846479cea1822318c647201106a6066827d0c6206a273ac5f10271385679781b70979268673e81991c29262619583291311265e4cb89a08dbb1b7473a500d864e40227fbc1990ca13f960c5824c991708cc1274269840609a41274a1b9916093a299c1550a65207640e8a1a81d703ac6604a638b0e160c53140fb81e603ec0174c7d82e231f27adc0db1eb51bae01b86ea83df097c0f74fc587a2414a770c1871dc101a61fe8068869f12d41a7455981ba1562265c4cb202939de061900c98d310546344bc382ce03420c4c15f178505460c481508093034c02440ed853e03b21f1c58307c528465088e768f73129c3dc4efd8af215fc4fb43b7876e1b8a719c04b1c6531f60628c7c9ccb0414084804d1e4104e60bc9018822304e43cc400b8be21854005811099c708e480d470f8812) (ReplayFast.packedGroup 6 0x86447c403d8f2616e43ce80ce802300f470e801085f70dec83b4011965e15ec01e80111042169431e82fb09aa27041568319127513562bd86bd0d32169431e8f0f0aba157c2c384d306f63c8427884d5061e2a3a26ac4d5131913c672989b485f70c5c01e42a98a8e16ea01ecacb007a3ecc2fe88db165e00f417d82a90db21b1c27889c1174e0c4c49d44f18c3213c459842a98db2384c3378a39138223143ca403d8f6637d401e8b4b0af6169431e82e9137e3d9c1708a36807b1ecc17d8df50552225c39988230af61b6470985a50caa0b8418988290fee00f43f54829833206d441447338efa21e45d387330626219a44bc2e905c226e41518a32905323bc7b3890290471df43d9cb3505f617f441088db1c3e26cc3278e530f6620a2410c2a9114917f618882fb95960bec6fa82f105f637d417088a910460bec2c782a9002213dc597857b0bfa20842278f211cca3b0c0719007200a33822fec5fd112d22a63be82fa90470aa417d877d002228d46fa88a5104615ec170882191521b643698e131ce22634193900d1c4604fc0cc8820931b39f44c648a993360a8c509482385c22a4c45488231676056451942fb966e2cbc15482fb114a2cd42bd8f0f1c3e16043458b2d033a389419289371eb90bee0088a3505522cbc452857b096a1b643638b370af61b4c73886191e1e157c2b086cb151e2cc409f8ddb05f6125c1928ad6946b113c801849d1f6d28be8128e648f6706643d945fd9e8217f2516c19312220d02506c0ab017606da4e5cc53139604ac67d49cb98a631b24dbc29116f5147637c851c85530c6c15449b1894616f2154c315055117f64db898d0bfa1faa154cacb166a0aa4597831f1f2e13dc4d98a8f05220c84497827703be1a5c1ac8a349263163c498821a85530c7c46d8b2f13621b6470989b3152e0a441548321127526c619089b3206624ba4d1c1f71f4d24ee49d89c08fe315c42ba87f09277077c49d415d926216e2008c011061e05724d0c301019d000600090728ddf0004377493980022e7249ac00120d524ce0009068926300047ad492d800238ca07dc00101f50a260008288924700045b4491780023bea264c0010991221e000888691bb000477b48b38002398a027c001009d138e00084e2901f000440748af80023cb2456c0011d3122ae0008ffc914f00047f448a38002398244cc0011f390a6600082988d0b0004342488d80023d52413c00118150a8600082a08a8700042a1482580023a4240fc0011e711f660008f2a8503000414047c980023b3a3c3c0011e0d02fe00080be88470004211402f800200ba3bfc0011b8d1dc62958225019e16e20aec15d15950d4e4578e2a82bb1e1c3bf80111db62cbc3b883131f661b6433586db0c0222940ae87eb0fb2077c79284f7104905760cc815d13660d4c49747b3836a1e56189893a8eff0044188877f166d1e1e18a80108eff394c4d94771862200420e9c49d200639fc2494011802213f40e9856900211dbe29583d50f2a3ea40eb856b0e3309ac3c946a79bf613b2199c52b1d4616e42b6856b0b2e12447948fee85c714ac24e85510e763a8c2b685971fde3ca48014011963a0ccc6fa833305da2cd41998df5151e0ccc76d80110b4a18f473e82e9134500460088a8f06663b6c1718a8f1db6169431e831d1cfa26ca321c2770f650b8e3218327165a28b423482e3103d190e79889331c46067c17887d880230ccc38c80108a13086428440ef81de124a199cb37166a21c40008b2f0022074c24e8f630c8610bc20f876f203e0ccc359856d0b7e1a9c786848f0a3e0f1c2838b948edf0004217841f0a9e0ccc7bb464380222a3c24e86e9097a165c0ca8d511e1228b2318c49d0dd230ac2b6849a83a721c40088b2f03a600443a1907716a617062ca86e883a719bc2cb86e88023074c27e80108ad310b443844d58f92376a0e9c1d310e1120e119902304d616ea0eec4c71fc5074e2b4842d0023074c6fa81d305da004201ec8c50fb100460e9856907ce3b6c2418b1f151a2c9c59084d513620a4400888a3064224b40ef83590f0d0046148876f0ee204fc36c86d30cd639c417d8325191213dc24b8b231bb641dc792803d03ba004226acedb063a24b45268ac88907074c76d84830b8218c43218b3b167e2b344da84d512611a5e1938c6089ab077c35b86bd1166147c26a8b3c8c87190c5a5893912f626fa321c4490c861a5c491897b13451a5e5268d108c872b4449a89b90efe1adc14886d3078e147c7388e17064a2d248008e6e8c633b6c2e086311e8226d2318c3211db617043188ad3137e22b44d0813f2096209c7438a368c633b6c318844911b918c619088a48b830c742e08b3f159a24c47938a2f064e3cc22e0c449114e170456989391e4e28dc14983270ec62d5c18f88ad027e18c480684970c8640b45a884c10d2d170644684490da639c42e0888d08920c7c3698e710526219c44c86b70efe1e146e1851f078e4004455488d8892223446ecddb115f125c4a8821a911b3c9c18f888c914f2d2c5688a4d1269224e1938e248b8304fc6ed8a0d2011120e54a8a830906266c2d2863d1ece284c1708df489070c74526891683a7120c0e98b2116520c5c4d88319206624b20e9c4831db62cbc54785c11682112418b89c105220c6449d81df115e224c4538a3903be))) (q (q (ReplayFast.packedGroup 6 0xae01583db1266187a660cf251e6630921bec37d07022df25b5c37f07022daa61acab91e9225e2431c85f101a21843f48d8510c52bf63338ded042a13e40ff47d583721f520cdc19b03322bf23eac57b0faa30d2650c0b9014e313251ec77f147932762b88c970efd17ee2fd8d9e98ab343c1d98c5499270d5417c8c91950219846cf46138c2622da63dc3b11a8131c6805843f017a08ac28e4c6190f6266a309ca9d14862dcc0ac8ada883315ec30943a5874a106472f80bd1369314e7bc851486df22647bc836e971700ac5c54c518172029c1454c4d8516411a61fc517182f1c1c10a4c0f87b6266a606c75d0f59302e1158a3e981314946e84b8b87b6187a2c5c8631cda162c63d4b01899a2d6c701854a87a70f4c28d49958a422c024c3c995092123ae4c388eb168a1ccc5c54bd987062eda5d3cba7184511a65db886108d230321e6c3cd17e524fe1bf8381127d2ea64de86f8974f237c5ff8ab90dba29da302c60514f901ae06f806a973b103421f4b7b9bbe330a5b4ce4b12aa11b43f44b6780560e525b2c3c70f4913a627482148c0b30bc60d88e51582300c2bd86dc8bf718142fd4b5f825634325aecc93075e324228ec43f081e22cc058851c947f342c28b498d931a28fa5adc5170a32020c37c4b59809a0e525a3cd4f19b608ec6b14b2b9b1a362c1d88c9c964f2e545f54aa38056006c083478d8f1a2cac82f8b468c0b1814593483b881a12f235fcebd1e6a086a284c6bf024216f2262c83b0fbe1fe440484c50a4214224a6caa3043225325a2c863181e066c4754b279b022d7a3bcc21912a917ee2fd8b5a8b8f2d142e38b268df71de437d4b5788ee20e20a4c9b10b2e2d4c24e855101de10541ef81d3005605225a9c3371a452d462cb8550969b26c42a08684915f3c7c26488ae969710bc04a4b059ef62c6a54aca991e1d0be678782f9065e2a6249bc325126d2a4e4d9846b13a12a265498b2e92ef37144bb492999ba2b7244fc48d031a395217ec37b11690be67bd8e53132104f644f8a89152a24a414982f905fa2c14192813d027e2bcc801849d0ba1003e60c8c11001e3072592cba916ce38f45924a2d945a041a57dc22d06192ab64ae80511559205e2ce85028fab1f547e1881715f52d261d3837308c52aee0618aba968702045b24b418186338a51dc46114750d7e09b835e967f036c77042c180ee333a12ac57917b103ae16080ea8197032c12a40b78a4e02da55dc03b1dbd0d2e01c834a943f033455d41a7819a069a46bca1f17c91f5644f87d5033e235a237ca9f08de202259ec4b31c292cb623b883c9653006c048804d128d2a6e0fb81d8865f0c7419749bf93360f7c05d810f137d1e162ca87848a8711842a1432f89e60cba51eca1708c526361c08a3c89f70e041bf8a9a818f01d4063432f862e0cbc594898d165a03f427c8bdb0af200445ca84fb172d171e2ce85c696772c4c5ca4b29931a0a542cc82d9161f07f41678ebb05a526361978b0f1e1d1e16264898c865f0cbc3c28b29062e2cb614a859905b207f416782d3031e2cb41888e8302620852596c0f905b216640fe829f052a0b3c59984c905a6063c413837506222cb2599c0af20d92cb680c84ec96432c8459c4b298f0a0cbc27c831706220a542cc82d903fa0b3c169818f1d063e0415a82d91fd60852590c46b17350cbe27c85950f0a07f459080fd052a0b64167832f002215e46a889c320b92c862ca8785052a0b640fe82d315c703841f2478586221e12531c44f093a400c7f285bc922b40a42de44759e1e161c48a84750ff1285e1c388668f0b15e4787855f0ac2161c531890914ba29643c28a168a0b14145e54aa7976a2a9c571805112ad126e7908f23089e126c4cd838707bd2c7e01583de95ab04ec56a8cc0963b2e5c237883e9637295c2338a4493a72c7458d89d2963b119c4e84b1b88ce278a587c58714bd2c062918c1695ab038409d4ad39a2a04ac6534ad19736119c5ea4acd9f3e2e4254cc58515312b265e084991799142614985089533161c52d4a978526086409f82fc91d323a4562492992522c047658a88952b24a4580821915112a4e2358b90922302e44884a8d8b2e26c446e4a838b0a279a316c33f0c5929c629d83dc85af165c16b81f90551293619e85350c9528ee0738b0e8b8f11c42e3433582360cd41664a399a022b9a51bca751c7528ce2188421017d06ee05580bb037528b67088ec29363165c19f89b0943f2e4c237883a942711d441d49c1867e10924dfc5e70826266a4dccce1202d26d60eb85189337113c81a498d8efe15da49dc33f067a1092481c44f0aed10de815802e884b109421b80be91f30cf405f48ef88aa115c1ef8ff90925219e081886681f723bc231838901f523be22880fa918b12c40c68494915311dc59c48a58816334a44bc193017d221e2a087f690f3038c0a743ed87920fb2433c0f5005d20a625e849f0845208e2cc81fd05be0a7c07c8886853f0a7c7e84821897a128c21147f78a8e108a3f5c0e105a519be3378b368f670f6c28a478d9656126459642f78f1a287c3c682f715051e3654c83270f1a28ea353c6a71de51e760ea82308f2b0674399c089186518662bd8f588bfb3e6c5168e428023004427e84f189e22cda2a3c4a30fe913c600885791c3e1b1430c84f31661121e2438f6089ab) (ReplayFast.packedGroup 6 0xc5c2cd81f709f603c407c84290892009401684cf039e330c2bb84e107ba122428b87f5044e108a27dc2551d6233346508afd1c2a31fc24b87f3183e162a0fbc2b105ee0c741888317020603d423184490ae207da035c31706220d0c17b8c93001e01ac27d8071106113ee17b859b00d60ad4158831d06220c5c41880f101f2112401684cf039e15dc6618df909c23ea47a28c3e80d7003c1d6831706220c7c07e8f2103723ac443c83c5068605ec2548c7f0fe62a146a48d1d1a6232dc064806a88932c04224437d899e2c0217bc4f9001d041e7e6828a8057040c455400f856a003c18b831105ee00ac1a185b1001e0c74083831706220bdc0158343063e24bc5d485a30ad615bc22481f7839e330c27084fa824737bc10a400f856a048c083802b06fa0dec18b831106860c7418f81f70b8a0e3c5ac87170586220400788b51bd62f822e2c31106f60d0c07e85fb1d621c5c56988390af637fc225cf931cae21620fbc31d0622112c0fb838e88970c7418f8311062e03f42fd85a30ad6112c3338a3f1bde305a225c4bd081a330c25683f310f50df6015837d06aa048c18b831106860c7418f87170c9a1714703902101ae12f41038545081a10fc1f3844a8c9b0c5c188802b0e2e0d0c81081fb83f636bc1d98cb28a1b3da46ab4065989a01921bec123020e00ac18b831106860c7418f82b10e2e19342e28e0706fa381c2e28e5f0a1a035c204843f097a0f9c10385450897112c1d78d98889736bc6d88d5d19de34bc6ba8d4500b2112a286c08300822ed428684cb00e603c401783d318e1193632686dd0a321c1c6e981d68dbb30d420784cf1985193627084fb0ad6168a302c0dd042913ee28b870719a513862868c35099731a468581f303b107de5dd8b58820f140c015c4f70cde0ad427b802b05f213ec083838f06f6095418f831116b23f1430288b5174d041e0fb812309ee13ec18b831100560be4540831d06860c7c08385c51c0e0df61fc80d7173a12f2083c2b109ee0c74188831f020e03e472683f918f5041e6668231020e01141fc8293189a2da2083cccd0462041c07080e715a6138443141f7863a0c7c2658083078e13ec18b812309ee0c4401582f915020d0c15880411c0e1e6420480d7097a03c421f837709921b747e2802f03ee07642708217164e367c1be8d2917b9132e04183c709f60c5c27b831100560be418e831f0562132c07880f90992193436e8fc5005e07dc0ec826304291b7612a8605174e31dc36d87790cf60bfc4a1464d84aa285409e44cb85f22a041a184ca89f700ac27b831709f617ee07e879889f70c4417c8a81068603f4265ceb104df2b4c420402b856a00aa0fdc3b5075e32d2015c5fb062e0c4427b866f098e3b241a1831d063e288401583e707a62d640fd80f101f200bc26581f7155a08542e285f31c0e3e3c1fc887902f637ec6cc83af1aba33bc6ba834b1b2107ee263879919c207ec3838aad04dd00ae18b831109ee19bc2fd8a2106860e3c41e8d97063e0c4418b831d09ee19bc07c80f1056209542638ec9052600ac0fb81d9042e2a241bf8a4909f624fc1c0898d0c9a2b62015c02f00562a241bf84fb070226344588b6d0dba2d8a41ec5fb09ee28422fdc0fd056a040c188831d056217ec0fb84cb062e2ab43dbc799042917ee2638ec90efe138428b870704563f2c0548dca82470ad409145b186aa17ea274cab9043225e2262c393200e22642668bb6889330d460585171f9a305a137c4e90a2d048e667826f0622131421d831706860c7418f871702460dec5ac8fc5058616c444086d91c32117c2248bc11bd62efa091c7b708760c7418f81230b8a01bc7e383f882470c7c18e87b701f203c421d9061024639341fc84091cce04ea3dbc4c512e909be262843b137a0c4418e831f12ea03c407c86f904de17140378ffb07a62d62137cccf062e0c74262897501f203c413789bd0df208546288fcd024637bc09d44c5999e0c5c1888343063a0c7c07e810301ea06e47588ce30f3233943db883d098a20fa672c7f31d6206e463f4ce3937a1be41378ce18f32334e10a8fcd15592ea62e28cd284df37045d48b5b04de28fa667c4f7199d3376672846299a708446ac4b018df22c040408b5a999f21c407e905a839f02f40558a3f0516073c10a4bab97562a7263dc2931b2d31ce6398c7b1a7d1d9e3b38d0499230be41a18c90989b360c6ae823b19dd30de7e58214986b2ed46124c1f91ae2c747238525183d30965538c4d04de085260fc3451c8d2ec605e8fbe97572b6c521894500a22e12563cf19158d2e8645a8c248ef32ecc3bc8aa48b630d0c44085b1129b2e845d58bb08b63387c2d286e50c9225346be85b0977713341e9c2c307a52ede66180bd18152ed605480ab0a952c061aa86f90a1e02bc5804ba59c3e38043728b24959f13346294aa784ce0a2a4a6caa714a522062bd894c8e2f1c5c440832d159e2a1a5d0cbb91a3e2ed20d9c06f036604ea556c0dd051501966598cef1e8601921becbb70a462eea149cb6b06fa2e9209ec2f915020a4a007ce1f0b4a1b943248a59027a2ab40074b259572307c5818c2313323052439c57b0db22c4c700866b10e62c92510ca8108d61da250ac66f05f22dac45a8bea8ed31da45108329065628524a6c57d186e25345d04293957229dc60d82931869)) (q (ReplayFast.packedGroup 6 0xdf464b883d062e02bc18f8295089e3c8430f825b18c20dec26581f516b6089c3f8850520ee119e5098bcc81db03b418b80af074e0acc03f831f052a165c2bc8311020603d43bc8a2b03ea0e241f187050f4e3d346e2854f0e46148439043e381ea040c01786af00550cbe07a874484b73d7c607886681db0c5c05783a7056601fc18f8597052a15e408180f50e8a020404180ad0a32146c16a8571097e0b442318e8906f638547ac8504815f03f403fc3a7056601fc18b832f03fa166426380ed052a0b3c1928877031e167418f80af1666082441384f906ea2c8426184ed0b06147c3584209852a0b3c18b83111d0622c2057c4c703fa166429b8eff09f20dd41d1853f10e101fe18b825b00fe0c44104407f86220c5c057825b063e01fc237846707c6205a261ce85172d0f8e21483e288df15e439d8ae887c70f8c2bc846f098613044be89c3160d0f8e1f185791c3e1b4c372868317c6142c5f48527156216b2285cc2d180e2ee447489ff171111be2bc846f0db23d74335894d0a4614947ba8b8088df15e44b389c315dd01fe15a807e87af2cec544407f874e096c05780f9063e0c5c2ce8295056615e4078846f07ae01fc04187b10e161d743d08493092e140c214890717b61e243c786170e4d11be0fa894304c731441318e830ae607621ebc579126600bc30f8fc5078e0f5c48e846f0a161cee5ed8bdf1c3e1acc372873b12ed11be2bc8d5100e210d423781f9042a09d478e8aea8a1724742bc86d90cd6142c5ca8b211f261f142918a488a1715e436986a51c3e1b94038843508de02e40fc8b6f042a124413a84971e3a2f8c28589851c7e247a285c4c10a1638fc4358abe8a1730b42858ac488df02fc0d6882884b721e418883a70b2e03c414a80af08de240c012802709a2096a481c3a7052a0acc18b833d0b3a2474306c7f70a050cf62cb833d03f20b3a237c3a7063e0c5c05785790c1a240a057c311015d08262ce8e4708de3a547138b1d11ae26642928208815f02bc1f18f0e88cf0f8c2bc8ad108ce2b3451c8dc9175e0ca43728cb9159239b24c6c1f91f9a250e6148214927f01c421a8de2923b15e4481ca391b92270c63548d9926a07d478d81d8815f02bc43cc3a7052a0acc18b85970b3a20c474a8e27163a235c4d8858505aa0b4419289fa8833165c3748830815f0acc1d380f90b3a21e405781e501e2076c2cb829511b2009c22c8577097e10643cd48d98b2e2202057c0f9063e0a5418b80f10b2e02bc145c6f911021e0c2bb40af8af2020404180a3015e2d6c28d828b0a3e12fc45881ed0f42161426f869f8d3e1b4a458c2d3115717cc10a48818df200bc29485150a3614f4115487981f20c7c2cb8295000a21c4606887301e20b6a439c07101f20a5418b80f10df224d40fa8cd290c716640fe832f098e03f481c438987121344017857708c23f8241ec0fd052a0f4c43381f52072140c2b68e288fe3113c2318de9105237b410a438987121dee2948e728ef3165c481899b07ca07d47eb47458b2e1be42bb903903ea1dfa1d2cf5f07491cee4cc852511c2247236ec4c109bd1a9e20d8cc2800b0014306464d89f21fc2306cd23136212745a8833d1dea03ba2e3c5711fa900162cb8295136212745a88f630e7603bc49a800503ca37f21d3c311074d171601a8317093a017c3748f2f0b16199c506856d1272400a1d3c317006a0be41d38445152916c62bc8f7b0db23c3c335855d0b0a276426983831481162e01a849d0dd21fd42b6810f200511d62b68eef200511162ca8537098e3e64537858b094613b41a084f91bf609ac3bd43a7874e0c5c2ce831109f211d45488f6b0b8e271c22289c88b171c1c81e43a7862e0c4423a8a9914722c6c6e48c6b074e119e54f8467155511d607e847489f70e2c2814101889e040481a44e1889e2e2c7af80350b2a131c481829710cd122651e850283bb165429b81dd1de500f6295803c888b161c1d3c32713f5077682881dc833f067c0cc88d882b7306c5be8c151846056c5ff43a58df2240a0cdc81b0336228217bc57b0dc109be5858c871255082622288e083ef2c243a28ada839f066443a413d827a04b40948c5a827b31d40958d0280db131c353406b821e179a01ac2b3001f003c27f800f074e10b418b8311001e09bc27e83a50cde0d0c1c781f7006a073c036800f074e13f4035859b0aae0ac40788e0716b612f404086f920e2145201ac00f074e10b4035831706220c7c18e800f039e09bc27e83a504aa19bc0928343054e0e3c04d82f705f20a4c09e8cef19663b4c2ea85e10c1a00d46c88ba110e63d4c05a40358412080c1318d5d1aea313401a42f786220c5c1a1831d001e09bc27e83a50cde01ac1c782f703f51126703842d097a0a4c1c7854519de3d0c46643a7801e13f41378870874b288433742f79cbe0e940168ace84df03f40e741f785f231ea0e7c00f09fe003c27e800f00d6073c82d82b1009a166c3578fa0839f003c27f800f09fa1e6418b83110cde0c7c0e78aa300d60d0c51083a703f5073e07a811f19ba0c5c188800f09fe0d0c0e782f915021e6413741cf801e13fc3cc806b19ba0c5c188800f09fe19bc1a1831d0e2e118c0fd8451074901ae279800f801e0efc007850105ee01ac1aa831706223242035c2b5001e0f1415882f700d6003c18e831f0622) (ReplayFast.packedGroup 6 0x7841598027062e37d412a8bdd0e9e2e6430986db05fe0e0c70741e185660c74013831701ea040c0f08597067a1d1401e8081014602b417785010a390bbe38687030eb21db43df87b503320bba0f0c2b31bea0ad407a8103062e009c26686f905660c7428d852b1fde078428a451b862e009c266831d0996026c38580f502061be418e875d110200b428d815d044e128c21185028a372d6c538851a8ebb15b428183bf08c51c2e0dc819b0e16185a3a7c82d10b61d6c41945059c46141483341f784aa07da39dca1d14ee244c5368f6114f91cce5288bb312aa014455247279bfe3302391c61710351c8617f8383119a066470d470b8c2606e44668707833e1cca37dc8cd0d6306640448cbf025630f2341c05f093a283447781d3091e2c7c7fc46418ad63fba30fc1991199187643a88e511c6321c46f46178fd220b43eb87951099066e0dc819a82b3237c5818a7717fe056455c45c789460d022e2d077174108be333822f00c109be5868b0304de2c222d9cdd71c9216ea2d8c8df03322ffc46f8ab90c8229da2d5c80d10c21fa4401881b0e9e217a2c1c027062e2fbc2c1857b17b9066e0cd892a839f3cc40e78e228b072bb470f86b31b8a25920fbcb0303ee2b82285cf310a161412291c51f04c1142e0cf83ec8a0b16947118655036a24841938912899b1c3438187590e961db40ac87b48337228456d819b0e65132e49589210fd2244c43a815912e111ae13585be88cf171441843dd8a2e146426683dc829b05340c5818d0b7909ae2e1826b068200b469043ed901a0c9c40141cf839e1fa2013c31d004d0f9676685b887af03e42c143a7928e0114726435d86ba33645ce43898fea21c21aecc2b0176385203fc5b30fc21452013c07f09e60c4401341e9805e209c0fa80ec804f01fc01381e909fe10b407e894e8587040c07a838883d301fc013859d073d03b62ad8214804f01fc01380fd03d20d7421980ed058615b4231837b0af237ac45a8b2d169d0d7601380fd08ce14142bc82c30ada24f423142c38586009c15980f501fa0a5451582c303ea0a5403f83e309fe1bea013c1e9004e076c03f84ff07ad03be2cb83e51c2240e2013c07f09fe07a4013859d06ba03bc508435d8af22a245908b8d172a0e9c35e88b50d320d741f68b1081df07a418f802700fe13fc2658a8916422e5407783a788d62d847a98b9281df15e436986bd116a373c352869906ba16ac7ec8497078e1fd4077435d962a3f6c5914283966624cc261402785860a54159831f03d201fc18b859d09fe28442cb80270ab622c2013c59709fe29340fa8207050626c40a488dd004e0b162688d5a8507155c51b864b058a04ea0f4c2b5074e142c16182b3062207a403f831706ba040c07a84ff0162148c0fa828285a72a8428c4209852a0c7c1698e8f041116b607a81030df20a5418f8311062e113c5c5886703ea076411385ac874f0b0c159835d01ea040c18b81e90a1602c437c829500fe0e9c01681f5207215b423184ff072516b626189af059a064477885e6874f0b0c159835d01ea040c18b81e90a1602c437c807f0622327401783a718a5160e2b884c31f9e3bc4745849086bb142c1ae807e8a1701fc2ce80fd073e142a2b9c0271fc210ac1ca45238df20f4c017450b83d20acc188831700fe0b0c14a831f01f203f4078811b0a1600b42678aa11e29142e159831100fe0b0c18f80f901fa03c427dc4c50aae2d6a265c59d10e1131638385c31f9622ac166411b884a1be446c856d206a0f6c1ec802f03ea076411384c3059a17cc08d82890429130e7d589cf092110962e38c96882700bc1ed8922865f2d6c04086f90f6600ba0f4c07f05860a5415983110b2e29342958f570f2616e419f832f03ca07a444084250f520044100829f205d0cbe03f8f5705660b0c1888295063e075c2098103065d104e2cb8793067e14ac2dc8f57149a1674666822b1dae104c05f843909fe26ea0ebc5970f263d5c2958a4d06220a5418b80f901fa03c45ad88810e0e403c0eb802d015e1162161c2b505850e9e1b5846285870b0c03f803505f214ac159831106ba040c07a8b5b0e0e13fc141c55b0f6d0786383852b09fe1edc1418fcb005a07821aec59d09fe2842161c0fd00fe00d418b82f90a561674188835d05860064014802d099e2d6c28a822703c20e7e27f8568858701fc17c8311006a3d5c29580f901e22d6c01782c309fe16c4544435d806a0c5c171904285f700d40f28317063e096c17d803d0ad63fbc1ad85c301723a8c106839f1aad0bee295842d08420bec7f7856b0f2618742dc42fb86b6170c05c84ab1d45096e0f2825b07b62b3a12dcf5701e2209a0f0c7e107ba16fc05d835c815f3d5c19983d9094e0a2453980be80ff0acc1d3829500fe218c15a80ae81db2d5c59740b1815a2ccc64b811d1f9d02be18b80af074e0acc03f831f0b3a03b414a831101ea096c25f8263098602b405886fb166604742598e2f1c2a118c714850505f60782131c1f504c628ac28182150ada0f0e1e184628987167403f802b142e140a25fc44f1e42187c1b584fb137d096e1d3807f056603d4081831101da02bc14a859d062e0df464b883d04b611be23781f5207207642b6846316f602ec78589ae88df040c07a837d192e00ac50b84c484b7167415983a700fe0c4408180f501da))))) (q (q (q (ReplayFast.packedGroup 6 0x14007801b01fa03e418b82950236140a0ebc72717b903b65088c61003501fe60d8c1509121b3200dc2b3000a003c7cb801a804b3334162401b804e006c002831701da13fc18b8027000a0acc00d807f04aa00941aa866103ae36947ae844883af00940adc37b0b8903b60ec85c5004901fe013801b063a056408180ed03ca28f418b8027000a006c07681db03b201fa076c15b09fe03f482d8027000a0acc007831d003605640ad81d701da07d401540ed81fa040c159843900e603b20ecc025166e0dfc5b841d785660014007802700360c740ac815b0da20a5407e83e306f6210418b85fb01da0b2c1638ad30b8a03ba0d9cc2f16160ca4560415b85660014007810301fa03d4013801b063a056414a83170a06098c51e410785261d0a03fc2b1004b03bc0ad401b8036140400d807f000a0c5c013802503b601be27f80ae804b006c27f82b3000a003c18b8027063a01fc12a87ad0036387c372802501f203c437c8051131a24fc1e68cf717e637545f2402584aa387c37286b303ee2fcc5f788d713321494470892080370ad41598005001e0c7403f8027062e01bc00c801b01f2131479380250aae0b4a012c0251d2901be1598005001e3c9c1598005001e0c7403f8503142203c427d800f03ea0a5418b80270f5a284407886f903b2089c08385f300de0b3429687d9139e0e22083c00f005a009c3d68a1101e207a2012c35d004902be12a8e1f0d7a2e9437286990bea3c94592407f80fe13fc1598005001e03f408180f5062e02c437c807f015e079451e40af81fa03d4159800f063a0a5418b846e80ff0acc002800f062e0a5407a80fd020602c437c807f207215dc0fa8c9c80ff0acc002800f063a01fc081831701fa03d405886f90ada02bc1b7846281df289c61140af8da2118a03fc00502060c5c159800f01fa03d405886f9001e0a5418e80512072164c281405183ea07e4605402584aa11a470f87dd0d663712002c2b31bea0c7407780fd004a410c012800501de03f41598027062e014414a833d02920564546405189fe0044028849d084e10640e9405185262bb45ee8b9905fe117c33c86750d3239c45d58e3d04d50096013800501de03f4012825519ee2f947ae852117d5009600280ef0566009c0128295067a05240ac860c804b001407780fd004e0c5c2c58050800b0c7400240098a560f943c940058efa03bc07c82b300120094002807f04b6075a03fc597052a03c407e80f90566009c438822f05b621ca012c00901de03c407c82b3062e00942958f5705f62d6c19786f91b82089c0578514804b002407780fd004e009412a86bd0d322f745f28f2503b603c407c831701fa162c03882b304aa33dc7ae851f16b637043028106804b002407780fd0c6221c2004c0ef01fa009c07880f900120a542cb822f0515002600484ff004a03bc004807101fa03e40788255004e0c5c1598aed03661b4c35e8cf71ce21a641358f251eba147c03f81db16b6370461b407f81e203f407c8317005a0a5c2678df90aee01fc5ad846b0a2909ae55e88e31802413453d4025801203bc07e8255004e0c5c15981b3004a076c13582e50be911265ec8b86886b30144738b8713062b0c044813f199509ae36d86bd0cf61a6426b85630982117c5d6402589fe03c407c831700e210d40838b5b0a7a309401287f6820f02046e086f9020d06ce5818ab911be29dc5ff84cd0dbd002601380ef01f203f4078809b062e0acc281803d0a560bec2b5851516b60f1c135800910e216fc6e08011052609542a38ec5094206cc4128215089213341f5c6db1bd619cc1f58b82899b2ae41938a7689972c0c60d8ab914ee1d8c4bc448989d2306a1c1c4150b71014612a8aed17de2e6430e86d31ce21a945d5873b00a20e0c6f58abd209a3002028cc1b157201444bc42e38d6e2592002c31705c60012117c7910f8e1e2c3ad87be820f041c10a41e1937e14a44cd40ef856637d4117883101de078422789bf01ea040c4cd802d1132118a233c1b90e451066087818b186108be07781e1062e1a0a077c2b31bea009c0f0831d01360c5c077822f09fe416a177c59705a23a2c2de422f908206e4137819f17ba15ec36988cd12ca1a946198089170e2e0c54e89ab170905663e5870d0eb21cb43c587550f6903be3be815903c20acc11782950b2e03bc0fa82c595460b12117c02702b20c5c18e8bdd10822bb426586130e422e620acc1e10566009c6fa822f063a21040ac82950b2e03bc19e89b118860b54103809b004e0c5c21c80bf036e1c14386872d0d621e2a0acc317045e13fc0088027056637d40f0831d10822bb426581590c260dfc17781db19821a6c30088cd0332159a177c317004e0acc6fa822f063a210427f84cb15da026c17785fb1bea184c2668eb10df6199c48a84a30f510bbe27f8df50ada1e643098eb109fe1bec33384630da207fc07642b18af61c9a117c31d03c20acc6fa8027062e040c15a82b105de08bc07781f5091108be6fa809b10823ac4265844d18fe199c6f6822e83c30ac40f043a59dc6385a0f0c2b31bea0e940f08419074a119c0f043a583c20c740138317013603d408183a50b1e28d40dc819b12ca185c466870716e1078615981e10a3637d4159833d0b2e0c5c01382ef04aa2f7436c866b11ae395c5b58011106220846fb815c8a37) (q (ReplayFast.packedGroup 6 0x12f2078c59705360cdc32582d7055204641368fb481df22a442140b7a0de1452059c7810a2902c64f18471136502be12b834d0351027619f88f880ff09dc2aa406b8a560cba032c33904523aba02dc2250c821dc2028c1cb1dc900d629e853b017d009e0ea8482804b04fc463401b80be11d4374400f8a563b5c28a856b00dd0016188800509ee001418b801b004a003c0138035052a16640fe8877059e063c5998347017a09c4028864d1045014614a88770b320b3c0c7811d1f5a115c4c3402780a2009c012800f01de00142278f5f1045009e00d8051052a009c002405180b60c7c18e800f089e00142ca80650f3a3d7c07a81030202014414c8fc509f221ea032c00f09c20012007c00f00b70094077400f81fa006c002800f006a0a542cc8b0e801f006c002800f052a009e0fe8ae310ed003e0128005062e17f418f8317004e003c012c01b000a0c5c01282950b3207f4167806500d6016c18f80f9053e01fc1048b3303ca24cc457407f9ec62d445a68537029101ae0328317000a00942cc8295003607f41678877031e016c07c829f00d608245998347104e1324138837509d901ae002806b09e601fa035c005004a07f400d829510ee1664167831700ca016c14f806b067a0c7c18e802712562284581876d15162be45858929027e02742438ada80ff009400d831d000a166414a81fd10ee0b3c18b806500b60a7c0358b79067a03e418f8151004e01fc04e80a30e1a1cb43ac87cb0f6a1f34771813f043209dc693409d831e1a1203fc25503fa16640ac809d115e132422c836d06e613e427681070a3e0b8c21a406b898e14dc75f8eff06e61162032c0fd00b700940028599052a006c5874025863e001401a831d004e0c5c02d85c104aa07742d28649004a24ac4508a2915162be454b8b0a804b09540ee85a50c921b6433584cb0e662acc0328f950049019652e88e5209a300a02dc0fd000a00d42ca831d062e298c01384f317ba15ec57685a50c92016c03f4051800a13242ca87850aee07944d1402b8a6e40fc0598a6f0442171a012c4f90021006e18f82af000a13cc18b802705b2006c173800f97ba0c745f7857b001d006e00284f30416009c16c831d062e0b9c03282d9006a00142ca801b063a07742d980270f5a0094231802b0ae22a6a012c005071a03d42a1401b862e009c00282d905ce00d418e853f0b2a111400d849d03a63f9456b401b8b562bb45f785b10af6016a002c01b1f2e001200dc00505d237d401a400586220c7c00d8025073e001200dc025000a03f400d4025815e0094028831d004e0c5c5f98da30cc20954035826e815f03d402884bf004a03f401380510cc20d5418b80050a0610a40dc84a9079a30e46a68b451b462432028c005062e009401a831d05b2009c05780b101e203e41be8c9700a20f4c413898d0a0601c45568214816309545f78bf311ae14944b286b715d902be002803505b20c7418b80fd01ea040c058837d1079009618e82b3016e0a5419e8597000a02bc08d815b004a3f1425282b5033603c407c819f0ae60a2401781f51161066e2cb8a2d002e013402282ef07f20cfc21888b2804b0acc05780b70b2e001408d815b052a009407880f90335067e2cb862c8337165c14a857309fe3b040cd877b005d066e01683a682b70a5400280fd01ea28ac0fa82c282370a5419e85971eae1e4c076c33f146502de07680b701df410c05740ed81fa02dc4188027015e2f7400280ed0ede056c79040ed9d6202dc05784ff05660c5c0138bdd0af606e45768ab30b4a19243cc8c7f0fae200c8268848816f02bc2168004815f0c742c1407f91ce2b0c8338a7f1cba3012037c5b30e320022032c25517de2bb402dc505039e187c1f6401b89fe10b482d400f92ca142c5764005863e0c440328501004e006c05782b3000a003c14a805b03c2019418b84ff17e6368c12a81f70cc201ae0768dd080b7009c0028065062e016c0ed806f003615b481a80af00d60dac790405b803615b481a80af078e001418e802700b6095436d86d300fe19cc3528bf317ca3f645d988e5170a183c4c0406ba06a0f7c50080bb021e124202dc005003615b481a8411078e1604013831d015e026c03283ad062e03f424d89bf0372119c016838711d6066c118819f01de01ac3ea8d451a6634e46a38cd11ba208ec02d8be5016e2602035c4c31c7202e403540ef81de06cc1948ac70f8902be15a82b3000a003c14a831d003602bc08d8065062e08240fc81d905a2075c0708295206a15dc1eb81d083b30c740fc83170986075e2b881d682370ad41598005003602bc007831d0ada40d41ec856b00ca0c5c08d81d7059a3bc407085f3092208547458191096213fc7e6893e83af13fc028411b8ad615b482784c281db0ca455940af801e113c7af80fd171603d441385ac80cb0acc002800f1f2e009c07680fd020e0954057806503b6075a032c0af01da009c07e82b3000a003c00d8107071e0c7407c809d024a0a5418b811b03ea07e41d0828303b20b445ee8ef1025e17cc1bc8065126a15dc0d98791088e2c5a0ecc56d206a0f1c5ee810704aa0faa08dc2b3000a003c013801b01da03f40838255041215b481a83c707d62f72057c0ed01e2009c002831d003603f407c83170236076c0f280af065e14bc1ad87ad0825046e07680f10566) (ReplayFast.packedGroup 6 0x197432f85dd1cee32341de8ff51ad9001e02c81131ade3c84021845b00e6001c4158834800f0eb46b780730002047c1e283bb191a35b406383fd1ae210346fb84ab1d1a110469b816f1af6343429580c91aca35cc12c8006823f01cc2548a851ae1044e021840900b23c84776846280b30efc02c40c786ce01cc72281891a6e2f0c66d4059808600041db8d6d00b201340398a75047610ec21e88b30a9a0fec2078d6f1ae6156c3a88d6519b609640c48c8d1c0e028c1068d371a1a353c0b980c68087010c6b6801314f1010e009845b00e6049c69b80431ad63c841d783631c8a047c6b8841d095605bc0c9818d03220b346928d0d01be044c2fb8681020611ea021c1271a6e116c039838b07e635bc1b38043014632341d980111c8a0acc6b840a3826237a2021c3f31ade0ff41fb826519b60e2c0938d3700b20f9c22d80011a1a068c05183b30085028e69b8d0d02e6031403980f301ee04ec10682111a9e359401c80b5047a178c2ef85eb0be2287c12981391ad2028c6b141a386ce01cc0088e451fea01a46b8866508fe103425784eb031a04e4692412780e6049c1fb838b07e6336c6b78e07032f32340c4c3b302a33a4c73b412780e635ac7908df7031204bc6b88d251a1a309c7d2411f9cb204566b6810b875e0332074c3c51919023e1dd8d6c80e701cc69b808f078a04943cc40dd8212041407384628087010c646408f991a04bc5af407380e604a4686407381c204940968c8d00820004002810b00e63aec08f8f130785022e0028108809f0014086400181a6035c66d8c8d009e3b4c0008d7301ae3234047808a81473cfc692408f876a0ecc6b583b91ad9022e2ea85e10ba6197c0008d7301ae32340698cdb0066036c69b80dd1aca0304053808f014635b406683bf1ad63e946b8811501163a7c5a0823501d104560a981551a4a038c15b40eb8f2e3492074cd4f1cb6358a051c0011ae60dc41dd84d8811f35bc7498d6d077635bc7498d6d000235cc2ab84e700222ed2027c0d701b6029c09282d5024d00060008d6b01ba359412c80d7191a014c0698cdb006601d406d8d3701820ed466485d3009e35c420381770141013e06080dd01ae034c66d80db1a6e00046b58c8d00660ed4664804f0bb2182c2ea85e10bae04b40298d65015602a40478d2502aa05c455d8b41011a022c0d1861b1ade358c1f38235069a1014837835b1ad235b418483710755023e2ea85e10ba600046b580dd1aca096406b8c8d00a6034c66d803300ea036c69b80c10146287c0508d6902e63434074808f07d235bc2468ff302a2054c5a0830b1ac5023e047808d0472054c79f8d628147029c05480a3080a10046b68d6f043a12343428e08809f176c31985d50bc2175c6b28259191a014c6a780b51d3e08f41f4815302aa09f46b78d25032e038c30d8797080e35c2000c0dd1aca096406b8c8d00a6034c66d803300ea036c69b80c10dae35b420283b31992174c2ea85db143e02842f086331ad205dc0b881731ae2349468680011a9e3a7c11e8114800303a405380a31d8a03ac164804f0d5e07340e5800109161e0a161c58f04363b342dd423f847e3d9431242b5954e0e920dec26903790ace0c88ee885631f643779064855f16a4715427987e61c3c368900704f10aa60818a80853f0ebc7d286650cfe11f214ec40d112d07962bd81e48537006480e429988fe12a214bc0ff0efd0a4e0c987d884bb3d1c73e40cd852e2cbc1498b3100222ce45048299151e0a6c12e80cd16690976194857f181103363b9877705262cc40088b3914120a64547829b019a13f459b40cd8652359c3619033068a39042e680cd02ee09742928fdc85372b2c14c8a8f05220a4c598835903be0c64497429980222ce414d8b37110a0a6214dc4fd00222ce41878acb05262cc459a852504c20a66189892e852f00144d9429585c22192149c4f7166e004459c8e790d8a00147a589b285170cdc2dd42898a7e26c42a080be850705a4191426f8c7a39f2136c2a10619087e6568caf0902319a0e4c04b0391000e6b48ca71b3233a40018d9e8393072410f415b8aca056c684426b83be3b520bfc0a9014e0d02006c5ed0cbe100c006817e84d306140c38c8884c7213c3fe832b1029096e3e9883684af382479e4017802e2d9a12ac46d129108ee0548ed0845f2cfc0ae4229817e3a6c0c28e2e844b33b462283b119d5086679b8105111a1faa104c337064507e6207854a83c715b40f141f79ada100c6b840f193622d4c07841f58332230a0f4c525183907962be857f13a9076614e81d883c715c42ba903883c31a4c72b41dd93fa31944ee41d983c6414a0ebc52b0f2616e40c98a3283a7020480d406f8ada15c403741d18d4e14520e7c0bd079e103c4da41b3922e0e0a037c06f1fdd021e00280871ca62792059c571016506a67ae868b126d063e2cb853703fa13e40364087800a021c0c7419f8b2e32920c7ce53138905662cb89b10a563d5c0c74087800a394c04381590b3a15e41bf84f10daa167c0cdc4f91505063e52687a90b7100ae347802a82b7085c5bf41598af20fbc2ae8f58829300144f7411d8982149426f411b9ca6021a083c0152029040e729800513523c3a080d02b08c6401c082400b8572002a009c45100250076022801c81f30804134400b84be002a07ac12f1d16))) (q (ReplayFast.packedGroup 6 0x3994797813711460ce42df8097006a3c0c27286210429025e06c849d0b7a16fc2b68267091e10547b1849d1272203c2e89002812b0d6427c8be4811f1354601408d854a19da03dc6ff022e1bd2039c3f11f1638f2034c58f097a019e25d891480bb01741ff84071b7501766dc84011b7900866cc83b3194d004e02e801307aa10946738519028a14bc519401389fa13fc010805d0ab6155c03387b90ad23d7c2278a33092a0ce40a3827303e6004c21b4067885a13f427f8871085a10841888e69089e00da010c05d0622020c1e88021091a01a4033801904da064c2168a3306723ba2034c0210ade0c340c985b5085a3ba2033c4f31fae0c44010837707a2020c2bb82a100ce0e347904067885a13f4821405d80ba0f541e8806706ee0c1427980690aee07542684069862601741ea830700ce0ddc18084fd09fe13cc034900307e63c84438406987aa10b41d08ee90b36064416682df1f9220c2033c311004101761808307092a113c22a806707f210b42158421072a006402e406786260c5418383010862025400c842d084201762ab84950ae215b42498fa90b7608b405c84b080b32934076864a80a704ac637404f824a25d2021c787007712742a882710b7900de46284a88067226428a400d88fe12b2000c0011ada102c00683a3000235b4027803306e6118c01d400d8002023a003c041026a00140824001809e35ac0198007096a01cc1d7804308b6118c07380011a1a11e433e865f0bda00347fa81391ae203ac6b74001800e010c027846301ce3c8422d8d6b06c60ebc01984b500e600040978e6b1a6e34947228d711d1604c464680370192019c2ea85d90cb6182c02e8c7d07ce031a021c043009e35ac1d7800708520332021c03300e6000404b8cdb008635bc0298d0d0be6065a029c0431ade0ff40008033012e336c0278d6b07d20ebc00384b500e63b1c034866508fe13ac33f808b027211f4692810301c6052c19a814e80870004019809719b60e6400384b500e6010c686805303ee12ec69b80592076349202cc64718f9010e0278d6b075e00cc03985f3191a39dc2e9865f1f4a35c47f9804280a7013c6b583af000e12d40398ec70cca19fc043847c809f00cc03986d71ada012466d804f1ade065c02983c10199014e36b8d6d0066012466d8007096a01cc1d683b3191a028c703820d0422343469b8d4f1aca05cc01c823d015e30ec6b481551a4a062c181810e809f1b5c6b6804f191a0ecc0278c8d06d60fcc019804919b601cc73b85d90cfe014c22d83bf0721014e00384b500e611e2027c36b07e612b41e0887b072100ee0028e7480670164029807b1a6e013c6468033018600ec6b5804d000e054c25a807318fa182430385d70bc239dc04683e707660da46b6407b807635ac0a9800702be349408f807302f212ec6b881390bde17e40a0847f090212b46b7404f807635ac0518d0d02a601cc00384b5009e0f047038d37034a18242f8813900a70594692404f818a34dc0d78de88077001c01d80c3018a323469b8041035e113201dc37b007634340b28043191a04540988eb103c6118a021cd25000e12d403983b51cee17643058c7d025e34da01dc007063600ec0a98073009e19942f28043011a35b41f383e91ade379c23f81651a4a05e4360404f82a6001c25a807309d6182c09c81a51a4a057c69b404386c60ebc01d84b500e63e941ce8ff51ae2027c2028d6f097635cc69b81a51876181c11a85e10ab202346b283e70472243c6b1400780e6010c1d681271ad6013c003815300a60f9c1fa8cdb007603a473b80c31db9014e0038153009e102402183ad00e60004220805319b60f142ad8c8d1aca1a8c11a823d0472353c0e48d6280e3274c0ee405382da001e0278001000e0fd404b40078086001c0298c8d00e2022a029c1271ad6010c1dd8d6d075a336c0398e770ba6197c7d28d710bb618cc2ea85e100c6013c20480070002014c6a7807b08820f9c62080b5046a2d1c6b2882518a2061c0c8800505d6042203dc54d0ab6155c6b28d7304b21722029c04300e6013c20480070002012c1d6800509fe0434220802907ce07ac11a8c40809f001c0528115191a35bc02183ad00e60eec6b6804f02a2336a027cd6f00860eec6b683fd024e35ac0008007014a0454646803700a601ec1d6807d009e054c0b381631a6e34940648cc90dd605c42e98d71014210340c88251017d013e0228007014a038402740a59ade049c6b58043075a01cc0008d0d07760f146b68c8d006e02940a88ff519b61994334809709d617741f38139199201a46928d3708fe060440340a5824e35ac01b8043075a01cc0a98abb19b6059c0b18d371a4a02946644127877e010a08fc12f1a190456070804102623ec2063c09719b501660b68cda8087001c438800100b235c46fa859d008635ac08a8d3709fa031a08ace07191a044e1da80cc818f010c6b58073000212dc14f8d6d1bf635bc1b283ff1bca323401b83b50192019c3c685d308fe195c1e583e70dc5010e003837b008635b44388df5018e35c406683b3191a381c69b84f709fa12dc5e58bd1179a291c5ea40c7800e21c4000805989fa37c2021c007009a1ae2003c001008601646b580070dc60452003c0591ad6044c6b783650086116c0398001075a001c07b809719b600ec1f483850cb2) (q (ReplayFast.packedGroup 6 0x1bf203cc07500f2090431486bb0c223ecc27b879f11c214943a680fd0f8103a607c80e901fb01d403c89f881f303e427e874881f313f4308870081b303b406a87ab00ea01e40cc80d9048603a2076c00501aa1eac07684fd01f21ce40cc80d881db001406a87ab0e6203f43f7819901b203b207ec0051f6613dc27e87410f3e006c39c40f98c221fba07ac07700f20c7407a8f010e69035606a870881eb0c4c3a940d181a21d82075c4fd0f55035607580d481e3366c6a1834d1b1d036603a807901b103ae19080d1000a03ac39a40ed89fa1ce2075c71d01d60c543a940eb80ee01d403c86f11a7619140ef862701d209043b240e989fa1eea06cc2410c4606d2068c02101a20c64395807500f20c3c3ab86f10c8a189c36487bc81ab001439e80d5062a1d5a06ac07700f23c02068c0050e79032e3f78e7d1011031e45b8adb033a2dda05acd8d1b320d346a040b188c63e9c14b40418082037204bc0971d7102b6394902b1f79029675581210979025e27a84168107341c0968c5e80430bb4010406d8fde097440440399cfa3d9c480402189fa001401c8e37132200e46fa89ef00da008401c8f91065a0c3c4ce406d81d200e6151803906f6008471b857f1bd6296202ec0c7200d00e615185a30ada38dc2808a59019a0c642318909148a0e0408b402b96ba0ed41d98d788047008c6db83b31975008e1d783b519790086010876b17ae0c644bd895e80431dac00cc00513cd005618c832103720c7450680230032005425d8c88802b0c6419081b9063a28340118019062600ac4cd8e071dde04bc00a86671d4e0c74190802300420134082802906320c4c4cd804905822cf40b78f3707260f9c21687c3048e09140368ef31f2e07fc38b8039191e0ecc6bb403980ba00e46af83b31901017667883b3188d00e601c808300ba364c65a8d1b0256032a041c34b0766327a036c1f90a1e1644761402186320c84189831d08c600842b88f15016900ae703831d06420c64506802300320c4c0158185030e09a451784ad008f118c2b685a305c20292015c32101b63aa2011cf370745006619083190372008c21680190046155c1908015063a14542b881008047005400c877506320c8433383131d5a006450681b9063a12ec7c48ea1167a3cdc056818300420e346f4850301e207f4076402181ba02441fc401986320c840dc8667002a008401182230032020c1898047040a01b40fe802b1d5a0362036c3210632199c50681b9063a140c0ff8439085a08a4080404786320c840dc80150a22008c1228215018601b4281842d10f6011a036c59900d9011e1908319141a06e418e842d1dda0402011c0d51fd5008600c808306420c643338a0d03720c4c25d80db1f123fc42568e151d36093c231818504220a14101824b01e1006618c832103720c4c18e81e71f1212b406e4015802a011c19083190cce06e418e812f0096037425d8de90dae38540c2801906420c6470a831d0096041401180dd0626401c2168021126226c4078402186420c6470a83130a92025c27b8f97038e082c01040978416080416680f080330c8418e804b077e037200ac3210632199c50681b906260c7405880151ebe179c24f881f0f92093c11980291cc9005607a80d106420c6433381b906260c7425d80db01ba118c70a8019002a01040978b290ada0614119808702ba093c07c900b0a9203ac1258501012e083c540800281f30c4c119905481eb034419083130632199c0dc84bb1c2a060c0c283bf01d603d421682850da2322a07ac313077e0c8418c8e15015a1b5c6f4831d20163cdc1c680ed01e203d410785a1049e08cc51d81d481eb0c8418c8e15015a24c42a4831300431c5c001c021000503c628180c315ae0362076c2cd111a4104170850281d70c4c07c40d98cde0aa401040d186420344190809100920c8418e80dc816324e40b080d91435009601280f501d63c4407e80ec804b02c4012842d010d0096012807d01061e8c04383f905fa1e6a012c0b101ea0be42cb815d092e001c07585791e1e1b6c2af8585069e1a1c2428025051210bc043402581e22abc07b802481eb001405880eb05f2046c729873715263c3c4438a8281db394c4f740b1816200147878e53033502c60028e53016103ae17c80eb01da00144d88f0f1ca61fbc541873708ee1504211801081db3c44729814881d70014729897281d300144f5405380a633f2073c12d02523172070c00513ad03266ca8712818f00a401180fb002d031628080cc8187001417940b598c20d72034c7df016a0c6418980691f2e0d0a034c31306320c846fa82e102fe0a9c003858f041e082c20f806909460ac412780910092037205ac7df016a37d418c831309ee418c3f9884310223e442bf87ff0f3e00ea05ac7df06260b8418c80b50fe6033410984f7204207ec1bd87f30afe22d42d28e1f20ee186432486e51016206442e815b10b102d62bf89511c2d029638b80a383f60332050cf370ced00ee70f86e50c9e1b6431f832b05ba0d4413d803a813f222c1354097881638b202fc0130edd015e2cb828a808b01145a5404381c203d201dc28f1f1a1d7c1f082bb080e05dc02b401b8b1a14941958904800f017c7b1849d000e06c40af9003092615b401d81b30085001e00d8005093a40940038f630f721ba42b6848f2006) (ReplayFast.packedGroup 6 0x1e60da8c051e4a01e206cc00500c611dc4fb409580c611dc46a40639182036404a8f9709fa2efc031889514a9036604a80d589ee056c57a857f09fa2bdc79d80d4812b3e5c27e80051326023e0ad89a713ea13dc4f889f301b2018a03ac08f09fa01d2047c15b000a3bf40478af9023e040a047cbbd02762ffc0478ab702ce04ec002897b13ed023e002808f10fe27dc0ce8d6708e20042047ce53178d01d65e2815b15ca00144f0811d011e230403a8095179200442388bc708e637d41788844812b06742bf8ca3155101d60ce857f00ea018c0948e2280eb06742bf80950296328c50c8075156d02560ce8bc9002211c455b8f4f012a165c5364095833a2ebc0d48e22811f04740ad800515e2278c5558bf5012a023c5fd409597f2018c0a78094823b05845fa816102c604745fc815b15e200144f1814b00c505860b0811d02c6056c0028171134e06740b78baf13e105be327868b02de0d420b8c15b15ca15fc0ce8e311c6a05be192832b17923e0c644411d82c204740ad8005132628945328a6b0afe05ba0b1c161023a058c5358f7b1809058e0ad816315f23dec5124163800a3bf40b1817106563dec7128bfa82e3001477e8a6502df190c189890a82c700440b18a6508e229b20b1cf7b02c5059e189897082c7058c189865315fe25c20b1cbfb033a0c4c0da897082c3047444881611ef623520b0c11d11a6058403188ce82c3001443f889102b6052c44e411d82b601d40b08bc9178a047446a889d02c60c4c436829511a2149413088ce82c70c94002811d10fe15fc0ad889d178a0c4c798886c823b2f140ad8163023a0c4c493411d978a04740b1831312d104760b3807502c22f140b1819d0afe2f24189897112d6164c5d78e230d420c9417082950ce225b40f685890239059e0028bc502c60c4c479416382b600140b189e3134e06745ba416382b615fc4bd8af30c862fd20b0cbc500ea05845fd80eb17e9058603a8163000a059c0b7819d02c20cdc0758c89092e12e43488655036a0c4c4b5416f91aa03ac4674167866e193c34586b30626059c0ce88d510da385c13b88ec82cf06d425c8a0712e1058e0ad8af901d62bca0b0cefd1c3d056e09d8021178d05560aa85270a4230820abcc11132a304a0aac1e9183105462bd8fae829f266413786ec829715fc370803a829313fc11d4147829605240a3414b8292163c0388007146216545f285970b0229841468bdc8293163c2c0859f0d8e001466a86d8828f163c00289ec80e3163c0a5814702922594002859714c233540388add171e0c4c55983271c4a415a038c58f028e2f742ca8be520ee163c0a38bdd000a01c42cb8a61051e16545f2858108ba3df20a5c58f028e052418c89648293163c0a38bdd000a01c42cb8a61051e16548248be4828f165c5824145895a118a0a0c5bd083616ea09dc075020504c62078ea0825f06fc2d7412d998e055467c40598aae0162093c4a71fa503ee0e98058804b2f5c07d8127004a2f92094c2af1eb9049e7cb80fb800a279c1518a5a8033006407d8be4804b3ffc01240fb8afe03ec7c28a5a823f1b5401240fb9ede0092077c55704ae16e2043c0b9017a0cc429a8f7280eb3784012c0870b3e009403a80050b0a063c4f340878b3e158445d40759cf201d40438b2080eb001403a8e79010f167c2c284f917cd01d673c89ef00ea259c3d8802501de021c0ec80fa80eb39e48198bde807701d401d411b80ea17a208ac0750c55043e6968d2b0762319a086cbb506aa07e4207870f0a71021662b808481fb128415840f99ea603d627f80cc81db077c43740eb8b4e13f403140e989c622b206ac063177d025627b8bf680c72f247d9883500c603a2041c4f713e5018e5e48df505da018c00884731779018e1708125179202540318bc50022163c1d68eb109ee082c10786bf15ca03540e9815d076604ac6f9808281ab25640968b74812b0b8410982ed178a08145e4812509ee163c00883ad0a121afc5e08a5515ca025462a8c5f09ba0ebc35a409582523d9c31d86370d32193c72b835106f60ae401540579f662f22008cbc900ae004427f8bc480af015c72980e8811f1b2c78740579792035402b80e900ff0c4c7a08ab680af2f24047807f01aa25c457c809501d22ffc02b888f14d9015e02b852312e101fe5e4808f012a035400280e91dfa2564819807f0a3e1adc579407f80ae40cc5798a670b0e01fa04ac0d501d202544b88bff156e2be40ef829104ee1a5c11f835914da300c0c78be4812b03a4008895920660252047cbc901d203540088bc9011e2ffc04ac4f91d022ff2047c08f020629b4147897103be0252047c6630a3e0c3c0758971156e077c1488e7b06b218ec5f286ab2062023a075d03309f23a044b640e9800a278206ac5010021034611c823d1aa5030e7e483de81131404061407989e62f9203bc9cd1112022447e407580ea01dc36280d50b3e16143cf8079031e01d403b86c501a1035603b86c500ea3d443a340d19cf21eba03cc02500e901de2e5807581a203d403c8075000a1c4203ac07901ea01d4075872480eb01e406a80f50f5601dc03a80e90de606640ab85ff1c263d9c7cb871481d301e407a87ab0c221c547d984f70e5e1e7c06cc32b1f2101e63d580ed01b203a403c80f91f2e1bda07cc7ab01da0364074807901fa)))) (q (q (ReplayFast.packedGroup 6 0x16e003805b02b200246218064818f0b940644091818e388c0484035827600d2064c13b17b901de09d8076818f04ec06340c58276415a060c13b0e7d02fe09d874a816304ec53040af82762aca054c13b17a5029e09d89ec814304ec521409f8276251204dc13b1399026609d8b70812304ec56d408982762faa042c13b0e59020e09d8a1c810304ec4b2407386fe01ca03ec15502ad01a6227801080cb088429783dc80a7027409380be808b123c00840438bce004201ac005140500ae2308b588047024404480831bea00d40118501019a13f410780a112c6029c06980428047028401a80210a9a008c21782b5085203347d98df5040a010c029871f08520334217802b1f66020c0108035000e163c002893109461a1402280651e6e0212032c0b104a901160b6804480a700d400280690fdd00ae2c780810055010e04480c90106163c05380a900fa00ae0338930804715347d98089010637d401a80230a3e385c10d82bf0942140427b820f040a028404f80cd01a6036c01580a70fbe257401284dd018a25041bf80e6804715340218fb30112020c6fa80350a02083c05080cd0046103c04f80d3014e09543ef404380a6054c2a68fb30112020c6fa8035096a03fc02180990a020b8410782050142033405380c90056008c2078131185616dc0fd81a70ece0ae44844053806a15347d980210b1e00140578f370136010c08389310946025c056822f01d2128401a80051f6602240418df50a0213dc102809f019a0304053802b0046014c2db81fb02f60192057c00503ca3d72050c501014102a605480af019608dc1d98d6081970ecc6c340af876a02a605780a9046e0ebc64d40af990608dc64c40a78192029c0578c83047a3122057c0a9047a0ebc62540a9875e3212053c3b50766358411e8cf28113084c6fa4085800a0c8c1248946806b00d4041c20b1be900d601a820f1be900d62c781d30112093c01a815d00cf001c25180fc806b0c846fa82131f660b8401a8501019a13dc0e9808912623af421780db040a00ac090858f09fa008406080a7015208d40038011000a12d4189814d05860d0428f81fb02f60194404806701060322032c9cb010a02bc032857f1eb9031606a8766815f070412f8055119609fc08a862f0c2a07c40f7839b025a1d9a050c4f70d7d02261908088813f140421f40919bea0b84178803481133ecc0e989310942001402480d3018a0eb427e843f01220372041c175015d019e3b38c63057204fc3e740358042163c01a8067062a00d4134802101b606da03dc02520ee2572034c0690fc5019601289c51ea62792029c7e30fca3d4c3ed40398fc601a43f34035804237d4044800509ee0814105820f0b1e001c05083f7085e107c25e84a30562093c01a8323000a01340418065137100d60108df50112001405083f7041e082c003858f085e107c25e84a30562093c09083e7095a13dc6da821309fa0dec25a8153062a00d4029832500f6018404f80390c761a644b08f9312b9027e4f488f511f623dc29086b480f71fbc40480cb052218d43ef8e71022e3f0442940539c2e147c0028df5041e082c12784fd042613dc5b7817b00a603640e180cb0c761a642e787df089603442a9885480a7385c28f8df500420014107820b01120334109820509fa014c3f7809f05222022029c13d1396021403081a700a60d2c1d98c3c806b37d4002820f0416093c25e81210946084c28c803500f601845a1407b80f61fba050c0211bea022400280a1000a00842c78df501120c5404640d9827a021403081a71a0e03560958c78813f1fbc155863b0b9e153c41f4083820e1a14050407f81062bac27e807e811f077c04f4083810603340478ae715d215ec03f847310223ecc27b8aef1e760092047c07f000a269457480d51f66184427b8a23004a220c04783131249035603f8005134a2ba427b802501aa24944418f971445035603f8f9700fe0c4c54384f7004a2044047858f000e14241908011029a226c09f8fe71bea084c627408f95de1c5c7c840838a0201fe09d8aec80c722e452c40578a5616e2008c15b15ca004400289f1000a004403180eb179213f44fa80570a4a020a02bc01100c6020c03180eb179215ec2c4805703da1a7c36e40578022015c4c9806309fa27d417080eb17923e44031859300220c941948671133d015e002801100fe27d403180eb1792015c479832b179d0046008897b177d01d623980cc8023015c06a808f12da01fc4b780111f220ca403a40d580c62f240758bbe812b15fc58c408f89ee018a03fc4fd00c501d618a891a80c704ec5e340578642004609d8bc70022015c03180110c2201fc03a8a6b011e299c27b897b14d2242c0a78313143101d603a808f00c618e402b8010811f0014008813b13ee18444c9808f00ff04ec03a84fd09e62f945ff84ff019a3d4c2168b7280c7056c00289a70276035457c4011802221140088063108e04ec27e884080c700140ad80110fde204c03f87fb02762104075806280ff004409d8f97108101e61c080cc80c7052c5e4401180f20044788806300fe01e4066842900e901fe5ff800513ee01e4008815b15f223540cc8651156e4164301810302cd01e603180d908ee01fc031847717fe02540ad8af9033203644b881df055a18ec31b86990c9e01e2081c56716e5) (q (ReplayFast.packedGroup 6 0x39e831800881cb00845d840df80421c5a06ec021037503660108a0c803f008400f40d59f460022069c0210ccd0346010881c819f00843b4403f807e0022066c0210fa5032e6fa8008819300841a440c780423ad2062c69d0011030e64480088183168400440bf8b1e002205cc02115b902de0108342816700840dc40b1804226b2057cbdf09322f2a056c087117902ae17880088153021c3e840a782f204e406f814280e7008403940a1804226244c5409f80422b74195898e813b021c43e403180d200c203ec07d00f22532041c0bb015602f42068082813736d45a4407f908601d45ea40418082352c0898c78806701fc4f78033010a0024011897f13c500ce00484f700123ecc03f8a05001201fc505806b141e3c5c01084c1135a15b42b5846320560dec07984d30d6a1a5428f85210d6627a46e288ff19ea00ca04cc4ef001101fe00484fd0012008427b8f9700fe27ac01289e505ee2642048c5a3001102267cb8008810f2e44002802100122b740448b8f00462e6c4e880870c2220bc0cc897b0ca225241898a9e810f00240118b9b09fa021a044c089173600840488add033a00242bd8352812302245cb800717350226010806b15ba06742bd8b97175e1a2c3598e231ee212e2043c02115ba2e5c522814b13a1021628080088043008400440839166014a040d011043d019e033884280ef329c02581131b3236d46cb407382be06e2038c009004201fa033c499106d0196126806502d63baa028c10b0169011e27b800880572aac4f188c31fee2f52001c00900460084189831d002a12f40568067085a01bc014804700ce003c004838d0046008400a83f3097a0c74056842d00de00ac0c880b91e6e20ec189810501ca000c0ed8e0b09ee1f0c02885a118fe1fbc6aa88088007002418e829b0046008400a8049097a02b4216806f0056064401483130006168c1078f97049e085c0388717027901c63f9806c800700240248191017215ac2c88593021a07fc2d08c7f0fe6000a037c069002209e4231406780120c740118021002a01ac03380690201005618980150cce3ab2035c4fd0011019e0048023201600aa004c06706260024057406781920204002897b014d00be228846280534114015402780520044013802e80133d0400440659dd6050414c40318cee118a015c4bd107600c2014c0290056004202fc0e32021016e62c804b1a3101661a48bb10885015e2068eea80a701a4022404b8766033201ec46d019900d623280cc806311fc2594011892a0042016c3d5002100ae1ed801080531154008402788ae004200ac0150199006620480c28027008c0de400f86da00aa003c4fd000e002600280a6800f001c064803d09e6031c00c4007864200b40048007002600a40138031001e03d2018c4fd0069009e00284fd0135003e0028029005a00240038013001e009c03984fd00ed00a6013802d0012001c00984fd0192003c26080f9013e03b4050400f89e613f400c400789fa13cc27f80cd00320324014800511b6003c003802d00120ce419d832500623d4c5198090805300b401384f3000a3d5c014400f8096001c29587930ad6003c28a404b89fa009c002808901922c4c05380c9007b077c0404031805a0c3c004402d8aae009c002864b0cc60822013c4f3004e3d5c01e8793005a24ec81080270a5600f402b8f57005a01640188571016d00c6013802d033e00f402b854500963d5c02c80070f2624ec12b80cd149a0a74069840d0d5a016c2ad852b19ea08d42a690350d12144c761857700d60af4018810f196231cc1128b2b04b214ca025c027005a3d5c02c8007007a015c3c9893b04ae293414e80d30ab614ac0028fef049e381410085710416012c4968dcd02320862013c027007b165c0164027804e00b61898008804f13fc02f831309fa03240298b1303b6019401e802d00ce113c01380d3049d019e003887080cb0a140e9405f8aae017c27e80c900a62c4c0ed828501f5017e00384fd0192014c58981db149a155c2ad80ef0b76074c4e0405389fa022201ec597094a2934029402d850e165c252809d024e0a02014c0190112032404280c110d202fa004c4fd09e6006403280890192019c004805f005215ac267879309fe170c0668ed7078e1e9404c402980be001c7f78029029208aa014c52b0a2a017c00380290f2601c427f887a80533fbc11380290a56145402f802d0b6a41bc809402d800e015c03885e706660c6c79f400980ce0194044852b001200f42b58fef0a2a01bc0168aa080df001c11585c312223a8a004c06700ca02247ab852b000e002404389b503ae003e256856d08c601c2004c06700ca022400784ad00ce0194044806f000e118c0a380091222015a032c005014e019c04080650191019e00288db0632001c062807f016202a444980ae80cb26dc447808280b708ec74b4007800e008c2168098800f001c00880230192016c28f85310a56006404483c90a0e1aa43358e3d0866033202dc00707ce008c06480650112016c18c830f086600f427980cd0ad600645b2851480cb001c008802309e613fc00c83c901921e94066405b87ce016c1f3800700ca051c02b80cf0872019a032c52b07ce001c03280570b76268401e406587ce001c29580b30ad6051428a405b800e14ac059805b0ad6051c28a8f8708c5) (ReplayFast.packedGroup 6 0x741fc400b808a01ac0238003000a00e40048f3700220004189902b202e26e42318013004a0c04061837b00150096022806b008e000c002803900120004189902b1372118c1bd80891d62005401f804b0a32147c024802180f60184032883e8027000414c80131d120d82009c00104da1c6c2dd4011800a00e40048f370536011c0228069006240ac4dc8fbd005a009a004c3150001000e00083150096011c04d803900060014019857f192a02241518062800f41848084001810a000404480070046418401040018112000425a800901be00e40638ea50022011c25a8195007604bc01240118002001401c80df00e2210c04a89ee801302140088001096a037c05b8009000a0144025813d002603dc190897f107225ec3ef401385320014009805d00ce005c6a44013809a00e40824009800212d403480090086014c6628b6e8023011405b84630aea012c06f88a50145000606f80b7010a0004023809b00260162000c085016e00ac00884bd005e0002015c099010a02dc810802b0003000402c402b800a295c4f18151179500460388bd514ae00144f18aab17a200dc008802b06422f2c464895a806f2f445ea8a5700e2009402a8998801310347748cc5006d00061df8005008a02dc0288001027a016c01c803f002a01b43f7808d042e0fdc5aa824f0011016e216808c80b30004051402f8dae00bc04b4011807202642bf84db0021015614786e50c6e0aaa000c1110001014609980008097084c00040458182000200ac20b0001004e0008045000a04dc1bd804701b6004c0b4801506be10b4005c0890066009403d808f00150116000800508c204dc0b48100807f083c000403b80e6010a01cc0ab000100a663681131a69006e04388be802f01c407480cd03e9004641f803b0ff1002e038895d17be2f6c00d8a58800302140448071002e01ac0658001007212f40c9800b1d8a00fa005c0cb002e01ac0008039097a064c76280cb00020324072801700d600e425e800b113e02442b680b70052004423180470d9e15ac149851720420bd43cc8125008e01ac06580451b5601f46d040458216345c0538d2a801701ac0658001007202442b680b7002e00a4005403f802e01ac06580010192039401c843f016e0c4c192803f000a2b5463f87ef15be0022008c27900170c0c0084001802e011c810800b00a201140008de900b10006023803f00d6032c02a8497081a02442b6856b0002118c012804b1f722f7a000c04500d60154048856b040e011c81080170016014406580050002016413c805d0d1a0744078810d00b62ad418a832102ca037c118817b1b12367c7f681c51afd016e0c880d480b3365c6c5834d1a7d015602280d700d6005c25e8443081e011c810800b016a014401f80cb012215b410380b1004a000426e8dad0d6a02ba022c01700d60114286806f0fea4182022c00b007e3ac400b8047204201440658c7f1086009452388388017084413a806b040601144a583fb002e01ac8308d571d8a31fc023902100aa00fc065807700b60004075817d0016097c08d81a10cd901160239021007e005c06584bd092e14340528c7f00ee016c00082b9100a3ee43ff403f80d600fc065803900e2297c065806b20c23ba4022832b17e1011600b806b1a7a367425b8bd0807f01ac52f807100d6032c00289eb0c722fc200fc07920ed005e044801f017a011c03580cb03f200fc1bd801f002e037406580e501020214023806b0816011403e831500b2042c6d94045887610240498315039d00fe00b80cb003e0394040808500d600fc6f9840f19be2f5401a8b9a807f00fc00f80bd008e0214040868d03fe000406580e5081e102c7f68024807f032c00f801700ea037200bc0cb003e039400b803f003e0204042806b01963a746f9840f083e0e3c66f403f802e032c00f80e501020214035810b1d3a37cc207840b1b5236ac2d48d98802f00140428081002e381c048856f0ada032c00f80e50176011c03581af2042028c6f9840901be011402f803e802f005c66b81af15690206044801f010a011c06580e5010201dc06f80911c1a007c05d8085012215bc045805d01ee00fc8088082807f032c00f80e5017a011c035830d0626370401f812281170c5406c4081810a381a025c02506f609e435a8a47198614845f6403f848e072200fc01f010a011c03580051cce37cc0d781ad0752022c0258135007e017413c8ab50102014a045c085035a06bc0358df3026a36a403580051956044c6d0805d04f22ad46d3805309024044696403f8216012c654401f810a011c03580cb000a036c048856d0ade15ac05f803f08c609e400f8cc301de05a4069835705362bea01fc03f062a022a01fc0bf00d6021473380e7008e0ea40ca80cb000a02dc04581ab019e083401f8211040e034406f88a716aa01c448c88f10ca2259a067c0cb016e001466b80ce81a3039c06580b7008e037c0128fed000102fe04280cb000a0c8400a810881634184774844308120112050c0a1132e02c2037c0ab1aad008605f802116de01ba067c0df014501d618a80de80cb019401286b51071019603a8bcb0d6a009202cc0cf00f20342010c02100c9005601080148073008402c400980720022011c0230011025e04b800880270024010801281df008414140eb8042098a074c02104b5))) (q (q (ReplayFast.packedGroup 3 0x1fbc01e89d513b6027c00481e0801f000400585a7010a00e4044806b0fde028401e8f9113b50036000808501c200e401e87ee8013000404280790011002e000808500721fbc00589e3004600f44ef400b800200e404284b50fd9002618a809c800f054442a4003815200060428003000a00e40008315020d000e03580030012004421d800b01c6001a005c011001600340008313000a004401c80091e6e000c0598047013602247588015007e01ac02584630032409c2b8800f0602145c28f80170042042c020400fa0c2015c06180a3016600140388017005201fc19580631321002e01c800500120a6c0058453001e) (ReplayFast.packedGroup 2 0xe4425802310ad001e04480390012001c4004003800201ac0448003174602b452784c101da0c844a94003800202e4044800b17221304001827701da3eec0628a528007000403580850072003402786e70642000a006c0010046006c1908956801715fc79d4009800202140058047001a003c01c808900d6)) (q (ReplayFast.packedGroup 1 0xc003800901120544000400b8072000c005803d10a1002e0048079072d00060008a4a800f00045cf400380d602140048003007a00d4003800b003e) (ReplayFast.packedGroup 0 0x21400280470016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23150 : (runProg 6 (evenMask 217) (s23150,get4 s23150 0) p23150).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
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
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h44 h46 h54 h61 h64 h74 h84 h94 h104 h107 h108 h114 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s23150 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4810,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5404 u114 114),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u7 Z1993 7),Z5830,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3456⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4945,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1212,Z5508,Z1212,Z1212⟩,⟨Z2310,Z6797,Z2310,Z2310⟩,Z3732⟩,⟨⟨(R u74 Z485 74),Z5208,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R u94 Z1475 94),(R Z5639 u114 114),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z7192 u28 28),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z4039⟩,⟨⟨(R u71 Z733 71),Z5308,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1726,Z5743,Z1726,Z1726⟩,⟨Z3018,(R Z7645 u28 28),Z3018,Z3018⟩,Z4502⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4841,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1053,Z5433,Z1053,Z1053⟩,⟨(R u104 Z2059 104),(R Z5861 u114 114),(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z3521⟩,⟨⟨(R u7 Z317 7),Z4989,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1279 121),Z5544,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2435,Z6831,Z2435,Z2435⟩,Z3786⟩,⟨⟨(R Z544 u107 107),Z5233,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5666 u114 114),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2826,Z7298,Z2826,Z2826⟩,Z4236⟩,⟨⟨Z778,Z5339,Z778,Z778⟩,⟨(R Z1791 u43 43),(R Z5775 u114 114),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 Z3106 116),(R Z7741 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R (R Z4604 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4874 u43 43) u107 107),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5459,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u104 Z2080 104),Z6719,(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z3589⟩,⟨⟨Z334,(R (R Z5021 u43 43) u107 107),Z334,Z334⟩,⟨Z1379,Z5582,Z1379,Z1379⟩,⟨(R u57 Z2509 57),Z6903,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3854⟩,⟨⟨Z621,(R (R Z5259 u43 43) u107 107),Z621,Z621⟩,⟨Z1600,Z5685,Z1600,Z1600⟩,⟨Z2869,(R Z7446 u28 28),Z2869,Z2869⟩,Z4311⟩,⟨⟨(R u1 Z814 1),Z5361,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1857 104),(R (R Z5791 u43 43) u107 107),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R Z3263 u125 125),(R Z4691 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4901,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5479 u43 43) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u74 Z2171 74),Z6761,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3644⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z5047,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u84 Z1429 84),Z5615,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u116 Z2640 116),Z6975,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3880⟩,⟨⟨Z680,(R (R Z5281 u43 43) u107 107),Z680,Z680⟩,⟨(R u94 Z1646 94),(R (R Z5708 u43 43) u107 107),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u57 Z2941 57),Z7539,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4435 u43 43) u107 107)⟩,⟨⟨(R Z885 u20 20),(R (R Z5382 u43 43) u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1921,(R (R Z5807 u43 43) u107 107),Z1921,Z1921⟩,Z3373,Z4777⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4817 u43 43) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5410,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5839 u114 114),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3471⟩,⟨⟨Z267,Z4950,Z267,Z267⟩,⟨(R u84 Z1227 84),(R Z5515 u114 114),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2332,Z6806,Z2332,Z2332⟩,Z3756⟩,⟨⟨(R u74 Z489 74),(R (R Z5213 u43 43) u107 107),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1484,Z5645,Z1484,Z1484⟩,⟨(R (R Z2741 u54 54) u61 61),Z7203,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4087 u43 43) u107 107)⟩,⟨⟨(R u71 Z742 71),Z5313,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1743,Z5751,Z1743,Z1743⟩,⟨(R u57 Z3029 57),(R Z7688 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4544⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4847,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1064,Z5441,Z1064,Z1064⟩,⟨(R u104 Z2067 104),Z5868,(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z3534⟩,⟨⟨(R u71 Z321 71),(R Z4996 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5551 u43 43) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2448 u107 107),(R Z6840 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3805⟩,⟨⟨(R u44 Z553 44),(R Z5241 u114 114),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1557,Z5670,Z1557,Z1557⟩,⟨Z2848,Z7346,Z2848,Z2848⟩,Z4246⟩,⟨⟨Z783,Z5345,Z783,Z783⟩,⟨(R Z1816 u107 107),Z5779,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z3231,(R Z7751 u28 28),Z3231,Z3231⟩,(R (R Z4614 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 Z1113 94),(R Z5467 u114 114),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u57 Z2089 57),Z6723,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3596⟩,⟨⟨(R u7 Z339 7),(R (R Z5025 u43 43) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1386,Z5588,Z1386,Z1386⟩,⟨(R u121 Z2547 121),Z6920,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3861⟩,⟨⟨Z646,(R (R Z5268 u43 43) u107 107),Z646,Z646⟩,⟨Z1604,(R Z5694 u114 114),Z1604,Z1604⟩,⟨Z2875,Z7458,Z2875,Z2875⟩,Z4359⟩,⟨⟨(R u65 Z843 65),Z5368,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,(R (R Z5795 u43 43) u107 107),Z1879,Z1879⟩,Z3326,Z4708⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4926,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1167 71),Z5483,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z2255 44),Z6771,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3651⟩,⟨⟨(R u65 Z424 65),Z5055,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1435 84),(R (R (R Z5619 u43 43) u107 107) u114 114),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u116 Z2646 116),(R Z6992 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3884⟩,⟨⟨(R u94 (R u74 Z690 74) 94),Z5285,(R u94 (R u74 Z690 74) 94),(R u94 (R u74 Z690 74) 94)⟩,⟨(R u65 Z1689 65),Z5714,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7588 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4456⟩,⟨⟨(R u84 Z904 84),(R (R Z5386 u43 43) u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1931,(R (R Z5811 u43 43) u107 107),Z1931,Z1931⟩,Z3385,Z4782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4829 u43 43) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5417,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u71 Z2016 71),(R Z5853 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3498⟩,⟨⟨Z292,Z4958,Z292,Z292⟩,⟨(R u57 Z1242 57),Z5525,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6810,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3764⟩,⟨⟨Z514,Z5218,Z514,Z514⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5654 u43 43) u107 107),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2761,Z7227,Z2761,Z2761⟩,Z4191⟩,⟨⟨(R u71 Z749 71),(R (R Z5318 u43 43) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1760,(R (R (R Z5755 u43 43) u107 107) u114 114),Z1760,Z1760⟩,⟨(R u121 Z3046 121),Z7697,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4584⟩⟩,⟨⟨⟨Z35,Z4861,Z35,Z35⟩,⟨Z1074,Z5447,Z1074,Z1074⟩,⟨(R u104 Z2072 104),Z5872,(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3548⟩,⟨⟨(R u71 Z326 71),Z5002,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u94 (R u74 Z1320 74) 94),(R (R Z5556 u43 43) u107 107),(R u94 (R u74 Z1320 74) 94),(R u94 (R u74 Z1320 74) 94)⟩,⟨(R Z2452 u107 107),(R Z6847 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3826⟩,⟨⟨(R u74 Z574 74),Z5250,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨Z1588,(R (R Z5675 u43 43) u107 107),Z1588,Z1588⟩,⟨Z2856,Z7367,Z2856,Z2856⟩,Z4255⟩,⟨⟨Z799,Z5353,Z799,Z799⟩,⟨Z1822,Z5783,Z1822,Z1822⟩,⟨(R (R Z3235 u61 61) u64 64),Z7775,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R (R Z4620 u43 43) u107 107)⟩⟩,⟨⟨⟨Z88,(R Z4889 u114 114),Z88,Z88⟩,⟨Z1129,Z5471,Z1129,Z1129⟩,⟨(R u121 Z2117 121),Z6749,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3616⟩,⟨⟨(R u71 Z362 71),Z5031,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1390,(R Z5592 u114 114),Z1390,Z1390⟩,⟨(R Z2556 u114 114),Z6937,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3868⟩,⟨⟨Z651,Z5273,Z651,Z651⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5699,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7503,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4386 u43 43) u107 107)⟩,⟨⟨(R u65 Z851 65),(R (R Z5373 u43 43) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,(R (R Z5799 u43 43) u107 107),Z1902,Z1902⟩,Z3341,Z4741⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4932,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u71 Z1175 71),Z5490,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2259 44),Z6782,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3675⟩,⟨⟨(R u74 Z469 74),(R (R Z5199 u43 43) u107 107),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u84 Z1440 84),Z5625,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u116 Z2698 116),Z7002,(R u116 Z2698 116),(R u116 Z2698 116)⟩,(R (R Z3939 u43 43) u107 107)⟩,⟨⟨(R u7 Z707 7),Z5290,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),(R (R Z5723 u43 43) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2961 121),(R Z7594 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4475⟩,⟨⟨(R Z940 u20 20),(R Z5391 u114 114),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5815 u43 43) u107 107),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,Z3425,Z4792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4833,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,Z5423,Z1032,Z1032⟩,⟨(R u71 Z2022 71),(R Z5857 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3505⟩,⟨⟨Z296,Z4979,Z296,Z296⟩,⟨(R u121 Z1271 121),Z5531,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2404,Z6821,Z2404,Z2404⟩,Z3780⟩,⟨⟨Z522,(R (R Z5226 u43 43) u107 107),Z522,Z522⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5660,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7250 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4206⟩,⟨⟨Z770,Z5327,Z770,Z770⟩,⟨Z1765,(R (R Z5759 u43 43) u107 107),Z1765,Z1765⟩,⟨(R u121 Z3059 121),(R Z7734 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4596 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4870 u43 43) u107 107) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1079,Z5452,Z1079,Z1079⟩,⟨(R u104 Z2076 104),Z6705,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3566⟩,⟨⟨(R u71 Z330 71),(R Z5015 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1358,(R Z5575 u114 114),Z1358,Z1358⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6856,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3830⟩,⟨⟨(R u74 Z586 74),Z5255,(R u74 Z586 74),(R u74 Z586 74)⟩,⟨Z1594,(R (R Z5679 u43 43) u107 107),Z1594,Z1594⟩,⟨Z2864,Z7425,Z2864,Z2864⟩,Z4303⟩,⟨⟨Z807,(R Z5357 u114 114),Z807,Z807⟩,⟨(R u116 Z1847 116),Z5787,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7820,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,(R Z4678 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4894,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5475 u43 43) u107 107) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2131 u107 107),(R Z6754 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3632⟩,⟨⟨(R u71 Z368 71),Z5040,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1422 84),Z5598,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6959,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3876⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R (R Z5277 u43 43) u107 107),(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1638,Z5703,Z1638,Z1638⟩,⟨(R u104 Z2914 104),(R Z7522 u28 28),(R u104 Z2914 104),(R u104 Z2914 104)⟩,Z4416⟩,⟨⟨Z859,Z5378,Z859,Z859⟩,⟨Z1911,(R (R (R Z5803 u43 43) u107 107) u114 114),Z1911,Z1911⟩,Z3355,Z4772⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4940,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1198,(R Z5498 u114 114),Z1198,Z1198⟩,⟨(R u44 (R Z2264 u43 43) 44),Z6786,(R u44 (R Z2264 u43 43) 44),(R u44 (R Z2264 u43 43) 44)⟩,Z3712⟩,⟨⟨(R u74 Z480 74),Z5204,(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5630,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7181,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,(R (R Z4014 u43 43) u107 107)⟩,⟨⟨(R u7 Z716 7),(R Z5301 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R Z5738 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7605,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4480 u43 43) u107 107)⟩,⟨⟨(R u84 Z948 84),(R Z5397 u114 114),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5820,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3443,(R (R Z4804 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4811,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5406 u114 114),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u7 Z1995 7),Z5833,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3458⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4946 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1215 84),Z5509,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6798,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3733⟩,⟨⟨(R u74 Z486 74),Z5210,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u94 Z1476 94),(R Z5641 u114 114),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u116 (R Z2713 u114 114) 116),Z7193,(R u116 (R Z2713 u114 114) 116),(R u116 (R Z2713 u114 114) 116)⟩,Z4044⟩,⟨⟨(R u71 Z736 71),Z5310,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1729,Z5745,Z1729,Z1729⟩,⟨(R u57 Z3019 57),Z7652,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4506⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4843 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1056,(R (R Z5434 u43 43) u107 107),Z1056,Z1056⟩,⟨(R u104 Z2061 104),(R Z5862 u114 114),(R u104 Z2061 104),(R u104 Z2061 104)⟩,Z3528⟩,⟨⟨(R u71 Z318 71),Z4992,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1280 121),(R Z5545 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2437,Z6832,Z2437,Z2437⟩,Z3787⟩,⟨⟨(R Z545 u107 107),Z5235,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u94 Z1547 94),Z5667,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2827,Z7300,Z2827,Z2827⟩,Z4240⟩,⟨⟨Z779,Z5340,Z779,Z779⟩,⟨(R Z1813 u107 107),(R Z5776 u114 114),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7745 u28 28),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩,(R (R Z4608 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4875 u43 43) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5462,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 Z2081 104),Z6720,(R u104 Z2081 104),(R u104 Z2081 104)⟩,Z3593⟩,⟨⟨(R u7 Z335 7),(R (R Z5022 u43 43) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1381,Z5584,Z1381,Z1381⟩,⟨(R u57 Z2512 57),Z6905,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3858⟩,⟨⟨Z625,Z5263,Z625,Z625⟩,⟨Z1601,Z5688,Z1601,Z1601⟩,⟨Z2872,(R Z7447 u28 28),Z2872,Z2872⟩,Z4322⟩,⟨⟨(R u1 Z817 1),Z5363,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 Z1860 116),(R (R Z5792 u43 43) u107 107),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z3317,Z4696⟩⟩,⟨⟨⟨Z141,Z4903,Z141,Z141⟩,⟨(R u71 Z1158 71),(R (R Z5480 u43 43) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z6764,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3645⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z5049,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1430,Z5616,Z1430,Z1430⟩,⟨(R u116 Z2642 116),Z6976,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3881⟩,⟨⟨(R u74 Z683 74),(R (R Z5282 u43 43) u107 107),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u1 Z1663 1),Z5709,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2945 57),(R Z7568 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4440⟩,⟨⟨(R u84 Z891 84),(R (R Z5383 u43 43) u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1922,(R (R Z5808 u43 43) u107 107),Z1922,Z1922⟩,Z3375,(R Z4778 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4821,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5411,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5843,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3472⟩,⟨⟨Z268,Z4951,Z268,Z268⟩,⟨Z1232,Z5519,Z1232,Z1232⟩,⟨Z2334,Z6807,Z2334,Z2334⟩,Z3759⟩,⟨⟨(R u74 Z490 74),Z5214,(R u74 Z490 74),(R u74 Z490 74)⟩,⟨Z1487,Z5648,Z1487,Z1487⟩,⟨(R (R Z2744 u54 54) u61 61),Z7204,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4088 u43 43) u107 107)⟩,⟨⟨(R u71 Z745 71),Z5314,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1749,Z5752,Z1749,Z1749⟩,⟨(R u57 Z3031 57),(R Z7689 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4548⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4850 u43 43) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1070,Z5444,Z1070,Z1070⟩,⟨(R u104 Z2068 104),Z5869,(R u104 Z2068 104),(R u104 Z2068 104)⟩,Z3545⟩,⟨⟨(R u71 Z322 71),Z4998,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R Z5552 u43 43) u107 107),(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R (R Z1311 u10 10) u28 28) u30 30)⟩,⟨(R Z2449 u107 107),(R Z6841 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3806⟩,⟨⟨(R u44 Z555 44),Z5245,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1560,(R (R Z5672 u43 43) u107 107),Z1560,Z1560⟩,⟨Z2853,(R Z7354 u28 28),Z2853,Z2853⟩,Z4247⟩,⟨⟨Z788,Z5350,Z788,Z788⟩,⟨(R Z1817 u107 107),Z5780,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7753 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R (R Z4615 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4883 u114 114),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u94 Z1116 94),Z5468,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u57 Z2100 57),Z6724,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3613⟩,⟨⟨(R u7 Z340 7),(R (R Z5026 u43 43) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1387,(R (R Z5589 u43 43) u107 107),Z1387,Z1387⟩,⟨(R u121 Z2548 121),Z6924,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3862⟩,⟨⟨Z647,Z5270,Z647,Z647⟩,⟨Z1606,(R Z5695 u114 114),Z1606,Z1606⟩,⟨Z2876,Z7461,Z2876,Z2876⟩,Z4364⟩,⟨⟨(R u65 Z845 65),Z5369,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,(R (R (R Z5796 u43 43) u107 107) u114 114),Z1893,Z1893⟩,Z3331,Z4716⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4927,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u71 Z1169 71),Z5485,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 Z2256 44),Z6772,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3661⟩,⟨⟨(R u65 Z427 65),Z5056,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1437 84),(R (R Z5622 u43 43) u107 107),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u116 Z2647 116),(R Z6993 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3885⟩,⟨⟨(R u94 Z692 94),(R Z5286 u114 114),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u65 Z1692 65),Z5715,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2955 121),(R Z7589 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4462⟩,⟨⟨(R Z915 u114 114),(R (R Z5387 u43 43) u107 107),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z5812 u43 43) u107 107),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,Z3388,Z4787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5419,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u71 Z2018 71),(R Z5854 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3500⟩,⟨⟨Z293,(R Z4960 u114 114),Z293,Z293⟩,⟨(R u57 Z1248 57),(R Z5526 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6811,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3775⟩,⟨⟨(R Z515 u43 43),Z5220,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5657 u114 114),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2764,Z7241,Z2764,Z2764⟩,Z4194⟩,⟨⟨(R u71 Z751 71),Z5319,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1761 u114 114),(R (R Z5756 u43 43) u107 107),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u121 Z3048 121),Z7698,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4590 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1075,(R Z5448 u114 114),Z1075,Z1075⟩,⟨(R u104 Z2073 104),Z6041,(R u104 Z2073 104),(R u104 Z2073 104)⟩,Z3550⟩,⟨⟨(R u71 Z327 71),(R Z5006 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u94 (R u74 Z1326 74) 94),(R (R Z5557 u43 43) u107 107),(R u94 (R u74 Z1326 74) 94),(R u94 (R u74 Z1326 74) 94)⟩,⟨(R Z2453 u107 107),Z6848,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3827⟩,⟨⟨(R u74 Z575 74),Z5251,(R u74 Z575 74),(R u74 Z575 74)⟩,⟨Z1589,(R (R Z5676 u43 43) u107 107),Z1589,Z1589⟩,⟨Z2859,Z7402,Z2859,Z2859⟩,Z4266⟩,⟨⟨Z802,(R (R Z5354 u43 43) u107 107),Z802,Z802⟩,⟨(R u44 Z1827 44),Z5784,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z3254,Z7781,Z3254,Z3254⟩,Z4632⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4890 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),Z5472,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),Z6750,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3617⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5033,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1391,Z5595,Z1391,Z1391⟩,⟨(R (R Z2581 u52 52) u54 54),Z6939,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3873⟩,⟨⟨Z652,Z5274,Z652,Z652⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5700,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2903 u40 40) u52 52) u64 64),Z7505,(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R (R Z2903 u40 40) u52 52) u64 64)⟩,(R (R Z4387 u43 43) u107 107)⟩,⟨⟨(R u65 Z853 65),Z5375,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1903,(R (R Z5800 u43 43) u107 107),Z1903,Z1903⟩,Z3351,(R (R Z4742 u43 43) u107 107)⟩⟩,⟨⟨⟨Z189,Z4933,Z189,Z189⟩,⟨Z1177,Z5492,Z1177,Z1177⟩,⟨(R u44 Z2260 44),(R Z6783 u28 28),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3677⟩,⟨⟨(R u74 Z470 74),Z5200,(R u74 Z470 74),(R u74 Z470 74)⟩,⟨Z1443,(R Z5626 u114 114),Z1443,Z1443⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7009,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3983⟩,⟨⟨(R u7 Z710 7),Z5294,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),Z5730,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2962 121),(R Z7596 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4477 u43 43) u107 107)⟩,⟨⟨(R u84 Z944 84),Z5392,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u104 Z1951 104),(R (R Z5816 u43 43) u107 107),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3427,Z4799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4836,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1044,(R Z5425 u114 114),Z1044,Z1044⟩,⟨(R u71 Z2023 71),(R Z5858 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3506⟩,⟨⟨Z297,(R (R Z4982 u43 43) u107 107),Z297,Z297⟩,⟨(R u121 Z1274 121),Z5532,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2429,Z6822,Z2429,Z2429⟩,Z3782⟩,⟨⟨Z525,Z5227,Z525,Z525⟩,⟨(R u126 (R u94 Z1542 94) 126),Z5661,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7258,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R (R Z4218 u43 43) u107 107)⟩,⟨⟨Z771,Z5328,Z771,Z771⟩,⟨Z1771,(R (R Z5760 u43 43) u107 107),Z1771,Z1771⟩,⟨(R Z3069 u107 107),(R Z7735 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩,(R (R (R Z4600 u43 43) u107 107) u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4871 u43 43) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1082,Z5453,Z1082,Z1082⟩,⟨(R u104 Z2077 104),Z6714,(R u104 Z2077 104),(R u104 Z2077 104)⟩,Z3568⟩,⟨⟨(R u71 Z331 71),Z5017,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1363 u28 28),(R Z5576 u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u104 Z2489 104),Z6862,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3832⟩,⟨⟨(R Z597 u108 108),Z5256,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1595,(R Z5681 u114 114),Z1595,Z1595⟩,⟨Z2865,Z7437,Z2865,Z2865⟩,Z4306⟩,⟨⟨Z808,Z5358,Z808,Z808⟩,⟨(R u116 (R u104 Z1850 104) 116),Z5788,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7822,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,(R Z4683 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4896,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5476 u43 43) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,Z6755,Z2136,Z2136⟩,Z3633⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5042 u114 114),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1424,Z5606,Z1424,Z1424⟩,⟨Z2613,(R Z6961 u28 28),Z2613,Z2613⟩,Z3877⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R (R Z5278 u43 43) u107 107),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1640,Z5704,Z1640,Z1640⟩,⟨(R u116 (R u104 Z2923 104) 116),(R Z7524 u28 28),(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩,Z4422⟩,⟨⟨Z864,Z5379,Z864,Z864⟩,⟨Z1914,(R (R (R Z5804 u43 43) u107 107) u114 114),Z1914,Z1914⟩,Z3357,Z4773⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4941,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1202,Z5501,Z1202,Z1202⟩,⟨(R u44 (R Z2266 u43 43) 44),Z6790,(R u44 (R Z2266 u43 43) 44),(R u44 (R Z2266 u43 43) 44)⟩,Z3713⟩,⟨⟨(R u74 Z481 74),Z5205,(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5632 u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u116 Z2709 116),Z7188,(R u116 Z2709 116),(R u116 Z2709 116)⟩,(R (R Z4016 u43 43) u107 107)⟩,⟨⟨(R u7 Z719 7),(R Z5302 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,(R Z5739 u114 114),Z1712,Z1712⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7634,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4490 u114 114)⟩,⟨⟨(R u84 Z950 84),Z5398,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1977,Z5821,Z1977,Z1977⟩,Z3445,Z4805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4812,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5407 u114 114),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u7 Z1996 7),Z5835,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3469⟩,⟨⟨Z247,Z4947,Z247,Z247⟩,⟨(R u84 Z1221 84),Z5511,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6799,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3738⟩,⟨⟨(R u74 Z487 74),Z5211,(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R u94 Z1478 94),(R Z5642 u114 114),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2735,Z7194,Z2735,Z2735⟩,Z4072⟩,⟨⟨(R u71 Z739 71),Z5311,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1734,Z5748,Z1734,Z1734⟩,⟨(R u57 Z3020 57),Z7659,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4510⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4844,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1058,Z5435,Z1058,Z1058⟩,⟨(R u104 Z2062 104),Z5864,(R u104 Z2062 104),(R u104 Z2062 104)⟩,Z3530⟩,⟨⟨(R u71 Z319 71),(R (R Z4993 u43 43) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1282,Z5549,Z1282,Z1282⟩,⟨Z2441,Z6833,Z2441,Z2441⟩,Z3801⟩,⟨⟨Z546,(R (R Z5238 u43 43) u107 107),Z546,Z546⟩,⟨Z1553,Z5668,Z1553,Z1553⟩,⟨Z2830,(R Z7322 u28 28),Z2830,Z2830⟩,Z4243⟩,⟨⟨Z780,(R (R Z5343 u43 43) u107 107),Z780,Z780⟩,⟨Z1814,(R Z5777 u114 114),Z1814,Z1814⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7747 u28 28),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,(R (R Z4610 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4877 u114 114),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u94 Z1104 94),(R (R Z5464 u43 43) u107 107),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u104 Z2082 104),(R Z6721 u28 28),(R u104 Z2082 104),(R u104 Z2082 104)⟩,Z3594⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5023 u43 43) u107 107) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1384,Z5585,Z1384,Z1384⟩,⟨(R u57 Z2518 57),Z6906,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3859⟩,⟨⟨Z641,Z5266,Z641,Z641⟩,⟨Z1602,Z5690,Z1602,Z1602⟩,⟨Z2873,Z7453,Z2873,Z2873⟩,(R (R Z4334 u43 43) u107 107)⟩,⟨⟨(R u1 Z823 1),(R (R Z5364 u43 43) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 (R u104 Z1863 104) 116),(R (R Z5793 u43 43) u107 107),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,Z3318,Z4700⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4921,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1163 71),Z5481,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 Z2253 44),Z6768,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3647⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z5052,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u84 Z1431 84),(R (R Z5617 u43 43) u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u116 Z2644 116),Z6983,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3882⟩,⟨⟨(R u94 (R u74 Z684 74) 94),(R (R Z5283 u43 43) u107 107),(R u94 (R u74 Z684 74) 94),(R u94 (R u74 Z684 74) 94)⟩,⟨(R u1 Z1666 1),Z5712,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2946 57),(R Z7578 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4447 u114 114)⟩,⟨⟨(R u84 Z892 84),(R (R (R Z5384 u43 43) u107 107) u114 114),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1923,(R (R Z5809 u43 43) u107 107),Z1923,Z1923⟩,Z3376,Z4779⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4824,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5413,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5850,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3489⟩,⟨⟨Z269,Z4954,Z269,Z269⟩,⟨Z1235,Z5522,Z1235,Z1235⟩,⟨Z2336,(R Z6808 u28 28),Z2336,Z2336⟩,Z3762⟩,⟨⟨(R u74 Z491 74),(R Z5216 u114 114),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1499 u125 125),Z5650,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2757,(R Z7217 u28 28),Z2757,Z2757⟩,Z4116⟩,⟨⟨(R u71 Z746 71),Z5315,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1756,(R (R Z5753 u43 43) u107 107),Z1756,Z1756⟩,⟨(R u57 Z3033 57),(R Z7690 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4556 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4857,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1072,(R (R Z5445 u43 43) u107 107),Z1072,Z1072⟩,⟨(R u104 Z2070 104),Z5870,(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3546⟩,⟨⟨(R u71 Z324 71),Z4999,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R (R Z5553 u43 43) u107 107) u114 114),(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R (R Z1314 u10 10) u28 28) u30 30)⟩,⟨(R Z2450 u107 107),(R Z6842 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3823⟩,⟨⟨(R u44 Z564 44),Z5248,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1566,(R (R Z5673 u43 43) u107 107),Z1566,Z1566⟩,⟨Z2854,(R Z7355 u28 28),Z2854,Z2854⟩,Z4248⟩,⟨⟨Z791,Z5351,Z791,Z791⟩,⟨Z1818,Z5781,Z1818,Z1818⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7767 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R Z4616 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4887,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u94 Z1119 94),Z5469,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u57 Z2102 57),Z6725,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3614⟩,⟨⟨(R u7 Z342 7),(R (R Z5027 u43 43) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1388,Z5590,Z1388,Z1388⟩,⟨(R u121 Z2550 121),Z6925,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3864⟩,⟨⟨Z649,(R Z5271 u114 114),Z649,Z649⟩,⟨Z1614,(R Z5696 u114 114),Z1614,Z1614⟩,⟨Z2878,Z7487,Z2878,Z2878⟩,Z4367⟩,⟨⟨(R u65 Z847 65),Z5371,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1899,(R (R Z5797 u43 43) u107 107),Z1899,Z1899⟩,Z3333,Z4724⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4929,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u71 Z1171 71),Z5486,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u44 Z2257 44),Z6779,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3663⟩,⟨⟨(R u65 Z428 65),Z5193,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1438 84),(R (R Z5623 u43 43) u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2665,(R Z6994 u28 28),Z2665,Z2665⟩,Z3886⟩,⟨⟨(R u94 (R u74 Z695 74) 94),Z5287,(R u94 (R u74 Z695 74) 94),(R u94 (R u74 Z695 74) 94)⟩,⟨(R u65 Z1694 65),Z5716,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2956 121),(R Z7590 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4464⟩,⟨⟨Z917,(R (R Z5388 u43 43) u107 107),Z917,Z917⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R Z5813 u43 43) u107 107),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,Z3422,Z4789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4831,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1017 84),Z5421,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2019 71),(R Z5855 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3501⟩,⟨⟨Z294,Z4962,Z294,Z294⟩,⟨(R u121 Z1265 121),Z5529,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6815,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3776⟩,⟨⟨(R Z518 u43 43),Z5221,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5658,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7248 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4195⟩,⟨⟨Z758,Z5323,Z758,Z758⟩,⟨(R Z1762 u114 114),(R (R Z5757 u43 43) u107 107),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u121 Z3055 121),Z7705,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4592 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4868 u43 43) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,Z5449,Z1076,Z1076⟩,⟨(R u104 Z2074 104),Z6313,(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z3563⟩,⟨⟨(R u71 Z328 71),Z5008,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u94 (R u74 Z1331 74) 94),(R (R Z5558 u43 43) u107 107),(R u94 (R u74 Z1331 74) 94),(R u94 (R u74 Z1331 74) 94)⟩,⟨Z2454,Z6849,Z2454,Z2454⟩,Z3828⟩,⟨⟨(R u74 Z583 74),(R Z5252 u114 114),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1591,(R (R Z5677 u43 43) u107 107),Z1591,Z1591⟩,⟨Z2860,Z7403,Z2860,Z2860⟩,(R (R Z4279 u43 43) u107 107)⟩,⟨⟨Z803,Z5355,Z803,Z803⟩,⟨(R u44 Z1833 44),Z5785,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z3256,Z7797,Z3256,Z3256⟩,Z4644⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4891 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5473 u43 43) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),Z6751,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3619⟩,⟨⟨(R u71 Z365 71),Z5034,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1392,Z5596,Z1392,Z1392⟩,⟨(R (R Z2582 u52 52) u54 54),Z6950,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3874⟩,⟨⟨Z654,Z5275,Z654,Z654⟩,⟨(R u94 Z1633 94),Z5701,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z7513,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,Z4408⟩,⟨⟨(R u65 Z854 65),(R Z5376 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1905,(R (R Z5801 u43 43) u107 107),Z1905,Z1905⟩,Z3352,(R Z4745 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4935,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,(R Z5494 u114 114),Z1182,Z1182⟩,⟨(R u44 Z2261 44),Z6784,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3707⟩,⟨⟨(R u74 Z476 74),(R Z5202 u114 114),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1447,Z5627,Z1447,Z1447⟩,⟨(R u116 Z2700 116),Z7173,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3984⟩,⟨⟨(R u7 Z713 7),Z5296,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),(R Z5732 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2963 121),Z7597,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4478 u43 43) u107 107)⟩,⟨⟨(R u84 Z945 84),Z5394,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u104 Z1954 104),(R Z5817 u114 114),(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3428,Z4800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4837,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1046,Z5429,Z1046,Z1046⟩,⟨(R u104 Z2057 104),(R Z5859 u114 114),(R u104 Z2057 104),(R u104 Z2057 104)⟩,Z3517⟩,⟨⟨Z298,Z4983,Z298,Z298⟩,⟨(R u121 Z1276 121),Z5540,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2430,(R Z6829 u28 28),Z2430,Z2430⟩,Z3783⟩,⟨⟨(R Z541 u107 107),(R Z5229 u114 114),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R Z5663 u43 43) u107 107),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R Z2771 u125 125),Z7262,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z4219 u43 43) u107 107)⟩,⟨⟨Z774,(R (R Z5331 u43 43) u107 107),Z774,Z774⟩,⟨(R Z1787 u43 43),Z5771,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z3071,(R Z7738 u28 28),Z3071,Z3071⟩,(R (R Z4602 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4872 u43 43) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1088,Z5454,Z1088,Z1088⟩,⟨(R u104 Z2078 104),Z6716,(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z3570⟩,⟨⟨(R u71 Z332 71),Z5018,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1368,Z5579,Z1368,Z1368⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z6868,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3833⟩,⟨⟨Z599,Z5257,Z599,Z599⟩,⟨Z1597,Z5683,Z1597,Z1597⟩,⟨Z2866,(R Z7444 u28 28),Z2866,Z2866⟩,Z4307⟩,⟨⟨Z809,Z5359,Z809,Z809⟩,⟨(R u104 Z1851 104),(R (R Z5789 u43 43) u107 107),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7831,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,(R Z4687 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4897,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5477 u43 43) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 Z2138 44),Z6756,(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3641⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5043 u114 114),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1427,(R (R Z5608 u43 43) u107 107),Z1427,Z1427⟩,⟨Z2632,Z6965,Z2632,Z2632⟩,Z3878⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z5279 u43 43) u107 107) u114 114),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨(R u94 Z1643 94),Z5705,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u57 Z2939 57),Z7531,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4428⟩,⟨⟨Z873,Z5380,Z873,Z873⟩,⟨Z1919,(R (R (R Z5805 u43 43) u107 107) u114 114),Z1919,Z1919⟩,Z3359,Z4774⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4942,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1203 u20 20),Z5504,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u44 (R Z2267 u43 43) 44),Z6794,(R u44 (R Z2267 u43 43) 44),(R u44 (R Z2267 u43 43) 44)⟩,Z3725⟩,⟨⟨(R u74 Z482 74),Z5206,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5636,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7189,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,(R Z4027 u114 114)⟩,⟨⟨(R u7 Z722 7),Z5303,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1723,(R Z5741 u114 114),Z1723,Z1723⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7636,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4494⟩,⟨⟨(R u84 Z952 84),Z5401,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1990 7),(R Z5823 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3451,Z4806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4813,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5408,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u7 Z1997 7),Z5836,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3470⟩,⟨⟨Z265,Z4948,Z265,Z265⟩,⟨Z1224,(R (R Z5512 u43 43) u107 107),Z1224,Z1224⟩,⟨(R (R Z2320 u46 46) u61 61),Z6800,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3739⟩,⟨⟨(R u74 Z488 74),Z5212,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u94 Z1481 94),Z5643,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7195,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4086 u43 43) u107 107)⟩,⟨⟨(R u71 Z740 71),Z5312,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1740,Z5750,Z1740,Z1740⟩,⟨(R u57 Z3022 57),Z7660,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4536⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4846,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1062,(R Z5437 u114 114),Z1062,Z1062⟩,⟨(R u104 Z2064 104),Z5866,(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z3531⟩,⟨⟨(R u71 Z320 71),Z4995,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1288,Z5550,Z1288,Z1288⟩,⟨Z2443,(R Z6839 u28 28),Z2443,Z2443⟩,Z3803⟩,⟨⟨Z551,Z5239,Z551,Z551⟩,⟨Z1554,Z5669,Z1554,Z1554⟩,⟨Z2836,Z7332,Z2836,Z2836⟩,Z4244⟩,⟨⟨Z782,Z5344,Z782,Z782⟩,⟨(R Z1815 u107 107),(R Z5778 u114 114),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z3211,(R Z7748 u28 28),Z3211,Z3211⟩,(R (R Z4612 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u94 Z1107 94),Z5466,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2083,Z6722,Z2083,Z2083⟩,Z3595⟩,⟨⟨(R u7 Z337 7),(R (R Z5024 u43 43) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1385,Z5586,Z1385,Z1385⟩,⟨(R u121 Z2544 121),Z6910,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3860⟩,⟨⟨Z644,Z5267,Z644,Z644⟩,⟨Z1603,Z5692,Z1603,Z1603⟩,⟨Z2874,Z7454,Z2874,Z2874⟩,(R (R Z4335 u43 43) u107 107)⟩,⟨⟨(R u65 Z840 65),(R Z5367 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R (R Z5794 u43 43) u107 107),Z1871,Z1871⟩,Z3322,Z4704⟩⟩,⟨⟨⟨Z163,Z4925,Z163,Z163⟩,⟨(R u71 Z1165 71),(R Z5482 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 Z2254 44),(R Z6769 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3649⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z5054,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u84 Z1434 84),(R (R Z5618 u43 43) u107 107),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u116 Z2645 116),Z6985,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3883⟩,⟨⟨(R u74 Z689 74),(R (R Z5284 u43 43) u107 107),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u1 Z1672 1),Z5713,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2947 57),Z7581,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4450⟩,⟨⟨(R u84 Z902 84),(R (R Z5385 u43 43) u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1924,(R (R Z5810 u43 43) u107 107),Z1924,Z1924⟩,Z3382,Z4781⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4825,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5416,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5852,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3491⟩,⟨⟨Z270,Z4955,Z270,Z270⟩,⟨(R u57 Z1239 57),(R (R Z5523 u43 43) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6809,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3763⟩,⟨⟨(R u74 Z492 74),Z5217,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5652,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2758,Z7220,Z2758,Z2758⟩,Z4190⟩,⟨⟨(R u71 Z748 71),Z5317,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1759 u114 114),(R (R Z5754 u43 43) u107 107),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u121 Z3045 121),(R Z7691 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4580⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4859 u43 43) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1073,Z5446,Z1073,Z1073⟩,⟨(R u104 Z2071 104),Z5871,(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3547⟩,⟨⟨(R u71 Z325 71),Z5000,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u94 Z1315 94),(R (R Z5554 u43 43) u107 107),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2451,(R Z6845 u28 28),Z2451,Z2451⟩,Z3825⟩,⟨⟨(R u74 Z573 74),(R (R Z5249 u43 43) u107 107),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨Z1586,(R (R (R Z5674 u43 43) u107 107) u114 114),Z1586,Z1586⟩,⟨Z2855,Z7362,Z2855,Z2855⟩,Z4251⟩,⟨⟨Z797,Z5352,Z797,Z797⟩,⟨(R u44 Z1820 44),Z5782,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7769,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R Z4619 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4888,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1125 u118 118),Z5470,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2115 121),Z6748,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3615⟩,⟨⟨(R u71 Z361 71),(R Z5030 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1389,Z5591,Z1389,Z1389⟩,⟨(R u121 Z2551 121),Z6926,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3866⟩,⟨⟨Z650,Z5272,Z650,Z650⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5698,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R Z7491 u28 28),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,Z4372⟩,⟨⟨(R u65 Z849 65),Z5372,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1900,(R (R Z5798 u43 43) u107 107),Z1900,Z1900⟩,Z3335,Z4736⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4931 u114 114),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u71 Z1174 71),(R Z5488 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2258 44),Z6780,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3674⟩,⟨⟨(R u65 Z431 65),Z5196,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1439,(R (R Z5624 u43 43) u107 107),Z1439,Z1439⟩,⟨(R u116 Z2697 116),Z7001,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3907⟩,⟨⟨Z705,Z5289,Z705,Z705⟩,⟨(R u65 Z1695 65),(R (R Z5722 u43 43) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2957 121),(R Z7591 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4473⟩,⟨⟨(R Z938 u20 20),(R (R Z5389 u43 43) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5814 u43 43) u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3424,(R (R Z4790 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4832 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R (R Z5422 u43 43) u107 107),Z1023,Z1023⟩,⟨(R u71 Z2021 71),(R Z5856 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3503⟩,⟨⟨Z295,Z4967,Z295,Z295⟩,⟨(R u121 Z1270 121),Z5530,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2401,Z6818,Z2401,Z2401⟩,Z3778⟩,⟨⟨(R Z519 u43 43),Z5223,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u126 (R u94 Z1539 94) 126),Z5659,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7249 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z4204⟩,⟨⟨Z761,Z5326,Z761,Z761⟩,⟨(R Z1764 u114 114),(R (R Z5758 u43 43) u107 107),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u121 Z3057 121),(R Z7733 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R Z4594 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4869 u43 43) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,Z5451,Z1077,Z1077⟩,⟨(R u104 Z2075 104),Z6457,(R u104 Z2075 104),(R u104 Z2075 104)⟩,Z3564⟩,⟨⟨(R u71 Z329 71),Z5010,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1341,Z5564,Z1341,Z1341⟩,⟨(R u44 Z2461 44),Z6853,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3829⟩,⟨⟨(R u74 Z584 74),Z5253,(R u74 Z584 74),(R u74 Z584 74)⟩,⟨Z1592,(R (R Z5678 u43 43) u107 107),Z1592,Z1592⟩,⟨Z2862,(R Z7413 u28 28),Z2862,Z2862⟩,(R (R Z4280 u43 43) u107 107)⟩,⟨⟨Z805,Z5356,Z805,Z805⟩,⟨(R u104 Z1845 104),Z5786,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z3257,Z7802,Z3257,Z3257⟩,Z4656⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4893 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5474 u43 43) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),Z6753,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3620⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5036 u114 114),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1393,Z5597,Z1393,Z1393⟩,⟨(R Z2585 u54 54),Z6952,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3875⟩,⟨⟨(R (R Z673 u10 10) u30 30),Z5276,(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨(R u94 Z1635 94),Z5702,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u116 (R u104 Z2910 104) 116),Z7515,(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩,Z4415⟩,⟨⟨(R u65 Z856 65),Z5377,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1908,(R (R (R Z5802 u43 43) u107 107) u114 114),Z1908,Z1908⟩,Z3353,Z4749⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4936,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1197,(R Z5497 u114 114),Z1197,Z1197⟩,⟨(R u44 Z2262 44),Z6785,(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3710⟩,⟨⟨(R u74 Z479 74),Z5203,(R u74 Z479 74),(R u74 Z479 74)⟩,⟨Z1461,Z5629,Z1461,Z1461⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7179,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3991⟩,⟨⟨(R u7 Z714 7),(R Z5298 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),Z5736,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7598,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R Z4479 u43 43) u107 107)⟩,⟨⟨(R u84 Z947 84),Z5395,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u104 Z1963 104),Z5818,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3430,Z4801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4840 u43 43) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1049,Z5431,Z1049,Z1049⟩,⟨(R u104 Z2058 104),(R Z5860 u114 114),(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z3519⟩,⟨⟨(R u7 Z315 7),(R Z4985 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1277 121),(R (R Z5542 u43 43) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2431,Z6830,Z2431,Z2431⟩,Z3784⟩,⟨⟨(R Z543 u107 107),Z5232,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5664,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2825,Z7265,Z2825,Z2825⟩,(R (R Z4220 u43 43) u107 107)⟩,⟨⟨Z777,Z5332,Z777,Z777⟩,⟨Z1788,(R Z5774 u114 114),Z1788,Z1788⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7740 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R (R Z4603 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4873 u43 43) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5458 u114 114),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 Z2079 104),Z6717,(R u104 Z2079 104),(R u104 Z2079 104)⟩,Z3575⟩,⟨⟨(R u71 Z333 71),Z5020,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1373,Z5581,Z1373,Z1373⟩,⟨Z2507,Z6902,Z2507,Z2507⟩,Z3837⟩,⟨⟨Z609,Z5258,Z609,Z609⟩,⟨Z1598,Z5684,Z1598,Z1598⟩,⟨Z2868,(R Z7445 u28 28),Z2868,Z2868⟩,Z4308⟩,⟨⟨Z810,Z5360,Z810,Z810⟩,⟨(R u116 (R u104 Z1856 104) 116),(R (R (R Z5790 u43 43) u107 107) u114 114),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,(R (R Z3261 u125 125) u128 128),(R Z4688 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4899,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5478 u43 43) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2161 u10 10) u46 46),Z6757,(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,Z3642⟩,⟨⟨(R u1 Z398 1),(R Z5045 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1428 84),Z5610,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2635 u52 52),Z6973,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3879⟩,⟨⟨(R u74 Z679 74),(R (R Z5280 u43 43) u107 107),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u94 Z1644 94),Z5706,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u57 Z2940 57),Z7532,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4434 u43 43) u107 107)⟩,⟨⟨Z882,Z5381,Z882,Z882⟩,⟨Z1920,(R (R (R Z5806 u43 43) u107 107) u114 114),Z1920,Z1920⟩,Z3372,(R (R Z4775 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4944,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1205 u20 20),Z5506,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2295,Z6795,Z2295,Z2295⟩,Z3729⟩,⟨⟨(R u74 Z484 74),Z5207,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u94 Z1474 94),(R Z5638 u114 114),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7191,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,(R Z4028 u114 114)⟩,⟨⟨(R u7 Z723 7),Z5305,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,(R Z5742 u114 114),Z1724,Z1724⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7643 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4498⟩,⟨⟨Z969,(R Z5403 u114 114),Z969,Z969⟩,⟨(R u7 Z1992 7),(R Z5826 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3454,Z4808⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23150 ok23150)
