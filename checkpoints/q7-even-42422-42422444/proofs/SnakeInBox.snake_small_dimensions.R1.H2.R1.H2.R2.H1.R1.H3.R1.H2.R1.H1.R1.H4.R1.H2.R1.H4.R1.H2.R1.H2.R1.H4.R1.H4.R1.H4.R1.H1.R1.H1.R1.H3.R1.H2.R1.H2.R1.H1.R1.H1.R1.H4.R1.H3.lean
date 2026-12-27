import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s27270 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954868679756480523) (lf 155653) (lf 155653)) (node (lf 11611185285) (lf 12886310976) (lf 11611185285) (lf 11611185285)) (node (lf 113813212455107) (lf 1117012568046501978) (lf 113813212455107) (lf 113813212455107)) (node (lf 17114783927) (lf 7231844334202947633172) (lf 17114783927) (lf 17114783927))) (node (node (lf 6346382602072256233604) (lf 819754091852234776) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 8486457135990288580660) (lf 7449485359) (lf 7449485359)) (node (lf 14295916741) (lf 9372063008604333998182) (lf 14295916741) (lf 14295916741)) (node (lf 3293455) (lf 7305631313796454940698) (lf 3293455) (lf 3293455))) (node (node (lf 117110136283269) (lf 1008923970718318616) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505322647) (lf 117659958689846) (lf 135802505322647) (lf 135802505322647)) (node (lf 1144037465017401502) (lf 138001058676774) (lf 1144037465017401502) (lf 1144037465017401502)) (node (lf 3211591) (lf 1044939579503476798) (lf 3211591) (lf 3211591))) (node (node (lf 8117414157133615890572) (lf 7822284264148849655836) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557105825) (lf 981890277923422272) (lf 106115557105825) (lf 106115557105825)) (node (lf 136355080093924) (lf 7674521151578461880332) (lf 136355080093924) (lf 136355080093924)) (lf 123151744958475))) (node (node (node (lf 1597579) (lf 14227767307) (lf 1597579) (lf 1597579)) (node (lf 12282290339) (lf 1117012565899018330) (lf 12282290339) (lf 12282290339)) (node (lf 1695823) (lf 119860995244116) (lf 1695823) (lf 1695823)) (node (lf 2105595) (lf 8560081965106489327636) (lf 2105595) (lf 2105595))) (node (node (lf 1695919) (lf 981884780365135896) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 15302295604) (lf 16040583343) (lf 16040583343)) (node (lf 16577650887) (lf 1130488178797658132) (lf 16577650887) (lf 16577650887)) (node (lf 3375389) (lf 7231862355198526914592) (lf 3375389) (lf 3375389))) (node (node (lf 100066162565266) (lf 1117019159478976536) (lf 100066162565266) (lf 100066162565266)) (node (lf 16711688377) (lf 136351656640566) (lf 16711688377) (lf 16711688377)) (node (lf 123709890896033) (lf 134702523875376) (lf 123709890896033) (lf 123709890896033)) (node (lf 3359063) (lf 8781587036667273412678) (lf 3359063) (lf 3359063))) (node (node (lf 1564831) (lf 1035940074951065628) (lf 1564831) (lf 1564831)) (node (lf 15235326147) (lf 117660629778496) (lf 15235326147) (lf 15235326147)) (node (lf 7449747505) (lf 7305631306099873546252) (lf 7449747505) (lf 7449747505)) (lf 1008892084880637963))) (node (node (node (lf 10000375941) (lf 139653278687358) (lf 10000375941) (lf 10000375941)) (node (lf 12416589989) (lf 8043600170231632674868) (lf 12416589989) (lf 12416589989)) (node (lf 1958095) (lf 123159664394326) (lf 1958095) (lf 1958095)) (node (lf 17114783935) (lf 5903651740395191353366) (lf 17114783935) (lf 17114783935))) (node (node (lf 11879587985) (lf 105557948629016) (lf 11879587985) (lf 11879587985)) (node (lf 3557187619) (lf 12214288438) (lf 3557187619) (lf 3557187619)) (node (lf 190221619118106) (lf 1130514567211335702) (lf 190221619118106) (lf 190221619118106)) (node (lf 3162411) (lf 1044936279357980704) (lf 3162411) (lf 3162411))) (node (node (lf 85232590957989897410068490) (lf 810733699665920028) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244527) (lf 126450682888250) (lf 35738356244527) (lf 35738356244527)) (node (lf 9003056068993060733092) (lf 138004682702958) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3285391)) (node (node (lf 864779649745649808) (lf 9150566931048665137180) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 117111747289221) (lf 9150620994035402981440) (lf 117111747289221) (lf 117111747289221)) (node (lf 2056439) (lf 855785093665898508) (lf 2056439) (lf 2056439)) (lf 136350985551883))) (node (node (node (lf 1155211) (lf 1008892084880637976) (lf 1155211) (lf 1155211)) (node (lf 95669055742090) (lf 8265006135112823734324) (lf 95669055742090) (lf 95669055742090)) (node (lf 6107586627) (lf 126458467762266) (lf 6107586627) (lf 6107586627)) (node (lf 3285391) (lf 828759098526138390) (lf 3285391) (lf 3285391))) (node (node (lf 7748434236364146507923) (lf 136347495497752) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 1116992771199664182) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101288655) (lf 1130496975696117792) (lf 15101288655) (lf 15101288655)) (node (lf 3359035) (lf 1071957877524906022) (lf 3359035) (lf 3359035))) (node (node (lf 1279038238836817932) (lf 8486322014807327686684) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1144019871287656606) (lf 125358956036154) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 131407143297191) (lf 1130534363923857512) (lf 131407143297191) (lf 131407143297191)) (lf 3408255)) (node (node (lf 15235080355) (lf 125356406571060) (lf 15235080355) (lf 15235080355)) (node (lf 127008023109831) (lf 136354743648328) (lf 127008023109831) (lf 127008023109831)) (node (lf 8523817079) (lf 7674521155976508391444) (lf 8523817079) (lf 8523817079)) (lf 12214951990)))) (node (node (node (node (lf 286731) (lf 12885426187) (lf 286731) (lf 286731)) (node (lf 15369281669) (lf 117661435789398) (lf 15369281669) (lf 15369281669)) (node (lf 981897982156300426) (lf 126459139686502) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 9372063017957162926262) (lf 6493992585651732906004) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 253963) (lf 954862082686615576) (lf 253963) (lf 253963)) (node (lf 4228243495) (lf 8043744285419708792884) (lf 4228243495) (lf 4228243495)) (node (lf 14295802005) (lf 1130488178260787212) (lf 14295802005) (lf 14295802005)) (node (lf 3211543) (lf 828753601236353050) (lf 3211543) (lf 3211543))) (node (node (lf 954862087049461892) (lf 14630469656) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076626847213796245654) (lf 8486484158687564480566) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 23623114784) (lf 1130517866820010022) (lf 23623114784) (lf 23623114784)) (node (lf 3408201) (lf 1044942878038360132) (lf 3408201) (lf 3408201))) (node (node (lf 4228128799) (lf 1026926278626246684) (lf 4228128799) (lf 4228128799)) (node (lf 7121298999747529801888) (lf 1144019866924679232) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 140203773452463) (lf 6272586616372495335436) (lf 140203773452463) (lf 140203773452463)) (lf 94568469200907))) (node (node (node (lf 873787397950750852) (lf 14362001419) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 15503646887) (lf 136354744074360) (lf 15503646887) (lf 15503646887)) (node (lf 5302214727) (lf 9150593983432754987092) (lf 5302214727) (lf 5302214727)) (node (lf 2105565) (lf 891813891221798932) (lf 2105565) (lf 2105565))) (node (node (lf 3288473613) (lf 1116992771199516696) (lf 3288473613) (lf 3288473613)) (node (lf 1369129474381430800) (lf 136351522422836) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16711868629) (lf 1130507970007253012) (lf 16711868629) (lf 16711868629)) (node (lf 3522845) (lf 7231871362397781671968) (lf 3522845) (lf 3522845))) (node (node (lf 963870386419851410) (lf 810742501396086812) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1414164371814629402) (lf 112163071459386) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 141302345375905) (lf 1130514568956166192) (lf 141302345375905) (lf 141302345375905)) (lf 3359067)) (node (node (lf 53330676293661) (lf 1026937273742688284) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161633475) (lf 119859653066816) (lf 14161633475) (lf 14161633475)) (node (lf 7047094321) (lf 7674584201973245181964) (lf 7047094321) (lf 7047094321)) (lf 1144000075715018763))) (node (node (node (lf 13221666949) (lf 16644137080) (lf 13221666949) (lf 13221666949)) (node (lf 1908901) (lf 864790088797077556) (lf 1908901) (lf 1908901)) (node (lf 6510223433) (lf 1117018066275729494) (lf 6510223433) (lf 6510223433)) (node (lf 17249067233) (lf 828747003898052630) (lf 17249067233) (lf 17249067233))) (node (node (lf 1543675923) (lf 1008911876090232856) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 918839889314185270) (lf 12148170915) (lf 12148170915)) (node (lf 9224362949183415074970) (lf 1130491477735243802) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178801) (lf 828755800930730020) (lf 3178801) (lf 3178801))) (node (node (lf 711654513434574986) (lf 8486313007608072929308) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 69823350956079) (lf 1671226) (lf 69823350956079) (lf 69823350956079)) (node (lf 61029942616135) (lf 1130531062570352702) (lf 61029942616135) (lf 61029942616135)) (lf 3375481)) (node (node (lf 1008911880453079184) (lf 9150593952646429409308) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 954875284410613892) (lf 9372062987713613070400) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2056419) (lf 1044936278015803404) (lf 2056419) (lf 2056419)) (lf 112162266054667))) (node (node (node (lf 1155085) (lf 1116978477548142616) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 9371810779537410097204) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916691) (lf 1035953273654001760) (lf 14295916691) (lf 14295916691)) (node (lf 3514795) (lf 8781442895090918227990) (lf 3514795) (lf 3514795))) (node (node (lf 46731190542357) (lf 126457528238104) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857884217955877012) (lf 125358017265718) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 17114603727) (lf 1130514567882424352) (lf 17114603727) (lf 17114603727)) (node (lf 3522875) (lf 936849888971980842) (lf 3522875) (lf 3522875))) (node (node (lf 86322065875085) (lf 864776894657544220) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 1117015860944044090) (lf 1581121) (lf 1581121)) (node (lf 9076843046387410583718) (lf 6051198665889813790732) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 85763786211339)) (node (node (lf 1351717) (lf 954863188104085558) (lf 1351717) (lf 1351717)) (node (lf 126458200178887) (lf 17046683720) (lf 126458200178887) (lf 126458200178887)) (node (lf 8523800679) (lf 6125012668180596998164) (lf 8523800679) (lf 8523800679)) (lf 13690683403)))) (node (node (node (node (lf 548899) (lf 126453166161992) (lf 548899) (lf 548899)) (node (lf 125906229436549) (lf 125358554054740) (lf 125906229436549) (lf 125906229436549)) (node (lf 112713566560397) (lf 1144040762880540774) (lf 112713566560397) (lf 112713566560397)) (node (lf 25233924214) (lf 828753600833699860) (lf 25233924214) (lf 25233924214))) (node (node (lf 1302673) (lf 125356405587992) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 8486484157588052852788) (lf 11879702695) (lf 11879702695)) (node (lf 1540295949585891350) (lf 1130500272888872972) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3408153) (lf 7305676349792728727578) (lf 3408153) (lf 3408153))) (node (node (lf 30238650343447) (lf 15033171992) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639157) (lf 9371954895824997842998) (lf 12416639157) (lf 12416639157)) (node (lf 1843421) (lf 1130500274902138922) (lf 1843421) (lf 1843421)) (node (lf 3195211) (lf 1071965575314260038) (lf 3195211) (lf 3195211))) (node (node (lf 10805829783) (lf 9371810766343270563868) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933327044768) (lf 1144026468424073280) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 139654017433774) (lf 7305604284502109274124) (lf 139654017433774) (lf 139654017433774)) (lf 85765799510027))) (node (node (node (lf 4630618117) (lf 1117012563684425818) (lf 4630618117) (lf 4630618117)) (node (lf 1368229) (lf 1144040760733057126) (lf 1368229) (lf 1368229)) (node (lf 14027448519) (lf 1144039663905783892) (lf 14027448519) (lf 14027448519)) (node (lf 1810621) (lf 8560145015501272629268) (lf 1810621) (lf 1810621))) (node (node (lf 5436219409) (lf 13690683416) (lf 5436219409) (lf 5436219409)) (node (lf 12953460909) (lf 100060390441014) (lf 12953460909) (lf 12953460909)) (node (lf 15034138836) (lf 1130488178931875862) (lf 15034138836) (lf 15034138836)) (node (lf 3178789) (lf 7674611234566125731872) (lf 3178789) (lf 3178789))) (node (node (lf 1269787) (lf 981879287236476956) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 1008911876090232890) (lf 12953559213) (lf 12953559213)) (node (lf 15504007363) (lf 1130534360165761072) (lf 15504007363) (lf 15504007363)) (lf 3318163)) (node (node (lf 87046201075363972919787536) (lf 9371900838335818137628) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 11953868501719538221060) (lf 123158187999296) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 811091) (lf 7674593209172499939340) (lf 811091) (lf 811091)) (lf 11543863354))) (node (node (node (lf 581639) (lf 810733698323546136) (lf 581639) (lf 581639)) (node (lf 1908921) (lf 1008905279020417076) (lf 1908921) (lf 1908921)) (node (lf 123159329751244) (lf 136353804124246) (lf 123159329751244) (lf 123159329751244)) (node (lf 17248821441) (lf 7305649325995941199894) (lf 17248821441) (lf 17248821441))) (node (node (lf 10403094675) (lf 1116998268757737496) (lf 10403094675) (lf 10403094675)) (node (lf 819754100241744018) (lf 8265006136212335362102) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14832853149) (lf 138001058578458) (lf 14832853149) (lf 14832853149)) (node (lf 3375413) (lf 8781505953182282924068) (lf 3375413) (lf 3375413))) (node (node (lf 981871590588432522) (lf 819740897981153308) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691372703) (lf 1008922871206674490) (lf 106115691372703) (lf 106115691372703)) (node (lf 108203214782563847118798918) (lf 1130531063107223622) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473785)) (node (node (lf 2885984291) (lf 1117018062383415324) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 981901273039798344) (lf 1630279) (lf 1630279)) (node (lf 1859763) (lf 8560226075896518934540) (lf 1859763) (lf 1859763)) (lf 963869282075574283))) (node (node (node (lf 95117487743109) (lf 13691617304) (lf 95117487743109) (lf 95117487743109)) (node (lf 792728653582860428) (lf 1116991671688036404) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569923) (lf 136354475212896) (lf 14698569923) (lf 14698569923)) (node (lf 3195149) (lf 936849887629803542) (lf 3195149) (lf 3195149))) (node (node (lf 46732801122309) (lf 981901273039798296) (lf 46732801122309) (lf 46732801122309)) (node (lf 65425170161687) (lf 8043735279319965663286) (lf 65425170161687) (lf 65425170161687)) (node (lf 14698602655) (lf 134702523777060) (lf 14698602655) (lf 14698602655)) (node (lf 3408193) (lf 936849889374634032) (lf 3408193) (lf 3408193))) (node (node (lf 103914654638221) (lf 981870486714007580) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926222913568) (lf 139653278580794) (lf 175926222913568) (lf 175926222913568)) (node (lf 8121032807) (lf 828743704692031500) (lf 8121032807) (lf 8121032807)) (lf 3892510731)) (node (node (lf 160532187619332) (lf 12215222326) (lf 160532187619332) (lf 160532187619332)) (node (lf 57729796874311) (lf 14228750420) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798647) (lf 7305604288900155785236) (lf 7986798647) (lf 7986798647)) (lf 15301959738)))) (node (node (node (node (lf 1335429) (lf 1671179) (lf 1335429) (lf 1335429)) (node (lf 10846928735012479320070) (lf 14362706006) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 936861435992506508) (lf 1026938377012428884) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712016057) (lf 828759098391920660) (lf 16712016057) (lf 16712016057))) (node (node (lf 1433739) (lf 1144013269854748696) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 1026943872423166004) (lf 12819226795) (lf 12819226795)) (node (lf 14430134471) (lf 1130512367516958732) (lf 14430134471) (lf 14430134471)) (node (lf 3195163) (lf 828759098794573850) (lf 3195163) (lf 3195163))) (node (node (lf 84023517546408279781031942) (lf 1867800) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711622839) (lf 1144039661892517942) (lf 16711622839) (lf 16711622839)) (node (lf 1843361) (lf 1130514568553513002) (lf 1843361) (lf 1843361)) (node (lf 3391829) (lf 8781695118660283990078) (lf 3391829) (lf 3391829))) (node (node (lf 12819095707) (lf 125354795139100) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 9150539929242110165056) (lf 5033746499) (lf 5033746499)) (node (lf 909393) (lf 6051252709085342334988) (lf 909393) (lf 909393)) (lf 954848888546885643))) (node (node (node (lf 1155205) (lf 1144037459110920203) (lf 1155205) (lf 1155205)) (node (lf 15637815463) (lf 819754092120686644) (lf 15637815463) (lf 15637815463)) (node (lf 1695947) (lf 8265123247394833252438) (lf 1695947) (lf 1695947)) (node (lf 1720444884563640382) (lf 8781541973183208931348) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14026940557) (lf 15301296152) (lf 14026940557) (lf 14026940557)) (node (lf 864788446912544912) (lf 981884780365168694) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16644833492) (lf 1130500273559961622) (lf 16644833492) (lf 16644833492)) (node (lf 3211559) (lf 855785095008075808) (lf 3211559) (lf 3211559))) (node (node (lf 50031738724379) (lf 1116987276057837596) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 1116998268757737530) (lf 12684992669) (lf 12684992669)) (node (lf 125909316706469) (lf 134703463465030) (lf 125909316706469) (lf 125909316706469)) (lf 3490145)) (node (node (lf 106113677893777) (lf 8265123215508996046876) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111747289283) (lf 15302393920) (lf 117111747289283) (lf 117111747289283)) (node (lf 2023669) (lf 7305703363693911605260) (lf 2023669) (lf 2023669)) (lf 117659287601163))) (node (node (node (lf 106507) (lf 85766739034136) (lf 106507) (lf 106507)) (node (lf 1342097980609806346) (lf 864790089333997620) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1728595) (lf 9150593986731289870426) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 828753600967917590) (lf 3195139) (lf 3195139))) (node (node (lf 12013723795) (lf 119852807815192) (lf 12013723795) (lf 12013723795)) (node (lf 169328347742228) (lf 9150449851752004452406) (lf 169328347742228) (lf 169328347742228)) (node (lf 14832804045) (lf 1130517866014703642) (lf 14832804045) (lf 14832804045)) (node (lf 3522869) (lf 891813892429758502) (lf 3522869) (lf 3522869))) (node (node (lf 15944730714125) (lf 7896026204447548293148) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551833775) (lf 1144030862041055290) (lf 140200551833775) (lf 140200551833775)) (node (lf 128108608643239) (lf 1103509466014089296) (lf 128108608643239) (lf 128108608643239)) (lf 3219847)) (node (node (lf 12013838499) (lf 136349911810076) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 14630469704) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007269) (lf 6124994653782087483412) (lf 2007269) (lf 2007269)) (lf 1144013269854748683))) (node (node (node (lf 95118293049477) (lf 15302230040) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 7896161325630509187124) (lf 1433647) (lf 1433647)) (node (lf 186922681647172) (lf 1144040764491153510) (lf 186922681647172) (lf 186922681647172)) (node (lf 3326221) (lf 6125039693076896153626) (lf 3326221) (lf 3326221))) (node (node (lf 117110136283283) (lf 14227767320) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091751) (lf 116560447045686) (lf 105015777091751) (lf 105015777091751)) (node (lf 1144037465285902542) (lf 1130534359360454692) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 3547567) (lf 8560181059691454447664) (lf 3547567) (lf 3547567))) (node (node (lf 8117288054694580748428) (lf 1116978477548388380) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691389089) (lf 17046683706) (lf 106115691389089) (lf 106115691389089)) (node (lf 136904835916005) (lf 8559955859918876213260) (lf 136904835916005) (lf 136904835916005)) (lf 116553869885451)) (node (node (lf 99517413499043) (lf 15302230074) (lf 99517413499043) (lf 99517413499043)) (node (lf 1663051) (lf 1144031966787518550) (lf 1663051) (lf 1663051)) (node (lf 16712130775) (lf 6051252713483388846100) (lf 16712130775) (lf 16712130775)) (lf 136347495383047))))) (node (node (node (node (node (lf 286725) (lf 963875879145439243) (lf 286725) (lf 286725)) (node (lf 15369347237) (lf 116559775957064) (lf 15369347237) (lf 15369347237)) (node (lf 120410416455883) (lf 125359359623264) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577781975) (lf 7305631310497920057364) (lf 16577781975) (lf 16577781975))) (node (node (lf 7526974222789667537028) (lf 98959939239960) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 116560312827956) (lf 3154468903) (lf 3154468903)) (node (lf 14295916693) (lf 139654620758136) (lf 14295916693) (lf 14295916693)) (node (lf 3195157) (lf 7674566195271317061658) (lf 3195157) (lf 3195157))) (node (node (lf 810733704834072708) (lf 1008926169741606936) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7010591510958326464662) (lf 9371909859828724056118) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1144034166482518174) (lf 1130507971215212582) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 3227975) (lf 1071961177267748926) (lf 3227975) (lf 3227975))) (node (node (lf 1302559) (lf 7896071240443822080028) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 1035933474257174592) (lf 106115288670369) (lf 106115288670369)) (node (lf 1957999) (lf 8781325796003048243212) (lf 1957999) (lf 1957999)) (lf 136347495104519))) (node (node (node (lf 1335443) (lf 1117009263874179083) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 125359359361120) (lf 15503515811) (lf 15503515811)) (node (lf 5436465227) (lf 9150566961834990714964) (lf 5436465227) (lf 5436465227)) (node (lf 2056413) (lf 8781442893991406600212) (lf 2056413) (lf 2056413))) (node (node (lf 927837191354318986) (lf 1008906378532012056) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 8781505959783715651750) (lf 1117018063994028084) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430036119) (lf 1130491477332590612) (lf 14430036119) (lf 14430036119)) (node (lf 3391773) (lf 7674584212968361459744) (lf 3391773) (lf 3391773))) (node (node (lf 117658348609682) (lf 16643981336) (lf 117658348609682) (lf 117658348609682)) (node (lf 1116998273120780468) (lf 139650191573046) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 17248821457) (lf 138001058758704) (lf 17248821457) (lf 17248821457)) (node (lf 3408215) (lf 8781695123058330501190) (lf 3408215) (lf 3408215))) (node (node (lf 1318945) (lf 13691486236) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 9371909865326282195008) (lf 13624729795) (lf 13624729795)) (node (lf 860241) (lf 7674566187574735667212) (lf 860241) (lf 860241)) (lf 10469212171))) (node (node (node (lf 11074117765) (lf 15435874315) (lf 11074117765) (lf 11074117765)) (node (lf 1450149) (lf 8264961099116549947444) (lf 1450149) (lf 1450149)) (node (lf 1712209) (lf 9371954913417183887446) (lf 1712209) (lf 1712209)) (node (lf 17114718399) (lf 6125012669280108625942) (lf 17114718399) (lf 17114718399))) (node (node (lf 14027071633) (lf 954868679756480536) (lf 14027071633) (lf 14027071633)) (node (lf 3557187603) (lf 1116992771199549494) (lf 3557187603) (lf 3557187603)) (node (lf 1558295504352788506) (lf 1130517865746268182) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195179) (lf 1071957877122252832) (lf 3195179) (lf 3195179))) (node (node (lf 87421711769747) (lf 8043591149838238384156) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356244511) (lf 589882) (lf 35738356244511) (lf 35738356244511)) (node (lf 1099004218327990436) (lf 1130512370872401982) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3482023)) (node (node (lf 1008894837821505680) (lf 1026943870812553244) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125907840311429) (lf 9371981922920320254016) (lf 125907840311429) (lf 125907840311429)) (node (lf 2023651) (lf 882806691430170636) (lf 2023651) (lf 2023651)) (lf 139649520484363))) (node (node (node (lf 1269899) (lf 125354794778648) (lf 1269899) (lf 1269899)) (node (lf 94569476931722) (lf 1026926280236859444) (lf 94569476931722) (lf 94569476931722)) (node (lf 14430150867) (lf 136354072559706) (lf 14430150867) (lf 14430150867)) (node (lf 3293443) (lf 7305703369191469744150) (lf 3293443) (lf 3293443))) (node (node (lf 1220629) (lf 119860458373144) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 1144014369366540342) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 17114603739) (lf 1130500274231050272) (lf 17114603739) (lf 17114603739)) (node (lf 3391803) (lf 8781505954281794551846) (lf 3391803) (lf 3391803))) (node (node (lf 1279039888305586188) (lf 100066027552796) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1144019871287591070) (lf 14630469690) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 9076870068535266394310) (lf 5534689831825006821388) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3441023)) (node (node (lf 12013887651) (lf 12081004596) (lf 12013887651) (lf 12013887651)) (node (lf 117661570228418) (lf 15435874376) (lf 117661570228418) (lf 117661570228418)) (node (lf 8121147495) (lf 8781325800401094754324) (lf 8121147495) (lf 8121147495)) (lf 1116992772475125814)))) (node (node (node (node (lf 548875) (lf 12886040640) (lf 548875) (lf 548875)) (node (lf 99517413499013) (lf 123158993928288) (lf 99517413499013) (lf 99517413499013)) (node (lf 981896882577490058) (lf 1867980) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2039929) (lf 828752501322055700) (lf 2039929) (lf 2039929))) (node (node (lf 385055) (lf 963869282075574296) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 117659824472116) (lf 7449468967) (lf 7449468967)) (node (lf 9003002017000365523092) (lf 1130491476795719692) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227927) (lf 6494019610548032061466) (lf 3227927) (lf 3227927))) (node (node (lf 954862087519248516) (lf 1117012562409111576) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9076653869361651826838) (lf 119858981978166) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 193520556703776) (lf 1103509463195516966) (lf 193520556703776) (lf 193520556703776)) (node (lf 3457353) (lf 1071964475802632260) (lf 3457353) (lf 3457353))) (node (node (lf 2080595991) (lf 8486367050803601473564) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595545776) (lf 1008918479602712640) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 139654017630414) (lf 6493947545257412608012) (lf 139654017630414) (lf 139654017630414)) (lf 94568470110236))) (node (node (node (lf 1089541) (lf 1008926169741606923) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652258) (lf 139653278957694) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7449731147) (lf 9371954912317672259668) (lf 7449731147) (lf 7449731147)) (node (lf 2105533) (lf 936849887495585812) (lf 2105533) (lf 2105533))) (node (node (lf 5435957261) (lf 1144014369366392856) (lf 5435957261) (lf 5435957261)) (node (lf 11879702701) (lf 139650057355316) (lf 11879702701) (lf 11879702701)) (node (lf 16711950551) (lf 1103509461987557396) (lf 16711950551) (lf 16711950551)) (node (lf 3211553) (lf 7674593220167616217120) (lf 3211553) (lf 3211553))) (node (node (lf 18143619768341) (lf 864785696924631068) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414164371814563866) (lf 954868679756480570) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15504023779) (lf 1130517867491098672) (lf 15504023779) (lf 15504023779)) (lf 3391835)) (node (node (lf 53330676293657) (lf 8486457122796149047324) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235375299) (lf 9150566950839874437184) (lf 15235375299) (lf 15235375299)) (node (lf 974947) (lf 6272640659568023879692) (lf 974947) (lf 974947)) (lf 98967589650443))) (node (node (node (lf 13221798021) (lf 17046683659) (lf 13221798021) (lf 13221798021)) (node (lf 1515697) (lf 98960878813236) (lf 1515697) (lf 1515697)) (node (lf 12396644407632502259728) (lf 1144039664040001622) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17249067201) (lf 828750302432985110) (lf 17249067201) (lf 17249067201))) (node (node (lf 1812111379) (lf 125357210992664) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 7822284278442500816950) (lf 12148170899) (lf 12148170899)) (node (lf 15101305051) (lf 1130494776270176282) (lf 15101305051) (lf 15101305051)) (node (lf 3211569) (lf 882806693040783396) (lf 3211569) (lf 3211569))) (node (node (lf 8043492070650799079562) (lf 98966515908636) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823350956063) (lf 139651667968058) (lf 69823350956063) (lf 69823350956063)) (node (lf 61029942616103) (lf 1130534361105285182) (lf 61029942616103) (lf 61029942616103)) (lf 3408249)) (node (node (lf 1008911880453062800) (lf 9371954881531346681884) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1026932878448541828) (lf 126457528238152) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2056403) (lf 1071957875780075532) (lf 2056403) (lf 2056403)) (lf 112162266767412))) (node (node (node (lf 9887580933094851559428) (lf 1144000075715018776) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 97318390243469) (lf 954862082686779444) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698602707) (lf 15302656096) (lf 14698602707) (lf 14698602707)) (node (lf 3547567) (lf 855785094336987158) (lf 3547567) (lf 3547567))) (node (node (lf 46732801155093) (lf 1671192) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424645268) (lf 13691699254) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 17114603679) (lf 1130534359092019232) (lf 17114603679) (lf 17114603679)) (node (lf 3309887) (lf 1044936280029069354) (lf 3309887) (lf 3309887))) (node (node (lf 103914386186381) (lf 85766739279900) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738356162593) (lf 1144037459110920250) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870068535266164902) (lf 6124985642184786214924) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 85771235328024)) (node (node (lf 160532187619362) (lf 981884785868357686) (lf 160532187619362) (lf 160532187619362)) (node (lf 1035945575865442498) (lf 1144050653250650184) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8523800663) (lf 6493947549655459119124) (lf 8523800663) (lf 8523800663)) (lf 116553870163979)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348770959432) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 14228488276) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724033677) (lf 16644669560) (lf 114912724033677) (lf 114912724033677)) (node (lf 25233924200) (lf 7305658332095684329492) (lf 25233924200) (lf 25233924200))) (node (node (lf 1433745) (lf 1035926877187244056) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 119858847760436) (lf 12819243183) (lf 12819243183)) (node (lf 12618104419007622332438) (lf 134702523580428) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3424537) (lf 7453250302382673575962) (lf 3424537) (lf 3424537))) (node (node (lf 47832447000599) (lf 1117015860944044056) (lf 47832447000599) (lf 47832447000599)) (node (lf 136901614297269) (lf 1035953270835429430) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101305041) (lf 138001058709546) (lf 15101305041) (lf 15101305041)) (node (lf 3244369) (lf 1044949475108126800) (lf 3244369) (lf 3244369))) (node (node (lf 12819112095) (lf 112160655605788) (lf 12819112095) (lf 12819112095)) (node (lf 9445602263833815416992) (lf 8043735284817523802176) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1144045712428351662) (lf 7674539165976971395084) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 864776894657298443))) (node (node (node (lf 2483200005) (lf 125359359090784) (lf 2483200005) (lf 2483200005)) (node (lf 15637733541) (lf 16644407416) (lf 15637733541) (lf 15637733541)) (node (lf 1712335) (lf 126458065109076) (lf 1712335) (lf 1712335)) (node (lf 1153058959936684220) (lf 8781505944386189901844) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1187981) (lf 116553870163992) (lf 1187981) (lf 1187981)) (node (lf 11879686289) (lf 112162400321590) (lf 11879686289) (lf 11879686289)) (node (lf 136354475983060) (lf 1130491477466808342) (lf 136354475983060) (lf 136354475983060)) (node (lf 3195173) (lf 828759099197227040) (lf 3195173) (lf 3195173))) (node (node (lf 32437673631771) (lf 1008900885000749084) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953559197) (lf 125357210992698) (lf 12953559197) (lf 12953559197)) (node (lf 15504007331) (lf 134702926594110) (lf 15504007331) (lf 15504007331)) (lf 3375457)) (node (node (lf 106113677910173) (lf 8043744272225569259548) (lf 106113677910173) (lf 106113677910173)) (node (lf 1459205866317692932) (lf 9150593972437638709312) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 811059) (lf 8781397853597086302220) (lf 811059) (lf 811059)) (lf 105564659515403))) (node (node (node (lf 1187973) (lf 819740897712504856) (lf 1187973) (lf 1187973)) (node (lf 1044936280432230564) (lf 12080070708) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 114912791199888) (lf 9372062999808240975958) (lf 114912791199888) (lf 114912791199888)) (node (lf 1157564758855778496) (lf 7674584207470803320854) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 12013707411) (lf 1144019866924613656) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 1026926280371077174) (lf 1482805) (lf 1482805)) (node (lf 15101305045) (lf 1130507970409906202) (lf 15101305045) (lf 15101305045)) (node (lf 3391797) (lf 828759099599880230) (lf 3391797) (lf 3391797))) (node (node (lf 1286173) (lf 7084369465202851627036) (lf 1286173) (lf 1286173)) (node (lf 140200686117047) (lf 1035944469373550650) (lf 140200686117047) (lf 140200686117047)) (node (lf 108203214782563847118798886) (lf 1130534361642156102) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506553)) (node (node (lf 2886000675) (lf 1144039660147687452) (lf 2886000675) (lf 2886000675)) (node (lf 56629748359235) (lf 14227767368) (lf 56629748359235) (lf 56629748359235)) (node (lf 1728691) (lf 8781587004781436207116) (lf 1728691) (lf 1728691)) (lf 981883680853491723))) (node (node (node (lf 95118293082253) (lf 116559775957016) (lf 95118293082253) (lf 95118293082253)) (node (lf 846773498580123788) (lf 981896881033134132) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698569875) (lf 139653010145376) (lf 14698569875) (lf 14698569875)) (node (lf 3244301) (lf 1044936278686892054) (lf 3244301) (lf 3244301))) (node (node (lf 83418980732527781374738436) (lf 1008922871206674456) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437512784544503578662) (lf 8265096208204882935862) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 17114554527) (lf 1130507971080994852) (lf 17114554527) (lf 17114554527)) (node (lf 3440961) (lf 1044936280431722544) (lf 3440961) (lf 3440961))) (node (node (lf 121506840682637) (lf 1008892084880883740) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691421881) (lf 15435874362) (lf 106115691421881) (lf 106115691421881)) (node (lf 7047274569) (lf 7010429357724455305228) (lf 7047274569) (lf 7047274569)) (lf 105557411430411)) (node (node (lf 11611185315) (lf 1116992774689718326) (lf 11611185315) (lf 11611185315)) (node (lf 57729796874309) (lf 981902380201885782) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986667575) (lf 7674539170375017906196) (lf 7986667575) (lf 7986667575)) (lf 475143)))) (node (node (node (node (lf 1597573) (lf 963886874261880843) (lf 1597573) (lf 1597573)) (node (lf 10847144907794593103878) (lf 1144031964640034902) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 990906280989769868) (lf 9371909876321398472788) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9445854497302812360888) (lf 7010555462912068419604) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1695883) (lf 100059450884120) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 123157382692916) (lf 16040452267) (lf 16040452267)) (node (lf 1761479) (lf 1130514566540247052) (lf 1761479) (lf 1761479)) (node (lf 3244315) (lf 936849887898239002) (lf 3244315) (lf 3244315))) (node (node (lf 100615985488019) (lf 136354743648280) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526453) (lf 126456051843126) (lf 12953526453) (lf 12953526453)) (node (lf 17248821457) (lf 1130517867088445482) (lf 17248821457) (lf 17248821457)) (node (lf 3424597) (lf 8560199085085080240196) (lf 3424597) (lf 3424597))) (node (node (lf 1302683) (lf 10469572636) (lf 1302683) (lf 1302683)) (node (lf 13356277955) (lf 9371900858127027437632) (lf 13356277955) (lf 13356277955)) (node (lf 909361) (lf 6125039685380314759180) (lf 909361) (lf 909361)) (lf 954848892238331932))) (node (node (node (lf 1220741) (lf 1867787) (lf 1220741) (lf 1220741)) (node (lf 1515687) (lf 7084369478396991160372) (lf 1515687) (lf 1515687)) (node (lf 16040714443) (lf 1026940576169934934) (lf 16040714443) (lf 16040714443)) (node (lf 210015244697662) (lf 8560226080294565445652) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 1319057) (lf 475160) (lf 1319057) (lf 1319057)) (node (lf 1466419) (lf 1008906378532044854) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 138001058545686) (lf 1794139) (lf 1794139)) (node (lf 3227943) (lf 882806692772347936) (lf 3227943) (lf 3227943))) (node (node (lf 50031738740763) (lf 6715425576528734748700) (lf 50031738740763) (lf 50031738740763)) (node (lf 864795044384964764) (lf 1144019866924613690) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 128108474179749) (lf 134704134553680) (lf 128108474179749) (lf 128108474179749)) (lf 3514795)) (node (node (lf 123705863938193) (lf 1026940572277620764) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840311491) (lf 1117018064799334464) (lf 125907840311491) (lf 125907840311491)) (node (lf 2056437) (lf 7674638245168773726220) (lf 2056437) (lf 2056437)) (lf 123156845821963))) (node (node (node (lf 221195) (lf 954848888546885656) (lf 221195) (lf 221195)) (node (lf 1342104577880973322) (lf 918839889179967540) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 5839167571) (lf 1035953273251348570) (lf 5839167571) (lf 5839167571)) (node (lf 3219847) (lf 7305658333195195957270) (lf 3219847) (lf 3219847))) (node (node (lf 14161207443) (lf 123151745351704) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 9371810780636921724982) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832803997) (lf 1130531060154433562) (lf 14832803997) (lf 14832803997)) (node (lf 3359031) (lf 909828290939273254) (lf 3359031) (lf 3359031))) (node (node (lf 18143888187405) (lf 8043600157037493141532) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551833759) (lf 125358687567930) (lf 140200551833759) (lf 140200551833759)) (node (lf 131407277777095) (lf 1130531063778312272) (lf 131407277777095) (lf 131407277777095)) (lf 3416479)) (node (node (lf 15235063971) (lf 112162267037748) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 15033172040) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007253) (lf 6493929535256949604372) (lf 2007253) (lf 2007253)) (lf 954863182198259723))) (node (node (node (lf 112710479093893) (lf 1409048) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719403) (lf 8043735278220454035508) (lf 3288719403) (lf 3288719403)) (node (lf 186922681647124) (lf 16644866168) (lf 186922681647124) (lf 186922681647124)) (node (lf 3162383) (lf 6272613645666841002010) (lf 3162383) (lf 3162383))) (node (node (lf 99516339626117) (lf 1117009263874179096) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091735) (lf 9371900852629469298742) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008926177661403294) (lf 1130496976098770982) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 3178821) (lf 882809992917844030) (lf 3178821) (lf 3178821))) (node (node (lf 8117414157133615939732) (lf 1144000075715264540) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 141300197744825) (lf 1144050653250650170) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638257893) (lf 8781316788803793485836) (lf 15638257893) (lf 15638257893)) (lf 116557561364504)) (node (node (lf 125905692565667) (lf 1409082) (lf 125905692565667) (lf 125905692565667)) (node (lf 50033081278531) (lf 1008926176989413466) (lf 50033081278531) (lf 50033081278531)) (node (lf 16712130743) (lf 6125039689778361270292) (lf 16712130743) (lf 16712130743)) (lf 136347495383051))))) (node (node (node (node (node (lf 286727) (lf 981890277923356683) (lf 286727) (lf 286727)) (node (lf 12148056197) (lf 126455380754504) (lf 12148056197) (lf 12148056197)) (node (lf 120410282221763) (lf 1117015866581385312) (lf 120410282221763) (lf 120410282221763)) (node (lf 16577781943) (lf 7674566191972782178324) (lf 16577781943) (lf 16577781943))) (node (node (lf 7527046280383705464964) (lf 864790088797028376) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 9150539922645040398388) (lf 4228243499) (lf 4228243499)) (node (lf 117112149942421) (lf 1130484879725854732) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227925) (lf 8560009910810986151962) (lf 3227925) (lf 3227925))) (node (node (lf 954848892909928580) (lf 125358956036120) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925158) (lf 8265123229802647207990) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843297) (lf 1130512369261789222) (lf 1843297) (lf 1843297)) (node (lf 3260743) (lf 891820490707484740) (lf 3260743) (lf 3260743))) (node (node (lf 2214846491) (lf 8043645193033766928412) (lf 2214846491) (lf 2214846491)) (node (lf 141300197695649) (lf 12885491776) (lf 141300197695649) (lf 141300197695649)) (node (lf 8523735143) (lf 6051225687487578062860) (lf 8523735143) (lf 8523735143)) (lf 136347495104523))) (node (node (node (lf 1597587) (lf 1144030862041055243) (lf 1597587) (lf 1597587)) (node (lf 12282355879) (lf 15033794656) (lf 12282355879) (lf 12282355879)) (node (lf 5436465223) (lf 9371927890719907987540) (lf 5436465223) (lf 5436465223)) (node (lf 2056381) (lf 855785094202769428) (lf 2056381) (lf 2056381))) (node (node (lf 1187857) (lf 125356539822104) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 1144039661758300212) (lf 1450033) (lf 1450033)) (node (lf 14430036119) (lf 134702523645972) (lf 14430036119) (lf 14430036119)) (node (lf 3440925) (lf 8560027928508030550048) (lf 3440925) (lf 3440925))) (node (node (lf 117659959222418) (lf 17046683672) (lf 117659959222418) (lf 117659959222418)) (node (lf 34638576050203) (lf 9372062982216054931510) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101206689) (lf 1130507971886301232) (lf 15101206689) (lf 15101206689)) (node (lf 3424599) (lf 8560226109981379395658) (lf 3424599) (lf 3424599))) (node (node (lf 35736342732825) (lf 8043735265026314502172) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161600707) (lf 8265123235300205346880) (lf 14161600707) (lf 14161600707)) (node (lf 860209) (lf 8560009903114404757516) (lf 860209) (lf 860209)) (lf 1116978477548142603))) (node (node (node (lf 13221601413) (lf 1117019160754192486) (lf 13221601413) (lf 13221601413)) (node (lf 15637815461) (lf 100067638165556) (lf 15637815461) (lf 15637815461)) (node (lf 5436465225) (lf 1035953272982913110) (lf 5436465225) (lf 5436465225)) (node (lf 9445881521099734106302) (lf 6272586621870053474326) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14027202705) (lf 963875879145439256) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 1144014369366425654) (lf 3959873587) (lf 3959873587)) (node (lf 14698569931) (lf 1103509462121775126) (lf 14698569931) (lf 14698569931)) (node (lf 3244331) (lf 8560181050895361425440) (lf 3244331) (lf 3244331))) (node (node (lf 120407194837147) (lf 8264952078723155656732) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823350956091) (lf 136347495497786) (lf 69823350956091) (lf 69823350956091)) (node (lf 1099005867796758692) (lf 1130514569895690302) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3359091)) (node (node (lf 1008911880453079196) (lf 8486511165991677591580) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125908377182341) (lf 136352327729216) (lf 125908377182341) (lf 125908377182341)) (node (lf 2023635) (lf 891813890684928012) (lf 2023635) (lf 2023635)) (lf 864790088797028363))) (node (node (node (lf 1400971) (lf 1035913683047514136) (lf 1400971) (lf 1400971)) (node (lf 95668988559498) (lf 105565196386356) (lf 95668988559498) (lf 95668988559498)) (node (lf 14698586323) (lf 139652607492186) (lf 14698586323) (lf 14698586323)) (node (lf 3318163) (lf 7674638250666331865110) (lf 3318163) (lf 3318163))) (node (node (lf 29139004465171) (lf 123158993305624) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424759956) (lf 954875283403079734) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101255887) (lf 1130507970812559392) (lf 15101255887) (lf 15101255887)) (node (lf 3440955) (lf 8560172046994641551398) (lf 3440955) (lf 3440955))) (node (node (lf 88521223397525) (lf 9150404801462079504412) (lf 88521223397525) (lf 88521223397525)) (node (lf 9371810785588483047582) (lf 1117012562409111610) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9076870068535266394278) (lf 5682263784414951669772) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506559)) (node (node (lf 15235113123) (lf 1144013272942362676) (lf 15235113123) (lf 15235113123)) (node (lf 126457663250626) (lf 1144040757645852744) (lf 126457663250626) (lf 126457663250626)) (node (lf 8121147479) (lf 5903651739295679725588) (lf 8121147479) (lf 8121147479)) (lf 105557411708939)))) (node (node (node (node (lf 286739) (lf 1116998270033264704) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 1671340) (lf 125906229502117) (lf 125906229502117)) (node (lf 981897982089117834) (lf 136354744336504) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 206716307161192) (lf 7674584206371291693076) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 81605370723245044590002182) (lf 981883680853491736) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 8265123228703135580212) (lf 7449600047) (lf 7449600047)) (node (lf 1761367) (lf 1130494775330652172) (lf 1761367) (lf 1761367)) (node (lf 3277079) (lf 828755800259641370) (lf 3277079) (lf 3277079))) (node (node (lf 1237015) (lf 125359358738456) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 1026943872557383734) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520556703776) (lf 1130531060959739942) (lf 193520556703776) (lf 193520556703776)) (node (lf 3490121) (lf 936857586492899398) (lf 3490121) (lf 3490121))) (node (node (lf 4228112411) (lf 105563585773596) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595545760) (lf 13691781184) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 139654017630382) (lf 828747003226963980) (lf 139654017630382) (lf 139654017630382)) (lf 810733698323546123))) (node (node (node (lf 1409392645) (lf 125358956437594) (lf 1409392645) (lf 1409392645)) (node (lf 11879637157) (lf 15436447846) (lf 11879637157) (lf 11879637157)) (node (lf 7449731143) (lf 1035953272848695380) (lf 7449731143) (lf 7449731143)) (node (lf 2007261) (lf 1044936278552674324) (lf 2007261) (lf 2007261))) (node (node (lf 3288604689) (lf 105557411708952) (lf 3288604689) (lf 3288604689)) (node (lf 106114751783085) (lf 9372062981116543303732) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711950549) (lf 1130531059751780372) (lf 16711950549) (lf 16711950549)) (node (lf 3244321) (lf 8560036935707285307424) (lf 3244321) (lf 3244321))) (node (node (lf 1261025489527685140) (lf 112161730035740) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1414162721943142426) (lf 963875879145439290) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15369789635) (lf 1103509463866605616) (lf 15369789635) (lf 15369789635)) (lf 3440987)) (node (node (lf 87046200935750735069642768) (lf 116558702215196) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8338874188302428700867) (lf 1026943873228472384) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 974931) (lf 6494001588452941152268) (lf 974931) (lf 974931)) (lf 100067101294603))) (node (node (node (lf 188423) (lf 17046790270) (lf 188423) (lf 188423)) (node (lf 15637881009) (lf 954862082686664756) (lf 15637881009) (lf 15637881009)) (node (lf 123709085573325) (lf 126458199326806) (lf 123709085573325) (lf 123709085573325)) (node (lf 17249018081) (lf 6493992586751244533782) (lf 17249018081) (lf 17249018081))) (node (node (lf 1812127763) (lf 1035933474257109016) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 7896071254737473241142) (lf 12282388643) (lf 12282388643)) (node (lf 14832853205) (lf 1130496975293464602) (lf 14832853205) (lf 14832853205)) (node (lf 3244337) (lf 891813892295540772) (lf 3244337) (lf 3244337))) (node (node (lf 981871590655615114) (lf 9150395794262824747036) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 69823216705591) (lf 963886874261880890) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273252903) (lf 1130514570432561222) (lf 57731273252903) (lf 57731273252903)) (lf 3424633)) (node (node (lf 1335331) (lf 1035953269090598940) (lf 1335331) (lf 1335331)) (node (lf 1026937276495052932) (lf 1671240) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2056371) (lf 7674737324360576057356) (lf 2056371) (lf 2056371)) (lf 954862082686615563))) (node (node (node (lf 9887580933094851559428) (lf 98967589650456) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103915728511117) (lf 1035926877187407924) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430134467) (lf 1117018066946818144) (lf 14430134467) (lf 14430134467)) (node (lf 3383707) (lf 882806692101259286) (lf 3383707) (lf 3383707))) (node (node (lf 29139004465157) (lf 139651667968024) (lf 29139004465157) (lf 29139004465157)) (node (lf 1499191) (lf 1144026467752984630) (lf 1499191) (lf 1499191)) (node (lf 14698602703) (lf 1130494776941264932) (lf 14698602703) (lf 14698602703)) (node (lf 3350935) (lf 882806693846089776) (lf 3350935) (lf 3350935))) (node (node (lf 121506572230797) (lf 112160655491100) (lf 121506572230797) (lf 121506572230797)) (node (lf 175926223028272) (lf 1867834) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870067985174806694) (lf 6272559594774731063308) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 11542921227)) (node (node (lf 160531180961796) (lf 125356540788790) (lf 160531180961796) (lf 160531180961796)) (node (lf 44535120453701) (lf 981901280690258004) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523800631) (lf 828747003763834900) (lf 8523800631) (lf 8523800631)) (lf 117653516009483)))) (node (node (node (node (lf 1138821) (lf 116561923440651) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 1144030865128407124) (lf 1368103) (lf 1368103)) (node (lf 121509793800333) (lf 17047322750) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712130793) (lf 7674593213570546450452) (lf 16712130793) (lf 16712130793))) (node (node (lf 1695889) (lf 12080021528) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 9150566944242804670516) (lf 16040468655) (lf 16040468655)) (node (lf 1540295949585793046) (lf 138001058463756) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 3490073) (lf 7674611231267590848538) (lf 3490073) (lf 3490073))) (node (node (lf 84022336846697872777953286) (lf 1144037459110920216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953526455) (lf 15302311990) (lf 12953526455) (lf 12953526455)) (node (lf 1843409) (lf 1130507971483648042) (lf 1843409) (lf 1843409)) (node (lf 3342673) (lf 1071971072872398928) (lf 3342673) (lf 3342673))) (node (node (lf 1319071) (lf 954848888547246108) (lf 1319071) (lf 1319071)) (node (lf 4765294659) (lf 8265096213702441074752) (lf 4765294659) (lf 4765294659)) (node (lf 1144045712428351662) (lf 8559982881516640485388) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 864776899690758172))) (node (node (node (lf 4630683653) (lf 15033171979) (lf 4630683653) (lf 4630683653)) (node (lf 12416589991) (lf 17047060606) (lf 12416589991) (lf 12416589991)) (node (lf 16040730831) (lf 136353669906516) (lf 16040730831) (lf 16040730831)) (node (lf 2089087) (lf 7674737328758622568468) (lf 2089087) (lf 2089087))) (node (node (lf 10805715085) (lf 119852807700504) (lf 10805715085) (lf 10805715085)) (node (lf 106114751766673) (lf 954863182198292534) (lf 106114751766673) (lf 106114751766673)) (node (lf 16644751572) (lf 1130494776001740822) (lf 16644751572) (lf 16644751572)) (node (lf 3227941) (lf 7010555469509138186272) (lf 3227941) (lf 3227941))) (node (node (lf 50029859676187) (lf 125355869569052) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685058221) (lf 1035933474257109050) (lf 12685058221) (lf 12685058221)) (node (lf 1035953273856082082) (lf 138001461477438) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3408225)) (node (node (lf 123705863954589) (lf 1026938373254332444) (lf 123705863954589) (lf 123705863954589)) (node (lf 1459212463387459588) (lf 9371954901322555981888) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 679987) (lf 7453250294686092181516) (lf 679987) (lf 679987)) (lf 13691617419))) (node (node (node (lf 1179780) (lf 85765799510040) (lf 1179780) (lf 1179780)) (node (lf 1400875) (lf 1116991671687921716) (lf 1400875) (lf 1400875)) (node (lf 123159329751184) (lf 1026943874973302874) (lf 123159329751184) (lf 123159329751184)) (node (lf 3162371) (lf 8781388851895389683734) (lf 3162371) (lf 3162371))) (node (node (lf 14161191059) (lf 13690798104) (lf 14161191059) (lf 14161191059)) (node (lf 169328347856932) (lf 8486367065097252634678) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101305037) (lf 1130512368456482842) (lf 15101305037) (lf 15101305037)) (node (lf 3424565) (lf 855785095410728998) (lf 3424565) (lf 3424565))) (node (node (lf 18143888236565) (lf 918834390011133980) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200686117039) (lf 14227767354) (lf 140200686117039) (lf 140200686117039)) (node (lf 131407277777123) (lf 1130517869235929162) (lf 131407277777123) (lf 131407277777123)) (lf 3539321)) (node (node (lf 11208532131) (lf 126454307012636) (lf 11208532131) (lf 11208532131)) (node (lf 56630151028807) (lf 1117009263874179144) (lf 56630151028807) (lf 56630151028807)) (node (lf 9224480056518695862450) (lf 8781695091172493295628) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 125356406300724))) (node (node (node (lf 112710479126669) (lf 119858310889496) (lf 112710479126669) (lf 112710479126669)) (node (lf 846771849111306380) (lf 125358017249332) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8043744303020015894674) (lf 15436906598) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3260685) (lf 1071957876451164182) (lf 3260685) (lf 3260685))) (node (node (lf 99516339626131) (lf 125358553333784) (lf 99516339626131) (lf 99516339626131)) (node (lf 11437512784544503578646) (lf 1026937275487518774) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 17114521807) (lf 1130517866685792292) (lf 17114521807) (lf 17114521807)) (node (lf 3506497) (lf 1071957878195994672) (lf 3506497) (lf 3506497))) (node (node (lf 103914386137229) (lf 125354795024412) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691421857) (lf 1144040757645852730) (lf 106115691421857) (lf 106115691421857)) (node (lf 66527500755017) (lf 7305577262904345001996) (lf 66527500755017) (lf 66527500755017)) (lf 105562444922904)) (node (node (lf 12148056227) (lf 11543314490) (lf 12148056227) (lf 12148056227)) (node (lf 1477237857751474246) (lf 125358688534614) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 17114800375) (lf 8559982885914686996500) (lf 17114800375) (lf 17114800375)) (lf 475147)))) (node (node (node (node (lf 1204363) (lf 963886877818667092) (lf 1204363) (lf 1204363)) (node (lf 10847144912193109417990) (lf 1008926174841929818) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 990904631520952460) (lf 8265123246295321624660) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2089211) (lf 7305703368091958116372) (lf 2089211) (lf 2089211))) (node (node (lf 1433759) (lf 864791188308672536) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 9371954894725486215220) (lf 12819226791) (lf 12819226791)) (node (lf 2023639) (lf 1103509461450686476) (lf 2023639) (lf 2023639)) (node (lf 3277083) (lf 1044936278955327514) (lf 3277083) (lf 3277083))) (node (node (lf 118209782145171) (lf 139653278580760) (lf 118209782145171) (lf 118209782145171)) (node (lf 136902151184565) (lf 9150620988537844842550) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101206689) (lf 1130531061228175402) (lf 15101206689) (lf 15101206689)) (node (lf 3490133) (lf 8781695121958818873412) (lf 3490133) (lf 3490133))) (node (node (lf 12819095703) (lf 1116978477548503068) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 8043744292016778559552) (lf 13624713411) (lf 13624713411)) (node (lf 7449944145) (lf 828750301761896460) (lf 7449944145) (lf 7449944145)) (lf 963856087935844363))) (node (node (node (lf 1351813) (lf 1867915) (lf 1351813) (lf 1351813)) (node (lf 15637880999) (lf 918834391621746740) (lf 15637880999) (lf 15637880999)) (node (lf 1695943) (lf 119861129461846) (lf 1695943) (lf 1695943)) (node (lf 17114783983) (lf 8781587009179482718228) (lf 17114783983) (lf 17114783983))) (node (node (lf 1450129) (lf 136347495383064) (lf 1450129) (lf 1450129)) (node (lf 3691421747) (lf 125356539854902) (lf 3691421747) (lf 3691421747)) (node (lf 190221619183690) (lf 1130507970141470742) (lf 190221619183690) (lf 190221619183690)) (node (lf 3260711) (lf 891813892027105312) (lf 3260711) (lf 3260711))) (node (node (lf 85231410240267290920763402) (lf 810733698726395932) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 116553870278714) (lf 1564735) (lf 1564735)) (node (lf 1099005867797004484) (lf 138002669437008) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3539297)) (node (node (lf 123708011454621) (lf 8486484144393913319452) (lf 123708011454621) (lf 123708011454621)) (node (lf 125908377182403) (lf 1144039662563606592) (lf 125908377182403) (lf 125908377182403)) (node (lf 2007267) (lf 8560081960708442816524) (lf 2007267) (lf 2007267)) (lf 123156846174304))) (node (node (node (lf 352267) (lf 963856087935844376) (lf 352267) (lf 352267)) (node (lf 10994520702000933650442) (lf 7822284277342989189172) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6107603027) (lf 15302606938) (lf 6107603027) (lf 6107603027)) (node (lf 3227907) (lf 8781397859094644441110) (lf 3227907) (lf 3227907))) (node (node (lf 12013756563) (lf 15301410840) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 981884780365283382) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832738461) (lf 1130534358689366042) (lf 14832738461) (lf 14832738461)) (node (lf 3424567) (lf 936849888703545382) (lf 3424567) (lf 3424567))) (node (node (lf 1279039888305635348) (lf 8264961085922410414108) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 864796144030826654) (lf 1144031961552699450) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 131407277777063) (lf 1130534362313244752) (lf 131407277777063) (lf 131407277777063)) (lf 3359103)) (node (node (lf 11476983971) (lf 954862088592457780) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 126459138850888) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007221) (lf 828744804740546580) (lf 2007221) (lf 2007221)) (lf 1008906378532012043))) (node (node (node (lf 112711552835717) (lf 136350985551896) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719399) (lf 8265096207105371308084) (lf 3288719399) (lf 3288719399)) (node (lf 1531270608053633044) (lf 17047519358) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211535) (lf 828750302701420570) (lf 3211535) (lf 3211535))) (node (node (lf 117108525670533) (lf 1144030862041055256) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642841239) (lf 8043744286519220420662) (lf 105015642841239) (lf 105015642841239)) (node (lf 1144037465285902494) (lf 1130500274633703462) (lf 1144037465285902494) (lf 1144037465285902494)) (node (lf 3227973) (lf 891817192172601406) (lf 3227973) (lf 3227973))) (node (node (lf 8117414157133615939724) (lf 864776895194464284) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691323553) (lf 112163071524928) (lf 106115691323553) (lf 106115691323553)) (node (lf 16712016103) (lf 6493929530858903093260) (lf 16712016103) (lf 16712016103)) (lf 119852807421963)) (node (node (lf 125906229436579) (lf 1008911881190768704) (lf 125906229436579) (lf 125906229436579)) (node (lf 12175256455500754599946) (lf 125358956970074) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17114783975) (lf 828750302298767380) (lf 17114783975) (lf 17114783975)) (lf 136348770959418))))) (node (node (node (node (node (lf 155659) (lf 1008911876090232843) (lf 155659) (lf 155659)) (node (lf 15369412773) (lf 1409096) (lf 15369412773) (lf 15369412773)) (node (lf 927853687049044106) (lf 1144037464345657440) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16577650871) (lf 8560009907512451268628) (lf 16577650871) (lf 16577650871))) (node (node (lf 253969) (lf 98960878764056) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 9371900851529957670964) (lf 7449468971) (lf 7449468971)) (node (lf 14832804037) (lf 1130485979237498892) (lf 14832804037) (lf 14832804037)) (node (lf 3162391) (lf 6272640667264605274138) (lf 3162391) (lf 3162391))) (node (node (lf 954862087519248530) (lf 1035947767908483096) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076653869361651925142) (lf 1026940574022451254) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 23623114832) (lf 1130514568285077542) (lf 23623114832) (lf 23623114832)) (node (lf 3293511) (lf 936856486981271620) (lf 3293511) (lf 3293511))) (node (node (lf 2214846487) (lf 8265006121918684200988) (lf 2214846487) (lf 2214846487)) (node (lf 141300197630113) (lf 1116998268757803072) (lf 141300197630113) (lf 141300197630113)) (node (lf 69826438291535) (lf 6125012663782550487052) (lf 69826438291535) (lf 69826438291535)) (lf 136348770959384))) (node (node (node (lf 1597603) (lf 1008923970718318603) (lf 1597603) (lf 1597603)) (node (lf 15503581351) (lf 1867948) (lf 15503581351) (lf 15503581351)) (node (lf 7449747535) (lf 123159530176596) (lf 7449747535) (lf 7449747535)) (node (lf 2105589) (lf 882806691967041556) (lf 2105589) (lf 2105589))) (node (node (lf 2214731789) (lf 12214255640) (lf 2214731789) (lf 2214731789)) (node (lf 4362477615) (lf 126455917625396) (lf 4362477615) (lf 4362477615)) (node (lf 15101255893) (lf 138001058529300) (lf 15101255893) (lf 15101255893)) (node (lf 3490077) (lf 828753601639006240) (lf 3490077) (lf 3490077))) (node (node (lf 117659959279767) (lf 1144050653250650136) (lf 117659959279767) (lf 117659959279767)) (node (lf 1414164371814629418) (lf 105557948629050) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 17248821409) (lf 1130512369932877872) (lf 17248821409) (lf 17248821409)) (node (lf 3490135) (lf 8781695128555888640080) (lf 3490135) (lf 3490135))) (node (node (lf 53328528777241) (lf 8265096193911231774748) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235342531) (lf 1026940574693539904) (lf 15235342531) (lf 15235342531)) (node (lf 663601) (lf 828752500785184780) (lf 663601) (lf 663601)) (lf 1116978478823964700))) (node (node (node (lf 11074183301) (lf 16643981323) (lf 11074183301) (lf 11074183301)) (node (lf 1515685) (lf 9371765743541136310324) (lf 1515685) (lf 1515685)) (node (lf 6510223439) (lf 15302574166) (lf 6510223439) (lf 6510223439)) (node (lf 17249067257) (lf 6493947550754970746902) (lf 17249067257) (lf 17249067257))) (node (node (lf 1204243) (lf 981890277923356696) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 864791188845625398) (lf 12282405043) (lf 12282405043)) (node (lf 14698504347) (lf 1130534358420930582) (lf 14698504347) (lf 14698504347)) (node (lf 3309867) (lf 828753601907441700) (lf 3309867) (lf 3309867))) (node (node (lf 120407060603027) (lf 1026919681556381724) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956087) (lf 139646433034298) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892455) (lf 1130517868430622782) (lf 1892455) (lf 1892455)) (lf 3252619)) (node (node (lf 8265006124671624773776) (lf 123155772080156) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1026937276964839618) (lf 139650862661696) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2023603) (lf 936849886958714892) (lf 2023603) (lf 2023603)) (lf 98960878764043))) (node (node (node (lf 1663115) (lf 10469212184) (lf 1663115) (lf 1663115)) (node (lf 97318390292645) (lf 9150449850652492824628) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 9372063002007264231514) (lf 14295916739) (lf 14295916739)) (node (lf 3449251) (lf 8560081966206000955414) (lf 3449251) (lf 3449251))) (node (node (lf 29139004497941) (lf 15302492184) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002839869819446395028) (lf 981896881167351862) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 17114603735) (lf 1130512368859136032) (lf 17114603735) (lf 17114603735)) (node (lf 3506491) (lf 8560226090190170095654) (lf 3506491) (lf 3506491))) (node (node (lf 88521223397517) (lf 9371765730346996776988) (lf 88521223397517) (lf 88521223397517)) (node (lf 1144019320927797406) (lf 15033172026) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 8781695141208057757862) (lf 5903624713299868942348) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3539327)) (node (node (lf 8338730055520019054755) (lf 112162401255478) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126458200121538) (lf 16643981384) (lf 126458200121538) (lf 126458200121538)) (node (lf 8121147447) (lf 6051225691885624573972) (lf 8121147447) (lf 8121147447)) (lf 4832313355)))) (node (node (node (node (lf 548883) (lf 1144019866924613643) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 981901278542774356) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724082829) (lf 15436709990) (lf 114912724082829) (lf 114912724082829)) (node (lf 206716307161192) (lf 6494001592850987663380) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1187979) (lf 1008905279020367896) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 1026940573888233524) (lf 11879702699) (lf 11879702699)) (node (lf 1540295949585891398) (lf 1130496974353940492) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3293463) (lf 7010528444612839030810) (lf 3293463) (lf 3293463))) (node (node (lf 30238247673875) (lf 1035951066443415576) (lf 30238247673875) (lf 30238247673875)) (node (lf 106115288719541) (lf 123157516910646) (lf 106115288719541) (lf 106115288719541)) (node (lf 193520556703776) (lf 1130534359494672422) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162443) (lf 1044943977549987910) (lf 3162443) (lf 3162443))) (node (node (lf 10805829787) (lf 9150449837458353291292) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595480224) (lf 1117004870659801152) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407076245678) (lf 7231817308207136849932) (lf 131407076245678) (lf 131407076245678)) (lf 810733704162213916))) (node (node (node (lf 2483134469) (lf 14630469643) (lf 2483134469) (lf 2483134469)) (node (lf 12416508069) (lf 1117019162968784998) (lf 12416508069) (lf 12416508069)) (node (lf 14027448523) (lf 15302557780) (lf 14027448523) (lf 14027448523)) (node (lf 2007229) (lf 1071957876316946452) (lf 2007229) (lf 2007229))) (node (node (lf 5436088337) (lf 4832313368) (lf 5436088337) (lf 5436088337)) (node (lf 12953460911) (lf 864791188308705334) (lf 12953460911) (lf 12953460911)) (node (lf 136354475983060) (lf 1130534358286712852) (lf 136354475983060) (lf 136354475983060)) (node (lf 3277089) (lf 7231889376796291186720) (lf 3277089) (lf 3277089))) (node (node (lf 153933775577108) (lf 954857689472204828) (lf 153933775577108) (lf 153933775577108)) (node (lf 12953559221) (lf 981890277923356730) (lf 12953559221) (lf 12953559221)) (node (lf 15369789603) (lf 1130531061630828592) (lf 15369789603) (lf 15369789603)) (lf 3539291)) (node (node (lf 87046201075363972919820304) (lf 9150539909450900865052) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1613893) (lf 8486511185782886891584) (lf 1613893) (lf 1613893)) (node (lf 974899) (lf 828753600296828940) (lf 974899) (lf 974899)) (lf 11543199755))) (node (node (node (lf 319495) (lf 94568469200920) (lf 319495) (lf 319495)) (node (lf 1908913) (lf 981883680853540916) (lf 1908913) (lf 1908913)) (node (lf 123709085556881) (lf 9371981935014948159574) (lf 123709085556881) (lf 123709085556881)) (node (lf 17249018049) (lf 828752501456273430) (lf 17249018049) (lf 17249018049))) (node (node (lf 10134659219) (lf 12885426200) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 8043645207327418089526) (lf 12282388627) (lf 12282388627)) (node (lf 14832853197) (lf 1130500273828397082) (lf 14832853197) (lf 14832853197)) (node (lf 3260721) (lf 936849888569327652) (lf 3260721) (lf 3260721))) (node (node (lf 981870491076804746) (lf 9371756723147742019612) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 96111964126363120197550110) (lf 981901273039798330) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029808136231) (lf 1130517868967493702) (lf 61029808136231) (lf 61029808136231)) (lf 3449251)) (node (node (lf 2617548835) (lf 15302098972) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276964839556) (lf 136353133035592) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1859795) (lf 8781541968785162420236) (lf 1859795) (lf 1859795)) (lf 954862086377865268))) (node (node (node (lf 1206973497100812292) (lf 105564659515416) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 846773498580123812) (lf 12080185396) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14430134419) (lf 126458870415456) (lf 14430134419) (lf 14430134419)) (node (lf 3178765) (lf 891813891356016662) (lf 3178765) (lf 3178765))) (node (node (lf 46732801187861) (lf 963886874261880856) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307581975) (lf 7896161326730020814902) (lf 34638307581975) (lf 34638307581975)) (node (lf 17114554583) (lf 1130496975964553252) (lf 17114554583) (lf 17114554583)) (node (lf 3375425) (lf 891813893100847152) (lf 3375425) (lf 3375425))) (node (node (lf 88521223348365) (lf 954848888547131420) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926223028256) (lf 136354743648314) (lf 175926223028256) (lf 175926223028256)) (node (lf 1908841) (lf 6493920523659648335884) (lf 1908841) (lf 1908841)) (lf 98965375057944)) (node (node (lf 1315079680977813508) (lf 1035927981396901942) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 57729259987013) (lf 125358554316884) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798679) (lf 7231817312605183361044) (lf 7986798679) (lf 7986798679)) (lf 119852807700491)))) (node (node (node (node (lf 1204357) (lf 117661435084811) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 125358688272470) (lf 56628540203047) (lf 56628540203047)) (node (lf 990906280989769924) (lf 8043744303011894837332) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 17249018041) (lf 8781397857995132813332) (lf 17249018041) (lf 17249018041))) (node (node (lf 1302667) (lf 1116991671687872536) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 9371927873127721943092) (lf 11745452199) (lf 11745452199)) (node (lf 1761491) (lf 1130507969470382092) (lf 1761491) (lf 1761491)) (node (lf 3522841) (lf 8781415875692177211418) (lf 3522841) (lf 3522841))) (node (node (lf 84023517438318590189256710) (lf 126459138850840) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 136902151184567) (lf 1117018064128245814) (lf 136902151184567) (lf 136902151184567)) (node (lf 2105569) (lf 1130512369530224682) (lf 2105569) (lf 2105569)) (node (lf 3375445) (lf 1071984267011932264) (lf 3375445) (lf 3375445))) (node (node (lf 10671579287) (lf 1008892084880998428) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 116561118134336) (lf 5033730115) (lf 5033730115)) (node (lf 909417) (lf 8781343810401557757964) (lf 909417) (lf 909417)) (lf 112160655245323))) (node (node (node (lf 4630814725) (lf 1117015860944044043) (lf 4630814725) (lf 4630814725)) (node (lf 1450151) (lf 1144050656337707128) (lf 1450151) (lf 1450151)) (node (lf 13893198023) (lf 139652204838996) (lf 13893198023) (lf 13893198023)) (node (lf 210015244697710) (lf 8560181044298291658772) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 11879456909) (lf 123151745237016) (lf 11879456909) (lf 11879456909)) (node (lf 12953460881) (lf 963870381587251254) (lf 12953460881) (lf 12953460881)) (node (lf 16644833494) (lf 1130496975025029142) (lf 16644833494) (lf 16644833494)) (node (lf 3162407) (lf 8560081971703559094304) (lf 3162407) (lf 3162407))) (node (node (lf 50029725442067) (lf 11544002588) (lf 50029725442067) (lf 50029725442067)) (node (lf 12685058205) (lf 12885426234) (lf 12685058205) (lf 12685058205)) (node (lf 128108474425541) (lf 134703329247300) (lf 128108474425541) (lf 128108474425541)) (lf 3440993)) (node (node (lf 123708011454623) (lf 117658213859356) (lf 123708011454623) (lf 123708011454623)) (node (lf 1459212463588810756) (lf 1035953271506518080) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1666396739890462770) (lf 828759097855049740) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 116559775957003))) (node (node (node (lf 1138699) (lf 864776894657298456) (lf 1138699) (lf 1138699)) (node (lf 10994520702000933650442) (lf 1144013269854797876) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 123159329734800) (lf 123159932829786) (lf 123159329734800) (lf 123159329734800)) (node (lf 3187075) (lf 6494001593950499291158) (lf 3187075) (lf 3187075))) (node (node (lf 10403111059) (lf 116553870278680) (lf 10403111059) (lf 10403111059)) (node (lf 169328347856916) (lf 105565330604086) (lf 169328347856916) (lf 169328347856916)) (node (lf 15101304989) (lf 1130514567479771162) (lf 15101304989) (lf 15101304989)) (node (lf 3506485) (lf 882806693175001126) (lf 3506485) (lf 3506485))) (node (node (lf 18143888236557) (lf 7822239228152575868956) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117023) (lf 1117009263874179130) (lf 140200686117023) (lf 140200686117023)) (node (lf 128108608643271) (lf 1130534361910591562) (lf 128108608643271) (lf 128108608643271)) (lf 3187075)) (node (node (lf 11476967587) (lf 9150620974244193681436) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 14362001480) (lf 56630687899719) (lf 56630687899719)) (node (lf 2040053) (lf 5682272796012252938260) (lf 2040053) (lf 2040053)) (lf 1116991671687872523))) (node (node (node (lf 112711552868493) (lf 123156845821976) (lf 112711552868493) (lf 112711552868493)) (node (lf 846773498580074636) (lf 13691682868) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1744981) (lf 1117019166726881382) (lf 1744981) (lf 1744981)) (node (lf 3293453) (lf 6051252716781923729434) (lf 3293453) (lf 3293453))) (node (node (lf 117108525670547) (lf 1035944469373550616) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091763) (lf 8486457137089800208438) (lf 105015777091763) (lf 105015777091763)) (node (lf 17114521759) (lf 1103509463061299236) (lf 17114521759) (lf 17114521759)) (node (lf 3522881) (lf 8781505959779352690736) (lf 3522881) (lf 3522881))) (node (node (lf 6936696433977169445004) (lf 10469457948) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691389105) (lf 16643981370) (lf 106115691389105) (lf 106115691389105)) (node (lf 8121032777) (lf 7674512144379207122956) (lf 8121032777) (lf 8121032777)) (lf 13690404875)) (node (node (lf 15369281699) (lf 13691617338) (lf 15369281699) (lf 15369281699)) (node (lf 1477237857751474244) (lf 14362968150) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 16712130791) (lf 8781343814799604269076) (lf 16712130791) (lf 16712130791)) (lf 1138746)))) (node (node (node (node (lf 1335435) (lf 981901273039798283) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 14631141466) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 990906280989720716) (lf 1026940576035717204) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2056411) (lf 7674638249566820237332) (lf 2056411) (lf 2056411))) (node (node (lf 1695903) (lf 954863182198259736) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 1035953270701211700) (lf 16040452263) (lf 16040452263)) (node (lf 1761431) (lf 1130534357749841932) (lf 1761431) (lf 1761431)) (node (lf 3293467) (lf 828752502127362080) (lf 3293467) (lf 3293467))) (node (node (lf 118209782210711) (lf 15435874328) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622837) (lf 9371981917422762115126) (lf 16711622837) (lf 16711622837)) (node (lf 17248821409) (lf 1130534359763107882) (lf 17248821409) (lf 17248821409)) (node (lf 3539285) (lf 8560226107782356140102) (lf 3539285) (lf 3539285))) (node (node (lf 1302679) (lf 1008918477186793500) (lf 1302679) (lf 1302679)) (node (lf 14161584323) (lf 1026938375670251584) (lf 14161584323) (lf 14161584323)) (node (lf 7449944113) (lf 7231844329804901122060) (lf 7449944113) (lf 7449944113)) (lf 981870486713761803))) (node (node (node (lf 1613957) (lf 136354743648267) (lf 1613957) (lf 1613957)) (node (lf 1908903) (lf 7822239241346715402292) (lf 1908903) (lf 1908903)) (node (lf 16040714439) (lf 1026943874704867414) (lf 16040714439) (lf 16040714439)) (node (lf 140204310388927) (lf 8781695095570539806740) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1712273) (lf 139646432919576) (lf 1712273) (lf 1712273)) (node (lf 3959857203) (lf 1035927976698921014) (lf 3959857203) (lf 3959857203)) (node (lf 190221619183642) (lf 1130512368188047382) (lf 190221619183642) (lf 190221619183642)) (node (lf 3309863) (lf 936849888300892192) (lf 3309863) (lf 3309863))) (node (node (lf 85232590831888008332066826) (lf 7084360458003596869660) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 119852807815226) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099005867797004452) (lf 134705745166440) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3457383)) (node (node (lf 123708011454609) (lf 119857237147676) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377247941) (lf 126456722931776) (lf 125908377247941) (lf 125908377247941)) (node (lf 2007219) (lf 8781442889593360089100) (lf 2007219) (lf 2007219)) (lf 1409163))) (node (node (node (lf 614411) (lf 981870486713761816) (lf 614411) (lf 614411)) (node (lf 783720904639398026) (lf 8043645206227906461748) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107619411) (lf 1117018066544164954) (lf 6107619411) (lf 6107619411)) (node (lf 3252619) (lf 828755799991205910) (lf 3252619) (lf 3252619))) (node (node (lf 14161240211) (lf 589848) (lf 14161240211) (lf 14161240211)) (node (lf 101716973625493) (lf 12214403126) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101288663) (lf 1130494776672829472) (lf 15101288663) (lf 15101288663)) (node (lf 3522871) (lf 1044936279760633894) (lf 3522871) (lf 3522871))) (node (node (lf 1279039888305635340) (lf 1026920781068025884) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1144019871287656622) (lf 1008926169741606970) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 135805324288199) (lf 1103512766159634536) (lf 135805324288199) (lf 135805324288199)) (lf 3383707)) (node (node (lf 12013854883) (lf 981883686356729908) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 1867848) (lf 127008023044291) (lf 127008023044291)) (node (lf 2023543) (lf 7305586274501646270484) (lf 2023543) (lf 2023543)) (lf 12214255627))) (node (node (node (lf 112711552966797) (lf 139649520484376) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228259887) (lf 1026937275353301044) (lf 4228259887) (lf 4228259887)) (node (lf 186922681532436) (lf 136354877866086) (lf 186922681532436) (lf 186922681532436)) (node (lf 3244303) (lf 7231844337501482516506) (lf 3244303) (lf 3244303))) (node (node (lf 117110136348821) (lf 981902372551442456) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642742935) (lf 8486466144289054965814) (lf 105015642742935) (lf 105015642742935)) (node (lf 1144037465285836958) (lf 134702523793446) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3342661) (lf 936853188446388286) (lf 3342661) (lf 3342661))) (node (node (lf 8117414155484147122316) (lf 918839887569354780) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197744801) (lf 954868679756546112) (lf 141300197744801) (lf 141300197744801)) (node (lf 16712016101) (lf 828744804203675660) (lf 16712016101) (lf 16712016101)) (lf 123151744958471)) (node (node (lf 12148121765) (lf 125357211877440) (lf 12148121765) (lf 12148121765)) (node (lf 1486230763019452426) (lf 14631403610) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 17114783959) (lf 7010483405318030360596) (lf 17114783959) (lf 17114783959)) (lf 105557948629003))))))
set_option maxRecDepth 524288 in
private def p27270 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3846898cbb1a463344143818b00b6108403085cb0b9201347f680b11a7a00e42178431010a3d6c20983ac8d3b01840b78fee8d0f1d5c343465f8e821a7213cc29d0c3a08847f940898c4a188430e8091016a3f8a043c6250112400c0309009010e0a7413c826f06ef07741324279810e350430e837705f20d7a043d00919f2343c0e7804f0112189430e8279010e022c0c18ff519d63f94698826f05320d9c1b182ed06d23da213cc0890cbe34c430e8ffd033a403c13c835ea01f17342e0824b06113ff6149861d05620d8a32fd00919f2343c0e7900300c2022431282a504de0a6413280230cc2337402d8ffd0cbe02b467586831a813ff614c900300c23ff421081a10145197e13e804f0c3a02347f6867f06d2197c1af86bb05da0862806c29d0611402e0b3878aa013091c6a04f6985523da410c50078eae1ada34cc7590d31400e044900105261874801900583420d8a801c08904f240063128fff84e609dc03282991ff13ff604486250c3a023c048809306c60ad405982731ff709dc7fcc1d704c93fde3ac867c9fcb064c30e829306fa0d8a7f0c6250c4218747f2478b8c3e1a3e031814c8d0718740c9837906c519860cc8fa086c31aac3ac8682811304cc0448d1e84f30ddc6a0413380ca04ca044c36106d21a3c0d080890c3e187402e878b012602640508279053a0a4c6878d31009e19823c5c05d06d218741b382ed05fe343c02781d30506086435b86bb0cae197c364867f0f1634c47f082a88f17022415b837d19d61e2c0518421086602340578d5c8f1733ac312862300c2018c64f817d19ba055c3c54fe1814a34c40548c9f007201521b0c3610d1f0684044861f0c3a331c7fb836301420a642818d1f091a1a3c06380cd1fc13fde663804d0342022430f861d06d23fdc0498099014209e414982991a62347c02e86609fef068430e8ff69eaf019c7ab4ff786ce0c546a0468f809a18741af836305da09e414e81191a1e1a3c0e982190ccb199435f4caf8d7e0234332868086c318741b0835e8d9f187c367413385320982044cff519d6022466e818b198e350430e82fb06f20d7a044cff519d6060c04480870c3e018c0a6816502a6059c6578c9f005a01ac338865b0d963fd467581830116021c30e813306c60da41be82a91a613fd60c1861f030a061c66e8cc700c61b3a7f8c1d3043104ce0c1861f0c3a0264050829d05260a646878d311a3e074c27f813306be3fc466e815101ae331c0c3851919d53fc60c58361198d04ce0c1808b0112021c30f83691fe20aa466e86c9030a195c67586c1037a095c09d813312613fc630f814d02a206f406b8ceb030e331a367c0d702a119863308ceb0d9e3d2c6ae4fed8552023436487570cf51b3e30f80b105521b2432b867b011a108c2128fec8cc3187c30e80ad05521b3c33086af09fe14140d781531fe2053466e4ff383420d9a7f8c15302aa055c6578c9f1fdf01040404fed9aa63dc46ab4feb8c3a3fa60488fe781260d9a7f2c093017a3f8e1c983629e6f3cdc3064fe19f4233727efc2071edd3e8630f8f7f80c6054279dc5e11e750d8617d8d4086bf0d8404e835e8dbf11242bb8f7e8cd719ac36f41e19f421b820efc1df03c217527eec4490a0d3f6e23d871d0c2219a633487529fb33f0c7d44fd78bc23f247e1cfc30eb93f560d385089fa70ca42da84be9fa301d420f4fcf8bc615d43064fcd827205727e5c71d057e19a436b82d69f93178431d4fc785ae3f163a586d38eb61b4a7dec5dd1f793f0e33687490c213f0622d847a9f7f0cdc319448f8bde0f5c2474fbd858e0b927ddc1a106c602842804fb981c60b5a7dbc5b505ad3ed62f086109f6706a42844fb183561422377c66d0ddd3ebe38d847a9f5b1ce433486f506dd3eae22e84be9f5317b431d4fa783560dba7d2c66d0dde0dba36dc6ef0dab1d7c36d46678daa0dbc33386f29f471d747d0c75f0da13e7e15e82d69e4316141eb8f209f3b044c17a4f9b8d4a1c6e3a7871a8e531ca43af86a09f3318742fa86448d2b19a434a4f978e2e3e563af87289f27199c36e82f49f231c5c390c75f0e413e3e7c485d49f1b1a947c5c74f0da93e2601180250a693e1e2f9811309213e1619986329f070a5c12f4f8189b20efc20b4f7f8c1a3df628384578e9a1d3c39b445188a2025422b453d8bb214f27bdc6470c353de600b802507913dde14c825e9eeb18a431884d5038a070c0c9838a9ee70b7406981029ee3019c21b83a308193dbe2ee831b065e0b8a7b6c0cf02053dae606857118113da635b8f678eae1b227b2c43d033e129427d4f638c3a192c7b0c3310c653d7e04a809f03853d763a0868c8aaf0f942ab855f0ba93d6e04d802883b707640ed85d49eb310dc1f14f57887210327aac0bb032207027a9c4d508353d4605d80549e9f033c08241cb89aa107a0e2c1cb0122071228ec51d0a5310cc22a45218c3a2de228dc5290a4218ca289c51b0a2618ca7a6c43308aa024427f44fd87360f9227cc4fd013e13e27a5c1950a3a10cc27f4f4988620f927a3c0bf00a93d1621883e29e87137419c86329e8313743194f3f8536098279ec4d50c653cee3078f398c723cde3a48f358ebe1d72799c5e50c213cc606f814a9e5f179c3084f2d88ce11a40144327858a0cfc1934f2b83ba0a5c1154f2988be12f2602c4491809) (ReplayFast.packedGroup 6 0x104c664818906d602b44048fed085a40ba209ccdd199e187c30e8f4b0825196e30e89fb146a0d145004587809e333413c865a842b328411c86250c4232c46658587042a06541c74cb199a61adc312861d0c420ddc66c8cb113f628d41a28a01062a0e2a658c6251961336666986250d7632c6137822f19a11fde8398b368d771874340d07513f5085611c86b71942189431082150b0e0da41c5838f062a1a0235bc62500ca018413987be8d0308e46678ca119a609fc30f861d0d02400c35b87570d920aa40588f4b19b11a0634082391942334c312861d069a0bbc51a8cb10242008c132826f040631f2340c2391942334c31289fb15820bbc658812100460994137820316d9161e6658239199e3284669827f0c4a40dc2c38cc90d0214844fd87f70fea2cdc1a390030d761d1c362825b199a09940eb8277016a070403f8b488d03161c66490371942332c11c8ccf19a61a04052884da03a0702340d07305da013c13f861d20760d141a1884d20061afc39886812096212c046504b8c3a10840518591018633742138cd8a007013c801503b809e202c15486cd0e8e1aec801cff10432400c66645879942332c0278239199e334c13f861d03120dac0568b3710122f1c1548fed069a1b3421087470d760874824858719b940de650903b206e0644664503b9996334c2e685c119620c341779073158140de11c8ccf1942334c2e685c106d62cdc839819f0619328611c8ca12096333a377c22f04dd08e62e685c10c3a1bbc828823920d60a1c82c819920760d8c18482b1045216348278a2c84731bbc82885bb0b9a17242e0861d146a0ac41af8363033a41dc11c83088ddf418c2dd85cd0b92170430e86ef19a641b41589073206e0d1483b8305047308b411c9070a0ef16ec2e4861d04820934838c53f18f940de83186ef19a641b41589073055617342e09037045241c418250378c3a163481b8cdca0db1bbc66990630b7617342e485c10c3a28d41a2834d140227c418a8305045a08e429f8a268ddf418c2e685c10c3a0a1c8368235061a1bbc83982b120eb28d41a689f0a0e71874839833f069a2f1a839c61d16460d1456b46ef8b9216ec8368241049a14fc14385cd0b8208d41869071162a418c15282c50dde0ca2838c5c90b760904126853f20de2ee2377c36d0dde1b82837c2b1144d41b614390630b9a170430e830720da0ac451a906f13e141b62e685c1060e418c30e906d15ae2f1c837c34d1a6941b62e685c1060e418c30e8d35068a0cfc59150638b9a170429089fb05620aac59b906d20e20a1c837830720c541be2dd85c920dd41c62dd85c919a241be120824d0a7e2db2836c61d06c60664835c24b19a141a61a38ac0a0cf08b418250659f8a0b52831cac1068e34d2830c5470b15348e0ce8308994341440cc8ca12076348a82fc5eb0c75417615f82d4a0b735142158d4aa0b31874828905783320d9a82ac7551e5d414e36c86f90eaa1842143c197050d4146150829319e9413e2c280869943066414385cd0b8218741528cf5054240ec1b38ca106114136162834d06511d763af875d1f913f8604880bb1fc1412e1528cf50542407a824c61d0b21411e21a80a2a03f1874651c4410b213286114858c991302cc80f466181a21982642cca3194232140aa8c889943056c0ab8ca09947328c66481591915411604f8590a077187481d41e1857e078210fc1d30a9e087a821c7470d754106026808d0d3a046281fc0b10119078616a81e1065140f63af86e09ab716842cf8d5a9aa3152c2a78d50a0770d8c18a83668cb7074c32d5039813e0d9a32dc65b1fe140de30e8bbf0b0a2f1a81acfc50c1d34762cf8d1ca067168469e503180763d427e3cfc70c1d3536683854f1a9919c63ac8670a05f325466a4cf5810e166c67a466d8cda1d7431d502d992a353a64ccc95193140ae01c9020a04b01740279024a0531d6436146578cae1aea813c1bd07253ff60278ffc992b10f464a4d558b423552812c1d31ffa196e32d86b8a04719ec3ab866ea04302cc02a501f80c200e4040501d80aa406e3128623007200ec0bf5019885610b46a650178866028a80ac67f0119404e2d08d1aa0231d1c381500f8d7e1cc43835009809e01446825003839a09927fec1d304353fd66938ff38a9e3fbe1cc83dc9a57338c7a58d2a99eb00140438d2319fa17242e085bb04a2091c2b28d2f0a7e152c63a4c958c3e187425285028cb7196c36182588f17187c215842d1a523dc469346cf81860be629281c8850f018c36740898a3213fa002c0870c3a0a740448ff3000a060c1b18367062a0bfc69186210c4a0e4c1b4828700ba187c30e8c951e96060c2d0859f1986356c0c5823319b233d43c581531fdd00160438ff301124004099829d0c3a0be40c9868306c60d9c17f8d23192a0da430f861d000a10843df80a3037e13fa17cc29d0c4a188430e82f90726401217cc29d0c3a0be2002c05d015200127f9c089200204cc14e861d1a260be617c8ff29fdf02a40178fe380d60aa433887590d953da6033842f01451a2e3a3868a8d3b1a2c32bc7470cfd022611880888827168466c400585020aa47f686c9000a013432b8cb70d82096213cc05b00ba3332044c29d00c20ddc04386250c4218742e685cb04de09e40d0836306ce0da417c82ff01120e4c051900b0d3a)) (q (ReplayFast.packedGroup 6 0x325c1338cf3005e340c027868d20b6351402d828d00ca0a3c13281cd1a860e6465d8cbd019a062c00986590eb219f404680ab014e422213cd0790d1a04ec032828f0b9a17242e0856d19760c3463082791a0e33046ab8d4d19870bbc58d42798c4609a420d8065051e09942e085c90ada40240e6825504f22bac661824b1a01330e311841b0c3a0bbc6438cbf2102153c1a68c1084f3016c6638d5d20c633e46a980cd04f132ee2e0813b00ca0a3c13280230b9a4272630c0c5202d1a3609d8441051e412213cc399005e02ac037801304bb40ec33942579ece01ba09dc5c90b82095c838814d031a062c6818087197a32542b68d4318c2153c09d8b7284af41e4361868d20e2053419285cd0b82095c186909904f232ec219825c997702f4312861f0c3a188427f851900aa092c01d803920360e34642897b070725441a3896884bb0c9412e8ac10b8217242b686bd0a4234041c18b368d7b0bbc65f8d4b198d0976192901920122b0412e8d0920fe337a12ed00903a60bbc65f8cb31986331c2a780af04b91a36838814d0b9a170412b830d2132187c30e8d1519f632dc02780cd05de275421e8503091a046434687410d7a090c67781cf043127562e485c11a2e15b484d8b1a8d87092c69a4421822632ea12bc14d04ae1082251c2af0145108630f861d093e140a12bd0711a26095c84f84a3213e025430f861d1e9613940e48383049e17042e4856d0842351c043859d1a91108619290851a81095e2e090710b9209e46898c950ada10cc04a909904ae340c6a180870a9e31845b98139203a275212bc10d064a095c1e8902c84af0c942e085c90ada4024210825704b62dcc3ac867d011a02bc66f854f19cd095e2108d0f19d6074c057808d0cfa1d643618256a13b4274090507f815e41fa850c5690b19427e2e685c1024e427612583049a27092c6895099a1320a141418d02a133426468a509b9a3e153c67d5099851233ea630cd03010e187c2e485c10ada31846a150778c3e187483b478b8f1634c283ac44120e9425e1508ca2a12b126c1f450938b42021a68dcd1b1a3d1d363a681b087fb0e641fe46578cae0232630c54f18c11c463ac87108813019c20450918946048a847c0c10385423667d82691919325e64b82691a29422e24f83088d3b023434e8116a113187c30e8d471e963392843c61f081b019c20650858c3a420e5b9858516f14206311806908362d22148c29101450f461e88d5c9a57187c30e8d2aa0c7347c1348c9e87a30f442e485c120c63422375c61d0dd541d630e9074a05b40b4661506d831a016c836507f811a41f633e875904b71b0c192828500b6096a83dc44120e9346e68d85a11a2141e630f861d087a126c28150778a2a13fa83ac29f0b2141ce13f828919f941c630e84410dd541b606682ef208141a62a48b72a0c715b46a5c54f16e509a61478268810f021c6a5506188761642827c2a10b21412e032829b04ca009c30f843b081940ee3a3865ca03340646a984291aad19ee33d808c851b40ec145828d1a0540ee68782891a9532be657821a84bb331c30f85c90b8209745b986c30ada1d647b8867d198210ac04650238c3e10ac2169022a06f02742c8502f813e0274824467780d619dc35f50258a2a351a67ccd1f04ce33e232bc6570439408e6748f7119cd407e30e829320ad402e345869a9fef148459b4731802602347fb86588d8f1cc43634ff980ca3fe27f2cfe519b9099e0eb8266a007028422a5001833e127c0914fe5864a347a1a7c18d00b60d3a37ec7470df93e960eb827284d3018413482608dd70a542c8434f869e04f437587310d3d3d9e811808c99b319f40464cd39a220c94692429780ca0a5a667c72706e1099e032826704c5332619282569963017412b4ca99f4203440c04ca1868a0db2371c75b0dc51d3634586ac8e571b1c33bc7310ced1c9e1bb86f2852f077414b82648e331bbc44a8a8301d2252a377c6ef01ce03ac4d646ef91f203bc43346638e62198a370c45d1fb519a6334871c8d83115c28446bb8bc2183a35bc7610cb71d6c39545879f4a1b821bbc74f0e990a1e7f2900084731c9c39d8764842b1d6c38c4151857e0b5a0a6c239194208540cd828706ee32f40a68ce5030e013469286b70c3e054401180250b0e345432d901f1a961aec210842b081a351235dc27b00ba02b4046867d1a6a167c3ac8d490d8608f412c81d31a05196e6928d1504f61874050865b053e340c83090248cb734946a582a31a6a167c11e8d488b0f099414d8d4b1a6a167c1288d48829b1adc1bb8d250c3e18740c78151029a402c01180d102a6325c6548059015200b4035866f0eae1b042c382650536352c2d08f4b1a8d161e64b80591a4a345413d825903a607446818cf3045e34d21bbc2870d6e189430f861d0c42161c1bb86bb0fee0e3c0c78151029a402c01181bd04e6099405084fe86ef1adc31285cd0b820c34183822506ee08bc18a826f0cb5161e35b86250b9a17041b4865b0a420c34183822506ee1bba10acca119a6161c10a852186d241cc8348520842b328466985870d7608e431286210fee0e2c10a824704dd104e3608f670551085631086250472328466985870fee0e3c10a829b0825161e10a809d0472333c6508cd304fe17342e082ed044a332c182830d009e0c542c3829b19ba) (ReplayFast.packedGroup 6 0xc2e054827d005e073c10c86b9200e19c4364806d0552054c1b48f5486070c0c2e3830a882709ec209473980b23f8a133c05904cd087e02c821e84af016412b4725809e32ba32bc04f0cad1c7602e8cc887fb017c1fe471589ba3dd212ec18704b91a36050868c827b016c09e4219809e0862037c05900dd096602e8258827f016c09f414180b605021edc05107b50ffe02f83fe87b301441ec43dd80a20f7210ec04f043904660268118822f013408b4115809a0452036c05900d91c3e3a787248dbb1d3c36e46938e9e1a4a351c75b0d45004e3a380128d6b1d1c35a46858e8e1a1233dc7570cf519563ab86548df31d5c38746f78df21bda374c6f90dd11b6637c86d88d531be435446978df21a5a386c73b0e711c2e39d871c8e071cec38646a78e761a9a37fc7430e7d1bb63a1870a8b6f1d7c2db46eb8dda1c52359c6ed0dfd1abe3a086ae8cb31d6432c465d8eb21aca2dbc7450b6d004e32e80128cb3196400946558caa004a361c0651f051afe0328f768d7b175c7bd467f808e3dca33bc0c30a39021603080848a7f176429f42e78bba0b9a174c5dd05d1101e03384068817019c205426580ca099212fc06504bd098e03282628c8b187432244c98c3e1322041c0610105020603080808a8b17642a245418bb215022a1c5d90a85122e2ed848a85cb177417242eb8bba0baa171c5dd05c5186e2eb861a8cc7018c798414b80c6052a0a4c0630291053e031814e8b770e8c7ac4521807e3d42209c41304b10f463778a5282f30644090417782f218c40bb4391866a09ba1c4c27f015a0dac15442a3832a14640e1428d8a4a071213cc4ff0a0211ac2644269872218ac1c4426784fa02a433b8ff080d70164054802f00d5098600986630d7d0976064812b022904ee031819b18c1021e043813102990236011819b1f41021e043808d04763342046c13b0346021c046823f047641d412e861f0c3a3d2c8198d4084bb34bc698859d1a5504ee09d8087047634d209dc087011a04ec12e8267064a09847a34267852e344468f823f1a39097609d8087011a0a5c68d832504c240843128087052e0234310838f046216ec11d85c1047e186c09d8d1b064a0974114827884bb17242dd853f0c46106c842825c84c300ec01c901b190a25da09dd075010d023611b8087810e0532044c0651e7d021e09d808d1a4a021c0d1808921264222044c61f0c3a0654044425b807e3d1a043c08d0276351412d808704a234d2043c0871a4a167c6a4425b84b6110c30f861d204a3d3212dcd2519ca0614681827d009e016c6a382690cfe1d1c38184230882187c30e85a90b22162c6a4809d0a8e156c2818d43091a3fba046c13b0c3e1874133808d1e96096c6948d551aad096e09d8267011a096c0ca826084f30c947fb42618176213212dc6210c3e18747a59073031a016c312838b04b609841288d5a84c3068c69582510b3a34ba12dc3690c3e18747a58d311aba108c058825a843f02a47f6408d811a1884312813b071e17342e0819f043d096e687804f1fd9087e18685210fed0236310862502760e3c0468d2919d20dac8158ce90c4a188c64d817d05190236310862502760e3c133821f04c240ac839818d00b61894311861f0c3a05f412d80a10a06123413c8cdf19d6408c645804f01520234836867f19661d1c64a87031fe6339a13cc36b015a09e4646828d82ae263213cc18d00b6013c4c68157193e10ac836808d190e19fc64c87470732153c38183dc84c341cc67e8ce30f1634c481582608437013c10d4261809e063402d861f0c3a3244053808d0cfe1d1c381825b0142140c246906d197232547fa425b80ca18947fd8260843f1884312813b071e099c839818d00b60a8c10f828d00c202cc0518433087a40241e8832504b641f413c43d1a026347a146c6210c4a04ec1c7828c84b70f446a7421fa0e617342e0861d19fa34446698d310fe62de459b834704b614843ac830d0d72325410f8d268d1b10fc2e485c10c3a4282133c13b04ce0a6c30e90450c4a019414d826104ca075c13b84410166028a133c61d04ce19f604f903684cf099c21a9076851b1894311827302fa0a3419289fa851b34446478ce102ae0dac4c642678c3e187413380898882022213cc423207d099e815826684d3108c04680b1015e338a133c61f0b9a170430e84410a06127c1868266827704ec0a6425d9ed6358209dc13b0b8209a412e809f0b92093c2b2909484d340bc09d42678c4a188c20d817d04d20c94560827905de337c1338c8c84f332cc1338c8684d3338467d8c8f196e055c177895484cf055c4b6425d8d86170409d809f0dd617242b685cd04ba341c6ab8d4d033e1a3212ec13b013e1bac14685c10b9215b480c900900b6060c04e80970c4a188c2e686bd061a06544ea827904aa099c134826502fa073433e89611a0a32d466f908d19da0e640668157005e029c009825d00d525861778cbf1966321c2a780a7195d19f633e89611a0a15241278d0c92c319f41278d508cfb187c55f8b090272258213cc5c10b9215b413c824f0cfa341467d8d0d064a41a24eac5c10b9215b431286230c3e343c6638d53049e0bbc6b0854d157e2c247f2813904d205f44b046bd833e04ea346c30d1986330233ec2ef0d7a0c9465b427993aa0c94560413ba0d641e409d825504f2))) (q (q (ReplayFast.packedGroup 6 0x43c601f80548e3b006c1f1465d8a9e1c720f6c65d03d943be26e8180a1db19cc35a81eca1d7136424550e982ce020a23cc45d08f13f0e7e18636a1b300b486c50e78d720862872c4bb09f5438e263814aa1c317647b050df86e2143c38686f4a1bb133c20d50db82b6029c03650d982b6258286bc02d014e1cc286ac5cf0915434e26c846309154346295853ca19f073c10c45518b0a1542866c585068e3fc2865c71f0db20b627fec2831ff91d763ae86baa15f179c81a8f9ea0a7414c0a84f5d8e961b4c7cf47058af60f32003c70520223d7480a8007022d3686295853e8e071774857456b8e061d4a2b3c56b0b86159a398c15b0e6136466c88e8102b236826c8c15b02aa3642693c46309b2349a864c5e10c6d431e03f841ea18b073c85450698d82184a4aad0690c251cc6036895501e51af63338150822317d435e410f8222043c39850c38bf60c5c83e50c1867a0c3285fc5e90a0e1ccc79a90bd8b0a18da85dc63b0e7f1cfc3b250b986da42de37b87669ab70ce46ad50b58da60b5a859c2d721633e2c39b50af866e3d02286c6d70e1a1432856c4d10c6534ae1068d2b05c542ae29585689f8303ac7e050a984fa1c9236dc6db06dd1cae0e7871d8516086a363c43f07c91b1604f809503911a7e30086448cbf004c3628258827b0c9432f813d00020034395465f8d3e197c36386750e3a000c036472b84f61caa08cc18b019a0462853c46d214b0eac2ea475b831603340aa812b0eb5428e0d590a18376184a84fc33902fa32e40688f7e912322444a3886301d626a24a3c0e701de23d2448c891128e03a453f509d897e1ca6394815ea137118c84cc6070ba93d863288f60a12b16b42d7902ca127064c7bb508d864241f2697c53f0a7a012c6975089859603e41745085867201fc1395081868e0dba83fc5f720fb193c30d5077a0ee1efa83cc06100ca083413a507780c20194158907583fe09c2839c1ff05d541c60308f52a0db03a47e050198136023c0338061203141ae26e841a9bdb37f46f681571ae141a63a586d302a1418e075905ba0a60b5a82bc20304e1411615e80e705ad1f3e199806100c61f3a81fcdf902ae35a281dc34d1e7540763a586d320b91f3e26b81bd02f91e6e2b7853e8f1f117423d476f80ce018c266901c8ed71dac3c7876f01de1dea3c7c0e901ce1f3a3b5c76b0f1e03ac3cd45f38be63e7281bc34d1f5140ce36b870b1f813e462f9811301d212447c8847aa05f1174075902d88f6409616b90238db21c7a648c061003a00540318c9102ed4086030806504e5407623284c8a037018403282749f270cd40ff827485eb179c17a466b9f261d8a17ac2f50c2219ac3aa4d1b8bba346a80cc4550835404e0338063201711ac264500982b605546c94d51866235427fdc63107253fde02280849feb078c0f285d49fe714642804655809e073c32a439988560e642a783dc9fe317a431c4fef8326028a7f6c0c1032a028a7f2c43f07d13f8e0c9829306fa0d727ecc03d00a91d763ae87489f5f06ec79746b78d6e12fa7c1c27d0502385a6d5c27b04fa36aa658c04702111cae036872b19613dee32686329eef019414c80a29eeb03240668d648d3b013434e4f73809600a27b5c5311eb318142ea4f558c8616427a6c49b1e9710f41f44d47886e351a79fc2c7066e0b92798c0b7010935867c586f29abb0d347ec4d5b89ba01fc0c04d57834614226aad05f1aa7142438687649aa30ac41c94d4f83fe0b8a6a6c64f0c65352e26986329a931784370410b81a20522083c10b002e041a6a3c3a307c9351630f86329a8701fc13b43cf8afe14fa1e3c3c700360f3a698c0b9010934be1ce83c89a5717442a14d2988ca122a195c3450655349e1df848a9a4b181c1834d1f865e081c1754d1d857a0d1c17a4d1b865e18ca68bc2c705cd345619782e49a270efc2a14d118dca3e2c0a84d0f837a0e32686c7350a0d342629780289a0f016c02f8cd308ba3ebc3964d0585320d8a681c1ab0a1d33e667c82d699fb03f42454cfb8a5e14b40144cf98b5e1842679c47b08f2038c1d78181083e068c221850e99df176431941bb8e4e0dba0dac1bb036a028a676c0ff05d133ae077816099d340f43504ce7857e0cb2672c2b10715338e02d805919c306a40af4cdf86ee1842669c45d0985332614c90568013013c38390110cca4054004821a998f018405a80a2998718c420b4cc1899e132265fc39b07c532f6204840d073a072a343c1950186405a12ec02d009a029c65d825d0d0e19ba65dc15b00d932e626b8180996f00e40414cb5812a024c2c84cb381ba0522090c197024105c60b88632995f14d42ea4c9f89b618ca64cc3a7074a175264bc33705c5325626a841687030e1c1c086329923042426d817c991b170c30d4c8b858e0b8a643c09d03813216325864498c306841ae4b0989b218ca3a0c1d104b21d040f649d5820a042c06982e292db0e541ec4961835a01b433886aa909b110442649558d0a19ca426c6430ebd0dee1bd86328fef126c1f147f387360f223c5c02707951d7e15085928eb7045c805813e8eb317742eb83228eaf02841ae474f887e028a3a3c19303811ce61cd83cc882709ec02e87390006104a3a2c05d03a2104a3a1c6f706dd0e7e1d0839f0ba91d0635a86c48e7f1c34283473b84fa1b26054802f0e71) (ReplayFast.packedGroup 6 0x3d5a920c01d2481493e3018564a49b2b5c46781131741492e049809106c949261cd83e6a48f3f64129410d8bd60432922d23505c5490e1a3836ca483005408491eca47f42dc31c523d8e86455a35bc5eb08be1adc31b523b812a140a91cc44f089a028a1a7c0cb069d43d623391dca183180c2ea84918a6243d2111c533044504363908f3508be124431d810d218148de1dc848a847317ac0898cd50472124291ac1f5040a00a2919c46d1ed543be03d90eea463019c051522f857a03ac16b4d539aa618ea8ecc32123b148b666a8fa3232548ae7d38d619ac20b5a914c6d30d21489e2208f98a44b00640118108a44710ec852840c88eb009c23a5211a4223eaa812c0eb2049488615e902ea43f02542804f399e72184290ec0a10536486e64284faa43311b42ea52179f2a12fa90ac0fb04220ba2909c61b0bf212c2908c72d0e3611e2907c04502fd3e1e22f8f86a41b15fc846519b81d6466a203c439080d482e23591dca41303ac3c74223844615a2903c1ab06e13df67be8610a40b006401383c89eb317642958f58a4070eec2a1511b89ba01ec88d520189ba006c03d83c322dd30a662c845d185147fe2a790a8a3fb10e428051fb81863f428fcc52f03ee150a8fbc439081147d62b48563044e1642120c38d04820e3a8f9c19302f547c62bb8a6e9923023c04b81c9192147be04a84faa3db018c030817e83cf14bc0f351eb839205f28f4c17b02fe02d40e4516fa2de10728f3c3bf073a101a8f2c5e120b545768ae8f28a3c70efc50651e18e7e43228efc605045214ac2bd85649f7311642da8fb8a17342e431c51dd8ad2159421f83e29f733ee424551db8afa186a8ecc57d20fd33ce22e8cf2a3af17f487b51d58afe04428e9c39d081547462bb8bdea39f3f1416c51cd93e2411443d51cb834e05728e4c28b0e49450e07381a52285471e30285330ba9471626c807b0782107a8e1c6c10c213cce15e80e71e6605828e0c52f03ee14fa608c5e10bc630428dfc6030ba946f61eb81131cdd46ee05690c4a373181487b51b78096011c24551b59efa1aea8ccc2a5233146ce318841e9fa313747e851b181d611ea8d7c04b079946b60759148a35706a48a151a9816a02028d3c0e9113146962dc85bd0ac5468e812847e9a13151429f83c31a1146863028308a31714ac302918aa33f03ac42c5183a3063cba8cec06902c5466e8128fc0a333068c1b851978e3e1a5c09651958632186a8c9c2bd05a942961d490a4a32303bc8a4518f8086020a8c6c2a504dd462e1148568a29342548a45143868e450a8c4c3ab0a69461e21784068e871d0c3b35185840609ba8c1c2bd20c94606675917f99d244328bec0ef1a0d45ee30e85ff0ba945e62178454a2ef054416b82bd157945d60d481a51219448e1989122a2e7184c3a586d302a20b5c15e8ac0a2e303dc0144fc59f8a184a8b7c40d085e107a887c0670052040c88750dba1b626228b6c1a910cd45ae012840c99fb06948b04cdf89b20f0467e46e58dca178466f5169862a0c0a8b3c3311a9945960d49163867e3eba8b0c3471f5d457e011802504ca02842065151813a027c8a8515d8cb634328adc02500360422679ccf30c25456619c807f22111b862f086e09ef7175c7bd4ccf999e1842370c0eb0dc1455e2f683470c714556071813102fd454e1d5840c99e713743a58753042a1c3467941e582a23f1435d41d783ca075c29f515184ca009c206511d8ae242f488e8762a29f15dc306514d832e035c0a5514b8dbe29ba8a4c6111f6f1d2c36982151f6d451e0618454a28b419430951438cce3e7a8a0d0a7081944fe2bc852b227544562bf9114a27b15e486851098562442285ec5e9217944ee2fb8562a27316145df51379c5e168471551358b0a30ca899c0ef01d621aa898c46f0ba944be07780eb10ad44b67ca8732a25703a437051298b7218ca7edc45b1fb535362eb8d4ca24f02740e444578a1e115c3094d55868a06a46aa512587c615b2891c2b104ed44862bd853e9fb717947ed4f5d9eba3cba88fc20f0a8544761bb86ba9fe316147f8511b8786107a88cc0eb01de218288bc2030a8507861a281e0a22b080c2a25113840614fa884c20304ed436e0d388caa197432c23f50d983520572863c2b304ed3ede7db847aa13f135c84f413d84fe04f26aec5ed1ab9099e0278266997702b465d509b814e43622a8c5e90aa1104e054841280df00bc0374ff38bb6426a7c8c0ab00d9347e22d8f90885306547f943fd88520ff266ec02d21b5335e26e90c699ab0d1c7d4412181ae0482666c31b1a3d332e02d861f00be335c7b88cd500ba333414b8ccb209633742e485c12211444630f814f004a1a3c04f840d0332021a881c64b220541e619a90789f33191c7cc510f873a122a886c05b00ba339a885c4410536028a884c54f0ada210a65fc43d093632fa799cf8d05ad19a63348f32a20b15fc88251078afa0442882c3210221440e1a9869e990b17fc64251018ba215a287fc33f035237fa2f7c5ef0bca17ac6404c778ae615dc63b4be18b0a2f8a5eecbe10ae22f7287ec1cf0512086265bc0b3196d43ee01d8f4e8217066c08550f98156109c12b50f78baa0e7c87ac53300513cde2f08f370c6d43ce1cd8f449a57156c36346c383ba1b0a01bc03707e60eca2c6c3351a55162e2c580a10b19)) (q (ReplayFast.packedGroup 6 0x68c13484c9050a0d4c2c44413834619441c983310c4a09a4960809101260da4282868f0292138c2638023004a031c06e836721ba097c1e582ed1eb216543a6841326770e6489bd1371c3104560c38114873304ac1cc4413a672056c73084131cbd4ce66f08ddb0b42378a3a6cd7f030e271408ac74d022927160958d708d671acc33c498b938a21940d5898a832f14ac2bc853e81af035c0cb5337807604224c1c0bb039110de093812501220fae00b805487b710dc1d183ea801300241ed800b00221c92462c8c5035606a442e48c5918a069c4c1486b90d62ed446981a7132121ae43589cb034a2452435c1ab035221aa99ac39d080d44862959120a667033c09253319f1a3f32997c04b0425323618f8207265e0b8c3158c8d0a7d4cbe2e8853ea65b14c41ef85689e7f03fc79f43ab8b9e13241d58406a07716142b8903aa657136420f5323865e4c8a994c32f040e4c8a993d1d9064215fc8618f2b04a54c961878fbca6470c3c645501780964a62335c54f0a963c3a0b9c5ed0cd63ea20b8c17302e10dfe0d0901686eb0dfc1ba8632a6434c3c378531f8666176c64f5033a066054298ec5eb0cd6417a98dc2bf23c94c667c6815ca62f42dc9495315867e4c1a989cf030a9e3bf2988c60b096d4c3e3719306a61b182c259530b81de3e7a984c2bd25c54c1e15f8328a60713446a652f18d823f3a973c12b06dd49862e885c3061116de15f85b6a42b0b1419f82f2a21343542a1500f9fea0992130c1cf04c243f27dfc331221132ee0168cba822f04ac08b473180fe4982391c337242901be054806e8cd33dc4043410f809a043a003c04d000d0e660168730843b153c1cc900f0439045e0c38116856b0ad415680a28b13138c585858916421924560866915f2134c2538b0115be1c8c396845f097e04e44b18fbf067227c27dfc5db25cd1c8e2f28377229d19a62718b0b0cd2139c58046698b122c842f28ac1114e192430e866915ae4c0c895902512c629142ee8fbe8cd3116c45386490c3a19a423d8fc101d229144b185dd065e135c31946698b1219a459045898b122b5c28a8adf095a2be42558b0108b64bc43919306a04b3f0415f9024a60f123c8ec8b1a8b13229c2c48963034a4c1a2c4c5890a2a144427187e109d613a40518aeb00ea494a983c4ad15f2138c58588a725c22b022c4d3070b122c6c2738b0109c62c2c22f8515095a2b7c57c92f10e46123a983c4e71602138c585845f014217d428a8f99053a12b456f8af925e21c8c2478b1b0afa159c2b293058a620f8a981c4d309ae2be44b19301834a4b8297fc2031b414bf601d8054a5f707fc13b4d4f866a353a97cc5fd0b12191297bc45f027212fa97ac0ef02a14bce19a8632a5e3085432d92f109c62c2c23c84bd075e0fe420b8aeaa5e3135457552ef8b4a0dc2976cfcd25d73e340a841bb8376183a974c64925cf187431952e5857e4b8e073905aa5c31174074847b1f363f327f6c2951fd94b7e1ab8355014535866b09292a5bb09dc13a82ad04c94b6e022804902ed47ae031806123d54b66030806708394b5e031806709914b566a38f49082d4b4e08e8308a5134a04944525d80c60184047809724b91a6e1df853c8d171a6c3458118a5a314ac967c60504524772966c0b301094b2e29683bd0a794b2694c84c8827b02a409e52c78a8a14fc29683c8a58b17442e18306a5870c24183822506c54b0619981bd19714afe1a2889aa57b18142b45263878a498a95dc46508d23dfa95cc52f03f614fa0ebc1d704c9449e0499126a56f063c7bf52b5830205f40688cb0a56701240845295a52a2f22958c19302ed486623683aca1f300c487c4c4f8c0e48622f7c5ef189d4abe19b818102fa03d4955436186c203ca629c3d718a54ab61de8467091544c63019130a557018c01452a983264a2c0e452a78c5606028f5c08f012e47aa94cc0672531426630f9098a54b0d141945099a5024262951c4330a01482e2e2920aa543159c92785baa13311ac84c4ca98c6632a40be4197832e048a94fc04b0a793e460188f90a53b06647bf529b82fa0604031808d01a21984024808725330e74014440b881614b41ce8542822f032408b52978532099291dd087010d47f624584a70b8a174c2348f2d03aa199e1848305033a048a16ac66705a90a16048923a83230a140c8434fa3fa13220c8c325069d050e0a1817b0322038268ec5ed1a394a565bd833f16494a4e1a2836ea52313442398147251f101c264527f8c0a4a042ea526ba4d649fa558c34515614a3618480db81b61752945c09301220d8a944c60722614a1e29f85d10a5a14bc174928581ea00a2941c2c9059600a2931c337077a498a940c2cd2501165604980950b294a0616780289e73178479c4fc38bc23f0a931c0ff24f947a693191e8a4ff2ce41a68ad8a4fb422417482c9005149ee07f82eaa4f3181c23782cf0ba949de22f848ea4eb01fc8355273868a0d1c55b5271867e22fa937c2d10ba949b6595834d159549ae1a3834515853dee26b8f7aa4d3034c06a85d4a4cf0b3c1825265832a1402931c19502f5498626e841ca4bf0afc15e8abaa4bb07240bb501da03a1aea92dc0d102f9427e1a28ff0836b06d40518073213d313e2f18c4ea4b30ce403f9257840609d292ac24d0ad149469288f52a4a7106c928ccbd0802) (ReplayFast.packedGroup 6 0x1efa6c8c099011e0ae23a6c83d1c1e0184032856f0f7e3efc88982030496170c13a862b0c36026404b835d003e08ac3f1880d0ffa211419f874c86c336441b04e0f907a1efc030806520ad38262e391009c07132c2644e0189120f326fdc6051bf533961988ce49bf708a42b485d1060937de28a85289beb09c45134df19a8e3d2420d4def804e00941684deb89b20efc86a8d12998300942388009198137a61e2911e9bc709d46f0c0b7010507ee29781fb1a25377e19a81ff04dd376e1a2923f252537661a293212525375e05d8fd89bab220444f80ef10a5374e7ab84169ba315b42c04dcf8bae176c25a4291852215926e6c5e7206a464a185cd2d19ee32741858d0a9b7f073c6dec27d043506ee2f381ba9b7700fc39c48ef935e03ac4a6488b868e05ca42ec88b10ba03bc4774db98c0a0c326d9cedf1ce60bbc7804db1864233926d6c33f064e0db412a918c993f176c19c8c9e9b57126c2dd44c586b6048a1d4c3a9098a10326d4d2690051365e07189549b27192c198835319c9363e0858cc08f1700643c54d8d921a14ac2bd911310ed362e05d81c29b134a240144d8788823fb26c1c5fb2329360616082d68d930dac13f86c8938b18c4139403980724b32180d23b073a021a16fc9c505be0c026bec4db09152b561888c8a938b056c180484d82b605546c3474d9dfa153476a47458bba0b9431285d48e4b180c111932d00511b2e5e18b35069a2b52356c4410b1d1a6614d82648caf10c41f446418452094a31ed0b72101155618a82688827104c0ac81551b3d104e6c7815b1cfd0d861b08d7486530ca46b543999bde055c70043619c06055c6f843299bd2055c6fd43019b3a05546c642df82b239f2154ce071af2055c6fa428582b60564742427b805e43b4037425d865e0b7c1c941b1a4d2040a09fc33302f9045625d814a8003029c00040cb802e0452045c2c5065100260cd81488003068c328836909a614142ed90f1012202fc05980bd197e129c24084890002035c21b812305da0c541678023018e0e4c1348625065e0cc41a9830105fe1afc142928d0976132400482530a6e46242a38555027e06c404580cb1d1a09ec12e408b830a3a340c2808b04bb0aa436686cb208619c47fe8cdd1bd106c66d5821f036206146c6421f80ba016c6c441b1836236cc6e98dcf084a195a0d8c1b10cae16846d841b1884e10b46e6413f827e362c6dc8dbf1b5a016c0c2842d0516195a09fce99030a032e0ab81af027e1a6435540098a724cba000d0f1017e02cc2448cbf017a0da42828477000208ec12882470196002410f825d0362061c733859d1cc906c602c81b11c3e38247108e0f1c3a10940e7854d239106c60ad81b1035e399c7318e4d1cae1ab42a690430e55097673481b11c45087e12e8361009e09f41cc8413043e38e2209c15b03621cec72a421f9c7a109410f439984fa013c1cc827d009e104c0ad81b10e763942209ce35084e087a1b0c3610826384c0d88e5a88270a040288399885a087a1b0ce5d0362385a12ec3610b42061c0458e5304ba37821b0c187011639546f1825d82b61b22004c56704ba0e6413e83610012061c6c085a11b050e666d885a11b6500260048425085a374a1b0cdcd0b42373a004c0091ba216846ea40098a9a210c00490c507e236a212ecd7d1b7236ec6df8dbd1b5a061c21283f10a920a2c00441cd9ade35a43a28d6c836303240e64115804a0f2a065c4d321e202fc01f800101260254824824706360c5405985db196a138c31e800d0196494c1e540cba242163a006c027004a0972000c1a30ca2134c87880bf007e02cc24492c1090212b425380bd0122024c28285db08ee0e4c1348625065e104c000800d0c860e641b382cf01c100361b48d7f030e27147ba81b1022a1ab434280cb001a35bc6bb85a11af500360aa800c8197364c6c585a11b2d0036434885101e600cc8c1400188ee00fc87880bf016602f432881a309a632fc25384810912104c1c9832f0c4a09a4960809101260da4282800105da0d9c3208643001a032c89b81cd830e04ac0ad802d06c206c2065ce611cea1684738400d80b2068c13485db018e003442681df0195000602c8477007e43c405f80b3017a19440d184d3197e129c240848908260e4c198832f0c4a09a496084ad0bb60734063800d0732213400086c301971d3439280cb1c91213604785db221e00a426482850c820d4c12ec2d1073d000605e80bf0bb6097432081df00021d3606480cd1bd637cc2d08df684bb025404880930bb60a141b384c904420b348e391e70b02000412e80cd1bd637dc2cf8df48003003400080590e4a056c0658e451c8e099c72143998122024c047803f0c860a141b384c9073a4a6494091c71099073623b803f21e202fc05980bd0ca2068c26984a70902122420983930c4a09a40488093011e176c3a6839d039a190c1b3928101c246e442641cd89a643c405f80b3017a068c32884a70902122423b803f197e104c3a6805907260cc413480950122024c0478e5f0d7e1b0c0e683991cc239247378e751ce239640c2842523fd1c966f08ddf1bb6375c6f18dd9084a3e0c0c28724873301640c383991c3238ac7148e2f1c223e0c21287258a9e1c9272fc39d08ee32f427183672502038494c822126764ce40ad802d1cc2397c1338e588e9b)))) (q (q (q (ReplayFast.packedGroup 6 0x2a2c22f85e50c9218746b5860f0e96196c25f8aa114ee17647a18a530272252a156d1f10eba0cf4529834514ca194494481bd0cca0ccc0de84d7254e278c53b861f055a01fc929813b02f94ce62958d129ad74a546b55325834a4a4a97fc22922d14bce2b992c8a59b1614964d1d9154d4a2694492a7954217644f192a71ec14afe46989e2a577176479e52b183321a3a953c4d514ed4a564698aa09fb703a47ed4f7383ee3dca944c94b0c3e05345298139152549c603b9250a30b0cc41589184a4d715e486141498ba60b340a492c8a4af03bc0ae523f8b0a31fa914c4cf080a0eec20e51ff886a11528f6c6b90ce201ba8f3cb9b01de2642262c601060a131418445338a6609928e9c69904e1472624490669c03012470051bf8a5646fa060c0c1039146e66f78c98a15b187c85651a7834e3e4e0898f92821301242448f790211322e2bf90c2853b0a7411543138626322a674c139034a0cfc7e68ce901151ace01883b10d6601b28cac6f7252546360b987610ece1b4c37186f702a24a4c3ad92a4a3170d1482f5187a57605da896c49f01ad447e01391dca2030adc1c941ad830e06b284bc643212d43f624f8436a1db039c0758980a1ab35ec29a8f890032040a862c64b071a0e2c7e9cd870c893f267e487610dc6196c7e950a1866e3dea833c04922b60f3282bcc9907c5412600c80230209411e14e8c60990f024c64350438046009c9028d09079940fe07d80f5092140d62be8d829c9b393480ad01501d203bc449501591ee039c5404b89867e0d345c44fef82fa01040bd41c7811e025c0e3410b8216402a7f6ccfb041a150a7d1c335041a49f20a5c0d10295020e05a804101053e4e073812d24523e7a7c1cc9907cd2b369398acc964b49ac5924c778a1244b425e4bdd98ee2f727bac5b90b823d827b9ccfb0a8106ee19f81a503753d268c98fa322ad3a6619a928305d139fe1e090ea9cef18a420f4e69865e4c8c02393249ccf06948504e65867205ea2b1c53107be158a6f6cded1cc90c967808eeb064a3a72732c5e118c9398e19a81ff15a937b66f68c56861f0cbc1639323061e419c1c54e5f883e106c1ce840c9bdb17942738c3c9af7009400d81029af303a407589449aef35d44d280e714f535d607480eb128535ce0c78d8a9ae3066c7bf4d6d9ebe1402687c6510666343a6b5c571154d35a606285289acf03bc7e5847e9acb17749794d638c3a41441b14ced866e33b2105c20b02020ba2698c0291e5a0ee46be4b75882e107458fc0b9010125b62e885c30609234e101912091570a847f7474f8822474a366c8ab11a60d1c1a688ac8ccb0ccc1c744538c524a9a207c19925610ffe2078d310036461a1ecc32f26490e262298f6108a90a6e14a874e839b141425b41839cbe060c6b18d7a83072c7c6bc874d07b235dc05f8183071210c405183ff054a19946b3829b054235cc1b58b7503990e261ec8d77017e2c7c6bc874d0cca359c0c18d7512da358c6bd843501460a7c14d82a11ad635b46b98ffd20861b341c44d63963e167c6bc496d817e2c7c6bc874d030615342a48d6b1af60a7c82343d9963e0f62229c45309aa11523fbc439098e10321ecc5a91af10bbe1778218833b12ec2064007800e0f620c1c1831aea027c048805500361fda0c1c1830339086e1f6896c8307086c6bb84251ae235ac0278183032a359c05781a1033635cc6b2828905de016c80a90431ae235ac0488fd91ac5086e72f80911ae235ac13e8b1f1af201547ec801b005635a40e78ded043607b60f686b89bdb151c2a68f491ae9358e87e8d6887ff02b43328d66833b067c6b14129833a04a21cbc423072e0ffa6b8c23b1ae1036e06c80da9adf062413f867a8e570e7c7b946658a3202ec2948d771ade1992383c19f0245199658f8d7887bb0f742a787070cca1caa6b7cded0b5235ba72fcd6f1bdb092c6b843a988720ea25bac2471ae12c7e1288d7087bb153c1ca842d07b91afe19c86be80e70ce4039818085bf0b7c6f646cb8d962dd419f8b1e9cbb2c645de833f16e139267248ad3069a2cca724c347068a2af255fc6cb068e0d1455f44a1894212642ea48d3915649c446948ab9c9222aa72dd26b2529395e568834d166139565cc898f01de299a729ce4711f927769408d2490db21b44ee892f01d624a24eec0e701d22772436c873109e03bc4364a7581d629d2728c69d000e003c1ec4e4d90ca26ac07589489c934afc44e4e47a266469c4a74abb868a0d1c55d427989fe09e4051445b817e4bf211cc45b04712ac61a38ab097472bec5ac833f17352d765ae8b03067e2e8a722c1ab1ac1390e00c8027079938f60d48fcc9c73118c8df481181fe38e23a6c83d0f7e1d342b78e3d0ae24bfc4084e3d8aee1d3271cc33709b647b271ac2072241388e22e80e908f5388603080651f25387626c83bf25b1385e26b92e88c7b18f466a4e1380ce018420d42798c3e026c04b806700c609e2707c6290c5647aa3a6c09b00421fdc3a64df980c2019431582749ac30afc6b04de78132025c1ae4d99a07e379a422cd991cee05646fc48138136025c3b784ad095213ea3a6ce0f0e9a15bc40990c31091204e41e874d1c2615bc70b88450ae6204a70bc099011e01840328d830c56495c15c4d9b82b2366a709c74d107a15bc8c5474d907a15bc3a6852b2226) (ReplayFast.packedGroup 6 0x226e08381c5180e3414191861911362b1445f886b20173e7c72286d69137301c805889b116e46ac42a500b9b1e381c72286f525dd391634a812e9b1f06ac0d289729a0b07141af8dfd1c4a21ac36681ab15750bc61af84ab06460bc451c8ab5158633f6603914885e30bc452b893d14aa33f444142f1820e0af46038ddd1c4a0bc41a3905b16f5301e603896f01d62152603c0ef01ce22ca4bfc33f058a463466a410b8952042a0efcb6d1772328463e410b89de25fc603810b03bd304668282970605042e4bf846b0216301c73f86310672127c198860719824b5c9408c11251608ec1864c1192fe11ac73f80548217129c19880e302160cd47224c07866a0cc419184ef12fe11ac19c8c071b1e43ac815825b21b9301e198897f0672129c0e2849f021611dc235835f180e43ac2088c111c9237067128eb9025639aa608c35f0d9a389475c8e6b1b82032486b4c0792fe0ce40858cc11c0247c252dce7f0051077e312862f0c620cd419c8cc109da077c303846b25ae0cc424f8a5b044a13bc27892c30146014c9404a5b8c0e11ac18482cf22da443c01d8e7e83bf181c23582cd03be422a4bfcc0b0217042c1df8631067212a427783bd08d618bc31284a709e212744bf85d51966101c805497f877e14ac475833106720cd46098c110c221d4c386897f180e21ac284497f8c221d2479a863b16920d1452d92e512fd0a260e791ed0511042e318833908d6122c905810aa43b0ce419a862f0c4a37a40d8520b86720cd46bd91f1080d47f644a8c7084f30aac1598278a3e318c422d902b083d271e44a8bb1138e0694488485990b225f40d5899683c307a40f051d782aa4a4a7ebc3af1acd39761a28fd69c8b2db45dc823918d631f472289189c93392472e51c7868a4c1a8dac5c70b7e17342e9900e8253036409451958ba2171c2e685d31fea0a5c34c8564a0b7416c52b516d801213228a7c34d20bd452e2f385e116050bbe1e28c0a85130a241774e398bd618da6d8c5db1c7133062028cc099230cc46d842f9832a0be2554c81119212a6e2e78aa8831b027454d413d831a04f2537c5bd14dd449606291fe9eeb13547ba421b884a086a2b1c6030ac5082e19a820aa1e7136491b4d93862a364a874c603265917be30585ee810705bc041421f80b2087a646c57f1919413e30e85c10b92162c2b4843f0c3e3dc482780869fbb134c8fe4f838c3a475a790c337250d3516167928c95570cc496e428b8bee449210ec28b04392aa6238920a954f189494d4a9b86aa48722f7c5e10bdd2a4e16691c6874b0e6c1d2848a951716ec879841a950702d48744a77808a0e7420883ca94df170c2e885c91f05299607e80f70921294e1258eb8912b22540d381ab131922568b688ce8e674a4c3938fb4855b06a486f4239855a2aa48f88895055a2aa411c8a9b0e6629940d586130ea61c3495342ad855a2a844f18a6f0c8e08e454d844911a62a9c2c585730c8e2aac2c2857f222a096c79342ad855a29da4a5c33f0be516b666f9170855b0ab444a8a6f04722a6c2248a530bae1ccc53281ab13c63d0c30e8aab0a16465439e42ad9542278c4a5823915361ccc53281a914de11242878735042a22546a28a8b09522a0c0748e2308f62a4c2d684ef0559351611c848d09620efc88a4a459e6e16648da47338e662a2c5228aab0bd63c82522ca77148a2aa42eb8fdd09ba133c26c894b15262a0c529873315164bdc396871b259929163998a8b0bca2912679c31521891cce11c8a9b1a8a2aa48f887330c3a2aac2f0914a8e6735145548a770e66252c8a784ef1526278c11c8a9b0c960ccc03f8c9f19e62a0a8a7cd45229e2aa2964c333056e06e41c94d45a5e6193c2eb8733129629dc26e8333091a29bc2548a831a8a0ebc5508633227a18745538aab0bd20ab26a2c2391536112432785d709ba0ccc6a2870907ed351610a84791a8a2a4a399ca7704722a6c399873526391cce9648a830e662aac10a8aa10bb2278c7b184cf15264b367118894a5931ccc55585db14ee13647eecf6313c51cce3998aa91fba4cea399d2cd26761ccc79a8fdd155218dc2f492c8a5e74bcc5374fdd8e6e0ddc2f08fdca67708e454d931d912a069c953c50f089229ba68fc1131a3d4a262fb8da1045e42aa8a7caab0bc23c8289fc529086602442804fdda29e29ba790ca6f055a08e454d8f210dbe2aa2790ca6f04722a6c224848d09f22aac2588465099a3f742808441087a10cc7904fdd94de08e454d8449091a13e45558091033619f429484c91b563c867908aa7227e2a826b6c1951ad9347e1a682c5263918f60d4863c855b2a2c55082ad1552291611c914b15350ab655582ad154e42f43b2870d04722a6c7ee8a6e855b17e424d852b0af242ac83d913a84730ab411c8894855b0ab42558aa884730ab455492890632291411c894b1516347c2568a82a5134a241568aa90c9a4a9c30d5289855a2aa42fc933d151508e61568aa9047212ac545423984722aac30e928884730ab4554864d267640d48ec84ad148a2994541823911294cee31a848d14de0ab499d8aa8a67b123453782ad155217d42fb8aab2677162c5538f4b0b0a15cc1eb8f23254f15fc55045f3858a17ca944c4d7055a2aa432685d70c660ce44f15253844a08a42c74d6b89aa4ba2156c9e3055a2aac2718a9309ce)) (q (ReplayFast.packedGroup 6 0x1d44371865b0dfe4c1c19e869f0b0612fc2d8846104c2154a360c34906724464071863101ce269c231848b13860efc4cf44578c62118c245862f078a4ab4940917b01c233ea141c34906720cd419881d308ae0a0c4b980e7116d0a0e19c863106620cd40e980e30506115c231848b116215dc36048b192d6039c45746c18c261d4c38686c111720efc45846c18356039c287844912d5115e19a83390692294449e8a4b03520f46224857708ad0a0e19a833907a1045e19883350672045c0e98349050625cc42a8f2f05eb06ac36042f38e1a1422141c331066a0ce408b81d306920bcc1418a5085e70cc419a8339022e074c1a480e7116e0a0e797875304b31c347d941d392d2292407388ac822f0cc419c8117058a179c19a88cf04724b8c4c64117858a179c246833f1e5e3ebc17a874b0e92045c37186d50d120c9c17990290506074c12c494f80c209c2393c36f0e4e1aea463ccb704e122fe7238e531362039c543489983d2368244bc5d10b9e1ce608e80e08de704e40778aae8dc3080c60544bd81324a0425e44f1809614ec39c438384f20e0a215c1f3040200a213cc2790856264225ec607201a2772215c34d12a5108e6bb88f101de22321bbca5f110a4b8452e434b8846095a1a4c10b06720cd425584a70dc213c41a4834b06ee270431e89af11a225e21bbce5d19fa25ba1a5c94d1cba24f21a4c4f10dc212ac19a84a70216123419c8349069622344418897068a04e47e4434b834a0d2c1bb8a55118e293a1bbc1a525c21ccc54a434b950a1ccc5264349913206940738d6106ee450c1a4834b0de62d5c3f58b4f0bc218448f28ccf0e961d243a985b505861a8c32d8f350d2a058c09680a92082432421584bc8de7039c0d28d6122922d943c7871f0d2e04ba1bbc0e7034a1bcc1bb836f16ca1bc410a878e9133226431e80ef180e0bc409c88f09133226447d931b116522668a4890b117a1e3c15f81390e2e40f495244f18dc2129c255810b06720cd445f889909e203bc8a484e7124e2dec9808c6689e3139c27888fd16b230940a881a526611bce0d280e706ee2d5c9768c2286ef0dbc37886f30da60ddc67c48999132139c54348999132139c52b489989ce2a5c9808898917f0ce419a88bf09ce253a45fc33509560ce4253810b117e26b2477c5770c2522fe28288bf1382217c4b88ded1aea414a45fc8bf19fa25e245fc8d1117e18f2468cfcb0f1d22fe8a484e722651b8625384ab02160ce419a83310dc222fc4c0898f127e46b442b48bf894e234445f919109ce2e6a468c4e714d122fe25584e717911b86198833506721b8445f8a5f14ba299c44288c781d2352245fc6e1117e2eac5cc8b3911a204e422e88ef1c4522fe37085e1117e231c46188ad12bb04e422e80ef08f623be90b8716917f039c829914916551b864c28981131e24fc370885690d705440d293188c7b18f447780e901ce2a1231ec8fb10d203bc44b44f181ce394a276c0e702e50f3e070849081170cfc0454279868a0cfc4b34173834a3582085c4f109da137c0b984ef0c0e042c235863125ae0cc424f83cf09720c6496182790c790f3e1e78c0a8dcb182c25c463d86620ce46609281182201f41008270879f137c08584b90c620ce4085846b079e00942968cc122da15fc69743cf8c62127c278817309de181c23592d706620f3c940831925850f3e3188339093e13c40b984ef0c0e11ac1988017041e45b41e785d12586101c30c83c30a890bc637291c682e713bc0858339066a0cc417881730c7a21ac19f834512ce2e8c0779149164a359c1d791151c9121ae26f88bf06620ce443588bf0c7a05cc19883350672042c17884bb091a25740d481ab12fe214a4aec4bb091a25fc4ae81a5114522fe19883350672042c178863d057e05cc25d848d06de1bc437a86d30e1a0b5c26f8509117e03bc4e5897f12b922fe615897f15e518f60b98331066a0ce408582f106be18f4523893b068a28e452181a9127628fc0838881038a22fa51cc93b147e12ac08383231472220231ec17306620cd419c810b05e20cfc31e8faf1aba253c0d288988c7b05cc19883350672042c178835f0c7a2a1c4a78aad0956041c72381c521fe2a7231ec17306620cd419c810b05e20cfc1af81070c7a12ac44b894d15962a1231ec3350672042c083817306620bc419f835f038a18f44478a7d128a06946bc8dfe8c7b0cd419c810b02e60cc4178835f147618f40b94a3b8bda0cfc42881ab2526376c52986f51d6a1c342d0850e82e70cc419a833902160bc41af817314d228ec49f8a5d069a2b4453384ab020e22140e28a6101d2069c6ff4ad1866a0cc40b98a3b14d20ce40858d5d05e12b2e1918a3981d238920b9c331066a0ce408582f114720cc419a833902160bc415f817315b2254c565889d095603bc5688d05834e2cee8598508955f4bac92b4173866a0ce4085833105e212ec26f8172919303bc42b4173891a0ce41988173178d1d6e2bf911282e70afc1a68fa90ec21b8c8268fa90eca1c343b086d302e60b5c876875b0a12232251cca3912a646445654a398bce1844829874923ce3cd481b42f1893e0bc459d8aaf0bda2cac524896901de0af445692e31f3e2ce436b84ab1662226e0d38e4485e30d7c178889b14ae24f45288a4d14720d1c0d48107038a220c45fc0e91bfd) (ReplayFast.packedGroup 6 0x2b72156c335067212a4083826101de074c03481a906620d240e28dfd0c320ab470341d382160d2419c8335095201a4130833103a626e460e8b5f08c231520e9c4a903a625cc5a880ef038a041c45b81a51bfa0c6492f845705ad074e0e989a7223223420e9c13912ba074c07388f283a721ac479406984c2045c1a4810b06720cc431881d316622e944c38bb3027212a45ca92f501de117436886d71f2a1a9c3858cd319d611f41fc8069075e10745c541d382160cc40e98ba703a6042c1988339022e2eac2548b93165e261413084619fae44520e9c331022e2f140e9833109522e5a0e9c331066a0ce413081d3225e23420e9c1d30f1e1c7c34b84610e3e1b6489781510f9625a2230d20911921e3a22bd0230f1d0dde09c858686df18c472f4259866a08e408b833902160dbc23083350662096459c8bab02720ddc72a86a917310dde198811706de09643018bbb171e16bc69342598692045c1b7837704b22da422b8ac31f3e1e5445e445786de045c12c8457117a118c312834916d20ddc3ca82d705763d645b747958da6142a12cc3770692045c085836f08c209643ca4859a5d638f23cac86118b1115e1bb8349022e042c1b7846116ee054436886d71f2a1a9c22b813904b2316222bd0d918b230a425f4377822e0dbc23080ef186a1184073810b022e0dbc071890b117a04e43c38349122606a419c8dd90b0e249c454865f1236127c22b436f8f2a0ddc230836f06920cc442c888101de039c4344881910212a44688b94910323440a886d70d4e3f340d388698952230a42cc36f08c21e5409c83770692216443092eb21b121860a886d70d4e3f340d28d8c90b311841bb834901de039c25488f309520ddc23080e701de0dbc3ca81390692042c19c83310352235c15688588f2b0ddc230836f06920ce419a83310f2a218407780e7095222ca430c8690afa12a40838b51038a22dc3c781a50e3e21847034869835215f42548107038a381c15688af167a388c38f88618dee4bba156c44905591e560e98b33032e44f425481e9075e432c595437788c20dbc1a4833506620ddc5288a4914961e5439a82151106388c2548a4c8f2b06a4444437788c20d24085833506621e5453084a9110a069c1bb4795866a0d24230836f0c561e5242cc65f038a39f430c8e848f2b40d42548795111e4c0453e4795827206a42c3888125c228fa2c3c33f0b0e022a1b7c62b08c20d240858339066a40d446984a908461e5442c8a4f151a290444681a9067e0dbc72286f490b321645af88b5157206a4805485982a21b4c3788c55120a2c1c42bc33f1f4d214615f88f1183a2bc419f922a8f2b0cc43ca4461822e0d240858339066a0cc4315846112e227044c289b912860afc81a895b10be12a419f8d772455118619c811710b218ac81a8331066a0ce41a4811710ae2184230893d1276214419f81ab12820dbc37a870d11111186198833506720d2408b886110ae11844bc896510d20cfc0d58fa70dea1c344ce88898892143a230c33911a612a4230888912a248844b74889857e40bc4d4486192e625144e488610952269c07588d090b3234c4e8485792d224fc4c782bf127e215c81784a913011e564698ba68aeb0e6c13dc4f507c9045e130811704f6054436c875511de098413d811706920ce419887950aea09640a886d70e1a2164284425984b205422bac10b06620ce43ca827b022e25f45c0857511811e561a48bda84f70d245b38339022e0cc413d89690f2a2cd42f186110ea61a543e5c8ad034e04ba3cac33104f6234c59945af8a56487213dc3390692098408b827b0b5e363c42a45af8b5e2cea3bfc2f30dad16be2d791c284f7098408b81a904f60dc466786f10b5e42d213dc27b04b20b6213dc1a904f618442d7877585ae096612c86d684f71d2c35186d302c6360413d473d95622d1a360cff504e11aa63c78f971f551a7e354873d1f650ab62d282ac8aeb069c7e686a90e7a3f522a9c65f1bc9098619a8238822f15d419a83390692098408b85530662297444481ab20d215c454088d314fd15d619a83390692098408b855306621a7c4428851035241a419c83350ae215d4449469f84c20cd419c8349022e154c19880e9127e06ac834869f0ae2252234fc339066a15d646988908aa729f46bc888e822f0cd4130810b067218c40718625022e154c5504285850a36940aa8d948aa7118c24592ad1a4e0f1451e87cb0d3d098608b80e302160ce419886310c4a09842a9857508c6122c95683c50d821a7c4a980e711391b063ca80e70ee91a7e9408ff319f6225c32fc19b0d1d15d619882610aea0ce42d8d0ed118515d6198833904c203bc87688568aa7098419c83311196039c4c4450b8e6a3ec2230c33910cd0d2e295854285eb0afc35286a11f163e5481e905d097e0cb423081d10cbd0bc60d486f10dea1a8c32d870d19c2130428580ab06950a0e990836e84c30ce4130828305e2154c17a86130aee26622a9c2f101d6098414185530356178c8e145538672038c2a98d2711a626822a9c33911a626aa178c33910ce0a0e073891901c6098407780e7050606a419a92f111a6038c80a8d2711d10a0e46e88d71a4e2352130c283057e045c1a4810b067218ac36088a30efe1e0448188db10c204e407680e505e224546c6890f0bc615d47e791450e96))) (q (q (ReplayFast.packedGroup 6 0x26060218047030125fe29590ab0736477217fc601061a089444642fb85f60bfc43049678622081c68b8489040e259a1b6c9490aee15c41b691d10ade25fc4c0496f92de47424c0d1d10aee15c44b78be292ff0efc1de92d1179525be2b790d0929315dc2b891d112de2f8a1b6c36d0ae215dc5f1436da3a215bc3028229215614ac1b68949259d25f626b86511f09247e4a4897286db47444b7891f0aee15c48e88be514da4ca45c1836d168125ee1038ad4923f247c2b891d112de46b4619491fa3a225bc2b8891e92df17642b7852b0452477c874904f24f225ba4b9c20903ee00a24b7c74d0ade44848e08209005125ae65892b30a8125a606a92b292cf15bc2a2479b8a5a14bc07c437b8a561e6a1b9c37306f5254e65a91fe92a303dc6be44ff834213fa487c98b034a06a44874949873614f24a2c4810ba924f68c78272924f1d342b785450a7e0f1467d4915877614f2489c54507763422485cf8924d123ee7c4927891df132c31940859fde021409f412382460c2246ecf2d0ba9236e048921e91b3176c30f84650ba9234601d848a8acf0d64051456580d209d2091c2c705f6048c06782e481f3040407c443d8ace159421e93049193110488140f981f200a2460c1bf062a0adc13445a5954a24749728b7086db0d141b642c3828e0b0a1b6cfb50eaa1bdc79c859f06d9168e2d185a521bd22f67318a269173033c18448b79a8a199a2cbc5a30b2e478245ac46d218122ce0df9100826b204409a48b1867222be03f84dd02f922b60d18e64915340ac891489d8562226e32881bd0cc9225e18d82f2912713546b2488f879a0e747a9473d8e7a2b1c39e8b89164d1cf639e833f15622b8a394c7290985223635686449113118c860488781b60c0a442c2ab0566028a441c09300a9070604a809f0381220627a80a2836b0d540da486ba3263e7c0f486db81c621a21c1c359070517ce19f81ab0db617ca434cd5b233217c23bac3390ee9094e42f825290c3094c01f885f817a015242cc19923e52156422919e90a7412417444a3856e128a428c1a51f25211607780e9110d1fe603e82748d7b069407386bc8f07191c3c147cb86661874981477f8c021dfa3cac5e31ef91e161328699053219123c1c61d0e051dfe1a98cf28eeb01fc13a4475804611d23a1c33107251d067d6850e8e6f03ec942471f80464ada38bc0cf0245036e06d812287630e541d846f58ca20ccc81346938d260ba2361c0ff19da174c6be46a9899a34a234ece1709711a4e2e9848a8d1307fc676466b857a466a2f8c3391a8516be07f83371afa174c17245878092483a2bac2992369075629781d50a7d154e26e841e88e311c46cc447d88fa05640ab8e0488fb060c0aa8da288f3325465b4471908a056c0aa8d84827b055c09e40b188e2371c0588db688e302a40558ef088c337240ad8ec0801701a413b40079ca2002c00344578bca452a1fdcf2d09150f3e6278d8886830d0427d43498c3e0d221c1c64925f10d262ea847308e200a21a1c5cf079d0d0628186490c890bd62bf8d8285e70cd483942f18d8604cc18242c388e60382160c06522150ab6048809f08a909e61c1827912f50a0e2ed8b0884c300ec6d442599e2e19ac76f4217818a11520e9d23f190504d62e9846708d248d467641178e863fc2085c19b08723e84012908681e301fc8b740ed86722762072c35925f101a608b80f1067227641a48117021603c4034826101ca2da407680e7122503b662c81510dae1a9c7e681a512250396072811701e2042c63140e581da01a40d4811701e204e407282150e6a22245a240e581ca098408cc0ef0f1d03b613080e501de01a40d48117021603c492b86a51f161c6c3c792f516c903960348117021603c413080e518462d5c22b811701e223ea072c11908c601a40d48349022e0ce408580f104c2096424683310c62071432f813512161e0c490878511c204e442c80e301da039424582831bb20d0c1a089270aea127c74082f505e239041ea815f06e202a434e413581ce1e540a84119821603c408b8b6500d2098424688bd03a616d415e82c10586039c08c889b0de9046607381a90efe0b643fc87fb1f4e0dc413f8fb30e6a1cdc351869302ba058c0968135015200bc08c90410d1231dc1fd865883a7039c3ba40f180d209841a4810b06720cd419884a903a60ab407881a9038a041c10b80e71bfa0c641798457156a1e547cf445781ce2162179d209042a142a10bc62b0352085c17980ef08ae22bc09c855288af11740d4847b042a1cd444442f3913e360c2bf88f4842f06a415e821706ee22ca10bc45d01de40b2078c2ad03a60d2419c862b066a0964254806904c20cc40e2810708ae0bcc42d885510ca17c446880f108c21c5c38f86d5207a1b6490a83272326085c3a0446188f20ebc88a886285e70af40d5902f12de0cfc7d382f30de9115e22b89571b0615fc4d4445788c240bc15f845688c3214c6c1857f10c5115e4a88855180e0c640d58dfc855b01a40e9810b06920ce419a84a904c20cc41568971057e26940e2810710be06ac075922b1bfa0cfc18c895a855b074c19a8339095201a4130834902160cc40d482ad169e0714083842310a20c646fe42ad84c203bc0e9806903520cd419c84a90692042c19881c5020e0ab459f88d9057e48ac6fe833f0632) (ReplayFast.packedGroup 6 0x115c4a285710c1a1d5437b874b0da6182c2c483230472464c7cf81e901c621a46078bf707ae036408988ea81b3136c3a487210e961b4c24984591f7249247378125024e03640a14589902203fc34481ff05e607f44e48c0a837706ec2c48457128a15c4306874b0da6214c11c46939a26387434945898376162410387bf141a344c349c79b1bd516ce1eb84948b1306ec513455191ce2fd47c38bfc8377182c25b86930376080c22b89450ae218343a886ff04721a6c56f89631636229c2c48b0107ae4b8c59185b30aa11a6e7ae80e31bd623ac46e89a28d2706ec3058693096d082e19a90890d36150c2e8820a8d27080c2698693077a0f1424489488d270cd4844869b02021a4a0ddcb150ae2273c48c8bb903762db207cc5d301f1144e00f889883fb144c40881fc890b12144b44a538c9e324217cc0c305f128f60129290922b188c55342fd8a5a2452094c2fd0251119e23390f2936f189413a4149859e05224c4c5792511252683c8fa291bb179c98448998032410a056c0ad1add1a6e83c8fec88af115c58a857b11a61a6a22bc1df047215c430987550dee115c44c8f5d2306302c51380e303d221a45dc48998af622648c1445788ae2662431c86322ea436c5d848639312218c0d589c288af115c513857b0d35214e8e6893688af182c25b88d311ba15c40ef861310a6115c3a486d50e961b8c2c484e3129222ec4678867121204e498a494981ce26dc4c6894b12ed23760ef929490a715c48b98238909b039c48c47f99e123c3c1f68f128d3301244ea42cba66604941658d148a272044931451196da273c5dc8b1522ca31aa1c8c077218d0ba600d807d009245ba16dc1a52101077e52e81df046b0c6c44b82b1007625220efc7f914ba07fc19a88d30bba182c4268e2105b6100411a824d0be20e4413b885304ca1a6403e80a10532077c33482e9020a00941e6923b0972144c26f85111ba519a630185d114aa4a0a0efce63066a17740ef8d6b147a2462200c1ff066a0bcc6a782c90c72275403e827584ee100413a46398eea17c4200c2ab04c9077e2b88e6303bd0b6e52e884d1c421fe430581ff066a422431c84630cd2187453490d30202124444482db01f20f7c1d6840112920acc15584f7246119a6731833506be19a46a785cd0506129c329466988c6180c26c833503fe422471085dd046a09344e483910416294c24888890cd2237231cc84d14ba182c19a85dd0c7235ac25b4a3d988e2ee45b68b150be631aa31cca5d1cc6234c22bc57103bf115c30787490eaa3cd437b81df0b36392431c8c7c9393174c16d8a3c9293353c815805520ea024c8da48dd8baa25242b644b39ad612ca3fcc8dd14ba07fc19a85dd109a38844e482f31a9e46543fc8775003627524e4c3350bba182c4e48d6b097127264cc833503fe08d446990e9139238843fc82e914da214c533826501264bf2536ce2103fe17c4398903f055641849504a6783fe092c1c847f9866a17748ca87f92505272619a85dd079a01f40248275232a0ba246eca5d139229740ff85dd109a23741798d4f0202465412982370721237671084d9066a07fc84485dd046a299c30e85fd14d21a4c08082db0922222488f88dc94d30cd484485dd07720f049418f83090a3a62533c2351c42136419a81ff1cc6182c84485dd06be29a4349810105b61244536846314ce4302536c4d9096e29b495080870a26105a11ac1ff052e08d41c84a6d996a0152534ce2103fe0ee41e084891d31299e827924e94c340ac13b48dd8bfa187446e484d909a297671a8a2688d3174c2348467246a0b9a46ec49111b9295e19b927a94ab0f7c2b64a538c3e404c23590c094a324745de8e6713a5292e1638605062208a418485dd023a48cc91a4a498ae20d1c49b8e6710f5291e102804905d5290e2e98a3da1e603e2265c4cb09aa2ffa07cc2c901f239fc9414a3b880247d251ccc8509ea4b7a113c22719451b0e1588a0c842318ac13741fd81fe1b0c6be821103f926064c0826b84d63cc2502c61d1397192c4e049c986360cbc2ee81ff0562353c8ca826e93830a0c605432d8c22333c3a582a50d46467413b42c5858a0cb24d8c8d3141926be0d3850e909b234c60546cb957e1b2a194c329109a366c73c49458bc625124a8c5cf12a233ea4d3cb91067e2d2a39bc9a7040a07d439b49a7866e325c17580fb25051cde19b873725060b92429c2c910a51c8e790853f0ba21c8a4a2c5e50bce2bfa2b8c5770ae225145f1493d927a09ba4c8c0b504e507f60fe8f2c8d3714ac34d8a0c92df0ef416480f892cf21a46054949a096021a444c5db111125168e888d30aee281a493c67d06cd0f2600683c886f7179c1bd468f8126089c923437b857a418a1b6c231048e0c2217dc9a706da18748e8856f06f6234c10191130a8a249c2e785d112921924275899109c6327c34782fb091203821bdc36d06f625244b383531289259e1b689490c9225bc1bd86010ade22343228093044a0a549238315128b47444d3896706da134c0fb874d04123cb4300861d0bb215bc96592e912e64a0419d80f7128a122a1bdd1d106f615c42bb8a049293252498849458bb214e44a249ab867233ba4d3c9491333182c25a49918c9218044468883007e15124c3c4e9014525be1b691d10ade1804114894912fe25ba4c2d2690209)) (q (ReplayFast.packedGroup 6 0x15b630f88ee87b3396c0e98f0284bb0974047821c86cf10041068c0a84bb0d9c0ff825c86cf0d9c49284b886cf152c17582e3144e0cbe2e8896f0a850c6e334823f0ac50986049822a84bb087481590c6846b027404882b8844f243c46640fb8e4a089c2b140f981f603e210ecfd900aa00ec17540fb8b9a1884197831b1ede0b94121903104b903e618d80f9091a0cbc2ee80fb05da4c8c1ec8e69058e181c121823120620e4c13489450612192c02a824908b604744bd81f5011e0254922872b14961d7c64c90a717ba08d410e8f230b423be210ec21d07da2f7a10ecee51e36087478e42359e4e3b9c792821d1e3d03ee11a90770e6e006c19780fb00aa024c04882b7072609a43258366846b08d42ee90771fbe081c66685c70ba20b24130803b130a0ef42a14235846a289a2b4c2b114c10c06311861f010e0c0448544a18b16215c78b44118c0612442b6431d8822457c139426b894215a20ccd131116a00a2091c025079903ee6eb894081f3048c44080fb065e0c7407c84b112921bd4122907d0b82428207cc81101f216ba07dc12311020c7444b80fb0dea135c0de832f05d6260496040fb824603ec4408897063a343c37a84d7037a193c19785dd129209ac0be81991951252618e8c970b9a428244bc1231102193c18e832f0962136c07f82e50b9a346a440c123065e177418d84b7037a135c37a8d0f096a03fc79f817b203e25f2218c4510b7610c420e807508a9048e18d8123065e225c15b80bb1102251425b454d889223922a5c207144d15262a4854b0a9a3c422a4ced90a923b824a2c32f063a193c1c94941a0620baa493c0490799048e09184b4924b3234513490b883e1022459c9d505d511fe23f8a128abf157c82b48a78126229a456c58d055a3f9c22a48a7813a070a44cc2a1124d225e7ec805502020baa440c651116503e624483b901f121ae0e791ed1b7921a62e883ac8d3315e483f458d814240e2210c2e305ca011c7a7430f80923804012810485973d7c8a3412390d212a416590c30bf60b1c991864f063a0cbc18783510466048a165c31d0c9e21a425482cb065e323458a89c112321084623420d8b1a083434c82ea90d30c746468a27065e225c0ff803b13a9215e5f08be890a717dc18f91da908b187c2688cee8eeb33ec9408ff2817338741df8950808737ac70e83bf09b24ab48b7804307f607ec0408095017210347c0445788ca115c1ce84c88d3b17c43ba828f201d1a6e8e391d702a116c68ab859b248514466f583bf03f6083c1fd41f983f23a62265c3bf0d5103e607c82e488af1194947437b834e27f21b8c52b1b610cb64488dfc83bf44bc2d841bb81fa03dc67d40d999ae4a6493a408b8ae203640458ad7114e184c3aa86f703be258c0d2837113e20a9403481bb0417080c53041df811615c430987491e6a182c10581df16362c5456b869d1646427c560420b811627c406c808b114e2c5456b82390ae2184c3aa86f70406082c58784a7235a2be2105c1ab06e20a9422b41bb962a022e06c837b011606ec19684e704150cb65248a348417271c8b189fa8377022c1bd85710bce18343aa86f70e923cd43a586e301b201a40dd85dd03be07fc105832d1b5a25dc42b8b55117644ac26592e8865b179c4e3916312ee2d5419688ba8417036425380d9037607fc034808b06f6179c4e385110d26082c83c83bd078a268c34d8e988a23022c28841bb81b201a4045837b0ae2179c30687550dee1d2c369823923263e7c0f486ef094e271c1b882a514c1022e1bd85710bce18343a48f3501b2022c0dd81df108a139c4fd833f145a3fc451a48458ae227ec19f887b214628920ddc08b06f615c42f3860d0eaa1bdc3a586d301b208e4422885281170dec2b885e70c1a1d5437b87491e6a1d2c37180d90c1601a40dd81df03fe022c34e8dad10af2dcc8668b78811706ec0ef808b01b20dec2b885e70c1a1d2479a86e509ce31d48668c7c8377022c06c806906f615c42f3860d0eaa1bdc3a586d30c1608e48c981e90376176453082a5248612e470b8c37245e24920ddc5710bce18343a586d306f608e43aa86f70375022e1bd85710bce18343a586e309b6215c09280ff16da022c8b181311159215e06c846300d20dec2b885e70c1a1d5437b874b0da608e443591931f3e07a40718d7d18160f1442aca61056601521bdca01119e15c42f3860d0e961b4c1bd898d208a08e406c860b177221545cb912b1752137c25c485583fe1a4c5c6437b8c160dec0ef8bbf17721a745e3903b166d0dee06c88cf0ae2179c306874b0da608e45dc8f9f06f62e340718d27172d214e43d922f142521162538a2510f6215c4fd47e192160412196c0e906591e6e2248a0a8e47049425c469d824a0cdc2ec869c8dff139c25c469b81c60cb2344c4f7110116ce83c87228b13211442a894081b303644cc4493990e331a22bc5f115d506ee8c98f9f03d2038c4b340d981b206ec58a89f10fc207f41df8aea83fb080c093c4db0a8644248fc852d01fa45c206cc0d9140e03640dd84570c16049c19182391eba038c51684db144e4ab41f38a1907ae07f4089887a83fb10dc7374127944e049610381fc81b303645c280d908ae25142b8860d0e921b545eb88df12962d0a06cc45701b225142b8860d0e921c849268ba10b662efa06cc1bb0672) (ReplayFast.packedGroup 6 0x18c40fa820511f6406419741f981e203d425481f90c3a17e464685dd00761f820fcc0f1063e0bcc49240f581e2323445e82c901ea03c409ac783000503d607880f51cc6249207ac0f50962000c0788c8d0c3a0b243238893144d03d600180f10bea204c09a80f1191a0bac16486470c3a13646b280f4826b0b2426c80f1063e323452184690419049691c8f5281f73e6c83640f1809203ec19b8261026a049416480fb09ba177430e85ff062207fc1118e210be21a7400c802703f21004126846b1e42249c078413581f60cdc024813504c3000c731897b145104d609280fb066e0b242ee84b2824b012416480fb024a204407f81351cfe0cdc233826124f908f66298bea81f703ec0018e630621083617381f5064d081e1eb8e6e81f7081c18885dd066a0b246b5820d06ce13bc07d420d81f207fc73182c9009208f419a869304190cbe31883cf005246241d08b748623012451942e188b61fe2103c2e109de0cbc07c85dd040e0cd41648d6b062201241bb432f8bba081c19a82c91ad607fc34984b885c303e42ee8207066a0b246b58311009208f410382c903fe10c2103c04905c2081c51442e185c2012451442e185c20b2434986fe85c310c416442dd8462104402a408f811e0152080d005093e3492033c067058e0e9418482e1084103ee17980e31a9e0cd40ff8e63009203e4254810105ba0cbc07d44138892267a164cc0b0092323460940fb858e0b242c080fa8733104c1cc818286ef2eec431837682671e2c1cf853481130224099864486ef317c4e88b6f06ee2c5a21ac35d11190c1e0248c12847b08f45dd42dd8f4e1e1c3fe87e3101a33a4418423d847a31b2024c0f90092398c04541058a9a2352024ca27040e03e416e8311058e345c5068693086a01242a185c3074a08948028307019e4002024ca27040e0b741888d17141a1a4c02482c7192e0414067843501f211fc9628531a516015223fca27040e0b741888d17141a1a4c02482c7192e041406a83af01c625ec31282fb0bba17542ef860d0e96085423f44df8c161bfc25a44afa2de010458f8081082e02548a94435944e182c50682070d261bfc10384318d2612d2208d28b06090e961638c97058e0e9468b43d98c020d641128304874b43ec18443278e8a122c1d0853485b706ac16d430f8bca178c62242dd81f2022a0aec1a502b90b6e0d28932854f233455d8e56847b246c58b8b6f0be63122001c0f907b2081c033831f0116000c16e85b3049a17c4609400381f2019c18f808b19060b4c1ec80f906be081c033831f0116396c208858b03a63b4418780030d62401c21a84311fe21d843b386e30dee0b6c2b98f19049a08f477b8ddf1dc60a9c12a90cf064e2dda187c08b061e0e9421ac08b178910c6045854b216e10c216dc8e115c20b6c4ce443192422c7416d89d6882338d41ec43a5945e0e9449c43d981f2019c18f808b18f50e964f98347022e069443e431b8496231a187c08b146d0bae244830e85cb180c25a426183fe28a210ec9b507ae2732033c067191a0872033c0f900ce0cd416e425d84ba0d341a38b2884bb2acc1a28ac884a718c420f841d055a02fc7b4421d80ce0cd451341f1a2f2107207acc8908b6107a033c0f5191a019c6a78a2680cf019c12e80f50b9a3dea07ac0f50b1603e4045835f07b103ee1298261043903d60f8825d01ea019c14f80fb05c907c6033829f04ba03e418d80f500ce0a7c12e84d7082207c41d284b483e3104417581f104623822208c0f500ce0a7c07d825c853f193442941f183e2092417541f184ba15f407a80fb81fe12d207ac06704ba135c0f88c9705ca07d410280f5053e03ec39b92ab00c214640be40fb80420f7c07d429f84ba25040f8c25d00ce0a7c0f8856320f643a20f8c0f900ce12ac12e81f106371cdc045884883e307c4010801b063507c62bd806704ba156c14f84df0b9a129c0f885170e050a7e16484d70e6e00540308519255d07c61e381f108761022033c25d01f2019c39b91eb09ba0a7a033c02704ba19a4111806705fa289a0f5c6c50851019e12e8669004e088c033892503d50e7689a8c36844707fc31c406784460e742b1866904ba12dc29884dd086a019c1cd8431082d0e7612e857d073a0e6c1ef85af095d0e7607c825d044619a42be865306be10441ce80870e0510462d7857d0036009401084af047e10420f8c5d310d107ae3918580800707ac00181f08cd323bc07c808b182510d62be913a853f38843da4223844610fc2c585910ab60a54347406780ce0e8c39b422384ba03e4459858b10a622d412e890b053e22cc2c5857d0bee10d45238223191a00944a980d9144d10d62c584dd25b2105c39b84350a6247d214fc90b04ba019c39b8405087616442c5829f128a15f42fb8668928b03e432987030b9a413c4a0c249192d242e45988ef991a302a466cb6b176a0cfc58848b59c1e1cda459c25d116607fc52b84b8916729742c5489796ba2b341a69273165922066f1826e8e572e8c9368345068e2ad2334c5311ee228ea2a5c08b03a632045e0915716390b8e6028bce85bb022c519425d843a014c12e88b303fe0874029825d0a9622ca12ec21d205602f497d825d0a960b8a12ec21d011e014c941825d09a60b749568a2685bb087407c924b04ba12b424482dd144e0d2c0458cb507b1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ff677a8f170b523c522f9c6291ff50d461628c0c83230bb47808eeb1c5a064474e4223862a0d443008353062208dc18a835106a6088c2f982690fc706546c54351862a0d4432887e31aa2289a3f1c51906a30d4425b47b585f63cea1a8c3150c9e0d4451385191aa11e1e7158e2707da38a2349c8bf0b0a39321a8c64f09624c7c3da8351062a17ec11091d90c9e162c51383310d261e1c6a847e180aa43c446847b594a6289a116c22d04e51e9e2bc861a8f1f194c64f447d88fa3a0c23e90091be51e1e453908f04ca1dd21bec33106fa1dd2107d2b90052083c48944138826265a3c1c019041e01f45554775932224f23a2c61f099e459a25ec20300d212f413a807d19f6480c014439199ae0e440f84739885609c2347c6070d1d1c8e2eb87228e6f080c45447238c3a191c7a145b7859e16da2c8c5fb0c9a186a2bdc64d05e90c7e32882f51465088e1998222855f0c7c15744a58af614ac17e92ce863f0d4c300857b09490abe2bd852b23be08a495e843f063e0abc2c8431f845214ac30285d90af6477c8278d45257a247c18f471594de492429e41bb8a6e06ea25ec017004a047425e89dc8e0f17ec2bc861b227a3684310852b0bae08a48558d45073625ca381c3bb07864a0237fc58518f90406302810082c73e340b146c393b203bc61a46b18662088a0f8c1f108a119060018641266d129697f8dfb094a1002349c64f06620ac4529832722ce35447ff80770e291a3e16792d28cd335ec233465d919213ea2c3c4db01fa161c6be45d3856228a21a7c5fb0bae173c2e988b6833f035c0cf834e861308fc1844641859e033c2f146398b762a2c20e434f899a0d3a304cff511010d3e232834e8be7088c31782258ca2139c1a988c909d6230411280a28bc708a48d04101820246822dbc46f0e7114ce2998297257912f625e90048b674a5c14b83048b5f07cc80b9071085515b6032894e8443008c16682210ccd158e01f83cc899701fc19c84dd1ab6132c0be40a7814e25822a6d16b1efd127624e80548a9703f487744cb81a24aca259d15b256645ba24ec0bf1fa111fe2e0912888d343c4815841c88af24dc1838a1288631e2c99744238e961d5436986e30dee1a6a210c0690675102e2058a988823274c58c85e7057a4b8c48e440b921a270c8228b0c858b079c605422586a61804200861d062a0894162888688030c5411492ff24ce1c1a1ecc05521e200ec354401f8032007a002cd63013e18741af82290ebe08dc00243cf86d2243a00fc01f1ee50ef62f590ba874b054c211439f8302034494e4377923246b4617433585420e3a175cdef2149095619990ac83cf26c4093418d8c3e1dbc232927e824f0634175839f066a079c506825506722aa430e8127078a0ef494086010bb212042ea852f205609d21a1c3bd078a1dbc9408a3d19f6236219ac1e7073e0bac305865304aa283419c901b066a1224093433589b60ce464f88450816021c828885906c5095630584b903cf079c1cf84d70c3a19244d58a0c83cf0d0c25381e70ae217bc30787490e420dda0f3c571031a0d0c1cf8a0d0672406c09384a70bde183c3a586e3078a0ef49408003147a119419a8029026208840f382550472339c5a443a1847225545bc434380060d0a1cfcc0f0bc6000c11c89a311d64b945a44377979a303c5ff927717ed0d9e22f85b68377173c0dd8d7c86872fc411c91ad11d50cde1e283bd0ee902160de84d706660212175c6c305d50cd699a8e02863f15ec3204313852e14fc95c929712d90bae175833314c22832188d2670e0e0c0a175ca0d066232dc13b42c5862a170c2e8835307b22232111c3530c0243120c6caeb05d615c42ec8a0d0116063426d8f630bce0b120c6c2230116283418885e70ae24614189818d05890c4e132920523f10b1630787491e6a234c60790bd1829088e50682eb147a022c19c88451bf20c4c2a184d10446115c09885710bce183c3a586e3230a09541628b48844728341758a3d01160ce44228df90626150c2ec84d11ec6000c9028aab05a201e4111860b11a61274304431185d6135c2ec83110672385c18f808b08163d84043832f91320c9e1588cf4863f0c4417583390bb20a7c045431185d60c4404543138a5e33ec03c8aaa862306f419985d912fa0a7c2e4840b0a86021c48a8feb1fed0c1e07790951f6e1832175c5710006184c3a586d305d50bce7e2930a85d708e44d18aeb208a23aa173c8970e7a0f5c36542c9839e47b432e429f8ca215b2130c39f03e9088e67d8348841b007c0108534840b180404e835b111907fe1ad856683f302448f741f583b632ba09ac61d1fea1e12078c64b06aa4be2033c5d10685010e265804280931e3c509400380ce03e40788049063e214c14f86210c56191c2548003058e08a48d083130842383c52540498092019c18888d318f503c603380f1063e214c2fb862b0c8e000c163822923423ef4080c0cf0ccd03c60338049026a03e402480f10092040403381359c6a398c5144101860e019c001861d0c92224c0248e35145103d6022827481e32ddc4918bc518a22c842f98c7080cf03c464688bd01e2019c09a82c880cf03c40fa81f900060b1c0ff80f50bf20c7c033822501f204020ffc0f1095203d20fac1f900060b1c73180f1063e03d42558c8d059217747de8d170c4a) (ReplayFast.packedGroup 6 0x109405d8ea7016636bc02c844d0cde02b484b8ed4889b01bc1248ec6882b054c0ab8e8901a2438a0c2c185030e3a248968e58880723cc0d4885a879f191c2fa8c610c890eee6568cab0c6507562bc81d4874317647a0437fa3b2162a1a5cfff07150d262c58f1685ff4764529858b064d0b9615f861312aa451436d8754850f000c53f42798406079a113c2fb0eb907ee17e8973122507562fd85d70c3e44f429583c30e0617541a481d5153505fe2fb82e4824f162446b899501ce29aa076c14501861764469820301da444c2a288530b860ebc1e181fb044e08f40bf861b05ea0a1c093835f0006041c13c82ff06961b2c2b9873c869738cc2cf824b1c350bfe72685730b122dfc5358b3d0e7a235c35e899484f3041c38c835f1c7e0bfc7188585073a09e411c8d6716f10bfe1af86cb1c610a1e2c581279106049a0bfc85302fd08f610180ed044e01a442984b0844f17640a2820301da151495c8633082a09d2107c3cf044d07ee19882b1050d03b60a2857f01da0cc41bf40ed800615fc469820f18fe07ec29b852d028a176417f8f3d00d203b462883bb06960f5c11e8b8714e22d1427688e08697083c0fd857f11a614b429b82ff09aa4b541a583bb03a60e821ddc4d509c614546e9434b83f614dc0a285d905fe14b426a85c30ba2080c1a584e322de488c03b84688743094478842ff8afe0bfc03484b685ff15fc0a282fe86ff4aec17fc2830971083e0a2820f00d20a0c95d826d8afe12e2107c1fb0a6e14b429785d10afe080c46981450bb2083c6f584d9050612dc7b0808b074213ac271871722de0bfc136837e874315bc00180e307760e842b78f36877708e44aa908286ff15b40d08359252e09c4137807706fe028c21c8cc286833ddc160834085f302fc22a42878c66105413b420f8afe12d20fdc2031a2615fc0a285d909723cf40bfc0690969051630e85c90c3e189446982032226162c2a18005010e1d3c09dc24f04ed00162e685c10c3a0c9c67a8d6306be00141268d228187176403f80c302763d0c2e48915222d04ee0618339115e018c92c82030be20a3c0bf81450276100c442413b827649d20bfd2590672030c4578d5b01a23dfc048809f22a249d4291889281b311248ae40c3818605fc01380250036149406c417f8006030c03f83390bb205fc226851b050e48ea0bfc20302fe008c03f80c30bb20ce44db85271e8105fe03f906b0186446c26e81fb0806335c1df83391eb612cc38f817e83f70ce42ec8cbd0a3e42b2061d15909ba406436280c3041e1c8c17c840d03f612e217cc07f09ba009c012801b077603648fd81f0841f4564362807f0bb2083c3298f432552067c180420fa2b21b14061857f05fa083a061d2750186224a107c4dd2032083c8ac86c5081a421c17c420f8afe083a17cd1590d8a01fc26e83390bb2051c239817f24ca0be40ca80d30bf2335c06085d50a7217c244bd1511f41224e22a92748db707a437b86da83c30d1403f81e10de21b4c371815122aa4c1a0f0d2931942068c15288af0be204c40f0416381ce41140d38162910f0c546a8434b8696162a2cbc59714891cfe39f8e389103000c11c487d8b9e1744070486989124aca408c0031549203625d84f88ffb055c6e447a78666176430e864b1e811e6e2fb87a68f0b07146fe46bfa27a32fc4c4469b81d6142c2adc6d3042a156a318cc8b144d17be0d585ef09522f5a2f7d317231516b607381a725d9156e16b85b523610e0e27484eb0706028a047c015011d14ee37b86d90dd21a6a05ac0b5231d10b62a7842d215113160c0817d01a24cda1e7c98b079e069c5d740f5926a288c0d489fe8097012c07a43ad94ca35f21adc5bb0cae492420b41fb80fe48a4232851103f616b21a7c35f010d0c46049809106b90b662ad8fe4855f231448041f98c9a224a091c0170245067e362914682930a4c7cc41278c8e17d42758434819716045ee8ec080e709f44064033833e00cc25b8647206900ce0cf82af006601cc25b81530c0208845ef82af069e191c7a58111062212c48e4835b01fa03dc38b802924c20eb421c902b08b6093c12480cb0f0a09c43cd82ed1dba3bc47838dc71dd200c413340cb8052101427d40738c0200ec16c4033833e18041108bdf055e000425b84b10bae0d3c088831106b6032c0a984db1afa40ac127824913061f8401f825b02ee060403980d70d7e49846a28d310f360bb476e8ef11c563b3c6e38ee90066099a065c2af096e0c441ad834f0bae12c4300822103f21aa42668127007e032c0a484c483f312dc0888249049e40ac157834f03f218c413b8a268623180418841f9896207e43f0431fa0564cdc818925a85b335ec08192811171067e00082af096213e40cf8fbb0605049e3348126855f289c25b85fb047e186c315823704622982093c12714b5072e315862908a605fc0c78982824f0b3c7c740018446322c25a83151022088c18f82fb10d221f4157812705b240ac7ec82431bae372404a80bf0b2a3b041f487fd00021fe442b41279062049c22d83bf2056072a16cc5ef05f60c540f482090a763f74071860d0e961b4c16c823890232044111487d8c020d4c1884869844608fc1188229191640ac25a8fbf191628cc42cc12710a70efc2a248319bd6049a18fc22310221cdc18f4811991612da406d1ed219d)) (q (ReplayFast.packedGroup 6 0x5445b343fd8cd212ba1dec4650d5229dc2644149852a05221bdc19513050b6e16d884f10de06a443b42db85b60dec49541d58806230a0aac1d502aa317409c92f70d6e196c2cc8d0c83ab05541fe859718f635545dc8745144d05561fe8155068a0d342cb83bd089209b439f85070e6a1b4c32d92f703aa03e4213815304724bd40a8905d01c607a402181971865109e369823925ea05445198c3501c609e20eacbc5101644e45d481d515ad0ef60aa8345069a165c2f58635077a1d8431b8b8515be2f9c9358856877b0ff40aa83450b2e1b4c32d92f7077a4bd40a8905d01c607a46f58b7f17a22f543a28a02877b05541a2842682ab17ac82f87610eca1b4c371870d1f660ef46a9844902aa109e20a800314b1105607c823882ab4c1c0aa815087fb355420a8153171a47641fe44158b2e304a1fec3fd082a2f2c85e87650e1a3f5446f441584da303a1fec9a104da264a0c7c0031501059e0c7816703810c8e001832287d70c6400184a900650f8e1a48bde85b314ac16c439b89ae26aa136c449217d063e0c7826c85bb187c44b42799c3a09e200fc023003d00f601e82dc831b176c0c6431b848e0c6a1a1c0e723950c4e5ef8adf07360c4c88a8a06862715ec189857f05ea4704645862b06320d0c890885705461d345038275008a4b1c25e84b08687080c5034313863215fc2548be905ea47043158c8b0bf615ec1f18203222a0c4c13a826f10a613e41e283431bc10f8e4fa8bdb11be17bc5c2439b97d22f9c1f1899b07362d0a1f1c0f3140d0ede17d8612876741740a883b183d2038c8908830873715c480e81e503d2038c077912110622f4a1cbc20301da079a1bbc31519c90c5e18b86b086930ac48c28203264d0b662fb857912fe1502151c11106910a6e18c8706852317647b1427f8c3238aa13cc4d90a2109b60b3849284b3077c49f421b9a26079a109c25b1fb215120f7c5450a7a14b44b94127824e39341eb885c837f4a7c29f41b788c238b20d7ce9d0ffa3b020d6c54904b106262ec91be830b33241394159837e06dc0788986829738dc7f28e3e81d303a40738a3e825340ac26240f3818609e206dc04101a205a408140af86ee2202013c0270036084a056c139209902ae1a287b480df064c6c54037868e42e2008c489000609b4833400f81260a541484007801e3a9c00382a302a640ac0078ea7000e00446d7400f80de003c01b406f800e37da007c06f1c22056c0074037a05636ba008c51d001f00dc76e8ed71f2219bc37c800f07da3b6424d85bb072e3b6a007cedd1dae00440378e11005a003c23b80ab1db2126c05684b081573e4433986fd072a0eca007cf910ce61a14055802d0d66003c07940ad815a0e6c76e83e3013e036c0578ede81b702b4278924901b604a41e381e70af2304a094c4d50c71036e1cd80450e0902be3a680070b521674769829b1dc102b628c8ea70b7602bc0568e58815f3b5c76e8edb015e14140378e110022061c84d8daf08f2054c0d686ab0e220e5a037c00725f900460088edd01b63a9c003851c802340ac0084037800e43c2008c0111dae036c2908ea68023001c00883ed07e63b6476f8055049e006c7698d2b089900466d7814b002a006c01e803b1d8e38440378edf0062036c7538007248e04a40ac86b50dfa00dc00883b682b302ac06d8ea70ce61c4c7c8844b02a605642828d731d1101be01880ab049e3b4c03786730cf2404437e86eb0b423b846958ed9084a0ec410d844b08ee123428284b08297001c02a4129884e361c7704011802203ac0f740db800e02b472c812b25fa3842056c00707d64002036c003020d001e03680bb1d4e0ff404880b31b5e052c003406d80da02ec7538185017e3b7405e8ed31fa2168477090971daa09a41b58b7c800f01b476b83fd000e02ec75381290ba2171c05f8edd014a024467f8d01017a02cc7698daf00623e4433a86af0b423b8484b8ed506d609fc0d7844701b6105412b406d87fa001c05d8ea70252061405f8edd014a02f40598ed31b5e016465f8ed900a210940c482d91c2200b4036866f015a19ec76a8281212e3b820c4c3fd0122054c0a5c15719663a22094c189030e3b540948e58800f001c24d8ed8800f001c76b80b31b5e00c405f8edd091a086c38087110ce2052a003c0bf1dba001c2128cbf1db1001e24684730936127c72c84691db206140528095012602f405d8ed31d4e061c00382811eaa3b82234c3fd017611a4753447388e602ec75344739daa12341fe8185014a062405e8ed304fe126c24f8ed91cb2001c234c12b1c220b6600180d310d1052e0598daf01763a9c66e8e11014a024403682d902a6055c25d814b1d1111362d08ee087fb02f476980bf1dba113476c85a11dc216a42348ede85b302940488cdd00da0ff416c40ad867a0dac05682690ffd113622680bd1da5113605f8edd1a0233fc04a844d0936157c7a5444d8b523b7a20ac04d1cb10b6670884151db5061605f8edd030a0b6476f83f3197e3b5a16cc185089a126c16c444d9dc202fc76e8427030a029404a80911b56126c76d83e300be009400d8f51017a02cc8488ea71da636bc72c844d050201340c38f66830b02fc76e80a51db202f405980bb00a210941f88ed31b5e3a9c76f8059089a19c42348ee10502061466c4469817a3b4c02880bf1dba) (ReplayFast.packedGroup 6 0x240b4824722450026004806909b6118c6be801b0083148402a80b3030100262318d7d0012010404183ca8083002423182ef1af9002602082b10082356c2318cdf00fe018c01e800500d242140048cc90052051c023915f010d011e034807f001242140dc85db04ca457c050838924e90106002808b09520c8c01e835f1cb634d425484a70f1e00f62548019800a187403480190116192c14182c50406001400c808b0c3a01a44e5401988f2118c2ff803d0c9600642ed81350c3a01a43258283008201c4158893c8083118c1588271138a46da00cc03d00321874034864b050617fc23185db026a0c6a00cc61d00d200f43258283094e17fc23185db026a13bc32f804105c611441c98de11d3600640308dc6808301a427b908f0ee900f601e84ef0cbd00f625391fd038a001419184ef007a01042538103003100f62ff80030c3a176c01e85d10362010600184a7000a0c8c01e91fd038a40ac15d82df129a25944c78979067e0b5475c81e90aea159201ec4ef094e47f40e280050646000c01e80410cd2032c26c84a7077e45bc03b8f5709ea11547c04041a3fa07141918018807b18741b88c7a803311441718ebe80133e9413b4005800a030425480090c0e01a423185db0032009401e80471fe607d41308c99041a35f418a877f0b020102023c6211bae221a01ec047004a006400280c10012181c23185db007a09846be9031004a001426d8607001201a4815836d225a05f2020c04b02cd009600c80050182002430384630bb600940208ff303ea09841d384a7038a011c00190d50cd21aa47ec902b04920db41188093012a45342c782df035a2682023c247000901063038247007b187401e4025803203e425380250c42221c0378376804b001406080090c0e118c2ed8ff304c24354002806908c6122c86986290049006600282010452002400c8041008e0074033806d0bb6181c004811d061a13643478373094e118c00e806905063dac254865309b213bc1ac916f00ee1a22033c00900323fcc2ed8607000a118c0ed804100d20a0c0238229023a0c3426c868f06e602d400e84a9094e019c95884ef0ca502d608e84d9001203dc1618142808f006402084d9001222242539018808303046054025910e0c5415880b50695006600284630c4646dc00c80410042009412482310e49010602080951fb1006630f861d07be0f8400c923a808348ec30f861d0033129c27f40058032001425490d3058a304a002c48700d229848158463000a010425380c10c0e176c2b2828f201e159414785c90c3e26dc14b8533249e1e2c7b891250835001600c80c100d2118c0238623091604ec2b4861d14ee021c6b1867d0009011e020806900320304254901b008e09bc1a880091fe6156430384630bb6434c73f90f7049a1a3a023c069203601040048ff30ab2118c2ed8a93018212a400c8047111239fc1a840478c0e047494b830c808301040348463003239fc42a40418032118c023848b0c460102023c0190182002402386070bb604cc7f9404780d2118c311848b007e2152020c0c10012181c2ed8ff3026600247f980190182181c03484630bb635f442a801b008d0066034816f003201020b7c06910a901b67f98a6500d9055e66b87310be210bc10b410389b20ba2060c009028a3fcc297806908c6080c04183c50182122c020c04104e90306254862909b20e5c609408380d2080c42a40478a6a07d400c8608801317440049117008d01860ab89d880972f74170404780960b1c16682cf0012302c26c92d9008e434c014810307461cc2025cc0b0012020c16782cd058e174426c92d9008e434c0148103243222c4202831c8013012c16682cf0012018401483b90b9a0cdc6054009894e012c24484870012119c80c928080130b34167808300d2122424381810952002413a820308a20304171847d1345030616382bb09d9012e16680690095020e16680830182011e034846300fa39fc02382748183020c2e88de91815020e2e680690bb6020c6a580c082cf2f742c084a0818303042e68083193e0712060c5cd00d2020c1418315193e229c8da837d19c9020e253806901064a048108387038d020e31482c70b9a01a42ed80830702030433488a7236a1dd2060c5cd0c52176c0418375070212a41b4816700d2054c0608467255a127c1818297042209cc54192ff04662f740c840c182ce176c31485cd01060e041ba806902de09cc14b849f0605020e0b38069038a020c0e4816f0182027408f8193236a08b418141c98c520714034846723d2065454180c1839203040498324810718a416681c50b9a181c03484630bb6020a0b3c629059a1734303806908c6176c1c28247038a020e13a869d0106059c8f441c79552071a278c2690ca513b617d82c50c2607a48328aa0863b0b3c6b8414388c6122c253806900fe49746ad8d3102861b3c060831d083501b6244806c897b28b43ca8a2489673bbc77e836b1d790c968da827280cb1d340328063064a1ec2257ca13235a21ea249c353062a37ea23ccc7b1826030c51941b383661992239c1070e9a1dac716446b91223294653863288d316ec7a2841888c3024c801444da34e19ac613444b889226ba022c3cd008a09da074cdd501d2255c075893a888f11ac331442798962d6c1a28b9e86cf2dc41b38aa48807))) (q (q (ReplayFast.packedGroup 6 0x1c65f98ae711c619ac5f6406d83ce480405c821a80d303ac2ad40678c0642aa031c063218641fc3278ce5056240ac033829d03ba08c413840678176491a031c64f1aa1017e0d58c2680bb01fc960405b914e1a1a02cd1a9163e020466180b7071d015e02c80570c2615c402b4059800608e43a586e3221a1fd202bc06700ae01743d9405780ba015c00187aa80af018c02e884700ae019c02c82d300be1eec0d4876d038a039c0b187ad0632016c02c8d9d1cfa036c6fe405f80ba211c02b84ad095602d43db405d908e015c02f805d000601a4254806d0f3e1e343ce8f290e5e1ba4886879080db01b4001805d00ce08e4038882b100a338c350903d010501c6033806d108e01a4254805b00b201c4403880308be42740d3877280e301b442380690952016c02f80590112209c22f80708113016c02f8ce30d423e542604069800608e4036805d00ce01a4044881f184e1de42d687ea811345f44158089100901a602e805700d21e7a036c847095a211c02d805f00da1a847ca903d0182334c261845f0956206a060c00300ba1f4c041d10d0fdd01b6001805d00ae016c02c808300da1e7c3e98ceb103d020e02b806700b601643c987c519d62002036c00300ae016c02c808302be01b40d287788107000c3c680698f3201a43b440718e5206943c0406380ae1e8a02ec05d1096018c2718b6700e2018c03387e519c61a8c28588ba80e3018c02b879080c7015c02e806300e21ea4001878d221a1b8c27187a10a161da2038c05d108e020c0608071095a20e2038c003047201c427180030472039c3c040c18106016c02c80c10006138c11c9181184d030602e805b00b2209406586e70d4e33ac06040cb80ba4434060408380ba020c03140c180061f62041c69f19c5018e25d805700ce016c031879300061f1488686e70d4e0d0c3b9405d80ae020c3d1805b00ba030467186a1207a0cac3fa40c180ce2022041c067108e015c065805b00b201743d187f5101220d419586e70d4e20640fc823919d612b44104057908e019c041805681131a6c3be408781d6309a02bc057010e016c00180c10f5e1eac0448dd88183021c3d940898f761ecc0d5876c80af015c04387c280af03640608439010e191c2fa85d700b6017404480f71f323a3c07d861d00060bac02d805d043e015c07e84f3080e05c403a8e7b01460a54745836b101103f69118def1ead03ee18c8e8c81ef036404380c10112087c21c85f5000618742eb8057034203dc27791f722823d5c03a85671bdd03de02d805d01b2021c0608089043e0ffc74a86431d2e068421c85f50006187402b84fb09a203dc1d5807501460a4c2d08e8a81ef0ea42eb805b00ba175407b82f71d1903de02e805b1d2e37bc8238e870516210c1ed854f1d21022632385f5011103660608439098e066c2a640c1810e191c2fa805b00be017406080891d25030604380c10c8e18742eb816b02da18ca060c6470bea017c02c805d011236d2043c819018620ea041c08306723dec02f805900ba187c6658087191e030464d40879996023430f807f01b24a5c13280870142102206ccccb00be01740858d188107000c25687b70f561db407580710f5d019e0338847095a03e404180c5866606f426b81288183457c16e408380ce211c07c80830472032c25580b5018a030205ac05b00b21e243b680b50f71032e8888cca818b13548b340c180b601643cb8777102e02d607d8cea8107019c42384ad01f21f343bc879901ce01c43f5406d80b60164675823880cf01b40338847000620bc04180b500be016c260872d0e5e1c3c374910d23b2210c06087ed09521faa060c45f091e1f9a05ac05f0f9a12a43e880d90f8d020e11c805f00b6334c39786e90e5a1c6c904910d0ee101c6688910c80db019c41b882b00da209c22f805b00be000c26182390e5e1ba48868b6680db03e42548239184e1e04034c0eb1a0d019e0338847000601a43d787450fd101a632785d700d2095411c805b00b2443437386a719d601b2034c069106a01c4410910d0dd21d9c254884b0fbe453c41440718c9e175c3e684a900e101a630f805700d22082038c7d90fa209540aa878c80d312a4000406780b60164001806700d21f5c3fd910d0dce1a9c03887a519d6208c2ed84cd1ec61f02038c83f0666192c4224069800601a43d587450f9101a62eb864b04aa01a4036c7890e8a1e5a034c61f00b601a426691670eda1ebc8bf834280d3016c02c806d02c201a4352406d81de1edc3a2881480d31c6c7c580571f3e0b5c2da847b0fb60c5c3db40678006015c02d8059106e08e43e587a10f760c5c3ee8f330f01018e402880f09c6201a030c5db0971011e2018238801301a423184db0012161c02380411af9012e03f8c0a808f01a426d800908c6161c01ed03100aa02cc0be40098952002407e885f00d2001401e800902d20594023804b00c2022c1af80631cb634d2031c063001203f407b84910c0603fc0b4800508c6176c6d882d103b21b02030c18504d1012e023800902ca05a407e80050242018c01e80690b16012c033806110be082c5ee8f171ce637247798ec11e123c4c0268187050243e2030c4a7008e00240b2816901ee136c01e800500d20ab422880611f4242141418cc909e1019e0fe858080c303140f8404b89120022023c0050646) (ReplayFast.packedGroup 6 0x2f415c400f8b7a16e4050800e827f059409f8de703420aac44284f506c904fe09f81650eb104fe15582b302ce1a243a6813f048a34fa0b3c1651a66175c0458e5a82cb056411485bd0b7216fc24f849b24aa178a0acc1590bae17642c041598bb2175c0ac85d302b205940b685d70b16059a0b6c5d70bb22f720b3c1d31abd059627385d70bb605642ec85dd185e2a8c6368bbb0d36248a0acc5db09be15c42c58d5f0bb231d42ec85db09be1bfa09fc62f20363642040c5eb069a3e7201bc081006d00060018000806f00dc5f1408181022f7c295875b140d00de503803707c6020201bc881027e00dc50381590da602045e68bdf15be266c88a930b077e2f4a0acc761027e056456f90cd170904fe09f8164806f04fc01b816585da000c1898238806f05642f48a07027e151c56f80030472020442b803707c62e1201bcf49006e07a415285f1179905665f4813f940e02045ef864701da2f3207dd09f0a761d9a040cbe7027e2f7c503888101022f7c5e6813301f6022a0a2cdcd076242ba09fca0717be2f9c001813f15be2f34061899b01e22f4c00284b6827f000c11c85711b9a42bc5e681e901c6030c6f5899b01e22f4a092c651028a0e6a090c33903c1047682290b1089501de0018077023a08e48d68866823b000c078d191047103960018890813f091c128853e80ef000c02280f3015d019e00189de80cb07a4090405989d2192407284eb09c60e0c91c8077197a0492024c5f5241a302a021c0030c3a0f22013c0270c960e5c024804311920d4c8819253093e45a2022c4af0471010e02484e70086009c506816f008a176402c809502e2019202cca0d004e010c0b785d9008a1efc0248a3900b201967c086e480b310ec0b84043808a009c50687a70c16016402184b880b3009c2958443097901260138a0d0f4e05bc024805903d2059a02cc00300ca019a024c045004e17643258353023a012402c40438bb2000c30e821b008607dc934848324dd019e2b8800302c901660b7864b00b1019699c821b09b220c41df83fc80b3081432e404b8a56019c3f9853c8093223404c8224808b000c0b786010ae2177c306874b042a170c0138163143e01140f480e304360122022c5710c02009c0018163141a07a43d38deb02c9009e3258027008a0d5c83781b2808b289c02c802702de192c025857100ca068c0dc80f12436011416090691066300c7e99084808b05bc01380450ae2192c30e809e81e3009c022804b0ae205bc325861d00b6027e2dc85ff0c263d0c3a487210aa22ba2032c04b004e192c158866480b71104322404b809601147f1802703720d54199800300ca424c96f8cc7138a016c920406580b2016c27a930c80b7009c1998a048097009c025802702de016c1588355066627147fc827680b70ccc1cf813e80b3009c199816f0c961f3c0de8a2700b213a415a81b5071d01661ab889c808b0edc3a9870d004e0d4c199864b1b260c543bf838d1a1e355c3de4027804e011430e864b06620a0c0574045808a440c0c94045804e01146c98192808b009c15880590cee009c6c980f1000618740228fe5087e351c36384fd0bfe105c31691b8808b009c02c80f10c162f740c280450c3a192c19882830006024c04e81c31122041c26a83ba808b03c42c7809f012a009c30e864b06620a0c02c860b17ba0614022864b111a3dd40e1404586622f7c001861d0c7e0de469f80450ff1016607880270662192c02c86ac808b00348d7804480b30a5419a40278006278401389ed10f2237449a402786a60564032816d004e016c2aa402782da0d4c46482fb01e206145ef864b0006009c0c8801b03020e8c27e8059083106460c280f1119205b417d83e503030d4c5ef831504d214843fc402785f60b140138431062a0f943fc416da2060a541a9860101e2192c446406586a6061418a806482b30d4c30080f10c96056404c888c82b3139c001861d000103c6513816d09d203c42fe818502de192c19881b109ce13ac21e883d02b206440518393045e0b140c09270836320f4198816d09d2192c0ac81910c860e3a0c8c4eb056905b651380030c96064430e83310dca0a0c0b64191830a05bc1a992ff1eca124a0c2c17d0bfa06141a991030aba45a424f8400830b000c0c8856f0c2608e43a586d30326182c0309177112213640c24193800605b20c8c19104920b120c8c60b09aa139c25a85db030b3d8c513418181e213ac91c417d8c1616020b8c0030c3a0bac206416d858a07a40b6416f8c1613bc27184b682db2a848c18b1482d315c416281e91b9a2c52090c12113c5059e001816282cb115c11c41638472460c4f84161812e026c280415f8c3a0c642568032828f21640dd821a828708ec16c413b8452035c6dc411d894a04741db874b0da6079c0f4905d169104ce26a814521c1048682e89f6823b000c95f40fd81fa439a087c5bd0bb2374202bc0570859042e02b91ba8207015c08740ff80ae195207ec0570cb1004e02b801281f70bb418940f7896e001425c40db812a3f8418040d989d20d02065d00f08ea0992060c1a5136502de63285f5016e02e69068904816f2f6463284ab0bae02dc4168c3b064247641128c5b1e962c1c21b91bc816f441463240b58cd6409455c4089937e464461040838ae2183c3a586d320ba2d8a040c649072d)) (q (ReplayFast.packedGroup 6 0x6ea05cc00903ce01c4061804580060112038c0090172000c0f38571047201c40a28ac08173000c05c823915f226b446e88f8817315c40018239060e258c37790ae815b133c030400981160024513408d801e25f2004c009004e023405c80f9006e10447da80ad0e961b4c20540ad8bc21b7a004c08d0c1612e400484b6811b02b42b880bb0562226c19e875c80bb003c0de8651066201747a1807f11620234330824104e902ee0138c7c815b02e40138571015a2c644e982bd0bce3f1c073891c815b003c2b88331017202ec14f806101821aec857874b01ce1b8c05688ba8183003c05c80bb066205a414f806109aa3d848888571157a04e466d825119a102ee2b8895f0d761d2479a903712e902e607c8aa0816b17ec30d404b8462012a044c64f06660e842e0920c810706ac6a940818ae600da030cc5d143e01840618bfe80cf3c448ad83e680c3242401b80610102317c040806100ce020c0018c0109a619a41df902b22dd01864df808901ce019c2828ded00c206943088e450ea501860308ba88113000c4df806114be019c2828081152a37b430887550dee02249928c6513be19241cb8a8e8113000c5274083937e020400180670a0a01841d2808314be2a5453d81a51bda137c7ed861118ca1d2c3a9873322c21a8c34a815d025a062c066868b0281020e040808918c5020603384ab010202d425680b9034a269404180670cd6256c2bd89ba8173019c2558081016a12b40418061172e19ac567857b174d02d603080c1173902060418067095a020425580b50142305a05ac0610006019c25584ad020e020c04080b50c32193409786911b0602043698f9f042a3f0457840b59bfa070414685211ea21c743c340838006019c041857b151d020e00180831512018452f8943034a019c5208113095a29ec1d2919720d9020e255806680e315c46cb8dea80cf01845d480830006019c4a181a9149e01c46328bd907a2112454a8647151e02d419f82f5148102d6001894303521d02038c0670006250c5278083151e06a41a281171522234c4ef4067810626fc0d480b518ca2f6422483d100ce143c39a86d30c8e01c417a8909208a2c2a038cb6100e20542033cc5f16ca28846008067089206a42868150816b06a405a80b90b2e2d9205cc3450846358405c80bb0e4e28840338c00817715c463140b980c2317c1db808a816b06a45b182bf068a03ec35e82d503d224140cb890681073154001823900c22d9c5d289b9010631944818061174a000c11c89b916ce02d458280e7008e1b6450e8755076e2fec62c86470479020e1a28082816b0cfc041c6bd1205018650f80b9000601840998a73016a318c05c8133058a07a40138c650bc2020a030c061016a318c0138c6505f6000c5478b61137621340f240b998ae02d463180270b2e319205bc0690e6902d6030864f05ea3172040c0e701d62692033c0e301de09e4611406180c2318c03380030102250c0788a7a81030224033c067010215c405a827901c622048578b0a816b0b140f4800314e637345734067816a00dc2bb806713d624c41798a0e816b0204001857113d605144ef4081960e15c40018a8f137642bc038c0e71209018603084ad017202040388c1f160e19ac482408180c212ac61e407180c212b405b80b900e2269457888f1057a411436886d501022d3a038c061095a12ac05c8071026602d443a40b980062a3c539813313bd018603085f902da018425485f9000602e405d920d151d02ee05d80370896047439a806915e102e603085f9017102ee90689ba80c302ec030810e82db483462a410f98ca43f42fa80b918ca17d4087920d160d043e63285f5006e044c8ec8321241a316c7a58206817700dc0018a8915fa30e44d9811d11fd018600182390176018408780e712b6347c4b8410f806e4764136890680c301844508f9f0da23cd48a788ba80c317ac01b810f12b6044c7cf86d10e4212541eb8060821f469c7ea87350da6054455c40bb800608e44dc8b0512060af482286d10daa02045b34061a3b226f2007c061021e056400740a1817604ba007c0a1234a003c2ec85d717ba357c69685a11ab1056605f8df6821f043c030c5d70bb60182087c0a10b72175c11f810e817701a434840a181420564123902b001e18bc13b85d90bae28a2050c159001e18b431786270bb6177426f80a10346091c05d816f206240ac128827702da0eea0b7c5db09be17642ee82fb186224745528b1901d604bc34b90548177160c0ac8f39067a028412380bb006e0154815801704a208ec0b781790aee003c64e8d2d19ee342c1448cc482df003c2dc85bf05da0bec185830c82db21fc50a80eb13c9028601b85770142176c26f85831e6e18b431785db0bba04a445f40a182b200dc316862f0c4e176c2ee8129014209442bb83ba82cf309c88c823882cb02fc8ff41598bb2176c0ac8d3b006e05941f983f11a6e36ec69c4165801e34842ec85d702ca34fa0acc00f1a4217642eb815902cb09242c08cf1047e151c003886b2056324a0acc15904b634da0acc5d70bb234fc5ee80bf006e003c1f78d390ac2491a09fc2fb076e15ac1fa40a18bb617740834061893612d2007cdcf001e0adc2eb824b25fa0284030902b2581028631685d90c5e189c2ed85dd020e11aa007c24f027e05646c88235001e) (ReplayFast.packedGroup 6 0x120a7d0f1048e0f1442f902b0126075c13891e2828b39c40958ebe827f191c913888d013a439209dc5f70ade12a44bf82311b4104de05f85288267173c23190f4825f313463c8a9f122e2edc15e81131115048625a864d023b12d40bf861a806f0fdc01b411b87a600da086c3d5006d04061f6803681ff0fc401b40f7888a00da07ac3f3006d03c61f7803681b7112401b40d987ae00da057c4bb0a0502ae25d8f7e80c31324030408b89e60182042c4cd00c101f630f806080ef1374090406d81460dea02ec05d0109019605980da80b3187417f40458c3a0d3a015c0bf0425009630c8ebc80474bf424584b08033000c30e800d0799001644080190046001402c802b068a009402280648013002431e40658012276202cc009178900ae0048b768047002464140058012009c0028c71003b002402c813318f50016004802516ee00142828022800b002401383310032320c4248b77000a30d401289d9000608e43618c1318f605146608783003a31c497a90950dae054435380d901e233ec49181070b6e04c41a14005801211e40048019004e2ddc64189d9005631c40aa8c51000a2c8401b80f904720474491402b8012009c266861f21c231ea00cc00900322dda013c0091465006600489230012000c11c82bf004a006463889d901ce341200cc00916ee00240138019178a00ac2698291146500660048027003231c43248a3301da304a00cc00916ee000c11c802513b206a400c8c350d861bcc819806109de314200cc009146600640e640598012304a022c0090d7a248a015c00909c601840018239004a27644ae8c34804f002463d4025801211e2011c00918e201844ec8003047216b4491401d8012320c638815518a10026013808b003a0edc3a586d3001201da00ec027003a00dc036800900060cec011812f001231ac036802701ea0f42011c027076e1d5437b8009145627fc05589f8803b0edc3a586d300ca002600486e10589002600e8247008a01b40048025003a4c441008023089e0152011c023003a080c022800905f601b4012803709b200ac1ad87f91e1e122410e8dd7205606da015c04500120074001806d0cd21364709842b05f6009410193110c0a08a493380590321008e011801d040605f2011c04500120074100800300da19a426c802b1c260094101931103e6008c0b785af046618149338059032500ae022806d0012009428a9310804708cc004806d0c1619fc0808580803b011426c80af00120edc3a886ed0e96196c17d806d004a00dc01384770c160074011801700560f0403e80f7083e1074221844f051a0fe42c083f725fa0f6409f8e7f00c2053c10e839508b211c40d783b5098608ec37d813701fe0ca2011c60b015e0074022800900da03dc012830f00aa21548158095089e0dbc271802303023f0a011c06d0006008a00ec045015e00240368003107a0074086866925010436022800909b2182c1e0807d021a03da00ec009015e20f4305801d00fa03dc02284d90782043628a841e803b0114004860b01ee000c0368669015e009c1148605076e1d24012801d092206340308059030a062c2d58427021a008a00ec0450012182c07b800300da02bc013802500b2062c21385e5003a008e2d289d2803b011426c80090c1603dc001806d00b2009401380af0c0a08a40cb813b0316109c186811b003a3db401183b70e92043403084e1077a22148e982510879062e17d818a832f00240c9c2fb03230cf40c5c22700da009c528401d80da011400482290c0a00940138667060a007402c8530830b311c1db8749000617940868366815f0114004806d004a182c1cb8517096d01b6013806d015e002417d8003177208e451382e516d9060637f8c74828f0ce403f839081e71194030406d815e011400482fb000601b41df81e903ee08240b780e3239e08e2057cc0b01e6283203bc04500060602013c009076e1d2c3698027008a000c4fd8147144d019600180650589009e0048737008a001417d8027000601dc0f48201015e1fc43ea901d108102be0228005044618847a8888680ef0c5419882b10ada088c2e085cd04de08842d94045815e011403b857111a6220426f818512aa2d6488e8b52830b011405780f300061c62046d059011902ae650859b015506064fd8147876608e2036c06d03ce4ce43b7814682f31aa40304171875a01c20b7c4d925b20fea0aec15d00c105b6176825d134d0496024842880f3049419982b104ee01e47a8833305621874310838f110e0cba092c6210666090c1189021048e0e4c1c592c9064e092434688aa80bb049402e8c0a82a3054433686d082d313bc03040d996422ddc1a68c828147028c06c8a0c8293024c8784053a056014c447841e81b31454271902b24a1028e051824704920442065c3392569028e06582b3019613a4047814909d6028a065d02b0bea09c425580cb09c613ac06c40cba05612ac13884ad0126138c2fa861d0195058e2568890801f003c1354043801e010a065c00f019505760078254828b003c14f4135801e04d20a0c00f214904e60078198825f003c6b5400d801e0032096c00f1e85043e007927881e3003c84c40cd801e49a2060c00f1ec502ee00785568173003c3194071801e1752004c071000600240f4820302c501c600481e700e202e410d88531c3a)))) (q (q (q (ReplayFast.packedGroup 6 0x97c77f813d1dd1004600280a1010e0514715803b10be3bc48158dc725fa02940088e71096212247838031009a15f411f82491e96001c7678f0d039e21ac13e91ed072a04340818218809b00140508087028a38ac00892fd012a024408885008023001400180a1010e051471580270956041c00892130c5218ac0944011800a000c0508087028a38ac01d885f1de240ac6e392fd014a0254013933701a611bc063915b095639c40268d3d047e092400880bb000e3b3c7838f0d039e21ac13e802f072a043408180fc810f0004002800301423afc0678e2b01ae009c2fc84ab010e40ac0d381ab1b8e0964229861b047e092412780f9000d035e00280e70006033c71580d7014240ac258843702ee15ec44840e7800a000406b8003019e028475f8d3d095a023c815843707d605dc2bf829b041e020478940cf819e4cdc013871701224bf2050c51900020dea031cc2700c608e2012c0051e9603640128ec48073028457c80030472039c01c844d11f1039e050803901ce00140518003150e2bec0008b9710a223f2073c0030472039c07d88f710e6234c47a40fb80022e5c07d88ba81cf001400080a100722e5c0d2914301ce046430c8003020e123409d8af701b21614040814a82772bd446989e88233000c08385191bf902860008005063204642c88003020e193481a857b172e23d40508a7e823300e424684b08143001400080a3034a039c6fe8c87038214942c9824f226d00e60008005172e00e40508c19103a2bbc2bf800306320a6c0888a79189a306c07d8b4c817b001400084ab0f090286002800100722e5c00180a115ea0a1c18c84ab184e06a40008107128e1e12050c001000a00e4255805f038a028405e831915f102f600080050afe12ac0e2805f0006041c76084731bfa020407380e90536063a050c0050afe227c3bd831905363b0404088f6807323e40008005172e02840018a792286411460d86d3007102860248001184e2e5c0d2800301b61d04681833f0e6a1b4c8228a4c809312ac00240398146142c613400986320012000c005064200e4002864f00120004909857f01b631aa01cc0050072193c0048001242615fc0018891020e0124715406f801a158a024c0490a4a00e4165405d87320d84078828505510126004804900ba22b46b4826880bb0014861864f049e1d0c3184049800a1054050806f000217d4327920d01b604ec05e8d5103460124287805d0e6a085408c8c2e82770014037811101b602840518039082a000c00080e7034e041c6fe82cb04fd02f600285f5241a21e2050c0790072273a03cd1d5000901be00280a3022215fc6354039800a0ccc01c80490e46193c30e83a1144d018e04391a2807300e40d1800100c6028403780bd00f2284a05ec0050002322c5f740a1827602840028039037a02f448c8699020a42fc47440bd80f221ea050c0bd000a018c01c81a31916105400080a1185d04ee01c81bd034604ec01c81bd11ca00e40de8079144904ee20a80010142309a037c0a10829018e002837f00de018c05ec8ed00f228d2031c00500de018c2bf8005000210543278b19185e48840ae406f800a018c05e8039037a068c000806f024a476409d8c27185a161406d8f148277105403487350a1231aa092c57f000901be00280630afe2462031c00500de0ccc0318d4d09ba283205ec039037206f42944039800a0ccc327839305620014092864f06660e4c0008039017a4bf465c824f2425007e289801e824b13741998003000204a203cc0050c9e01e409640c58c4634f481580c481f33b3c39d8ef0818b096c05f81f0815b036c85f4087810e08e2037c0050b824232000c0050642000202cc13b000900060028027015a12b432780010662016414181251aa1016602c800480030014013806f015a03e4256800102aa0efc062415590f2001405680f9095a009c51189e113da24d48d38a16800300140568c8b000221e420a80e712690006013806f0912329c0478000824b3d7c09240c590e2279c4ed8a0b1412469c496406f80de03141988a26818b00140628615241901be00280c5049e186405684ad0c9e0e4c037838a818b00148618321211a04442e280c502aa09a42f9848b1fd24bf20aac005064204442568027056e4bf40a6c80d02f103160028321015a12b40028111004e35b2056c0050642001426d83330c9e02b423f861a815b00143278619015a4c7a060cf0b1e2a040478840ad800a02b426d864f0b96122c96492fc815b001432780ad0c324b2487840ad800a136c199864f08fe4232050c0eb0141022600285f70af225fc89e405f972e017c0ea405b80b61d5c87240618afa001202ec0ad0181016e872805b1019014e2038060804f12a4002401d85e2078c13140098012009c00e8009895612b48ec8321000600243288053241a15fc2e1808d020e25ac964808901a20172046c08d1c59014e2568003018a12ac25691d90642000c0048107011a38b40298e27029a145413f414d82023d2c7144053895a0f1c26a851500a643c2046c08d1c4e492471480ff04b638aa046c0f501e238ac32b8e2880130234001815110da0234001815100120d24448408d81c606f426b833302f604c40cd814d011a343c1908004829b1f3c18a86f5094613940a68000811b038c0de84d7066602340bd4151895a) (ReplayFast.packedGroup 6 0x36406f8011055a11840e040758226123406380d91e9639ba020cc0b00ea032c016815500c2039c315862901aa067c2a5845b0082127206ad1c500aa055403080e7238a18ac3148fd10912010203ac0cb02aa0184073802d0006035422180e900ea3f448e481bc81d343c4221815500c2039c8158e7681ab00b400880cb02aa0184073862b0c52000c0cf81288197029c06d802d00c2032c068c00311220162065c011055a044401392a28153067c04a40a7805a31aa04ac07f0996032c0a3405980061f8c08381991bf9015e22881050021014e0ed8c72805b01640248f4b02a2000c029805701d2393405188bf012a01240538007005a02a42a78e6b028a39d2016c053014614140168e6e814f40ac0018f2b046208dc138886c805b40ac77e8dc51fd200b40ea8ebd0256056c0c380a68153393409380d90a9e04ac91e813a80af0254001815100a6041c02480a31c4a02346ee858d1fd20fa40ea8e291bfa061c8158249049e08fc0c18e0b1c32001c054875f039e015c71740958006054402981070092028c04a808d1bba02be81581830492093c11f8e0b1c320a240034095917e03a41a381a50471014e04a8053009201647a5902b02a2028c12d90f100223fa477e80ff1e02049400983c6812b40ac26b81510146000c0298521098a0ce4340405982a20162029c515014640ac26b81510092000c08c92fd266e40c48ad8091012a034406a84c5015e46cc0294119a056154c008813f014604640c78efb01ea239c0928f00827f14640518119027e37020edc58518dd076677d8eed06d63aea0a2c58d0ebd037e06d814480e3037c06e8070834f036c209416d81b6059a09fc16d034e2bb200fc12503ee007a02fc12503f50006000805e80b7000402d4005827e0012097c001025d028e051800482db00040b640b5816a00120afc15f0009075e000820e83ab00043a341d38002449a036c00100da0012022c0010089073615180048397000416d41c98d7e00120e3c001079e00120cfc001033d0716000831083871c8c00241c1800210d20dec001039506ee2c8800483731e6c00241b7800228020dac29b000906ce00084208363000492e41af800227fa0d4c001054d069e000825c834b00040ef41998002218a0cbc2f50009064e0008894832340d4002418f80021b320c6c0010e55062e4098004830b0004945417fa22a0012088c111000905f600086c482f73e6400241798c8e00120b7c64d0009058e2fd800482bb17e400241558bee00120a5c5f5000905160008bae828700045dc413d80022b5a09dc001174104860008b96823b0004495411b80020d8a08cc00106bd04360008bac821300041ae41038002232a07ec00114c503ee2bc800481f3000456940ef8c320012073c61b0009035e0008ada81a700045de40c780022f0a05dc617000902de05b8d02814b00440528e1f017638ec11d82471c2a38340e7902b030600bc0408dbe817709fc002402f805e07b2052c24b0021028607688ea80f70014123814280a3014403d4087807226a203dc03912ad014657280c313d1013600081ea807b00045db40378002233a009c553007e048c721929920d5004600080050022000c01e8e2b002600dc02681c5038212ac02c83e9024e3c32026c005009a01442bf804d0022239c66b887880a30014783803700223c4c3a680f11e1a40ac7a88017003607bc4738e7708d217e430d404d8a4200de0028001002600dc32680a3095601647a68f0d009a01446c190f125160b9c77f4051800a004c01b804d0a0a3afc01e8e2b002215fc09190011ce2061c84d902b1b8d01360028013006e01640288f4d1e1a004478380f120563c4c2a9804c80b30014255857d02410146002803709561934009803d1c56000c0288f13023a02047264051800a15fc0b140379d7e00dc02880010006004411c803d1c56004c0ea80ef1e26218c0408e4d11a6213a028c005000215fc4314037800a3afc009803d0006004411c815300a20ebc815803f1b8e114c0bb885f242604c4778856f049200dc76787090d924c3c45d4051802600f400280112056114c2a99213009b15fc47340138002001401e8e2b0022009c256804d1e9a3c340098179101a40ac0368dc71d7e056c0288d7d02ee066c8c3405180020abc06c88648027001402c804d1e9a3c3402884ad004e00f47158d3d011e40ac124824f0a42371c2bf823f1d9e3bc475f802d07d6001c65d8437039e21ac3398e71023603240094059800a12b4013811111b643c2026c005000212b401e85f7009a0184789861b00b240ac29081cb10c63afa026c005095a009c01e8179220e203201ec005009a044401e8027095a236c97e403d800a013401e8d3d0022000c08380870bee186c32684b10932028489e88e71cee01ec24e40a190d247240698188810f3d3401e404d800a00f42be8f4c807b000c69e8f0d00a200f40268f07205640c406792fd0492093c6e3823f1d7e39c40528ecf1de200c4003818704fa21ac0868256809b21a402691c8807b001400080110006044478980f100764bf4783848910d2042408380d109ba00f43158d830d9a0c4477f404d800a185429b80cc8023001400080030142021c0a28e2b00763afc97e902b10be024c0488dc71de2004405184ad266e489408380d109ae3a6c01e833906c6)) (q (ReplayFast.packedGroup 6 0x5bc0cb81bb112240ac1278249047e015c003401b9102003c0b780170322162c00d819702a2012400181811a8204b447380eb18122fd471780d900cd006e00b800f02a205bc0cb801b010e003c0b78017032205440cb858b073a35040968c0a8037005c007815102de065c508400f8036007400780170006023c012802703221884019402580c240ac00b80b50c8206f200ec01b001e0074221845b017e0b2c22a809b004a0664001832c804b005c0018027018a00ca00ec01b0022003c001801d004e041c06d81670179003e00b8163037214ac07d91210c4206fc29e82310112003c012808f0e05007600b8003011e12c401581b50065006e00b80030036009c00e902b04923f646eb8243046202d405f85950d1e18a43158011266e131406d8167226d007681580350ba200b4127804b003a08fc0928007009a015a00ec01b006a1744016804b049e40ac0208017047e001c930896d023e015c0c2811b21e2118400e80310021012e00b81630006033c184402d803640ac0138017000602d4314862b005a0c7c0de402d8036009c0018107005a02047168693039900d600d902b011e009c00b800300961a3c99b8035016a21840f781bd00a500d600d80270006005c025868f266e001c815824f024a015c01a83c704b6004c0264035803640ac00b804b000e009c001868f266e093c09280570082014c00e8eef1dda0404008867708a211847a3825321dd00760a9902b002e0bb402c8ecd1d96369c080803504ce0044764845102ae007202cc27d2056123400b82ed219e1ae4338806b1b8a370c08083dd002205946e54057802e0bb470c818300e6382a029c01b017a013600d802701c9012e11b823f003640ac0138017000602d4310800b0a7e043c99b81bd10da0162020c49b003500f60138003020e05b471340319dda0404777401d802e058c00e402d8fc6000c72680308057172c31180650fc1006e00d80db227e004200dc01b0b16014c09281cd0e2a3c4407f80f10022096c785401b802e000c406816100fa00ca00bd0fd002e1234016802b0036049408888db1fb100ae00d81252242470401e40178036005c09d802b22420102015c01b0406005c0db4025804e012a00bc01b024a005c295853d224205540128027046225fa012c025002e00b4258801b024a06e4295853d075e44840fb81e9037e18a4310802d0006012c80c81390576013406d802b0021013611c8063245a228a012c0170036049408888d31469005e00d8017189a01040f48203004a27bc001922d0471009600d8125022228c200bc01b024a04440168025002e2c0c0268c4280ab1cd4027d2070b4e340a026c01b024a0444016808101b600448e08461115a08ac6d9401780360494088802d02ba039c04a862905fa406402f8017008204448158055046237c42ca81ac8083006c0928027003e00f62a28861029208aa012c01b024a161404081cc803700f4081802d0082009401e8917003622941a3811711ce21e403f8198807b00b401e8b0d007a006c02080ad162500f601e801b0bda0d1c04180a6807b00b4086801b008202b401e403183ae37f2012c02d0962006c31a8041005a000c0138025114a04bc056890c804b006c0168025004e18d40264025804e006c31a802d004a116c12d814c804b009c0208f4b002200940278f0f01ea00c2027c02701fe04047398ec11e1204ac244808c804b004401380411e9640ac00d8635047e093c1248007016200940188057009e3acc75d8d9d1d3e43c416485951d85015e8158e6d1afe398472790f10592165473a404f802210940138f4b205604ac0278eed1b86389c76582c925fa1654060404f830e009c7a5848921e2386470580af0b2a3fa4989810a806339bc7828ebd091204ac7144025809e04047378ebd1b8a3bbc0c3803104fa03dc12b401b805a006c054802500ae032c0084057804e036c61f401b805a02a40bc814b008202dc01684b100ea034c05480c70022015c001811102961874020824f00de006c13d80d5013a071497e409d8036044411f8007011e40ac124824f002200b406a81c500aa037c1508299002e027406087390156153c0bb81cb1d79037e0018109081e066c0d982df01b609dc49940d5896604040ec401b82f2052c00d805509ee032604981c0818f00b406380a880af02a401681690961009624680a9022215bc0bc814b01a601040168057004a02de0e981950381015e016848d096202dc23b80d301b201047a58e6f0346015c71480c921ae40ac6e24057805a123425880b70152015c0208f4b01a6036403a84830222136412787e1038a12ca05bc0a9008212347a580d301b204442b78075005a39bc089806d004a06ac58640a981a601d4020802d18e624740d580a9091a036463980db0022195c0cf8ebc8153247403a8811005a31cc62580db004e02dc617407f804e01fa04acc7308a2036c008407f805a000c26e809500fe02a4290841e81a7010448b80750082034c0138c4d008200b46348b130356044c06d8e4b0cee0042069c075008200b4617800318d21a6c54f4075805a01d409d810301a6000c0138121021a03f406d80eb0022114406a8107017b066405e40d5838606ba03ac0750205032e01680c788c20ab40bc814b0082070203ac0f9091a0104016811300ea052c0bc8f4b1cde) (ReplayFast.packedGroup 5 0x17400b8009003a10640a0819c803b001408381a7003a029200bc005014612c424b8013000e127c001810701c2023c0f74013805604c42a28005014612c40b4902b0006002422e84bf0e5a1c6c23d801d00262242004c005185d001e00280a3096200ac815802d0c3a052c2e88007001600240b4801700e2008200bc005205601b4051800300ba05dc00b8929109e047434d8932802300ac0058a0c80130014001861d0296033499b4007802200160138009000e008c00480350009008e0928009801200f40a5803f003640ac015885f090204d46fa4009804600f4001800f00c200242a380a30c3a052c00d8027005a40ac015808f006201140998171026a011c09b802e808f09c40e58da51d5a3adc4358ea4805f00f40a5801b0046000c0078061006204cc09a808f004e011430e8171005640ac00485470146011c0cc80f51d56368c751802f1d61011e013803d0296000c007802300c200c4022808f005640ac00485470146187400d8171026a06647548eaf1d42367c017cffd03a200ba022c5d11bde4772011c005007a011400780030c3a052c0114045808a00f4007814b003643c4049809103810116022902b2655008e006803f0795001601e8027001e028c0a5801b000a0214079808b0192008a002c03d0296006c00780a3004e016c0d08004808b00f400780a3086611842c781c6807b003c01e8505004e203446d808501e643c4011404182d602e201ec03d02a206a201ec151004e31044408151004e2034079808511b60b4c63985eb0c761d84369804701c643c42454039857a1d843b187670da61b7437b82d725ce3472003c07b000d00d60a780068067027c00340318476001a016c24b000d00ae1238006804b03bc003401b8176001a004c0610011005e01c892e8013002428c87e28013146400b8009002a302a004c007017600240964017802a289a004c00702fa074c00481550c3a1724022868324760e8c8fa40158392001a007c009000f003c0888125002a001c00d812320010056012800f01460be40038017002a00ac0ff801b078e02cc00980d08057003c00b802502f6494c18140258036003c05184f5096100860cd80aa8037005400780170006009c0af4015800e0054010801b03160f3200dc079001d001e00380270036062c003401b801e028c0bc861d002e000c0cb80328023028c24d84b0800f003c05184b10936003c0888249049e40ac008823f000d00460ac8011004a040400d4025801e028c0ac8011007a3b2c776815300b1006e00b82ed1dde3b340398dc4801f006c00b800f02de065c513401d94ea239a00dc01b001e000c00b8151020e))) (q (q (ReplayFast.packedGroup 4 0x1b54089894b1a3a2d62004cf9f0dae1c2c36986f10da23cd47e080010012012434d8cd518e5002600d80010b622fe462580ed1435001e2d18e0680030014000800b014612c4016902b002100060028009000e0ebc05184b10c3a05e40a581310336111c0b48115024603740c490f10126223419e92110001002e00280030012041c003800f21fa0034005887d00650036002861d0006003c0a5806f000d002e002861d0006003c0a5800d02f2007c1e18029012e026400a81c08013001400380a30962003c30e8179029600240b4806d25b6006400f800b09ea13dc24f8013002e0e8480c82fd002a00740fd80e102ea07040ce846120d500760028007001201b496d800f029600642e88032802f0014007814b0085004e002800f0296001c004806d25b6006426e802b258d002e051800308da11bc24281b10051002600280a3096205a400280a30962001c004800f000618740bc814b0026002c00687f6802700140cd80071ef202aa005c4dd0082106a004c0050336003c051861d02f2052c23081690042048c038852b0381001e00280a30962001c27a82f8800300140908c270002036c3a04007800a004c05184b1005640ac016806d000e05dc01d800b093a2832003c005000e028c258849b02d213d4009902b00da000c30e814b020e) (ReplayFast.packedGroup 3 0x1dc0618b6c8027005c00990251691004e0098bf68033004c00580090032003c55b817312b1006600b8009001e05bc8128aeb01da2af200bc009001e00560028af88027012400680090023003c587400d80120014007800d0de201a457c400d800a003c006805115e900360348054801700140048001001a0124005800f15f61a6c588400d800a0024000800d001e2bea006c001001200340079025158900360048001001e2c0a005c0090002003c06b4009800a002409082bd23460ebc0db817f028500267cf86d30de21b4479a85b1000a0004004800b1f3e1b4c37886d70e1a306c024804f184d002e0028f9f0da2)) (q (ReplayFast.packedGroup 2 0xe000887b0012002c0008003000a244447580c3020e1f8c38c8193000d002e000803680132464000c003001e0014004823901d6000461b8005001608e400480eb0242005401c8fa88017001411c800901d600040c640099102002c004800f0279002e004800d0022002c004800f13e1002e00580190026) (ReplayFast.packedGroup 0 0x94000887b0012000c000816f0141))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27270 : (runProg 6 (evenMask 217) (s27270,get4 s27270 0) p27270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h68 h76 h84 h93 h100 h108 h111 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u47 := (R u111 Z2401 111)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s27270 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4431,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z902 84),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1898,(R Z5730 u38 38),Z1898,Z1898⟩,⟨(R u121 Z3057 121),Z7074,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z294,(R Z4784 u76 76),Z294,Z294⟩,⟨(R u7 Z1139 7),Z5377,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2164 108),Z5868,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3388,Z7300,Z3388,Z3388⟩⟩,⟨⟨Z486,(R Z4869 u76 76),Z486,Z486⟩,⟨Z1386,(R (R Z5477 u53 53) u117 117),Z1386,Z1386⟩,⟨(R u111 Z2452 111),(R Z6412 u28 28),(R u111 Z2452 111),(R u111 Z2452 111)⟩,⟨Z3644,(R Z7739 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z704,Z4981,Z704,Z704⟩,⟨Z1646,(R Z5590 u100 100),Z1646,Z1646⟩,⟨(R (R Z2713 u100 100) u120 120),Z6912,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4575 u53 53) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z945 84),(R Z5290 u22 22),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1977,(R (R Z5764 u53 53) u117 117),Z1977,Z1977⟩,⟨(R u126 Z3195 126),Z7126,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4805 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5404 u50 50) u53 53) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2223 108),Z6108,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3451,Z7403,Z3451,Z3451⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4896 u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u84 Z1438 84),(R (R Z5504 u53 53) u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2495,(R Z6494 u28 28),Z2495,Z2495⟩,⟨Z3716,Z7826,Z3716,Z3716⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z5007 u38 38),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u65 Z1695 65),(R (R Z5621 u53 53) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2888 56),Z6939,(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z4095⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4692 u50 50),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1007 84),Z5319,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R (R Z5798 u53 53) u117 117),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u111 Z3256 111),Z7173,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4826 u76 76) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1244 57),(R (R (R Z5427 u53 53) u93 93) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6212,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3517,(R Z7451 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z625,(R Z4940 u100 100),Z625,Z625⟩,⟨Z1555,(R (R Z5527 u93 93) u100 100),Z1555,Z1555⟩,⟨Z2610,(R Z6568 u28 28),Z2610,Z2610⟩,Z3823⟩,⟨⟨(R Z805 u76 76),Z5034,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1756,Z5645,Z1756,Z1756⟩,⟨(R u121 Z2954 121),(R Z6992 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4247 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4744 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5345,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 Z2100 57),(R (R Z5828 u53 53) u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3324,(R Z7238 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z436,(R (R Z4847 u76 76) u100 100),Z436,Z436⟩,⟨Z1331,(R Z5452 u100 100),Z1331,Z1331⟩,⟨(R u111 Z2429 111),Z6304,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3589,(R Z7596 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4961,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1602 u93 93),(R (R Z5560 u50 50) u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2658,Z6712,Z2658,Z2658⟩,Z3882⟩,⟨⟨(R u65 Z853 65),(R (R Z5202 u22 22) u50 50),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1808,(R (R Z5696 u50 50) u100 100),Z1808,Z1808⟩,⟨(R u57 Z3019 57),Z7048,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4356 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4455 u53 53) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z906 84),(R (R Z5259 u22 22) u38 38),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1921 u117 117),(R (R Z5738 u38 38) u50 50),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3069,Z7084,Z3069,Z3069⟩⟩,⟨⟨(R u7 Z308 7),(R Z4789 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),Z5382,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2177 108),Z6040,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3424,(R Z7322 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4879 u53 53) u76 76) u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1391,Z5483,Z1391,Z1391⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),Z6432,(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3653,(R Z7746 u28 28),Z3653,Z3653⟩⟩,⟨⟨(R u7 Z713 7),(R Z4985 u50 50),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1653,(R Z5597 u100 100),Z1653,Z1653⟩,⟨Z2869,Z6920,Z2869,Z2869⟩,(R Z4055 u22 22)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4607 u53 53) u117 117),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z952 84),(R (R Z5301 u22 22) u50 50),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1990 7),Z5772,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3202 126),(R Z7130 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4811 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z5413 u53 53) u117 117),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u108 Z2271 108),Z6136,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3458,Z7415,Z3458,Z3458⟩⟩,⟨⟨(R Z545 u67 67),(R Z4921 u22 22),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5510 u38 38) u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2500,Z6512,Z2500,Z2500⟩,Z3733⟩,⟨⟨Z774,(R Z5015 u50 50),Z774,Z774⟩,⟨(R u65 Z1703 65),(R (R Z5628 u53 53) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 Z2897 56),Z6954,(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z4119⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4716 u53 53) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 (R u68 Z1012 68) 84),(R Z5327 u93 93),(R u84 (R u68 Z1012 68) 84),(R u84 (R u68 Z1012 68) 84)⟩,⟨(R u56 Z2047 56),(R Z5805 u50 50),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3293 126),(R Z7178 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4831 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),(R Z5432 u38 38),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2346,Z6236,Z2346,Z2346⟩,⟨Z3545,(R Z7502 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R Z646 u93 93),Z4947,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1562,(R (R (R (R Z5538 u38 38) u53 53) u93 93) u117 117),Z1562,Z1562⟩,⟨Z2619,Z6596,Z2619,Z2619⟩,Z3858⟩,⟨⟨(R Z809 u76 76),Z5040,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1760 u100 100),Z5652,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2958 121),(R Z6999 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4271 u38 38)⟩⟩,⟨⟨⟨Z247,(R Z4749 u76 76),Z247,Z247⟩,⟨Z1105,Z5351,Z1105,Z1105⟩,⟨(R u121 Z2119 121),(R Z5838 u50 50),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3337,Z7247,Z3337,Z3337⟩⟩,⟨⟨Z453,(R (R Z4854 u38 38) u76 76),Z453,Z453⟩,⟨Z1339,(R (R Z5458 u38 38) u50 50),Z1339,Z1339⟩,⟨(R u111 Z2435 111),Z6328,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3596,(R Z7647 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z683,(R Z4966 u93 93),Z683,Z683⟩,⟨Z1606,(R Z5570 u93 93),Z1606,Z1606⟩,⟨Z2663,Z6887,Z2663,Z2663⟩,(R Z3975 u76 76)⟩,⟨⟨Z864,(R Z5212 u22 22),Z864,Z864⟩,⟨(R (R Z1816 u67 67) u100 100),(R (R (R Z5704 u53 53) u100 100) u117 117),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨(R u57 Z3029 57),Z7055,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4379 u38 38) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4496 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z910,(R (R Z5271 u22 22) u50 50),Z910,Z910⟩,⟨Z1957,(R Z5746 u38 38),Z1957,Z1957⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7097 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4793 u50 50) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),Z5392,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2212 u44 44) u47 47),Z6060,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3433,Z7336,Z3433,Z3433⟩⟩,⟨⟨Z499,(R (R (R Z4885 u53 53) u76 76) u117 117),Z499,Z499⟩,⟨(R u84 Z1422 84),Z5493,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u111 (R u108 Z2481 108) 111),Z6452,(R u111 (R u108 Z2481 108) 111),(R u111 (R u108 Z2481 108) 111)⟩,⟨Z3663,(R Z7753 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z736 71),Z4990,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1657,(R Z5607 u38 38),Z1657,Z1657⟩,⟨(R (R Z2875 u117 117) u120 120),Z6925,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4644,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 (R u68 Z999 68) 84),(R Z5306 u22 22),(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,⟨(R u71 Z2010 71),(R Z5778 u50 50),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3209 126),Z7143,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4815 u38 38) u76 76) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1219 84),(R (R Z5419 u93 93) u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6172,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3488,Z7429,Z3488,Z3488⟩⟩,⟨⟨Z599,(R Z4929 u22 22),Z599,Z599⟩,⟨(R u126 Z1541 126),(R Z5514 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2547 121),Z6532,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3756⟩,⟨⟨Z783,Z5020,Z783,Z783⟩,⟨(R Z1734 u38 38),(R (R Z5634 u53 53) u117 117),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2945 57),Z6966,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4200 u22 22) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4735 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 (R u68 Z1016 68) 84),(R Z5333 u93 93),(R u84 (R u68 Z1016 68) 84),(R u84 (R u68 Z1016 68) 84)⟩,⟨(R (R Z2077 u100 100) u120 120),(R (R Z5812 u53 53) u117 117),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u126 Z3306 126),Z7208,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4836 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1282 u93 93),Z5436,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u126 Z2384 126),(R Z6256 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3563,Z7538,Z3563,Z3563⟩⟩,⟨⟨(R Z651 u93 93),(R Z4952 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1585,(R Z5544 u93 93),Z1585,Z1585⟩,⟨Z2634,Z6648,Z2634,Z2634⟩,Z3862⟩,⟨⟨(R u1 Z817 1),(R Z5045 u50 50),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,(R Z5664 u100 100),Z1765,Z1765⟩,⟨(R u121 Z2962 121),Z7029,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4279⟩⟩,⟨⟨⟨Z285,(R (R (R Z4773 u22 22) u38 38) u76 76),Z285,Z285⟩,⟨(R Z1125 u118 118),(R Z5361 u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2126 121),(R (R Z5848 u53 53) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3373,(R Z7252 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z460,(R Z4860 u76 76),Z460,Z460⟩,⟨Z1360,Z5465,Z1360,Z1360⟩,⟨(R u111 Z2440 111),(R Z6362 u28 28),(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3615,(R Z7692 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z692,(R Z4971 u93 93),Z692,Z692⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5576 u50 50) u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2671 56),(R Z6891 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,(R (R Z3995 u76 76) u93 93)⟩,⟨⟨(R (R (R Z890 u20 20) u22 22) u50 50),(R (R (R Z5218 u22 22) u53 53) u117 117),(R (R (R Z890 u20 20) u22 22) u50 50),(R (R (R Z890 u20 20) u22 22) u50 50)⟩,⟨Z1824,(R (R (R Z5713 u38 38) u53 53) u117 117),Z1824,Z1824⟩,⟨(R u57 Z3033 57),Z7061,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4400 u50 50) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4539 u38 38) u53 53) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5281 u22 22) u53 53) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1973 u118 118),(R Z5755 u50 50),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u108 Z3117 108),(R Z7118 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4798 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R Z5397 u50 50),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2217 108),Z6076,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3443,(R Z7343 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z519,(R (R (R (R Z4890 u50 50) u53 53) u76 76) u117 117),Z519,Z519⟩,⟨(R u84 Z1429 84),(R Z5498 u50 50),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u111 (R u108 Z2487 108) 111),Z6472,(R u111 (R u108 Z2487 108) 111),(R u111 (R u108 Z2487 108) 111)⟩,⟨Z3708,Z7796,Z3708,Z3708⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4996 u50 50) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),Z5615,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 (R u54 Z2881 54) 56),Z6932,(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,Z4083⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4671,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u84 Z1003 84),(R Z5313 u93 93),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z5789,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7157,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4820 u50 50) u76 76) u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1232 u120 120),(R Z5423 u93 93),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6192,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3500,(R Z7444 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z609,(R Z4935 u22 22),Z609,Z609⟩,⟨(R u126 Z1546 126),(R Z5519 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2596,(R Z6542 u28 28),Z2596,Z2596⟩,Z3762⟩,⟨⟨Z798,Z5029,Z798,Z798⟩,⟨Z1743,(R (R (R Z5639 u50 50) u53 53) u117 117),Z1743,Z1743⟩,⟨(R u121 Z2949 121),Z6985,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4219 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4739 u76 76) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5340 u100 100),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z2083,Z5821,Z2083,Z2083⟩,⟨Z3319,(R Z7217 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4841 u76 76) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5441,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2391 126),Z6276,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3570,(R Z7590 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z657,Z4957,Z657,Z657⟩,⟨Z1597,(R Z5550 u93 93),Z1597,Z1597⟩,⟨Z2643,Z6682,Z2643,Z2643⟩,Z3868⟩,⟨⟨(R u65 Z845 65),(R (R Z5052 u53 53) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,(R (R (R Z5683 u53 53) u100 100) u117 117),Z1787,Z1787⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7040,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4311⟩⟩,⟨⟨⟨Z290,(R (R (R Z4778 u22 22) u50 50) u76 76),Z290,Z290⟩,⟨Z1129,Z5373,Z1129,Z1129⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5856 u50 50),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3380,Z7294,Z3380,Z3380⟩⟩,⟨⟨Z476,(R (R (R Z4864 u53 53) u76 76) u117 117),Z476,Z476⟩,⟨Z1372,(R (R Z5469 u53 53) u117 117),Z1372,Z1372⟩,⟨(R u111 Z2448 111),Z6400,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3620,Z7716,Z3620,Z3620⟩⟩,⟨⟨Z700,(R Z4977 u93 93),Z700,Z700⟩,⟨Z1638,(R (R (R Z5583 u53 53) u93 93) u117 117),Z1638,Z1638⟩,⟨Z2694,Z6899,Z2694,Z2694⟩,(R Z4011 u76 76)⟩,⟨⟨Z895,(R (R (R Z5229 u22 22) u50 50) u93 93),Z895,Z895⟩,⟨Z1871,(R Z5724 u38 38),Z1871,Z1871⟩,⟨(R u121 Z3047 121),Z7068,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4413 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4435,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z903 84),(R (R Z5248 u22 22) u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1899,(R (R Z5732 u38 38) u50 50),Z1899,Z1899⟩,⟨(R u121 Z3058 121),Z7075,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z295,(R (R Z4785 u76 76) u93 93),Z295,Z295⟩,⟨(R u7 Z1141 7),(R (R Z5378 u53 53) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2166 108),(R (R Z5871 u53 53) u117 117),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3413,Z7302,Z3413,Z3413⟩⟩,⟨⟨(R Z487 u76 76),(R Z4876 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1388,Z5480,Z1388,Z1388⟩,⟨(R u111 Z2453 111),Z6416,(R u111 Z2453 111),(R u111 Z2453 111)⟩,⟨Z3645,(R Z7740 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z705,Z4982,Z705,Z705⟩,⟨Z1649,(R Z5593 u100 100),Z1649,Z1649⟩,⟨Z2825,Z6916,Z2825,Z2825⟩,(R Z4041 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4583,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z947 84),(R (R Z5292 u22 22) u50 50),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1981 7),Z5766,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3198 126),Z7127,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4806 u76 76),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1177,(R Z5406 u50 50),Z1177,Z1177⟩,⟨(R u108 Z2224 108),Z6112,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3452,Z7406,Z3452,Z3452⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R (R Z4899 u53 53) u76 76) u117 117),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R Z1443 u76 76),(R (R Z5505 u53 53) u117 117),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u108 Z2497 108),(R Z6496 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3718,Z7832,Z3718,Z3718⟩⟩,⟨⟨Z758,(R (R (R Z5008 u38 38) u53 53) u117 117),Z758,Z758⟩,⟨(R u65 Z1698 65),Z5624,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 (R u54 Z2890 54) 56),Z6941,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,(R (R Z4107 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4695 u53 53) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 (R u68 Z1008 68) 84),Z5320,(R u84 (R u68 Z1008 68) 84),(R u84 (R u68 Z1008 68) 84)⟩,⟨Z2030,Z5801,Z2030,Z2030⟩,⟨(R u111 Z3257 111),Z7175,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4828 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1245 57),(R Z5429 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6216,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3519,(R Z7452 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z626,Z4944,Z626,Z626⟩,⟨Z1556,(R (R (R (R Z5528 u53 53) u93 93) u100 100) u117 117),Z1556,Z1556⟩,⟨(R Z2611 u118 118),Z6576,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3830⟩,⟨⟨(R Z806 u76 76),(R Z5036 u50 50),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1757,Z5646,Z1757,Z1757⟩,⟨(R u121 Z2955 121),(R Z6993 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4251 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4745 u50 50) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5346 u50 50),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2112 121),(R (R Z5833 u53 53) u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3325,Z7241,Z3325,Z3325⟩⟩,⟨⟨Z440,(R (R Z4851 u38 38) u76 76),Z440,Z440⟩,⟨Z1336,(R Z5453 u100 100),Z1336,Z1336⟩,⟨(R u111 Z2430 111),Z6308,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3591,Z7604,Z3591,Z3591⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4962 u53 53) u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1603 u93 93),(R (R (R Z5562 u53 53) u93 93) u117 117),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2660,Z6884,Z2660,Z2660⟩,Z3883⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5204 u22 22) u53 53) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1813 u67 67) u100 100),(R (R (R Z5698 u53 53) u100 100) u117 117),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨(R u57 Z3020 57),Z7052,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4456 u53 53) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z907,(R (R Z5261 u22 22) u38 38),Z907,Z907⟩,⟨(R Z1922 u117 117),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3071,(R Z7085 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z314 7),(R Z4790 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R (R Z5386 u53 53) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2187,Z6044,Z2187,Z2187⟩,⟨Z3425,Z7332,Z3425,Z3425⟩⟩,⟨⟨(R Z492 u76 76),(R Z4881 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1392,(R (R Z5484 u53 53) u117 117),Z1392,Z1392⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6442,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3656,(R Z7747 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u7 Z716 7),Z4986,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1654,(R Z5601 u38 38),Z1654,Z1654⟩,⟨(R (R Z2872 u117 117) u120 120),Z6921,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,(R Z4056 u22 22)⟩⟩,⟨⟨⟨Z35,Z4623,Z35,Z35⟩,⟨(R Z969 u67 67),(R (R Z5302 u22 22) u50 50),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1993 7),Z5773,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3203 126),(R Z7132 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4812 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1209 84),(R (R Z5414 u53 53) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 Z2274 108),Z6162,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3470,Z7418,Z3470,Z3470⟩⟩,⟨⟨Z547,(R Z4924 u22 22),Z547,Z547⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5511 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),Z6516,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3735⟩,⟨⟨Z777,Z5016,Z777,Z777⟩,⟨(R u65 Z1704 65),Z5630,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2939 57),Z6959,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4191 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4719 u53 53) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 (R u68 Z1013 68) 84),(R (R Z5328 u93 93) u100 100),(R u84 (R u68 Z1013 68) 84),(R u84 (R u68 Z1013 68) 84)⟩,⟨(R Z2052 u38 38),(R Z5806 u50 50),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z3294 126),(R Z7192 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4832 u50 50) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),Z5433,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2377 126),Z6244,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3546,(R Z7523 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z647,(R (R Z4948 u53 53) u117 117),Z647,Z647⟩,⟨Z1563,(R (R Z5541 u38 38) u93 93),Z1563,Z1563⟩,⟨Z2620,Z6600,Z2620,Z2620⟩,Z3859⟩,⟨⟨(R Z810 u76 76),Z5041,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1761 u100 100),(R (R Z5658 u38 38) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2959 121),(R Z7000 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4272 u38 38)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z4750 u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1114,(R Z5353 u100 100),Z1114,Z1114⟩,⟨(R u121 Z2121 121),(R (R (R Z5839 u50 50) u53 53) u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3339,(R Z7248 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z456,(R (R (R (R Z4855 u38 38) u53 53) u76 76) u117 117),Z456,Z456⟩,⟨Z1340,(R (R (R Z5460 u38 38) u53 53) u117 117),Z1340,Z1340⟩,⟨(R u111 Z2437 111),Z6348,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3611,(R Z7650 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z686,(R (R Z4967 u93 93) u100 100),Z686,Z686⟩,⟨Z1614,(R Z5571 u93 93),Z1614,Z1614⟩,⟨Z2664,Z6888,Z2664,Z2664⟩,(R Z3976 u76 76)⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u50 50),(R Z5214 u22 22),(R (R (R Z886 u20 20) u22 22) u50 50),(R (R (R Z886 u20 20) u22 22) u50 50)⟩,⟨(R Z1817 u67 67),(R Z5707 u100 100),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u57 Z3030 57),Z7057,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4383 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4508 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z915,(R (R (R Z5273 u22 22) u53 53) u117 117),Z915,Z915⟩,⟨Z1963,(R (R (R Z5748 u38 38) u53 53) u117 117),Z1963,Z1963⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7100,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4794 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R (R Z5393 u53 53) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2213 u44 44),(R Z6062 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3434,Z7337,Z3434,Z3434⟩⟩,⟨⟨Z503,(R Z4887 u76 76),Z503,Z503⟩,⟨Z1424,(R Z5494 u50 50),Z1424,Z1424⟩,⟨(R u111 Z2482 111),(R Z6456 u28 28),(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3691,(R Z7761 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4991 u38 38) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1658,Z5609,Z1658,Z1658⟩,⟨(R Z2876 u120 120),Z6927,(R Z2876 u120 120),(R Z2876 u120 120)⟩,Z4071⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4652 u50 50),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1000 84),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R (R Z5779 u53 53) u117 117),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z7144,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z4816 u76 76) u93 93),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u84 Z1220 84),(R (R Z5420 u38 38) u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6176,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3489,(R Z7434 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z602,(R Z4930 u22 22),Z602,Z602⟩,⟨(R u126 Z1542 126),(R (R Z5515 u50 50) u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2548 121),(R Z6534 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3758⟩,⟨⟨Z787,Z5021,Z787,Z787⟩,⟨(R (R Z1735 u38 38) u50 50),Z5636,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R u57 Z2946 57),Z6970,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4203 u22 22)⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),(R Z4736 u76 76),(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨(R u84 Z1018 84),(R (R (R Z5336 u53 53) u93 93) u117 117),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z2079 u100 100) u120 120),Z5816,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R Z3315 u120 120),Z7210,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4837 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,(R Z5437 u50 50),Z1288,Z1288⟩,⟨(R u126 Z2386 126),Z6260,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3564,(R Z7578 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z652,Z4953,Z652,Z652⟩,⟨Z1586,(R Z5546 u93 93),Z1586,Z1586⟩,⟨Z2635,Z6652,Z2635,Z2635⟩,Z3863⟩,⟨⟨(R u1 Z823 1),(R Z5046 u50 50),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1768,(R (R (R Z5668 u53 53) u100 100) u117 117),Z1768,Z1768⟩,⟨(R u121 Z2963 121),Z7030,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4283⟩⟩,⟨⟨⟨Z287,(R (R Z4774 u22 22) u76 76),Z287,Z287⟩,⟨(R Z1126 u118 118),(R Z5365 u38 38),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2128 121),(R (R Z5849 u53 53) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3375,(R Z7255 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z462,(R Z4861 u76 76),Z462,Z462⟩,⟨(R Z1363 u28 28),Z5466,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u111 Z2443 111),Z6368,(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3616,(R Z7695 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z693,(R Z4972 u93 93),Z693,Z693⟩,⟨Z1633,(R (R (R Z5577 u53 53) u93 93) u117 117),Z1633,Z1633⟩,⟨(R u56 Z2672 56),Z6892,(R u56 Z2672 56),(R u56 Z2672 56)⟩,(R Z3999 u76 76)⟩,⟨⟨(R u84 Z891 84),(R Z5220 u22 22),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1830,(R Z5717 u38 38),Z1830,Z1830⟩,⟨(R u57 Z3034 57),Z7063,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R (R Z4405 u53 53) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4555,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z940 u20 20),(R Z5284 u22 22),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1974 u118 118),Z5760,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3119,Z7119,Z3119,Z3119⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4799 u76 76) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R (R Z5399 u53 53) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u111 (R u108 Z2220 108) 111),Z6080,(R u111 (R u108 Z2220 108) 111),(R u111 (R u108 Z2220 108) 111)⟩,⟨Z3445,(R Z7357 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z531,(R (R Z4892 u50 50) u76 76),Z531,Z531⟩,⟨(R u84 Z1431 84),(R (R Z5499 u53 53) u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u111 Z2488 111),Z6476,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3710,Z7806,Z3710,Z3710⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R (R Z4998 u53 53) u100 100) u117 117),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u65 Z1689 65),Z5616,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 (R u54 Z2882 54) 56),Z6933,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,Z4084⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4679 u50 50) u53 53) u117 117),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u84 (R u68 Z1004 68) 84),Z5314,(R u84 (R u68 Z1004 68) 84),(R u84 (R u68 Z1004 68) 84)⟩,⟨(R u71 Z2019 71),(R Z5790 u50 50),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z7165,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R (R (R Z4822 u53 53) u76 76) u93 93) u117 117),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1235,(R Z5424 u93 93),Z1235,Z1235⟩,⟨Z2295,(R Z6196 u28 28),Z2295,Z2295⟩,⟨Z3501,(R Z7445 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z615,Z4937,Z615,Z615⟩,⟨(R Z1547 u93 93),(R Z5520 u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2602,(R Z6550 u28 28),Z2602,Z2602⟩,Z3763⟩,⟨⟨Z799,(R Z5030 u50 50),Z799,Z799⟩,⟨Z1744,(R Z5641 u50 50),Z1744,Z1744⟩,⟨(R u121 Z2950 121),Z6987,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4227 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4741 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1047 u22 22) u53 53),(R Z5341 u38 38),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u57 Z2086 57),(R Z5823 u50 50),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3320,Z7220,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4842 u76 76) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1317,Z5442,Z1317,Z1317⟩,⟨(R u126 Z2393 126),Z6288,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3572,(R Z7591 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z663,Z4958,Z663,Z663⟩,⟨Z1598,(R (R Z5553 u50 50) u93 93),Z1598,Z1598⟩,⟨Z2645,Z6684,Z2645,Z2645⟩,Z3875⟩,⟨⟨(R u65 Z847 65),(R (R Z5197 u22 22) u38 38),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,(R (R (R Z5689 u53 53) u100 100) u117 117),Z1788,Z1788⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7042,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4331⟩⟩,⟨⟨⟨Z291,(R (R (R (R Z4780 u22 22) u53 53) u76 76) u117 117),Z291,Z291⟩,⟨(R u7 Z1132 7),Z5374,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z5858 u50 50) u53 53) u117 117),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3382,Z7295,Z3382,Z3382⟩⟩,⟨⟨Z483,(R Z4866 u76 76),Z483,Z483⟩,⟨Z1373,Z5472,Z1373,Z1373⟩,⟨(R u111 Z2449 111),Z6404,(R u111 Z2449 111),(R u111 Z2449 111)⟩,⟨Z3632,(R Z7733 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z701,(R Z4978 u93 93),Z701,Z701⟩,⟨Z1639,(R Z5586 u93 93),Z1639,Z1639⟩,⟨(R u84 Z2696 84),Z6900,(R u84 Z2696 84),(R u84 Z2696 84)⟩,(R Z4012 u76 76)⟩,⟨⟨Z897,(R (R (R (R Z5231 u22 22) u53 53) u93 93) u117 117),Z897,Z897⟩,⟨Z1882,(R Z5725 u38 38),Z1882,Z1882⟩,⟨(R u121 Z3048 121),Z7069,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4415 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4439,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z904 84),(R (R Z5253 u22 22) u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1902,(R Z5736 u38 38),Z1902,Z1902⟩,⟨(R u121 Z3059 121),Z7077,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z296,(R Z4786 u76 76),Z296,Z296⟩,⟨(R u7 Z1143 7),Z5380,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2171,Z6032,Z2171,Z2171⟩,⟨Z3415,Z7305,Z3415,Z3415⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4877 u50 50) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1389,Z5481,Z1389,Z1389⟩,⟨Z2454,Z6424,Z2454,Z2454⟩,⟨Z3647,(R Z7741 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z707 7),Z4983,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1651,(R (R (R Z5594 u53 53) u100 100) u117 117),Z1651,Z1651⟩,⟨(R u56 Z2830 56),Z6918,(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R Z4043 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4587,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z948 84),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1984 7),Z5767,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3199 126),(R Z7128 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z334,(R (R Z4807 u50 50) u76 76),Z334,Z334⟩,⟨Z1182,(R Z5407 u50 50),Z1182,Z1182⟩,⟨(R u111 Z2233 111),(R Z6130 u28 28),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3454,Z7409,Z3454,Z3454⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R (R Z4900 u53 53) u76 76) u117 117),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1461,Z5508,Z1461,Z1461⟩,⟨(R u108 Z2498 108),Z6500,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3719,Z7835,Z3719,Z3719⟩⟩,⟨⟨Z770,Z5013,Z770,Z770⟩,⟨(R u65 Z1700 65),Z5625,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 (R u54 Z2891 54) 56),Z6944,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4704,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1009 84),(R (R Z5323 u53 53) u117 117),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u56 Z2036 56),(R Z5802 u50 50),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3259,Z7176,Z3259,Z3259⟩⟩,⟨⟨(R u71 Z370 71),(R Z4829 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1248 57),(R Z5430 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2332 111),Z6226,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3521,Z7472,Z3521,Z3521⟩⟩,⟨⟨Z629,Z4945,Z629,Z629⟩,⟨Z1557,(R (R Z5530 u93 93) u100 100),Z1557,Z1557⟩,⟨(R Z2612 u118 118),Z6580,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3833⟩,⟨⟨(R Z807 u76 76),Z5037,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1758,(R (R Z5648 u53 53) u117 117),Z1758,Z1758⟩,⟨(R u121 Z2956 121),(R Z6994 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4263⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4746 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5348 u53 53) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2115 121),(R (R Z5834 u53 53) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3326,Z7243,Z3326,Z3326⟩⟩,⟨⟨Z446,(R (R Z4852 u38 38) u76 76),Z446,Z446⟩,⟨Z1337,(R Z5454 u38 38),Z1337,Z1337⟩,⟨(R u111 Z2432 111),Z6316,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3593,Z7610,Z3593,Z3593⟩⟩,⟨⟨Z679,Z4964,Z679,Z679⟩,⟨Z1604,(R Z5564 u93 93),Z1604,Z1604⟩,⟨Z2661,Z6885,Z2661,Z2661⟩,Z3885⟩,⟨⟨(R u65 Z856 65),(R Z5207 u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z5701 u100 100),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R u57 Z3021 57),Z7053,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4371 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4464,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z908,(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),Z908,Z908⟩,⟨(R Z1923 u117 117),(R (R Z5741 u38 38) u50 50),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7090,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4791 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),Z5390,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2189,Z6052,Z2189,Z2189⟩,⟨Z3427,(R Z7333 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z493,(R (R Z4883 u50 50) u76 76),Z493,Z493⟩,⟨Z1393,(R Z5488 u50 50),Z1393,Z1393⟩,⟨(R (R (R Z2479 u44 44) u47 47) u64 64),Z6444,(R (R (R Z2479 u44 44) u47 47) u64 64),(R (R (R Z2479 u44 44) u47 47) u64 64)⟩,⟨Z3658,(R Z7749 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4987 u53 53) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1655,(R (R (R Z5604 u38 38) u53 53) u117 117),Z1655,Z1655⟩,⟨(R (R Z2873 u117 117) u120 120),(R Z6922 u28 28),(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,Z4059⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4628 u50 50),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z997 84),(R (R (R Z5303 u22 22) u53 53) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1996 7),(R Z5774 u50 50),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3205 126),(R Z7135 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4813 u76 76) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1210,Z5417,Z1210,Z1210⟩,⟨(R u108 Z2280 108),Z6164,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3471,Z7421,Z3471,Z3471⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4926 u22 22) u38 38),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5512 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),Z6526,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3737⟩,⟨⟨Z780,(R (R Z5017 u53 53) u117 117),Z780,Z780⟩,⟨Z1706,(R Z5632 u50 50),Z1706,Z1706⟩,⟨(R u57 Z2940 57),Z6960,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4195 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4720 u53 53) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1014 84),(R Z5330 u93 93),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z2058,(R (R Z5807 u53 53) u117 117),Z2058,Z2058⟩,⟨(R u126 Z3302 126),Z7204,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4833 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),Z5434,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2380 126),Z6248,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3547,(R Z7524 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R Z649 u93 93),Z4950,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1566,(R Z5542 u93 93),Z1566,Z1566⟩,⟨Z2623,Z6632,Z2623,Z2623⟩,Z3860⟩,⟨⟨Z811,(R Z5042 u50 50),Z811,Z811⟩,⟨(R Z1762 u100 100),(R (R (R (R Z5659 u38 38) u53 53) u100 100) u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2960 121),Z7017,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4275⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z4768 u22 22) u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1116,(R Z5358 u100 100),Z1116,Z1116⟩,⟨(R u121 Z2123 121),(R Z5841 u50 50),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3341,(R Z7249 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z457,(R (R Z4858 u38 38) u76 76),Z457,Z457⟩,⟨Z1341,(R Z5463 u38 38),Z1341,Z1341⟩,⟨(R u111 Z2438 111),Z6352,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3613,(R Z7689 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z687,(R (R Z4968 u38 38) u93 93),Z687,Z687⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R (R Z5573 u50 50) u53 53) u93 93) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2665,Z6889,Z2665,Z2665⟩,(R (R Z3983 u22 22) u76 76)⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R Z5216 u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1819,(R Z5709 u38 38),Z1819,Z1819⟩,⟨(R u57 Z3031 57),(R Z7058 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4387 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4515 u38 38),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R Z5276 u22 22),Z917,Z917⟩,⟨Z1968,(R (R (R Z5749 u38 38) u53 53) u117 117),Z1968,Z1968⟩,⟨(R u108 Z3105 108),Z7102,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4795 u53 53) u76 76) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),Z5395,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z6064 u28 28),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3437,Z7338,Z3437,Z3437⟩⟩,⟨⟨Z514,(R Z4888 u76 76),Z514,Z514⟩,⟨(R u84 Z1425 84),(R (R (R Z5495 u50 50) u53 53) u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u111 (R u108 Z2485 108) 111),Z6460,(R u111 (R u108 Z2485 108) 111),(R u111 (R u108 Z2485 108) 111)⟩,⟨Z3696,(R Z7762 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z4992 u100 100),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u1 Z1663 1),Z5610,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2877 u117 117),Z6930,(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z4072⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4659 u53 53) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1001 84),(R (R (R Z5309 u22 22) u53 53) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2013 71),(R (R Z5784 u53 53) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3211,Z7153,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4818 u76 76) u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1222,(R Z5421 u93 93),Z1222,Z1222⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6184,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3491,Z7435,Z3491,Z3491⟩⟩,⟨⟨Z603,(R (R Z4931 u22 22) u50 50),Z603,Z603⟩,⟨(R u126 Z1544 126),(R Z5516 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2556 u117 117),(R Z6536 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3759⟩,⟨⟨Z788,(R Z5023 u50 50),Z788,Z788⟩,⟨(R (R Z1737 u38 38) u50 50),Z5637,(R (R Z1737 u38 38) u50 50),(R (R Z1737 u38 38) u50 50)⟩,⟨(R u57 Z2947 57),Z6976,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4212 u22 22) u38 38)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z189 u67 67) 68) u76 76) u100 100),(R (R Z4737 u76 76) u93 93),(R (R (R u68 (R Z189 u67 67) 68) u76 76) u100 100),(R (R (R u68 (R Z189 u67 67) 68) u76 76) u100 100)⟩,⟨Z1023,(R Z5338 u93 93),Z1023,Z1023⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5817 u50 50),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3317,Z7214,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4838 u38 38) u76 76) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5438,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2388 126),Z6268,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3566,(R Z7588 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z653,(R Z4955 u38 38),Z653,Z653⟩,⟨Z1588,(R (R (R Z5547 u53 53) u93 93) u117 117),Z1588,Z1588⟩,⟨Z2640,Z6656,Z2640,Z2640⟩,Z3864⟩,⟨⟨(R u65 Z840 65),(R (R Z5047 u53 53) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1771,(R Z5670 u100 100),Z1771,Z1771⟩,⟨(R u121 Z2964 121),Z7036,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4292 u50 50)⟩⟩,⟨⟨⟨Z288,(R (R Z4776 u22 22) u76 76),Z288,Z288⟩,⟨(R Z1127 u118 118),(R (R Z5367 u38 38) u50 50),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2131,(R (R (R Z5853 u50 50) u53 53) u117 117),Z2131,Z2131⟩,⟨Z3376,(R Z7256 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z472,(R (R Z4862 u50 50) u76 76),Z472,Z472⟩,⟨(R Z1364 u28 28),(R Z5467 u50 50),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u111 Z2444 111),Z6384,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3618,(R Z7696 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z695,(R (R Z4973 u50 50) u93 93),Z695,Z695⟩,⟨Z1635,(R Z5580 u93 93),Z1635,Z1635⟩,⟨Z2674,Z6894,Z2674,Z2674⟩,(R Z4000 u76 76)⟩,⟨⟨(R u84 Z892 84),(R (R (R Z5223 u22 22) u93 93) u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1843 u4 4) u44 44),(R (R Z5719 u38 38) u50 50),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨(R u121 Z3045 121),Z7066,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R (R Z4407 u53 53) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4556,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z942 u20 20),(R Z5285 u22 22),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1975 u118 118),Z5761,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7121,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4800 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),Z5402,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u111 (R u108 Z2221 108) 111),Z6094,(R u111 (R u108 Z2221 108) 111),(R u111 (R u108 Z2221 108) 111)⟩,⟨Z3446,(R Z7360 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z535,(R (R Z4893 u50 50) u76 76),Z535,Z535⟩,⟨Z1433,Z5501,Z1433,Z1433⟩,⟨(R u111 Z2489 111),Z6488,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3713,Z7817,Z3713,Z3713⟩⟩,⟨⟨(R u71 Z748 71),(R Z5000 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),Z5617,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2884 56),(R Z6936 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z4087⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4680 u50 50) u53 53) u117 117),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u84 Z1005 84),(R Z5316 u38 38),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R (R Z5792 u53 53) u117 117),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u111 Z3254 111),Z7166,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z4824 u76 76) u93 93),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u57 Z1239 57),(R (R Z5425 u50 50) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6200,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3503,(R Z7446 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z620,(R Z4938 u93 93),Z620,Z620⟩,⟨Z1553,(R (R Z5522 u93 93) u100 100),Z1553,Z1553⟩,⟨(R Z2607 u118 118),(R Z6552 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3764⟩,⟨⟨Z800,Z5031,Z800,Z800⟩,⟨Z1746,(R Z5642 u50 50),Z1746,Z1746⟩,⟨(R u121 Z2951 121),Z6990,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4228 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4742 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1049 u53 53),Z5342,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u57 Z2089 57),(R (R (R Z5824 u50 50) u53 53) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3321,Z7226,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4843 u50 50) u76 76) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,(R Z5446 u100 100),Z1322,Z1322⟩,⟨(R u126 Z2394 126),Z6292,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3575,(R Z7592 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4959,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1600 u93 93),(R Z5558 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2646,Z6688,Z2646,Z2646⟩,Z3880⟩,⟨⟨(R u65 Z849 65),(R Z5198 u22 22),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,(R (R Z5693 u50 50) u100 100),Z1791,Z1791⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7043 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4343⟩⟩,⟨⟨⟨Z292,(R (R Z4782 u22 22) u76 76),Z292,Z292⟩,⟨(R u7 Z1135 7),Z5375,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R Z5859 u50 50) u53 53) u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3384,(R Z7297 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z484,(R Z4867 u76 76),Z484,Z484⟩,⟨Z1379,Z5473,Z1379,Z1379⟩,⟨(R u111 Z2450 111),Z6408,(R u111 Z2450 111),(R u111 Z2450 111)⟩,⟨Z3635,(R Z7734 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z702,(R Z4979 u100 100),Z702,Z702⟩,⟨Z1640,(R (R Z5587 u38 38) u100 100),Z1640,Z1640⟩,⟨(R u84 Z2701 84),Z6906,(R u84 Z2701 84),(R u84 Z2701 84)⟩,(R Z4019 u76 76)⟩,⟨⟨Z899,(R Z5240 u22 22),Z899,Z899⟩,⟨(R Z1893 u38 38),(R (R Z5726 u38 38) u50 50),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z3055 121),(R Z7072 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4416 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4443,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z905 84),(R (R (R (R Z5254 u22 22) u53 53) u100 100) u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1920 u117 117),(R Z5737 u38 38),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z3060 121),Z7080,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4787 u76 76) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),Z5381,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2173 108),Z6036,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3422,Z7320,Z3422,Z3422⟩⟩,⟨⟨(R Z489 u76 76),(R Z4878 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1390,(R Z5482 u50 50),Z1390,Z1390⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),Z6428,(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3649,(R Z7743 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z710 7),Z4984,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1652,(R Z5596 u100 100),Z1652,Z1652⟩,⟨Z2842,Z6919,Z2842,Z2842⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4595,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z950 84),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1987 7),(R (R Z5770 u53 53) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3200 126),(R Z7129 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4809 u53 53) u76 76) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u56 Z1191 56),(R (R Z5408 u53 53) u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u108 Z2269 108),(R Z6132 u28 28),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3456,(R Z7413 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z4903 u76 76),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5509 u93 93) u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2499 108),Z6508,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3722,Z7848,Z3722,Z3722⟩⟩,⟨⟨Z771,Z5014,Z771,Z771⟩,⟨(R u65 Z1701 65),(R Z5626 u50 50),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 (R u54 Z2894 54) 56),(R Z6949 u28 28),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4715 u53 53) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 (R u68 Z1010 68) 84),Z5326,(R u84 (R u68 Z1010 68) 84),(R u84 (R u68 Z1010 68) 84)⟩,⟨(R u56 Z2038 56),(R (R (R Z5803 u50 50) u53 53) u117 117),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3291 126),Z7177,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z387,(R Z4830 u76 76),Z387,Z387⟩,⟨(R u121 Z1265 121),(R Z5431 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u111 Z2336 111),Z6232,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3524,(R Z7491 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z632,(R Z4946 u50 50),Z632,Z632⟩,⟨Z1560,(R (R Z5531 u93 93) u100 100),Z1560,Z1560⟩,⟨Z2613,Z6584,Z2613,Z2613⟩,Z3854⟩,⟨⟨Z808,(R (R Z5038 u53 53) u117 117),Z808,Z808⟩,⟨(R Z1759 u100 100),(R (R Z5649 u53 53) u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2957 121),(R Z6996 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4267 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4747 u53 53) u76 76) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,Z5350,Z1103,Z1103⟩,⟨(R u121 Z2117 121),Z5837,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3333,Z7246,Z3333,Z3333⟩⟩,⟨⟨Z452,(R (R (R Z4853 u38 38) u50 50) u76 76),Z452,Z452⟩,⟨Z1338,(R Z5456 u38 38),Z1338,Z1338⟩,⟨(R u111 Z2433 111),Z6324,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3595,Z7625,Z3595,Z3595⟩⟩,⟨⟨Z680,Z4965,Z680,Z680⟩,⟨(R Z1605 u93 93),(R (R (R Z5568 u53 53) u93 93) u117 117),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2662,Z6886,Z2662,Z2662⟩,Z3886⟩,⟨⟨Z859,(R (R Z5211 u22 22) u38 38),Z859,Z859⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R (R Z5703 u53 53) u100 100) u117 117),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u57 Z3022 57),Z7054,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4375 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4467,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,(R Z5269 u22 22),Z909,Z909⟩,⟨Z1954,(R (R (R Z5743 u38 38) u53 53) u117 117),Z1954,Z1954⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7096,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4792 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R Z5391 u50 50),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2210 u44 44) u47 47),Z6056,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3428,Z7334,Z3428,Z3428⟩⟩,⟨⟨Z496,(R Z4884 u76 76),Z496,Z496⟩,⟨Z1421,(R (R Z5490 u53 53) u117 117),Z1421,Z1421⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6448,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3661,(R Z7752 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z733 71),Z4989,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1656,(R Z5606 u38 38),Z1656,Z1656⟩,⟨(R (R Z2874 u117 117) u120 120),Z6924,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z4060⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4635 u53 53) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z998 84),(R Z5305 u22 22),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2007 71),(R (R (R Z5775 u50 50) u53 53) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3206 126),(R Z7136 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4814 u76 76) u93 93) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1213 84),(R Z5418 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6168,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3472,Z7426,Z3472,Z3472⟩⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R Z4927 u22 22),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨(R u126 Z1539 126),(R Z5513 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2542 121),Z6528,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3741⟩,⟨⟨Z782,Z5019,Z782,Z782⟩,⟨Z1712,Z5633,Z1712,Z1712⟩,⟨(R u57 Z2941 57),(R Z6961 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4199 u22 22) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4734 u22 22) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 (R u68 Z1015 68) 84),(R Z5332 u93 93),(R u84 (R u68 Z1015 68) 84),(R u84 (R u68 Z1015 68) 84)⟩,⟨Z2071,Z5810,Z2071,Z2071⟩,⟨(R u126 Z3303 126),(R Z7205 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4834 u53 53) u76 76) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),Z5435,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2382 126),Z6252,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3548,(R Z7526 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R Z650 u93 93),Z4951,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1574,(R Z5543 u93 93),Z1574,Z1574⟩,⟨Z2632,Z6636,Z2632,Z2632⟩,Z3861⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5043 u50 50) u53 53) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1764 u100 100),(R (R Z5661 u38 38) u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2961 121),Z7021,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4276⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4771 u22 22) u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1124 u118 118),(R (R (R Z5359 u53 53) u100 100) u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2125 121),(R (R Z5843 u53 53) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3372,(R Z7250 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z459,(R Z4859 u76 76),Z459,Z459⟩,⟨Z1358,Z5464,Z1358,Z1358⟩,⟨(R u111 Z2439 111),Z6356,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3614,(R Z7690 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z689,(R Z4969 u93 93),Z689,Z689⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5575 u50 50) u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2666,Z6890,Z2666,Z2666⟩,(R Z3988 u76 76)⟩,⟨⟨(R (R Z888 u20 20) u50 50),(R Z5217 u22 22),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1821,(R (R Z5711 u38 38) u50 50),Z1821,Z1821⟩,⟨(R u57 Z3032 57),Z7060,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4391 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4519 u38 38),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,(R (R Z5279 u22 22) u50 50),Z935,Z935⟩,⟨(R Z1971 u118 118),Z5753,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u108 Z3116 108),Z7106,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4797 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),Z5396,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u111 (R u108 Z2216 108) 111),Z6068,(R u111 (R u108 Z2216 108) 111),(R u111 (R u108 Z2216 108) 111)⟩,⟨Z3439,Z7342,Z3439,Z3439⟩⟩,⟨⟨Z515,(R (R Z4889 u50 50) u76 76),Z515,Z515⟩,⟨Z1427,(R Z5497 u50 50),Z1427,Z1427⟩,⟨(R u111 (R u108 Z2486 108) 111),Z6468,(R u111 (R u108 Z2486 108) 111),(R u111 (R u108 Z2486 108) 111)⟩,⟨Z3707,(R Z7768 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u71 Z742 71),(R Z4995 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),(R (R Z5613 u53 53) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 (R u54 Z2879 54) 56),Z6931,(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,(R Z4079 u38 38)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4667,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 (R u68 Z1002 68) 84),(R Z5312 u22 22),(R u84 (R u68 Z1002 68) 84),(R u84 (R u68 Z1002 68) 84)⟩,⟨(R u71 Z2016 71),(R (R Z5785 u53 53) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7156,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4819 u76 76) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1225 84),(R Z5422 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6188,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3498,Z7442,Z3498,Z3498⟩⟩,⟨⟨Z606,(R (R (R Z4933 u22 22) u53 53) u117 117),Z606,Z606⟩,⟨(R u126 Z1545 126),(R (R (R Z5517 u53 53) u93 93) u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2589,(R Z6538 u28 28),Z2589,Z2589⟩,Z3760⟩,⟨⟨Z794,(R (R Z5025 u53 53) u117 117),Z794,Z794⟩,⟨(R (R Z1738 u38 38) u50 50),(R Z5638 u50 50),(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6982 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4215 u22 22)⟩⟩,⟨⟨⟨Z194,(R Z4738 u76 76),Z194,Z194⟩,⟨(R Z1044 u22 22),(R Z5339 u93 93),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R Z5819 u53 53) u117 117),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3318,Z7216,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4839 u76 76) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5439 u53 53) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2390 126),Z6272,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3569,(R Z7589 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z654,Z4956,Z654,Z654⟩,⟨Z1589,(R Z5549 u93 93),Z1589,Z1589⟩,⟨Z2642,Z6672,Z2642,Z2642⟩,Z3866⟩,⟨⟨(R u65 Z843 65),Z5049,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,(R (R (R Z5676 u53 53) u100 100) u117 117),Z1773,Z1773⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7037,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4307⟩⟩,⟨⟨⟨Z289,(R (R Z4777 u22 22) u76 76),Z289,Z289⟩,⟨(R Z1128 u118 118),(R (R (R Z5369 u38 38) u53 53) u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2136,(R Z5855 u50 50),Z2136,Z2136⟩,⟨Z3378,Z7293,Z3378,Z3378⟩⟩,⟨⟨Z473,(R Z4863 u76 76),Z473,Z473⟩,⟨Z1368,Z5468,Z1368,Z1368⟩,⟨(R u111 Z2446 111),Z6394,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3619,Z7704,Z3619,Z3619⟩⟩,⟨⟨Z699,(R (R (R Z4975 u53 53) u93 93) u117 117),Z699,Z699⟩,⟨Z1637,(R (R (R Z5582 u53 53) u93 93) u117 117),Z1637,Z1637⟩,⟨(R u56 Z2683 56),Z6896,(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R (R Z4007 u38 38) u76 76)⟩,⟨⟨(R u84 Z894 84),(R (R (R Z5224 u22 22) u38 38) u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1844 u4 4) u44 44),(R (R (R Z5721 u38 38) u53 53) u117 117),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R u121 Z3046 121),Z7067,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R (R Z4408 u53 53) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4559,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z943,(R (R (R Z5288 u22 22) u53 53) u117 117),Z943,Z943⟩,⟨(R Z1976 u118 118),(R Z5762 u50 50),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7123,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4803 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R Z5403 u50 50),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u111 (R u108 Z2222 108) 111),Z6100,(R u111 (R u108 Z2222 108) 111),(R u111 (R u108 Z2222 108) 111)⟩,⟨Z3447,(R Z7401 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z538,(R (R (R Z4894 u53 53) u76 76) u117 117),Z538,Z538⟩,⟨(R u84 Z1435 84),Z5502,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u111 Z2490 111),Z6492,(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3715,Z7825,Z3715,Z3715⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5005 u38 38),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u65 Z1694 65),(R Z5619 u50 50),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2885 56),Z6938,(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z4091⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4687 u50 50),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u84 (R u68 Z1006 68) 84),Z5317,(R u84 (R u68 Z1006 68) 84),(R u84 (R u68 Z1006 68) 84)⟩,⟨(R u71 Z2022 71),(R Z5796 u50 50),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3255,Z7172,Z3255,Z3255⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z4825 u76 76) u93 93),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u57 Z1242 57),(R Z5426 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6208,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3505,(R Z7448 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z621,Z4939,Z621,Z621⟩,⟨Z1554,(R (R Z5524 u93 93) u100 100),Z1554,Z1554⟩,⟨(R Z2608 u118 118),(R Z6562 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3789⟩,⟨⟨Z804,(R (R Z5032 u53 53) u117 117),Z804,Z804⟩,⟨Z1755,(R (R Z5643 u53 53) u117 117),Z1755,Z1755⟩,⟨(R u121 Z2953 121),Z6991,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R Z4240 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4743 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1072 u117 117),Z5344,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2095 57),(R Z5826 u50 50),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3322,(R Z7228 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z4845 u53 53) u76 76) u100 100) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1328,(R (R (R Z5450 u53 53) u100 100) u117 117),Z1328,Z1328⟩,⟨(R u111 Z2428 111),Z6300,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3579,(R Z7595 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4960 u50 50),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1601 u93 93),(R Z5559 u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2647,Z6710,Z2647,Z2647⟩,Z3881⟩,⟨⟨(R u65 Z851 65),(R Z5200 u22 22),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,(R (R (R (R Z5694 u50 50) u53 53) u100 100) u117 117),Z1805,Z1805⟩,⟨Z3018,Z7046,Z3018,Z3018⟩,(R (R Z4355 u53 53) u117 117)⟩⟩,⟨⟨⟨Z293,(R (R Z4783 u22 22) u76 76),Z293,Z293⟩,⟨(R u7 Z1137 7),(R Z5376 u50 50),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z5864 u53 53) u117 117),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3385,Z7299,Z3385,Z3385⟩⟩,⟨⟨Z485,(R Z4868 u76 76),Z485,Z485⟩,⟨Z1384,Z5476,Z1384,Z1384⟩,⟨(R u111 Z2451 111),(R Z6410 u28 28),(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3641,(R Z7736 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z703,(R Z4980 u38 38),Z703,Z703⟩,⟨Z1642,(R Z5588 u100 100),Z1642,Z1642⟩,⟨(R u84 Z2707 84),(R Z6907 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩,(R Z4021 u76 76)⟩,⟨⟨(R u84 Z901 84),(R (R Z5241 u22 22) u50 50),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R (R Z5728 u38 38) u53 53) u117 117),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z3056 121),Z7073,(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R Z4423 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27270 ok27270)
