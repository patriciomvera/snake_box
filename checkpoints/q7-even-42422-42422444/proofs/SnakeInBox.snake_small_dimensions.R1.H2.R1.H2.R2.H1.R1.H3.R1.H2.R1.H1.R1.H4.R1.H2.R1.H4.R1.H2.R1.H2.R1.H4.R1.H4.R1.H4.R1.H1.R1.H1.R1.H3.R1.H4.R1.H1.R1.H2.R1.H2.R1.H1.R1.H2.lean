import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s30262 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136348502523915) (lf 90117) (lf 90117)) (node (lf 11611185285) (lf 123156846313516) (lf 11611185285) (lf 11611185285)) (node (lf 13490495621) (lf 126458871365734) (lf 13490495621) (lf 13490495621)) (node (lf 132507192090855) (lf 828747003763834900) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1155085) (lf 864790088797028363) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 1008906383632285740) (lf 130303739125901) (lf 130303739125901)) (node (lf 129207314800843) (lf 1103473178237517846) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577650871) (lf 6272631660065350516762) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677893637) (lf 1035933476740448320) (lf 1677893637) (lf 1677893637)) (node (lf 12282388643) (lf 8855473082258443518004) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 738671705165299720) (lf 1777753) (lf 1777753)) (node (lf 3408153) (lf 101166881570864) (lf 3408153) (lf 3408153))) (node (node (lf 1302559) (lf 1117019160754192486) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 8633977051981774651456) (lf 12685058221) (lf 12685058221)) (node (lf 6912794663) (lf 12348801032) (lf 6912794663) (lf 6912794663)) (lf 3342663))) (node (node (node (lf 1204359) (lf 15033491480) (lf 1204359) (lf 1204359)) (node (lf 12282290339) (lf 1035927980323160118) (lf 12282290339) (lf 12282290339)) (node (lf 127007486189767) (lf 1080990369439416422) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584211025) (lf 7969741118750436147220) (lf 7584211025) (lf 7584211025))) (node (node (lf 385055) (lf 1080962875676033076) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 1035951071141085228) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 1103475378200330276) (lf 6375989323) (lf 6375989323)) (node (lf 17248936127) (lf 972878685319921696) (lf 17248936127) (lf 17248936127))) (node (node (lf 84023517438318590189256710) (lf 1117002667811340360) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424645268) (lf 9150485880549023481910) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136354476007638) (lf 855766396733407240) (lf 136354476007638) (lf 136354476007638)) (node (lf 3227943) (lf 7969885260326791331908) (lf 3227943) (lf 3227943))) (node (node (lf 12819095703) (lf 123156845395992) (lf 12819095703) (lf 12819095703)) (node (lf 1581121) (lf 8486529200181396406336) (lf 1581121) (lf 1581121)) (node (lf 7584145509) (lf 6051198665889813790732) (lf 7584145509) (lf 7584145509)) (lf 3539287))) (node (node (node (lf 2483134469) (lf 94568470110252) (lf 2483134469) (lf 2483134469)) (node (lf 12349472934) (lf 123158725361736) (lf 12349472934) (lf 12349472934)) (node (lf 48933703852103) (lf 134700106678280) (lf 48933703852103) (lf 48933703852103)) (node (lf 679987) (lf 891794095449096212) (lf 679987) (lf 679987))) (node (node (lf 1695919) (lf 1035927979182309430) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 123157382381620) (lf 1450033) (lf 1450033)) (node (lf 680003) (lf 1103500667370799146) (lf 680003) (lf 680003)) (node (lf 17248821441) (lf 6494019617145101828134) (lf 17248821441) (lf 17248821441))) (node (node (lf 48929945346057) (lf 125358956118027) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642841239) (lf 9150611981338590085174) (lf 105015642841239) (lf 105015642841239)) (node (lf 140752589619360) (lf 87966299193352) (lf 140752589619360) (lf 140752589619360)) (lf 3326257)) (node (node (lf 1008894837821505680) (lf 119859652853784) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115557105825) (lf 1035947774485250120) (lf 106115557105825) (lf 106115557105825)) (node (lf 1630363545429098538) (lf 6051225687487578062860) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3359083))) (node (node (node (lf 1630343) (lf 810742494416699403) (lf 1630343) (lf 1630343)) (node (lf 1053936882281627786) (lf 125359359230052) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 119310502125765) (lf 1103472078054785036) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023543) (lf 747680006884605974) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 125353654517818) (lf 1204243) (lf 1204243)) (node (lf 132504104607917) (lf 8855401024664405458996) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232641372183) (lf 1103490773510832196) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178765) (lf 891803991993270310) (lf 3178765) (lf 3178765))) (node (node (lf 711654513434574986) (lf 136354475368568) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 16711622839) (lf 125359358771258) (lf 16711622839) (lf 16711622839)) (node (lf 8634112179769926238370) (lf 792726996127137800) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3522875)) (node (node (lf 15235080355) (lf 125358956118040) (lf 15235080355) (lf 15235080355)) (node (lf 13624713411) (lf 8855491107652069310536) (lf 13624713411) (lf 13624713411)) (node (lf 1941739) (lf 8781415867995595816972) (lf 1941739) (lf 1941739)) (lf 3252619)))) (node (node (node (node (lf 155659) (lf 94567060045848) (lf 155659) (lf 155659)) (node (lf 15369281669) (lf 900818891990171700) (lf 15369281669) (lf 15369281669)) (node (lf 1630279) (lf 1035953273251348580) (lf 1630279) (lf 1630279)) (node (lf 16175194343) (lf 7969687075554907602964) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940485) (lf 963869285364187188) (lf 9731940485) (lf 9731940485)) (node (lf 130303739076749) (lf 8855301941074556616748) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906414733) (lf 1103486372377247766) (lf 15906414733) (lf 15906414733)) (node (lf 141303956054201) (lf 7010510430214329516058) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 99516339626131) (lf 1116998270033264704) (lf 99516339626131) (lf 99516339626131)) (node (lf 169328347856932) (lf 9150666023434607001652) (lf 169328347856932) (lf 169328347856932)) (node (lf 48934106505241) (lf 855765297221763080) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195163) (lf 891817192172601406) (lf 3195163) (lf 3195163))) (node (node (lf 6375612447) (lf 1117021359777448042) (lf 6375612447) (lf 6375612447)) (node (lf 1564735) (lf 1008923977160769600) (lf 1564735) (lf 1564735)) (node (lf 131407143526567) (lf 891820483057057800) (lf 131407143526567) (lf 131407143526567)) (lf 3178833))) (node (node (node (lf 1335435) (lf 125353654517784) (lf 1335435) (lf 1335435)) (node (lf 15503646887) (lf 14631010362) (lf 15503646887) (lf 15503646887)) (node (lf 127008023044291) (lf 1117024664016584816) (lf 127008023044291) (lf 127008023044291)) (node (lf 132507192107185) (lf 7969759133148945661972) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1187975) (lf 1116991671687872523) (lf 1187975) (lf 1187975)) (node (lf 7449468967) (lf 8486529189186280128556) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 1103490771363348516) (lf 7449862223) (lf 7449862223)) (node (lf 17181884606) (lf 6272640672762163413028) (lf 17181884606) (lf 17181884606))) (node (node (lf 118209782145171) (lf 1026938372113596502) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437260579116744491030) (lf 123159933534262) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14698561738) (lf 972859988789870600) (lf 14698561738) (lf 14698561738)) (lf 3162411)) (node (node (lf 35736342700049) (lf 123157382332440) (lf 35736342700049) (lf 35736342700049)) (node (lf 1441187619047604256) (lf 9150620994035402981440) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7584145481) (lf 828743704692031500) (lf 7584145481) (lf 7584145481)) (lf 3277151))) (node (node (node (lf 13221601413) (lf 100066028216374) (lf 13221601413) (lf 13221601413)) (node (lf 32438613270563) (lf 1080973872201597000) (lf 32438613270563) (lf 32438613270563)) (node (lf 48933166964745) (lf 134701314785288) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007251) (lf 6125039690877872898070) (lf 2007251) (lf 2007251))) (node (node (lf 3288473613) (lf 1116992772206690358) (lf 3288473613) (lf 3288473613)) (node (lf 11216124835161333678096) (lf 1008911881727377460) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14698569923) (lf 1103490772168654896) (lf 14698569923) (lf 14698569923)) (node (lf 3318163) (lf 828759099599880230) (lf 3318163) (lf 3318163))) (node (node (lf 10330573015638421454868) (lf 131956026171504) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 135801968320663) (lf 1080969471201902650) (lf 135801968320663) (lf 135801968320663)) (node (lf 7181492323) (lf 792723697592205320) (lf 7181492323) (lf 7181492323)) (lf 3424565)) (node (node (lf 1335331) (lf 119860189790232) (lf 1335331) (lf 1335331)) (node (lf 141300197630113) (lf 1026943873765376072) (lf 141300197630113) (lf 141300197630113)) (node (lf 130307900137643) (lf 7010501415318493364236) (lf 130307900137643) (lf 130307900137643)) (lf 3539307))) (node (node (node (lf 9740205138888510980100) (lf 94561892663307) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 136354475507832) (lf 26941055131661) (lf 26941055131661)) (node (lf 14497161414) (lf 1103490769752735756) (lf 14497161414) (lf 14497161414)) (node (lf 7986798679) (lf 7969786155846221561878) (lf 7986798679) (lf 7986798679))) (node (node (lf 10134659219) (lf 131948912001035) (lf 10134659219) (lf 10134659219)) (node (lf 16174686353) (lf 1080983769416859700) (lf 16174686353) (lf 16174686353)) (node (lf 119311441748119) (lf 1103512763877933126) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162383) (lf 7453277332776530870314) (lf 3162383) (lf 3162383))) (node (node (lf 88521223397517) (lf 1080989263955099748) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711688377) (lf 136354475212858) (lf 16711688377) (lf 16711688377)) (node (lf 125909316706469) (lf 909820588183601160) (lf 125909316706469) (lf 125909316706469)) (lf 3350935)) (node (node (lf 1351717) (lf 126458870415384) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 1026940576170016854) (lf 14161600707) (lf 14161600707)) (node (lf 16175177901) (lf 101164465651724) (lf 16175177901) (lf 16175177901)) (lf 3449251)))) (node (node (node (node (lf 548883) (lf 100064618266648) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 1035926880811532340) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 1117019166055792742) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411994831) (lf 7010483405318030360596) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10537246853) (lf 123157383045172) (lf 10537246853) (lf 10537246853)) (node (lf 8707709976289488486540) (lf 8412616112101741101100) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 129755929673868) (lf 1103472079396962336) (lf 129755929673868) (lf 129755929673868)) (node (lf 1153058410180837560) (lf 972878684917268506) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 98966516703378) (lf 119860190339144) (lf 98966516703378) (lf 98966516703378)) (node (lf 99517816152213) (lf 1008911881861595190) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901657) (lf 972858889278226440) (lf 8120901657) (lf 8120901657)) (node (lf 3326235) (lf 972885284000301124) (lf 3326235) (lf 3326235))) (node (node (lf 4228112407) (lf 109961632350232) (lf 4228112407) (lf 4228112407)) (node (lf 11732417495893667069982) (lf 1035947773948379200) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 131407143297191) (lf 108857020432392) (lf 131407143297191) (lf 131407143297191)) (lf 3293521))) (node (node (node (lf 1597603) (lf 128649974185995) (lf 1597603) (lf 1597603)) (node (lf 11879637157) (lf 119859653607488) (lf 11879637157) (lf 11879637157)) (node (lf 8486466154191170060422) (lf 8855491123045232099428) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507124990128) (lf 882806691967041556) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1302667) (lf 900819990092513334) (lf 1302667) (lf 1302667)) (node (lf 12819243183) (lf 8855473077860397006892) (lf 12819243183) (lf 12819243183)) (node (lf 62127843434569) (lf 1103478676869480486) (lf 62127843434569) (lf 62127843434569)) (node (lf 2105585) (lf 7010528450110397169700) (lf 2105585) (lf 2105585))) (node (node (lf 963870385950048390) (lf 1080981567373705302) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11437512784544503480342) (lf 1117012566570106934) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 120410617757850) (lf 765696601867108360) (lf 120410617757850) (lf 120410617757850)) (lf 3375405)) (node (node (lf 106113677910173) (lf 963870381587218456) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691421857) (lf 1008923977697640520) (lf 106115691421857) (lf 106115691421857)) (node (lf 8121000009) (lf 7453151215494289850380) (lf 8121000009) (lf 8121000009)) (lf 3391845))) (node (node (node (lf 882795696851353733) (lf 117658214260822) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 90067113590792198824411146) (lf 1026938373254447190) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120437257) (lf 134702925594632) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023603) (lf 720658410059857942) (lf 2023603) (lf 2023603))) (node (node (lf 5435957257) (lf 109960223064122) (lf 5435957257) (lf 5435957257)) (node (lf 132503030849709) (lf 7896107282434980642868) (lf 132503030849709) (lf 132503030849709)) (node (lf 729157) (lf 1103512762401538096) (lf 729157) (lf 729157)) (node (lf 3547567) (lf 909828290939273254) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 136354072715384) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 1026930672914726970) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772459235) (lf 792724797103849480) (lf 15772459235) (lf 15772459235)) (lf 3359031)) (node (node (lf 3422871587) (lf 1080973869248479256) (lf 3422871587) (lf 3422871587)) (node (lf 9445602264933595480224) (lf 1117015866312949832) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 129207851638955) (lf 7010510422517748121612) (lf 129207851638955) (lf 129207851638955)) (lf 3309935))) (node (node (node (lf 106507) (lf 963864887586111532) (lf 106507) (lf 106507)) (node (lf 1351106279510458380) (lf 1080990364876013670) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1486246156383641610) (lf 1103472078591655956) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 16712130791) (lf 101165136740374) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403111059) (lf 136348770959418) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 1053965470187470900) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 747674506507681800) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293455) (lf 7305766430581369323562) (lf 3293455) (lf 3293455))) (node (node (lf 103914654638229) (lf 1117018059967332363) (lf 103914654638229) (lf 103914654638229)) (node (lf 34638576050203) (lf 1080990361923141690) (lf 34638576050203) (lf 34638576050203)) (node (lf 9003074083391570215076) (lf 855780690384781320) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522881)) (node (node (lf 10773348927598900822020) (lf 1035953265466703896) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8338874188302428700867) (lf 1026943874704900182) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1957999) (lf 6272568606372032331796) (lf 1957999) (lf 1957999)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 105557411430411) (lf 1138821) (lf 1138821)) (node (lf 10846928735012479320070) (lf 900819991501799478) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 113812943986883) (lf 1053967672163516516) (lf 113812943986883) (lf 113812943986883)) (node (lf 16040911055) (lf 6493992585651732906004) (lf 16040911055) (lf 16040911055))) (node (node (lf 253969) (lf 1035926879402246196) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 123159933452332) (lf 3288719403) (lf 3288719403)) (node (lf 5436465223) (lf 134702523744288) (lf 5436465223) (lf 5436465223)) (node (lf 2007277) (lf 747685504442744864) (lf 2007277) (lf 2007277))) (node (node (lf 30238650343447) (lf 1035937874518523976) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424759972) (lf 1008916279908171830) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136903762043081) (lf 747680004065902600) (lf 136903762043081) (lf 136903762043081)) (node (lf 3195173) (lf 108863999950918) (lf 3195173) (lf 3195173))) (node (node (lf 10805829783) (lf 126454307012632) (lf 10805829783) (lf 10805829783)) (node (lf 12953575583) (lf 1035951072483262528) (lf 12953575583) (lf 12953575583)) (node (lf 1071983720075411622) (lf 118753162035208) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3473749))) (node (node (node (lf 1409359877) (lf 136348502523928) (lf 1409359877) (lf 1409359877)) (node (lf 101166882275492) (lf 1080969474155085888) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535120453701) (lf 9150639029324633423974) (lf 44535120453701) (lf 44535120453701)) (node (lf 974947) (lf 972878684514615316) (lf 974947) (lf 974947))) (node (node (lf 1433735) (lf 123157517262902) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 1008906384169156660) (lf 16040452267) (lf 16040452267)) (node (lf 12396716465226540187664) (lf 1103512761730449446) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 17249018081) (lf 8781415881189735350308) (lf 17249018081) (lf 17249018081))) (node (node (lf 13745439023113) (lf 1117010364661170262) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091751) (lf 1080987068085960758) (lf 105015777091751) (lf 105015777091751)) (node (lf 1576312102153994270) (lf 909811792090447880) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3178801)) (node (node (lf 123705863938193) (lf 1116992771199516696) (lf 123705863938193) (lf 123705863938193)) (node (lf 141300197744817) (lf 8855401035659521736776) (lf 141300197744817) (lf 141300197744817)) (node (lf 1621361844068073544) (lf 8781316788803793485836) (lf 1621361844068073544) (lf 1621361844068073544)) (lf 3178857))) (node (node (node (lf 319495) (lf 126454307012619) (lf 319495) (lf 319495)) (node (lf 129204227498147) (lf 125358956576868) (lf 129204227498147) (lf 129204227498147)) (node (lf 5973352521) (lf 16442327048) (lf 5973352521) (lf 5973352521)) (node (lf 1108019663920054450) (lf 7969732112650693017622) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10805715085) (lf 15033491514) (lf 10805715085) (lf 10805715085)) (node (lf 12953460909) (lf 8486403092794760036404) (lf 12953460909) (lf 12953460909)) (node (lf 1761367) (lf 134704671424600) (lf 1761367) (lf 1761367)) (node (lf 3227913) (lf 1071957877524906022) (lf 3227913) (lf 3227913))) (node (node (lf 10404224882845061103626) (lf 128657893941354) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12416639157) (lf 15034171450) (lf 12416639157) (lf 12416639157)) (node (lf 15504007363) (lf 891803990382395400) (lf 15504007363) (lf 15504007363)) (lf 3359035)) (node (node (lf 12013838499) (lf 1035945568885194776) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 9150611991234194735176) (lf 4765294659) (lf 4765294659)) (node (lf 1062978719843958954) (lf 7010528436916257636364) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3391859))) (node (node (node (lf 1155211) (lf 1116987273641295883) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 1117024659453182064) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698504387) (lf 1103500665894404116) (lf 14698504387) (lf 14698504387)) (node (lf 2023639) (lf 7969849206241004863510) (lf 2023639) (lf 2023639))) (node (node (lf 14161240211) (lf 1026926277217255488) (lf 14161240211) (lf 14161240211)) (node (lf 92484965266054652776169490) (lf 8634103146174271488052) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1108004270019068054) (lf 891789696731021320) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3227927) (lf 8781541985277836836906) (lf 3227927) (lf 3227927))) (node (node (lf 846764701413228692) (lf 1080990363466727526) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1414162721943142426) (lf 981894682815037504) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6913024039) (lf 107764488110088) (lf 6913024039) (lf 6913024039)) (lf 3211591)) (node (node (lf 99517413499043) (lf 1080992560946429976) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490495683) (lf 8855464093750886432854) (lf 13490495683) (lf 13490495683)) (node (lf 110620845065368920025317422) (lf 7305586274501646270484) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 10470088715))))) (node (node (node (node (node (lf 155653) (lf 10470088728) (lf 155653) (lf 155653)) (node (lf 15369347237) (lf 1026915283510263852) (lf 15369347237) (lf 15369347237)) (node (lf 125907571875973) (lf 128657894621290) (lf 125907571875973) (lf 125907571875973)) (node (lf 16175194347) (lf 7010456383720266088468) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887652990688889487364) (lf 900818890580885556) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390243469) (lf 123156845510700) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314768067) (lf 1103475377260806166) (lf 129207314768067) (lf 129207314768067)) (node (lf 2039929) (lf 6493992588950267789338) (lf 2039929) (lf 2039929))) (node (node (lf 3556974613) (lf 1080969472745799744) (lf 3556974613) (lf 3556974613)) (node (lf 12282388627) (lf 9150620987438333214772) (lf 12282388627) (lf 12282388627)) (node (lf 5973401673) (lf 765693303332175880) (lf 5973401673) (lf 5973401673)) (node (lf 3490073) (lf 7305766433879904206896) (lf 3490073) (lf 3490073))) (node (node (lf 2214846491) (lf 1080992560946429963) (lf 2214846491) (lf 2214846491)) (node (lf 12685058205) (lf 8855337980866691924032) (lf 12685058205) (lf 12685058205)) (node (lf 56631493189671) (lf 891817184522125320) (lf 56631493189671) (lf 56631493189671)) (lf 3162443))) (node (node (node (lf 1335431) (lf 15033524248) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 1080963976596946998) (lf 15503515811) (lf 15503515811)) (node (lf 127008023060679) (lf 1117019166458445926) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584210993) (lf 747678908312502292) (lf 7584210993) (lf 7584210993))) (node (node (lf 647215) (lf 1080962874132037643) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 1053965469650599980) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 1103478676735262756) (lf 7449731147) (lf 7449731147)) (node (lf 16577847487) (lf 101165807943712) (lf 16577847487) (lf 16577847487))) (node (node (lf 84023517546408279781031942) (lf 1117002668079775816) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 8486466144289054965814) (lf 1499191) (lf 1499191)) (node (lf 136354006221000) (lf 891795194289242120) (lf 136354006221000) (lf 136354006221000)) (node (lf 3260711) (lf 972885277557784644) (lf 3260711) (lf 3260711))) (node (node (lf 855771900802187414) (lf 1080958476085461016) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 35738356162593) (lf 8855464081656258527296) (lf 35738356162593) (lf 35738356162593)) (node (lf 8121016421) (lf 6124985642184786214924) (lf 8121016421) (lf 8121016421)) (lf 3162463))) (node (node (node (lf 4630618117) (lf 98966516588596) (lf 4630618117) (lf 4630618117)) (node (lf 12349472932) (lf 1026930676673052744) (lf 12349472932) (lf 12349472932)) (node (lf 5436416071) (lf 134700240912392) (lf 5436416071) (lf 5436416071)) (node (lf 1666396739890462770) (lf 7969885233938512265236) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7600842271574581133446) (lf 1080963975187660854) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62126769446957) (lf 1035926877187293236) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698602707) (lf 134702523875376) (lf 14698602707) (lf 14698602707)) (node (lf 3187075) (lf 828755801064947750) (lf 3187075) (lf 3187075))) (node (node (lf 18143619751945) (lf 125358956437604) (lf 18143619751945) (lf 18143619751945)) (node (lf 100617327796375) (lf 8855473083357955145782) (lf 100617327796375) (lf 100617327796375)) (node (lf 1859683) (lf 972865486348091400) (lf 1859683) (lf 1859683)) (lf 3195187)) (node (node (lf 1008911880453079196) (lf 123158187737112) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115288670369) (lf 1053962172994764872) (lf 106115288670369) (lf 106115288670369)) (node (lf 1630363545428901930) (lf 6272586616372495335436) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3391851))) (node (node (node (lf 40133852209157) (lf 810742500255236140) (lf 40133852209157) (lf 40133852209157)) (node (lf 1053937981793255562) (lf 126458870857830) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 118760746303684) (lf 1103475376589717516) (lf 118760746303684) (lf 118760746303684)) (node (lf 8121147495) (lf 7969741119849947774998) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 126450682773515) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833297) (lf 123159933517876) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038939215151126) (lf 134703328395332) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195149) (lf 91265773994022) (lf 3195149) (lf 3195149))) (node (node (lf 981871590655615114) (lf 1035953267681312868) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12953526453) (lf 126458870415418) (lf 12953526453) (lf 12953526453)) (node (lf 1876069) (lf 101166478606344) (lf 1876069) (lf 1876069)) (lf 3211583)) (node (node (lf 12013887651) (lf 131956025983000) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 9150639012831959007304) (lf 14161584323) (lf 14161584323)) (node (lf 15906726061) (lf 828759097855049740) (lf 15906726061) (lf 15906726061)) (lf 3375481)))) (node (node (node (node (lf 286731) (lf 94560952975371) (lf 286731) (lf 286731)) (node (lf 99517413499013) (lf 119858848301108) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687899719) (lf 1080989269525135460) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175194319) (lf 6125039689778361270292) (lf 16175194319) (lf 16175194319))) (node (node (lf 95118293082253) (lf 119858847449099) (lf 95118293082253) (lf 95118293082253)) (node (lf 6936768500368374268044) (lf 7896107278036934131756) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15839346884) (lf 1103490770423824406) (lf 15839346884) (lf 15839346884)) (node (lf 1153058410315284696) (lf 6494019610548032061466) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 99516339626117) (lf 963880280480464968) (lf 99516339626117) (lf 99516339626117)) (node (lf 169328347856916) (lf 119858981716022) (lf 169328347856916) (lf 169328347856916)) (node (lf 66526426882073) (lf 882786895388639240) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244315) (lf 972881985465417790) (lf 3244315) (lf 3244315))) (node (node (lf 2080595991) (lf 1117024657037197319) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244535) (lf 8855401031261475225664) (lf 35738356244535) (lf 35738356244535)) (node (lf 127008828350631) (lf 107757508788232) (lf 127008828350631) (lf 127008828350631)) (lf 3211601))) (node (node (node (lf 1597579) (lf 126452897726488) (lf 1597579) (lf 1597579)) (node (lf 127005875298467) (lf 15033663546) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023109831) (lf 8634112179761805312100) (lf 127008023109831) (lf 127008023109831)) (node (lf 141303419363505) (lf 828759098391920660) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1302673) (lf 1116991672963498036) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 8634103141776224976940) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 134701180911652) (lf 13893198023) (lf 13893198023)) (node (lf 17181819070) (lf 828753601907441700) (lf 17181819070) (lf 17181819070))) (node (node (lf 118209782210711) (lf 1035945571099918422) (lf 118209782210711) (lf 118209782210711)) (node (lf 11437512784544503578662) (lf 1026940574022533174) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698561690) (lf 82469680496648) (lf 14698561690) (lf 14698561690)) (lf 3195179)) (node (node (lf 10625612834976808763408) (lf 1053941275965161496) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 175926222913568) (lf 8855491103254022799424) (lf 175926222913568) (lf 175926222913568)) (node (lf 8121016393) (lf 7010429357724455305228) (lf 8121016393) (lf 8121016393)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 10469457931) (lf 11074183301) (lf 11074183301)) (node (lf 58827831877675) (lf 1117002669220626504) (lf 58827831877675) (lf 58827831877675)) (node (lf 4899528713) (lf 134701583253512) (lf 4899528713) (lf 4899528713)) (node (lf 2007219) (lf 828750302432985110) (lf 2007219) (lf 2007219))) (node (node (lf 5435957261) (lf 1116992771199516683) (lf 5435957261) (lf 5435957261)) (node (lf 11216124835161333661712) (lf 8412580087702768582708) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14698569875) (lf 134701986218032) (lf 14698569875) (lf 14698569875)) (node (lf 3350935) (lf 855785095410728998) (lf 3350935) (lf 3350935))) (node (node (lf 10330573011789929414664) (lf 131956026204272) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 7010591510958326464662) (lf 963880277192015930) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6913024067) (lf 855774093314916360) (lf 6913024067) (lf 6913024067)) (lf 3473717)) (node (node (lf 2617548835) (lf 123158724673560) (lf 2617548835) (lf 2617548835)) (node (lf 7121298999747529801888) (lf 1035951073020133448) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407411962059) (lf 7969732107153134878732) (lf 131407411962059) (lf 131407411962059)) (lf 3162479))) (node (node (node (lf 9740205143286557491204) (lf 94567328596012) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 24741897609229) (lf 1035953269090599012) (lf 24741897609229) (lf 24741897609229)) (node (lf 14497161412) (lf 134699570298892) (lf 14497161412) (lf 14497161412)) (node (lf 7986798647) (lf 855785094336987158) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094675) (lf 131950724382778) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607889) (lf 1117012566435889204) (lf 132504104607889) (lf 132504104607889)) (node (lf 135804250415303) (lf 134706147213392) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211535) (lf 7969786166841337839658) (lf 3211535) (lf 3211535))) (node (node (lf 103914654638235) (lf 1080989262411497483) (lf 103914654638235) (lf 103914654638235)) (node (lf 1116998273120780468) (lf 1035953265466703930) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1099008066820260036) (lf 93463857414152) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3375425)) (node (node (lf 55528894275619) (lf 128657893703704) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235342531) (lf 1035947775424774230) (lf 15235342531) (lf 15235342531)) (node (lf 1941733) (lf 891789697402585100) (lf 1941733) (lf 1941733)) (lf 3506553)))) (node (node (node (node (lf 548899) (lf 9060171800) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 1053941279321047092) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 1117021365079048298) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411994799) (lf 7969714097152671875092) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11610988677) (lf 1026919680147488820) (lf 11610988677) (lf 11610988677)) (node (lf 8707709974640019669132) (lf 8486403088396713525292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15839297676) (lf 1103473178908606496) (lf 15839297676) (lf 15839297676)) (node (lf 2105589) (lf 6125057710773940551712) (lf 2105589) (lf 2105589))) (node (node (lf 98966046916740) (lf 123158725189704) (lf 98966046916740) (lf 98966046916740)) (node (lf 103916265447589) (lf 8855301946572114755638) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426767385) (lf 81370168852488) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178785) (lf 107764488323140) (lf 3178785) (lf 3178785))) (node (node (lf 6375596055) (lf 14631010328) (lf 6375596055) (lf 6375596055)) (node (lf 11732412989545260630046) (lf 1080983770222166080) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 135805189808295) (lf 972886377069330440) (lf 135805189808295) (lf 135805189808295)) (lf 3342673))) (node (node (node (lf 7158066364012550996100) (lf 131950455947288) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416508069) (lf 123158188490816) (lf 12416508069) (lf 12416508069)) (node (lf 8486466157489772093574) (lf 9150639028225121796196) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1153054011731837104) (lf 891813891221798932) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1433739) (lf 900819990360948790) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 9150620983040286703660) (lf 16040468655) (lf 16040468655)) (node (lf 1513254010252492816) (lf 134702523793446) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2105569) (lf 7305676355290286866468) (lf 2105569) (lf 2105569))) (node (node (lf 963870386419851398) (lf 1080981567642140758) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015777091763) (lf 1026943872557416502) (lf 105015777091763) (lf 105015777091763)) (node (lf 1576312102153994270) (lf 792718200033984520) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3440941)) (node (node (lf 123705863954589) (lf 123157516566552) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691389105) (lf 8412679177889687191624) (lf 106115691389105) (lf 106115691389105)) (node (lf 8121098313) (lf 666609716033650700) (lf 8121098313) (lf 8121098313)) (lf 3424613))) (node (node (node (lf 1105927) (lf 14631010315) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 1080981568782991446) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5973286981) (lf 134703328296968) (lf 5973286981) (lf 5973286981)) (node (lf 1859795) (lf 6125057705276382412822) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 109960491499578) (lf 3288604689) (lf 3288604689)) (node (lf 12953460911) (lf 981894682009731124) (lf 12953460911) (lf 12953460911)) (node (lf 729109) (lf 134703463465030) (lf 729109) (lf 729109)) (node (lf 3383707) (lf 101166210482214) (lf 3383707) (lf 3383707))) (node (node (lf 10404224882845061103626) (lf 125359359058020) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9076653869361651826838) (lf 1035937872303685690) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15369789635) (lf 101166210138120) (lf 15369789635) (lf 15369789635)) (lf 3408183)) (node (node (lf 6644097059) (lf 1117002666804314136) (lf 6644097059) (lf 6644097059)) (node (lf 9445602264933327044768) (lf 8486529204579442917448) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1071986469458690250) (lf 7305658327697637818380) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3342703))) (node (node (node (lf 221195) (lf 123156846174252) (lf 221195) (lf 221195)) (node (lf 1351104630041640972) (lf 1117019161895043174) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12175328513094792527882) (lf 1103478675661520916) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712130775) (lf 972878684648833046) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013723795) (lf 900825487650652224) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 1080987067951743028) (lf 3959857203) (lf 3959857203)) (node (lf 135804116066455) (lf 765688905285599240) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326223) (lf 7453340383171314171946) (lf 3326223) (lf 3326223))) (node (node (lf 103914654638221) (lf 1117018061242564708) (lf 103914654638221) (lf 103914654638221)) (node (lf 1414164371814629418) (lf 1117019159478976570) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1099008066820014244) (lf 891809487940616200) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3547567)) (node (node (lf 11611185315) (lf 1080989262411497496) (lf 11611185315) (lf 11611185315)) (node (lf 1613893) (lf 1080987070233444438) (lf 1613893) (lf 1613893)) (node (lf 62129856929895) (lf 6493929535256949604372) (lf 62129856929895) (lf 62129856929895)) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 109960223064088) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 119858982518838) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118210990497987) (lf 1080989269927788644) (lf 118210990497987) (lf 118210990497987)) (node (lf 16040911023) (lf 828752501322055700) (lf 16040911023) (lf 16040911023))) (node (node (lf 385041) (lf 1053941277911760948) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 1080983768879988780) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 1103486373048336416) (lf 6376005711) (lf 6376005711)) (node (lf 2007229) (lf 855785095008075808) (lf 2007229) (lf 2007229))) (node (node (lf 47830836387863) (lf 1035937874786959432) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424759956) (lf 8412616117599299239990) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136904298930377) (lf 765694402843820040) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227941) (lf 1071965575314260038) (lf 3227941) (lf 3227941))) (node (node (lf 12819112095) (lf 131951865233432) (lf 12819112095) (lf 12819112095)) (node (lf 12819292335) (lf 1053965470992777280) (lf 12819292335) (lf 12819292335)) (node (lf 1108012517094375590) (lf 5534689831825006821388) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3490133))) (node (node (node (lf 2483101701) (lf 136347495104523) (lf 2483101701) (lf 2483101701)) (node (lf 101166882275492) (lf 1116998271174115392) (lf 101166882275492) (lf 101166882275492)) (node (lf 48933166964805) (lf 9150666050922397696102) (lf 48933166964805) (lf 48933166964805)) (node (lf 974899) (lf 101165002637332) (lf 974899) (lf 974899))) (node (node (lf 1695879) (lf 1026920777309929483) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 8486322028001467220020) (lf 12819226791) (lf 12819226791)) (node (lf 1513271052884049936) (lf 1103478677137915946) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 17249018049) (lf 7010555471708161441828) (lf 17249018049) (lf 17249018049))) (node (node (lf 48929945346069) (lf 15034171527) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015777091735) (lf 1117015865104990262) (lf 105015777091735) (lf 105015777091735)) (node (lf 141302345441441) (lf 747685501624123400) (lf 141302345441441) (lf 141302345441441)) (lf 3211569)) (node (node (lf 123708011454621) (lf 15032860696) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197744801) (lf 9150548940839411433544) (lf 141300197744801) (lf 141300197744801)) (node (lf 1925227) (lf 6272568601973985820684) (lf 1925227) (lf 1925227)) (lf 3228009))) (node (node (node (lf 581639) (lf 136349911933048) (lf 581639) (lf 581639)) (node (lf 783720904639398026) (lf 126458468204646) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48933703852041) (lf 134704670638088) (lf 48933703852041) (lf 48933703852041)) (node (lf 2040053) (lf 828753600967917590) (lf 2040053) (lf 2040053))) (node (node (lf 11879456909) (lf 15033524282) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 8633977045384704884788) (lf 11879686289) (lf 11879686289)) (node (lf 52232775720983) (lf 16443179102) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260681) (lf 7305766428382346068006) (lf 3260681) (lf 3260681))) (node (node (lf 120407194837147) (lf 128657893974122) (lf 120407194837147) (lf 120407194837147)) (node (lf 136901614297269) (lf 125358956118074) (lf 136901614297269) (lf 136901614297269)) (node (lf 15504007331) (lf 909818389160312840) (lf 15504007331) (lf 15504007331)) (lf 3391803)) (node (node (lf 15235063971) (lf 1080981565829988376) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 8634112164368642523208) (lf 5033730115) (lf 5033730115)) (node (lf 1071985919098699946) (lf 7305676342096147333132) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3424627))) (node (node (node (lf 1269899) (lf 1116987274916986924) (lf 1269899) (lf 1269899)) (node (lf 130304007577771) (lf 7379508371979579588652) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772246211) (lf 1103466581167652886) (lf 15772246211) (lf 15772246211)) (node (lf 2023607) (lf 891795194960723990) (lf 2023607) (lf 2023607))) (node (node (lf 7748434236364146507923) (lf 1026926274868150283) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 8855464075059188760628) (lf 12282405043) (lf 12282405043)) (node (lf 9076770979996205891734) (lf 76971182751752) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277079) (lf 8781559999676346351658) (lf 3277079) (lf 3277079))) (node (node (lf 846764701413228684) (lf 1080990363735162982) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953559221) (lf 1008916280579260480) (lf 12953559221) (lf 12953559221)) (node (lf 7449927751) (lf 108863999754248) (lf 7449927751) (lf 7449927751)) (lf 3227975)) (node (node (lf 125905692565667) (lf 1117021358502264856) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571876035) (lf 8855473100950141190230) (lf 125907571876035) (lf 125907571876035)) (node (lf 13503521126143666798638) (lf 675621313334919188) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 100064618266635))))) (node (node (node (node (node (lf 286725) (lf 10469179403) (lf 286725) (lf 286725)) (node (lf 12148056197) (lf 1080958479038808108) (lf 12148056197) (lf 12148056197)) (node (lf 15369543813) (lf 131956429504624) (lf 15369543813) (lf 15369543813)) (node (lf 132507192090831) (lf 7305604288900155785236) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1206973497100812292) (lf 900818886352863243) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 130304007577741) (lf 7379562415175108132908) (lf 130304007577741) (lf 130304007577741)) (node (lf 8634058124478159274122) (lf 1103478675795738646) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 206716307161176) (lf 6272640667264605274138) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 3556941829) (lf 1080969473014235200) (lf 3556941829) (lf 3556941829)) (node (lf 819754100241744018) (lf 8855491096656953032756) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 8120901719) (lf 792714901499052040) (lf 8120901719) (lf 8120901719)) (node (lf 3522841) (lf 7453340386469849055280) (lf 3522841) (lf 3522841))) (node (node (lf 2214846487) (lf 1117021359509012586) (lf 2214846487) (lf 2214846487)) (node (lf 12684992669) (lf 9150485886046581620800) (lf 12684992669) (lf 12684992669)) (node (lf 61029808136231) (lf 909831583300042760) (lf 61029808136231) (lf 61029808136231)) (lf 3195211))) (node (node (node (lf 1597575) (lf 125353386082328) (lf 1597575) (lf 1597575)) (node (lf 12282355879) (lf 1116992773615976502) (lf 12282355879) (lf 12282355879)) (node (lf 118211393151171) (lf 1080992568462671978) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129856716849) (lf 6494019607249497178132) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81605370723245044590002182) (lf 1080962875944468532) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 1080987067414872108) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 134702523777060) (lf 6375989319) (lf 6375989319)) (node (lf 17181884654) (lf 7305766425083811184672) (lf 17181884654) (lf 17181884654))) (node (node (lf 100615985488019) (lf 123159664713814) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638307680295) (lf 8855401025763917086774) (lf 34638307680295) (lf 34638307680295)) (node (lf 136354476007624) (lf 909809593067159560) (lf 136354476007624) (lf 136354476007624)) (node (lf 3309863) (lf 972886377069412422) (lf 3309863) (lf 3309863))) (node (node (lf 1318945) (lf 1116987273641295896) (lf 1318945) (lf 1318945)) (node (lf 175926223028272) (lf 9150611986836148224064) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040457) (lf 6272559594774731063308) (lf 6913040457) (lf 6913040457)) (lf 3211615))) (node (node (node (lf 10000375941) (lf 98966515908619) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 1035937875927810120) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 134700912082952) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023669) (lf 972858889278717972) (lf 2023669) (lf 2023669))) (node (node (lf 1187857) (lf 1080963973643681803) (lf 1187857) (lf 1187857)) (node (lf 11215908654132681342992) (lf 7379562419573154644020) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134467) (lf 1103486374122078256) (lf 14430134467) (lf 14430134467)) (node (lf 3195139) (lf 7010528451209908797478) (lf 3195139) (lf 3195139))) (node (node (lf 48929945329673) (lf 126458468032614) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015642742935) (lf 9150620988537844842550) (lf 105015642742935) (lf 105015642742935)) (node (lf 6913040483) (lf 747687700647411720) (lf 6913040483) (lf 6913040483)) (lf 3375413)) (node (node (lf 1008911880453079184) (lf 1116998268757737496) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 141300197695665) (lf 1080983770759037000) (lf 141300197695665) (lf 141300197695665)) (node (lf 1630361895557480490) (lf 6493947545257412608012) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3441003))) (node (node (node (lf 9739988966106397196292) (lf 819749699241558060) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 128657894113386) (lf 1417261) (lf 1417261)) (node (lf 13490503876) (lf 1103478675124649996) (lf 13490503876) (lf 13490503876)) (node (lf 8121147479) (lf 6494019608349008805910) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 126453166161978) (lf 1812111379) (lf 1812111379)) (node (lf 12953460881) (lf 1026940573888315444) (lf 12953460881) (lf 12953460881)) (node (lf 103367511405016791359471638) (lf 134703462613062) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260685) (lf 7010555475006696325162) (lf 3260685) (lf 3260685))) (node (node (lf 981871590588432522) (lf 1035953265466703883) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 136902151184565) (lf 128657893703738) (lf 136902151184565) (lf 136902151184565)) (node (lf 6778560549) (lf 855777391849848840) (lf 6778560549) (lf 6778560549)) (lf 3244351)) (node (node (lf 15235113123) (lf 136354072559640) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 9150666034429723279432) (lf 15235326147) (lf 15235326147)) (node (lf 16175177957) (lf 7010555458514021908492) (lf 16175177957) (lf 16175177957)) (lf 3408249)))) (node (node (node (node (lf 548875) (lf 94567328481304) (lf 548875) (lf 548875)) (node (lf 125906229502117) (lf 123157383184436) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687883331) (lf 1117018066544164964) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175194287) (lf 6272613642368306118676) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537279629) (lf 123157383012404) (lf 10537279629) (lf 10537279629)) (node (lf 8707709976289488486564) (lf 981894681472860204) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13557596300) (lf 1103492969447112726) (lf 13557596300) (lf 13557596300)) (node (lf 1153058410315284664) (lf 7010528444612839030810) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 810733704834072708) (lf 963880280748900424) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1387137825643986964) (lf 123157516599350) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8120901705) (lf 891794094777597960) (lf 8120901705) (lf 8120901705)) (node (lf 3277083) (lf 891820490707484740) (lf 3277083) (lf 3277083))) (node (node (lf 4228112411) (lf 1117024658043895920) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244511) (lf 123159933616192) (lf 35738356244511) (lf 35738356244511)) (node (lf 135805726941383) (lf 972885277557686280) (lf 135805726941383) (lf 135805726941383)) (lf 3244369))) (node (node (node (lf 1335443) (lf 126453166161944) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 131951865233466) (lf 127005875364007) (lf 127005875364007)) (node (lf 7896134315035445444742) (lf 8855473108646722584676) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 140753663541484) (lf 7969786154746709934100) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1433745) (lf 100064886734902) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 8855464070661142249516) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 1103500666968145956) (lf 16040714443) (lf 16040714443)) (node (lf 16510730430) (lf 7010510435711887654948) (lf 16510730430) (lf 16510730430))) (node (node (lf 819742003734659206) (lf 1035945568885194763) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11437512784544503578646) (lf 1035947773277290550) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698496154) (lf 1071939182068416520) (lf 14698496154) (lf 14698496154)) (lf 3244331)) (node (node (lf 1297054836638023696) (lf 1080962874132037656) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 106115691421881) (lf 9150666030031676768320) (lf 106115691421881) (lf 106115691421881)) (node (lf 8121098341) (lf 7231790286609372577804) (lf 8121098341) (lf 8121098341)) (lf 3342687))) (node (node (node (lf 13221666949) (lf 10470121530) (lf 13221666949) (lf 13221666949)) (node (lf 58827831894059) (lf 119861130002518) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933703852101) (lf 134701985955848) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023651) (lf 7305631311597431685142) (lf 2023651) (lf 2023651))) (node (node (lf 2214731785) (lf 1116992772475125814) (lf 2214731785) (lf 2214731785)) (node (lf 11879702701) (lf 8486367063997741006900) (lf 11879702701) (lf 11879702701)) (node (lf 981902380672499858) (lf 1103500667773452336) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3449251) (lf 882806693175001126) (lf 3449251) (lf 3449251))) (node (node (lf 10330573015638421454856) (lf 136354072682616) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 9076653869361651925158) (lf 119860189790266) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6913024035) (lf 891802890870751240) (lf 6913024035) (lf 6913024035)) (lf 3506485)) (node (node (lf 2885984291) (lf 1026930672914726936) (lf 2885984291) (lf 2885984291)) (node (lf 9445602264933595545776) (lf 1053965471529648200) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407411962027) (lf 6272640659568023879692) (lf 131407411962027) (lf 131407411962027)) (lf 3260783))) (node (node (node (lf 9740205143287027277830) (lf 864785695783780396) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941055082509) (lf 1080989265364385892) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 1103464382010146836) (lf 1663051) (lf 1663051)) (node (lf 7986667575) (lf 882806692101259286) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 136348502523962) (lf 12013707411) (lf 12013707411)) (node (lf 8855301943827497320592) (lf 1026943872423198772) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 119311441649815) (lf 666609712007053320) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244303) (lf 8781442906086034505770) (lf 3244303) (lf 3244303))) (node (node (lf 86322065875085) (lf 1080989264223535204) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576115755) (lf 1080989262411497530) (lf 34638576115755) (lf 34638576115755)) (node (lf 1099008066820260004) (lf 93464796938248) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3408193)) (node (node (lf 55528894341157) (lf 131956428636184) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161633475) (lf 1080983771698561110) (lf 14161633475) (lf 14161633475)) (node (lf 15906676909) (lf 5903633724897170210836) (lf 15906676909) (lf 15906676909)) (lf 3539321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3892510731) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540137507) (lf 1080962877085319220) (lf 56628540137507) (lf 56628540137507)) (node (lf 98531217821735768226848774) (lf 1117024663613931632) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040943823) (lf 720657310548230164) (lf 16040943823) (lf 16040943823))) (node (node (lf 11611119757) (lf 1026919677798285323) (lf 11611119757) (lf 11611119757)) (node (lf 8707709976289488437388) (lf 8855337969871575646252) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695823) (lf 1103475377931894816) (lf 1695823) (lf 1695823)) (node (lf 2105581) (lf 828753601639006240) (lf 2105581) (lf 2105581))) (node (node (lf 98966516703364) (lf 1026930675263766600) (lf 98966516703364) (lf 98966516703364)) (node (lf 103916265447573) (lf 7896107283534492270646) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709622509769) (lf 693636807732150280) (lf 123709622509769) (lf 123709622509769)) (node (lf 3244321) (lf 108863999836230) (lf 3244321) (lf 3244321))) (node (node (lf 6375858207) (lf 15033663512) (lf 6375858207) (lf 6375858207)) (node (lf 12953575607) (lf 1117012567241195584) (lf 12953575607) (lf 12953575607)) (node (lf 1108016365720846534) (lf 108857959956488) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3375445))) (node (node (node (lf 1089541) (lf 131948911722507) (lf 1089541) (lf 1089541)) (node (lf 12416589991) (lf 1026926278626541632) (lf 12416589991) (lf 12416589991)) (node (lf 8486466157489704943750) (lf 9150666049822886068324) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140753663541424) (lf 909828289731313684) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1695883) (lf 963870384875814966) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 9150666019036560490540) (lf 11745452199) (lf 11745452199)) (node (lf 12396716465226540187664) (lf 1103490771497566246) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2105537) (lf 7453250307880231714852) (lf 2105537) (lf 2105537))) (node (node (lf 7896026205551422750854) (lf 1117010364392734806) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107957927) (lf 1035951071812173878) (lf 101717107957927) (lf 101717107957927)) (node (lf 192420910841886) (lf 855768595756695560) (lf 192420910841886) (lf 192420910841886)) (lf 3457325)) (node (node (lf 123708011454623) (lf 1035927976698888216) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691389089) (lf 8486466154184659615816) (lf 106115691389089) (lf 106115691389089)) (node (lf 1621357445350457416) (lf 7969660049559096819724) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 3457381))) (node (node (node (lf 73735) (lf 14631010443) (lf 73735) (lf 73735)) (node (lf 90068884532267569981440010) (lf 1117010365802020950) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933166948361) (lf 134703462531080) (lf 48933166948361) (lf 48933166948361)) (node (lf 1859763) (lf 6272631657866327261206) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 117656804573242) (lf 5436088337) (lf 5436088337)) (node (lf 16174686383) (lf 1008916279773954100) (lf 16174686383) (lf 16174686383)) (node (lf 565269) (lf 134703731900490) (lf 565269) (lf 565269)) (node (lf 3178761) (lf 972878685722574886) (lf 3178761) (lf 3178761))) (node (node (lf 1270031589404983306) (lf 126458870685798) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 9076653868811560468630) (lf 1080973869248479290) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789603) (lf 855775192826560520) (lf 15369789603) (lf 15369789603)) (lf 3424567)) (node (node (lf 11208532131) (lf 123159664312344) (lf 11208532131) (lf 11208532131)) (node (lf 9445602263833815416992) (lf 8634103157169387765832) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1071986469458690218) (lf 747674510265991180) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3482023))) (node (node (node (lf 352267) (lf 1035922481624170540) (lf 352267) (lf 352267)) (node (lf 1351106279510409228) (lf 1080992563899269226) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14698537163) (lf 134702523645972) (lf 14698537163) (lf 14698537163)) (node (lf 16712130743) (lf 101165136855062) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 900825487919087680) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 1117015864970772532) (lf 3959873587) (lf 3959873587)) (node (lf 1108004270019068102) (lf 792710503452475400) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3195157) (lf 8781532978078582079530) (lf 3195157) (lf 3195157))) (node (node (lf 103914386137229) (lf 1053968763756265483) (lf 103914386137229) (lf 103914386137229)) (node (lf 1414164371814629402) (lf 1117024657037197370) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1892455) (lf 909823886718533640) (lf 1892455) (lf 1892455)) (lf 3195205)) (node (node (lf 12148056227) (lf 1117018059967332376) (lf 12148056227) (lf 12148056227)) (node (lf 6778593349) (lf 1117015867252473942) (lf 6778593349) (lf 6778593349)) (node (lf 62129856929871) (lf 828744804740546580) (lf 62129856929871) (lf 62129856929871)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 117656804573208) (lf 1335429) (lf 1335429)) (node (lf 10847144912193109417990) (lf 123157517402166) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127007083520195) (lf 1117018066946818148) (lf 127007083520195) (lf 127007083520195)) (node (lf 8855513644349823500462) (lf 828753600833699860) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 647185) (lf 1053941275965161483) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 1117012565899018284) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 134700912476192) (lf 7449747535) (lf 7449747535)) (node (lf 1941693) (lf 882806692772347936) (lf 1941693) (lf 1941693))) (node (node (lf 47832447000599) (lf 1080973870792310856) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002839869819446395028) (lf 8486403093894271664182) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117015867454570696) (lf 792716001010696200) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3162407) (lf 891817185193279550) (lf 3162407) (lf 3162407))) (node (node (lf 10671579287) (lf 136349911810072) (lf 10671579287) (lf 10671579287)) (node (lf 12819292319) (lf 1080987068757049408) (lf 12819292319) (lf 12819292319)) (node (lf 1108016365720617126) (lf 5682263784414951669772) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3539285))) (node (node (node (lf 4630585349) (lf 136348770959384) (lf 4630585349) (lf 4630585349)) (node (lf 11812520100) (lf 963880281889751112) (lf 11812520100) (lf 11812520100)) (node (lf 4899528773) (lf 9150666053121420951658) (lf 4899528773) (lf 4899528773)) (node (lf 811091) (lf 1071957876316946452) (lf 811091) (lf 811091))) (node (node (lf 1433759) (lf 1026920779927552054) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 8633895980591412068404) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 1103490771766001706) (lf 1728595) (lf 1728595)) (node (lf 17248952545) (lf 7969786163542802956324) (lf 17248952545) (lf 17248952545))) (node (node (lf 18143619768329) (lf 15034171531) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107859607) (lf 8486529194683838267446) (lf 101717107859607) (lf 101717107859607)) (node (lf 17181712600) (lf 101165807435784) (lf 17181712600) (lf 17181712600)) (lf 3244337)) (node (node (lf 123708011454609) (lf 131948912001048) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557171377) (lf 123159933681736) (lf 106115557171377) (lf 106115557171377)) (node (lf 61030076604459) (lf 828744804203675660) (lf 61030076604459) (lf 61030076604459)) (lf 3309929))) (node (node (node (lf 1237127) (lf 136349911810059) (lf 1237127) (lf 1237127)) (node (lf 8633859947400709554314) (lf 131956026343536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436416009) (lf 134706147213320) (lf 5436416009) (lf 5436416009)) (node (lf 2007269) (lf 7010510428015306260502) (lf 2007269) (lf 2007269))) (node (node (lf 11879587985) (lf 125353386082362) (lf 11879587985) (lf 11879587985)) (node (lf 16174686381) (lf 8855337974269622157364) (lf 16174686381) (lf 16174686381)) (node (lf 52232641470535) (lf 134706147819630) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293449) (lf 7453340380972290916390) (lf 3293449) (lf 3293449))) (node (node (lf 120407060603027) (lf 131956428824688) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953526455) (lf 131956025983034) (lf 12953526455) (lf 12953526455)) (node (lf 15772442819) (lf 91264834125832) (lf 15772442819) (lf 15772442819)) (lf 3440955)) (node (node (lf 11476983971) (lf 1117010363385823256) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 8855473093253559795784) (lf 5033746499) (lf 5033746499)) (node (lf 16175177963) (lf 7453250294686092181516) (lf 16175177963) (lf 16175177963)) (lf 3473779))) (node (node (node (lf 1400971) (lf 819754097288069172) (lf 1400971) (lf 1400971)) (node (lf 103915460059301) (lf 1008905284120641580) (lf 103915460059301) (lf 103915460059301)) (node (lf 15772377291) (lf 1103469879702585366) (lf 15772377291) (lf 15772377291)) (node (lf 16577781975) (lf 7969885235038023893014) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 1035933476472012864) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 9150611980239078457396) (lf 12148170915) (lf 12148170915)) (node (lf 1108004270018969750) (lf 675621309442588680) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3293463) (lf 8781623050071129653290) (lf 3293463) (lf 3293463))) (node (node (lf 846763051944411276) (lf 1117019160485757030) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559213) (lf 8412616123096857378880) (lf 12953559213) (lf 12953559213)) (node (lf 7449927719) (lf 12348686344) (lf 7449927719) (lf 7449927719)) (lf 3260743)) (node (node (lf 125906229436579) (lf 1117024657037197336) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369543875) (lf 9150666042126304673878) (lf 15369543875) (lf 15369543875)) (node (lf 13503521126143398363182) (lf 7969669061156398088212) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 15033491467))))) (node (node (node (node (node (lf 548869) (lf 10470121496) (lf 548869) (lf 548869)) (node (lf 15369412773) (lf 1116987276057837612) (lf 15369412773) (lf 15369412773)) (node (lf 1026930679425286276) (lf 136354476015736) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132507192090799) (lf 7453178241490100633620) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9887652990688889487364) (lf 900818890849321012) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915460010125) (lf 1008911881190506540) (lf 103915460010125) (lf 103915460010125)) (node (lf 13624713357) (lf 134702523662358) (lf 13624713357) (lf 13624713357)) (node (lf 136905775325369) (lf 828753601236353050) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10182836929063844724740) (lf 1116998269764829248) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1482805) (lf 9150639001836842729524) (lf 1482805) (lf 1482805)) (node (lf 5973401625) (lf 101165002031112) (lf 5973401625) (lf 5973401625)) (node (lf 3162395) (lf 891809488611885104) (lf 3162395) (lf 3162395))) (node (node (lf 4228128799) (lf 1117021358502264843) (lf 4228128799) (lf 4228128799)) (node (lf 864795044384964764) (lf 981902379396546624) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 131407143526599) (lf 104458973855752) (lf 131407143526599) (lf 131407143526599)) (lf 3342667))) (node (node (node (lf 1204363) (lf 125351036649483) (lf 1204363) (lf 1204363)) (node (lf 15503581351) (lf 109961632350266) (lf 15503581351) (lf 15503581351)) (node (lf 127007486173379) (lf 1117021365481701482) (lf 127007486173379) (lf 127007486173379)) (node (lf 7583965233) (lf 828755799856988180) (lf 7583965233) (lf 7583965233))) (node (node (lf 1187979) (lf 1116991672695062580) (lf 1187979) (lf 1187979)) (node (lf 4228243495) (lf 1117015864433901612) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 1103486373316771876) (lf 7449731143) (lf 7449731143)) (node (lf 140753999085758) (lf 891800692518862880) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 118208171532435) (lf 1026938371845161046) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638307581975) (lf 9150548930943806783542) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410684874907) (lf 82468740972552) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326247) (lf 108857960038470) (lf 3326247) (lf 3326247))) (node (node (lf 35736342749209) (lf 900818886352863256) (lf 35736342749209) (lf 35736342749209)) (node (lf 175926223028256) (lf 8855473088855513284672) (lf 175926223028256) (lf 175926223028256)) (node (lf 8121098343) (lf 6493920523659648335884) (lf 8121098343) (lf 8121098343)) (lf 3244383))) (node (node (node (lf 11074117765) (lf 98966516621364) (lf 11074117765) (lf 11074117765)) (node (lf 32438747504683) (lf 1053952274437324872) (lf 32438747504683) (lf 32438747504683)) (node (lf 5973286983) (lf 134701180551176) (lf 5973286983) (lf 5973286983)) (node (lf 2007267) (lf 6272586621870053474326) (lf 2007267) (lf 2007267))) (node (node (lf 1140957193) (lf 1080963975456096310) (lf 1140957193) (lf 1140957193)) (node (lf 11216124826914795126800) (lf 981890283963154484) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134419) (lf 1103489672657010736) (lf 14430134419) (lf 14430134419)) (node (lf 3252619) (lf 8781415882289246978086) (lf 3252619) (lf 3252619))) (node (node (lf 48930482233353) (lf 126458467762187) (lf 48930482233353) (lf 48930482233353)) (node (lf 135802505322663) (lf 123158187737146) (lf 135802505322663) (lf 135802505322663)) (node (lf 7181475939) (lf 765702099425329160) (lf 7181475939) (lf 7181475939)) (lf 3391797)) (node (node (lf 1008911880453062800) (lf 963880277192015896) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 141300197695649) (lf 1117012567778066504) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407546245323) (lf 6272631652368769122316) (lf 131407546245323) (lf 131407546245323)) (lf 3457387))) (node (node (node (lf 79791760533807327459983364) (lf 819749699509993516) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131685) (lf 131956428996720) (lf 26941055131685) (lf 26941055131685)) (node (lf 118760746303684) (lf 134702523580428) (lf 118760746303684) (lf 118760746303684)) (node (lf 8121147447) (lf 7010555464011580047382) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812127763) (lf 131950455947322) (lf 1812127763) (lf 1812127763)) (node (lf 16174817457) (lf 1035947773143072820) (lf 16174817457) (lf 16174817457)) (node (lf 119311441748167) (lf 1103500669249847366) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293453) (lf 7305703380186586021930) (lf 3293453) (lf 3293453))) (node (node (lf 88521223397525) (lf 1035953267949748324) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711622837) (lf 131956428636218) (lf 16711622837) (lf 16711622837)) (node (lf 1603336999258325028) (lf 891806189405683720) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3309887)) (node (node (lf 8338730055520019054755) (lf 125359358771224) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 123159933796438) (lf 13624729795) (lf 13624729795)) (node (lf 1974509) (lf 7969786150348663422988) (lf 1974509) (lf 1974509)) (lf 3424633)))) (node (node (node (node (lf 286739) (lf 98965106622488) (lf 286739) (lf 286739)) (node (lf 125906229436549) (lf 1026919681556774964) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687948871) (lf 1080990369036763238) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943847) (lf 828750302298767380) (lf 16040943847) (lf 16040943847))) (node (node (lf 11611021453) (lf 123157382332427) (lf 11611021453) (lf 11611021453)) (node (lf 8707655931444491223180) (lf 1008916279237083180) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15839346828) (lf 134702523695130) (lf 15839346828) (lf 15839346828)) (node (lf 9445854497302812229816) (lf 7010555466210603302938) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85771907383428) (lf 119860190306376) (lf 85771907383428) (lf 85771907383428)) (node (lf 169328347742228) (lf 981890284097372214) (lf 169328347742228) (lf 169328347742228)) (node (lf 5973286937) (lf 81369229328392) (lf 5973286937) (lf 5973286937)) (node (lf 3293467) (lf 107764488208452) (lf 3293467) (lf 3293467))) (node (node (lf 6375596059) (lf 1117024658312331376) (lf 6375596059) (lf 6375596059)) (node (lf 34638576148527) (lf 1026940574693621824) (lf 34638576148527) (lf 34638576148527)) (node (lf 135805726941351) (lf 909835981346619400) (lf 135805726941351) (lf 135805726941351)) (lf 3260753))) (node (node (node (lf 1597587) (lf 128651921014808) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 136349911810106) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486430125394151096454) (lf 9150621013826612281444) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1153054011731837104) (lf 855785094202769428) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1695889) (lf 864791188308672523) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 9150611975841031946284) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 1103512761596231716) (lf 16040714439) (lf 16040714439)) (node (lf 2105593) (lf 6494019616045590200356) (lf 2105593) (lf 2105593))) (node (node (lf 963857191810515078) (lf 1035945571368353878) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11437512780695877238806) (lf 1080983769551077430) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 120410617757850) (lf 747682203089190920) (lf 120410617757850) (lf 120410617757850)) (lf 3309867)) (node (node (lf 1297071879269629968) (lf 900819985864507416) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 106115691421873) (lf 981902379933417544) (lf 106115691421873) (lf 106115691421873)) (node (lf 7584129097) (lf 7305577262904345001996) (lf 7584129097) (lf 7584129097)) (lf 3514795))) (node (node (node (lf 13221798021) (lf 109961632866376) (lf 13221798021) (lf 13221798021)) (node (lf 58827831861283) (lf 123159664885846) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436416069) (lf 16443179016) (lf 5436416069) (lf 5436416069)) (node (lf 2023635) (lf 7969714098252183502870) (lf 2023635) (lf 2023635))) (node (node (lf 3288473609) (lf 105557411708939) (lf 3288473609) (lf 3288473609)) (node (lf 106114751783085) (lf 8633941016587685855284) (lf 106114751783085) (lf 106114751783085)) (node (lf 679957) (lf 134701986332720) (lf 679957) (lf 679957)) (node (lf 3514795) (lf 891813892429758502) (lf 3514795) (lf 3514795))) (node (node (lf 10330573015638421438472) (lf 136354072559627) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 9076653869361651925142) (lf 123158724673594) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504023779) (lf 765703198936973320) (lf 15504023779) (lf 15504023779)) (lf 3522869)) (node (node (lf 2886000675) (lf 1035937872303685656) (lf 2886000675) (lf 2886000675)) (node (lf 9445602264933595545760) (lf 1080987069293920328) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407411765419) (lf 828753600296828940) (lf 131407411765419) (lf 131407411765419)) (lf 3285391))) (node (node (node (lf 1138699) (lf 900814492534374444) (lf 1138699) (lf 1138699)) (node (lf 1351106279510458404) (lf 1117018062383415396) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1486230763019452426) (lf 1103469879568367636) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2040055) (lf 891813891356016662) (lf 2040055) (lf 2040055))) (node (node (lf 14161191059) (lf 136347495383051) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 1035951071677956148) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 738667307118723080) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260687) (lf 972878685991010346) (lf 3260687) (lf 3260687))) (node (node (lf 88521223348365) (lf 1117018060974129252) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576115739) (lf 1117018059967332410) (lf 34638576115739) (lf 34638576115739)) (node (lf 1099004218327990436) (lf 1071950177184858120) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3440961)) (node (node (lf 10773348923200854310916) (lf 136354475212824) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235375299) (lf 1117012568717590614) (lf 15235375299) (lf 15235375299)) (node (lf 1941677) (lf 6124994653782087483412) (lf 1941677) (lf 1941677)) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 9328607256) (lf 1106053) (lf 1106053)) (node (lf 56628540203047) (lf 1116991674104348724) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768159698950) (lf 1035953273654001764) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943791) (lf 6272631656766815633428) (lf 16040943791) (lf 16040943791))) (node (node (lf 6346382602072256233604) (lf 1026919680415924276) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 9150485875051465343020) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 1103478676466827296) (lf 5436465227) (lf 5436465227)) (node (lf 2105533) (lf 7305658338692754096160) (lf 2105533) (lf 2105533))) (node (node (lf 47830433718291) (lf 1026930675532202056) (lf 47830433718291) (lf 47830433718291)) (node (lf 101716973625493) (lf 981894682143948854) (lf 101716973625493) (lf 101716973625493)) (node (lf 136904298930391) (lf 720658405899026440) (lf 136904298930391) (lf 136904298930391)) (node (lf 3277089) (lf 972886383511928902) (lf 3277089) (lf 3277089))) (node (node (lf 10805829787) (lf 125354795368472) (lf 10805829787) (lf 10805829787)) (node (lf 12953575599) (lf 1026943873228505152) (lf 12953575599) (lf 12953575599)) (node (lf 1108016365720846502) (lf 1071965570347876360) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391829))) (node (node (node (lf 872488965) (lf 131950724382744) (lf 872488965) (lf 872488965)) (node (lf 12416589989) (lf 1035933477881299008) (lf 12416589989) (lf 12416589989)) (node (lf 1646665) (lf 8855491124144743727206) (lf 1646665) (lf 1646665)) (node (lf 140753663525040) (lf 101165002522644) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1302663) (lf 123157517230134) (lf 1302663) (lf 1302663)) (node (lf 12819226795) (lf 7379517383576880857140) (lf 12819226795) (lf 12819226795)) (node (lf 1513271052884099088) (lf 134701315129382) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 17249018097) (lf 7969759141945038684196) (lf 17249018097) (lf 17249018097))) (node (node (lf 18143619768341) (lf 1117010363385823243) (lf 18143619768341) (lf 18143619768341)) (node (lf 101717107957911) (lf 1053965470321688630) (lf 101717107957911) (lf 101717107957911)) (node (lf 1576312102153994270) (lf 891797393312530440) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3522861)) (node (node (lf 106113677893777) (lf 1080963973643681816) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691323553) (lf 8634040106774604464200) (lf 106115691323553) (lf 106115691323553)) (node (lf 1621361843396968520) (lf 666609716973174796) (lf 1621361843396968520) (lf 1621361843396968520)) (lf 3539301))) (node (node (node (lf 188423) (lf 126454307283046) (lf 188423) (lf 188423)) (node (lf 129204361732267) (lf 15034171548) (lf 129204361732267) (lf 129204361732267)) (node (lf 4899512329) (lf 134703730999304) (lf 4899512329) (lf 4899512329)) (node (lf 1728691) (lf 7305649325995941199894) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 14630207499) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607919) (lf 8412616116499787612212) (lf 132504104607919) (lf 132504104607919)) (node (lf 1531272257321074708) (lf 16443179088) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3211529) (lf 101166210596902) (lf 3211529) (lf 3211529))) (node (node (lf 1270046982769172490) (lf 126458870415371) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 106115288719541) (lf 1117002666804314170) (lf 106115288719541) (lf 106115288719541)) (node (lf 15772475619) (lf 882796790993436680) (lf 15772475619) (lf 15772475619)) (lf 3522871)) (node (node (lf 11476967587) (lf 1026938369496236056) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 8855464086054305038408) (lf 1597507) (lf 1597507)) (node (lf 1071986469458493610) (lf 6494019602851450667020) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3359091))) (node (node (node (lf 614411) (lf 1080958476085461003) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 1117021360918298730) (lf 97318390292645) (lf 97318390292645)) (node (lf 15772278987) (lf 134700107169812) (lf 15772278987) (lf 15772278987)) (node (lf 2023655) (lf 7305766419586253045782) (lf 2023655) (lf 2023655))) (node (node (lf 12013756563) (lf 123158188318784) (lf 12013756563) (lf 12013756563)) (node (lf 3691405347) (lf 8486529193584326639668) (lf 3691405347) (lf 3691405347)) (node (lf 972895731106496662) (lf 855760899175186440) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3162391) (lf 891806190077001770) (lf 3162391) (lf 3162391))) (node (node (lf 720662262378037388) (lf 1053968765970890854) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1414164371814563866) (lf 7896107289032050409536) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6913024071) (lf 96762392346632) (lf 6913024071) (lf 6913024071)) (lf 3162439)) (node (node (lf 15369281699) (lf 1080990361923141656) (lf 15369281699) (lf 15369281699)) (node (lf 11953940559313576148996) (lf 8486529212276024311894) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129856897071) (lf 7010438369321756573716) (lf 62129856897071) (lf 62129856897071)) (lf 9059893259)))) (node (node (node (node (lf 1597573) (lf 14630838296) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 1026920781068402742) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118211393167559) (lf 1053968771675144294) (lf 118211393167559) (lf 118211393167559)) (node (lf 1974385) (lf 7305658332095684329492) (lf 1974385) (lf 1974385))) (node (node (lf 253963) (lf 1053941278180196404) (lf 253963) (lf 253963)) (node (lf 7449485359) (lf 1026943871886327852) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 1103473179177041956) (lf 5302214727) (lf 5302214727)) (node (lf 140753864851644) (lf 891813892027105312) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 84022336846697872777953286) (lf 1080973871060746312) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857884217955877012) (lf 8855337975369133785142) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159866687688) (lf 101165136265224) (lf 123159866687688) (lf 123159866687688)) (node (lf 3211559) (lf 891820483728162884) (lf 3211559) (lf 3211559))) (node (node (lf 12819095707) (lf 900814488306286616) (lf 12819095707) (lf 12819095707)) (node (lf 864796144030826654) (lf 1117015865776078912) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9076870067985174806694) (lf 5903624713299868942348) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359063))) (node (node (node (lf 1409392645) (lf 94568469331979) (lf 1409392645) (lf 1409392645)) (node (lf 12349391012) (lf 119860190478408) (lf 12349391012) (lf 12349391012)) (node (lf 40136939708425) (lf 134699569741832) (lf 40136939708425) (lf 40136939708425)) (node (lf 811059) (lf 7969849205141493235732) (lf 811059) (lf 811059))) (node (node (lf 1695903) (lf 1035927978913873974) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 900818886352912436) (lf 16040583343) (lf 16040583343)) (node (lf 712787) (lf 134701583564842) (lf 712787) (lf 712787)) (node (lf 17248952513) (lf 891802891542118436) (lf 17248952513) (lf 17248952513))) (node (node (lf 48930482233367) (lf 125358956404836) (lf 48930482233367) (lf 48930482233367)) (node (lf 135802102669479) (lf 8855464076158700388406) (lf 135802102669479) (lf 135802102669479)) (node (lf 17181712544) (lf 891800691847462920) (lf 17181712544) (lf 17181712544)) (lf 3309873)) (node (node (lf 864779649745649808) (lf 136347495383064) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115557171361) (lf 1026940575230492744) (lf 106115557171361) (lf 106115557171361)) (node (lf 1630363545429098570) (lf 7969669056758351577100) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3342697))) (node (node (node (lf 1368199) (lf 136349911965816) (lf 1368199) (lf 1368199)) (node (lf 1053937981860438154) (lf 136354072854648) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5973286921) (lf 1103463281961631756) (lf 5973286921) (lf 5973286921)) (node (lf 2007221) (lf 7305658333195195957270) (lf 2007221) (lf 2007221))) (node (node (lf 96767761850508) (lf 125351036928011) (lf 96767761850508) (lf 96767761850508)) (node (lf 106114751766673) (lf 8634040095779488186420) (lf 106114751766673) (lf 106114751766673)) (node (lf 47834326425623) (lf 134702925742142) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326217) (lf 891803991053746214) (lf 3326217) (lf 3326217))) (node (node (lf 120407194820755) (lf 136354475335800) (lf 120407194820755) (lf 120407194820755)) (node (lf 136902151184567) (lf 136354072559674) (lf 136902151184567) (lf 136902151184567)) (node (lf 15772442787) (lf 91265773649928) (lf 15772442787) (lf 15772442787)) (lf 3473723)) (node (node (lf 12013854883) (lf 15034171416) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 9150620998433449492552) (lf 13356277955) (lf 13356277955)) (node (lf 15906726117) (lf 7969759128750899150860) (lf 15906726117) (lf 15906726117)) (lf 3539315))) (node (node (node (lf 1663115) (lf 819754091852234763) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 8486313016404165951532) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410416439491) (lf 1103472078725873686) (lf 120410416439491) (lf 120410416439491)) (node (lf 16577781943) (lf 891795195900248086) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677893651) (lf 1035933474257109003) (lf 1677893651) (lf 1677893651)) (node (lf 12148170899) (lf 8634112153373526245428) (lf 12148170899) (lf 12148170899)) (node (lf 1108003719927611542) (lf 693635708220506120) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326231) (lf 891813893100847152) (lf 3326231) (lf 3326231))) (node (node (lf 846764701413179532) (lf 1117019159478976523) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953559197) (lf 8486403099391829803072) (lf 12953559197) (lf 12953559197)) (node (lf 7986798663) (lf 118759604551688) (lf 7986798663) (lf 7986798663)) (lf 3293511)) (node (node (lf 12148121765) (lf 119858311430188) (lf 12148121765) (lf 12148121765)) (node (lf 15369576645) (lf 125359359737956) (lf 15369576645) (lf 15369576645)) (node (lf 13503516619794991923246) (lf 5903651739295679725588) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 126452897726475))))))
set_option maxRecDepth 524288 in
private def p30262 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e404b413180ba04c2097c05d025d15ae32e856a8ae719742b9456f8cba15ba2b8c65d0ae10c6e32f831a8643197c19043198cbe0c62346c65b0d191a3e32d868e82c301ec0b0443180c210c2219c061086510b6030842c9e9f0f9c7a74f2b80be3caa81cc6b30d3d1b6636c87e1206f1c540d650358bd61a7a819c0e9022506ae0d58064a06306647d1c05d1f45055e0398156a05f1574019502d84e640ae3a587358faa1cd27dfc3c70d3e17ac1b182109f4f01740cc812c8d171464339868a9f270a7406983a305891c963928392886b018421a47678c061ac435547659f7e1c963d587668e433e9c39243d3854e06341b88f9307261c843f0876487970f4c34b83ca8f0f1da43c347078fde1c1a814c0e3026e047a7f5c19901851cae1ef840684ab1cac12a4f3b80fa3cea10dc0590435029629a80a51fd61ea2377c6ef0149409e31384b485ab0b5406150258eee1b527dcc3dd0dd702947dc86eaa04701e403f848e9f6f3edc052502185423e4a80fc7790f0b1fc43c2501580fa0ab406146e980aa029437487ef0daa01a400287f285c70b8c0614fb98fe21e14237477b814a3ee409046ed814a1ba437687ef0fc21b543bd90150821121603f8484a03b1e24259501b80be0abc061501988a212ca808c18d00e6404280bc625096940560038068a0270c9c7d0501181ce0c9c7eb500f819e127c801500b892e01541ee900aa01b0154805c44508253f861508fe08de71bcc0525009814a1ba43f786d500d1401e02a813d024140167ed878ca007112c363c0550d8d3fbe09e8feea0031ba40524f97888a12ca3f9cf9704351f663f987d90c853fee02a8ffa9fff3f6c39e4ffd819a01b602a806c9ff700ec0324ff980aa3e327fbc055007a115c0334ff587460b227d0c0551f7e1eac3928219001e00147d04fbf80aa1b7437e8fbe9f6f3edc10e4fa5802a02947d286c48e5f1eac3974ff381d23f8a3c0c7690f013e9e3d5870e8d971b2c052415386e202947d381529e8f029425c8f470dd11bd6159862c820f00e402a80cd00ce1bd40834fdd9fda0eaa0d5cfdd035509461b882509fe301d4128475b8fe61d6a7f7c055019a06140d5811f0df21c52373c72f0f561b9a7e6c07901b60a0c7e64fed8fce1dba364c6c90f253fae3e786ee8fcf1fa43f346f18de202923cbc7f30f2d3fa609b830a8eb30bcc18546d3874a1b4c3ac4fe784620d327c0cf8106113f9617983089f1703647c546f58dea1fc436b4fe380ba068419d812c9fa70bcc7e9472b814a3e9439547298fde1ca27f0c0a51f6e3e4a7efc7e10e413f7638a8fdb8fc21b627ecc13d03553f5e02b80a51f72048a7eac73905913f4e18481e106e93f463fa87589f9f0f84249408780e209b4043473b8e561cec16346e38fe21b8a7c7cf8f058d3f3602380969f8701d402c81cf1f86094c38f8fcb8fe21caa7dbcfb70e413ece0dd83d48e3b01647e146cb8dd21fbc37046c9814a1b2c37946c38e3a1c9436186c90daa1dfc7d94fc98dda0292363c0a50dd21bb436186c70daa1dec7d9cfb300d13f1e3f0877a9f8b1c943d5877e9f87073c10d4fc182de06fa7dfc0650006047a7dec083058a3eee371873b8fe21cea7dacfb501491be63f086f89f731be47dbc7e10dd93ed63778f53023d1cfe364873e9f67001c2094f8b80f205bc7c546f78fde1bda7d8c0570076033409e8f8d80ca02947c686d48e1b1f3c3864f9d9f3a1c727d7c18b023d3eb615d83509f571fbc38e47098fe21c223bbc7ef0eed3ea60528fa78e123e963f886ea82c701ec0b14713814a1ba4361871303593e8e074812c8df71bec3e787229f43047c0328f9f8dee3e763f786d49e6b0bcc79a87e30fea1f5a7cac07d1f293e6e36487249f3306ec29f47c38fe61f0a7cbc725014a1b243784f95856e097a0b2c07b02c93e4e0e7821882cb03c40b24f91858a3e3e05287391f1b1fbc3744f8b808a025a7c4c2071ebd3dde03d81648eaf1ac430486a68da31b443ab41e19eee1d620efc1df03c219627c3c08d09253dc67b887589f0b0bcc7c1c68506163e063f287478fe61d1a7bec65f1ef91b363f386cd0ede0e927bfc3830d3d3df617d831a9ef7196c35b868c9ef3196c35b868a8ed7076c01946d38da61daa3a8c7f50ea11d263a483a70d9a1dba7bbc7f50e893dd6178830a9ee7047419647db8fb6190a381c66f0d4d1b3e36787029ee31fd43f14f6f8cb61a2a3cfc7f50f3d3db63f4874885af0bac16b80c29ed700b401785609ed30adc12d4f67856a09727b2c5e108fa122a7b1c6af0d1909f60eb827d04b53d8603f84ab07ce12127afc65f06c60dec18c4447888e36642218d928d231ae4348444788b2111c6c84f5d858e1c743f787389eb71ad47acc37d0d3d3d5e030842f0cfa10b27aac77d1ea71f3c37d4f51816a02ec01941db83b2076c32c44f78cfa13dc03084ab085d3d3e03084ab08593d362f385ef15593d2e35d86908f471fbc3d141c781d2043a0e1c1c70156070a7a4c65b0cde1a3a7a3c7ef0f1113f627e864f09ed3d1632f82070ae507f610781fd00653d0e2f786491e830e1434f4f3f8c923cf61bf869e9e770ae412f4f3983ba096a3d8c7f30f613cde2c88f2a9e6b151c3214f338cca142c3424f318cce1a12797c6850c760c22796c2f507160dca795c1dd056a08ba794c2c304dd) (ReplayFast.packedGroup 6 0x1a7a88ac37b0d3d444e17d831ca2230dec18d510f8f821cc2886c47d0a5d442e3ae8f6d0eb144262a885d2a20f06ec1e7495788fa14a2471c555006521661ff84928fff1f9434245c58cba40d22e1c6bf0d3d0dde2aa855300650b8e1bb86b312ad0b4616882e286ef170c4ab87ff00de21641bb91050d550dde1c488590b86255c3ff806f00e601d447191050d4a19142e28376a20b18343059101928e14fa87bc60d01853fb6332897f8d0a25967f683a6928f06e40d980c291ff069429f45c58b861d7c3e389650eb61db41c486a30d3e18bc1bf82c1074a23fa2e1c9570ffe01bc2e185c5128d25d616182708b8b11f429690f70a51170e2e285c30c9e14a44a345c392ea01cc03b80750d521a941c485f10b861f243b091008b8b25d42e286a90d4a12b4496c2bf0c39171633086790cde24b44bf85050d0a1f943ad87c30b89440e39b8272a1ef193c354819f0d4a0afc30a80c302c606e429f45c580ee01d42e2863f21ee238a880c37711c543fe1798378a1fb075c12e50f580ee01d487a50fb8fce1f1287cc2d9079943de039807506f1259603b80750bca17744b2897521eb151c2e250f3895a1872878c6790d5943be02c877f1f8e3e6c7e4800b043543b603b84a30f5d43ae03c80d9018543a634e848aa1cf0f7c230842c87270dc41c94fcf9f9e1212872c6e30ef1438e1ee844b21c3104c86fd02500d1437601e80cf08ae01a286dc5570ba543668128066a1af03c47d350d5833a03c40b050d38bde1242868c0f702c1433e1d18187035543360c88327023d432e2618528a19303ac0cb816702c141fe065804301053f062ef907e82c705840b180f90a511cee13381cd0e750f0606e83c11f81431e0cc83b70389431604a817aa18700ec034502f8abe40ba860c5870b1a1962314c62905d90f061e083c31f1605bc0228283210d42ee14290baa17f0ac417650bd8cf61a9285dc5e705d90fa61f583e90cb142e603a82a304aa1bcc00990b78f02104285ac45d00d1054e03a82a302a542ce1c1831884ab01d4151837104a93e767ce821aa1630f241e0869ea15f182c35250a181ba4282856cf9d043142ae17d8318a15300dc04250a780ba068406143bd877a1a7a852c67921471acc35450a183320f0c0df509f85660bb484ec5e70c561a7a84dc5e10bb142661d9839ea12f15442b550958bba424e30185d69fd701747f55091817a06fa847c6b50d4d1b6636c8064a11b1c5c0d6508b8d621a7a844c19b037d1c6e2f3869e83df0734129871b03dd421e087811501da0c62842c3d90821181630280c2a10704bc017842ca1034044203507f8aa2176283ed005096541ee37790798f5214da83bc2f306e541d67f281e106e541ce20385eb091d41c6184874705131db41d2428785120a1c34f4f5d853615f43118f5d043541be2708122a0db1d84321506b805a0842834c10903ea00ca827d04f073d419e1ef8434a0cb0c8c1cf50638cde1a92830c4d90aea10d282fd0531fc941760ed8210a0b701a47ce9020a0b33f6c0345057895e0f7c21750558cbe196c1b550538d8a1d12828c39f0cf2413e15f86a4a09b0f64209504b83423e8a147c4af01850a2e147869d05151cee14c873b04a5412602380d9050e411e0b98096a08b178434f50438b021052820d0210df63eba81fc2bf073d40f61d0839ea0773f6c03650298da2190a80cc5e3052140461f283e30cb1403e0c787aea01b01947cf8faea00f0e7c15f90018d663fd633c86a49f8717ac396c3ff09151c6e38d872c8fe70324020826d0fe50d4e1a9812e9f7b0c5c7dbc04b02253ec636b86e301091fd609e8fae86a71a041a6434b869619441a9421d843a3f14209472581ca0634151837102b21c9438747f380e23ef23f8c0590fe51fbe02c8fb68fd301dc80746c380b61b0a3f0c1851f6113de27b84f887a701641e9425180ea09423efc0d120311f7614e8ff48fb712a429c47d7854e4042083c0e5020d1f560c290288fa7061480347d1893240323e7c2a11f8501a602a806880cb0154032406b80aa01aa033c05500cd086602c821884a701d4129415580e605520acc07302b1104e02d8412810701c4041441180b6104220bc05b082d105602d8414843f016410f421d80b20872091c0570245048602b8120823f015c08f446f80ee11ba238c07708e10216038808488e701dc239468b8cb61a2a3e5c7e90fb51d563f487548f671fa43d947bb8fc21eea38dc7e10e351ebe3f790008f071fbc3e547738fde1e0a3b8c7730ee11d863b987608e9f1dcc3a747378ee61cda382c7730e091e6e3d7879a8f8f1f543e347b58faa1ed2362c7f50d891f063fa87c08ed31da43e947bf8ed21efa3d6c7690f591e4e3b487928f571eac3e847bd8f561ef23d4c7cf0f511c5e3e7871685f31fc417c40158fe200523bac7f10ee91c663f887188c871f7c32147438fba190a362c7d70c850be63a182f8802b1b1400a41ab819a01540d5502180b240827d7c0e700ae3eba7b3c07d1ecd3da603e8f689ec7196c7b146918cb61a427a6c5eb1e9909f603e827c9e97196c7a5456d8cba15b218ec65f06390c7e32f831e9e6f017c79b422f80be08ba131c07d04c5096e03e825a84bb01f412e425f80fa097a79cc07d1e71098603e8260885f0184217412d80ba04b2099c05d026504d602e8134812f)) (q (ReplayFast.packedGroup 6 0xa8410f4635855e09e40ee825c8c6318c434a8634971703d42788134822b05b408a49498322048a482c475219518e633186b31716429480082bf0c722dc447588e70c3214fc4a38a2c8c77145429e46399716400485283890d66198c33286670c7618e44a4913702a20dd43af875b0f8e1db448288ff91fe0e9a4a4c2bf0d66303c4a4894b0c32440452e4b8b8d66198c33286670cc22c94498893317f61aa4352839b0c3244045294b139f9e123a482c905164a43b45c54905a14a400415f890521da0e645a188c7118618640618a89837a14fa482d0a520020afc2f88903174e241458986190c1e0e740618bab169216fc2e0846d04962a2404785ef091d265e5078103132d46be0818842a2d301740978027018544b630491278cee1a923ccc6810cb118f63608f588acf0fd43cc84d70c7a19042b38ddd06151e663cc879d0f6a1d3c89650ed8cf60e548d95093898614a489884fea0e7066c8b0503586d2215213ec5511f8209f42e94fd588fa12427dfc54f0ad53e7634084f49dd317cc2a485be9dcf0e142f780950521100e1fd840300653b066a98ecd087e3b3a75dc67110a91ede89387b69d731d1c1864eb59eda0c22759ceaf10813ac603c807d0bda08341494eaf80f201f416c81ff051536ee0ff8320908321046dd4ea99f3a01a249ec7950f3e138a420c93d1082218c3608f490a3601fc03c802b003241cc246484190823a368db8950927b210449e89608eaf19dc3ab4e8b87121a9a742c37b06313a0e15087ae9d0319bc346493d90c619bc42ac6bb0d191a3e28b868e90832104431893d10a9370e03f80790bc2123a4adc5dd212524f66e188230a220dfc3418079004e006403d817d0226197c49e895b0bc2370249ec07d04963bbc29091a3127939962f2869e9baf1ad481a48b985ce18da439c2070ad921064208dc310e5218e1b48e831172375c8d8886706c6218c40682f50cce395628881031f05391e2f390229bbb1ed43a54dd791720da4741807900fa21ac6e488eb0b5a0b644708dcd84060a2a6e4c37d00f201f417091ae9b8b01e403d817c917322e46dd4dc386fe01e403d91689b831ad434f4dbb909a0dfc8cf81bb11b522e61b48e83236a01e403e807b06c621541bf919f07860ed40dd8dc11172370c1b1837f233e0f0c1da81bb1b8202cc03f807900de01f40148dc51bae37246ee826d1b760c9c6e64ddd9cca0c9c7604dc99b9208ba6ebc07900fa3b941368dd89b9315d40c6838f1c8e37746dd8dd719e6015c3f480cf1bb616446f086231b91391e2ba826d008239946b08ee900ae031c8718ee70b223bb48768dc90daa16cc0344dc98946371e2fe87ab0de137161b1837f233e0f0c1da81bb1b820e84059807f00f201f40148dc51d623aa472a8dc71d6a3abc0c6838f045e015c06485751a8e1fa475985911d72188c8768fd49b8b099400c8029042219741bf8fbf233d3706132807f00f2006403e8029049637041b88ebb1c8e37226e0c24b04ca01fc00c807d005237146e08e4784223f044ad4dc39b86391c7458e8d064e09b474282331d0146e67b68fe490ab01fc03d852d10a93aee13582671bc9371603c807b04d6099c6e24dc99b9209a475d51b780fe01ec2965169837605ea754ceb11caa0c9c7544847900e040c4234f738cda3dca741c85f06fe01e4013801900f60d8c8b44dc180f201f403d8dc11d0209a474151b58162009c09651b38d6a1aa28d3c381234d46c62f791a986fa01e403e91a8a35f17a414851ad84960de42e091ab8f8e1d7a871c49f21c5424e03f807d212546a616c8290a34f07fc14946d18cce1b428d2c75b0ea51b4619686850da21fb288ac65f2229468e03f807b2335468632f8f7ea33f01e403d817a8d1f19cc347519d8c0618ca8cdc4c30a613fde7fb91999f3e047a8cbc1e303ca19628cac07505321bc28c9c0e70ef5464689b8484a31f01dc25087aea31b0a9c0ca8fc8a317067c0b0518981ba461e0cd80c2a30b12bc2195183855a09dc8c0c1d704b5456e0cd915aa2ff066c158917d876e0e7a8bdc3c3076a3c0a797c3a70eda1dbc3a387e71e5d2f762d885ad17b945e62d385ab0b462f5a8b8c05d22e1401e0cd9007038945de2a38566a2eb2594798514d8ce6453286cd0d9082145ce6da81411b3545c603084fca2df12bc35250df81b236ca198c499088a437c20a4329865218ec19843eb87d61a942c3842e8e7716f439d516d84d2020c3738ff0a2d716441175169822605f28a6c51722993eee0208fbaa2cf401425a51658bd615aa8b1c5bd0bf5458603e82b70185457e2f085d4a2bb038c0738d9ca2b70ac41cf5159876a0e7a8abc0150dad45563b683a6a2a702b41cf477b80ae1dea8a8c04f0065453e35986a4a29b1ae47b7514b8ab2452633f865884a70a640e6826704a53eee13680831f760b1a8a3c19d01e204d2898c4ab2261451617d83830635450e0cf82b7073d45067b6876ea27f02540bf513d86d23d2a89dc1ff063144e635d869ea26f130c295411581d60582088c1150036044289ac65b0d6e1c6a13ec2b904f944ce2ee869ea2630f9c217512f8d6e1a7a896c30d0c7e159a895c5e50c6d44a67b7864d0ad9449e3a78308a24b19542b8512387e63d92890c68109fd447e340834ea23b1afc173862ea2370dec1038320a2331b0429e51178d7a) (ReplayFast.packedGroup 6 0x18402e8d2301c60eb46c8921300c2017469183b51b06064402f8d59078635cc14d83270a12035c2588fd70fae01c469b816919f112c68f1806118aa12c44ae85e70b8518a62f3856c875b01841d68d9300ba348c6ca81930fa9142602f80611ab2017469180b7015200840df8d9507860ed46b98d831b22035c24d87d7245d0eb603084591b21046e0308d91023611646c9411b80c2364428481d300ba348c6bd8c55075a047409b811b1a7e14ec6ca849b0fee1a7c2f7849b00be01846ac80b901523a0c6c7829b054e0aa46b9917b0c52365a6c7cd8f00be01846ac80b900a6008c7e48fdf2042096c6b34d8f81720184011807500ee359c6c785c904b93a0e05c80a900c2035c6b985e707860bb23fbc05f00c2356405c80b70152014c01183bf037e05cc1c28cf904b601c40658fe11acd1f560308d911b2a126c29d805f1ab2315421b80b9016e02a402980231aae489434f83bf037e05cc1c28cf904b601c401f80cb010a359c74186e0875b01846c8850909b2017c6ac805d1a4635ec21b80b9016e02a40298025002e008c3fb83ad0a7636540c9849b20821a1c6ab87d5080e0efc8e781bf105605cc1c285a919f2096c0658d6705421b22820c05f00c2356402e8d231af6315405c80b70152008c41c92230d3e0efc0df8383070a05ac1b5825b1a6e0c8c8208d66a44716cc2f38832875b01846c8850909b235ec0e98d3f01aa0eb43eac06118aa10dc29186b9246e355a1d6c06100ba348c0c280e300be356405c80b700a606b438a86f90faa433419183ad1b0548664b78677239d142621b84d900c2142428f8d929aaf0184685d21d1aae36220e9d24903a6018468592231af5342e92481d300c2342c6c480611aaf113c6c84d0b83a649246ab843d1a15355e6ab81d3246210dc010801702260c5c2c083670a4649142b792192497018402f867d0b354876221921c9aaf49240e9806100be356421e8d56a493115c92446d9827a1b622e1d1170b85492622581d300c2485e22e8f1e9a1f1eb437f41d39ec648c421b80250042005c90b81d2878b1e5c26b41d3a492074c2258d0e877b0f141de52498886074a364c6c9096d074e03081d31ec648c421b80250042005c90bd225080e485c0898689062e148c922856ca48f092c796524580c20174329864d09fd490e3ce874f061d3d8e9218f63089635f27b1d243088a3d8a921c0611af6490622e8f14a47f1994342523d819e0a6c3d7877b0daa000c032523588ae117c7905231a462112c91a523b8bde0bb291cc1cf0fe148de912869e8e3b0a8438e43ad875a0e7a91ac0611c8148ce0c89012a4630184223522f82c234da910d2211b2548b61cf8d82a4570df414a5229804a005c32e8406a44f008400b865f0225489601280170bd6101a90bc025002e101c2f59216a44710f46bc5221887a363290fc7e50e8e3dd2720c45d08be3c920e9cd0d08ba39020e8c1d303a21b1290cd21912f9487621e8d8aa437153c2b652198b5616c44b144fb8ca6193427d52178042005c08991a1021d485615390128b87484c8f185c28b3b1d1c18745998b3a19342cc5213816e02a40e24e9d9cda04f474e5211801a105a907c45d1af5483623e85d2a41717bc04a8492a40f0c9c1d351d98cee47628c9c3dd08dd39460c591929a2702dc05481c523d124f68ff91ef1a26208449e8519122602dc05481c50042005c22e9207241204dc728811306ce3d8e03084431af5394603084431a1934ae1b091ca927b482c6958f63016e47fc0548821038a47bc280806123ea3944489814308ca0fcc492866d097e24f426b4e5180ba3942870c013000a4382695d20b00ba34aa905c82123ea047449251f5816e47fc0548821038a008400b88b723ea044c1b091e89ec72084689866f1ec611744929209023a0d8445b520980c201742218d22a40f01842218d3ea40b17942b5520387ee1dd436b51e980ba47a2900d0e5010947fe35d83691d0147f633a835f10a947ee2f6869ea3f33fec36a82170f5d47de0308468a3eb19d41ad91d0a0e30bc483851f39ffe0b1a284c821124a142448951ef8cde47ba8f8c5e10c3947be3578f6ea3db35fc09f8d1ea3d3479c8f48d0700ba47ae09b8d1ea3d3017469e91e7a3ce04f40a18df4a3cf383c09c8e4a8df7087c37d81229eff22647bf8856a3cb349c09b8d0e9d4704f475151e3816e02a40e2837f038147761b381129a27344c410513f802e008c2f585ef042138561c2913e9a2738548e583670042005c44681130206344a70ac82123960d9c337903523ba38528f0c7470615477e160823c9c2b008400b8113016e02a40e2888d020638528eec021002e472c1b3811300ba37ec41051db8b0237e26fdc13d028637ea8ecc06100be18242ce51d7a39e101a8d7d1af1005475608e88be9d3f018402e8e6f1af604f474f51d39056206c205881ca24b449418c51d180be017417d8350a39f018402f91cd8a9e166a8e5c66f1ec5472602f805d072a0d2a8e3c6db0efa1114208800700cd1b0e361821aa38b194c32b81e6a3870aa410d5059896641643c651c19ea210ba8dfc4af085d46f62ab85daa15f1ac4857516d8c22155c2ca472f8cf61a9a387c37104d21c3c0ac8003001e45b2387c70f0e1a1cbc3728251000a020a8b6c29922d946ee02b81930de146c61f786589757))) (q (q (ReplayFast.packedGroup 6 0x4b7e257842c9f7f17ac7df5269a4d21cca831c76d075530c6357906297ab30c42d685b317a930c661885b117c14b7616181ed20e14b6e09684fea5b317c431752d78cfe156c32c52d5808a036c04b52d18ca6193c96852d385e23e0a968c22b0b3d4b3e2aa81f70ad90c3e1879176a59b088c2ad81e6a597179495448b98d7e22e2964d1210a454ab616092aca58f12fc5f752c5809e101a961c2f10fb21ffa960c0d9012d4afe32286470b294af62708db6a5770bc433586c4a5730ba431b48e38ae615b420288e29bbb0b9c1e6430f9bba0c3a37ac6f50c6d4ade33f8350a543153c33f92a0a56b040c4c852b383da4a4e9498f309f030bc47c08684a5631a143f287b10e8e45dc26a830ea55f1adc33a52ad834a0eaa16ac2e905a919d633a83610d194aae0f691b185e20c221f6c3ed23614aa635b862ca54f486c2cc82310c614a9625680c2a547193c29542e185c218da950c2290b354a5e16e9296a53f0fbc2b0529d895a18ca94dc2dd0c6d4a6633e8594a52f080c14652958236244a949c2f11f014a4633c8658a4b70df492d459d8b3a1a12947c5ad0b622922946c5ad0b5e2f8a945c35d06954a261be9138a50f0e2c8ba52858d5e48ca941c11b124123ce08d88f2a1ff1d6c0a890fea50300bc00f8112a4ff08a41a6527d8cb61ae434f527b898a00ca7eecfdd0d0949e635e853ca4ef0fbc24252758d66449a939c6b50d4949c633b859ea42717c490950fb8cc643ec774526f8a1a2f32936c6530c9a13d27dfc3ff1f7d48ee16c923aa4d7090413b823ea4d33db4187459d8b3a1f92933c4c70cb149962638129224145068a083aa9e8f035c7a3512f8cb644ba931c6bd0a7d4986322869ea273196c89c525f817a071292ed0ff03c23f92836c54920d9496e16c8294a4b30ffc2b852578802124a90fd21f1e6149561ff8464a4a71f2c3e25251832e030a927c5ab182d493608d8882a493080c2b95241840615b291dc2030529213e08d884ea46f077415a8262a46b02b40558263005a0582919c66f0d5148c616d8294a0b31f1c774470f81a24162275c29d0e1d0fae27583eaa0d308148344153831a054a12ac18d04a93f862568fe0a38f03448e3518d80b2463229bc49b0a6d0cc6068833087270a8c1c950bd8cca42f2863c0dd218d021e020808689630164258521d88964872917c44b246909f634e827ca453063c0ac4bdd8b462f72912c0cb0109462615891888fbb179c31b425185460942069c0d30fb91f6e0ca87da820f050c0835041892e41021e3c53b078d488e0cc812ea2d70af48b5511b86c6446a90bc6b5242d44262ef91089d630e04758468f8d721a3a896c6b122591c0e35787029e730ad479c5103808e084244ec5850d852256039807521fd223e0f68272910b43d40f691030f911cde44786950e6e179c45185ef10c20b0c4408f9910891cde0388075110a228c2f485dd0bca218444e889521ea1f2439b8270910b22142f58894910b1a542d785a10b5a221417188a90ce23dbc28d888ea42f0e54397521387121cba847c679211d411e06c9046a1f743ec34252098caa166a8f8c5510bbe15b28f1c0cf0d85475e32b8350a3a73e7c0335007876a401a8e1c2671f25438625682b90b9e1872361d0e10d852eae0e78baaa2f719e426184f4a2f316b42d38b6aa17b141425f84e49c831a0433f843097bf16bc2d485b3185d273e4e985a7139d111e223844b1c812f662d085af0b5a2f7a5e9cbd922f22f4a85dc55b006541061ed846e9fc3173c8c84f6783ba3d9a7bfd0bd073d3d8e0788fe29e4f17842ae847b0ba53c7617d81129e0f07541174ef7853a035c3138f469b2b012404b4d5780e6039c0c58fa49a83070431e81be903f141449241d38b0a470a05dc0bb0172179c8f8411b80ba046c6ca92091a4d046e08d844b1aae3bdc21b92311ec6046c0e98f07103e04e46a04d5d8a5612126a0d229004a005c20392251a8235742a791cf24961a1c2914d418d12149429d8d409abb017c78e85811ab93c760818f7e903f3d8c918881f0d0e10dc08d8025002e101c8e791d30a2e208240fc437103e48c2783c1d3026e48c47b1811b086e009400b88211e0e1a1c28b91d723a53c1e21b923103a604dc40fc523004a005c203805d0cf2473c849881e9def110c08d4ebf8e3e086a1e3c3c724253a9e19191429d071acc2a04d958896046a36cc193075b1384090411b8236018492081d302360eb436c47d58326047a1d6c3ad017202dc030805f0faa04e46ca83b508ba3b7c7838f270536033c0c990651f4136563ea806100be117476f8f071e3a0a6c06792328fab018402e87d490130b0c1d543ad9b2a0eb44044d95878636526f5c457242d365605c80a90bce48ea6c7c2370ad920260308e411b1e0f0c03080b9016e02a402e8023242606fc29d869f070a096c11b845d1cf63afc6f58ef7027209ac4044d8f878601846ca83ad1b1e39026cac0b9015242ea6c7c0b70152484c0df853b0fef05cc34f43ad886e018491483ac8db3046c36c806108ba3a9a3eac45d1cf51b663ea86d8835706140d546d98236074c02e80611cf6061406680390db11f5622e811a8b8702e405b839e8a131b8c04143ad88ae338208dc06100ba348c0e98d7b02360eb469f818501c604dc09086f90e2a364406a81ac896301d40e78014875b) (ReplayFast.packedGroup 6 0xd8c1ae83c31cf2223445b8e69064a0a9c3f981031bf91fce0d280fd02de05246df87010fe63ae249ec4dd12be136402e881f1ce51ff602e805f09ba257c26c88210a161484731462ba2ae01a226ec05f00ba008400b84dd0c5620843fe8367111a044c0818dee8ffb18ac02f805d09ba396a315d2951a5618ac45b44dda3ea137408d89130c5718ac492811d104118ae28c917089bb208402f84dd111a0d9c11f81ff00be090405c80a900c20174737858112aa19c49f8932f0d1a18ac17644dd860e223401080170226040c49e87fd016e02a4030805f00ba33f46fc844b0b0212944aa867126d6166c9f8932f12a6150c2ab92450be223dc0e28d1312b224946f6836109ba06240d488b70dd24cc415087c524d14fde27090d88e5f1ac4397432b85ea0e2c19553f580c249529f9c06100be017433f939d0caa0d529b5c54f00c2017c9b553f180c2017c2cc44fb80c2017428084fb103d4fbe15c93eda32e098a91dc37d24750e4e0c68392a7cb04dc9f250d3812a434a98ac38326294fae3608f98a7d31adc3ee40878192021a7eac5e11fa948ce357923283f717b40fd53e781d2488a8fcc05923f144163589104a173063485c4fb580ae3ed29f2c18527314f8e228803d00cd471e39186db00ca001410d50d9827a471c2228f530fa6004400190d89ca301cc7285141a2821d62167c2df059e030a9f0c6b30a7d48ce33786a5057e48ca89dc38122754f7e33b861b0d4d4f762f28772a7b715ac9678402a7b30e0434f53d785fe0c6a3ffc6650ffd4f5685193d38336413a9e8c1bd279943de30590f6a79f11d429453cd87320e5c06148738a9e21ca9e5ce391afe04e473953c9809201340bb53c780f201fc248522f80f601fc2975221a45e48829e2c12909f14f0e0948350a7830d3c1198354a77f12848c953bda6ee4e029ddc38b07494ee62f2840526054ede33f822925c14ed60a181371a39155632a864d069d079e2aa81f70442079a9d9c7090dad4ec62c78658a73b19fc2cd52f9a5f22cea0fdc55503f615b292fc0ad24bd4e2e0bf817b01d63eda98bc04d0225499e3409316841f083c9c5426f849609ba8f5d1e71a7a47ac6834eeb84ce0e9275ec67d24cd277679c89dc9d6f1a5c0bf4de780fe4e726efc6970c5d372e6e58eeb1bce09ac75e4dcb9b96099c1368dde9b97372c1348eb6a75f4ddc3cc49dd8b3227747a7536782ba4d9a3ccc4c30f314bd64ee92f49f3b14947ce53ad855a0acc2ea53ab855a096a9d4c24b06e54e9e0ce812ea74b010c91253a383ae09829d0c19d01e204b29cfc19f1eed4e761f08032a73714345a74d119a86384c688813d1bf94e6607181209a87350c69481431c9d350e09b81391a854e5e1a8834d272b0684097531d8cba4e4432e938126391d263a48308a7170e0c9c5539389c239429c8c2fb0f314e3e23c848a86a70d4c1a5538d82b614aa9c5c1fd26f2042418d53898072019a3e0c7c10b814e1e1ef9378a70b0d449c1c0f50cb1483e221920ea7031a04933537f8ada195418c537d8ada19542a98555063e4dee0848032a6f30bf417f8032a6ef0c049bb4337866e19629bbc303006548f602c923ca6eb057429753738d02131c1818658a6e30254247536f973e14345bd40ed81da03bc32c536d815e02fc0e2536b8ce2166a9b4c303069949062a885e3248109560e78254a6cf132c295536584060a4a31ec5e30c79274e4e9850f0a0e2eea9b1c9fd0a0e2ff29a7c027269d277633e859693a7274c28189dca6c31004246535f8b4616b4580486f823621ba364c6250d914d7655981ed16054d6e0f48238a6b30f7c21853578a8e16fa9aac5a518754d4e08e8e72a6a34cec18c534f8032044c6e2534d8d6614f22b3c1030acd4d2e55a81ed16114d263c2878aa68f19c49a2c6b90a363dba9a1c51b23dd4d0635991050d494cfe3138f8ea67b19f432c90bb8ab242ea986c55b26190c3e0f6830e9173179c45c4ddd8d7e37723dbc7b722ed414e0f682f120a54bfe17892fea67707d41028032a67319fc1148559083a166a961c5e70925452e262914a8ee71ac4304862c8dc31dcc37052b182da1232268c66725850c3e95884d109a60c3a99bc5110a0a275299ac2f10a8e12fc8294c1fa65e307a829c66d20a646c2999c09102fd0c2e178810306154cc6178866d0f9541ae025906aa65f0da475d532d88da12327bcc6730a323de297fc1ed25fd49a62a385c084e707b49348272a65711d42965329895a0fb4242428f80c20a3a993c10303da159a992c36723954c8e1f48434a64305e40bd931f808a044a98ec4c503f94c6e262841b07e14c66103856ea62f131432c53158216083c18f4f498d1a3d24339851ea6270e2494253118c1618b2987c42308d14c36111859aa5cf075c973530b88464a62982c67f26094c262f2921aa60f17942b953058846166a8a4c65d0a9e4522981c2090ae54bee97d89eea603143428889caa5ff40b418452fd87fe15aa97dc50f17a14be62868b18a5ef017c120481b8236206a979d2f30a0a14345d852f5885a1662979cbd10a062fd2978c5490be617021e8c3cf046e0f42977c5b315b14bb658285b315b54bae56a85b315e5467e05380b1038a467a974c17902fa03640e252e7855a0972972c6950d4d422e32e85e521154b8e33f82290a9e165a970c59b0b2e)) (q (ReplayFast.packedGroup 6 0x21ec3bc81ff002a01046a549bb85f602cc053822922760bb412049299252472c74649299d1a24a44b6c35f10c5259e03c896719ea035c67d49678192032c6bb493380f201f467980cb1ad524a605980b106c20e7a438ccf31a8e09b46b048298cee155c4dd480d90522034746483786e2360a406d1cb00fa359c03c932f06ce0d844388235046620dc6b9828b1a9a099c40648718aea01ec69b807d1ace02cc0588019005235640e7871d0e3e3f2c4948d4d04220994438492980fa359c0e7807b1a6e01e467c80b3016209ac438c251245920de058802706c204b4691836700fa359c0538079046a08cc6b9828b1a9a099c433811d10e2453441b81c51a7d20a64b3897b1c8e20a241bc027003204dc0898d0c9053472c05980b1004e00a44b68837122e0d84414812d045e22f46918d59064e04742be8d831b2e24a241bd1cb016602c401380290b42247c1b0812d106e08bc4638d231ab20c9c08e857d1b0624cc6cbcd970d421a2a4b6c5a50b5225b24bdc9730b42391c4c74967930247bc4b380b30162009c014946f123616bc4bd92af045e23046ac8d7b06d204b46918327245951be05880270a3220b4097892f1a46047446083611af5238e2f588e2a5371a5c34e929aa8db1a5c34e946b87fe124c2b98fcd0fb951a62a785530d1610d492a5467a262123aa32c031005e0c12a31c5e9225d51862648528a8bf01f403f8fc0a8bb0e040ff828ca8b711b49ab54598a2a4d32a2bc6930d3218daa2ac5a313ed2bde9af8af70b4e2beaa29c0e303260482a28c65f1022040c43e544f81a2033c665544da036165aa25d0251d71512616e87dca88f0a6c10d544589361c3aa21c0cb2403480475c544181a24f8aa1cc1d723c54ebe32e872aa66b169c4f952a98a22414c2d189e6a0a714444f449eb8206285a4ebc51113d9275628889d6938719fc1aa49b385e6092c1bc49a98bba180c95449958aae183c2ea48239046279c89689ed28724ebc99a912d13da208c4f3865b0d5e19d41b389b31352270c4ea84bf0d3e50cc4f5854720a626841c28994a87f08a4a1ec60f0aae19dc2cb543b8d6a0df41ca90f8a4ff0bec93f5335a66a4ebe9d791cb13dd4cd689689ed1046279ca1c882313ce44b44f686950bde26842f089eb287626a44e189d503da19d499a89b2a8774ebc1b389eea87316b44f74e8b8be23a2a9d7c82313ce44b494cc5ad13d9277e2ab89cb8846183c94c49c38b5a16bc4f7868b139526ee30785949047153c2f5856b243607a420283fd1f7e4f744f6865d286a081c4d089a9104627bc357932f0cea270c4d982c3137641c2411c823064a4c0494989b313be4ebc9db54378c1e485a4ddc38b137548ae10185ed245550d610185ed0ad94ef69de8032a867183c61854318cf21aa2a17c5e50c5950b61b5823aa8571a740bd54299ffe3feaa13c5ad14d5021e38f86e3010d50962f58572a84703ac077852aa8430d64855541f8c02436aa0ec69b02f10fc623c83f0843b1604153821c9f8b3f1438e541b8b9e097244ec4a71139480e01e83db240650660638068a82f0ae413154159e5a0e2c36954138d6a4f3435451eda3da051c09e8e72a8230dfc0bd540fa32e096aa06c19f02c53ffe7ff82c4a8171604361540987ba127c20953b5806e019a1bac2f506e937ce6f993b51a09501e018802f060a40427c8c0750532099c7c852e9a5d206640bc53a781e24e9aa02c4ab07ce10d2a01d0ef0826500600680130fe144762f2911c9cfb177c73e4ebf895217fa258c4b11d7d4ffe34e8636a7fb03a409853fb834204ca8f0c10323c147ce06791f300d14fe624b84b4a7e3013c10843a98ee20ea29d9c5590852166a9b5c5e122714d6e2ab8596a3eb0dec8fa533186f6081c8fa52fd86ae3df28fac3572155478e0278de6a3bf0a6c8f15157832e0582375c3dd093e016c03b818b0dd5405e06b9016a013015480447418f261d02837c1552766019a7c0c07d056a030a75cc49f07ba1042072c0e5030605520f2c25f04b607942e943bb831604821d8c3bb07621a7a751c19320dd37ce0a1813d1be539f62a885d4924b24943b64e798c061752734c2c126b5257e333895f1f01398e1c486a89cb3084411e4e4f819e01a26fec6651f0936fe36d80669b03008400b811292bf07a411e4955a3be0e9249dce751d463602492c75b05e60dd2489c92b0b4e24c247bc7d90ea60cba46cc40d081e3e92192c325124a24ec45bc67900c20174446c4c309fd13ee1c1831e89bb1a0427d4325864a244c4aa84dd111a23643f9c67f09f70d648e844dd9226255427d88b7064a13744af866500c2017c9ce93f31a520e24410835d0a1623dc34287f30fda3e0c3b88137074d13ee02f891312aa018426e895f0cee166c2a184fb097e13424a9c5510bbe4bf2489c4dd12be046c48985a327ea254a6a1c67b23a134a602f805d12b319543268350927b0bcc36248d99042047445b481f80761c3a192c4dd064a136429047fd89321c3a192c4dd12be018402e83251cfa136440f4325927a046c3fe84dd12be199402e88210a1634a41928e4f1a22033446c8363062e23dc72c8f33034e14d601d87e300d21e7c36a87a3097e138c252853491b3017426e895f1042142c3fe893d064a350c332888d1f061fce17988d8864b017441080b7015207141da81c10742) (ReplayFast.packedGroup 6 0x2d4059807f00f2263c2d085a912e6248ca2f89890c3a17cc1258efb1bc2480c1ff8ef4905b15fc10e806f0d1624241ae807905b237249158241131e25cc11485a113011a2e72383a10afe087403780b50166029c03e898f0d1621ec17682c3105a26042d0897328be262430e85f310d63bb2416c019005219fc11491cd1cb11a2e10e806f131e0e842bf868b12e616844c0822910c64e72345c5ed04061a2c90d8836900f17bc14947a5849650522bfc21d00de217c10e806f119a20f40588027025a02cc3d2890906d615fc478839f07163a6c09e8e6a8aff0dac48488cd107a02c4013812d014e07142bf88f1071639ac08e90a512711e961bf934e80df02c40138d2b025a201c8ff80b3014e00641cf882d021a06fc423807f00f201bc03d87a51b3a381c7018e051bfe031c01b82a3030e112c24f9008905b009c03c801900f620b2403c079004e006403d8807105b20b40898176905b47fc05880a7038a1ae433a857f250920a62258dea900f47fc05880a7037e211c00c8027021a201c4168829109920b6058802723fa0da409691e6905302cc05880271a5604b41cf87a506e220a23d2c07d1c1a1e946f848299c2237dc3d2c13d100d1bae02a807f00f201bc03e807b1d8a3a246e88edd1cba3b6c75681cd018e00dc073844b07ba18aa127c5eb20450876375821d0cea1a54811421d843a20b4345945f131221ec12788f1049620a42f286b10c6d093e10e882d0d1621eca2f898911e2092c3d28233049d20a64148981043a517c4c480b5016601f430e898f0be6219c77c482d90521bac10e945f016a02cc03e882d23fa0b9c16c8989130223c430e898f10f6092c2f98d6e90cf1604763482d90ce0874375882d105220dc16e887b1302517c4c4807d0462221c435c24b11e1219e10e86eb105a20a441b85e50ada218e329922f12a120de41689810166029c176898f0bda080c2d4857307fe248a416c0b3014e01e403e8675255e1a5434b936505d920a637592a104391bae10e86eb1052153c4169435108120b62a780b301620e7ca1a80b3014e1d5c17648298dd60874a2f80b300f201f4014822f106e218c2bb8871046e21d44148887112209ac433886b105a21b2448cd4d0b023512443cd670b02353a43ac57700fa2394460890112ee21d4125838b1ac921c60598029045e472c4c08d530b0235ea431c841106f08742f686eb28be02d405980b100f201f491d943504060b7432682930c3a1a5c1cf86a68adf19542b7482999f2160467846eb8dd608743458576902f17ac2b647a580f201f443887a519de099c67a47a584d209ac6a446eb843a517c03f807900fa01ec3d28817119a262448491b511e220a41c58d351aca33dc6c28d711a42093406486ea905b20a41c585811aa9205e40b821c905301f403d8d67106e34da40bc6af0e06472c337945f016a02cc40b8233239a44ac30e4817816600a411e822f101b17ac90d47a580f201f442085ed06fa0a42345c07900fa37322bfc0b301620e7a2bbc0b3016221041cf44df8ca24822258cda10aca36b21b7c6bf22290d0e4bd8980843b12c410e880d005601f4014868b0afe16042bd85771a5625cc47885a1131e1ac44ad85611312137c1a1836f1a9e0c8c03f807d1ad2359424f83451a3635b4073818b09c214e46878ea286870d0c3d244df80fa01ec698836f8496512443d43438cf601f41b8836f189649a43e287cb097a19644a883432346346c26f89388f4b01f403d8d4f06e234ba345cd2b130112c610e880d00560064258858113021abc3d2892f0d16225c48d47a58b022304058807f004e01f426c81350f4a20b408e8d1b1a4a127c1ee8fc508251e96221882d023a349a258c0b3005208bc25891b51a3112c60598029045e357c03d8d2f031601fc6ad83dd093e138429c87a50f0a11ba127c07d1ac508762ba880d0cee20a44948757110e08744b98989131e16bc25884eb049e1ad4420837d21f1093e4b9824f121113ae114859b0caa0d32258c829131225cc33b8575016a02cc05880a70962242412782290b3619541aa9169214a2582127c8f100b601fc03c806f00fa01ec46682f1236a0e2c67b8d851a6a34846b2849f07ba039c12784130ef2005402180410f6d12c61ae8862843b472c4b691cb0eae02c40138361025a0c1c2ba807f00de01f403d84eb046a08dc40b821d1a6235a46b289331a9e351c0c6849f03960a9c3f8421d80fe01e403d821d19ee361469a8d211aaa352c1ee80e70542073c02084b0843b01fc03d83711a5e34e468a849f07ba0c9c45e88c70b5e087240bc8e111d616bc469934711b513ae0588027025a15d402d807f00de01ec4b3889109d635c46ba8d331a3a0a8c0c68371093e0f747e48817115a3f1c08e841689d715d44b388910162009c09680a700f2006403d88ab11664d1c0e2811302ee211c67e8cff19da34240c584ea9167247c46988b311ea189c1c58d86915700ac00c8437112f101c90e489180b601fc037807d00f634c46b48d651ac2127c1ee818d053a3f247e38413088635aa443c7570cee22ac8e58367112e22942d78887268e2242455c973131222ac4dd8eaf06c649fc42049bb931e16bc2ba890919e60d644dd4cf380f623c402d807f00f201bc03e88cd236a0e2c67b8d851a6a34846b2849f07ba039c125824f0826)))) (q (q (q (ReplayFast.packedGroup 6 0x1052258c7f50336367c258813d19d91fd667687f500e636740cb8d9f027a034a3facced1b560aac0c08da9046a08cc6d38da11b6e033c01d84a91a7240223e9c7651b4d12c66db84a9033e36740398181017e33b406684b10fa5034e3b280d287231fd46ce40d381a636e46768dab030202f46d3829d1a8a0c8c1c84d4599da36ac1d1829d019a24046d0803b285209941338da503ba3cdc795825d1b5e15d42e790e31b61034e67680cd1b561d946d3862301a61cf44808fdb1ff6368269ec0751b491d9611a8da8872303341d187650721239631182c88fa74e4c69e8dae896302fc05580bd016e33b404d82a505560a7c6d28dab1b4e077483981a1033e367c6cd8d9d22ba36dc09e82311b4200ec032900d0daa1b7419186f70f7a08bc3e986d90aea136426d8daf1b6a439c6d684b108ae23942da4d3d80e639447fc84d909b600f46da90e71b5934e622e8db29a6f0aa424a85fc9a6b34dc2c88d349a6f13640188d331a6b4af46d74d33895e10d2698c0dd1fd534be257861c9a4f1a0c2924d25886e115c21783df1b591f366dc86250182108c3e6421f8322015c19386fb1f923f5c7ef800f043d1bee004800b0df51f3621487cc9a1f18947a347e19b360d146d5458f99da16446d780c50076112c03486d50dba163c39f8da70532099c16386271b65163e6d9858f093212746d785911b71163e06e8d9f1b660314055803b0aea01d462f8d0f1b5e0cc426c87e105460a946d58db90b12163c69292bd1b3534961a281351a2b03cc9c147e180aa1f843d78d9b0306061c6ce8dab068a451a687c0dd1b3e031402a80750b2236e415287af031236da686c13d1a1304b46cd4cff8532099c81e9428931f1364270898e99fb064c0c781891b36367486b8d9e99f71ddc4a58f371e5636bc2ba844b082933e60a3806c99ef12746d94cf59b5208cc6d04cf38b76098a678c07505463f22677c49b1b6d33a68089150997336a419e8d9a882716042094cb5a1be33b44b989bb807626224c7c1351b352626068806892f7035c81349778b02086a4b9c44519d925b613382c692cf0cf46d44961832e367a4a5c3391b51250e02c86f30fe21e1c0098472927301d491c49339b4a450c6ce492f8026074a494c4991b6517e6311857d0536246c03a800b1b4a3d7410d82b704ca1c9c12f87690b7617e248dc29b00b21fc47c781c9039e09947b48da490db15f443689118002002c75449099b3645cc80948f58af6110c24c88f508263f1c48448f58886126447a89098f1a405a47ac00701ae110c7ed806919d922766d3829f01ae111444e8da311ea24061198da891eb369c222849901ae368401d80690dbe1e4c80b48f1830223c46cf8fa701e204cc6ce818d1b560ed48a9900691e3060c0c38d9d1ec636aa475c1d31b5d1f36155849d085a10bc26c85751b6e06542fe85370f521f32472c6211b6523861c28f6881170e14045817e91b7236c6c684451e45236e21c843f1b31233698092fa918f0c647be804b021d23062f482dd28b922f6783824291673a8469e81411c9522b60668fd8915713cc32c4897a6ee447a448c4c312ad221e095868109f121ee358943090eb3a746bc4873a2ce01a2438c4ed0272321a436c2a90dd121ae0c5870d02a9219e433857d0b0233a2433ccb90af632d2431c049275d217e221845d18a9213615291628c0318049ad48479332040c508483d85e6478241bc04d206520b61738242900f08a412046eb84960b0ca0a468b8bd621ca2cacf311ee23cb2123c07900fa469a037d1b71c8e252c72391b700de16cc2ca824712211656037894b0b5a250a28cc5eb20710a2e35880b4848f01fc03c83ff091902d62f3862c80df091c4b0806f003200ac01480270516470405a84350a3247ba145c2470ce24cbc14585950d1a091c053828b003202c499781c500f201ec0bb802723b9165634b919e85170a2c05a802b00de10b4123807f00f6466c52b428b80de108c05a807f00f20a2c8f7434384d609a470c428ba1ce1232123c06f016a00ac746914d085a4d1c21a421d8bde3d02037c06f043a0a2c1a1806f043a091c4c08909266225cc2d088b9131d0d0e0378247043a0e8414583590686081c1218e47106d0d0e12383428aef00dc812941885170d648e5421d80de087499288f0843b01bc759821d264a242210ec247016600a4117806f236a087405880a707420e7c1459325119a0e2c41e85770dd6160473b811d027a24e475290a5038915de037820712f50a2e059806f0742091c014822f014e26041b3823f048207fc17686b71d01091e03793250aea01bc10e807900fa23c434588cd048e1664124828b108221ec2bb890907161f044c4824b0b2a37623e0c07f00fa46f22cac037018e01fc03e8ef321c63bc2145c07900fa07fc89d82350515092632886550b29091e10e806f0d1601e403e8247070207fc4034247a36a233447880550166029c03f807900fa01ec420887b0aee24241c58609131e0bb41618e8f1dca3c0c6f28f051cce0924123849f07ba031c01b8d568d1723c41ac82fb045244ec2cc939d048208fc43d85f10a86155c16081e9131215fe137824b0f821cc2037c21d00de15fc345890906ba20b433f839509d520b610e806f0afe1a2c484835d105a0e546ee837f10bd20b610e806f130220b443d807d11e2) (ReplayFast.packedGroup 6 0x36dc6d8818f1f7123c624a80f11b3a026c2c283491271173612a8dab0b9a36a419d88f08b9b125469a8da300b203c46ce807301361bc47e486f31f363f1c3c385cd1b722e2c2558daf1b66161449787d119d92e2e0788d9d1a6a368c01682631b621254039809b00b21bcc3c385bb08e1250e1ee847288e3125423845cd892a00b425784ad1b5e36c41ee8d4684ab34d46d1805901e23674039809b01c200b40c68d4d1a96356c3868255092a12bc25686f31b5e36dc6d8878724520f741b88d5508e509566ad870d1a9a352c0788d9d031a34d46d1807301ea03cc04d802d18be09542ba90c11b5e13cc6d282630b76173c6db8db1094a250a279c18d01c20dc40ac42559a9a352c0788d9d00e6026c0c68d351b46016401780f301ea2e2c37987871ab61c34070802d18be36dc12a8db124520dc46d282630b9a16ec32c847307ba36bc2798d3284ab36746ae80590b76173c12a8da49717317c6db84a5094236bc6d888ab9a662e2c4554d61925236ba6adcd4b01e236740c68d351b460164039809b0dde355e6db849b1b6535366a58d4c9aab16ec1318da49a9b36e40788d9d00e6026c0c68d351b46016467b86f10f5636dc2be809b1d7e16ec0788d9d031a34d46d1809b005a098c6d28cf7127134d64b38d348d8f129c67684450af61b1a69ac0f501e600b462f822f1a6a36bc2c9c58b0b26196269ac0f501e600b411780f11b3a026c6a583491a69352e1dd8db29a8f33cc2394d3598be0b7c6768db9094e15d403990028693063c6db409b852e0d2469a8db9005a026c6a3860f045d351e04d87651b4e0a746a54d37805e00b48b585910b960c0c69b4d359a6a026a69bd3811a650d2604d83491b7234d614f87d28b1f34d4091434981360a5c070802d0b1e12bc2568db31b5e36dc6d88d37045e0c8c22183491b3613847518d359eaa3ae21a4c02d01360a5c69b822f18be03d41a483451b564fbc69a4d378c32163e04d82970042009c01680d30186098c6d282991b4e16242c78cf48b130ba430e42df8b124ec204dcda30536369c0698027052e351c67682a71b5600848c48d9f018636cc1508da5055236e4051809b005e00b462f82631ed2173416f839f06064e0469b860f1b6e03d46998d9b27ee36ba6a3cda3055236e41508da5052e00b430a82629a6f1a8c2e686588fe3126c0698c5f06763f8c09980f3098e136427684ef1b5e196422287f11b623ae483c877c8fe33f8c01780d3067604cc7b187f11b4e2e2c6dc82a9046a368a5c5c4ad0b9646423f8c29f053236e47f08da48ed30654478833b1b55156e2be82a904361c9c3b48d3683bf156c2f88031005a034c62f87f11b3604d45c5842b0cfa108c0ef92f48fe315d43f882231b451fc66a283bb039200a401180d305521fc403a80771b4a36c415681d7095636840618ced01ba367c10d813d1f561b547fd47f1855212741dd81c90fe135160c98db69a730c0496892d69a6b0a8c6d249098aea16443e88dae90d712741558fc8872301d41338f8e81a733b469c8db319de33b44848d9f1b660eec0698da3072201cc00080091b3a06740cf8d9b1b5604f48e990cc872336cc1dd839101a6368c0c086e9054e36ac0d0819f1a6a366c6ce915d00da21ac36d49099b660eec1c880d31b4606040cb819b19da36746d58073054e1ba21ddc0d119d90e4667685751a9a36bc0c080bf07220eec217913107be36c46d680771aa90e460698da3054e085c6d58d351a8e0e421ddc5751aae36d46a283bb000224226abcd4d1b5e034c6d1818108c236b4436803d1b72402403a807700e636946d88d9d280a43840cf887a9aab00f48044d4d9b6635346cd81991b3e035424c819d1b3a01cc0c080d31b4601640d08dab054e1ebc3c48f9719d9353e21c90849a9b4af46d98d4d1b3e126406a90d919d935366d9849901a6368c0cb819b19da36746db8dab01a213843eb4d479f3e01b269ac19b0342367c09e8d9a92c3460c6d243bb81a6368c6db845f00da1b547ed86f7231a36ac0d0819f1b36367426d915d077524266a280d31b4601640c08f8d00e636740ce819f121121b6154886c921324246d540d38302034c6cf8197033633b46ce8db71b5601cc6d482350466369c6d080cf053a00ec6d988e588ba351a069cced01a6060409e8d9b1b5206840ce82351b5636746db8da700e636cc02a845d0963126c77b40d38fa6034c1d6c0cf19d9034e6aa8181017a36a41198ced1b4201546a786dd1b6e1cfc1d68dab053a463c6d880d31b3606646cf83a323863e4c4728da504ca36e40ee941a81a736a41d68dab053a33b46a786dd0e7e36dc4b082331b42355438386f70962034c6dc8d9f032e35348ae82c50db2099c6d78f371b490eb66aa86f712c206040d0819f075a366c8ae8daf096204846dc8d3522d535360c08199032e066c6a68d9b1b3a45746d5838b02b10eb60c081a1033e366c8ae83ad1b6d355636a8d4f19d9239614f88e49a9f1f4c4b080bf017a033c86e806d1ff636b422f844b1b4236d46d78f070b22439c6dc84ed0962366a4b0c9011b4225843e94d4d8332065c6cd8faf1b392586676803b0646033c03286d50dee0e446d4833d1b36403406989611b390e460cd81a1033e367c1c88d9a9a97252c6d54d4988ba03446a3c49b201135166da9173028e06646cf47f589c2)) (q (ReplayFast.packedGroup 6 0x112c67641d39a96074a1a4c5cf282d074e07a8d9b032602746d784e1013604862c090ef2802105a009c121002636e407a8d9b00e602746d7809b0042009c06982b31a96074c06180dd19da367c6d9813d09324e4c6db41d3802636e407a8d9b031601cc04e8daf00ae026c24a84ad0de636c46db8db30f020f742708443082104866d383ad01ea366c0c5809b00e6015c1a486f30f5a36dc04e8daf01ea366c270818b0a71004e6a5809d1b5e129c0908da30b0a03d46cd818b00e6015c04d86f10de63e6c3c084f303a633b40098005082e04747c644f3813a36bc25380f51b36062c04d80730242368c2c287ee8243352c1a480f51b36062c039809d1b5e026c0908db919da15ec801412180e603d46cd818b0136015c09083490dde3d4c04e8daf01c200b415e822f064610d67518db6869302746b042d78fea36da090c09d1b5e24a46a5857501ea366c0c58073013a36bc04d900319d9027607a8d9b00ae026c62f82d70aea355c04e8da30b2236e40908d9d00e6062c6a586f10f561d946d386230bf9048607b80f90b25027607a8d9b1a8a03d46cd809d064e36ac04d82d70aea355c1a4832301a636a409090991b4d048607a8d9b013a36a41938dab19da355c16b85750136038401783ad086a12bc27983b51b3e04f48e38f530242136421684370b9b244437444f385ae026c6ab857501ea366c04e83271b560d2419180d3073d10d61d68d5701ea366c04e83271b5617e46dc434985620adc6d38da5075a24e216bcdb31b6e0eec07a8d9b0326126c676802f05ae10bc21b843509b203d46cd809b01c20d24090877b1ea600046df4349805e0b5c2178437013a0c8c07a8d9b01a645cc09e84611b52367c6d6803d09b6368c19383491b5636e41da903e89b7026c7958da500ea402216bc09d064603d46cd809b01c200bc01680c1015e125425584af045e36dc6d88db31b72368c0c9807707760c9c6d58da905ae1dec1a48431200e33b409e8d9e869310dc4368cec85af36cc1dd80f51b36015c24a8db70326026c2558db100ee1ebc36a809d005e136408e84db086236d42308dad27c633b204ec0f51b36015c04d80e1005e027424a84ab095e36dc6d88db31b72064c03b83bb0de63f5c3c984d905ae10c421b862127f10b5e04e8db701ea366c24a81931b660eec04d84ab1b6201dc02b86f10f5612bc6dc8575024718842fe409d9b6636dc1dd802f013a10bc2ba842d098e136407a8d9b0136038462f819309363f5c03986fb1b3a368c07b8592813b03d421b81231ea61b6c676809d1b460b5c6d3834922e6118486e8dac86930eb403642d7804e034c62f82d7055e406c67b83491b65027667681231ea61b6c37e8f9b086e026c2c484f31b4e027416b44f3886e026c27980688b13393c279c0050431048e07a8d9b1a8a16246d5843701ea366c04d80e1005e00840138123023e136421a8ced0aea45cc09e90e71b3e36a46d68db3231200f41dd8cef1b4e13cc3138da32012164419c86311189162621b80f51b36026c070802f0322252408f84d9086a15d4676917321ce36b46d98cef007a0eec16b84f31b4e368c3138591201218c411488c489e724443f742d781ea366c02b809b01c200bc27982af05620ab46d18dab1b4a064403a82d71a963f22279c0f51b36026c0708021004e034c06180c501ba36cc6768d9f027a061408f8fb51ea6000436d845d00cd11c63b28da28693125c6dc8db10b2234dc2c442d78df23f7c091906117550956193821881eb026c070802f18be03c407980f51b3a01cc12a82d7069236e415982bf05720af46d38dab1b4a368c1d6837100b213cc2388daf1b6e22ac6d8922909423ea2238c255069236e415e8da3057236940e7809b12ee09541a48db901e2367415f8dab057236941b882d701c211c438f44f384aa0d246dc82bd1b460ae46d281cf057e36ac0788d9d013615d4279872104350d2612a83491b4e0ab41578da51b46173438f85ff0aea1c722ffc5cd0e3e09541a48da7055e368c1568da5039e23ac12a83491b4e0ac42f880c1005e43c421a45cd81e2367412a83491b4e0ac46d582ad1b4a0dc416b80e108e31c240ac43498692368c676805501e2367412a82bb1b560ad46d283ad01c233dc0a94349875a36dc2548ced05ae01640788d9d00e6026c7e48fc70de23e6c06983491b5e16140e987ef00260c8c20b84d902650d2616b82550182034c4368437210613b422f8db485af03c41a48d9c84ab03c46ce8349004e00840698471018617346cf90df05ae36e46988da70c4a127406282551b5634d46d180f11b3a01cc2ff891a8b9b0b5c6dc8cf701e236740c185ff05ae36e4013802101a611c406180c51a6a368c02c8073013600b42e645ff85ae36e469a857d1b45173637889390f56369467985fe85af009c01080d308e2030c06282551b5634d46d1805901e2367403980f501e6026c017802d18be1a8c32c8db7031e17346d884a1231e1bbc37886f30e721ea47cd87870a72136447882631b4a24e48108575064618741cf861f07420b5c1648da691e316ec2ab84731a660f746d745cd8b963572238cd351b46352c2e68da5092a01640788d9d00e6026c4788daf095612bc6db8db11b72063c2de86f30f0e11c2478cd351b46352c2e68da5092a01640788d9d00e6026c4788db9095a) (ReplayFast.packedGroup 6 0x62429b42d7813a11c436a80f9013a03746cf8db3071a13640628ced058a36d42768daf1b6e12640c48121054e36a43f88daa858b116c67c409d871a0b146d784ed1b6a33b422f838d058a36bc6db84ed19da369c16b8da301f2031404e878d1b66126c25942c587221b546d382d71b460a6c1c684d90b020b146db43918026034c0968da705ae368c1c684d9064636dc14d8ced01f2129409081891b3e437c4b9828f0b12001c85b8726824303e4062812085af004c069896702590b16252877701f203146768055082a105c222800d21be136c3d741cf85ae36da07cc2c5039e03e41c6c01301a604ba129c3df085903e616280f9039f35146cd40f99b66355c1298daf01f2368c0e783ad19da13b46da845b013a1e3425942c59b66355c1298daf00c2073c07c8da3053633b41d6801301a60e446d282c51b5a00f4228834720121b5403b800b1f5636c410c84ab064645842798daa858b0e446d2807d1b66355c1298daf00c2073c07c8da3053633b41d6805501a60f7c1628fc900ee36c42559161018636ac15c8db9071a15d43e68911086e3d3a1c6c0f91b4615f417142c58722369403e8db304a636bc03081cf01a60e34162842f22c2030c2168dab05721f32162c38d1b66355c1298daf039e03e46d183ad095e12ac6dc8db10c4a01dc1dd84310aea0b1448d8daa877713640e780f91b460a6c1d68ced00aa355c1298daf095636c403b86f30f5a36cc29b8db6872336cc6ab82531b5e073c07c8da3053633b41d6805500ea24e48ca8fc90aea1eac7ed83471b5a0f7c1c69131237e36c46dc85bd0c4a17ea1c6cced039e03e46d18db31fb60d1c6d682531b5e10dc230809c868f00f42288988858b355c0e780f91b460a6c1d6801301a614e43f742b58646004c06981191a11094e6d981cf01f2368c14d8ced075a111424c940a826b01543d78fc920121bb436a8fdf000a01b408e821881f3073c1608ced026a0af46dc8db301f222746d740f9858a04d415e8db9039e36cc15d8dab056a369414b83ad19da117412982271b4244c407c42c5826a0af46dc81cf1b66189424e82b51b4a01d415d8dab052e02cc02f83ad19da10dc1298da103aa23d46d78db719da0154009819511ca1ebc01a87890ba1094e03a80550076099c0e680690daa1b74394873f04a63fc421382c5071a17d43d740f983aa073c6768135056a369415e8db9018202cc02f80131b6216f407c90dd1b5a013c01983df07ca36bc2ed844b0af6089c5ed4135826a36ca16bc3bb1b5104d602f81cf058233b4069806f08ba030c09a84a31b5e23d46dc8391095a08bc6db8db106460f7465c84e10b1e3ae400187810dbe0a3a09acced039e004c06984a71b5e1644255842b1b7236dc6d88229026a0b5c1a344a78aea1254676845d039e23d46dc84ad1b62402c7e3878d12f5109e14c896c87771da416bc1931b35073e0e78da6851f11144c441df9a1a367a0e7c471039e01bc069857d0b0236e46d781d385660a3a0e7cced039e017402f80611b36352c6d18daf089636a411b8da1039600ec03486d50eee3eac10d80a305ad073e2ff8db900de034c0e98da3039e40540618da51a960ac403a871d1b563f7c67b918d1b6d074e0e985ff1b7201bc069901b03be36bc1188da11a96129a0efc4950026109c6d983bb006a3d4411581de877733b46d9845d0c420eec43941d383a611c2253cced089600ec24a801301a601a436a87771b6e10543fa8cb9131d074e2ff8db900de33b406982a9039e40540618da51a960ac438e8dab0e463eac3d486d503a636bc25386c283a733b46928ced00da01a401e81d31b5a45cc1ef8461085d073e6d986210ab6073c6d2918303963682361c44b0d8517fe0378ced01a60acc6d980c3077612bc2568daf1b62402c3bf8f9b21c600ec6d082311b461c744b045d1806616161ef83e71b5a36c422793f88a730c8c279c3271a1113be24c84392099136e0c48d9e872336dc02d83bb092a07540ee8da11b4a0a6426d86270721136e1ee8cfc8947369c31383ad095e12ac6dc8db1094607540ee8da10e763692251c4ab1b6236dc2578db9045e0f74676834788ba0d1a1eec193032a1f821a3c05500ee0a7c24a8d0e813b0a6c1d6801301a63f6c7ef806d0b1202748b943378aa215c216fc12f025a13a4277833683a7004c069812f09b21f6c6db40f981a6017c7c08da50daa1e0c03780c320360af46d38db90c46128c42640f58312463a04ec3230259026e90a8da2802702746d789291b6e074c6d18013075a1f4a009c0131b3a0f741a38323005a074c6d182bb045e317c07c80f705be136c6d280751b7203d46cd8193013a36bc04d86c71b65136e8a186b5224d0d1e0e98da307ba0aec07a8d9b032602746d784e10026367407c80f7013603840168c5f1d461bfc3c08d4b1fae01d403b800d1b4a36c420b8575246e08bc2e883470cb10f766a58dab07ba02746d780e101ea366c26d8ea30dfe1e0437c81d31b46064c27080131b3a03dc02b809b005a3f5c678800d1b4a105c15a8575045e19ec1a743dd89b602746d780e101ea366c75186ff0f02074c6d1819309c2026c11a83dd1b4e10441d6800d1fad136e0e98da301ea366c0c9809d1b5e138404d83230eca369c6d483ad04660f746768da1007601a436f84db20121e042ba921087bb))) (q (q (ReplayFast.packedGroup 6 0x2ca45ff8423045247321d6c6610b5a0eb48e7893e875b186430d85b30b5a01bc33286b322020eb45f48fbf175d0eb6359863b147d0e466008beb28b22f021c6c53f0372296a19fc63918090cd60818a1485af040c505421f8a22087a162c07f00be0af495242b58d2a1a741e6421f8a0e2fd20efce711c6e04e46be41dda66e27ba09dd3cb027637d40a28d1e8277050409d8d0683ab1b041bf9106839f236c2288d9283932bfc2d38b0483170a8449c4155a3da22ca09ad02b0611048632f93d8823f17b42b840f985e247843f28f3281bf11f484d40d3812e02b47b2825c813f1a54245409d8bde4dc204dc6550c9a0d32045c5f30a9215fa031c5ed0406486a01ac49b032a1eba009c2bf230d003e24d80cb02aa1c4438687870dca11bc003808480170dec97e40098bde124a002cbd317ba2f645f240038006368c3b280090009000e6d480031b6633b4051800b1b4200ec22e870e8017000c14d82371b4d002600180f901ba369c14e8dab0532369414f8db90536368c051809d1b3633b40048daf00161b5495e8cfa801703e406e8da7001236bc001829b1b4632d467a400980060a746d582991b4a0a7c6dc829b1b46252c79b400581be03e2001cd57000a368c007809d1b3603e40568ced01a6000c09e8da91b3e0ce48ac4003839e003c0028da30012018c6d3809d1b3603e40628ced00aa3e3401a8003007a00ec7da8dad1b420c8c0ea4009813a366c07c80c5015a33b400980d318be01d4039809f000200246d28d9d00ca07748c586d51ed248dc37b85e3023e022c1d89064800b003c04e8d9b19da048436d87171b5200141d083b505ad001667680d3000a36840e580f9018a02b400781210daa3eac10c83230016026c6d38cff1b4a086c04e8d9b026a450c8fc818b1b39002e04e8d9b000a36840e581210daa3eac10c8da9001e03e40628ced00aa04f415a8d9f0f5e0ed40054121800a3684676803b013a366c07c80c500ca01a409e8d9f08ba437a002c09d1b3603e40548ced0026077c09e8d9f21be087c36a83471b5a00147cd812100ea01dc6d294391b61048607c809d1b3603148dd8db6800b03e404e8d9b19da077c09e8d9f21be087c36a83471b5a013c002878901ba369c0079173018a086c10c8575056a04740908daf0bf2189c2c28461237e36e2002cced068e36b407c80a9014e004c0e4800500660a3c1ef8dae843f003c676809d1b36077c6d4813d1b3e0ed407c80c500aa3eac0058d450f5d002e03a8073001636946ce8ea70431077e007809d1b3633b410f83a103be1b6c162871705af367c0c288ac83bf03e40628ced00ca073c00081de858b0ed46d4421f801e02746cd81351a8a077e04d8da7013a366c07c80c5015e33b402a87af1f923e3491e86d51fbe001426c806d043610dc2058575086636ba09ac09d1b3603e40628ced00ea01cc04f8da51b3a3a9c7d0409b801e02746cd80f9018a33b406e8d9f030a3e846d483230766018c03a80731265018e04e8d9b01f203746cf81851b6603140578ced00aa1ebc7c686d5000600f403682c50ef636b42228db509b2439c6d7400f813a366c07c80c519da36ac0c8800f1b4e03746cf813d01361f4c007c0f9018a33b402a809d1b3636ac0c8821f1f923f7c37c87af0daa04d405781df1b5a0b5c6d18327242a1fbc2c482551b6615d4031800f051e25246d784d920cd0b5e09a809d1b3636ac0c88ced00aa03e4062821f0f5e1b540ef8dad05ae00d401d8da103ab075407c80ad0152029c6768013045e15d40198de707be36c43f48dae85af04d404e8d9b1b560644676805501f2031410f87af0daa004c0698f8d1a1a367c19f90de83bf33b401e81de843f04d46d5809d1b3603e4054801300ea01dc000800b1b4a36c410f8da103ae478c6d681df0daa3eac12a89011b45077e07c80c519da004c069834700ca437c0ef421f858207a411e80f91b5604d410f8d9f21be33b403a8da5001a00040628f2b0aea189c22e80690daa1ddc3c189090bfa36e210fcced000202746cd813d219d04d604e8d9b1b56064407c80c5015233b40098323026a368c10f807500ee00246d28db103ba0b5c6d691e31b420e3486f8d9f027a0cd21c6c01300ea36940ee80771b6203e405491e31b4200240008323013a366c0c880c5015e33b419a9173067e1b5437b894909b2439c21a8dae867f33b407c80c521690cd608f8f9f1ff50b5e10f800900020c8c04e8d9b032203e40628ced05ae369c06e8db31b3e114409e919900cd0b5e10f8009064602746cd80f919da0b5c86f8d9f07463fba16bc0f9018a33b422882d70dbe1e4c81342d7868e33b210fc09d1b36064407c80c519da01543d786d51b66087c1a38dac843f02746cd819119da03e406280a9014e004c62f8da9066a0cfc10f8da100761174804421f83aa33a209ac09d1b3636ac0c880f9018a33b490a8323013a366c6d5819101f203140578ced22e604f46cf90df01ba369c10f82d71b5a439c6d78445026a000400590ad1c9d0b5e01e834708a2402436a800b1f56086210fcced01f202746cd9173042636ac0c880c5015a02a4053801301a6317c26c86810fae087c1aa8d9d0aea195c7bb82d70a52424c1f3843708c24ddc01a805104024024a078d3c85af448404ec2d70f4603e404e80dd1b3e36cc1c684d91b6e) (ReplayFast.packedGroup 6 0x12cc3c6878b1fb61e14371800d052e0a8414d82a91c4e38ac71e80f51c66048c70d881f1a0d048e0eb827704ba11242dd89431c6903d61548e3d086e12bc68382a11c4e01f41538e2f053638ac14b80f5214e036c854800281eb341c8f5806c801b38dc71d849b086e383c06a84b30f121e8c3c887ab0f1a3f1c0c4805901ea1ebc71a800d1c7a15f4091400d80e6380403a8e27001a38ec70781891c6e126c21b8c750a4e104c71945278572173c7b085270a661364a02858d27d903d624b80d501ea407219ac3351335141e28389b90a0a26c2283c5070a222c9a1a1c343000528965598ab50b422aba509c3f9271d27ae03a80711bb52446488901f1d71267635e879b8c6e123c06d811e8e9b1ac48ce474386b2451208fc48f1b2a122a023d29b070a29e40238a4b023e16bc537411f870a29e40238a4b14f216a44f5404786fa0e1416b8a55097e0e0450b8a2f05e629a452f8a130e9a29bc1ff8fbf023e3f0c0238a730e8611b482c8a768e9b0df41c0838505ae29545178a13097e285c1798945133a141c3ac87450e9a1b143cd854709ae448c53b4a13942e0bcc51d866d144a4f8450981a5133a2a268f09154823f0ffc34d86970d3a150c08f82870925284e1c489ef8cf6428a4f5c06314e5274e2ff859e937705441f549ab85ba1a5c895498f8cf20f7c8b7842e924b183c86d43eb924a0e9a16bc2d707d60e1452b497785ba44aa4b9c6790d524f4c741496d8d2e4ffa16bc2d70a021a5c29e49678c26436a44bc0b326ee225a4b0c1f3040200ca44bc6811f5a225a16bc69705ae14f24a4c19b28610b5e1f583850702282c1c08517070a0fac52f899314520cfc16b8f8487d70e141be83ea928b27ac4ce493f87160dd21f5c697226e19e435483eb12910fbe261894487d71a04261869b0d2e3fd489b86a9127e0e6c1ce894b0a5212b486a83ef0b960584890802d07d6161c2b0946d0c3925164a285289297130c89b867921aa13e24a4c19f0b310a8e15382a31d852516261913721aa13da49fc4c3226e19e43549291033e434249cd0931267435489b492f8ca2192c32b93ec92534a3c5364415840e105212ac2a704a9246e23c946090b317ac42c4911893e464a484c45d1375156e323855a8ed317bc3b449018932353a251c6b1094523fe1ae943a91eb031c9da48f1806e5062475c67d276523962ee8e788d871acc36148db8bbe425a45ec679215d22ce2ee941e82cb06740b248ad87064df2455c05b2171227e1819384913b03247dd489b8cbe4e42439c71113a521b63589310909b17b494b47f58bca4a9a3f8c6c11511022604492568fdf3d3c24747e9917a09023b5c04b0ed51156250904126921f7a226c1d71ed10ebe1d783b90d3d112615c85cf21f9110632791d6887706546e341cf839e236c22484410876362a0e7c1cf0fd211542268d908fd33c7c22d8d88839f073c790455b8c9a19542ad47e187161e823edc673226e4a147b190928faf0e247b947d385ca06dc1ea47cf8cba39923e6c1d7282d1eb6235906708d11ea61c294628393072457847a185ea3dca3c1c6c10a81072635981c88ed30ffc92447658ce23dba351c65d23f5072629e81c9160e146c56d86a303922c1c919889b113e1d92351c769160a1b0c2d48afe8813040438741c98a7a072455e90ed0cf62b3c354838908122b7c4d58f330fda1dc447f44098ed210220e4c7690a7a072456f84098a2a4bb20e4c53d0a0226ac79887e30f3e047485e853d0f4226ac08e8769160a140479887e30ea210243c183890d4616b40e4832915f2084c8e647a1a24e1da40e447878a164d4a3c1d2850ba20724583477fa14a004c800477b89ca053438287a08ed3179c35e889b113e1bd49888765a202284a39dc32b0f9e3cb20e7c1cf1e490d4e1a9812c8e7311f434a85d90ca614a2394c52d0a52067c32786ac82c7058c2964727a8261854939472387fe4812390c6c122291c4628685110a0a271a386c04d080d1bfe1ac81108dfb03740e2430d85e60c3237dce951cb604f46a946f384720e5615d822e87230e541c846f185f64c7219bc5df066d1bbe17a87d88dd3126425a46e581be194c8864643a4d246e43e2409b8136165a13fc2e507a906160c281ac835704f40d540d38a8a19a432140478aa2037c2f583371faa075c023827f01a51b1e9e6887a8d8719dc31dc6190d4918961ff94248c0b01849c345ff87d210b22fec01d005a043a2fdc0ad212117e6016803111c6101a2fac04d2101174633b86a88b33413c354458f9a0634141338d0088df1284237458584964bc22bfc0ef24f515be2e091ab06e5156e1f484308a6f197c9bc8658800b00145ef85370b6216ac616453797be14dc61a45398bc2483229bc56317be4d52279c03104b6098415c8f2689b711f484a44a78bce445a251c6030d4d11c635886f4886b4f6c967837708064c0a170c6bf0bd20b82213c6070c09105e1c09379063d10562b78f88867f0f743318c01067e199c59492e317fe19945f383bb0b622ef21eec33f0cc2453a1ddc423045216621dac56d0d3a42aa1d8c5ef02410eb61c081ff28410e461bd82fb23ea0d5c7f383cc871b1a74589433f8cca198c333806f07220cfc304860d0d62182c5968c01128a2fac852839d071a030a1c8c6650cc6199c33085ad0b660e441d68bbd17ce)) (q (ReplayFast.packedGroup 6 0x46c27d8919065e0d9c49085a71239170e33c8522865f13ec000811b123221d4197836b00ba148c3409093121d0cbe000924d1036046c030805d0042005c3438d2b1162044c178830b02061d143a8890f065e0474446890a865f19ac030805d23b60cba27dc8750002170c27d92831a5619c434480b70b3113ee2e1887509f6241c52a898489f721d448385c324320c9427d85c310ea146c42d876d0ac61ec400088f300be008400b802306d6044c9f98389074e0e940d282c11c2a39623d8c0b70fe619dc359859889f721f402f80610b86137c43a85010f621e5c192851b107224d425f846507e645dc26b81e901fa040c45384fb10b521f644988748b87170c43a91d9023619dc8e7887d122a249c449c515064921f643e85ad126214544ae487d8236242c922924a8b87000443a8501247e1fb43b887e50e8e476433b91cf10fa0e242e1894d03d2224c2d688e706b23f94450489391ba0d647f28892929b23cc02f895490fb19dc26c86832146148243ac87d0236018443a8677239e2534234891d0b5a24524bfc83312c716b4412494d80c247bc08d84691241230e10391f090eb21d443e91ef00c2046c48c846712f20ffc283896290eb47bc43a811b23ee248243ac5a310fa169c43a487da4f20c9243ac11b00c224744b483ff08cd21961c58eeb1e591f9e2d389628a0f16b42d0897c88130e1404a85ef0529009604c8066800300048e58839004a4f84192402580020c9401288f300c2069420483a910ca2072204c05f00ba0e241a588110716204a1d4c5051fd9077e13c82ec800300948e588f300c2017401080170752044c09d8d130a2a00044538935020637d471984e11c75000602e80170042044c09d851500be077c204810300023872204c05d002e008408991eb034a017c28341df80ba005c010811303be04ec28a8501086e01843338f310fca1f8c3a3879f0616222425f811d09c639bc68f8df5094a1022283c87d11120d2c799838912c90ea619293e1239602dc05481bf0752059c28387e7126a44dc4a647e7a396141c05b80a9037e0ea40b787e7023a350c46447e7804a10dc030805d1cde347c6de80370ffa39c2283c3a901fa069447985070fce144433386850fd61b3c0a4811d250e23523f3c0b7015207143f3802490cb14542344507816e02a40e280250a0e1f9e28a91708a0f02dc05481bf075205bc07e81c50706069432f91cb11e6017c02e8507069647441c486610a2225fa283c7f7116a141c34284bf0fca1fb43cb877109ae0fcc00484a710ca202446143a9816e02a40df8383038a017409d9145063614ec3288598804b472c47980250fce0ea2437c32722e91f9e941811b00c2017440d81550a22148c3f387e50eb6243c89b84c302a22344890893f11611f9e08d8f311a8622c21d4c0251b022b3a012c02523964a0c47980b70152206c0e281bf034a046c28883a911623cc455e87ed249a1dc432f83830fce21bc40484a712391f9e1f9920a8753017c02e834b1a520e2408d806100be0e9c3b787e7273a1a143318918804b21d48e583a900ba017c220928300c2009400b881b080e14449648f1090eb472c1d4881b00ba017c220806110ea4b2409d4875816e02a48e583a910ea06fc010801702e2044c10390aa90eb2b3c694805d00be1104010881b02aa21d498b889b0a4521d602e88748753046c02e89b1122a2b6c1d4815510350ea68e59283023622c447981a500ba206c09d866700be008400b81130a222b7c3428e731daa1fb419383a895bf017c160820704712b6e8e5811b0a4622dc4874acf80ba47ac40d4abd8cce1a143f2874700be0bc41848e691fb926c62b18025002e101c02e8e6d00c23c3408d890f116e242c2708f12920f146c192490380be08fa090c5e9024123f62a4856e91f3054429548f391e626c448191d911fa241c55e85a311f12af69fa88f2936323cc4d88907920e2ad6337934506492956030805f0aae183c93849b18b4e23f433b806100be16b48e688f8928711941f984d68fef199433388b48f5f19b45dd47ab8ba6176415c940e8f470bd41798ab88f230ffc8b2478b83d218923c4c39d10f51d8e17987471fca1f640f485430c511c2601780210e8641a4a10458d9832092c5b0458997aa30cc9468c3c872701ec92840c9819237a406b8de2819303240658f0086e32034203421fa4ce4ef20eec21f03b9055e0c6839306e21d8c38481568abf1acc9ef45278cb2142626584c9006511262848778882703741db82ec87732ddc5c28dfd15890a0e2f1855f04b2175207dc3811b7503d626580fa801b2404872907e800338dc71d800d000203d2091c073201d00060918e2b01ba341c068849b00b210dc63a84b3103e1e343c48e1b1fb6104c387834711e2000471880030f5e122414190491f9a0a9c15487f71c5e38f41dc909e882706040c98195031e37d47178e01056201ec0788d31083e04ba091cd0701a2126c02c84370536048c3c687891fb63f7c727806d068e16240008e3106461ebc230818f1c024e8409d4123893610dc81340f59c6e126c21b8e331a0e034407a8e2b0536502a07ac0d1093610dc25980590f1a1e2c3c48fc70f0a03d426c84e11bea488c01380f11c0201cc0c787af052e0aa46988e3d095a4efc71a40f5886e410a006ce3b1c6e126c21b8e0f01aa) (ReplayFast.packedGroup 6 0x47c44124001802a02a440e84bf022e000407f88750a0223cc27d882b0cc61a143f687710fc61d443f2875b023602e405b8061060e0d644088813073e0cac1c586ef127e0e9c2c181071b05045e00a80a9103a03fc43a850109f620ac33186850fca1e5c1978061097e250a054c015065e21d428a8820802b0cbc43a83250a2a13ec08b892b0296000428080ff034e1f943a38015015204dc0a78359116a0c9c09e80b9016e01841cf85811b05053e10b8888822f03fc25f88750a0213ec19783250a2a069c3f287970152005409b8688802b02a40c58117023a03fc3328215000221d428084fb11e60cbc1928515034e1fb43b887eb0d9e1f943cb87e3081e052c08d806100a612fc0a78139020604040f8865f0706077c14d81d104aa1c7c15482f7002a103469f83c70d3e086405c806100460bbc1b6831f1ace098c2f1918085ef0d643fd42a984aa1c7c17c85790fb10a6e27d832f10ea0c9428a88f30a0203fc4b281a683e323cc43a850101fe13ec19783250a2a069c3f6877103e20e9a10cc54b0fb107c61928389000203fc34189ef06d5053e33281f1029d062e43a850109f603fc19783250a2a069c3f287470316222408182178eb2235210ac00110ea140427d80ff11e60cbc1928515034e1fb43b8814b0152008400b8113042a0d6490388b4842b03fc00084fb01520cbc43a83250a2a005c010811303be198c07e850111e6069c3f586cf029e1fb43b887e50f2e1f8c0a5811b023a07c61d484bf054e074426b8219075600f47d586d51c9d077e495835923a9069e342923f0cc624aa0c5c14b015203fc43a8501000223cc1ac886f1169052e192887501520cbc28a80ff09f6018402f814b034a04f46ac818b09c2498c489418b8152052c09e81f0829702a40a5840f0002046c02f8021034e077c0f8813903163a647058fbd103e3a4a0c5c05f1dc6388c0b7818b1ba907c602f8d5e83bf21d4054814b065e145447980ff09f61404000811b0326138449586630d0a1f943f187970ea206a4081888906b222d419588d4835314cc3d38fc7210a104426084d6834f018402f8edf1ab23a5c09c8e1f02de374c0c5c0370e1d052e030805f0296126424d8ee08297018402f8edf094a3b8a054c06100be01740a58e5f0152126473040a980be01740a58d190002046c479818b035200840a18def1f7a394c01d80690dbe1e4c07f80a91cc2169c25c418b81fe21d428080a90cc61a143f586cf00be01740a58d1900c2397c08d81a68153017c02e814b1a32018472f88750a02046c0c580a90fd61b3c0d3ce610292126401c870e831713ec02f805d029634640308e5f11e603fc19788750a02000408d80210352069c0a183251bde14547de892b1ca648fc3328534829703fc19784fb10ea14040f8814b064a1454495923f0cca12fc3f1879f217a129427140a989f603fc19788750a0202dc054805d0042005c91f8f31125622fc28a84dd038a044c44c81031bd9052e19281f10296062c27d88f301fe0cbc43a850102361454495923f0cca1f8c3cf90bd23be3f720c5c8f301fe0cbc27d88750a02046c0d481a7064a173428a82a7053624ac366923e829707c407f832f09f621d4280806100ba348c0ef83250a2a24ac91f8665097e1fb43f187050f3e052c27180fd094a062a0efc0ff065e13ec43a8501016e02a402e814d1a2e1c140e287ed0a2a48fc495418b80ba310c0308d2303e2103c08d88f3017202a401181a50352069ca01818b054e0a6c1548d1b1a42347469688e1213a077c0bf41f180c201740f885811a4507c6479821503520004030805d0042050c0f8803b0b0237e47de8e5683e3046c03486d70e3203fc000806100ba008400b85a30b0237e408983071f7a395c0e581f0842b03fc43a85010cc61a143f586cf0236018402e8149029a00e42c087f281ff000443a84fb065e1e543d8883911e602dc054806100be1b14081810101fe229c1ac88c9042a085c0e282f7027234fc2c08d3a85ef018402f805d0d0d085e43a832f000213ec3ca87b110721b1408080ff0206229c1ac88c90cd6200408d806100be01740298515126a12fc08e82171cbe34642068e6101a218ac2a682f711ed085e000887509f60cbc3ca87b110721b1408188a706b2232428a8935023a12fc479810101fe085433585010236018402e82170ef61fce73d94451cfd085e43a84fb065e16043ca42159002018402f805d00a6050c09b81a9034e348c68c8325042a085c28a88d912691ec655a832e8f2b241c4be46c58d8a0c94380c1a527c11b1619788750a02018419285150a3620e449a84bf0d8a232408e81490e021e5c4a146c590ea0c94000832f0a2a146c49a88390a02018402f8021002e0d6408988a70f621c040a486c51c3e138471146c586b2229c25f86690a02018423283f30af2135c3ca86c505e623b23d8c7470eb223b2207c32f10ea224c1978875081e241c42d440f9006214427d8857016e02a40df800100c2017c02e8f330fc61ec48d7840f06b2212408e86868f6321444018f330fca1e5c43a84bf065e1404344c0611285103e40188f3034e06a425f86690ff20004030805f00ba014c08080ff235e050c09b83591a463464424840f081a074410b8fa48d0f39242c08e4c865f213c000832f06ce197c43a83830d0e129c29246878002))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe249a685170d5e196c5eb8b7d17662734521821d15220b0c8e583a50eda1dbc3aa87a116360d6c41e8ad6834f0bcc544405f8552077c1e8840f00be069c5e8429b8bde3d6a0d3c9230819017e5e88a4b00021acc49183c7170a2c8417a838b00be2a5c0d38be30a8e092c14d856f097e17c48008bba834f11f40d389570a5a037c327914321450a6e2a3824b0535017e359821d1e86191402f440f8902103c0ef8bcf123e10363f883dd08191206154840f03be0f442408bce89830e9412282c11dcd1206240849f8a024d32240c0010d662e0c48f8481163e19ec8a790a3057e001436191011491120631c8f310fca1d6c49f8f2d02a2091429586e5097a2f842a386ee881f16b41e8440da1da1acc07f853c87bb000433b86c328250f465e48a4300021acc48b80050d8649d430d9100878f19ec8a7934d2146148c15f890522010aa61e382a9169e000433790af0d5e234c9199101144d0f1e5a88b5505522d3c00086af11a648cc51391010d8616845a9430f8b3202fc88042a996a20c3c15443bda25a43b41de430f861e2d5a1dec0ff24f10c3e89685a316a50aa61548b5683bf0c3c337903503bd0e461bf913483bf0e4452b8001061e19bc32d81df0bce40e48578c3124664a1493183a90c060e74875838c875319bc358928527a6498a1c8c30f03be2ef4358865b043a179c8d08773169a2efc8f78517151a2ebc5698bc103da12fc33482f30a8a417a1b6d39b16ad0c3e51f830f27d62ef2187c30f17790cbe358821d0c8a0b742048ee703ae0cbc1abc263282e0adc353432f8d620b742f3919c82431ac4090430f83be0cbc1ab836d177e2f1c5698a8d07ba0c3c5e1436d8bce1ac48d08a3e86af179c35886030c66180c358853f0ece1a9433d915a865f077c51f85e70d62025404e82dd253a46747e741df83be2f12144c37f26d5077e0ef8289177e16849978bc0864f17bc944428983be2d345e293250cb61abc8e58b7915a60d8451f8b17139208741c5830b151a1d1c1618288864b0e2c83842f98bc2249217bc36305b207fc12142a996a216b45aa429b85ea0dcc2b7875d0be21f2c80087ae84a3012482342198cf60e4210bc5ef012a0a4a0efcbbf178a16b45e341d18cee183c9728924839b147c8f741ab88fa503429641a78ca6193429485cb229d062e4d381ed1399061e000902e823700049a841198902058a086c5dd0e9903fe2918679226e4e8484940bb8c1e449a05cc47d0bc2255c2968f3f0996058205bc5e30d3d018633786af00bf4e342cc405d8cee174435283890be20dcc31f85c080a7155c30785d50d2a449a020c19702ce06fa011c04104d6073404186e704a10086000810b26f5005e074812e802b34540974001800200541b491cb002b014c00b800101720dfc02e805327c2018400a818b01fe000405c8023244e0ebc234848900a650ac01080b70a4222dc7bb405d8d6a0f42029c0b903be000200bc01700020084011811306c6240a011c05d0046014c07f800101720dfc0c5817f09120ef202ec0230002062c17391e9107220cc4b180ff07fe0052011c015000202e40c5806100be0f0c1db83c90376008c88884df234247dc05d908f0a41008e07f801507fe00040c583c305b2017c00b8023042d014e0c5800105b2017c00b80230cbe19741088053078608fa029c0170cbe062c00082d900461974108805f00a60ecc11f40538316000407f80b906fe05fc243865d05ce017c02e928b00a6043408c810712fe20e208ccc6f19360c9ca28410d802e197c0c5800105b2008c32e82110742017c6498c49193e00ec0d5405380c2017c02e8053191a31f46368c8b1886322403b849f019a00e40a181871f1a0a9c64040ff80c2119400ac325103602e494181a7000206ec02e8021002e47a40aa80fd02261404291811909b2046c74f88b11e621f943f587970d9e03fc00a40b9817245c41928515109d02e614d805f002e00840e8810d0172086411f40b98536216c0e880012392207433280b88537216c0e8800106ba1fdc14d80b9902202e440782f1235e3e0a14dc85b00020d740e8884910a203e442142198316000416c8017004608dc108913f23d2197485841d183160004173806100be0d8c10c911b2222137c0e8898d0a0e25ba0e8c18b00020d8c1bd82190642017c030911109be074210cc021002e043a10bc211047d083610685ed26fd0746103800105ce085c0e887e7042f168c2d6897883a30004173820712d1062e0e8818a842b178439041f18d7e44aa0c5c18b064a00043608f991085062e0c5800125ee0d74000832527d621220c5c18b03e2017c8fb850112bd07c610a81f112dd08569fa818a83e3062c0e8800100c2017c01080170046158c232823d27e2044c42d8e1503bf06ec19241d18002017c1b182408353178488a41199a5204620c5d2830316069e000811b06ba0d8c40d88b11106144433381031f0a23420c5d2950002213c0a7c6c106fe3eca0a5c1031f090466000805f00ba0d5c220889a822f179c1b74107827a04dc62040ff823239d40c48148802b000402e8021002e03fc71d8015127503fe25281a881731444282881c802b06ec0874001802a000440940a983d247c2000c0150002203c054881d097e03fc43a850109f620ac33186850fca1d1c7f282f303d21f642a48545105e) (ReplayFast.packedGroup 6 0x1f7208dc04f0479002e341800b02360014a2c84eb023607862d185ad1841046e00584eb0b62046c27e805e8237046c3d484ea823713ac2d685b1179e002c0f084eb0b5a4c3c2808af300160eec2f887a10aae13ac2d6800b02364a640818b670eb21d2c19f87c7184a516c865411b8b5a0f144f6400b89d6168c2d6800b14e2002c275834b26be0d6417d85ad0b462fec4fb8f330fca1e5c285806f07061d0c8598709023603f408581f5097e303c26b85090f050d2e27585ad0016168c5fd87cb13ed002e114867f0abe13ac2d6806f06960d74309854b27d624a450a93390015184e9f58a528a970d2c2af84eb0b5a152c280850b0c26266a2a5c34b09d616b42af93eb0f5e266a1a5c55f09d616b41a58a5313b614442d689db03c22b8431c83c582061a142ce8f830fca159432083c4869713ac2d6854b125228e44cd8f330fda1dc43ec8a1506b20d2c1c483a50582201a3ecc5ad13361f2e28587ae8a97152c2af47af897e040c332923f0fca1e5c3d7859c8abf13ac2d185ad0abe30823d7c56509ad157e275855f0f5316b4533455f89d616b40f08af317e62d9c4f68665029513ae3d484eb0d061ec43d7855f14d91ebe3d784eb0f521a0c3d8d45900091ebe2d9805f0f5213ac27ec4230a2a429493684fd068a4e723d4c7af0f5229b23d7c5a70f5e1ea453547afa1da13ac3d482290d8619fc03793e1269a428c0d282d10a020e24403823d06b207a452889970cca48fc3f687710b3a0e9c565409b8cfe0ac4159809a8f5313ac87687af17f22e8c33d90a307121ea44f947af8abe169c5fb84eb0b4e2e8433d90a3071227c43d4d3e11e6606944b2478387e611e4958852e8bd3052c5b6455f89d6152e03786b30d86157c2a644eb80de306c3ca85a7182e13ac3d0842324ca1194200854a89d7298460d85a7182e07845768bf10cca279c0a58b6081eb057407a41e18cfe0e0c17d806f0e861c241ac9421045207841a6835111d64e521a5c229069619fc9b484eb00de4ce4211812f017a02ac403823f0bd20bb2005c2fb00161e0c07483508f4f227c9cb47a184524c123cacbc90b66306a3c1c3bd23e91dfe49984fe8a6f131429b477b837a09fa3b7c2e70fb913de89b84c309ee432a241c4830ba513de29293a109fa13dc2149130829714440a5476b8bce4682309c1bb0f051846308861301851d9e308916d0956436a394d19704c110361c5840c8e4f180c3164721849649a238fc2cd05b6030a38cc2bd04791c16355819b1efd1c0606890e28de3066409946e7815e02fc0df46cd8d6a0edc35446c7a73e428a31dc6790c751b160f480fd0ee21ab22afc39b0abd0be623e82f88d5b38549568408842f0e1410b46898c3a1ab2343d3a125d117fea3285fe8c7f194c32b89d28c5717f418f43939496141451e400180020e4a293c0010a4d14260008508843f000410f45f980021daa2f4c00112c1173600088968b9700043bf458380021c9a16ac00105a9105e00084168aff00042fc4579800215fa2a6c0012201152e00090ba8a6f000499e4535800214da213c001084d14ce0008ce88a0f00048f140138002004a1bbc00106ed13ee0009412859f000416744df80024f3226ec00127a1136e00090f6886b000421a44a3800222b2240c0011bcd083e000820e881f0004378440380024d021e8c00126f10f1e0009376877b000499d43a98002238a1b0c00108050bae000901485a300048c442b7800243aa154c001128d07f6000910483c3000483441df800207f2061c001018500ce0008032834f17a43b9405f834e19bc81a81e100be077c1e8805f034e073495783a883c3069c8ff805f034e077c15482b717920adc3d48b7b151e26a45e6824b255e4c9458c8ad51e5a078495542b7a36e0c3c1d441a783be017c15b81a7077a290215bc001034e017c2f381df0d620dfc79f869f245e191485782b721961b1c23c81b7011a3e1c386817e856f077c02f86b1034e179c1bf869f05d60cbc1b783bd05524bcc28e8bc9179a2a3c56a824b03da33049d18cac834f077c02f81a7056e290208cc0010bce1ac4301895b08fa04640f2872905a218ca15bd12d24f20f1c29141a783be0aa402f86b10bce0cbc8d081a703ca2f241b082b717a10d8635884c30cf2432c9c6912d22620d8215bd2f317622f3456a82b7097e199479a42b7a47e2ec20f2c5e70c0611f426d853903ca193415b84a2834f069c291927887a344b41e342eb80020dfc35886030bba256c8998645215e128c9e682eb0c65046605f8118878f19e449c43619f3a1662187c0010cf64d020d3c001236e19e49a0418b898642949c6905080c30d948e5405f80be47fc0c58a4103be017c0c581a723962ec4261836100c1069e02f818b09b207320c5c05f2396017c33781df21460e249a685170d5e0aa40c589d1177229241878add05e647843a986750f422c7a0c5c05f03be19bc9a682a9078e428c1c485170d5e16840c58a3d1322291425f94330cea291c50c854705ea1e843369028831719bc8518389186217c4357865b043a0c3c20783d1034e267c33a82c303160c944d7440f950a2b145bf82f328662e042a3840d849615ba0d3c66f21460e241e88701034d0f463578a7b15b20b0ca19867503921e9455b435b86764fea187c001246619bc8db86af06b60c3a1e3c66f2146)) (q (ReplayFast.packedGroup 6 0x19741f140f5801603d41038683043e04ec3128124827703d400582070c4a002c07a820706b20bec85990ed0386087c341852110421a7434b867b063a3d14026810f01d20d3c1ce813b076a17342ad81f6877316ac2d38a9483ef055422384c6827701bc95c84db06ed03d62e6867b001601bc07a882f077208240fb813b08660e6c2aa86b30cf619742078fc326521a922aad14f0a1243cc29444338cf6428c07a43d390ae1a0c439859d0d0a1f943a38fe516ba040c2d989ce8773002c312813a868b0e143514333870a40e209dc0f5043e1a0c092c523269903d62e6821f001603d42f583ff107903d6199813b067603d41c485cd001643b4092868303d2087c0ee85210cf6215c1a283b91a2206949b68f2f0866216c2238b828277002c341821f0a421554199800b01ea1734092821f0d060774290839d0cf6215c1dc813b025e03a40818e3882770d1409d43b98d0627a42d584c6868b07a432e80fd1f6e4a04076859d086215a4332866324422ed2199c21f0d06148400585550cf603d40058209081e4f04037833304660d1411b85cd21da0494341821f03ba148442b83d3015a02f406081c50866111c26381031c7e384c71683a30771131e4e789d087a7087c9d3800b0b9a43b4101868303ba148433d832321fa1aa434b92e910ea38fc7148e2107a63822207c06f0caa103a199c00b01ea082410f867b098e4e9c199455587fe11aa199c00b0cba19ec07a83330406087c34181dd0a420c8c7858e391d224e8c3928eee898f01bc1a78555081f1eac1e341258016049407a43458cba3edc41580ec86673edc07680e90aa904962f283770c161ac40fb82090cf6213c207839d060604949e040f58b9a002c312821f284a4d642638857100e15cc1a2833b06661a0c0ee85211072204c07a88751c8639142218a4090271734263800b0c4a20e4a11880687731a0c42d83b916910d1643e800b0ada19542b98683098e087c0ee85210b9a18944038345102622644494813801617342638625100e04449b388388ae7002c2f58572902319943318bea8ae7204c34b889706ba002c2b9886f098e087c34181dd0a421734312885726b2204419e93a725d221d47218e210b02298a408c00b100e1894263889706ba15b432a886f0b9a087c408889981ea20e2408c68303ba14840e18d111021225e005856d10de131c10f868303ba14842e6867b0aaa4e9c35486970d6a4ba4312889390ae21d471c486f801617ac005886f00de15b42b98653262e0134075882b246e204c11a8697051a131c10f868303ba14842e6800b0c4a4d6441c852f090e111c6e58a950b4e2a4a437c67b10de1a54354486f8ada15cc41b8554898f002c03785e50d620ddc305886f073a131a444c9ab109921be3588812909f01bc263482f8d661ebc33d806f215e131a407c4651a661a923d5c3fd22c91736005867b0452087c3d58fbf0b991eae005854f22c91afe076810e8b9b153c8e683df25c10dde358862c843f087c005865d00de20bc35f85cd040e07dc42b83770ad24dcc1b0437780de1afc417800b0f56087c2e6820710ae51640fb8209109e0ddc2f59165086a194c2459121103628321bbc65d02520d04019837724cd173600586250d7e20bc00587ab043e215c1ac8821076a1a7434b880f284a10141fe86530b9a21ba10fc21f001651641ff821f001601bc2f58889025210d2446d0530b4e275a444c00b043e50940f4884f073a0e6c1c487ab00de17ac8b286530aa6448420f80c30e5a3e1c6ae81511fa628aa441c243067208f2437c67b0d4a34bc890484f80de21bc094884e90df19ec43793c10caa4592437c5730d2a204e33d86a8843f002c417867b0cba01bc437821f0d6642944c79265102607dc4198533098a0d048904813a4ca201a1a2c33b068a08fa263c2d52255087e437800b105e1974341806f0d7e1494263820903ee15a410f83c707be204a263c6830a4a131c0054813a2f620e2263c807098e204a403c5eb100d21be437887d8bd6002a43ac307108e16ac95a486f905e002c037856b0ae6154c419886f200246fc932486f801615cc2b586530aa601bc4198d271025216e2d385b316fd1cbe1cd860d0e5d20be005865d0a9e4dcc11488eb0bd620ba42bc8570b4e4bba42bcadd0b562c02428c1511365213e2f58434909314442ce48438d823cf241ec465280a122a410c20728411eae340865d00de15442ef91f111b62084a1a92cf07c720cc28383e30f5520e641c85a70b662f0241ccbcf0b563082419c20903ee00ca417c06f24364b3c104803290571954326837701d20d52412c6e70a7d208632e855126e52076699862c90374d9c7b048138d024f12408c9910b562662207c06f081d203e40380e92225103e019837707fa48120efc1df0aa6103a403c06f0ae60ff41d4480385ce07c2400cf6b01d91ebe33d87ae8ff7168c51b47f98d7a51223fbc50513a91fce288850513b11f9e28092788fb32e842d58b7c8f9716c4927400b801619ec358806f05161f7430582d50f5f0e7435447a18be21cba3c1c6b10bba1c9a35fc5e70d6201bc3c488bd05aa18da309cf6b26e5157ea0284648a97130c9c6450b8d7e0ad431744fd80de030c0de9262845b19fc1a6834f045a04948b444eb8d3a377a1e2c3df25bd0eee04680c2816b1af405a434b8d7a) (ReplayFast.packedGroup 6 0x1fa2263c60b0c6110ee2a491ac886710cc2f2843b00ba01bc21a85e507fe1cb440d8464887710cc02e86b10bca51aa219c4cf08761ac42f386f5086510ee89688b92552131c89684cf0d62179c14591a10be210ec43d838909a110ee26786b10bce46843ee912d117a4aa403785a305aa152c54c843b25662bba268c00b09a2306454f8c170b1a1e8c47e44c7801644b426386b10fba0b0434287ed0ee214342858b968a1b002c26386850fda1dc42d18b990a170e9421d838b09a113f62a58598899f017427e850b225a133c3fb85a30fe5142e28a9278899f44b402e84fd099e002c35887dd28b20b042639263034a3f743fd8a34899f0b9c318860d0c16133a27ed12d255222e4358800b143a1f7479882c10fda1dc450e8a33277628aa268cb610b462d8a267c4fd036a498a263c66303e112a60378207094510ee0058b350b462cca1f7c51113cd0f8e173824304823c1c15e82bb0a150ee6199820503ea069a1b7c54b09864d9c96d4333870642cc190810b07a1069e1c1802107a20c6a092c4a9087503e617e862a80bb017407c81250d060014103823b01f2173402e80f9024a1a0c0028207034e08ee03785eb284a101425141a78b6603e42d5805d14e103e609281a701f20e0c11d40f986de179402e812506660ee435e80b50c16081c7a2884f0c52201c07c815f07bb194c29543b9834e29021b7c05f034f049402e8333034e0e0c2d585b10016179c8458b3d06de15cc28092790f950cce00588c103fe0b74795823c83e319943338b22834f16ac02e8a630d0601bc35e9279016a1f7430582e924c6172c291412580ba04940d381f100be19742f68589070a0ccc2d39039179d0cce02e805f0bda16241c2865d20722f2a0f8c1a7024a07c41c2823ba116017a0f8c1250ff2150a0d3c12500ba16c42d985ab034e30b432e85ed18420ccc53841a7824a1fe409281f1034d07de101840883e307c432e86b1043907c602e87ca834f049402e800b0d060f8c4d582dd04062134795823b03e20daa092c1f707de049402e86830fce1444263412587de002c0fb805d024a072442b8a7b156e2afc0d386bd0ede2b12092c3ef03ee14642f4805d0ad2199c09283b90a1a4b4c26785a709a215245f043b980ba15a433381bb06fe1b142d383b907ba2f82362cbdb07ba2a4a2f4c1f70a320fbc02f85e508e210ca28cc3ef0a32173602e8589948a169c5244125824a169c5a9456980162c742d38b1e8a330fbc28c866700be289c96986850fca133c3b1450d97b62a4c5a981a716fd0fbe28683ef0b5607dc02e800b0392215c53f8ac315761af40d3876f15990fbe2d585b303ee01741f785690cce16240928ab1186e069c5d381bb06fe0f722c4c569117216242b944338d7a01bc21945898bca11c435e806f252607a4314864d215e15322b9c5ab0b6201745548c2b16d6069c3ec45698b5616cc2d8805d001601bc59e8b430bca1af42388433816a182c2a641f78d0623342198ad5086615a402f921f252607a42f581f70ad915a60058b188a8710cc520451980162862219c50d0b5601743e58aef0b5616cc02e8c21001601742d58b35243e4a4c0f4862903ef150c0fb43ef80ba16ac0058a21108e487a1f1c5ab0b6229aa1eecf850d0a03f43f281790eb621421e9c8291a15062e9078d7d08963c5202ec05d00c6062a1c9c65d0a310db6363815b0b31062e0c5805d040e0f8a0c5c39303160f741e9800b07de127c34192f924de4dbc54782c30f4a0db21f7c51113a10e4e02e83d30726153c03783ef0ad22b4a1f7c05d07a60e4c219854f001601bc2b48b1687271a0c00585730a02153c51f83930f560fba2b9ca09086628621e9c18b00ba002c2d983d30ae6002c02e818b0b660f4c2a7806f0ad22ba22b9c50d0b66062c02e800b0866153c0378b2f0ad317ac3d5921b26ce20ca2a9cc25173a2ce455281a716cd10ce2a9929287a7285428683d287bb017435a843307ba0dfc2e243dd8a1a0f72219c5730316017432e856908664baa2b4c5730ad2017432e800b086620340f49293163115ce2b483dd80de29043f883dc8ad315a41bf86b50b8a01722b4c5b3031601740058a1507a70f4c2a9c1e9101913ae32e84338bd6210a1f1c80d00b90f4e9498a22876b0b042f884ea83174f7402e40f98bca0ff4242899c80bb002c341805f0b6216cc286912d0b122cfc02e8ba301f20ed42f78afb0cbe0e0481c879481f32ab40d38b6c80bb017c2d985b1001644b459f818b17f21a0c2c4850d00ba0bdc07c405d8b6616c45b6805d155903e64f980f915f5017635a85b30b62002c59f866d0496017213fd1b309f6137413f405d8d0a1f943ad87c300b9069e12585948317017c286805f0b6616c4005818b034e0f4c1f1840f8d660ec21f1c5b10f290f4e59f866715f617a44f943b585e2199c79892931f061fb43628a6c8317017c2d985b100161a0c03783b5225a16241e98a6d1836302c359818a87a72ab433e86b506f60d8c31d91b316da13ec7ca824b05ca3bbc1ea84dd0a490ed602f85b30b62002c89689f315f62cfc081921e843f199c104c2f11ca907de26784d0827716c402f412596e216ac5aa40f58aa61eaa005c21f0cf6002c32e806f01ea15442ef943f0f0647c446d9435259e07a41038209024a0c0c29383ff10220f4a092c5df0aa2))) (q (q (ReplayFast.packedGroup 6 0xdec16c82d30ff247d407c84331d0a0c8419b86552756421c00f87fb100208bc11f4801a65e148c0e7805e8ff73d3c96f85da8ff30b9c10387f9000a0d943fc820700be148c2238f4f0aae460c84d47f986c60d9435d82151e9115ee2bd857d0b023c6a2bdcecf0af63b623f9c6bb23fa4cbc3c345d79d9e111476945d58572096a21fc5d50bae01fc0c3436586ca10fc1b1882c8c633c8c22e8d8c86cb0d8c1b2843f05ce081c12086310fe6111c02f47f38b2246121b2c43f0a460d9475d91fd07c51fae74282fd0de51f9e7558dcf04d63b0a3ecc3651e9510fe02e843e8f970f7c22347c3805e007c08747bd815a02f40e047ab8bd60ff4892479f85f61e7a13bc27725cd1e8e01c803700051e1e120839507991bce37983cc8ef71e1c22e844f1af11a46360877a810f072c0439446887f1e8c21f850110e60d94348443f80c2292c1b187a300c21b041bd843f02920864759443f8a460dec00282072236421c00f804d086210fc78847a386c629a428f8f4a8f3f0c6418d804b038d1e56159861c887f35fc21f8f168f0f35f422b8f0e886710cc19043678ce20d9c346476f8cf6453a3b5c409042e0ab49f64763a19644dc23c815d00651cb6114823e8e4b0af435347099fca2c2a27cc4c30cf213e227ec67909f90fee2a783fa8ae3195417f82fd0ae20ff420280328ddb12f437746cf8f1646c227ac52509e91b1e32790a28903482c240809c8d8b1af485293e112924142332c801021d198e358876a8c734294359850d017e414230cc5fb056d17a6157822e8b9b065c16a44e58d6e1392080d1b70201026e157809a89c70e0c38440298052138a1d4c0f50751162635a821888270ac4209457f8cf245ba2acc6b30f5d154e02d86ec8a2b0bec46344e5a8d21c8a271c01d0afd003e0c7800e841f083c19944a9a7fa1a1a21ac3630a9e081c98c911b0867013484342938bde023c9184263852a098c149441d842e1024131c2cd04c5103e154817884ff186427d405181220142094c2fb0cfe0d6411483510cbe04a48a583bc84130814026832083e32a64601824b16b105ce35993d527c1033e5b885a316d9017602e80cf0b4e09fc0b9800b00de1074104840f157626d40818511165a18942f581e9086a167439281f0883b0174332827e881f17a413fc00b019e16b40b985a7167a01bc13f8101143d09fe00580cf0b5a2ccc0b9c40f04fe05cc06785ad15da087c4f3440f84fe10cc06785ad0b4e05cc20784e30411103e57b821f13e109fe0b980cf0b5a12a41f784a9081e05cc06785150b5a0174005806f17fe279c33b8f310fc61d441f883b906c62e5c20e827f17e110763f08b6087e3156420e83f909920fc2254c4a902e6033c2d685cc8953103c25484e380de0402254c173019e199c03786850fda1dc425485ad146a1acc9f083b1034a202450144a986f60522207c173019e169c2d68c17019e05cc2d385ad081e14444f8440f819e05cc21985a70b5a150c2548bf7081e27c2254d45900b9103e33386850fc61d442d385ad27d62e843f0917887f719dc293417380ba3efc362805d0866033c2d38173111a18940f4929315dd05ce362817304110d86111823c829b05f49b68000819f103c1b080cf029a10cc02e800b0cf21624602827f88460dba0a6c0cf0866002c0a68b3907f627b20a6c0cf001610cc4f68b390866033c3418521081e275c005806f029a3cc43f1875108662fcc5ce87e116cd05361b183b9005e04c43c38bf2819f0174a2c84330b1a002c31c8361019e26dc4fc89f313b6151c25f8f310fca1bbc4de40cf80de10cc2078361019e04042b9414986c61b0413f40cf8866017421b840f06c2163479893eb0fca1f0c254806f0d66033c080c6c30d6649d430d854c819f3cc43f687710fd61b3c3f1879f0c72198c31584bf023a139427184a50a7e06947ee8149074e053414e8101032a033c80444a9930643d44b5436188661b1c4eb840f00ba002c1b0862503d212a44db9293135912a6219800b16720fee10f8af286c310cc02e800b00de0fec1b09315095217b42a9472582ba44da363c40f02e70174359839310b205cc29f43618caa0bf417f836126310fee88d8f89082a042c1fd440f881e0824362c05d0ccb081c31246639746168c5d3462b97f2168c5fd460da8aa27ca13fc6770d8609fa207c40f0866299c360860d14ce140429e460d801610cc5338639081e1b041048a2314ea29b452e8f310a8e0ec43f28a050eb628b417a824b0dde0de425e88f8881f10cc28a863900ba18ac34287e50eb6183420782088c5751642c6460d8866002c5118a75140a28e49238a2c87f70fec1e84209841218ac30685a7142118ae02e8fbf041218342d68a0e8c1b08242198a148a87150c2d394268413017400582090c1a169c2d68a2114d6199c31281e9108e21244cc460d8866145431c805d0a8618940f483351092266a104c2090bd33efc02e4209801608242d689970bd2487c50f45e9841216b428a85cd80ba51643fb42098a2a10cc31c82088b1b141428889da8b13306c2d18c208a8729c42d18a6c8a2b10cc02e854314ce3efc28a457380162cfc2d18b428a87299c28cc5a714c508260058a230412266a28ac5ad14c11436852892d2001142e3328667164910ce21986b1289108361c0820c89a31ef42da44cf86d6) (ReplayFast.packedGroup 6 0xa3a1ddc3431c2d0e6e33f82290c01061e2f3879a823f01fc053811e80fb10fc03e8187090600ca0e8c1d1062b1e0c02e42258cf60e6c112834c86271e6494f90ca8417468c3b141d180160742104c9ef0ab21dbc1cd90f302c507460e8805d0cbe08241c183b6841307441ea80f900ba07441bd831501f2074402e81ab14b228a450d8a3107163cc43f68771074a27fc16185a314e10746189805d04160eea029c6770c1e155c3e080530772167c01883e704123da40e8420b870603e48cf820a80a73ce402943e3967e169c59e4399927e0e6479640cfa2f2033a1bdc6770c1e0dea189c3e300ba0c4c33181e514ad0f8e02e83130797180c05a431386b203e418983ca87ab1acc02e85e1234206ac52c43158a021acc34189730b5a0d42189c65f0d6601742f091a1076e0c4c18a83d50a0225cc1b143d580ba06ac5148a1b1462264c2ca928707163cc417a82450da21fb409b813d0ee20e94160858f13fd06ae4ab81ab0d8d0f2e07c835900ba17841dd91a107960fbc5ff8b9716661ce4122859516c10f2e1e585ad13ad0f2e07c835900ba17841dd91a10b5a2ce43338f310fca2d9c1e58595048a1ce460243cb8bc22c445c6889108fa2e2449284bf1732151437743bb8f5229821dbc5e120710e6612281510dc90dee2ab915f1e72165a1b1c7f70b5a16321a8c58d26c50cce8c2862c863b081c31486550639083e3ee92c305d23f3404b801d041d0c860af852a85ef0f84412848485a72dbc1258aae84ff0fa47a89322843307fc20e41cf806200bc1f28481039d082e1dc855d09e6082a10ac03b0e01083e12185e9047d073e2f0909b0baa174a0d4c5e10925069e2d089fc829316b43064117817a02ac17640f98d6a086407c93eb01f20d8c1bd8eb302921a441908117040e4c940d38a6f14f2168453941a780ba085407c411786c60dec75980f902921ad47af865105fa1bcc366853e81f306a4759837b06c603e40fa820504fe194433b831b022e00cc0d380eb07c6073c17282d32656295a08bc37b06c609fc33c86770d6a3acc00c932505ee148408b83970732083a190c2e71bba131c26f42f7805e0d8c13f837b0ca20c6c07c8205021d0b4e35a84df0f2a1aaa13fc36301f206a40fa8205040e3acc00c932506f6197c8d9827f05a600cc0d383d10a420c6c35f80ef1ed611a4210859309be0b9412042d384fe0064992852107f211aa13fc3631d6603e40d481f5040a4c9413f81a700c109fe8d98399003200bc20d84c525b506a635a81a8822f1f4c1e783cd05a6045a124c6790c2a1a92107c3f908c6501420c83bb0919082e23d909a841315742ed41178362030c20c811683f3152c1e590ca822f0fe423240f986c6090c17282d306c63a1432891f51d6600642ad84fb04fe1084124406180ba29a200cc58900324fac17b8060813f0ccc0fc820b034d0186420801906c60184107837b040e1eaa030c01906f60d8c07c831b0216018404f852500be113420a40f9908219441b1806106f62154328865700be233429284f5041210ca00cc0f9266203e4030868106c60bec00c811706a20dec32f82290a2a0854309411786f61e7a07cc11703fe045c00c86c106c601841bd884106420f540da847f01f20c6c32b865105fe0bf427f86c106c601841bd83bd08521e1a07cc0190642210408b804b06f60d8c36083d5036a11fc03081f50af21e1c33e80f886432104190806106c600641bd831b0d220b4c08b82ff077a10941db93e0884b194432b86c106f60f3c0da80c308fe109427f4321822e0d8c103804b021e00bc203877b00bd045e00c836300c2045c7598e850ca2195c1bd83210d820f54318903101f303e427f411785a600641bd8eb302920d8c2ad401986c6018400c809f8ce6215200cc589022e00642c5913106c60dec29b820703ea0814395809f0f0d162e2eb811706c601841bd84290b160c8418d82ff0779162e030811700320d8c07cc65f0486012c18881f501f2162c1204019822e0d8c1bd80190bea0c8418d8fcd05fe082424683e7077917d608b80190bea181200cc01900f201fc420848d1d621caa302d13105b24b543de8207040a1cac24645f580c219f432f868b00be18142fa84348c0b1a2c02f811706c60dec1048434822f045c302463186f61faa302ceb30c6218147c480048c0b018432886048f7b0d8c29b82d30ab518c6030867d06c60dec31881f5040a1ef4302831a8f7b19f42bc84f48c63018433e83631d0a181632b84f48baf21042f790228ab73a1411f82fd045d14de1b1824284130824302447fa0624f5c096444d8f96101a21ac525082b10cc22f845308b2362a07ccebd0a6e00ca030c0610a461f6407c841506c610d41fe824f041d10d61bd841506c6082420387cb00bd105620a887300be10ce318844f08ae36620e7c2410f0e1fa41ca86c1039d0f2e23f80c286cb175c6a941cf8f7a0f2a07cc0f906c6090c1b28207040a07d40ff8433039e017a0a0ced50282396a219c40707c21784793855d0baa17620e7c36506c603e421981ff089a10d40e7444d9e9e46142ad85d30bb6113415a443583ea03e41b1837b0fe6148a219c0f906c6090c1b2837b086a08140fa81ff08661fe402f44338aae101c1f084328ff307fc0fa932f0a460d940e78f4f0aae10ce2f0909b12ce096a07cc36306ca)) (q (ReplayFast.packedGroup 6 0x61e25f893c82bf19fc7ca8f6704c2097c79d872903c6030469c89c309e218fa0a6c65d0d3d04a631d84fa823f180c73e4109871241da07cc2a103dd034e3078e7c813f185c30a80c281131ad41cb93de80fb11f413e405391b60172010c08900a6008403e809f2346034a04fc08900fa0bec32f802106b2452c04f841d12a20ee2069c08906b204a4396407d81f2008403e80d30112042433e836f084613da084c07d0042022407c80d3098619f44a5852508461dfa069d0a50d6644dc0cf905080fb047c1f7402181120084029c6af06cd0086010805305f6022411492b70cee0d340d0809f021204bc01384e314d1014e0448677029a042401080f90cbe061c1c1919f077200c4017801f0992014c0ff807d0ed5014e04f80f9011200840c3810900a6309c0698c1d0a8e057c41141878212109203ec60f0bc601f20a6c09f180e04260a68089021219fc17d802104524adc32f87a7274e0f720a6c089021219fc17d80210452027c9cb802709c6297a08fc0890d660ec41bd80f9225a027c103410b8d6602ea010c089013e03e432f83590cee047c1c1868b02163074254919f029a07fc2f780950812085c10e80210ed6098c1608235048a309c329802d00624c342cb854725c2133421085f10d421c7c2e0815b03461f240d2877107562e7a0a6c0f9013e042c1ac811f0cc602243458c1d06f6309c0a6854702bf2cec5fa8b69173e19b4107410982120222090c67702e5047e04f8a69021702241ac81098cee03e40b940d38d16022205aca630be62992044d325013e057c06980b50cc60e0c32f808905f61d0c4109421021607d41898c070cf21acca2c850d00be42042bf83d2811303e405a866301a6057c31c809f02420224085811f21660bf4084411f8c7219e412c8c0709fa44dc27c869502da13dc08f836e824303e405a866301a6057c31c809f03ea0814084c20b180d022607c80d302be02d433186390706027c18f82fd180e082c27e854b26661a5427b80890389034e05a8383013e197c331815f01a607fc10c85ef048e007481c8c2909460c62069c15f016a198c1c1809f01f2034ca1081e90242197c05a80d30e86042433d82fb02160e0ca1081f502be20841ac82250cc609fc03780050a661554290846682432e5460a8c1116be2a7460982c30115034e04f815f016a198c07c80d3030e04840a6820707ca308c5fa8b69173e2cec2a2866b041f1f8425f82f52051081e5ca8c1516be2cc454e86eb1825061e05a82070475034e04f80b50cc6057c07c83831b8a0a4c0c3831b05fe034c0908283185104865d2841523560b4a069c6510d6604841b6820f02f206940694187816a0e0c6e282930cc6027c0c3831918510a4e10385eb0ae20c7a0c3c0f9013e057c05a8663029a0e0c6e28393030e0c7c0fa8205046e0a4c284852926ce11e41de4293841e034c0d28179228e0eb46f986271829034e0698b3105ea2d7a0c3c0b507060e4c359809f02be03e4177865105fe04841b6820f02f20694069cb9501a62cc41c58b5e81a74b1c1d387711822034c5f7402181f20e0c8cf81ff052600820afc0b50706197c1db8663013e30a44618318823f118424940b5816a0fa435885e7023e44ec46082dd0ca20bf43a68356823f047c0af83e90cbe1e0c0c3867b0bce199402680450925061e05a83e902be047c35885e725724ee433d82fb021e009c0748377069e0e7426d411f816a057c17d867b07d2197c889831d03ea08140c385e703ca246c2b0811f0a4d061e0af83e90cf60bec358865f0f060a2c994818685ef1ac4393415f81f2027c1f4842902bd083e5d28b6f185e2d0420a8c33258e19ac17a906c82bf057c29083e9041e0a2c30587ac841f083c48d815f013e02d41c0420f87de057e1f486b1016a03e4723820f02e64f8432786e70fba14ac16a815f22ad083e358820f0516061c30182f6883b027c52f43e9813e29a404f80f908390e06218852310e6292c1f48f16816b197c05a83810bde40e4212c09f14d102d607c809f06b2109405a84298d8a29a2212c09f14d202d41ac809f01f218e40d58a5e816b03e41ac809f14d21acc20e80b51c8e180c305842502e64f8432787dd0b9a14aa212d2790a46061c17b855e883b1acc52f81ab27c21b9c2fd861d0e09106e919861c8317062c02f43e587ca4f8220cc6b10c061a92169cc33186a30bc97882d31865105620a8b40882f12b4352441598662dbc9238aae881717642e9861723010fbe04f8c0687d32fd42058a6287cb1acc0b392a302fd04869b386570ca204821d6cdfb23c90e5611783950e490c6660e82838b42308a12ccfa31fe602f405f868883a33cec7ca86a6839f0e7c354417f8b3205560cd86a8829b26fc4fe89a51372271437589fa82431acc1b6852a81f70d6c354409f81f2197c34181d1075a07fc1c0805d0bc6091c090921b0c1e155c3b9814d063203ec81c8f27013e0f4402681c302fe4c2c29093fd02aa4a64530417f8d0610d402f414d83a20174090860f0506155c33b85e3048e0e040ff865f1e4e50f411a82950126105c0768032824304840a683e4824304840e8414d8cbe074407c805d0bc60e0481c81ff0526091c010c0950812085c1668259029a042c010847b039e434a0a6c14d02fd0f961f2854283a307441f2c20707ab47c402e428f8076) (ReplayFast.packedGroup 6 0x34ac0058a6885af008450642cd80420e1a0fdc5ed0cba018c4bb820303f647c4a1a864d1eb21a8c16b867505b20e54166823c85af47c402e804680c3080c3b486a305ae50d4326826323e2147c7b780608807197414d4263a48202541c285ed040607ec13143fd96e60ff453984151752100c5a2838b00421064581440394e6100c1c483fd00422c0c20a8ba90833106407e87590e8a1d1c7e8876d098241da20cc095070a38540be81a513750ff60108b03082a2ea4559841b185e4d747f287470eda0ff461d82c3064a0e945a2838908050ff60108b03083630bc9ae8fe50e8a3f4455986b10846106461c824b07fa484c83b4419884619ec20c442380422c0c20d8c2f26ba3f943a28fd1156610545d48b451e5a491c1228c3911ca193420c441b8042105420d8c3b21160e1c608898126ce0d5a20dc4151752106c559441d882a2ea420dc2c308360e241c584031689106e0108b03082a2ea41d2876d0eb641dc122824b1872154406f8c10882b29cc9f58c2286cf19741b3440393de308a1fecab304962c0c9ae864287f3265c09d8944811f06ac2f786b30c921a6c322852b229e1aa40cf82bf0292023c91a93e101ba0a421ddc021039102161ed846f0dc2021212bc25715f90c6e18d83ba87df1a0c00582ef06d50e6e31084b486ef0dfc32e8dd6861f2f3c24f837717ca002c02f805d23e207a458f86670d0a1f943a391b1061d0dde1878d2b163e0bc433786af13a20c2c5e78745229a1d4407d8e631ee50c3e0108adc81f70fe407d8b7707d22ecc1878bb906ee2eec88e860300b90dde07d91ff16ed0c3e07d8b77061e47fc5dd430f8736169c5da40fb81f60fbc54540fb86ee03ec4868a3d061e2ec207dc0fb176e0fa45d9837707362ed42a48b1500ba0bc45dd92cb0be210345a5437787de2a2c07d8bb71696092c1bb43ef81f60fbc1f48bb30d5e0d1451e40fb87fa2ee41cd8bb501f6169c5dd43fd8c060ff207dc3e9176603ec5dc8603259503ee1f48bb301f60b0c20d40fb87d22ecc20a82451f821abc33785df0aa2197433a91f111b61a349678b150806141c6c789c701f646c407687471be6418a20ac3e91766105420dd241151510562018f290e663db47f28b4a88070fa40548bb286ef2ee41618b4b06ee50542018d2b1775100e1cd856887fb0fa45d98e7d0aa21ac4a1a83e917660ef61de91f087f30084568439b80be0d3c1cd85630aea16dc0318a8b07f22ee41cd8bbb265e2ddc58a854f0aea205c3df86df0f723eac161802115a207a48d8874b0e6a472c7948275046608dc38e88f11aa10e6e1cd860f00b90fe6304839b87f20ff45dc88b31e9e1fd46188bbb176604ec1fe8bb907360fe21fecc3117760ff42d68bb287fb0fe473e855707fa277488443fd80c6017a1fccc3107df01745dd43e98ac6017a1f2c0e30fa90f8e8c1862e87bb1e8c032413189da04c21e9c00b02750f2e40e8464877b075c12d91832746181c2ee862e85c3092c137910f24d109f6170827c86c711f48698362877317ac92c42938bfe10b205cc29301710e7e0f682f30f6d02ae05680ab073d0eb624b87de875710e4374439d83364a121cbd1570a550dde58a941516950b66357866f039e02fc1bb41f785b207da189c64f06250e06016801b04210df676784a51dad0dde20d8c3086071a04181436f8cb61abc10e436d8d7219d21b3c5df10850d8e2f58551066e11f420543598b820e243d043578bca4b3c9dc80f5006508ae1158508869f153c07a93b6869b154429c4343971a0b0c54c433583d2022a18fc3fd080a0f1a0a5c67f02950c762ee84270c590c6e001834304da3892181c30327850c6623a81628627194c32b87a685ff17840d5808d05fb11f4247425796121684581420f809608420a5d2b701d24e5a049c093080200220a4d22f279e030a09dc05d0f0605242b1813a8293052c02e8dc3041e091c2b18257036606e41b181490aae184498541498ac614440a442578296083c2808e82841f091c02e814b041e370c12b802105f9095e0d9809d08ee0aa438f82571dcd0bf604a83851c2a05ec0759317241507863278598829701740f085570ac616c402f89cb004216b42858af316ce052c4f6420f80ba00842b1837b041d0bbe010827e85c31b041d842cb88f60fe42ae931a84ff09fc02e806f048e0b8404a85e124b60dfc165938a85c322e42d689d70b5a2bcc2d68b390b5a4acc90f810313450b4e2f7837f0d6a3d0c04a8e15282203ac1698957273d0966773825908110b4e93086a8859706dc0d882d91dce095c061847701390a8623e85e1011a123a149c47d02b614b2141c0e9264109fe9f5824684fb02542f781bb06fe4e2c92d425983ae0d5a123c2590cce16b4123805d0bc20c5413e8995124a50f4122847d04262e4c5ae8f2d234a0caa13ec5630a8509662b185ad00ba1e0c2b9860f0aae14e45974247804216b42d8805d048e0b843d4837d04ca17841d086c10d3e044419a8c7705b231cc06b82cb0e8212ea123c2470b5a01743c18a66848f01742d185ad03560f2c11dc37b181d08b63f884fa84331acc10c422585ae0e1a10cc5590cf6027c352420f8b4616b457b857325662ac20fcc00b07c500ae01581f8840f0c0c1164205804250b20ffc2b30e3107d6010905c824b0aac09241ef853e1b220d1d1b70805)))) (q (q (q (ReplayFast.packedGroup 6 0x191434986a8826b018405380cf054201bc09a86450b0504d6030837f1b81033e0ad805103da17842f381b705e6071412580cf071241d2067c051049604d416082b5019e1d2c3e392690be21c0a0e2cc250b42307a0dbcb670b424cbc5b1413585e601440f6813504dd056e02881ed0bc22da4613815b02ef09bc8dc873282b701442f38b690bc2309c12581ed1fca1d2c3e392690c4630a207bc24b03da41dc3ae8f6d0f660c3426a9176819f01440f6835f1fca4aac58640a7814e17842f385eb180a2ffc02e8c07265e168460040a780c20dfc0539139180d029e01080a717fe002c13f40a786ee0182028c0f7014e018402880cf02b617bc169829b235206dc0d88647013e14e2067c05100c2029c0fb80cf180e0bbc5ff415b814e17bc028806105361ad48d486490c8a4f3c9c682cf04b1029e06780a681ef43b402840cfa3fe014602880cf01ed03f60108ac0819f033c5cf815b0042018404a8c0700de0e1457a8b69038a085c0bb824501fa1ab40be90ff0ed907161798095070a07a40f982011fca14243a2938d279e3f4438f8ee7048a0de40a8817d009603f433d841907120e148629137034a4f9c8a082c11dce075c28493c10a5e11e41e341778eb21d147e882f3070a085c204824505820de48a08151034a43120adc0cf167601845cf8b69023604de0108af482370e2c20c41198a124dd401940cf80c201742f180cf171a025417e40cf80160184067826302762ffa067c05d00c2098c005832f00420be40678af7027610641c58b3281ef0144053ca99154e029c54f85eb07aa017423e85510815039633d908b215e18a4329922f016b4e3416b40a787a62a9a028c22505262a1c0288aa11a562a04053866b004229f4541838b05e60e643ae875b1eda1d543b68f75065a0e9c09b89a0814f0a4c0108a7d016a08940288d2b15022a8455280611546029c54f824f06420574265852f08da3ba43e280911eda1b3a053c29300a22a8405a85a1154901466958575052601841128a83004229f417980b5154a2a1c540838b06ae2a7c1ca811903d60144053846d08fa2a8c2a38c310be24d5c2b787c50f9209347b687550ee21d847ba83a7127e03940c1870b0df23f7c10d832b065219b47f49398812344dc0e64051844a0a4c54380b5154a2a04030802114fa2a0c1c58357072a05441ba875d1eda3dd407e809101ee014408d40f780c2089435780f6823701ec030822502ba0a4c5438a8315020e2c0a883750eb61db41d282c1016a2a941ab839507e2046a048c293150e01841128a8315020e2c010815106ea1d6c3b683a50582057403d80b5154a0d5c1ca86710cb6501c048811b86c200ca048c293150e01841128a8315020e2c0108a7d02a20dd43ad876d074a0b043ae8f6d1eea03f41f581a502b619c4048811b1d6e089c0e740a7844a0a4c54380b5154a01841ab83950ce2466c29786570992132c0bb86af06f647bc0e8851f038a4b34053808d26c200ca0bbc52f09961324030802106ae10549e4840702264f24338817702f201e434b80331ede11849864415954a01840108a7d06ae0e5420a87451eea03f48748178882b14bc265865700c22a0c0108fd11e5a091496693210d3a12449e380910a1104660108a7d00c22a0c1c582f3236241c43a48fd30e961d140d281510f6a1f1c7e883991e5a2a8c12291770a8e0fcc03786230b7e0464236865709964b3499085090d3a02442484395953e008453e806115060e2c17981e9236241c43a48fd30e961d140d281510f6a1f1c7e8839915464e8c8bb854707e6188c2df811908da132c874932086af093c9b3832085b30574265910c85270dbc03041c5873a0712112c06106de2a6207ac4090f9a3b9a05ac65b0d6e1c6c61880b500c20e1454c8a870d3a1adc07a8a9f255e2a041c5866f03ca42bc238860915462a842a387dd0cd60b041749023074a030c3b686ed2719046654c86e50a5e516c55140f5816a01841c2838314fa2a1c34e86b7255e2a041c580f505821f7207bd1ef09fa147a07ad2af15022a6435b907103d24c243128629225219347bd87db0a3d02d60308385150501f60f483d480c304645338a5700c201f4530865d0bd61a7c3578a6900ba0d34307851880fb018416c8a1d00422834178811914ce091c534865b0d5e411434f8a650bde28040f6807d14664cbc75a8a630f8a1614515407d8042283416c824714d2196c03086af0d3e17bc50081ed143a046453382c3064a28aa030c2d9143a0084506806114c2091c534866f206a0894527866d05b2091c534866f0d2e28741788a570d5230c42f88599033e14b4295846d08fa12f4532854724a64d5a030c24f14ae0c8426582d9143a008450682f10d2e0184500869d259e093c19080f500360464127869b14ce295c0a880f714560fec05a807d23e102d65318a65016a10ea07aca57279e046434e80f50d3600845068a6705b244dc886852f14ca11b41ab81e9072a1d2c3e38ee914c619dc2a78fbf25c22904149823323961474223439585b246c450e435794ce189490d8a410b52298a190c0f510660ea208cca571c8e1ac408c8a610f9e0d5c26593cf06420b5e16a896c82330b5c35881192892280208cc1ed05b2287417885e7048e29a43b98a630cde295c08c8a650d621edc2d283f314823de4509880e85b3) (ReplayFast.packedGroup 6 0x3b0a041c07104b60d241328ed901060aac365402381d232cc276812f274e02c474380851da20f9ca0285f90b2e3aac1a480231d85018607493171d9a114476940338022373c0d281471daa050c70e86fb01d20334030904b27424ff409880b1017a1364767837d01163a1c76580331d9a0134089831107a23aac1eb83e1004610447688ec30ef224bc3c285bb08e500ce1ec85770821004632a8651034a051c76a8ed70312050c70e86fb01d2033402a8cb3008a03cc0d0819d1d0e03dc9fe81310d7e0df476784d900e63b2c05e804500f2024465981750022078c01983d706ca10447e38fc9053a0aac7648ed904f2427c12e828903aa0b2c29240119d9e3b0c0a98cf100223f1c1b2841081ef01140748f1c81e7011437d80e91e3a0182072c1391c39036e07984ed2445033e24b8ed08173189c76940b5893a0e6a048ced7016a02446e740b581b60902054cd53051e3aaa048cd53006e3b4c24d80910e1d029e02a8d5281233b4c22e8d5281173b04010931680c33a546a986fb02863e8c70e40518122029c07b808b016a02e402880cf014e092ca0a80a901ca17ac16082f500c21adc31785f1081a15248d0860915dd02e605380b881cb029c04880a901ca03de0108af2815302a402e813681cb008435b85e7016a022c02880cf0496505416092470ebe1f1c0538aed25b249a2067c0a7012202a402e8061184a072461385e70d6e4682053c0b50122022c054805d00a2039405380cf184a309c60c81ed064a0b049f440cf814e039405a809100a202a4045805d248e1d747b692ab18363074896913501ee305a053c0e5011602d404880a7015201740288b9d019e2e7c5cb824b226a07b4955874b0e6a1f1c13783b524d1039605a809101160c8c05380a900ba014403080e5180a2e746148c250d5e47bc92384fd0eba3db47f2878b0a3d039605380a900ba03f45c680e5173d03f684585eb016a0144054808b0ee603f40728c0301ee3002072c6b101160c8c05380e500c103f605a808b015201740288c2707fa03de17a824b0a9250541da840c816b024403080a901160c8c053805d16b22d9c5b486b7016a2d84072c66f09fa47bc85784e50a3d02d60488b6700de018402880a916b2179c045805d16d244bc1c18ac125561d145b285470cde1dcc8578b63257612f405a409181ca03f403080a901ca022c02e8b6916b20bc407b824f02120c240f4862507520574048410980a2029c05480e5168e0b0c02e8b690e8e1db498983a481ef022c1788051014e02a40728b47058601745b48b6516c24b7495581ed07121d2c3db87350f8e0fcc38182750be20204996935681cb029c04580a900ba04245cf82f500a2033c12580e526260dca072c05101520424067824b014e022c07b875d0ebe3db43e392ab1fca4bc45cb81e9101a0392084c0f700a20994054808b00ba0b0c1c58325282a0e9496e81e9049607c43b68c190c4a309c3ad893f02a2024207bc0f70173008405c40f7811602a402882c3282a092c1dd40a980a209942f08061015211f407b855108160d8c1ff8fc1069a00a42ea40f781520be404580a700a2042408f80f701ca16845cb411f821202a417c8b630b422d82084c05104ca018405481e50bc2022c19180a716ce2e7460d839902761d746148f6d0d5e4aac8d08af2815317840458323014e01440308b8d16b20e2c0548bff0276301c35791a115c607b496e8325180a0b0408640a98116029c5c68b59071601441328109023e30141a183a50eda00843a38ae301523f92084cb59014e2e34045805104ca0914a0a82c3180a1ac41de40f785860e2c36983988117022c07b808b165201840848b3b00ba04ec16c8b33049e0c82084c051026a022c0af8b39058601845948b0d014e1abc27e81b702120be48f78b370a3e3efc59981ed02ed06de053808b00c22ca435784fd00a22c3409a815f16720b0c2d08b33049e47bc190851f05b2189419a8b3682bf022c030805104ca2ca458680a70bce079433186b100ba2cdc55c84fd167619bc85791ef0a3e0a2c50984e50c120f2c59983f3073d04d604580a7162104260458b3481cb029c5cc40cf814e2e6a045c00b01161ac40678675180d033e04585e70ee61ac4005867500c2198c0288af516d20ff40678fe503d207b40728c1c8117002c03780a700a209940308109026a34ac5cf8c2916d20ff416185a1183a17ac19092cf00360b640ae82610416309c995824b011617cc29081dd03d23bf40ff861c826b002c09a41098016042409acd2b180d0426037805104ca0be4084865d0bd63efc2a7815f0ad6101418f81e707f5042600581b7026a04220dbcd2b185104d609a805103da002c0538d2b173e2da461382c302ed04d60058134819f1d147e8874b0f8e301c5b4805104ca079461385490496033a09acd2b026d04266958c1c819f0d6483b40b99592029e03080a70172017406740b98d6a02e207bc0211571033e067813706d247f407b806107220a24067802103922bcc55c82f5021203dc028824b06e61d7c3e380cf25e24cbc57741098d7601841bf8389079e0f3433786cc81ef03f4067c06106ee033c60e806100a22d841448c19049619bc07b8109236503de8768b330eba3db418589e6819f01841bf80cf0d6a1a7c030837f019e44e40288b69026a309c07b838902b7)) (q (ReplayFast.packedGroup 6 0x3b3c255940500c2396c0508ecd1aa651047ed80bd1da6354c06880550122010c7658191048200ac1758cf11d8501860cc813300c23faa020c00d01423b346a994410dbe1e4c36a87771fb6034402a804d09de020c72d809b03323a1c039804109320284766807f01223f2414b80c3095a3b642fb83aa81070134019800d01423b346a994410daa1bdc0424033807a387407080e3006501360508ecd001a020c36a804c810713640508ecd01061ddc37b89011d9e022c76b40a1890e00dc6e7409b81e2488a041ced71da6354c0688ed5007a38746a98039001a3b4c22d849b01050266a258066811700f470e800d09b213b4a298e5a810b1b6476b4083a0fa019a03dc06f012212e44bd86211d92074c76c40618136090202dd441200a0eb201ec03d0045015e38a8fdb009b51046a9403d9aa600dc6e7816f1d2a05b47438183001a3b4c06a81ad0e2a3f6c01e8ffc8097121c01fc0cf096500f622e8ed2806f354c7698037001a117447a80c71f6100be6a9800d2075009e013933513e9009e2d181a6801b3b4c01e802f1d9e1264013800d1d2a02440258057037e00fc6a9836501320134048803d001a3a540258057037e00fc04c80a10d820e846598027005e3b3c1328d41050e0a147648fff0151015e0068e950332396c01e80271aa6050409c853b1c3a3e2c1d88110807f012c01e802f1d9e1264013800d1d2a06d46a9836501a200fc026cf8b2582387400d8049027212cc7668e5b0f1a0f640978fc709b2104201fccb30122003474a8027007a012c0da8d5301a21b041d0802f1d9e126402d82871a823aac1408285007d012e0068e95012200f40e081991cb6070c0138cb31aa604e470e829b1f1501060c78ed6807f3b247c88ec2807b009c0068e9502de38746a98039005e0d943fe8ece805f009c0068e95005e3874022816f038e009c0068e95005e38747c585ef04ca05bc6a9803f1d9a00f40688055012232cc72d8ed70936064c6a0819703363a1c765807300823b2414e933e808309e41518d48805f354c01f8ecd08a203440068e950272051472d8ed509da488c0178041280a34cc7688ed920824d2405a4041801a3a546a981391cb606640a28ed509da04cc01f8ecd01b6488c0178041004e01e40488421040e010e1688240808332cc099831308a210c48a4805e807f009c0068e95012232cc1ef803f1c3a04e40a28e5b1daa0664276846102664e9c18992df1e9e39042988ed9001611743108bc71ef60c3a01fc3df02de3e2c2448d4103320504230870d041a0442013ccb300863b340138e5b007e02c405f8d53028204e470e804d00820f7c23090e70e1a3d5c21784e70a9e14d407693168083373c0068e95007e065c7438ed71d9e0d940138e5b09c2244476880431d9a354c09c8e1d009a039c0cd8ecb048200ac05f8057019601c46598041009605c40d88153213a045c9358ec280973b2c743810f0bfa1f0c0778d5d069216ec4558ec2807f009c01f81411aa5010676c857b0c42049201fc0431d9a0904013803f1cb6015c6e780cb001a3a540488cb31aa604e470e917f1d9601840df86fd008205c429d8e8700961a7a030c00d1d2a010c7668241004e00fc72d8d53027238748bf806103aa008a030c241001a3a541e480271cb632cc04880431d9a00fc6a981391c3a45fc76580571b9e032c0e081671e7a3a1c025c0e71dae126c00781531da23b0c2e482ad04f6097a01fce5b19662564010867b113e4c5c0728d52804f354c01383650096373a013c00d1d2a009c9f38e1d1b9e4e9c7438199025e03840218ecd007e1184042403f9e9e3b5c0078ed0804f003474a819900c23e8c70e802709da0212013cdcf001a3a540cc80611f46387401f8241005613640658ecf00b6009c76883652885009e0068e9503323e8c70e803f27423a1c09680e1005a009c765818d02a63b0c1568082804f0664096802705a2431c33c86b3082d018626c82411b9e003474a80611c3a00fc037800b01160b44863807b0d1e13b4257841f1daa3b6493c84590c422f92045cdcf0482018470e803f060613640068e9503320d4c03d80db010b3b540a28d5280f701bc0488ecf0886510c7688d53066215ec15984ad1fd501860218ecd004220da025c03713121b5c37192248087113c6e78d53008600ac3874033a446396a015c49b1dad00360068d52802b0ab4008c27904b500360d28143028e1bec70e8ed501d23b5c006801109da04c4097814b017e419ca028ecd1da211547694011834a050c70e86fb00220054011c0210221005601080e9034a4c5c98f942b092500460d281471daa0df400681431c3a1bec066819d022a373c9d384e909b24e840ce8ecf01d200dc0088ed1002a0184900401589b21a0403d8ecf196600540ed804b03be14cc0fa8ecd1d820994224908480234e9c27493a10d02067403d80e919660fb42fc8011002b42cc0b04011a74e1364074931700c23b3484287790dc64e94769400d834a051c76a8ed70312050c70e86fb01d2033402a80911966195c32886550022373c038803700660c8c1a0830105f63b2c98b8ecd00c2008c767837d002a0214743807b02ca43549d390cb0056136404185f91da61f9c0064085806e3b5c0c480cd010a022c7684015817a0a5c00a8fc909b23f1c842408b9d9600dc02a808302ae) (ReplayFast.packedGroup 6 0x49d430d86b30ba21b0c8968041128a0dac291855927c20ce40d282b7273a11840048a07145e28ec53c8a1705864502017c1010001008e1158440803734ac00080410241004e06e93e080034f848db86b30002004c0b3852b0a5a193c20b802e8027008c000c013000227bc3b786b30cf646dc00d802f034612b430a852d0a5205ac0b4864900ca08742094067801600cc03383fc80cb1acc2e280650919019e081802680cb14b40a8934d2196148c294867b034600844f783890a021dbc8db806501ea3cea032c3f3099212f42008119044247140f480331fa60164081805d137d016692184d68037008400089ef0ede1acc2ac8041037e058c06e80d900b201942e785c720321a7c324865d072e00b400d8211110501961a5820880b325b417f820880270db4000c0410d660004337839d0b31000602080010026066c02c914f0c9e191429580ab037e05ac2534059802600840208001236e182c15f82d1099d004e000806506950006009806700f20002015c02106d5000694286b30d56428c327852b032e46dc04f805d07fa14a485290e1280a01dc00286b30d56428c3278529095a000414b80410a56065c8db809f00ba0b148529147250a008421b802b06d6003402c85811e3101660068059019201ec7388dbd1cd6126c0388195014901ee0068059019242940c9807b13d63c5478484b11dfd01ee0c984a509c224dc83d407980ce4294851864f0a56451c35986ab0a524384a0292850042004c03b8041018a06e406c836b031610dc1fc80031c6e389c7158d071bea38ec719807109360a640c984e10aa5019e02080ab0336010481f819b00ee019c15d8041186200841b5824080ef45fc0324067a29e193c0a4406581ba1acc85186ab0c9e0acc29484ad0001004e02086b3002614b4294819703c100ae0b486188027004c61886b30a7a4004a02925501fd004e02491b7095a00ac15481ab0c3900068db800100261b1c295402b8d6607ec015864f0a560084020839302d60e1a020d1b70d6643b4032806727c206ec0da84dd008206f42e5816301864a1485186ab08da0b1430b82b305720084327852b2192455c016801b012e14f429188590a02084411c83bf07f2498418d8a0705de2aac7a690fb155101ae2d385ab061d019e9f080bf03760c62032d3eb011e0a6a030c7211825016e8f7851b00a1015e0248050809b19bc2e1404b93ca143c5e34049a4c6391c35e85e50c6e012c02482770c5a008417388890f9e07f41c3404b8d7a50bc026804b01ba01242f286bd0ada4c1c0a6865300ae066c16e81bf04a205ac295860b0719015e2f2856d0c9a1af4354404d85ce012e35e912a8093179417b40438bba0f8c73e4041837a06d404486c3018500fe9fd86a880630224018403d95d2014401e805d069a154406f82b9114a06ac9f08615055100f61e98afa806f179c31940318a9e177c06991810ad9007e018801f042100ce57b8256805f0aa4015d14f057e428a012c0ad05665132006c00d1aa6009421b803d1c3a00e476980d100ce1b7c3c9802b007d009601780251d9a115c6a9402f807a38746a98039001a01ac0158ed1004a3b341ed803d1c3a354c01c80410dad009601283df006613642168ed325be354c0178e95005600346598037274e1bc4189853108ba272201bced71aa63b4c0688ed9092a00f470e803900563b4403b800d1cb6064c01b8ec9053e3fe201bced71cb6064c6a980d11db202fc0608055005e3a540158ed100ee00f470e800d006e1b547ed86f710d60f94765832322f900de6a980d1007a387401c800d00c900ce769803d1c3a354c01c8025005e3a540158ed1001a125c068845d00ce1b7c3c980331cb6066403d4033801a354c22e803d1c3a00e406880670daa1bdc9cc81931dad00960128ecf00563b4401e8e1d001a3b4c6a983650072034404c402589b200bc74a8025007a38740068d53007200cc04d8e871dae3b4c1b2818f01a241ba012ce5b1d9e00ac768803d1c3a00346a98039006e0d940128eb8806f396c76784e11dad00963be87811ea61b7c0129398805f029c76b8ed301aa00ac76884a1031201dc0068713006e373c0218ecd009200bc03c8ed71da603540158ed109420624006809119660a5c0258e5b009a01fc02d8ed9053e3b24030861f00ad01fe1b28fdb1da6035401e8e1d001a4e246a9405b87be415c25792df0cfa161c06184ed09e214d432c8887024e0dc40ec8304809b3b5c76980d50312003481b404b9dae3b4c06a8189001a0134764805b0c3e018476c804b0df240da025c03d1c3a038c0218ecd005e3b5c006804a80c30a5c01b8dcf00863b340488cb305560a947658ec304f212241d782ec80b73b5c76980d500563b442508189001a015e25b908d0f1d013601e8e1d01c6010c766802f1dae3b4c06a802b1da212840c48077001a07bc76c80b9096e1e3437c804ba7ca1b6426c83c51d9d00be021802f1d99010e0158ed11da6003402d8d52805f10dc01b8dcf1da60354017878d009501063ba83e907ed00ae769802b1d2a03540068ed7008206240d6404181423b34006805680570284766807f001a0244769804d1aa6015406894410daa1c1c01980411d9e12aca0280611cb600ac06180010302066c76b8e871fee3b2c24d8123071e0562015c091001a01fc769804d0082))) (q (q (ReplayFast.packedGroup 6 0x1d6c2dd9293013e2d6c2ca886501f20caa02fc03d00022e3a02cc05f0c9a1e44028805f009a19bc33c8001258e19ec00c88730206016419b83f309ae1e743a7830b166101660f4805907e6236a02fc04d0f0619bc33b80a100090136337867700a2000402e804d07fa028402f85a5181902860288001086e0022026c051009200043378c150cde19dc1fe8051000216a40044003a206083c001403d807a1ad40fd805d007a47c401e85eb0aa2102c23b945f009a08b4028404d807a0144326916507fe013488c403d80a24fac876803d05de296204fc105243d026e9b68fea813319a40c3409780a200045f540958c9a1e42049c75126263dca048c2f11eea1d143a887d7214500d643686b100f1004e009803480eb004c8c6405b80263e3a029c07519b10106337804100a242bc723834b00f60b52020c009004201045748a5d00a245341b78bed1536140c0f6856713c501062d78009801201040298c15061e4d0c60240538bce0024020805700be016c4a8886d0d62014437a854d14bd010602983150081014e0488053061d02462f580910e463f0c436878324ed02460248bbc80830f4c6054009801201043b48047177901868d88708808f1acc0fd40418012010402380930b5a2d6c5c78a590236002c59540478126100c47f82ef00c1010600480410122014413e8a5e808302445e380090126025c0238b95013207a45af8041048a026c2f18295012a297a04dc95105820b6ca0a8b310432301a020d241181a178c4ca8040813302649208c0d0b762e5413287450ea23f442d083fd287e277c5988bef16be19b439d4097812e002204ccfe516bd025e0488a5f0bde0e1404a80510d66123c93084171f9d002600480910126025c04d8099153a30345af8b9503da0b0c19281770b422cc4609943f07f9026e0488093012e02642d6805d0b4e0dec60440998c4a07a40298a9d16be2e54161817712a6304a04bc09101262f1c5468b79169a0b0c04b81e9064a002c58b409781222f1c1ea805e8013024c0488009147e0ddc02f400980120ddc52f80530013002460690ed00c3278410f8b2a801301841778b3105e22a7435a92ab0b421d2c3a283fd0f8e3f4433b837b182600245af4061a42e17c42d68a9d16be07b47f285a10e960ff43e3943700c1024e010809115d62b4c01085ad0b4e2b947df8ae68123016c357802115a6024433a8b1713920c2c3a28bbd0ea2453407d87e116990246337903516f1014e1ff8052811f023c135826d1975023e6508269194501d62698c7480e74c8408840719f7a0c5c835406381e2067416f93a709da3322020c5a107f900c64a2800b07f1006601e89e4802700640058019006201cc038876d008201d41d2838900c623a435886030eae004c17185a311bd018e00c8073008216b42d388df05c6018c1bd4075808200c400c82c1021a23a416185ad10d2490446f407380e21d4c0208019006201d404786670656505410982c100e60084086943d1146169c171407380ea0064018808f00e649740f480710cce505416087530656084c1d086830409023e020801900e601d4010887f24ba07a409d91f1117501c601e808e806300c4020c05d003100c63c1803100320104038896b21da0bba038c03101220084451801900160f5446281e9040601c443b409190060102018c0190082002c177803d00622502038c07100ea024a018c0190b4e0b8c0318041003201742d3803105c5023e010875b1116225446b40418032002c0478307115e006404b88fb00821d74048409782760062049d02d2361006601e801910a502464408895119d006600c80510002253a00cc01900a1023e01088808033196c35c821d0032008404780011115023e0488103011e000446b409180e201d440c880b102a22543af8735111e25d441380491069006602886c1012244f428d80190126025c04c88611016040c04788688133196c10e409780a202440498327107d024e89e851b0032196c049873710862112049c6c1012e20141bf927d0bc217144188093104d025e0388075020609cc081808f109613ac46f409190ba02440288097130e18f43248957129d025e01088a9012e25c487a87c90ec22254477409784c6024643c8091130e01440388075004222a404b87310e8a09c4160814f06ba20ec18588ca812f01cc7e889b311dd024e03880751109024643c805100e201d41b38971004243b445492ff1195023e8858894811731d434f4089812a0442042c2d10d51020e04285ad010615ca042c08503f204745fb40858b46169c0fc8083823a18aa03fc0270042040c0194027804e27dc4f885ad07f901ee359815527c101e626d80c30d4e0ac431940778676401c1ad4065870a02da021c8bd0f121cbc06140419eda01f48d8403d80020142017cfbf069d008e01e8b08803714ec0bf4013808647c2004c7211d164ea2000c6b3000202ec02e802f0036008400092750be21acc05d912d0082019400486b3000202ec93a861b236e1744295819f0d864f8415b85ef005e006c0618013246a011c148400980364d34261800900ee148c26584c3000219dc02091b701264f840b99223004501de017801b00420104359800124ea17c405d912d00cb0e1c2e28a2f147629e450b8a7714de281c16181ed05c100262618653005e006c0108001269a) (ReplayFast.packedGroup 6 0x8cc01a800b289e15d43dc87bf0eee1b7c03490c3000e009465787d10b2232a200fc003053e15d400a801d086e335c01f8cdd0f721efc2c887770dbe334c4c480070fa1000e2ba8015003a10dc32d82230452197c011800b289e197400f80250056090c01f87bb0f7e1cf436f82c7131223c41328039000500fe21b8575006e16e2015c4370016513c32d802b006b16e42da865f07dd00ae3dd873d05920e840154025995608cc66b401f8076393c8f986dd03da134200ec65d007a00a4225845d19ca338c395859110c6013c6758c6b003a32aa00ac65d18b2189c00a803d0052110c6298c5510c61cac2c88c3f009e3174623801d853e227200acc590c4e15d400a803718b610dc62c86270016197434d865b0d32197c2dc8c350f721ddc6278233188e00449a58461052a3154243940918ad005632d8501261e0d42008cc470aca314a006c00b011e3194630826718c5002e005865b003a004401e8015001a12bc129802518a50056008801518a90036008800d046a313a006c01f0016007432e86930cb61a6400683330009003600f800d001600f432e865b000a219c16e83fd0b622aa200fc6470c8a165c95f86990c8e00740058f4f0ba600441188c5d188e1fbc02e8011003a002c7a78c570cba196c431863518a6312c2b285bd18650046008800b003a1a647a780350fdd0046005803d003a196c22f844b0a46339a006c00b007a007432e86470c8a197c132800d003e4b1411892e108620042012c4530a46316a008c025087a112c629400d80860034008803d007e3164023c44b19c9010e0068011007a217c01fc00b003a1a647a7803590c6122a008c00b007a007434c8c6b0fde31a42228c3e801b00340408265002a0042014c457002f113c62c4011807a005c008802599c2115c62a40178016007434c87ee802b00f4225803d08863162008c00b00524eaa006c081001600f400e86990fde00342258c4b04d6311a006cca904d632f2005c06f003a1974349865b0cbe0034007800b022200c46378c41028e004463c400b801a003c00e86990cbe002c6228015274e310c0128106802b002c0068c45001e0074349865b283a005c621813f18b6004629f852080170034005800f046e08d421b801d0d36197c0088c91192600d400b8c7d007e4c840bd802d002a034464e40158076072c32d90c30daa3eac12a8c9b076600ac191905b002a325201fc65f0d32009201ac69b18de05e409c93a718f90046006800f003a1a6c09e8143002205e49d38c6c80230034005800f027a033411b8235086e007434c865f002e31fc01d90c30db61c5c008802581d605b498b84928023320406686450c961a6c32d865f264205ec63d802d030606bc1d0802b06460d5482d82b10022320a00bc69b0cbe4e9c141400f8cb60132005c00d0cb6002c0268c4f19321a6c34986990cbe00940a1819d011603a4039400b801a196c64c8437003a313c00780cd003201b400586db02661c5c0c28c86801f326434d86930d32313c0128143002e022a006c6470c8a037401a803f008600342ba842119a6166c95f8231095a32946278cd7042a3352006c0dd006a196c01f800f00ba010c24a843707fa011c0068231194a313c40f8cd6808f16042be8cd3095e3372021c043018500fe3228693017e0212007c6470d324eb432d803501ba007432e86450d361a4c061803f0ece01fc66d8cd701160f0486493e718ce323c64380e7001e11dc66a40358cb608d41e1802b006a0374322864b0dfa497c04d819b06a900d611a804703660f0c06e86450d261a6401a80850d5242fc20b809c808f196c1e1802b01ba191432590a121120d5201fc0bf015e0c72012c03f190d0076012801d05ca01bc322869302510096012803d20aa335c22e8c4e804b009434987ae804b00743238645008e02cc0608024808f007432386450d36197c02380dd045206fc9a780c30856166a023c0510d2614fa021c6450d260ac415986a6807f313c09e8c98803b007432e865b0f62014200ec65b006e0ff400e82e705d201bc00c803f03d208fc0219054807f0b74322864b007e415411b8c47193e16042be8ca9195e12bc16a812b18fe0d5409e819b192100fe32e869b0d261a6432f823f189e00341c085811f6e334c02988710115007611a82e7055e197434d86930cb61a6432f8c4f00de00fc117801d005a044c04583f9008e321c09c804d806e0062023c69b025a4e8434380bf081d00fe174806f008500f60288001001100de028800b008e017c01b804d0d660174032803d02160d1434187b10056009c01f8083190d017e01b8001001210dc02e85b300d608ea02cd45f043202b40468059269a216429140598d66517c124854c806f0134857805d12b600da023c00b048e00040238a58806f17843598603006e01ec1748078808f1acc2e2803d059a002c1238001008e2962026c04d00a2016400080210cde2baa02cc051009a000433d802100b204ec5724059804219bc33b8051009a012401180010b4e2b9a026c04d00a21acc000867b0cee19e4326864500b20edc02f8049013e025403e806b012e1ffc3a38060813f1404388854107fe0ee482481a880bf014402c80010cf619e409d8be900b219ec028800102762cac02c85050cf601440268661000204ec02f923f0fda1dc43f187510fca)) (q (ReplayFast.packedGroup 5 0xddc5ca800505862cc41d280590712304c8528585005e1072002c2c307161e9419292dd03d2001460640079326002400380211416297c19f85130d0a1f943cb800b020616747c181e90c82135c1fa880d14b1002e52d80070b56297a003c00714b6002c52c80570b522972005c0070b4a296a003c00700a21ae43b2400780a2145c5268007020634ac50d82f11eea024c3a240078042282a002c3d523e2304a001c0030016515a001c03d0006002c11e84370cba00140038c5318b24b141ef844318a9001e00b800588ba00140148ce2800b117421b80470cba000c65b80050d320f7c43192c528ce31ac6558575010d00160058ccb189a000c658944f001e001436b86e31fb61b5402a800b1986001c6398145028604e46668c97190a003400880d900ee33141538013199d00460058c730cba1a6c32d865f02fa00c2006c00b0c8e3d8c0318cc5093201d466740078016001c8548c64800f197c088800b263e05bc0748c97027a3212002c00b0cba197c00290c311e201a46518c65007231cc661808900e100160058347198e197434c843708b611146668cc907be218c38687ef18e60f7427681391909000e001800b0cba196c32f800d199600cc01b8011004a00140f68267186a32fc1618f2b06ba2e92002c00b000e513c001865d0cb6003400284370022009486186dd0e7e08cc665869b0d32197c00e8295051a3cac441806719be31dc7c9811102de3272008ccd7001b001c0018011002a007c1328f3904ca0034011865d0cb6197c013807f18e23e2c0228113192203a409e8c7e804700dc32f865d0cb600cc0f68c350c4e008c19e8067006a009a011c00b006e196c32e865f006607b461a86270c42334415e822f005a002c32e865b0cbe01fc98f8c72803f0054008800b00061a6c34c802306ba3cac00f4023802a004400580070006197434d865b0d32197c0118f2b11060cf401b801d00ce009c14a80350c4e00ac5d68c71194e0e8c37f816f192100d60058c73190a1bfc0b7813d192d00ae48486df0f2600ec22e862723e6028c4bd40238022002c001869b0d32007e146801d8cba196c01b8a24802b004400582428023001c001800b0466330c22e86270cb600dc1fe865f0cba00cc0f4815b0712196c32e8c350a8a2dd47f28fd30e8a054404c8bfd226e0022003c0070466313a003c003006e196c32e800b189a31643138c351316197c01980d70d361a641218c4700224d2c0f68295051a121c7958c5711060cf424b8c5118860a740c8805a8007002c0018c4d1996117401e4003802a000c311862719d61644672844b0079000e00a8575003a10dc001829f003e) (q (ReplayFast.packedGroup 2 0x34003800b171d00368ff800280170104001400982060242003c00500a2000c1d086b90cde47bc00d853e800b34ac001c037000600845758009086e001c00c804b00a21acc10e8a9d000a3054024932718190016001800700a21acc10e8a9d00422bac00c810316be1d643a3876d0e961f1c00485af181a) (ReplayFast.packedGroup 1 0x510002014401e800d000e002c02b8b93000616a45c840038006001c00689c1000a2c3c3388021229a2b1c0048b868017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30262 : (runProg 6 (evenMask 217) (s30262,get4 s30262 0) p30262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h64 h68 h76 h84 h93 h102 h104 h106 h111 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30262 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3967,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z902 84),(R (R Z4930 u14 14) u48 48),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1751 102),(R (R Z5818 u45 45) u48 48),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2852,(R Z7058 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z247,Z4263,Z247,Z247⟩,⟨Z1112,(R Z5215 u48 48),Z1112,Z1112⟩,⟨Z1911,Z6182,Z1911,Z1911⟩,⟨(R u121 Z3060 121),Z7308,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u42 Z455 42),Z4452,(R u42 Z455 42),(R u42 Z455 42)⟩,⟨(R u121 Z1276 121),Z5409,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,(R Z6734 u68 68),Z2242,Z2242⟩,⟨Z3433,(R (R Z7692 u28 28) u104 104),Z3433,Z3433⟩⟩,⟨⟨Z705,Z4704,Z705,Z705⟩,⟨(R u126 Z1544 126),Z5594,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u52 Z2623 52),(R (R (R Z6845 u28 28) u68 68) u111 111),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4022 u48 48) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z945 84),(R Z4961 u14 14),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1797,(R Z5844 u48 48),Z1797,Z1797⟩,⟨(R u52 Z2884 52),Z7103,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u7 Z314 7),Z4302,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),(R Z5293 u48 48),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),Z6354,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z3246 127),(R Z7449 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z515,Z4506,Z515,Z515⟩,⟨Z1340,Z5452,Z1340,Z1340⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6755 u68 68),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3501,Z7799,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4777 u48 48) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1606,Z5638,Z1606,Z1606⟩,⟨(R u52 Z2667 52),Z6887,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4056 u14 14),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R Z4995 u14 14) u48 48),(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨Z1823,(R Z5958 u68 68),Z1823,Z1823⟩,⟨(R u57 Z2947 57),(R Z7153 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4352,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,(R (R Z5333 u48 48) u93 93),Z1182,Z1182⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6478,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u126 Z3306 126),Z7567,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z555,(R Z4627 u45 45),Z555,Z555⟩,⟨Z1379,Z5497,Z1379,Z1379⟩,⟨(R (R Z2506 u104 104) u110 110),(R (R Z6788 u68 68) u104 104),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3551⟩,⟨⟨(R Z806 u76 76),(R (R Z4830 u45 45) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1646,(R Z5682 u45 45),Z1646,Z1646⟩,⟨(R (R Z2741 u54 54) u61 61),Z6918,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4191,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1074 u93 93),(R (R Z5036 u14 14) u48 48),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1846,Z6046,Z1846,Z1846⟩,⟨Z3018,(R Z7222 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z387,(R Z4400 u93 93),Z387,Z387⟩,⟨Z1223,Z5387,Z1223,Z1223⟩,⟨Z2207,Z6602,Z2207,Z2207⟩,⟨Z3372,(R Z7615 u111 111),Z3372,Z3372⟩⟩,⟨⟨(R Z646 u93 93),(R Z4668 u48 48),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u84 Z1429 84),(R (R Z5566 u48 48) u93 93),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2556,(R Z6818 u68 68),Z2556,Z2556⟩,Z3596⟩,⟨⟨(R u65 Z853 65),(R (R Z4877 u45 45) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1692 65),Z5702,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6981,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3982 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z906 84),(R Z4940 u14 14),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1765,(R Z5823 u45 45),Z1765,Z1765⟩,⟨(R u127 Z2856 127),Z7064,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u102 Z286 102),Z4278,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1121,Z5244,Z1121,Z1121⟩,⟨(R u102 Z1969 102),Z6198,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z3116,Z7323,Z3116,Z3116⟩⟩,⟨⟨Z472,Z4464,Z472,Z472⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5415,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2251,(R Z6739 u68 68),Z2251,Z2251⟩,⟨Z3443,(R Z7734 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z714 7),Z4716,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1553,(R Z5618 u48 48),Z1553,Z1553⟩,⟨Z2652,(R Z6856 u68 68),Z2652,Z2652⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4028 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z952 84),(R (R (R Z4971 u14 14) u45 45) u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1805,(R Z5850 u48 48),Z1805,Z1805⟩,⟨Z2908,Z7114,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z319 71),Z4307,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),Z5298,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),Z6374,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),Z7489,(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨Z535,Z4600,Z535,Z535⟩,⟨(R Z1362 u28 28),(R (R Z5481 u45 45) u48 48),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R Z6760 u68 68),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,Z3517⟩,⟨⟨Z775,(R (R Z4792 u48 48) u76 76),Z775,Z775⟩,⟨(R (R Z1631 u28 28) u64 64),Z5645,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u52 Z2672 52),(R Z6891 u28 28),(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4062 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1028,(R Z4999 u14 14),Z1028,Z1028⟩,⟨Z1827,(R Z5978 u68 68),Z1827,Z1827⟩,⟨(R u121 Z2952 121),Z7189,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4362,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1207 u20 20),(R Z5345 u48 48),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2126 121),Z6506,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3326,(R Z7578 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z569 u28 28),(R Z4638 u45 45),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1387,(R Z5518 u93 93),Z1387,Z1387⟩,⟨(R u57 Z2518 57),(R Z6795 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3566⟩,⟨⟨Z811,(R (R Z4841 u45 45) u76 76),Z811,Z811⟩,⟨Z1652,(R Z5687 u48 48),Z1652,Z1652⟩,⟨Z2755,Z6950,Z2755,Z2755⟩,Z3809⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4199 u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1079,(R (R Z5040 u14 14) u48 48),Z1079,Z1079⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z6074,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u57 Z3032 57),Z7244,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4411 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1227 84),(R Z5394 u45 45),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2219,Z6650,Z2219,Z2219⟩,⟨Z3382,Z7637,Z3382,Z3382⟩⟩,⟨⟨Z680,Z4682,Z680,Z680⟩,⟨(R u84 Z1438 84),(R (R Z5570 u48 48) u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2596,(R Z6823 u68 68),Z2596,Z2596⟩,Z3613⟩,⟨⟨Z864,(R (R Z4884 u48 48) u76 76),Z864,Z864⟩,⟨(R u65 Z1700 65),(R Z5790 u45 45),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2813 126),(R (R Z6996 u28 28) u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3990 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z915,(R Z4947 u14 14),Z915,Z915⟩,⟨Z1787,(R Z5830 u45 45),Z1787,Z1787⟩,⟨Z2863,Z7073,Z2863,Z2863⟩⟩,⟨⟨(R u102 Z291 102),(R Z4288 u48 48),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1126,Z5252,Z1126,Z1126⟩,⟨(R (R u102 Z1975 102) u110 110),Z6294,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R Z3123 u116 116),(R Z7358 u28 28),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R Z4484 u45 45),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨Z1322,(R Z5436 u48 48),Z1322,Z1322⟩,⟨(R u42 Z2258 42),(R Z6744 u68 68),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3449,(R Z7744 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4739 u14 14) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1578 u63 63),(R Z5627 u45 45),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2658,(R (R Z6864 u68 68) u104 104),Z2658,Z2658⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4035 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z997 84),(R (R Z4983 u14 14) u45 45),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1815,Z5857,Z1815,Z1815⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7129 u28 28),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4322,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),Z5304,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2036,Z6406,Z2036,Z2036⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7503,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R Z543 u76 76),Z4610,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1366 u28 28),(R Z5486 u45 45),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z6767 u68 68),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3527⟩,⟨⟨Z787,(R Z4804 u76 76),Z787,Z787⟩,⟨Z1635,(R Z5673 u48 48),Z1635,Z1635⟩,⟨(R u52 Z2680 52),Z6895,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3776⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4086 u14 14),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1044,(R Z5023 u14 14),Z1044,Z1044⟩,⟨Z1831,(R Z5994 u68 68),Z1831,Z1831⟩,⟨(R u121 Z2957 121),(R Z7199 u111 111),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4374 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1212,Z5354,Z1212,Z1212⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6530,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨Z3339,(R Z7591 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z599,(R Z4644 u45 45),Z599,Z599⟩,⟨Z1391,(R Z5526 u93 93),Z1391,Z1391⟩,⟨(R u121 Z2538 121),(R Z6807 u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3572⟩,⟨⟨(R u1 Z825 1),(R Z4846 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1656,(R Z5691 u48 48),Z1656,Z1656⟩,⟨Z2764,Z6962,Z2764,Z2764⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4220,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5048 u14 14),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1895 u38 38) u45 45),Z6114,(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨(R u121 Z3046 121),(R (R Z7252 u28 28) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4416 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R Z5399 u48 48),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2230,(R Z6718 u68 68),Z2230,Z2230⟩,⟨Z3388,Z7653,Z3388,Z3388⟩⟩,⟨⟨Z690,Z4687,Z690,Z690⟩,⟨Z1461,(R Z5578 u93 93),Z1461,Z1461⟩,⟨Z2611,(R Z6830 u68 68),Z2611,Z2611⟩,Z3619⟩,⟨⟨(R Z888 u20 20),(R Z4889 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1706,(R Z5796 u48 48),Z1706,Z1706⟩,⟨Z2825,Z7041,Z2825,Z2825⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3999 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z938 u20 20),(R Z4954 u14 14),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1792,(R Z5839 u48 48),Z1792,Z1792⟩,⟨(R u127 Z2868 127),Z7084,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4294,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R (R Z5285 u45 45) u48 48),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1984 7),(R Z6310 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3204 126),(R Z7418 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z499,Z4494,Z499,Z499⟩,⟨Z1336,(R Z5447 u48 48),Z1336,Z1336⟩,⟨Z2276,(R Z6751 u68 68),Z2276,Z2276⟩,⟨Z3489,(R (R Z7751 u28 28) u111 111),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4746 u14 14) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 Z1589 127),(R Z5633 u48 48),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2662 u116 116),(R (R Z6874 u68 68) u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4042 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R Z4988 u14 14),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1819,Z5864,Z1819,Z1819⟩,⟨(R u57 Z2939 57),(R Z7133 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4344 u48 48),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),(R Z5320 u48 48),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2055 u48 48),Z6446,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u126 Z3302 126),Z7511,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z548,Z4616,Z548,Z548⟩,⟨Z1372,(R Z5491 u48 48),Z1372,Z1372⟩,⟨(R (R Z2427 u45 45) u63 63),(R Z6773 u68 68),(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,Z3545⟩,⟨⟨Z799,(R Z4811 u76 76),Z799,Z799⟩,⟨Z1641,Z5677,Z1641,Z1641⟩,⟨(R u52 (R Z2691 u20 20) 52),Z6900,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,Z3793⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4103 u14 14),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1056,(R (R Z5030 u14 14) u45 45),Z1056,Z1056⟩,⟨(R u52 Z1835 52),(R (R Z6010 u68 68) u104 104),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7211,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4394 u48 48) u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1219 84),Z5358,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2189,(R Z6554 u28 28),Z2189,Z2189⟩,⟨Z3353,(R Z7596 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z625 u45 45),(R Z4658 u48 48),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u84 Z1422 84),(R (R (R Z5559 u45 45) u48 48) u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2547 121),(R Z6811 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3589⟩,⟨⟨(R u65 Z845 65),(R Z4871 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),Z5696,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2770 u125 125),Z6973,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4247,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R Z5054 u14 14),Z1105,Z1105⟩,⟨(R u102 Z1902 102),Z6154,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7261,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4446,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1256,Z5404,Z1256,Z1256⟩,⟨(R Z2238 u111 111),(R Z6724 u68 68),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3425,Z7672,Z3425,Z3425⟩⟩,⟨⟨(R Z701 u110 110),Z4698,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5590 u45 45),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u52 Z2617 52),(R (R Z6840 u28 28) u68 68),(R u52 Z2617 52),(R u52 Z2617 52)⟩,Z3644⟩,⟨⟨Z895,(R Z4898 u76 76),Z895,Z895⟩,⟨(R u102 Z1739 102),Z5804,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2848,Z7046,Z2848,Z2848⟩,(R Z3899 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3974 u14 14) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z903 84),(R Z4931 u14 14),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1754,(R (R Z5819 u45 45) u48 48),Z1754,Z1754⟩,⟨(R u127 Z2853 127),Z7059,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R Z268 u14 14),Z4266,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1114,(R (R Z5228 u48 48) u93 93),Z1114,Z1114⟩,⟨Z1914,Z6186,Z1914,Z1914⟩,⟨Z3071,Z7309,Z3071,Z3071⟩⟩,⟨⟨(R u42 Z456 42),Z4458,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u121 Z1277 121),Z5410,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u42 Z2244 42),(R Z6736 u68 68),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3437,Z7698,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z707 7),Z4711,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1545 126),Z5595,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2629,(R Z6849 u68 68),Z2629,Z2629⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4024 u48 48) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z947 84),(R Z4963 u14 14),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1799,(R Z5845 u48 48),Z1799,Z1799⟩,⟨(R u52 Z2885 52),(R Z7104 u111 111),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u7 Z316 7),Z4303,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R Z5294 u48 48),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),Z6358,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z3255 127),(R (R Z7450 u28 28) u111 111),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z519,Z4508,Z519,Z519⟩,⟨Z1341,Z5476,Z1341,Z1341⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6757 u68 68),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3503,(R Z7808 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R Z754 u111 111),(R Z4781 u76 76),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1614,Z5640,Z1614,Z1614⟩,⟨(R u52 Z2668 52),Z6888,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4058 u14 14),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),(R Z4996 u14 14),(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨(R u52 Z1824 52),(R Z5962 u68 68),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7154,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),Z4358,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1197,(R Z5335 u93 93),Z1197,Z1197⟩,⟨(R u121 Z2121 121),(R Z6494 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3318,(R Z7568 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z557,(R Z4628 u45 45),Z557,Z557⟩,⟨Z1381,Z5500,Z1381,Z1381⟩,⟨Z2507,(R Z6789 u68 68),Z2507,Z2507⟩,Z3555⟩,⟨⟨(R Z807 u76 76),(R (R Z4831 u48 48) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1649,(R Z5683 u45 45),Z1649,Z1649⟩,⟨(R (R Z2743 u54 54) u61 61),Z6920,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3803⟩⟩,⟨⟨⟨Z156,Z4192,Z156,Z156⟩,⟨(R Z1075 u93 93),(R (R Z5037 u14 14) u48 48),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6054,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u57 Z3020 57),Z7223,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4403 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1224,(R (R Z5390 u45 45) u48 48),Z1224,Z1224⟩,⟨Z2212,(R Z6610 u104 104),Z2212,Z2212⟩,⟨Z3373,(R (R Z7624 u104 104) u111 111),Z3373,Z3373⟩⟩,⟨⟨(R Z649 u93 93),Z4674,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u84 Z1431 84),(R (R Z5567 u48 48) u93 93),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2560,(R (R Z6819 u28 28) u68 68),Z2560,Z2560⟩,Z3608⟩,⟨⟨(R u65 Z854 65),(R (R Z4880 u45 45) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),Z5703,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2807 126),(R Z6982 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3983 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z907,(R (R Z4944 u14 14) u45 45),Z907,Z907⟩,⟨Z1773,(R Z5825 u45 45),Z1773,Z1773⟩,⟨(R u127 Z2859 127),Z7069,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z287,(R Z4283 u45 45),Z287,Z287⟩,⟨Z1123,Z5249,Z1123,Z1123⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z6206,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R Z3118 u116 116),Z7332,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z483,Z4478,Z483,Z483⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5423 u45 45) u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2252,(R Z6740 u68 68),Z2252,Z2252⟩,⟨Z3445,(R Z7737 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z716 7),Z4721,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1554,Z5622,Z1554,Z1554⟩,⟨Z2655,(R (R Z6858 u68 68) u104 104),Z2655,Z2655⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4030 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z958,(R (R (R Z4972 u14 14) u48 48) u93 93),Z958,Z958⟩,⟨Z1808,Z5853,Z1808,Z1808⟩,⟨Z2913,(R Z7118 u28 28),Z2913,Z2913⟩⟩,⟨⟨(R u71 Z320 71),Z4308,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),Z5299,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),(R Z6382 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R Z7491 u28 28),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨Z538,Z4602,Z538,Z538⟩,⟨(R Z1363 u28 28),(R Z5482 u45 45),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R Z6761 u68 68) u111 111),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,Z3519⟩,⟨⟨(R Z779 u14 14),(R Z4795 u76 76),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5647,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2674 52),Z6892,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4067 u14 14) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,(R Z5000 u14 14),Z1032,Z1032⟩,⟨(R u52 Z1828 52),(R Z5982 u68 68),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u121 Z2953 121),(R Z7192 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4363,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1208 u20 20),Z5346,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u121 Z2128 121),(R Z6514 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3328,(R Z7588 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z570 u28 28),(R Z4640 u45 45),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1388,(R Z5523 u93 93),Z1388,Z1388⟩,⟨(R u57 Z2521 57),(R Z6797 u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3568⟩,⟨⟨(R u1 Z814 1),(R (R Z4842 u48 48) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1653,(R Z5688 u48 48),Z1653,Z1653⟩,⟨Z2757,Z6955,Z2757,Z2757⟩,Z3818⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4200 u93 93),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1082,(R Z5042 u14 14),Z1082,Z1082⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z6082 u104 104),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u57 Z3033 57),(R Z7248 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4412 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1228,(R Z5395 u45 45),Z1228,Z1228⟩,⟨Z2223,(R Z6686 u104 104),Z2223,Z2223⟩,⟨Z3384,Z7639,Z3384,Z3384⟩⟩,⟨⟨Z681,Z4683,Z681,Z681⟩,⟨(R Z1443 u76 76),(R Z5572 u93 93),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R Z2607 u116 116),(R (R Z6824 u68 68) u104 104),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3614⟩,⟨⟨Z873,(R (R Z4885 u48 48) u76 76),Z873,Z873⟩,⟨(R u65 Z1701 65),(R Z5791 u45 45),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7017 u104 104),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3994 u76 76) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R Z4948 u14 14),Z917,Z917⟩,⟨Z1788,(R Z5833 u45 45),Z1788,Z1788⟩,⟨Z2864,Z7078,Z2864,Z2864⟩⟩,⟨⟨(R u102 Z292 102),Z4290,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1127,Z5253,Z1127,Z1127⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z6298,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u126 Z3200 126),Z7398,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z4486 u48 48),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1325,Z5440,Z1325,Z1325⟩,⟨Z2262,(R (R Z6745 u68 68) u111 111),Z2262,Z2262⟩,⟨Z3469,(R (R Z7745 u28 28) u111 111),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4743 u14 14) u45 45) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1579 u63 63),(R Z5629 u45 45),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2659,(R Z6865 u68 68),Z2659,Z2659⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4038 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z998 84),(R (R Z4984 u14 14) u48 48),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1816,Z5858,Z1816,Z1816⟩,⟨(R Z2928 u104 104),(R Z7130 u28 28),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u71 Z325 71),Z4324,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),Z5305,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z6410 u28 28),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7505,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R Z544 u76 76),Z4612,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1368,(R Z5488 u48 48),Z1368,Z1368⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z6768 u68 68),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,Z3530⟩,⟨⟨Z788,(R (R Z4806 u48 48) u76 76),Z788,Z788⟩,⟨Z1637,Z5674,Z1637,Z1637⟩,⟨(R u52 Z2683 52),(R Z6896 u104 104),(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3778⟩⟩,⟨⟨⟨Z88,(R (R Z4091 u14 14) u45 45),Z88,Z88⟩,⟨Z1046,(R Z5026 u14 14),Z1046,Z1046⟩,⟨(R u52 Z1832 52),(R Z5998 u68 68),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u121 Z2961 121),Z7202,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4376 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1213 84),(R Z5355 u45 45),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u46 (R u42 Z2149 42) 46),(R Z6542 u28 28),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨Z3341,(R (R Z7592 u28 28) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R Z620 u14 14),(R Z4650 u48 48),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1392,(R Z5527 u93 93),Z1392,Z1392⟩,⟨(R u121 Z2541 121),(R (R Z6808 u28 28) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3574⟩,⟨⟨(R u1 Z827 1),(R Z4847 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1657,Z5693,Z1657,Z1657⟩,⟨(R Z2766 u125 125),Z6964,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4228 u48 48),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5049 u14 14),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1897 u45 45),Z6126,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u121 Z3047 121),(R Z7253 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4422,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R Z5400 u48 48),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2235,(R Z6719 u68 68),Z2235,Z2235⟩,⟨Z3390,Z7654,Z3390,Z3390⟩⟩,⟨⟨Z692,Z4688,Z692,Z692⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5579 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2612 u116 116),(R Z6832 u68 68),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3620⟩,⟨⟨(R u84 Z891 84),(R Z4891 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1712,(R Z5799 u48 48),Z1712,Z1712⟩,⟨Z2826,Z7042,Z2826,Z2826⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4002 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),(R (R Z4958 u14 14) u45 45),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1793,(R Z5840 u48 48),Z1793,Z1793⟩,⟨(R u127 Z2869 127),(R Z7085 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z305 7),Z4298,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R Z5289 u45 45),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),Z6314,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3206 126),(R Z7444 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z500,Z4496,Z500,Z500⟩,⟨Z1337,Z5448,Z1337,Z1337⟩,⟨Z2285,(R Z6752 u68 68),Z2285,Z2285⟩,⟨Z3491,(R Z7753 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4748 u14 14) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 Z1597 127),(R Z5634 u48 48),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2663 u116 116),Z6884,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4043 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4989 u14 14),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1820,Z5866,Z1820,Z1820⟩,⟨(R u57 Z2941 57),(R (R Z7134 u28 28) u111 111),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4347,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),Z5322,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2056 u38 38) u48 48),Z6450,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R u126 Z3303 126),Z7513,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z550,(R (R Z4622 u45 45) u48 48),Z550,Z550⟩,⟨Z1373,(R Z5492 u48 48),Z1373,Z1373⟩,⟨Z2499,(R Z6780 u68 68),Z2499,Z2499⟩,Z3546⟩,⟨⟨Z800,(R (R (R Z4819 u48 48) u76 76) u93 93),Z800,Z800⟩,⟨Z1642,Z5678,Z1642,Z1642⟩,⟨Z2719,Z6905,Z2719,Z2719⟩,Z3795⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4114 u14 14),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1070 u93 93),(R (R Z5031 u14 14) u45 45),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1836,(R Z6014 u68 68),Z1836,Z1836⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7217 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4396 u48 48) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1220 84),Z5359,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2196,(R (R Z6558 u28 28) u111 111),Z2196,Z2196⟩,⟨Z3355,Z7598,Z3355,Z3355⟩⟩,⟨⟨Z629,(R Z4660 u48 48),Z629,Z629⟩,⟨Z1424,(R (R Z5560 u45 45) u93 93),Z1424,Z1424⟩,⟨(R u121 Z2548 121),(R Z6812 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3591⟩,⟨⟨(R u65 Z847 65),(R Z4873 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),Z5698,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2771 u125 125),Z6975,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4248,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1106,Z5196,Z1106,Z1106⟩,⟨(R u102 Z1903 102),Z6170,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7273 u104 104),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z436,Z4447,Z436,Z436⟩,⟨(R u121 Z1265 121),Z5405,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2239,(R (R Z6726 u68 68) u104 104),Z2239,Z2239⟩,⟨Z3427,Z7677,Z3427,Z3427⟩⟩,⟨⟨(R Z702 u110 110),Z4700,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1539 126),(R Z5591 u48 48),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u52 Z2619 52),(R (R Z6841 u28 28) u68 68),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3645⟩,⟨⟨Z897,(R Z4899 u76 76),Z897,Z897⟩,⟨Z1741,Z5808,Z1741,Z1741⟩,⟨(R Z2849 u63 63),(R Z7048 u104 104),(R Z2849 u63 63),(R Z2849 u63 63)⟩,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3975 u14 14) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z904 84),(R Z4934 u14 14),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1757 102),(R (R Z5820 u45 45) u48 48),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2854,Z7061,Z2854,Z2854⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4267,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1118,Z5235,Z1118,Z1118⟩,⟨Z1923,Z6190,Z1923,Z1923⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7320,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u42 Z460 42),Z4460,(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R Z1282 u93 93),Z5412,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u42 Z2245 42),(R Z6737 u68 68),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3439,Z7699,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z710 7),Z4714,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1546 126),Z5596,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2632,(R Z6850 u68 68),Z2632,Z2632⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4026 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z948 84),(R Z4964 u14 14),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1802,(R Z5847 u48 48),Z1802,Z1802⟩,⟨Z2888,Z7107,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z317 7),Z4304,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R Z5295 u48 48),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),(R Z6362 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),Z7454,(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨Z531,(R Z4594 u48 48),Z531,Z531⟩,⟨Z1352,Z5478,Z1352,Z1352⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6758 u68 68),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3505,(R Z7823 u104 104),Z3505,Z3505⟩⟩,⟨⟨Z758,(R Z4782 u76 76),Z758,Z758⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5641,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2669 52),Z6889,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4059 u14 14),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,(R Z4997 u14 14),Z1023,Z1023⟩,⟨Z1825,(R Z5970 u68 68),Z1825,Z1825⟩,⟨(R u121 Z2949 121),(R Z7163 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z334,Z4359,Z334,Z334⟩,⟨(R Z1203 u20 20),Z5340,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2123 121),Z6498,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3319,Z7569,Z3319,Z3319⟩⟩,⟨⟨Z561,(R Z4630 u45 45),Z561,Z561⟩,⟨Z1384,Z5501,Z1384,Z1384⟩,⟨(R u57 Z2509 57),(R Z6793 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3563⟩,⟨⟨(R Z809 u76 76),(R Z4836 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1650,(R Z5684 u45 45),Z1650,Z1650⟩,⟨(R (R Z2744 u54 54) u61 61),Z6921,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3805⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4194,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1076,(R (R Z5038 u14 14) u48 48),Z1076,Z1076⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z6058,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u57 Z3021 57),Z7227,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4404 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1225 84),(R Z5391 u45 45),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2213,(R Z6634 u104 104),Z2213,Z2213⟩,⟨Z3376,Z7634,Z3376,Z3376⟩⟩,⟨⟨(R Z651 u93 93),Z4675,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1433,(R (R Z5568 u48 48) u93 93),Z1433,Z1433⟩,⟨(R u52 Z2576 52),(R Z6820 u68 68),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3609⟩,⟨⟨(R u65 Z856 65),(R (R Z4881 u45 45) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),Z5705,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2809 126),Z6983,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3984 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z908,(R (R Z4945 u14 14) u48 48),Z908,Z908⟩,⟨Z1779,(R Z5826 u45 45),Z1779,Z1779⟩,⟨(R u127 Z2860 127),Z7070,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4286 u48 48),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1124,(R Z5250 u45 45),Z1124,Z1124⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z6210,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R Z3119 u116 116),Z7334,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z487 u76 76),Z4480,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5424 u48 48) u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u42 Z2256 42),(R Z6741 u68 68),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3446,(R Z7741 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z719 7),Z4722,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1556,(R (R Z5625 u45 45) u48 48),Z1556,Z1556⟩,⟨Z2656,(R Z6859 u68 68),Z2656,Z2656⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4032 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z961,(R (R Z4976 u14 14) u93 93),Z961,Z961⟩,⟨Z1813,Z5854,Z1813,Z1813⟩,⟨(R (R Z2925 u104 104) u116 116),Z7124,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4316 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),Z5300,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),Z6386,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7492,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨(R Z540 u76 76),Z4603,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1364 u28 28),(R Z5483 u45 45),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R Z6763 u68 68),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,Z3521⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z4796 u76 76),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1633,Z5650,Z1633,Z1633⟩,⟨(R u52 Z2677 52),Z6893,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4068 u14 14) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1038,(R (R Z5021 u14 14) u45 45),Z1038,Z1038⟩,⟨Z1829,(R Z5986 u68 68),Z1829,Z1829⟩,⟨(R u121 Z2955 121),Z7195,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4364,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1209 84),Z5347,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2131 u106 106),Z6518,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3333,(R Z7589 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z571 u28 28),(R Z4642 u45 45),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1389,(R (R Z5524 u45 45) u93 93),Z1389,Z1389⟩,⟨(R u57 Z2522 57),(R Z6799 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3569⟩,⟨⟨(R u1 Z817 1),(R Z4843 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1654,(R Z5689 u48 48),Z1654,Z1654⟩,⟨Z2758,Z6959,Z2758,Z2758⟩,Z3822⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4204,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1088,(R Z5044 u14 14),Z1088,Z1088⟩,⟨Z1871,Z6102,Z1871,Z1871⟩,⟨(R u57 Z3034 57),(R Z7249 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4414 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1232,(R Z5397 u48 48),Z1232,Z1232⟩,⟨Z2224,(R Z6713 u68 68),Z2224,Z2224⟩,⟨Z3385,Z7642,Z3385,Z3385⟩⟩,⟨⟨Z683,Z4684,Z683,Z683⟩,⟨Z1458,(R Z5574 u93 93),Z1458,Z1458⟩,⟨(R Z2608 u116 116),(R (R Z6826 u68 68) u111 111),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3615⟩,⟨⟨Z882,(R (R Z4886 u48 48) u76 76),Z882,Z882⟩,⟨(R u65 Z1703 65),(R Z5793 u45 45),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2816 126),Z7038,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3995 u76 76) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z932,(R Z4949 u14 14),Z932,Z932⟩,⟨Z1790,(R Z5835 u45 45),Z1790,Z1790⟩,⟨(R u127 Z2865 127),(R Z7079 u111 111),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u102 Z293 102),Z4291,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1128,Z5255,Z1128,Z1128⟩,⟨Z1977,Z6302,Z1977,Z1977⟩,⟨(R u126 Z3201 126),(R Z7413 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),Z4490,(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨Z1326,Z5445,Z1326,Z1326⟩,⟨Z2273,(R Z6748 u68 68),Z2273,Z2273⟩,⟨Z3471,(R (R Z7749 u28 28) u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4744 u14 14) u48 48) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1586 127),(R Z5630 u45 45),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2660 u116 116),(R (R Z6866 u68 68) u111 111),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3707⟩⟩,⟨⟨⟨Z35,(R Z4039 u76 76),Z35,Z35⟩,⟨(R u84 Z1001 84),(R Z4985 u14 14),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1817,Z5860,Z1817,Z1817⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7131 u28 28),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4334,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),Z5310,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2053 u38 38),Z6422,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7506,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z545,Z4614,Z545,Z545⟩,⟨Z1369,(R Z5489 u48 48),Z1369,Z1369⟩,⟨(R (R (R Z2425 u45 45) u48 48) u63 63),(R Z6770 u68 68),(R (R (R Z2425 u45 45) u48 48) u63 63),(R (R (R Z2425 u45 45) u48 48) u63 63)⟩,Z3531⟩,⟨⟨Z794,(R Z4808 u76 76),Z794,Z794⟩,⟨Z1638,Z5675,Z1638,Z1638⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6897,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4092 u14 14) u45 45),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,(R Z5027 u14 14),Z1049,Z1049⟩,⟨Z1833,(R Z6002 u68 68),Z1833,Z1833⟩,⟨(R u121 Z2962 121),Z7203,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4386 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1215 84),(R Z5356 u48 48),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z6546 u28 28),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z3351,(R Z7593 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z4654 u48 48),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1393,(R Z5529 u93 93),Z1393,Z1393⟩,⟨(R u121 Z2542 121),(R Z6809 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3575⟩,⟨⟨(R u65 Z840 65),(R (R Z4869 u48 48) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1658,Z5694,Z1658,Z1658⟩,⟨(R Z2767 u125 125),(R Z6968 u111 111),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4236,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5051 u14 14),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u102 Z1899 102),(R Z6130 u28 28),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z3048 121),(R (R Z7254 u28 28) u111 111),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4424,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R Z5401 u48 48),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2236 u111 111),(R Z6720 u68 68),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3413,Z7666,Z3413,Z3413⟩⟩,⟨⟨Z695,Z4695,Z695,Z695⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5584 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2613,(R Z6833 u68 68),Z2613,Z2613⟩,Z3633⟩,⟨⟨(R u84 Z892 84),(R Z4892 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u42 Z1726 42),(R Z5800 u48 48),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2828,(R Z7043 u28 28),Z2828,Z2828⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4014 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z942 u20 20),(R (R Z4959 u14 14) u48 48),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1794,(R Z5841 u48 48),Z1794,Z1794⟩,⟨Z2874,(R Z7097 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z306 7),Z4299,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R Z5290 u45 45),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),(R Z6330 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3208 126),(R Z7445 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z503,Z4502,Z503,Z503⟩,⟨Z1338,Z5449,Z1338,Z1338⟩,⟨(R Z2289 u106 106),(R Z6753 u68 68),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3498,(R Z7777 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4749 u14 14) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1598 127),(R Z5635 u48 48),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2664 u116 116),Z6885,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4044 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),(R Z4993 u14 14),(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨(R u52 Z1821 52),Z5869,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u57 Z2945 57),(R Z7136 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4348,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),Z5323,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,Z6466,Z2083,Z2083⟩,⟨(R u126 Z3304 126),Z7518,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z551,(R (R Z4624 u45 45) u48 48),Z551,Z551⟩,⟨Z1375,Z5494,Z1375,Z1375⟩,⟨(R (R (R Z2501 u104 104) u110 110) u111 111),(R (R Z6783 u28 28) u68 68),(R (R (R Z2501 u104 104) u110 110) u111 111),(R (R (R Z2501 u104 104) u110 110) u111 111)⟩,Z3547⟩,⟨⟨Z804,(R (R Z4823 u76 76) u93 93),Z804,Z804⟩,⟨Z1643,(R (R Z5680 u45 45) u48 48),Z1643,Z1643⟩,⟨Z2735,(R Z6907 u28 28),Z2735,Z2735⟩,Z3799⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4115 u14 14),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1072,(R (R Z5033 u14 14) u45 45),Z1072,Z1072⟩,⟨(R u52 Z1837 52),(R Z6026 u68 68),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7218,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4398 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1221 84),Z5360,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2200,(R Z6566 u28 28),Z2200,Z2200⟩,⟨Z3357,Z7599,Z3357,Z3357⟩⟩,⟨⟨Z632,(R Z4662 u48 48),Z632,Z632⟩,⟨(R u84 Z1425 84),(R (R Z5563 u45 45) u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2550 121),(R (R Z6813 u68 68) u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3593⟩,⟨⟨(R u65 Z849 65),(R Z4874 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),Z5699,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2800 126),Z6976,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3839⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4254,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1107,(R Z5201 u48 48),Z1107,Z1107⟩,⟨(R u102 Z1905 102),Z6174,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z3058 121),Z7274,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z440,Z4450,Z440,Z440⟩,⟨(R u121 Z1270 121),Z5406,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2240 u111 111),(R Z6731 u68 68),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3428,Z7684,Z3428,Z3428⟩⟩,⟨⟨(R Z703 u110 110),Z4702,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 Z1541 126),Z5592,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u52 Z2620 52),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3647⟩,⟨⟨Z899,(R Z4901 u76 76),Z899,Z899⟩,⟨(R u102 Z1744 102),Z5814,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2850 u63 63),Z7049,(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z3947 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3976 u14 14) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z905 84),(R Z4935 u14 14),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1762 u106 106),(R (R Z5821 u45 45) u48 48),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2855,Z7062,Z2855,Z2855⟩⟩,⟨⟨(R Z270 u38 38),Z4268,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1119,(R Z5240 u48 48),Z1119,Z1119⟩,⟨(R u102 Z1957 102),(R Z6194 u28 28),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3107,(R Z7322 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R Z461 u14 14),Z4462,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1288,Z5413,Z1288,Z1288⟩,⟨(R u42 Z2246 42),(R (R Z6738 u28 28) u68 68),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3441,(R Z7713 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z713 7),Z4715,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1547 u93 93),(R Z5617 u45 45),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2651,(R (R Z6851 u68 68) u104 104),Z2651,Z2651⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4027 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z950 84),(R (R Z4967 u14 14) u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1803,(R Z5848 u48 48),Z1803,Z1803⟩,⟨(R u52 Z2897 52),(R Z7108 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u71 Z318 71),Z4306,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),(R Z5296 u48 48),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),Z6366,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7469 u104 104),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z532,Z4598,Z532,Z532⟩,⟨Z1358,Z5479,Z1358,Z1358⟩,⟨Z2339,(R (R Z6759 u68 68) u104 104),Z2339,Z2339⟩,⟨Z3506,(R (R Z7824 u104 104) u111 111),Z3506,Z3506⟩⟩,⟨⟨Z764,(R Z4787 u76 76),Z764,Z764⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5644,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2671 52),Z6890,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4060 u14 14),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1025,(R Z4998 u14 14),Z1025,Z1025⟩,⟨(R u52 Z1826 52),(R Z5974 u68 68),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u121 Z2951 121),Z7176,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4360,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1205 u20 20),(R Z5344 u45 45),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2125 121),Z6502,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3322,Z7577,Z3322,Z3322⟩⟩,⟨⟨Z564,(R Z4631 u45 45),Z564,Z564⟩,⟨Z1385,(R (R Z5514 u48 48) u93 93),Z1385,Z1385⟩,⟨(R u57 Z2512 57),(R Z6794 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3564⟩,⟨⟨(R Z810 u76 76),(R Z4840 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1651,(R Z5685 u45 45),Z1651,Z1651⟩,⟨Z2748,Z6947,Z2748,Z2748⟩,Z3806⟩⟩,⟨⟨⟨Z163,Z4196,Z163,Z163⟩,⟨Z1077,(R (R Z5039 u14 14) u48 48),Z1077,Z1077⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z6062 u28 28),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u57 Z3022 57),Z7239,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4410 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1226 84),(R Z5392 u45 45),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2217,Z6638,Z2217,Z2217⟩,⟨Z3378,Z7636,Z3378,Z3378⟩⟩,⟨⟨Z679,Z4676,Z679,Z679⟩,⟨(R u84 Z1435 84),(R (R Z5569 u48 48) u93 93),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6822 u68 68),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3611⟩,⟨⟨Z859,(R (R Z4883 u48 48) u76 76),Z859,Z859⟩,⟨(R u65 Z1698 65),(R (R Z5789 u45 45) u48 48),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6988,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3986 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z910,(R Z4946 u14 14),Z910,Z910⟩,⟨Z1782,(R Z5829 u45 45),Z1782,Z1782⟩,⟨(R u127 Z2862 127),(R Z7072 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4287 u48 48),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1125,(R Z5251 u48 48),Z1125,Z1125⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R Z6254 u28 28),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨Z3120,Z7344,Z3120,Z3120⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4482 u45 45),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5435 u45 45),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u42 Z2257 42),(R (R Z6743 u68 68) u104 104),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3447,(R (R Z7743 u28 28) u104 104),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z720 7),Z4724,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1564,(R Z5626 u45 45),Z1564,Z1564⟩,⟨Z2657,(R Z6863 u68 68),Z2657,Z2657⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4034 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,(R (R Z4977 u14 14) u93 93),Z969,Z969⟩,⟨Z1814,Z5855,Z1814,Z1814⟩,⟨(R Z2926 u116 116),(R Z7128 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4319,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),Z5301,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),Z6398,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7501,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R Z541 u76 76),Z4604,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1365 u28 28),(R Z5485 u45 45),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6766 u68 68),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3524⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R Z4801 u76 76),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1634,(R Z5672 u45 45),Z1634,Z1634⟩,⟨(R u52 Z2678 52),Z6894,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4074 u14 14),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1041,(R (R Z5022 u14 14) u48 48),Z1041,Z1041⟩,⟨(R u52 Z1830 52),(R (R Z5990 u28 28) u68 68),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u121 Z2956 121),Z7198,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4371 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1210,Z5348,Z1210,Z1210⟩,⟨(R u46 (R u42 Z2143 42) 46),(R Z6522 u111 111),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨Z3337,(R Z7590 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z572 u28 28),(R Z4643 u45 45),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1390,(R (R Z5525 u48 48) u93 93),Z1390,Z1390⟩,⟨(R u121 Z2535 121),(R Z6806 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3570⟩,⟨⟨(R u1 Z823 1),(R Z4844 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1655,(R Z5690 u48 48),Z1655,Z1655⟩,⟨Z2761,(R Z6961 u28 28),Z2761,Z2761⟩,Z3823⟩⟩,⟨⟨⟨Z194,Z4206,Z194,Z194⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5045 u14 14),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1893 u38 38) u45 45),Z6110,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7250 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4415 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R Z5398 u48 48),Z1235,Z1235⟩,⟨Z2225,(R Z6717 u68 68),Z2225,Z2225⟩,⟨Z3386,(R Z7648 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z689,Z4686,Z689,Z689⟩,⟨Z1459,(R Z5575 u93 93),Z1459,Z1459⟩,⟨(R Z2610 u116 116),(R Z6828 u68 68),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3616⟩,⟨⟨(R Z887 u20 20),(R (R Z4887 u48 48) u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1704 65),(R Z5794 u45 45),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7040,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3996 u76 76) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z935,(R Z4950 u14 14),Z935,Z935⟩,⟨Z1791,(R Z5838 u48 48),Z1791,Z1791⟩,⟨(R u127 Z2866 127),Z7083,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z294,Z4292,Z294,Z294⟩,⟨Z1129,Z5256,Z1129,Z1129⟩,⟨(R u7 Z1981 7),Z6306,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3203 126),Z7416,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z497,Z4492,Z497,Z497⟩,⟨Z1328,(R Z5446 u45 45),Z1328,Z1328⟩,⟨Z2274,(R Z6749 u68 68),Z2274,Z2274⟩,⟨Z3472,(R Z7750 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4745 u14 14) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 Z1588 127),(R Z5632 u48 48),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2661 u116 116),(R Z6868 u68 68),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4040 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1007 84),(R Z4986 u14 14),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1818,Z5863,Z1818,Z1818⟩,⟨(R (R Z2930 u104 104) u116 116),(R (R Z7132 u28 28) u104 104),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4342 u48 48),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),Z5315,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z6430 u104 104),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u126 Z3301 126),Z7508,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z547,Z4615,Z547,Z547⟩,⟨Z1370,(R Z5490 u48 48),Z1370,Z1370⟩,⟨(R (R Z2426 u48 48) u63 63),(R Z6772 u68 68),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3534⟩,⟨⟨Z798,(R Z4810 u76 76),Z798,Z798⟩,⟨Z1640,Z5676,Z1640,Z1640⟩,⟨(R u52 (R Z2690 u20 20) 52),(R Z6898 u111 111),(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4102 u14 14),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1053,(R (R (R Z5029 u14 14) u45 45) u48 48),Z1053,Z1053⟩,⟨(R u52 Z1834 52),(R Z6006 u68 68),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u121 Z2963 121),Z7208,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4391 u45 45) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1217,Z5357,Z1217,Z1217⟩,⟨(R (R u42 Z2160 42) u58 58),(R (R Z6550 u28 28) u104 104),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨Z3352,(R (R Z7594 u28 28) u111 111),Z3352,Z3352⟩⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R Z4655 u48 48),(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨Z1421,(R Z5530 u93 93),Z1421,Z1421⟩,⟨(R u121 Z2544 121),(R Z6810 u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3579⟩,⟨⟨(R u65 Z843 65),(R Z4870 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,Z5695,Z1659,Z1659⟩,⟨(R Z2769 u125 125),Z6971,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4243,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R Z5052 u14 14),Z1103,Z1103⟩,⟨(R u102 Z1900 102),(R Z6150 u104 104),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7258,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4442 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1250 57),Z5403,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2237 u111 111),(R Z6722 u68 68),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3422,(R Z7668 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R Z700 u110 110),Z4696,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5589,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u52 Z2616 52),(R (R Z6834 u68 68) u104 104),(R u52 Z2616 52),(R u52 Z2616 52)⟩,Z3642⟩,⟨⟨(R u84 Z894 84),(R Z4895 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1735 u38 38),Z5802,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2832,Z7044,Z2832,Z2832⟩,(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4018 u45 45) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,(R Z4960 u14 14),Z943,Z943⟩,⟨Z1796,(R Z5843 u48 48),Z1796,Z1796⟩,⟨Z2878,Z7100,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z308 7),Z4300,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),(R Z5292 u48 48),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),Z6350,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7446 u28 28),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z514,Z4504,Z514,Z514⟩,⟨Z1339,Z5451,Z1339,Z1339⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z6754 u28 28) u68 68),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3500,(R Z7798 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z745 71),(R Z4772 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1600 u93 93),(R Z5636 u48 48),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2665,Z6886,Z2665,Z2665⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4055 u14 14),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R Z4994 u14 14) u45 45),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1822,(R Z5954 u68 68),Z1822,Z1822⟩,⟨(R u57 Z2946 57),Z7141,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4350,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),(R Z5328 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6474 u104 104),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u126 Z3305 126),(R Z7547 u104 104),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z553,(R Z4626 u45 45),Z553,Z553⟩,⟨Z1376,Z5496,Z1376,Z1376⟩,⟨(R (R (R Z2504 u104 104) u110 110) u111 111),(R Z6786 u68 68),(R (R (R Z2504 u104 104) u110 110) u111 111),(R (R (R Z2504 u104 104) u110 110) u111 111)⟩,Z3550⟩,⟨⟨(R Z805 u76 76),(R (R Z4824 u76 76) u93 93),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1644,(R Z5681 u45 45),Z1644,Z1644⟩,⟨(R (R Z2740 u54 54) u61 61),Z6913,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3800⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4116 u14 14),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1073 u93 93),(R (R Z5034 u14 14) u45 45),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u52 Z1838 52),Z6030,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7220,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R Z4399 u93 93),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1222,Z5386,Z1222,Z1222⟩,⟨Z2204,(R Z6582 u104 104),Z2204,Z2204⟩,⟨Z3359,(R Z7613 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z638,(R Z4666 u48 48),Z638,Z638⟩,⟨Z1427,(R (R Z5564 u45 45) u93 93),Z1427,Z1427⟩,⟨(R u121 Z2551 121),(R (R Z6815 u68 68) u111 111),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3594⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4876 u45 45) u48 48) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),Z5700,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2803 126),Z6978,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3841⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4255,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,Z5203,Z1108,Z1108⟩,⟨Z1908,Z6178,Z1908,Z1908⟩,⟨(R u121 Z3059 121),(R Z7275 u111 111),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u42 Z444 42),Z4451,(R u42 Z444 42),(R u42 Z444 42)⟩,⟨(R u121 Z1271 121),Z5408,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2241 u111 111),(R Z6732 u68 68),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3430,(R Z7690 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z704 u110 110),Z4703,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u126 Z1542 126),Z5593,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u52 Z2621 52),(R (R Z6844 u28 28) u68 68),(R u52 Z2621 52),(R u52 Z2621 52)⟩,Z3649⟩,⟨⟨(R u84 Z901 84),(R (R Z4929 u14 14) u45 45),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1750 102),(R (R Z5817 u45 45) u48 48),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2851 u63 63),Z7053,(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z3955⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30262 ok30262)
