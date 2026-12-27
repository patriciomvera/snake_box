import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s36983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457383) (lf 57349) (lf 57349)) (node (lf 15100813457) (lf 8043600170231632674868) (lf 15100813457) (lf 15100813457)) (node (lf 8412670172895966150788) (lf 1117015861346893920) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712016101) (lf 1044917583902081046) (lf 16712016101) (lf 16712016101))) (node (node (lf 614411) (lf 981884783385329718) (lf 614411) (lf 614411)) (node (lf 11879637129) (lf 123157516910646) (lf 11879637129) (lf 11879637129)) (node (lf 1843345) (lf 1103486372377247766) (lf 1843345) (lf 1843345)) (node (lf 2007219) (lf 1044957166320730182) (lf 2007219) (lf 2007219))) (node (node (lf 46730922074131) (lf 94568200896536) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819243183) (lf 125358956118106) (lf 12819243183) (lf 12819243183)) (node (lf 66526426865689) (lf 16443179078) (lf 66526426865689) (lf 66526426865689)) (lf 3318163)) (node (node (lf 720660063086346376) (lf 1035911485635477528) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9076653869361651925142) (lf 8486511196778003169364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1859683) (lf 666609715362562060) (lf 1859683) (lf 1859683)) (lf 3309873))) (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 8855355988668131672116) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 1117024657037197418) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175177933) (lf 999889283538681892) (lf 16175177933) (lf 16175177933))) (node (node (lf 385035) (lf 15435874315) (lf 385035) (lf 385035)) (node (lf 1044931881714614408) (lf 954863185017077814) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14430134419) (lf 1103486373048336416) (lf 14430134419) (lf 14430134419)) (lf 8121147447)) (node (node (lf 12147925125) (lf 9150395792063801491480) (lf 12147925125) (lf 12147925125)) (node (lf 16174686383) (lf 15301853284) (lf 16174686383) (lf 16174686383)) (node (lf 999920078253867162) (lf 1103509465208782916) (lf 999920078253867162) (lf 999920078253867162)) (lf 3293453)) (node (node (lf 14698111123) (lf 112161729380396) (lf 14698111123) (lf 14698111123)) (node (lf 12819259547) (lf 116556689129556) (lf 12819259547) (lf 12819259547)) (node (lf 1603338648727339076) (lf 828753600296828940) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3227973))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (node (lf 11611185285) (lf 963869284760207412) (lf 11611185285) (lf 11611185285)) (node (lf 112713566560397) (lf 1103503963624030216) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957436235982) (lf 999890383050162214) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 927837191354318982) (lf 1117004866834595916) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 26941055131685) (lf 100064014712886) (lf 26941055131685) (lf 26941055131685)) (node (lf 1098999269653364884) (lf 1103503965503078436) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 206716307161176)) (node (node (lf 118209782161559) (lf 8265060162915189489688) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282388627) (lf 8265105227498765598796) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701915) (lf 1103512766159634536) (lf 69825498701915) (lf 69825498701915)) (lf 3293463)) (node (node (lf 2214846491) (lf 954857686116761644) (lf 2214846491) (lf 2214846491)) (node (lf 105015575691422) (lf 8486529212276024311894) (lf 105015575691422) (lf 105015575691422)) (node (lf 61029808136231) (lf 828753600833699860) (lf 61029808136231) (lf 61029808136231)) (lf 3391829))) (node (node (node (lf 1122439) (lf 94565113888779) (lf 1122439) (lf 1122439)) (node (lf 10847144912193109417990) (lf 9150611980239078457396) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14966972619) (lf 1103464382010146836) (lf 14966972619) (lf 14966972619)) (node (lf 16175194289) (lf 127555697705048) (lf 16175194289) (lf 16175194289))) (node (node (lf 1450129) (lf 1035947770123173978) (lf 1450129) (lf 1450129)) (node (lf 1062946280693907596) (lf 123159530176596) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 103367511432038389123694614) (lf 134701583482922) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 140753864851676)) (node (node (lf 48930482233365) (lf 9150548914451132366872) (lf 48930482233365) (lf 48930482233365)) (node (lf 34638307680295) (lf 1117004866230616140) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008928926708908190) (lf 8560009900915381501960) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3227941)) (node (node (lf 14966579355) (lf 9150593961442522431532) (lf 14966579355) (lf 14966579355)) (node (lf 13758931139) (lf 8486529214475047567450) (lf 13758931139) (lf 13758931139)) (node (lf 66528037642341) (lf 828753600967917590) (lf 66528037642341) (lf 66528037642341)) (lf 3473755)))) (node (node (node (node (lf 548869) (lf 3391851) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 116560312827956) (lf 2885984291) (lf 2885984291)) (node (lf 12027736550504384708614) (lf 1080989262411546724) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712081641) (lf 828753601236353050) (lf 16712081641) (lf 16712081641))) (node (node (lf 81000834017446539126980612) (lf 14227767307) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416589989) (lf 131953610063926) (lf 12416589989) (lf 12416589989)) (node (lf 1728595) (lf 134700241453078) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 8781650089261079969866) (lf 1859795) (lf 1859795))) (node (node (lf 10182981044251920580612) (lf 8264916047727113371672) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16040452267) (lf 136354072559706) (lf 16040452267) (lf 16040452267)) (node (lf 12691900403601495457816) (lf 134705745166440) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3482023)) (node (node (lf 828750302635262088) (lf 1116976278928293912) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12416639157) (lf 1008922873220038740) (lf 12416639157) (lf 12416639157)) (node (lf 7181459523) (lf 8559955859918876213260) (lf 7181459523) (lf 7181459523)) (lf 3506485))) (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 8338730055520019054755) (lf 8043735278220454035508) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119860593524939) (lf 1103463281693196296) (lf 119860593524939) (lf 119860593524939)) (node (lf 15906480301) (lf 828759099599880230) (lf 15906480301) (lf 15906480301))) (node (node (lf 647215) (lf 16107044875) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 8855401025763917086774) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 134700912541728) (lf 1744981) (lf 1744981)) (lf 7986798679)) (node (node (lf 7822230218758660702340) (lf 112160387203096) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16174686353) (lf 15436071014) (lf 16174686353) (lf 16174686353)) (node (lf 15101305051) (lf 134705073340486) (lf 15101305051) (lf 15101305051)) (lf 3244303)) (node (node (lf 14832328853) (lf 123156845821996) (lf 14832328853) (lf 14832328853)) (node (lf 12752142490) (lf 8265123247394833252438) (lf 12752142490) (lf 12752142490)) (node (lf 1603338648727093284) (lf 8191120057635816423436) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3227975))) (node (node (node (lf 10000375941) (lf 136348502523915) (lf 10000375941) (lf 10000375941)) (node (lf 15369281669) (lf 981883681927544884) (lf 15369281669) (lf 15369281669)) (node (lf 15906480269) (lf 1103469879031496716) (lf 15906480269) (lf 15906480269)) (node (lf 1080995317645164718) (lf 8560289140584953397286) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3288473613) (lf 1008922873824018516) (lf 3288473613) (lf 3288473613)) (node (lf 24741897609229) (lf 116561923440716) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761367) (lf 1103478676869480486) (lf 1761367) (lf 1761367)) (lf 141303956185273)) (node (node (lf 7895918115861830975622) (lf 7896161310237346398232) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3557187621) (lf 981896877409255500) (lf 3557187621) (lf 3557187621)) (node (lf 69825364418639) (lf 828743704423596040) (lf 69825364418639) (lf 69825364418639)) (lf 3522841)) (node (node (lf 2080595991) (lf 8265105209906579554348) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 1026938371241181270) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526567) (lf 999880487445512212) (lf 131407143526567) (lf 131407143526567)) (lf 3539285))) (node (node (node (lf 9739988966106397196292) (lf 918833289090400308) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503515811) (lf 9150620987438333214772) (lf 15503515811) (lf 15503515811)) (node (lf 15101190349) (lf 1103478675661520916) (lf 15101190349) (lf 15101190349)) (node (lf 141303419314353) (lf 104459510792254) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1812127763) (lf 119855828156506) (lf 1812127763) (lf 1812127763)) (node (lf 3288719403) (lf 131955623329876) (lf 3288719403) (lf 3288719403)) (node (lf 1108007568553951382) (lf 1103512761998884906) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1720444884563509310)) (node (node (lf 10330573011789929414664) (lf 981868290106933272) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437512784544503578662) (lf 8486466160781729382484) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690018337) (lf 999873890375745544) (lf 53332690018337) (lf 53332690018337)) (lf 3227943)) (node (node (lf 8191210140627843104918) (lf 8855473077860397006892) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907840311491) (lf 8855473103149164445786) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835916005) (lf 882806692101259286) (lf 136904835916005) (lf 136904835916005)) (lf 3318163)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 6644097059) (lf 125356405981236) (lf 6644097059) (lf 6644097059)) (node (lf 1613961) (lf 1080989263351119972) (lf 1613961) (lf 1613961)) (node (lf 61030076801067) (lf 828753601639006240) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 13758472325) (lf 14630469643) (lf 13758472325) (lf 13758472325)) (node (lf 15637880997) (lf 9150503894947532996662) (lf 15637880997) (lf 15637880997)) (node (lf 5839151171) (lf 134702523695130) (lf 5839151171) (lf 5839151171)) (node (lf 2040053) (lf 8781695136252470034526) (lf 2040053) (lf 2040053))) (node (node (lf 117108257235091) (lf 98966247473176) (lf 117108257235091) (lf 117108257235091)) (node (lf 8781505959783715651750) (lf 15033253984) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232909840411) (lf 1103492972131467326) (lf 52232909840411) (lf 52232909840411)) (lf 3211529)) (node (node (lf 10404368998033136959498) (lf 8043591158634331406380) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 16711622839) (lf 9150611997831264501844) (lf 16711622839) (lf 16711622839)) (node (lf 15369789603) (lf 6272586616372495335436) (lf 15369789603) (lf 15369789603)) (lf 3178813))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 10773348923200854310916) (lf 954862084163272756) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 42336231399437) (lf 1103473177297993736) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574827) (lf 909828290939273254) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1433745) (lf 1106046) (lf 1433745) (lf 1433745)) (node (lf 10994736874783114616842) (lf 9150593966940080570422) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1531272257522516036) (lf 1103475378200330276) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 16712130775)) (node (node (lf 84022336846697872777953286) (lf 123155503644696) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691405347) (lf 136355548954736) (lf 3691405347) (lf 3691405347)) (node (lf 15101305045) (lf 1103503968053215306) (lf 15101305045) (lf 15101305045)) (lf 3178773)) (node (node (lf 14832377997) (lf 131952938975276) (lf 14832377997) (lf 14832377997)) (node (lf 21206827052) (lf 9150566962934502342742) (lf 21206827052) (lf 21206827052)) (node (lf 9003074083391570215076) (lf 8781559983183671934988) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162443))) (node (node (node (lf 13221666949) (lf 954846692946640920) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436549) (lf 8412724202890844700724) (lf 125906229436549) (lf 125906229436549)) (node (lf 6375989323) (lf 134702523580428) (lf 6375989323) (lf 6375989323)) (node (lf 202317723713640) (lf 104465953390654) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 9731940489) (lf 981902375571374166) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292621) (lf 125358016593996) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775720983) (lf 134701315047462) (lf 52232775720983) (lf 52232775720983)) (lf 1121531563521933496)) (node (node (lf 1253401) (lf 8855392002071987912728) (lf 1253401) (lf 1253401)) (node (lf 1387137825643986964) (lf 9150611993433217990732) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123710025195679) (lf 7010438362724686807048) (lf 123710025195679) (lf 123710025195679)) (lf 3277083)) (node (node (lf 6375596055) (lf 9150548925446248644652) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 1117010363385987158) (lf 14161633475) (lf 14161633475)) (node (lf 1071984270166999206) (lf 8781695095570539806740) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3490135))) (node (node (node (lf 1188963496839159814) (lf 98965107064884) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 127005875298467) (lf 98964503085108) (lf 127005875298467) (lf 127005875298467)) (node (lf 16175079631) (lf 134700107087892) (lf 16175079631) (lf 16175079631)) (node (lf 974931) (lf 999903577189843006) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 123154363039840) (lf 12013707411) (lf 12013707411)) (node (lf 3154468903) (lf 123159664394326) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348821) (lf 134701986136112) (lf 53332287348821) (lf 53332287348821)) (lf 17248952545)) (node (node (lf 88520954929289) (lf 9150593950447406153752) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015777091751) (lf 963886876946251860) (lf 105015777091751) (lf 105015777091751)) (node (lf 193520556769312) (lf 5903624713299868942348) (lf 193520556769312) (lf 193520556769312)) (lf 3162411)) (node (node (lf 10625756950164884619280) (lf 1116987273641803820) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13758931077) (lf 9150666044325327929434) (lf 13758931077) (lf 13758931077)) (node (lf 16175145191) (lf 855766397270605846) (lf 16175145191) (lf 16175145191)) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3441009) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 136351522422836) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 126452293779558) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545428901930) (lf 999887084515426336) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 139275) (lf 15301927012) (lf 139275) (lf 139275)) (node (lf 15637815433) (lf 8412670160794827784246) (lf 15637815433) (lf 15637815433)) (node (lf 14295916739) (lf 1103472079396962336) (lf 14295916739) (lf 14295916739)) (lf 2023543)) (node (node (lf 10268876933) (lf 8412526029114077249560) (lf 10268876933) (lf 10268876933)) (node (lf 11216124826914795126800) (lf 126459138850916) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1558297154224209946) (lf 1103512763341062206) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326217)) (node (node (lf 14698111123) (lf 7896026213243641315372) (lf 14698111123) (lf 14698111123)) (node (lf 136901614280857) (lf 9150621005030519259220) (lf 136901614280857) (lf 136901614280857)) (node (lf 57731139264581) (lf 7453178237092054122508) (lf 57731139264581) (lf 57731139264581)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499043) (lf 8043744285419708792884) (lf 99517413499043) (lf 99517413499043)) (node (lf 182524098150412) (lf 1103489669972656136) (lf 182524098150412) (lf 182524098150412)) (node (lf 61030076833839) (lf 1071957877524906022) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695879) (lf 1008918475777507404) (lf 1695879) (lf 1695879)) (node (lf 11611234467) (lf 1026920779055136822) (lf 11611234467) (lf 11611234467)) (node (lf 1531272257522401300) (lf 1103489671851704356) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 16577650871)) (node (node (lf 100615582834835) (lf 131951596797976) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170915) (lf 8265096220299510841420) (lf 12148170915) (lf 12148170915)) (node (lf 1810645) (lf 134705744511064) (lf 1810645) (lf 1810645)) (lf 3162391)) (node (node (lf 120957017735308) (lf 8855355984270085161004) (lf 120957017735308) (lf 120957017735308)) (node (lf 1432179319744348190) (lf 1008923971389489238) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 61029942616135) (lf 675621313871790100) (lf 61029942616135) (lf 61029942616135)) (lf 3440973))) (node (node (node (lf 73735) (lf 83571944439832) (lf 73735) (lf 73735)) (node (lf 56628540203047) (lf 9150593965840568942644) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449862223) (lf 1103492968776024076) (lf 7449862223) (lf 7449862223)) (node (lf 16175194349) (lf 127555697705030) (lf 16175194349) (lf 16175194349))) (node (node (lf 10805715081) (lf 117656804900950) (lf 10805715081) (lf 10805715081)) (node (lf 130304007577741) (lf 136353133035596) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641372183) (lf 1103512761730449446) (lf 52232641372183) (lf 52232641372183)) (lf 2105565)) (node (node (lf 18143619768329) (lf 8265105198911463276568) (lf 18143619768329) (lf 18143619768329)) (node (lf 1098979476296319124) (lf 1080976068272013388) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610245099679) (lf 8559964864919107715080) (lf 122610245099679) (lf 122610245099679)) (lf 3244321)) (node (node (lf 12819112095) (lf 981879283881033772) (lf 12819112095) (lf 12819112095)) (node (lf 55531042086981) (lf 8412724223781565628506) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908841) (lf 720658409657204758) (lf 1908841) (lf 1908841)) (lf 3342681))) (node (node (node (lf 1253513) (lf 12214255623) (lf 1253513) (lf 1253513)) (node (lf 12416508069) (lf 112162400469046) (lf 12416508069) (lf 12416508069)) (node (lf 16175079629) (lf 1103466581167652886) (lf 16175079629) (lf 16175079629)) (node (lf 1666396739890462770) (lf 8781650085962545086532) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161207443) (lf 126452897923174) (lf 14161207443) (lf 14161207443)) (node (lf 7449468967) (lf 131955757547606) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348761) (lf 1103509463866605616) (lf 53332287348761) (lf 53332287348761)) (lf 3195139)) (node (node (lf 101715631349909) (lf 9150611964845915668504) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015642742935) (lf 8855419056655101018196) (lf 105015642742935) (lf 105015642742935)) (node (lf 141302345490593) (lf 6493920523659648335884) (lf 141302345490593) (lf 141302345490593)) (lf 3178801)) (node (node (lf 15100813471) (lf 1116987274044571692) (lf 15100813471) (lf 15100813471)) (node (lf 125908377247941) (lf 1026943868799320160) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908967) (lf 999881586957139990) (lf 1908967) (lf 1908967)) (lf 3424613))))) (node (node (node (node (node (lf 90117) (lf 3309929) (lf 90117) (lf 90117)) (node (lf 1008894837821472912) (lf 8486322028001467220020) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 56630687948871) (lf 1035953265735155812) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712016101) (lf 1071939182068957206) (lf 16712016101) (lf 16712016101))) (node (node (lf 1155085) (lf 1035927978913873974) (lf 1155085) (lf 1155085)) (node (lf 15637815463) (lf 125356540198966) (lf 15637815463) (lf 15637815463)) (node (lf 1974417) (lf 1103489670912180246) (lf 1974417) (lf 1974417)) (node (lf 2023651) (lf 1071978764487606342) (lf 2023651) (lf 2023651))) (node (node (lf 46730922074117) (lf 7822194189957278826520) (lf 46730922074117) (lf 46730922074117)) (node (lf 16040468655) (lf 126458467762266) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769369) (lf 134703731900490) (lf 66526963769369) (lf 66526963769369)) (lf 3326211)) (node (node (lf 828750302635278484) (lf 1116976278525526040) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9076626847213796245654) (lf 1008922871877861460) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6913040483) (lf 7453151215494289850380) (lf 6913040483) (lf 6913040483)) (lf 3309875))) (node (node (node (lf 1335431) (lf 3424627) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 9150503893848021368884) (lf 15235080355) (lf 15235080355)) (node (lf 120410416439491) (lf 136347898544234) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175177901) (lf 1044925280483475492) (lf 16175177901) (lf 16175177901))) (node (node (lf 385031) (lf 868359) (lf 385031) (lf 385031)) (node (lf 1044936279761125512) (lf 8043744286519220420662) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14698569923) (lf 1103489671583268896) (lf 14698569923) (lf 14698569923)) (lf 8523800679)) (node (node (lf 14295408773) (lf 100065759117336) (lf 14295408773) (lf 14295408773)) (node (lf 11879686289) (lf 15435907174) (lf 11879686289) (lf 11879686289)) (node (lf 999920078253801626) (lf 1103512763743715396) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326221)) (node (node (lf 10805797013) (lf 116559775957036) (lf 10805797013) (lf 10805797013)) (node (lf 12819194011) (lf 9150666041026793046100) (lf 12819194011) (lf 12819194011)) (node (lf 1603338648727339044) (lf 828755799320117260) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3342661))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (node (lf 15369347237) (lf 8265123228703135580212) (lf 15369347237) (lf 15369347237)) (node (lf 130305886871693) (lf 1103509461182251016) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957436235950) (lf 999890383050309670) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1187857) (lf 112159246762060) (lf 1187857) (lf 1187857)) (node (lf 3288703019) (lf 9150666024534118629430) (lf 3288703019) (lf 3288703019)) (node (lf 1098995421161226388) (lf 1103509463061299236) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 206716307046488)) (node (node (lf 118209782145171) (lf 8855355973274968883224) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466531) (lf 8412679180088710447180) (lf 1466531) (lf 1466531)) (node (lf 53332690001999) (lf 5460866824533992112136) (lf 53332690001999) (lf 53332690001999)) (lf 3326231)) (node (node (lf 2214846487) (lf 9150539918246993887276) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 1026938369899003990) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 101165002588180) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424597))) (node (node (node (lf 1237127) (lf 1116987274648551468) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 1026919679543509044) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040714443) (lf 1103469879568367636) (lf 16040714443) (lf 16040714443)) (node (lf 16175177961) (lf 130854232637528) (lf 16175177961) (lf 16175177961))) (node (node (lf 1204243) (lf 119855827992666) (lf 1204243) (lf 1204243)) (node (lf 1062944631225090188) (lf 125358553464916) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122609976631447) (lf 134701583630378) (lf 122609976631447) (lf 122609976631447)) (lf 69826438225983)) (node (node (lf 48929945329673) (lf 963853891597418520) (lf 48929945329673) (lf 48929945329673)) (node (lf 34638307680279) (lf 8043744303011894837332) (lf 34638307680279) (lf 34638307680279)) (node (lf 1008928926440472734) (lf 828753600028393480) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3260709)) (node (node (lf 12819095703) (lf 1008900882987483180) (lf 12819095703) (lf 12819095703)) (node (lf 14295802051) (lf 1026940568922259546) (lf 14295802051) (lf 14295802051)) (node (lf 1621357445551800420) (lf 747680007421476886) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3490139)))) (node (node (node (node (lf 155659) (lf 3441003) (lf 155659) (lf 155659)) (node (lf 3422855203) (lf 117659824472116) (lf 3422855203) (lf 3422855203)) (node (lf 12027736550504854511622) (lf 1117018059967381604) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1974505) (lf 7453250302382673575962) (lf 1974505) (lf 1974505))) (node (node (lf 11611021453) (lf 14362001415) (lf 11611021453) (lf 11611021453)) (node (lf 11879620745) (lf 136351656640566) (lf 11879620745) (lf 11879620745)) (node (lf 5839167571) (lf 1103503964563554326) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 1044957166320730200) (lf 1859763) (lf 1859763))) (node (node (lf 10182981059645284720644) (lf 774702705905336344) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12819226791) (lf 14630764634) (lf 12819226791) (lf 12819226791)) (node (lf 12691900407449987498008) (lf 134706147819630) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3514795)) (node (node (lf 1269787) (lf 6715425585324827770924) (lf 1269787) (lf 1269787)) (node (lf 101717107974297) (lf 8486529211176512684116) (lf 101717107974297) (lf 101717107974297)) (node (lf 7181459491) (lf 8781316788803793485836) (lf 7181459491) (lf 7181459491)) (lf 3359031))) (node (node (node (lf 1597603) (lf 3375481) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 8265096207105371308084) (lf 1351717) (lf 1351717)) (node (lf 119860459299010) (lf 1103464381204840456) (lf 119860459299010) (lf 119860459299010)) (node (lf 1080994217999302828) (lf 855785095410728998) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 81605370723245044590002182) (lf 16644104312) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58826892337187) (lf 9150548930943806783542) (lf 58826892337187) (lf 58826892337187)) (node (lf 48933972369477) (lf 1103503965234642976) (lf 48933972369477) (lf 48933972369477)) (lf 7986798647)) (node (node (lf 1237015) (lf 116558433779736) (lf 1237015) (lf 1237015)) (node (lf 1080961229026328720) (lf 16107044970) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14832853205) (lf 134705744511046) (lf 14832853205) (lf 14832853205)) (lf 3260687)) (node (node (lf 14832328845) (lf 125355869110316) (lf 14832328845) (lf 14832328845)) (node (lf 12752076954) (lf 8412697199984778100822) (lf 12752076954) (lf 12752076954)) (node (lf 9003074085041039229124) (lf 101164465717260) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3260743))) (node (node (node (lf 11074117765) (lf 819738704125280280) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 8855419039062914973748) (lf 99517413499013) (lf 99517413499013)) (node (lf 8707854107422429315212) (lf 1103472078054785036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407076245678) (lf 8781650069469870669862) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 2214731785) (lf 116555346771979) (lf 2214731785) (lf 2214731785)) (node (lf 3288703013) (lf 117661435084876) (lf 3288703013) (lf 3288703013)) (node (lf 48934106587207) (lf 134702523793446) (lf 48934106587207) (lf 48934106587207)) (lf 1153058410315284712)) (node (node (lf 7896026202252887867526) (lf 8265096191712208519192) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3557187605) (lf 9150593979034708475980) (lf 3557187605) (lf 3557187605)) (node (lf 105784551419033653416149022) (lf 666607517547266056) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162395)) (node (node (lf 4228112411) (lf 8486466138791496826924) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 8855473100950141190230) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941351) (lf 8191264177221939052564) (lf 135805726941351) (lf 135805726941351)) (lf 3359063))) (node (node (node (lf 9739988966106397196292) (lf 981883683873701940) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282355879) (lf 1035926878798266420) (lf 12282355879) (lf 12282355879)) (node (lf 16174932173) (lf 134702523645972) (lf 16174932173) (lf 16174932173)) (node (lf 17248952497) (lf 999903577189695550) (lf 17248952497) (lf 17248952497))) (node (node (lf 3422773267) (lf 1035951068658057312) (lf 3422773267) (lf 3422773267)) (node (lf 3288719399) (lf 136353669906516) (lf 3288719399) (lf 3288719399)) (node (lf 135254360342678) (lf 134702523875376) (lf 135254360342678) (lf 135254360342678)) (lf 1720444884026638398)) (node (node (lf 88520954929301) (lf 8412724187497681911832) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437512784544503578646) (lf 963886875604074580) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 193520556818520) (lf 999873890375893000) (lf 193520556818520) (lf 193520556818520)) (lf 3260711)) (node (node (lf 1318945) (lf 9150620983040286703660) (lf 1318945) (lf 1318945)) (node (lf 125908377182403) (lf 1080983764853407834) (lf 125908377182403) (lf 125908377182403)) (node (lf 15638257893) (lf 101165136805910) (lf 15638257893) (lf 15638257893)) (lf 3375457)))) (node (node (node (node (lf 548883) (lf 3309935) (lf 548883) (lf 548883)) (node (lf 3422904355) (lf 126455917625396) (lf 3422904355) (lf 3422904355)) (node (lf 1908873) (lf 1117018060370149476) (lf 1908873) (lf 1908873)) (node (lf 61030076604459) (lf 101165807894560) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552835717) (lf 15033491552) (lf 112711552835717) (lf 112711552835717)) (node (lf 15637717129) (lf 918834387998048310) (lf 15637717129) (lf 15637717129)) (node (lf 5839151123) (lf 134700509741082) (lf 5839151123) (lf 5839151123)) (lf 2007269)) (node (node (lf 12147925139) (lf 7822230218754297856024) (lf 12147925139) (lf 12147925139)) (node (lf 1450033) (lf 131956428636256) (lf 1450033) (lf 1450033)) (node (lf 50033349713947) (lf 134702925807678) (lf 50033349713947) (lf 50033349713947)) (lf 3227913)) (node (node (lf 1302683) (lf 9150395803058917769260) (lf 1302683) (lf 1302683)) (node (lf 136901614297241) (lf 1026937271729553492) (lf 136901614297241) (lf 136901614297241)) (node (lf 15504007363) (lf 828747003226963980) (lf 15504007363) (lf 15504007363)) (lf 3277117))) (node (node (node (lf 1409359877) (lf 3473785) (lf 1409359877) (lf 1409359877)) (node (lf 11611185315) (lf 8855392017465150701620) (lf 11611185315) (lf 11611185315)) (node (lf 182524098199620) (lf 1103478674856214536) (lf 182524098199620) (lf 182524098199620)) (node (lf 62129856929839) (lf 101166210547750) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1695889) (lf 1032203) (lf 1695889) (lf 1695889)) (node (lf 10994736874783047434250) (lf 8486529194683838267446) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1531272257522515988) (lf 1103478676735262756) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 16712130743)) (node (node (lf 84023517438318590189256710) (lf 125354526933016) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11289650596080848748562) (lf 16107159664) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 15101305037) (lf 1103509465611436106) (lf 15101305037) (lf 15101305037)) (lf 3195157)) (node (node (lf 14832279693) (lf 136350985551916) (lf 14832279693) (lf 14832279693)) (node (lf 1564735) (lf 981902374967394390) (lf 1564735) (lf 1564735)) (node (lf 9003074085041038983332) (lf 1044912086343942156) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195211))) (node (node (node (lf 13221798021) (lf 963853892201398296) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 8486511179185817124916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449731147) (lf 1103486371706159116) (lf 7449731147) (lf 7449731147)) (node (lf 1657386792662138928) (lf 1044939579503476798) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10805715085) (lf 1008923973335646294) (lf 10805715085) (lf 10805715085)) (node (lf 95119232770189) (lf 126457528238156) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106488855) (lf 134701315194918) (lf 48934106488855) (lf 48934106488855)) (lf 1153058410180968632)) (node (node (lf 18143619768341) (lf 9150539907251877609496) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973740197) (lf 8855473095452583051340) (lf 101716973740197) (lf 101716973740197)) (node (lf 123710025162959) (lf 675614715594063880) (lf 123710025162959) (lf 123710025162959)) (lf 3293467)) (node (node (lf 6375858207) (lf 963864886713696300) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 9150666042126304673878) (lf 15235375299) (lf 15235375299)) (node (lf 1108013067185963174) (lf 828750302432985110) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3178841))) (node (node (node (lf 10268778629) (lf 1080962875676033076) (lf 10268778629) (lf 10268778629)) (node (lf 127005875364007) (lf 9150666023434607001652) (lf 127005875364007) (lf 127005875364007)) (node (lf 1843405) (lf 134700107235348) (lf 1843405) (lf 1843405)) (node (lf 811091) (lf 8781695118660283990078) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 1080989262411497483) (lf 14161191059) (lf 14161191059)) (node (lf 4228243499) (lf 125358687682646) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882133) (lf 1103492971191943216) (lf 66526426882133) (lf 66526426882133)) (lf 141303889133792)) (node (node (lf 101715631349911) (lf 1008889887871205400) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015777091735) (lf 8265123246295321624660) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101321437) (lf 6051198665889813790732) (lf 15101321437) (lf 15101321437)) (lf 3195179)) (node (node (lf 1297089471455674384) (lf 94566456573996) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 15369674949) (lf 1117012562812010586) (lf 15369674949) (lf 15369674949)) (node (lf 16175145191) (lf 855766398478565398) (lf 16175145191) (lf 16175145191)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 12080627764) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 9150666050922397696102) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630361895557480490) (lf 828753601907441700) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 253969) (lf 15301640203) (lf 253969) (lf 253969)) (node (lf 15637880969) (lf 954863183674900534) (lf 15637880969) (lf 15637880969)) (node (lf 14295916691) (lf 1103473178908606496) (lf 14295916691) (lf 14295916691)) (lf 8523817079)) (node (node (lf 12147957909) (lf 8486313005409049673752) (lf 12147957909) (lf 12147957909)) (node (lf 1369155862660497424) (lf 15301689444) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1558295504352788506) (lf 134703328313412) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3178765)) (node (node (lf 1794203) (lf 8043600165833586163756) (lf 1794203) (lf 1794203)) (node (lf 16711622809) (lf 1035944470984310868) (lf 16711622809) (lf 16711622809)) (node (lf 57731139264549) (lf 8191048000041778364428) (lf 57731139264549) (lf 57731139264549)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565667) (lf 8265105214304626065460) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758980293) (lf 134699301781512) (lf 13758980293) (lf 13758980293)) (node (lf 110620845065368920025317422) (lf 855775193363628070) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433759) (lf 1008918473160097803) (lf 1433759) (lf 1433759)) (node (lf 11745452195) (lf 8855473083357955145782) (lf 11745452195) (lf 11745452195)) (node (lf 117112149942421) (lf 134701180829732) (lf 117112149942421) (lf 117112149942421)) (lf 2039929)) (node (node (lf 118207768879251) (lf 136349643374616) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170899) (lf 8412670172889455689804) (lf 12148170899) (lf 12148170899)) (node (lf 1810637) (lf 134706147213400) (lf 1810637) (lf 1810637)) (lf 3211543)) (node (node (lf 120956615032972) (lf 9150503889449974857772) (lf 120956615032972) (lf 120956615032972)) (node (lf 1432213954964602910) (lf 8855446079352376918102) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 61029942616103) (lf 8191029990041315360788) (lf 61029942616103) (lf 61029942616103)) (lf 3457357))) (node (node (node (lf 188423) (lf 11543830572) (lf 188423) (lf 188423)) (node (lf 10846928735012479320070) (lf 1008905281033994292) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1695947) (lf 134699570364428) (lf 1695947) (lf 1695947)) (node (lf 141303419363561) (lf 130854232637510) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1187977) (lf 117656200593419) (lf 1187977) (lf 1187977)) (node (lf 130303739076749) (lf 13691240524) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038939215151174) (lf 1103478677137915946) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2007277)) (node (node (lf 48930482233367) (lf 8412679151501408124952) (lf 48930482233367) (lf 48930482233367)) (node (lf 1098977826827436180) (lf 112158642618444) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1008928926708973774) (lf 828750301493461000) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3277089)) (node (node (lf 14966595743) (lf 8855419034664868462636) (lf 14966595743) (lf 14966595743)) (node (lf 11953868503918561476612) (lf 8486511200076538052698) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 62129454243941) (lf 8191075027137100775446) (lf 62129454243941) (lf 62129454243941)) (lf 3359067))) (node (node (node (lf 106507) (lf 12214919222) (lf 106507) (lf 106507)) (node (lf 11208532105) (lf 116560447045686) (lf 11208532105) (lf 11208532105)) (node (lf 15101173905) (lf 1103469879702585366) (lf 15101173905) (lf 15101173905)) (node (lf 2023669) (lf 122052099637318) (lf 2023669) (lf 2023669))) (node (node (lf 14161240211) (lf 131948912394251) (lf 14161240211) (lf 14161240211)) (node (lf 7449600047) (lf 136353804124246) (lf 7449600047) (lf 7449600047)) (node (lf 66526426882073) (lf 1103512762401538096) (lf 66526426882073) (lf 66526426882073)) (lf 3227907)) (node (node (lf 101715094446217) (lf 1026904286380720152) (lf 101715094446217) (lf 101715094446217)) (node (lf 135801968320663) (lf 9150566961834990714964) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101304993) (lf 828743704692031500) (lf 15101304993) (lf 15101304993)) (lf 3211569)) (node (node (lf 123705863954585) (lf 100067638165556) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111747289221) (lf 1035951068054077536) (lf 117111747289221) (lf 117111747289221)) (node (lf 136905372803301) (lf 1044917583901933590) (lf 136905372803301) (lf 136905372803301)) (lf 3457381))))) (node (node (node (node (node (lf 155653) (lf 3342697) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 8855256909476329340980) (lf 1335331) (lf 1335331)) (node (lf 12027664488512300269574) (lf 8855473108646722584676) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1908965) (lf 8560289131788860375062) (lf 1908965) (lf 1908965))) (node (node (lf 9887652990688889487364) (lf 13690830859) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12416508041) (lf 126456051843126) (lf 12416508041) (lf 12416508041)) (node (lf 16175079569) (lf 134700241305622) (lf 16175079569) (lf 16175079569)) (node (lf 2023635) (lf 999910174259609674) (lf 2023635) (lf 2023635))) (node (node (lf 46732801155093) (lf 7895981166252251250712) (lf 46732801155093) (lf 46732801155093)) (node (lf 11745452199) (lf 14630600794) (lf 11745452199) (lf 11745452199)) (node (lf 12691900407449987498068) (lf 16443179096) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3350935)) (node (node (lf 828746454143238280) (lf 83571340296216) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651826838) (lf 8855446078252865290324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181475939) (lf 666609716570521612) (lf 7181475939) (lf 7181475939)) (lf 3375413))) (node (node (node (lf 1597575) (lf 3473779) (lf 1597575) (lf 1597575)) (node (lf 12013887651) (lf 918833288486420532) (lf 12013887651) (lf 12013887651)) (node (lf 981897982156300482) (lf 1117024657439916144) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15906676941) (lf 8781650068370359042084) (lf 15906676941) (lf 15906676941))) (node (node (lf 385055) (lf 868363) (lf 385055) (lf 385055)) (node (lf 1044936280432230536) (lf 8412679167994082541622) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14698569875) (lf 134700912394272) (lf 14698569875) (lf 14698569875)) (lf 8523800663)) (node (node (lf 14295670933) (lf 8412535036313332006936) (lf 14295670933) (lf 14295670933)) (node (lf 16174686381) (lf 131956831289446) (lf 16174686381) (lf 16174686381)) (node (lf 990912328639266970) (lf 134703730999366) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162383)) (node (node (lf 10805797005) (lf 117659287601196) (lf 10805797005) (lf 10805797005)) (node (lf 12013887643) (lf 1080980467258097748) (lf 12013887643) (lf 12013887643)) (node (lf 13134550210374361710628) (lf 7453250294686092181516) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3162439))) (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (node (lf 12148056197) (lf 8412697181293080428596) (lf 12148056197) (lf 12148056197)) (node (lf 15906480325) (lf 1103512759717183496) (lf 15906480325) (lf 15906480325)) (node (lf 1080995317645164718) (lf 1044926379995103270) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1140957193) (lf 963886877550231636) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131661) (lf 1080963974583681078) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002017000365523092) (lf 1103512761596231716) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141303956300009)) (node (node (lf 118209782210711) (lf 9150503878454858579992) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466515) (lf 963882477557563468) (lf 1466515) (lf 1466515)) (node (lf 69825498701911) (lf 5534689829625983565832) (lf 69825498701911) (lf 69825498701911)) (lf 3408153)) (node (node (lf 4228128799) (lf 954857687458938924) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 8855464093750886432854) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 1044936278552674324) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473749))) (node (node (node (lf 1368199) (lf 12080701492) (lf 1368199) (lf 1368199)) (node (lf 11745419427) (lf 1035926877456089140) (lf 11745419427) (lf 11745419427)) (node (lf 16040845519) (lf 1103472078591655956) (lf 16040845519) (lf 16040845519)) (node (lf 16175177905) (lf 1044957171689521246) (lf 16175177905) (lf 16175177905))) (node (node (lf 1543675923) (lf 119853881704459) (lf 1543675923) (lf 1543675923)) (node (lf 1062946280693858444) (lf 126458065109076) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 135254830145746) (lf 1103503965905731626) (lf 135254830145746) (lf 135254830145746)) (lf 1720444884563640414)) (node (node (lf 48930482233353) (lf 8265123213309972791320) (lf 48930482233353) (lf 48930482233353)) (node (lf 30239992635415) (lf 8265105231896812109908) (lf 30239992635415) (lf 30239992635415)) (node (lf 1004422578034032798) (lf 101164197281800) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3162407)) (node (node (lf 14966579351) (lf 9150611975841031946284) (lf 14966579351) (lf 14966579351)) (node (lf 15369543875) (lf 9150612001129799385178) (lf 15369543875) (lf 15369543875)) (node (lf 1621361844068098150) (lf 8191102048734865047574) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3211615)))) (node (node (node (node (lf 286731) (lf 3457387) (lf 286731) (lf 286731)) (node (lf 2886000675) (lf 119858847760436) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 125352782151780) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2040041) (lf 101165405241370) (lf 2040041) (lf 2040041))) (node (node (lf 13758505101) (lf 14362402902) (lf 13758505101) (lf 13758505101)) (node (lf 15637815461) (lf 12214845494) (lf 15637815461) (lf 15637815461)) (node (lf 6107603027) (lf 1103509462121775126) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 1071978764487606360) (lf 1728691) (lf 1728691))) (node (node (lf 10268876947) (lf 9150359763266782461976) (lf 10268876947) (lf 10268876947)) (node (lf 16040452263) (lf 125359358771296) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 1103489673596534846) (lf 1794139) (lf 1794139)) (lf 3383707)) (node (node (lf 1270031589404983306) (lf 98967589650476) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 136901614297269) (lf 1026937270387376212) (lf 136901614297269) (lf 136901614297269)) (node (lf 15504023779) (lf 5682272791614206427148) (lf 15504023779) (lf 15504023779)) (lf 3408183))) (node (node (node (lf 873787397950718084) (lf 3408249) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894341157) (lf 8412670159695316156468) (lf 55528894341157) (lf 55528894341157)) (node (lf 119860593516738) (lf 1103469878763061256) (lf 119860593516738) (lf 119860593516738)) (node (lf 1957999) (lf 882806693175001126) (lf 1957999) (lf 1957999))) (node (node (lf 1187975) (lf 16643981323) (lf 1187975) (lf 1187975)) (node (lf 10994466657705893576714) (lf 963870384271835190) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 48933972369429) (lf 1103509462792863776) (lf 48933972369429) (lf 48933972369429)) (lf 7986667575)) (node (node (lf 47832447000599) (lf 117657945423896) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466419) (lf 16643981418) (lf 1466419) (lf 1466419)) (node (lf 14832853197) (lf 134706147213382) (lf 14832853197) (lf 14832853197)) (lf 3293455)) (node (node (lf 10805747853) (lf 126455380754476) (lf 10805747853) (lf 10805747853)) (node (lf 11946770586) (lf 8486484176279750525014) (lf 11946770586) (lf 11946770586)) (node (lf 9003074085041039229092) (lf 7453340366678639755276) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3293511))) (node (node (node (lf 13221601413) (lf 10201653272) (lf 13221601413) (lf 13221601413)) (node (lf 125906229502117) (lf 9150566944242804670516) (lf 125906229502117) (lf 125906229502117)) (node (lf 1695823) (lf 1103475376589717516) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 101166881636400) (lf 1974385) (lf 1974385))) (node (node (lf 3288473609) (lf 1117009264881107028) (lf 3288473609) (lf 3288473609)) (node (lf 26941055082509) (lf 119860458373196) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106587159) (lf 1103486373450989606) (lf 48934106587159) (lf 48934106587159)) (lf 9445854497302812360888)) (node (node (lf 7896026205551489900678) (lf 8412670144302153367576) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 29140480991253) (lf 8486529206778466173004) (lf 29140480991253) (lf 29140480991253)) (node (lf 123710025195735) (lf 5903633718300100444168) (lf 123710025195735) (lf 123710025195735)) (lf 3195163)) (node (node (lf 6375596059) (lf 963864885371519020) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 9150621006130030886998) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365787996386) (lf 999880487445659668) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3408215))) (node (node (node (lf 1188959098322862084) (lf 1008905281637974068) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15503581351) (lf 1080962874132480052) (lf 15503581351) (lf 15503581351)) (node (lf 1843407) (lf 1103486372243030036) (lf 1843407) (lf 1843407)) (node (lf 9445818464107210014896) (lf 1044939574134489150) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10134659219) (lf 123154362876000) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 14228111444) (lf 4228259887) (lf 4228259887)) (node (lf 135254830145686) (lf 1103486374122078256) (lf 135254830145686) (lf 135254830145686)) (lf 17249018097)) (node (node (lf 84122774184073) (lf 8486511163792654336024) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437512780695877238806) (lf 8855401042256591503444) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1585320401457315872) (lf 5534689831825006821388) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3309863)) (node (node (lf 53328528744465) (lf 1035922480751755308) (lf 53328528744465) (lf 53328528744465)) (node (lf 14295867589) (lf 1117012562409242714) (lf 14295867589) (lf 14295867589)) (node (lf 15638257893) (lf 999900282413105174) (lf 15638257893) (lf 15638257893)) (lf 3408225)))) (node (node (node (node (lf 548899) (lf 3375473) (lf 548899) (lf 548899)) (node (lf 87650737709102135901454371) (lf 12080463924) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15570862216) (lf 1080990361923174502) (lf 15570862216) (lf 15570862216)) (node (lf 1630363545429098570) (lf 1044936279357980704) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 13758734477) (lf 15033171979) (lf 13758734477) (lf 13758734477)) (node (lf 12416589961) (lf 7896161326730020814902) (lf 12416589961) (lf 12416589961)) (node (lf 14430150867) (lf 1103503964831989786) (lf 14430150867) (lf 14430150867)) (lf 2007253)) (node (node (lf 14295408787) (lf 7896017195049270280216) (lf 14295408787) (lf 14295408787)) (node (lf 1369121227842879504) (lf 136354475212896) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1558297154224275530) (lf 1103503967247908926) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260681)) (node (node (lf 14698143899) (lf 810742499382820908) (lf 14698143899) (lf 14698143899)) (node (lf 12416622745) (lf 1035944469642133588) (lf 12416622745) (lf 12416622745)) (node (lf 15504007331) (lf 7010456379322219577356) (lf 15504007331) (lf 15504007331)) (lf 3277119))) (node (node (node (lf 2483101701) (lf 3506553) (lf 2483101701) (lf 2483101701)) (node (lf 12148056227) (lf 9150539922645040398388) (lf 12148056227) (lf 12148056227)) (node (lf 182524098199564) (lf 134702523547656) (lf 182524098199564) (lf 182524098199564)) (node (lf 69826572574823) (lf 999900283486847014) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1302663) (lf 954875280248963148) (lf 1302663) (lf 1302663)) (node (lf 96218878664867) (lf 8855464076158700388406) (lf 96218878664867) (lf 96218878664867)) (node (lf 12544182333624451366932) (lf 134702523777060) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 16577781975)) (node (node (lf 84023517546408279848181766) (lf 126454038577176) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282405043) (lf 16644030584) (lf 12282405043) (lf 12282405043)) (node (lf 1843421) (lf 1103512764146368586) (lf 1843421) (lf 1843421)) (lf 3227925)) (node (node (lf 87971266199692) (lf 11543756844) (lf 87971266199692) (lf 87971266199692)) (node (lf 69823216672815) (lf 8412724221582542372950) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892455) (lf 5903633724897170210836) (lf 1892455) (lf 1892455)) (lf 3375437))) (node (node (node (lf 7231862348606289805445) (lf 1008889888475185176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368103) (lf 1008905279691817012) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 1103489670241091596) (lf 6375989319) (lf 6375989319)) (node (lf 202317723713584) (lf 12348751942) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 11879456909) (lf 1035945571099918422) (lf 11879456909) (lf 11879456909)) (node (lf 130303739125901) (lf 13691076684) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232641470487) (lf 1103503965637296166) (lf 52232641470487) (lf 52232641470487)) (lf 2105589)) (node (node (lf 13745439023113) (lf 954846692342661144) (lf 13745439023113) (lf 13745439023113)) (node (lf 101716973625493) (lf 9150621000632472748108) (lf 101716973625493) (lf 101716973625493)) (node (lf 123710025162911) (lf 675614716802023432) (lf 123710025162911) (lf 123710025162911)) (lf 3178785)) (node (node (lf 10805829787) (lf 8265123224305089069100) (lf 10805829787) (lf 10805829787)) (node (lf 1017928978064244931) (lf 1080981566769725526) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1108016365787996326) (lf 7010483406417541988374) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3227993))) (node (node (node (lf 1122437) (lf 1116991672695062580) (lf 1122437) (lf 1122437)) (node (lf 8486322024707295297670) (lf 1080962875072053300) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1974477) (lf 1103509461987557396) (lf 1974477) (lf 1974477)) (node (lf 811059) (lf 999906875724726340) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 1117018060974129252) (lf 10403111059) (lf 10403111059)) (node (lf 7449468971) (lf 126458199326806) (lf 7449468971) (lf 7449468971)) (node (lf 48934106603545) (lf 134701986283568) (lf 48934106603545) (lf 48934106603545)) (lf 3162371)) (node (node (lf 101715094462601) (lf 8486529178191163850776) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802505339063) (lf 8412697198885266473044) (lf 135802505339063) (lf 135802505339063)) (node (lf 17248821471) (lf 6124985642184786214924) (lf 17248821471) (lf 17248821471)) (lf 3244331)) (node (node (lf 10625756950164884619280) (lf 9150666019036560490540) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14295801989) (lf 8855464099248444571744) (lf 14295801989) (lf 14295801989)) (node (lf 16712016103) (lf 8191210135125922136086) (lf 16712016103) (lf 16712016103)) (lf 3375461)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 8265060178308352278580) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 1080990362862747750) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355938164155175485482) (lf 855785095276511268) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 385041) (lf 15435874311) (lf 385041) (lf 385041)) (node (lf 828759099600830600) (lf 8855392018564662329398) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14698602707) (lf 1103478676466827296) (lf 14698602707) (lf 14698602707)) (lf 8121147495)) (node (node (lf 14295441557) (lf 810731502924365848) (lf 14295441557) (lf 14295441557)) (node (lf 11879702701) (lf 131956697071716) (lf 11879702701) (lf 11879702701)) (node (lf 122610245001371) (lf 1103492972534120516) (lf 122610245001371) (lf 122610245001371)) (lf 3195149)) (node (node (lf 10671579283) (lf 8855256905078282829868) (lf 10671579283) (lf 10671579283)) (node (lf 1116994424628740248) (lf 1080980466318524500) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 55531981545509) (lf 8781343810401557757964) (lf 55531981545509) (lf 55531981545509)) (lf 3178821))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 125906229436579) (lf 8855401024664405458996) (lf 125906229436579) (lf 125906229436579)) (node (lf 14832738507) (lf 1103492968507588616) (lf 14832738507) (lf 14832738507)) (node (lf 132507192058063) (lf 8560145025396877279270) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695903) (lf 1026932871938015243) (lf 1695903) (lf 1695903)) (node (lf 95669055742114) (lf 1035927978309894198) (lf 95669055742114) (lf 95669055742114)) (node (lf 121510330671253) (lf 1103492970386636836) (lf 121510330671253) (lf 121510330671253)) (lf 1693419988264484952)) (node (node (lf 100615985504407) (lf 10201579544) (lf 100615985504407) (lf 100615985504407)) (node (lf 1499315) (lf 9150539935839179931724) (lf 1499315) (lf 1499315)) (node (lf 1826911) (lf 1103509466953613406) (lf 1826911) (lf 1826911)) (lf 3227927)) (node (node (lf 120957017686156) (lf 7896161321232462676012) (lf 120957017686156) (lf 120957017686156)) (node (lf 12819292335) (lf 9150593984532266614870) (lf 12819292335) (lf 12819292335)) (node (lf 57731273252903) (lf 828750302298767380) (lf 57731273252903) (lf 57731273252903)) (lf 3490125))) (node (node (node (lf 319495) (lf 11543085067) (lf 319495) (lf 319495)) (node (lf 10847144907794593103878) (lf 8486529193584326639668) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1827023) (lf 1103509461450686476) (lf 1827023) (lf 1827023)) (node (lf 16175194345) (lf 111063023157322) (lf 16175194345) (lf 16175194345))) (node (node (lf 11879587985) (lf 1008926172358901850) (lf 11879587985) (lf 11879587985)) (node (lf 792728653582860428) (lf 117661971955796) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215151126) (lf 134702523826218) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2007261)) (node (node (lf 48929945346057) (lf 8486466127796380549144) (lf 48929945346057) (lf 48929945346057)) (node (lf 1098979476296204436) (lf 9150666036628746534988) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8265145767599913156766) (lf 7010483398720960593928) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3326241)) (node (node (lf 10671579287) (lf 9150566939844758159404) (lf 10671579287) (lf 10671579287)) (node (lf 11953940561512599404548) (lf 1008926170412744794) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66527500755045) (lf 8560009908611962896406) (lf 66527500755045) (lf 66527500755045)) (lf 3391835))) (node (node (node (lf 221195) (lf 12214255627) (lf 221195) (lf 221195)) (node (lf 15637733541) (lf 117659958689846) (lf 15637733541) (lf 15637733541)) (node (lf 16174915729) (lf 1103478675795738646) (lf 16174915729) (lf 16174915729)) (node (lf 2007267) (lf 127550328864838) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 136348502573176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702699) (lf 14362329174) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769429) (lf 134702926594110) (lf 66526963769429) (lf 66526963769429)) (lf 3252619)) (node (node (lf 101715631349897) (lf 8855473066865280729112) (lf 101715631349897) (lf 101715631349897)) (node (lf 7010591510958326464662) (lf 981901275455766612) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17248821409) (lf 7010429357724455305228) (lf 17248821409) (lf 17248821409)) (lf 3244337)) (node (node (lf 10805780625) (lf 7822239241346715402292) (lf 10805780625) (lf 10805780625)) (node (lf 125907840311429) (lf 1117015860944126048) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175145189) (lf 909809594007109654) (lf 16175145189) (lf 16175145189)) (lf 3506533))))) (node (node (node (node (node (lf 286725) (lf 3359083) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 112162266251316) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106338197510) (lf 1035953267077333092) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712081641) (lf 8781695096670051434518) (lf 16712081641) (lf 16712081641))) (node (node (lf 9887797105876965343236) (lf 14228185172) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15637880999) (lf 12214681654) (lf 15637880999) (lf 15637880999)) (node (lf 1080987069697327248) (lf 1103492969447112726) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 2023603) (lf 1071967769371279434) (lf 2023603) (lf 2023603))) (node (node (lf 46732801122309) (lf 8043555118842196099096) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819226795) (lf 131956025983066) (lf 12819226795) (lf 12819226795)) (node (lf 12691792317210438565912) (lf 134705074077790) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3449251)) (node (node (lf 828750302635278472) (lf 9150666008041444212760) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9076653868811560468630) (lf 9150593983432754987092) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181492323) (lf 8191020978444014092300) (lf 7181492323) (lf 7181492323)) (lf 3391797))) (node (node (node (lf 1335443) (lf 3506547) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 7896161325630509187124) (lf 15235113123) (lf 15235113123)) (node (lf 113263389532354) (lf 1103458883646619656) (lf 113263389532354) (lf 113263389532354)) (node (lf 15906676909) (lf 828755801064947750) (lf 15906676909) (lf 15906676909))) (node (node (lf 647199) (lf 16107233392) (lf 647199) (lf 647199)) (node (lf 1044936280432214152) (lf 8486466144289054965814) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 8043744303020015894674) (lf 1103492970118201376) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8523800631)) (node (node (lf 117110136283269) (lf 9150404799263056248856) (lf 117110136283269) (lf 117110136283269)) (node (lf 132503030833297) (lf 136354877866086) (lf 132503030833297) (lf 132503030833297)) (node (lf 999919527894007962) (lf 16442392646) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211535)) (node (node (lf 10403094669) (lf 119858310889516) (lf 10403094669) (lf 10403094669)) (node (lf 12752142506) (lf 1117009264277127252) (lf 12752142506) (lf 12752142506)) (node (lf 1603336999258325028) (lf 765688908372852748) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3211591))) (node (node (node (lf 13221568645) (lf 3506559) (lf 13221568645) (lf 13221568645)) (node (lf 15369412773) (lf 8486484157588052852788) (lf 15369412773) (lf 15369412773)) (node (lf 13758931085) (lf 1103463281961631756) (lf 13758931085) (lf 13758931085)) (node (lf 131957436039342) (lf 1071947978161979430) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 2214731789) (lf 981901273039798283) (lf 2214731789) (lf 2214731789)) (node (lf 3020251173) (lf 1116992771602710582) (lf 3020251173) (lf 3020251173)) (node (lf 1098999269653250196) (lf 1103475378334548006) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 141303956299961)) (node (node (lf 6715326495144419672198) (lf 918817895323631640) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1482805) (lf 9150548943038434689100) (lf 1482805) (lf 1482805)) (node (lf 69825364451415) (lf 5903624711100845686792) (lf 69825364451415) (lf 69825364451415)) (lf 3490073)) (node (node (lf 6375612447) (lf 8043744281021662281772) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 9150611998930776129622) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777063) (lf 855765298966937620) (lf 131407277777063) (lf 131407277777063)) (lf 3490133))) (node (node (node (lf 1122313) (lf 12080021515) (lf 1122313) (lf 1122313)) (node (lf 12282290339) (lf 8855473082258443518004) (lf 12282290339) (lf 12282290339)) (node (lf 1695949) (lf 1103473178103300116) (lf 1695949) (lf 1695949)) (node (lf 17248952553) (lf 1071984267011932264) (lf 17248952553) (lf 17248952553))) (node (node (lf 1812111379) (lf 1117012563415990362) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 14227947604) (lf 1433647) (lf 1433647)) (node (lf 122060220809366) (lf 1103509463463952426) (lf 122060220809366) (lf 122060220809366)) (lf 1720444884563640382)) (node (node (lf 10330573015638421454868) (lf 8412697165899917639704) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 34638307581975) (lf 8412679184486756958292) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843297) (lf 855758701897170952) (lf 1843297) (lf 1843297)) (lf 3211559)) (node (node (lf 14966841503) (lf 1035922479409578028) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289283) (lf 1026940570264436826) (lf 117111747289283) (lf 117111747289283)) (node (lf 132506789404901) (lf 792716003695263766) (lf 132506789404901) (lf 132506789404901)) (lf 3277151)))) (node (node (node (node (lf 548875) (lf 3506539) (lf 548875) (lf 548875)) (node (lf 3422871587) (lf 123157382692916) (lf 3422871587) (lf 3422871587)) (node (lf 1908933) (lf 9150666049822886068324) (lf 1908933) (lf 1908933)) (node (lf 61030076801099) (lf 999883785980543002) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 11610988677) (lf 14630838362) (lf 11610988677) (lf 11610988677)) (node (lf 12416491657) (lf 7822338321638029361206) (lf 12416491657) (lf 12416491657)) (node (lf 6107619411) (lf 1103478676064174106) (lf 6107619411) (lf 6107619411)) (node (lf 1108019663920054450) (lf 1071984262045827160) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 99516071190675) (lf 774702707247513624) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040583343) (lf 126458870415456) (lf 16040583343) (lf 16040583343)) (node (lf 52232909905995) (lf 134702925660222) (lf 52232909905995) (lf 52232909905995)) (lf 3178761)) (node (node (lf 1270064574753816586) (lf 7896017206044386557996) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12416639129) (lf 8855464092651374805076) (lf 12416639129) (lf 12416639129)) (node (lf 15369789635) (lf 6272568601973985820684) (lf 15369789635) (lf 15369789635)) (lf 3424567))) (node (node (node (lf 1089541) (lf 3424633) (lf 1089541) (lf 1089541)) (node (lf 10773132750418740527108) (lf 8486457135990288580660) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1679437) (lf 1103472077786349576) (lf 1679437) (lf 1679437)) (node (lf 62129856929895) (lf 101166210400294) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1302673) (lf 1032199) (lf 1302673) (lf 1302673)) (node (lf 90068884478223274941366282) (lf 8486511180285328752694) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933972254741) (lf 1103473179177041956) (lf 48933972254741) (lf 48933972254741)) (lf 16712130791)) (node (node (lf 47832447049751) (lf 119856968712216) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691421747) (lf 1032298) (lf 3691421747) (lf 3691421747)) (node (lf 1810651) (lf 134703731114058) (lf 1810651) (lf 1810651)) (lf 3326223)) (node (node (lf 14832378005) (lf 11543593004) (lf 14832378005) (lf 14832378005)) (node (lf 434221) (lf 8855419057754612645974) (lf 434221) (lf 434221)) (node (lf 9003056068993060733092) (lf 8191264172823892541452) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3342663))) (node (node (node (lf 11074183301) (lf 10200743947) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565637) (lf 981883683269722164) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302214727) (lf 1103478675124649996) (lf 5302214727) (lf 5302214727)) (node (lf 62129856913457) (lf 1044931877553242160) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288604689) (lf 116557293273172) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292645) (lf 123158993305676) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232775721031) (lf 1103489671985922086) (lf 52232775721031) (lf 52232775721031)) (lf 1153058410315284664)) (node (node (lf 7896026205551422750854) (lf 8486457120597125791768) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3557072917) (lf 8855464088253328293964) (lf 3557072917) (lf 3557072917)) (node (lf 123710025195727) (lf 828744803935240200) (lf 123710025195727) (lf 123710025195727)) (lf 3244315)) (node (node (lf 4228112407) (lf 8855401020266358947884) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 1035945570495938646) (lf 15235326147) (lf 15235326147)) (node (lf 9076870068535266394278) (lf 1071938082557329428) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424599))) (node (node (node (lf 1188963496369373188) (lf 1035926879402246196) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15503646887) (lf 1116991671688314932) (lf 15503646887) (lf 15503646887)) (node (lf 1974479) (lf 1103489670777962516) (lf 1974479) (lf 1974479)) (node (lf 974947) (lf 1071961172301365310) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 1117015861950873696) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 119861129461846) (lf 7449485359) (lf 7449485359)) (node (lf 1108007568553951382) (lf 1103489672657010736) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17249018081)) (node (node (lf 101715094462613) (lf 8855446045267516456984) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107957911) (lf 9150548947436481200212) (lf 101717107957911) (lf 101717107957911)) (node (lf 193520556818464) (lf 5682263784414951669772) (lf 193520556818464) (lf 193520556818464)) (lf 3326247)) (node (node (lf 1297054836638023696) (lf 1080958476085968940) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 15369609413) (lf 119855224012890) (lf 15369609413) (lf 15369609413)) (node (lf 136905372803303) (lf 1044936278686892054) (lf 136905372803303) (lf 136905372803303)) (lf 3440993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 131953475846196) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 1117019159479009382) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098538) (lf 855771896036704288) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 918828891648401540) (lf 15301640199) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15637881009) (lf 8043735279319965663286) (lf 15637881009) (lf 15637881009)) (node (lf 14698586323) (lf 1103509462390210586) (lf 14698586323) (lf 14698586323)) (lf 2007221)) (node (node (lf 117110136283283) (lf 8264952076524132401176) (lf 117110136283283) (lf 117110136283283)) (node (lf 1369155862660497452) (lf 15033417824) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1558297154224275482) (lf 1103509464806129726) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3293449)) (node (node (lf 1269907) (lf 100067101294636) (lf 1269907) (lf 1269907)) (node (lf 16711622837) (lf 8855473099850629562452) (lf 16711622837) (lf 16711622837)) (node (lf 1876069) (lf 693631313126834188) (lf 1876069) (lf 1876069)) (lf 3309887))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 15369281699) (lf 954862085505450036) (lf 15369281699) (lf 15369281699)) (node (lf 1495237412451287052) (lf 1103486371437723656) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826438324327) (lf 1044936279760633894) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433735) (lf 981896874993221643) (lf 1433735) (lf 1433735)) (node (lf 11745468587) (lf 9150611981338590085174) (lf 11745468587) (lf 11745468587)) (node (lf 1531270608053633044) (lf 1103486373316771876) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 16577781943)) (node (node (lf 84023517546408279781031942) (lf 10201415704) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1482931) (lf 7896161338824648720460) (lf 1482931) (lf 1482931)) (node (lf 14832804045) (lf 134705073340504) (lf 14832804045) (lf 14832804045)) (lf 3326229)) (node (node (lf 120957017735316) (lf 7896125292435443646508) (lf 120957017735316) (lf 120957017735316)) (node (lf 69823216672799) (lf 8486511197877514797142) (lf 69823216672799) (lf 69823216672799)) (node (lf 57731273482279) (lf 828744804740546580) (lf 57731273482279) (lf 57731273482279)) (lf 3391821))) (node (node (node (lf 1105927) (lf 1116976279532273688) (lf 1105927) (lf 1105927)) (node (lf 56628540137507) (lf 8855446060660679245876) (lf 56628540137507) (lf 56628540137507)) (node (lf 7449731143) (lf 134699570216972) (lf 7449731143) (lf 7449731143)) (node (lf 202317723664432) (lf 122058139484230) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 1187981) (lf 1117010364392734806) (lf 1187981) (lf 1187981)) (node (lf 97318390243469) (lf 131955086458956) (lf 97318390243469) (lf 97318390243469)) (node (lf 47834326425623) (lf 1103509463195516966) (lf 47834326425623) (lf 47834326425623)) (lf 2105581)) (node (node (lf 48929945346069) (lf 8043744270026546003992) (lf 48929945346069) (lf 48929945346069)) (node (lf 1098979476296319140) (lf 1035940072937799756) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610245099727) (lf 8191029983444245594120) (lf 122610245099727) (lf 122610245099727)) (lf 3211553)) (node (node (lf 10805829783) (lf 8486484153190006341676) (lf 10805829783) (lf 10805829783)) (node (lf 1613893) (lf 1117010363788755030) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846502) (lf 720658408449245206) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3277145))) (node (node (node (lf 1187977) (lf 98965107228724) (lf 1187977) (lf 1187977)) (node (lf 11879637157) (lf 1116991672091082804) (lf 11879637157) (lf 11879637157)) (node (lf 1679505) (lf 1103512760522489876) (lf 1679505) (lf 1679505)) (node (lf 679987) (lf 1044942872669519940) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 125352782102539) (lf 12013723795) (lf 12013723795)) (node (lf 4228243495) (lf 14362165334) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769431) (lf 1103503966308384816) (lf 66526963769431) (lf 66526963769431)) (lf 3187075)) (node (node (lf 88520954912905) (lf 8855464059666025971736) (lf 88520954912905) (lf 88520954912905)) (node (lf 101717107859607) (lf 981901274113589332) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321377) (lf 6272559594774731063308) (lf 15101321377) (lf 15101321377)) (lf 3260715)) (node (node (lf 10805829785) (lf 1080958477025542188) (lf 10805829785) (lf 10805829785)) (node (lf 15369543813) (lf 9150612004428334268512) (lf 15369543813) (lf 15369543813)) (node (lf 16712016103) (lf 82469278236694) (lf 16712016103) (lf 16712016103)) (lf 3391845)))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 8486421107193269551156) (lf 11476983971) (lf 11476983971)) (node (lf 120410416455883) (lf 1117019159881777254) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177957) (lf 101166076330020) (lf 16175177957) (lf 16175177957))) (node (node (lf 647185) (lf 15436144742) (lf 647185) (lf 647185)) (node (lf 1044936280432230564) (lf 9150539923744552026166) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14430134467) (lf 134702523744288) (lf 14430134467) (lf 14430134467)) (lf 8121147479)) (node (node (lf 117108257235077) (lf 8855247886883911794712) (lf 117108257235077) (lf 117108257235077)) (node (lf 132503030849709) (lf 136354743648356) (lf 132503030849709) (lf 132503030849709)) (node (lf 999920078253867210) (lf 134703328460868) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244301)) (node (node (lf 14698143899) (lf 819749698637578284) (lf 14698143899) (lf 14698143899)) (node (lf 12819259563) (lf 1117009263874359380) (lf 12819259563) (lf 12819259563)) (node (lf 57731139018789) (lf 6272613637970259607564) (lf 57731139018789) (lf 57731139018789)) (lf 3195205))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 12148121765) (lf 9150548929844295155764) (lf 12148121765) (lf 12148121765)) (node (lf 13758980237) (lf 134699301928968) (lf 13758980237) (lf 13758980237)) (node (lf 132507192058031) (lf 8781505954281794551846) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695919) (lf 112157300195339) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 1116992771199942710) (lf 1417261) (lf 1417261)) (node (lf 1098999269653364932) (lf 134701180977188) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 206716307161192)) (node (node (lf 118208171548823) (lf 7822338305145354944536) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282388643) (lf 8043744298613848326220) (lf 12282388643) (lf 12282388643)) (node (lf 53332690034775) (lf 1103512765488545886) (lf 53332690034775) (lf 53332690034775)) (lf 3277079)) (node (node (lf 1302559) (lf 8265096202707324796972) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 1008923972731666518) (lf 12819292319) (lf 12819292319)) (node (lf 56631493189671) (lf 720657310145576980) (lf 56631493189671) (lf 56631493189671)) (lf 3375445))) (node (node (node (lf 581639) (lf 94567060553772) (lf 581639) (lf 581639)) (node (lf 10847144912192639614982) (lf 8855464075059188760628) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1958095) (lf 1103512759985618956) (lf 1958095) (lf 1958095)) (node (lf 17248952559) (lf 122058139484248) (lf 17248952559) (lf 17248952559))) (node (node (lf 1319057) (lf 1008926169741606923) (lf 1319057) (lf 1319057)) (node (lf 1062946280693907620) (lf 119860995244116) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 103367511405016791359471638) (lf 1103489672254357546) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1941725)) (node (node (lf 18143619751945) (lf 8855401009271242670104) (lf 18143619751945) (lf 18143619751945)) (node (lf 1499191) (lf 1080976069211586636) (lf 1499191) (lf 1499191)) (node (lf 1008928926708973726) (lf 720650713075810312) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3359011)) (node (node (lf 12819095707) (lf 981879285223211052) (lf 12819095707) (lf 12819095707)) (node (lf 11953940565910645915652) (lf 9150593986731289870426) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642343) (lf 828752501456273430) (lf 66528037642343) (lf 66528037642343)) (lf 3440987))) (node (node (node (lf 352267) (lf 963870384875814966) (lf 352267) (lf 352267)) (node (lf 12416589991) (lf 119858981978166) (lf 12416589991) (lf 12416589991)) (node (lf 1974497) (lf 134702523662358) (lf 1974497) (lf 1974497)) (node (lf 2007251) (lf 130849266401350) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 6641602569237720039448) (lf 1220629) (lf 1220629)) (node (lf 11879702695) (lf 123159932829786) (lf 11879702695) (lf 11879702695)) (node (lf 53332287332377) (lf 134703329247300) (lf 53332287332377) (lf 53332287332377)) (lf 3260675)) (node (node (lf 6789122479188201341064) (lf 9150620972045170425880) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653869361651925158) (lf 8412724220483030745172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1153045214564941984) (lf 7231790286609372577804) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3260721)) (node (node (lf 15100813465) (lf 7896026217641687826484) (lf 15100813465) (lf 15100813465)) (node (lf 125908377182341) (lf 9150666047623862812768) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175145189) (lf 999881586957287446) (lf 16175145189) (lf 16175145189)) (lf 3408231))))))
set_option maxRecDepth 524288 in
private def p36983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15d27fdc06303ae05c40a34ff98d621b2a3bdc2ed019e0c523b9c77b0ee53e460e5805d06ce3e426e4c5771b9101c606680709fef15842b18ff5893a14923cbc7e90f2d3fce2a289c68e9720dc3a54ff180f60324166803b01093fbe01484009fdb03bc0164feb80ca075c1bb81469fd3075c0604fe7805610027f2c13901f93f8e09f84ea8e570c24325425d80ba0972055c72b01553f86073818c9fbf03847eec45d01813f6e19080c09fb3116c2164fd7864603027eac27f07013f4e3d2870e9fa305cc1c34fcf8e9a1e9a7e6c38f06fd3f2e2fc85d29f9303840604f4d9e9a02aa793c2f11e4d3f1e0b281f08f67038439447a990721eca394c2fd01810c9e19380c08e4b02ac3928729106e20a438787a900d600242024fad81561c94394883710521c3c3d48fad08093f1603282ff01813dc67b881f49f870d9c3b64fc188ee03027dfc03101113ef6066844f0df93eee06684550b7a1bf27dcc0d705c93ede02c800900d51cbe39780aa9f5f01647d74fb58be217327d9c05902b204ca37ec0590df93e2e0ac8f8a9f631c9405547138e2620a43be831a9f5f02ac39288370e1e01b2794cf2904b93eb6004806c904320ec41086789f4301647d04fab9ede1df27d4c81b00e13e9e0ac8fa581963e8e02c80709f4300d40344f5582b2032c175876c9e7316d4325476d80b23d543f4876d04b600440038f389eab016438b87411ea93d367a682608f2b20443ca4f9f8e7a1d3a3d0c8290f413e7610c82e09f3703b47b947af8f321eba393c72701553d060558f4103193e661f28eba9f2f3dc40f74f9580b20314042806b1f273dbc38f4f9181d204c27c7c48f0a7e145a7c6c53f17f10ab603f82ac9f17016406581c303de04c47c4c73d0eb13c5e24685011e2d1c2e38587c68fdf1fbc2b64f878d361afa7c2c8410fbb20ec3ee482f906220ba396c72d01553e0e3e887f3108d1f0641d87c09f03035c0604f7f8d4a15143744f7d8bba3aca7bdc447012d20f641f883d1e211cce39988390e213de622f80c09eef11942b04f758be6174a7b9c06303c60dcc0a34771906e1dc23b4c8290ed13dc63ac8f6f90521c4a7b6c15903dd3d3e02d80ab1e9e04da7b5c7730ef60c6238ec8390e393da6305866c9ecf3a843fa4f658b463cc633c8f310fe93d6e3b38f5790721dca7a6cf4d0ed13d2e02e8f5a8ecb18c47ab4705809a025a380c7af01561c1439746f78eca1db437b87010e1e1eb47a54f638e5202aa37ec0ab0e4a1ca437b86fd0e1e1ea47a5cf4b00d93d8641487a89ebf1db43f487ac9ebb11842b24f5b841a09727acc3c909b210327abc9e913de18dc4fb4f5580d200140984f53810a0c5438e877b90721dea7a8c45b01811cf6414873c9e9f1cf47a6c8290e511e0638087809e9700242034739906e1ce27a4c05b006a032c0ac8f4780d2206e055881b0e1d1d4640887509e6b3cd43b24f45839204c27a1c8370ec91d3641c874c8f4b20dc3d24f418e9a20e43934f3f819e3cf60f780ab10361d5279dc0ed028d1cfe39f88110ed53ce609880691e6f1ce479ac8370e1d3cce41c87329e6320fc40f4f2f887e10a2796c7010ed93cae420880990762022794c76d01561c043964f27841a096a792c31501561de440dc8370e491c26384881a9e471a6c3738ea39d461af2753c69b1d4d3c862fb85ce9e3f1a541f68537097d3c7634a86ce9e370884111868e9e331a442fa86ca9e2f12cc78ac7c70d821c2e38588348e1b1c3441e4f1382820e0a788c69b0dd11e1e41d87869e1f1a5c787470d8e1a20ac3604f0f866a0d62786c0bf0ac517be34886ed0bdd3c2e34d86c09e131a441c9860d0da13c1e10d802c9e0b1f0c2594f018d2212547804f038d4e1ba21ccc11b07313c0609284c08f1720fc3c543998d220cdc1cc83589dff15ac77ec7c110761fb277dc1fd1ded3be60f58ef7823a06da77ac48f0a2d3bce34a84950a7204742604ef1825a0daa411c8230cf11f0e41887c28e8f1c2c3a34eef8f7e1f6e41f87da8bdf17bc365478f8d22181c36547078e0e1e3c1b54eed8f7e1f2e41f87ca9dd70ea41d5834305793ba629d808d040206e2773c6ad09f23b9609684dc9dc70c1415e4ee18d0619f437786ca9dbf1b94328883d107e205276ec56b0fdf20bc41887ee9db71a4c2d586df097d3b6624584b09daf0ea41d68219169f0c1c15e4b4d969a2d3c2ed85e116a92d3e5ae85dd16a52d365a88b4f0bbe2d32369c6ef0da50006003800105d6097418c8ed58eca20dc3bc4ed38f563b46408873e9d9f0cdc1ab4ecd83b61582765c0b90059086e10d821d0d1d3b2623280c09b9b1a0c34484e89b9311747644dbb9b9a36ec2698dc89d93076c2ae4ec78d5e1b42762c6910da53b0e06e832a89db0c0c32444e789da1a1427345758afa15ec37045738aea15cc3704ebf8d2e091c2d9455f87963afa2adc55f017a156a760c45d0ac13afe21d8ebd88b6109275dc251047a00b275cc6a10a061b0275bc53b0dc13ad620c86189d671afc2d18eb1905a1fde41d87f69d5f09bc1c14ead8832146a755c0f301f606da754c46d09020302753c6bf1d4b1b9c751c82b1d4320fc41e4e9f8d3e13ec3604e9d8d0a19fc37783930d9d3a6e74d8b8509e62eea74dc4f709fa2db274cc6a10d813a5e24c849b00593a5610f830504e93a4e29f848f0a29) (ReplayFast.packedGroup 6 0x3dfc25987c31085445629a857ea2270e5c1ac5111834615fa887c11b06b1443611f8356a217046c1ca8358a21314c437051078a721302882c531097d440e34d8f16a203127429050ff8c621b9a87ec3b31efd43ee1f684c6a1f312fc34485aaa1ef125c78f50f5860e0f02879c54f084d43c624b84bea1df035c24350ed8b4243ae3f9880aa1d3025417250e78dda1b82872c0d7012d438e36586830b5943863f087bb086d437e2a0856ca1bb14ac24b84c0a1b71f043fb85a10ce612c286cc48b0f8212c286bc24d06b543562fe85aaa1a70cdc1ad5097812a425a868c52d012a433e0cd81baa19b18b437250cb8d7213ba864c6b9070142be85790b2a18f0fcc26350c58a021b02861c6f10dc1430603c8188a17f200c30d50bd892a130285dc53d1e2142e61fc85b0a16f1ae40a08380a16b1a5c37050b38c621862858c52f214d42be3f487b4a15b1f04855c54521531fb42b550a78336148276dc3f31db5429629c84bea147150428c4f059e0a1f7a850c82d0d81427e11f835aa13b048c262509b8b22163c016509989fa12cc07f9097837a42560f58570864f0c7c1935093840207e40605091824a0d6a847c11d098142361238356a1171eec3f05089866e0e9a843c309210b086415e5083810201fc83c5081905e202a83fcf8f20fb1f7c83dc82f0d81121622e8485018141e62c2861aa0ef123428d507580ba1eb47b08f2d1ec6003412e50738102114c3d850718a5a1492837c3c920db101c835cfd300d941a60ed80df1fb9419e02d84d9103e3b4c09b5065806e418e066806ca0c314d40de505f806e101c82ecfd300d5416e22f8644a0b3155c24e851ea0af18a42255055816602c43234757810a1d5c0f85053838a01a2828c38f029d413e0e7836702613dae16082091ed541360eb8202a097076410150498cc20caa823c5390dc14116180832a9e8301fc1798f409e6b3cd412e504386ce3e4439f825aa0830d9c0728f270e7e04c281fc00500dd40f624a84be9f770b647dd503b8ff21f7c28a5039840e3e8481bcf3504b540d603181e3018140ce2bb8202a06301ac817cf93010d3fa60f281468cd7018c7f446658cd61994370502d818a00c4035502b85ea3d8a814c3c1067a0eb2813c30103ce3f7a812c1e71d91408e24a8f1ea0430f14202501f81da053a800c1e300c640023abc71d0ead40762328fbc9d930c3c764501b8e1e01b280cc73f04c51bfe09986679da21bfa331c6670cc61b8280bc0b1015e0f0280ac2db0dc13e262b484d103e23e24099501389b204da118c59f0461404608982350059403e2578108a01b079c7a6500b858a00c404250098e1e1d2c0c6500780da3cd47934ff9806a01b27f5cf2d0e2e3e8a7dfc6970d220e727dec30f0c913eee22480969f67078c07681469f63160c7594f95807202127b5c2e91ed60aba7bdc7d10cf13d7e39c8f449eb31c3c7d14f5581ae3dea7a9cf3700d50f3e1e783cd0d1d3d3618783c09e931bb47624f298fe215aa41bc0c900760b3441b483f870a052241dcf2d0e2e01b241cc1511f450e1635c837e86fb0df434383848f2b09843bbcf5f080d0ee63bb8795077101c602c8070906f01ec7a9483180ba3ca2414c05d1e99209e0408fbc904b0bac7dd46f780be1bda411c1c31e910c6e176831a903f11447ac481d80f63e52409c1c31f6520460e18f54901b01ec7df406d80b201b2037c05900dd01ae02c806a831b01f40c6425b80ba096a044c07b01110abe03f82ae832301f40c8440980be1022203c05f080d021603d8084883b020420e440580be1012206c05f0819102e02f840a84bf017412f426380ba098a130c05d04c104de02d81368267016c099413580b604d2098c05b0261106e040841a810f01ec04342b380fe0aca158c07f0561063e03e818e900f1a447fc480582e63faa3fcc83110451f3e41887ce8fe720c43fc47b790761eda37dc8290df51f5641487d48ec320a43b0473590521cd23d8c8371f611bd641b86f48f3720dc3d847498f361d223f8c7f30fe11f8e3f987e28fa31fcc3e847c78fe61f1a3dec7f30f79200e40e880c9003207440047bb903a1eea3fdc81d0ff51d7e41f875e842b20fc10a47e9907e201a3ccc79910091f663cc87d88f471e643d143338fd20cca3f3c7e910251f5e3f488028e072044381479f90221f9a3c9c8110fad1d6e408875a8df320e437c479190721e7a33cc8270cf11e0e41286788ebf207c33c43b18f220ec2381c79307610cce3c18332842b1d7c10a40178e06005a37fc6ff002d1bee37d80168df31be400b46f58dea005a034c0cb00b201a2793c05d1e4d3d16074805b1e893bee29c8efa9fc307047f050058d5e3c62780c5391e013c763588f1ca0071bb43c746d38d221b4a763c6911d8d16b634985ac86b71a5c1ad427580ca09d2365c6910d95130634a84c0828f018c0a3414d80c605320a7c063029d052e031814a8293018c0a445ab8d2616aa2d9c6930b6516be34985ae8b631a4c2d844c78d2a131a261c695098512fe34a84be898b1a5426243598d2e0d621aec69706b90d5e34b83568d9b1a4436646d18d221b42367c6910d9d3e6e0b78f9a8bdf1abc2f74ecf8d2e3b3a74ac0651d2940061878f789f2f018c0eb8173028d01a67cb80689e77075c031816b1e753f8603e8fe09fff1bcc3704ffd8892)) (q (ReplayFast.packedGroup 6 0x3b2603080d11d914a2e10382f704b54a2624b8520a50f16540164ea38d363a8c3724ee3843e3b8a942c4610a3a15827b9c0f51ee54a0e29a92818de2490a93fc01f0796480419a920a86f717442e6837b0d6a053a321c21704e9190632080bf0c853e7e7cf8190a4fb13d427c84fb170d47c634e858323e21afa469c8d3119213dc46248d389fa13cc469527b8b061774915d23d0d7d215642a806309e213f442988572456139a906c5c1241949e637786e0a4ef19fc33d84eea4eb12342585273891212c2938c70d0dc949be286855ca4db0744935c4d90265495e0e180cb24ad49a603f820d0df1499e35c8386a4cb14e485e410980720422931c1090e6a1d3a930c431010d497e34484c4a4bb019492dc6b50ba549661b38810a4af05647b8cf7100d54956387806a81130b34044525390661b0a928c20704b5170e31a85c2a49f018c6e6524d8d1a492e34384eea4931a7c3605247841a20c27a5c2f11e95491641e8f86a487188c370524183364842108cf711f41083e108820f0ebd48fe35e923d8ebe20aa91dc58d0b5948e6344868309d5175617b8fc28ba3175434185d0a46f198c33282a4a46b1a6c3725215840e48523f7c7ef0d8523d61e4841a90c7218c43a822d11e948ce3f8856c9c9702d405681510406392a836c015000e41b20bfc1eb02fd48c63c88710a0bf160c2d04e4b80c601847254e838c4e1b82720c12d1bfd381608284b89bf31acc1c6921e9bcb0f1482f4ddb9f560c62425d22b109535ae05c80b500c6158c74185609ad30ecc1c348d580c6214624a84ea909701944288e4300c637fc9178d5711aa02dc05a80ad1ad2080c70c81590722212c1b383c11ce1214691788d51ad60e6c6ab8063016a02b41018ddb0196059442a84f110a2018c6fc80651bca1aec05c80ad00c218347d184151c0a1c5c1f685bd0fae121c32685e49ad748bc2698d5702ba23546b48391016a019472080b710960d9c1e08e6a9ad30e6c46a4d5780c601846b58d5709a635a2917c06309ce223246ad22b00c6139c0328e5f1cae37b471a84d3245a1abc46a85bd0c1a3992916c60d0da148ae05c80b500c6158c2b086b11d0712742754d4f9aca056c6a74e4b9b7a392c6a4806300c23a060a98d4e9c97018c6de80611ab536f66de815902be36da6decdbd02aa374a724ce811c9239042dc8e4a9d0348ac74085bb1d0548ae2de85c11d21449e89387eaa4531ba4794cf29108d489e297819b036d489629786e0a4471374910ceed0961487e0328063066a0e0a90ec065243716342e952198916485c7768ee6a42f04148904fb79f6e101290ac2eb10611bde37b825ca4271a243468228a4230cf41d4520f840e483617c825ca41742940945209880e02a412e5207816602c4325520587961092901c511032104de0e480e9026d480624f91ff87a61a3a8fec16b029147ee0e78136a0b314b420f9058a3f345bc75451f788c60f4c21351f590061f828f9c149070d47c641687f70b4147be34e86bca3db12548f5c6b90d1d1b3e35983910d9d19d633a8350a3d316142d0438b87163c3a8f3c1d9229147962a091e50ce619c430a8f2b0dc947962a0913123b1478e34d86bca3c31b7c0dc81b70092025a8e4c58d2391477e3de87fca3bb1ae427250ed8b0a43b430a51db8676045c1ad51d98a8214528ebc62f0b0e18528eac629012a0b828e9c3e507ee00b28e8c39500f206127f7c01b1fdd473e7138e310c2638e28e6c7f310313cd679a806ca39701e415351c98bd616aa8e3c0ff0965471630486cca38701e40c351c19d421b9a8dfc3d9237b19e48ddc7c7096146e620c8e92a36f01e48dac5f9082946ce07f81baa3631ad427551af8a6242f28d6c5850b4546ae345835aa3531a8478b51a7883218528d2c4190a29468e27f91a1891a12ca778c6ad1de1467e24584f50965467620c861aa337125c2925199908e1fc42b75197806241be227906e8e0f1c1c42151958a82145a8c9c03100d63e4c40651918d621b3a8c7c7f91085463611282270d1d462e36a834323131a3c11383aca30f158c0578486a30b0384243518380ba081c37a5181810211443d8517f85ee074c7b1517d81aa0b4404b517b8d461b9a8bcc0dd228545de06e917583b6030241ec83d105545ce2468516a2e33ac435f5159a2b20e7419b81d9040615dc0ec9171017e0f028b8d16f03b245241d681971f2e139a8b7c06309cd45b624e90a6a2d716142d351699d2a0a828b3d0810c2d459632991638e1220ca8b0c82d0f8212ca8acc1d922b1457e82e8404a2bb36140ae8d6ca2b73e1428b51598406455e37791558d62452a8a9c2c1055945462e0840aa29f013c094514d8dde452e30686ca831b0724074818ca01f00fc8075149860e0302399c4af0e6601aa8a3c0e501d235ba399c7330211451622480970c46121a8a1c1d9018145060e4818d1f3e04ca89fc053005944f62c986b70d1d1dce17483150ee60ab289dc2e904120b04157513988ae16e4203513783ba03d40a751358c2e44ce1d982a9074d44c63f188470fc2200c31886150cde1b92897c3a120510b6616c912d81aa025a895c53b012a06f2894d1210a8a1efc893cea10dc9449631a8edea247160c2d15121891613c425951178916445a7b2c5831ec9447e278911d8a8a3dfc88dc56d22331fc4423511789e2) (q (ReplayFast.packedGroup 6 0x17d49948a638d121732528c49f005929160828f169463186c2c28b2094531614957861a940315b425981eb01fe44aa48ec32505c917a615c82b7055228049b185e9123a28345048417267e186c2c38a2921664d3a514d34514cd24769a180950a76105c5248871146229c484b8a6f123a186622d847b26ad17a69b193430a761a4c37084170bd21bbc5148a65148a4cfc30c861b263a161c5354a458a761a4c37086ef012a21ac9af92e6945b4d7c22d842d07a64bb2500c2b70552105c5008a1514a229145318809267e205c5168a33146e28d42f0910294c7186c2c28a632166297a522ca45149a292c527933d8bc242cc88187e91029294629d84170d221b843778a29141a4cfc30d858514a24cf452f533f812a14ec20b880f0fc641dc0c5845b085a0094014801f217d440e3188650923b06ec0dc80ff03fe440c48e50bf837606e4094909981be07dc0604a01856e0aa499f9369141211e429d90e7012a105c500848d217e426434d935b14a2161430d880b101e1fe43f1832d20ee14540c58547037606e41d48a3b01fe076488183c1268e245a84cc53b14c6296c2c2861b1016203c3e19098a17f298453b90bf14b1280629d90e7082e29145268a43149e161427e861b101620bc8f18e990bb217745008a4704de17429b4c0950a76118c216802508fa197c06086e103261a040dc81d907514cfe524933f14614d9e0fe8128a12f425c2f48a64a6c714ec34986e1012a1bc49b183e926be4d9605c842ca6c71a4c29d866308b616ac9b0c3d30859425e524909714614d7629d935ca6bf14ec1f483fd085a00b405980bd032e06ec0dc810d04054d7641688350f8242663f89098a6b7123429d91d90fbe1f743e187ed21314d663f188470dc94cfe29d841721ce11e484bca6f14e214ec52a84fd23b24cfc3ee80ff0fda425a9abc19301814d5635a84e4a457161c34e922aa6a712dc995c7c70ff928a6514932b14614d4634e92af23ad41f634d84fd20fa47629a7d34514d54d362ef934ba65a4be697c8842a693128401653478282139a8f7c5df23dd4cd6344868309c94bee35186370c3a4cd440183b325f54cd624685870d461874405880f0ff21f8c196933520ed4d161f791c88cef19dc259534388c6191a9a0c82d0d7d4cfe8ec848d09fa3c12995d32b146d4cf652291e514c54cee52691e514ed42fe85f91d8a67320b4361533787664cd60c583a88bd317a42c69322a667062c1d987f9065a0ea2998c809265f205c3284a6594aa29b45388a31149229942a091d91f0a4cb635186350dc94cae51991e514552e565ca8b9ca6531ac42725327877e0e02992c2a5059e0a8a991c6af0b992e5631a8b94a64318c431b8b96a63f15042a28b62a63b18c431b8a66a3b312348ec531b805a0d1498cc4a10d1d3bbe24690771dde12c298bc547176d4c560a190caa1cf1a4487350bf8b0a42fc3f053139e2a12e2988c4fd09714c3e9508186a1a30254296841f08420adc0cd82b921a245b40dc852101e647f4342868d07520764987801900ca4c2c094530f805a45e402782e4a61b02ec101530b878205e41c153098c5e2e6a41ec83d0d8118762c386370c393a8e31885e11d45196e395865b0ba54c1e3e3883523c54c161f785b0a60717b42d653018c623c8a97fc70d1efd4bf640192fb908a1b9a97cc82f1f0d4bde1a78eb2a5eb18d48bd52f383aa0302978c5ff0b594bbe2de8ea2a5db090c2d852eb905a478a974d08123dd4b9e30092e5848616ca875d0eb0b454b8e34d8eb2a5c320b435e52df8bf2174296ec5ff0b654b6e03c8180a5b313dc4a452d78612191a96ac4fd09e228fa969ca19142a284450d91e30b0a420430d52d189fa13fc4904757818e1d5a808c24520213e260e38f889e83072c7a051f18bba47c22e1c6a30b8545fe02e917e9f8f032c7e351298d4a44a28c3c45d230d419e0e89066a083073c820504385ee410a949c69f2525042606e904c8113039c084403b80760222934c05d24d1479631891e4a407073490151ed8d2a47b28a2c0d7228944560ff9114a2a3115c8a85179860245e28a0c0e922810c6e067831a903f017c40f52b98a5e4ae295dc52b25754a160f09284a3fb075c8fe52cf8bb6448a8b6c52f22d93eee06b8fba901b0314406438b82360e2a966d2c52586025a853c429084e0f4485352c3803a007c47bc2bd017e109a479c5c10ded218643388f710c223cc96152b98336148a479d2b9010201ec313862311e61ef484152cb8dbe4b260cd92c78a421a341d64861875e2182962c0b101660af4015842691f7119418480c090c323ec311886091ef23dc43352c3875e217247bc8f711494b0695992bf8e163a7a95ec69f1e2a4aca47bd2b9010201ec1d7885d0c4e23dc3dec80f0f7a10d247bc08100fe420c85988f6a577066c94452b9875e21743148884a56f0cf41bf52b587363b12959c105233d4ac683e8e92a2bf12fc34286ca8e4b1c94001800f22bd4abe84086c0a55b1a2c2e952ab82b21752954c0cd0ded4a9e0af803320a54a9619b83a8a5470f1420452a1829a407c0c4529f85821dea94ec46320db0c2432246f7a0da1bda94dc4652533079c2b05297863a094a94ac3d922d54a4e279848b09bd4a4629884c0a51f1aa434f86a5183d250e4bb894307b22542946c3ad059e3b5a40ec0311039) (ReplayFast.packedGroup 6 0x4fce3e787de95831a6c3508ac0a7e30f4c7ec53ef846e3a5a9f6c14709dd4fae08e84c6a7d33a8487e53e78c42439a862c541218942fe22d842d07a242fa9f2c387256e0e4c0a453e38d6e165434753c98a8e15045de5097a79211d484b53e19dc60e9a9efc1a709892d3e1d68b4f0751425e215801f0056425c21e93dd8a724cf29edc3af13594f6619e91eca7af151c5da53d587ae4f129e9ceb10d794f462c882370b59179e30f858d0bce16aa9e7c4c507ae45aa9e6c6b50d1d4f2e19e83bd074d4f2695d843ca66f3a84781465b8a821f7c42190a30bd34cdc788443d887a2b9c32d86210bd21a443768eb6a78718dc9618f2b22f5196e32d93a6a7171a4419e86b30d1d17a69c585e8a5630f041d345e9887a4f0c32d85e925614f1e76e91e28bd310f431083af0bd2268a9e2d17123d14ac620b84290856118c1e98adf15da2bac570869b0a824f045728fb50d6a2b7427b92b0a5d34b0c2ee92e8a78710f450453c1a5863cac9df53ab865e46fa8ddd1bb0ff94ea62458bb08fcf1f9c3d6443d8cb610f431093a69493041425949f393b20ebc524447994e20ebc4f9443d88f2196c9d3843d21cd187624685870c6e1a8c961861d101621043fc93ab0dcd11e632d847927514e2e32d847988f24e9a30ec587091a1f74404882120ee4e2c30e51d9941a283c8ec854120fa1f8c5348847277f18dc35186e4a77b0ebc4f253bb865e428641090a0a76b0f6486d538384de4e0a9d9c48d0b0a1a6c8ec85410fbe1f843f187f91006211c196907922663c429d4d3a90cb6105c9d793b327694ee61d789b2a76f0ebc4d453b5941a286483e8a0ea7674ec41d789a920fa26ca9d8c3af134d4ebe50d93ad875e26d29d5c3b3065a0e9a9d4c65b0bd24e9e22d84288bd317a49d2c32523a94e8e3ed91d8a7170aa49c553a18cf619f42e6538b83164b1e19683ac8cb7196c3118621258d4e1e15490788faf1f5c3d652cb8a8a1b92963c6df044a4b2a7bec5830d3a3df2957c32f0d561d7a32dd38b258e4e7c9c5852d270e4e2c29690e7082e196c573916d25920aa45718ae115d62bb456e90790d3613dc957465ba58e4e2c32d939f8a5a068420f819b25921484344868d1dae0ea42d8830708820ff415e81b9011a008c8f3539d8d163b5a9cdc6b707054e6624e91dca72f16349c4c6b726f54e1e37893868cb7196c9c592c70a5a439c9b3c9b3075e286232dd2c70cb64e0432d938b0a5a068420f92c7082e4b4c0cd916d2592148415484890d1a41e41d4880b060e1f0c15e801d004602348f381b701fe0ebc25984f313494b4e1d789aa8cb74e2c963865b0de24e2232dca110a5a107c20b93870d76283c0cd92c909fa14841548ee325a61a1434485d90bba196c2e78a12811b02340dc936703754e563769390a7270c241d34fdb86523f6a9bcd37914354e46359860907221b328efc43723be169a9c7c43723be47a29b8c69d26e14b2629792c8a3ff0f448ff530b89e613f45da52c38b0e18dc30a48f78ec208ba112c8f725864b3477190a7033645b40dc80bf017a108c765852103763bac1128685025247f4985538d875e268a9c5c52f08b6429a9c4c52f270f066c9c2c6e10cfe14829c1c6b7256d4e061d789aea6ff07fc0945363891212ca47bc027005223da963d363258d4df619282dea6f709bc2e9535f864a4d7a9bcc63714254dde34f8afca5d7436c9755375a3a616aa0d0c4a5034214829b9c45b084d4dc62ee86bea6df2fdc2788bc6a6db0f6476c536b8d6a17329b4c33d22794d9634683a8a58f14bc0cd8521258e19fc25283d105721b8421386f1016602f4765808f037606e408c8202a6c714b42f492c8a6bf090c16f535d891a2c029adcb0b1d262bf29abc33d077e0e9a9a7c4f317714d0e1e880fb1d9610b299fc6b50bad4cf674b84bf09820f2c994c11500594bee2a38514a1a302f41e04fed897e13041e58feca18b15145d550bf879612fa5f0c69b20f528c63ee90a8945b00a400f81289403123404a86c589fa4d7436146198c6e2f822f4d0d10552105c23a8a010d8a17a430c8ae915da42cc405882f1f0e177c9a28ae48c332ba4571933d15d917a63628a010bd20adc84b82a9082e186451690bf14624cfc86290b30c3619bc522893ca18b2ccc34d92fb148a4d144be4a31960e28c4405882f161624bc34d90c4946342cc5854619812a425c20b9329267e41e430c90b31641186620b9079166628c434d8a450c3225da994cb0716164cf458052ed831606e2518cbf526b63042362ca010a76105c3628ae915d62b7c5768a6523ca2b82362ca01056e0aa420b8a310d8a2c2499f8b3521662cc2518ca010bd20adc154841726864bb499f8a31216641e458e52ed96122c1c5808b0b0b0a42cc4058809102e440c2ec85db16064c8c2e8868904de4ca453f8aef065e1a9c24587f8a5cf0cbc1a84a0195ce17a450082b7012a425c20b8b0525ce2c44597869b148a42fc49b52e7a6b62cba93cc69b148942fe04a861983fe14ec30c81b8945b0ae404a909714591b1629d86930dc20ae415b8095212e29949af845b085a00a400f83d107a642fc2d583a50d8a1a3a84bc02526c928065828ae7056e4d0c29d841714022c445968a658d2249e2500c48d165e15048ec87df0fc61f743e188470fda28045958b2d265a2c8c35784f115ee)))) (q (q (ReplayFast.packedGroup 6 0x26c4a3fc5ef13590fa642d862507fa0fa2a3ec3910da10fa6a1f83e8a8f710648eb5479a1ea02bc0ec91e0a1eb0eb487a83a8a8ef00740139436a8eb0fdc2d754718d1a12945a7801d286d51a63019198a887180c9f7c62507de4e729efc2fd074d0fa62d585ad07d24fba89ac817102a202475086e50dd619bc89a5199a8d22864a38885f14e2066c9ef944328d214bc349939f0a7a1bcc370947303d6286c50a8a1723324fd2a39d40f0372478405880b31dd640a49668ff6a8e351a4507546f8c621a9c3725469a8d24ee2a36c3c11dd54fae24e86b927d5510e0cd852f288551ae2308426a8d329c49ef885f273e14f49db946907664e3427e93ad1e523c42a34c52f0336510c7759467816202fc2435443a872187c2fe90d5288a0fdc1f2868d06860d1476584270a494e7e0cd852f273e148a538d44314e22832a32d41322c647baa31c83310021712538d44314e22862a30c58d26d54ffe0c593fe94e34f7ca21885f141e285450484fd14e21a2c50d93a307ae4354a3053a3a4ea281c3df8419274529c642f93df288628245389461942e476650d915f140d29c630f85fd288a062c53887df0f8649d450d8a0707ae10642f391d8a8bf04148d1545d8bfa187ca2dd445273a0d0c1a291d2a887510c9dc545984d2174aa2bc38f1e25513e30285aea8331b5c2d9421984325062a21d3df2886513aa2ac58d0b5d4b1e15492c6a8a71adc2e954518c3e16caa27c85f27195136134942c9e2b1a8478a9274a8973b743605449a8723b5c5a785b1003a1b7c0694a71a32a41dc512841914e1034e0db81bb01a6025aa23c48d1d595116a1c8ed70b59510e9d683af276e4e044d089a720fb106483e5195891a4652a20c2490b6550fe2c8858f2859459e8b386bea47b1a742c3923d23dd50f69c68a0887fb14ec312801f01220ff47ec543b9712140c4aa4369865e1a841b4486d832e064c0cd85910b1e3b2c436942ca8731a2c2c88b4ea86f04a499d543588ba158aa19c4610ac55026a1383a6a7e3151490c487790ee50b29f7c23728594f7ea06934388ea1bca927c69b0d421a7455e5131832e3b5a42fc3f310bd1c1629c811d1df61c140dd4a578b0e18bc30b4a558d421a7c4ff485f8a7243c442f4a3d8ba61734136864690bf217c29c84bf0d12180485f86d70b55287650e8a4f0a7e290250ec5450a8228e242fc539207a217a287c50f245521b62b0924e90d31064a04485f90d621a44368123022a217c346868b0686287405680b9090d287601693dd07a9217e302885f214921de05b82bc90bf1a2442f85af10e7062c76b487190e2245c27d8a3a90df28f47bf8a7490bf21ac244885f10d2049408e886d10e621dc43788718a0613dc48a486f90be21b4435812510d21224439887727be20b4344868510de21c42d74873948628ec50e8a5514b6295c43984190a8e44c2439ca43143a3ab452a487190e2487411b887290e321c48f78a12a67750741d48e8983b206da43bca7314de29345118419267521ce1248e9690e3092443993ee90df17649ef933890db14e4312886b0c0a16ac2d9868b0b1e3b5c0d38fd890d714e426348698ab6217c29c861f0bce4d0c2fe85ab0d1216442c784c5085604540918125005a3b2c05b886b10ee21a4438886d10de192c2a0863708323a229efc7dd142a281c7568a0ca687187c29c93df27e2425c85c8337047a09440928ed726861312a18d427075150be48684f913a150b6a13802d2857065c5a7542983260522a13c343068a00b2a12ca89150e475c54254238d421a7c53e541f840606e2a0ec1b70376034c1014fd99fb2112aa0cc2fd0579504605f855c90bf14e442f84972576066c2928461282212fa86ac61f21a950461fc940b8796109a9fac63124694fae34983430b221a3a994c4952149457e20c91e4a17f18048af485f90be4eb2560c53f14623a4a4f4cac10d81217e1f9885e93cf161c31b913522f5217e9d8885f276e42fc4f483af2702279c29c8625089612fc26386890d1a069c76b90b893d314e4a0e93b890bf42fc9db941f0a72217c4f483af13b2276c3189125207a271a892c54509ee3ca491a49e9875e4e044f3c9a10832502a470c53927d5217e85f93b7283e14e4312844b0122217c9fa88e1075e276a470c69b0a7218c4a0c94130ca217642d5858d11c24ca242fc6250d3614e42a0885f075e50444158ea1277e48d4318934513d1217e2a080910c4a1a6c1d7885f13de4ca49a285ab13ce1764892541fa7be179c9c0941f276150862a28aeea83f15041d789a1135a10649e053df8c3e14e4349844b0cc616ac2d986890d164f7c76b541d8c3e439a994c5390d1216442c793290989501631884191d6a501430a82a9076619cc1d5818b1d594e762d5939d0b65506e24484bea83320644179410a82f45947c3541587664f92a09c6350bbe1942a08c6bf0bb243e285fd0bf08c24a142b0940f8176079c77553458c4a4d12a06c6930c4a3ada85fc539257642faa05d1e513615026247854722621452a03c5470dc9146e0c5851aa5f7123c97d53e58d660cf41d383a91dc6064c0cb93e4a80b18c430a866f0dcd023604680c0a367020c8d954038bee3b1aa00c0ff27ff07ac0db53fd8c061b429cfc52f25920894312939ea7f71f7c3e78ee6a7f30f2c21553f7875e27ba9fac3af13b1) (ReplayFast.packedGroup 6 0x6dca0e80bb03b23baa253c53b094e3b5c7cc8f1f28c9273e97e87658b0a185a253cb4f004e1a141d68ee3094e02f487a814907220e0a253c53b267611dc5a7802b004e129c3429003097604941d483b3075a089c77182a91dae08f496b8f21280a4fec80185850c1a38949d683af139e210440487650c2d273e7bf89cf25ea272a712c55b143a286c98e8e791c4a167c748508d82d613aa784d189169d11de297819b0d2211dc78486b122da12742ab8525084e13ac014801f24020f2c0698337241605ac87281b89e1314bc0cd90710d1a125c5a783ad07523c2400e8023060e0e64560cac1044b14bc0cd82250a4541c6297819b21621494a0794329e1314bc0cd83ad1dae51948468ecf281e0e3487a447788ee41c43598f08a0e3066c297847728e24494358916d093a15646b5907121ea1084a135471823202440dd512588ee14bc0cd949f0d1a43d40fb940f037210fc29144778a5e066c89294711e3e42c4a32940f068a217c23b8202a8e3125ca38549f833641c4858841f281e158aa46c3af1361521e19b9113824a444aa3bc59328594fae9f58adea1f714ec09290faa24b0cdc0cd9124a8e705bc0b981b6a8d30fb44705465a8ee2d3aa26c01d004e04a2a22d3f309b93f062338fc0a88741dca1fd1f50c2950e624685170fbe1f0c982848d096650de07f9112a83f08f4a02519b8a72066c8cd540d883210caa02d2d314214ff69d88a0ca7f74e0450a538783364cea777c41907b249d477787c50316200c9c383aca59b08b496653ef93420ebc50353eb94f624ac56e939f891e4e7a9a8cb4f075a009c9a853a394f22b2c9cfc53f27f63e3a9cec7db0fe94d4601584a723194b361ec92950ffa1f1c25892c589162bba8d4caf3286e2a0a892ced71f330e5c76748ed803a009ca43485f836e06e41f4c049025108f647683e910be08f45044ac1a1ca41a40dc48ed9f3208f41f48a0e847b08f40cd9439066e3b5c560823d066e066c4768ed706b6046c1d68b4f0a5e1a4c89286f30dc24234a07947321ea080c9f591998166158a846c52f0a46429c96692c5017a507a7ccc23d03363e648cc94431f3208f48cc819b0a5e217c9cf940f211a43d43468687068a149423084270ac6007c069812909d605bc9fe508da8d24fba7ccd08d047a3e648d4530589fe13c449651a9866e066c76b835b01fe4a941d6830707662d3c8928b35222e2bec8b693eb281e0f02892d2a5066e0eb41838ed71d9e0e341e08601015e07648f09444a11b08f40cd83371dae50e4560507fa22e2bea7ccc6bb23323e6411e4ea59d4a1b027ccc19b066e3b5c1ad80ff169e23b495283b31f322ccc88b8af922da15649f590f49f3350e419b8ed706b603fc27e86050b5e0f5c98887c7106a47bc360869f0d364e72560c625260929c620b91d691f31a7c83f48ed8c3e17f4a2248eb950246a449848dd8c02201a45cc0f9029522d606f820310ef02f4243486d87660aa4844461d8c0a526a2f3d3f31d2508f611e847510da08f62f3823d0d7629c419b825110be22d42fe861f1f3251140118025119223c445c88dd11da062c43b869b0832511c30e87df11d641ec2c6925d11a522d62f38aff0bce2c5c2f38b110bce217c57085e7047a1aec53883371626442c34d88b520f6230e2808930916b1f7c4058843280a2b3a2f3c5e708ea179c436d40d047a1aec37945e7847a1aec538885f0bce2cbc582949315cd179e42f823d0d7629c419b825110da17f430f8f99288a008c012818b10ee42241d9888f116a230c467841909fa511c77787df07ae41ec2f3869d11f122d62a094931e2222d442084190fba428a436c85f047a1aec538886d160e2c2c3188adf09fa0cdc128869328ca4494577888f16061ad4a1f85eb211921b642f823d0d7629c44368aed16662b6c27e841926a22b049d1944d0bd62ca2a2ec3372215513627e9351273b0cdc128869311622ca457e86b5211b1a3c2e9849f289921b6a498ae9291a479211ec23d165a42341f48a14847b08f44368b089bf303fc1ad486d87d24234506423d847a2c541f4908d141d0ff65188514847b0fa46fc83ef281a0ff431293430c024e742d585b3032e064c2c7886d287e08f450e884a9bf337e459a83e9211a286a9d1c33704a250e443688d9287d37e66fc8a7127462cc42fe88ab1f314e8e6fc91e508322b626fcc3e910be42345048df90d0e47648018a169bf318046fc84f123b2285c3768807141537e62a093a31bf20f5c42093bf23b2284c2f38a16a11b0cdc8464f99866e0944a1f861f28ba43547cc85aca93b1184214508d872e42327ccc1971f31526e12385aea933127c34754978c62505aa4ac18b2329524e2a0869b09fa41ec3ef8843232a3c44a48c18b07664a92a47c18b288d523620c8ac8a8933ccc3d34df9891a1f043ee84b1096646541eb80ff0316512211ec23d1d7637e4a45c02d10ee02dc1e0908884a30484128835aa9130e5c36643e9868e0fa2a43c12901a5521677f9274a8e3066c2979470a907034ca40c04d0375516e24794378a7e3b9a1f4d19910be51a41f4819b273e14f4a07884b27de43d4343945b0dae1b2a9f7c19b233214bc42f939f27de50e419e86b327162d3ca2284a5003a1b5ca39943701a605e436643e9a8d24edc8cc83af275a4e044d3854107d2268420c91e52782)) (q (ReplayFast.packedGroup 6 0x123457751c1a73a45aa845c12d211519e6356832f0cf1422ea2285168867422c2194399a3764a52048c091047a0e645864815a38220528e2c3b322250e661cc8091162146a620c94428f3f02ac3cf854a87330e6404890fca26b0cf49f092b6873348041cc51138d4a123c2a3915b0dd10e66048839921f911de013942a87330cdc88991a9066e0e6423b8091226a2b828d4c337222614ec9f3839908ee024458b8aff15e22b844988b13091a1a942a386310dca21043e087dd233e145c07f818b1c4944d6578911f09ea24c288fcaff1dde2b3a88dc33721fb4edc50750eb8a5e066c2109471284d3c86101885e9e030cbc35687f89d5f446c374487389e24db23fec53b27cd1f4688f9401222d0ff63b28f2b0dd5024611e847701221ff41fe8b0116362c84568915f13422c721fec7fd047a4b4c508823d08ee1ff4580839907fa2c845798b1d1266123c3e886ed23521acc1c691c487fb0e643fe809108ee08f41fe8b1b15a2457c58047fd812221cc3fe8eaf1e023c841d789a113613c864d08a169e034ebc2a093ef1dd626c44d78419278251fa775c3af142a282c2c284190d4a123c74987df0fc21f8c3fc8803108e0cb430d91331efd3abe3fe847727f921be07f822b06b51ff61cc887301221ff44378f011d5e26845954eaf8d620cdc7578eeb1dde13fc80189389dd726845744eaf8d622b5c376860929112686358900290df1ff41cc8873012211dc437854113422cac57b89370dda123c3e88ee727222a1a3e8c6a50a821f343e887dd108e3e3ca4886e893431ff423b809110de15041cc833710e616144d0841927823c8477590eb0d664f941c683bf06b2044c09281491d5e2b92875ca890bde2a12775c54127820cdc1cc847706be1a9c7758539024a38940c590a30fc21f8c40188470c3621b43744f21a60a3bba775c69127d62b940c586af26a126861cc892915ae1bb44d0939114f12686565848f0a820d7c77393a30fa2062c42390fd254921be1cc833715b62bf4597893d1dd61064247853f024a4d6c1ac87df071a1f3c7738a8c8ffb11dc048839910e62b345838b05272a29fc4d08f0115be0f643fe886f22d51ff649784ff07b20cdc3fe87c7286e12e24d0cb0b1cf20e644978aef09f2521c56f848b07b248847734873812211dc43989a09df719c428b49a1a75e4ff44d092f5075e4762439c09108ee480443949a19342457c4d74eeb95b62c2c597893d15da13fc777487387320ff473c8eeb10e60e6457b89371e4213e42b5818b0fd64fa4952487387320cdc8f2841915963c841cb887287fb2b6c57e8b0b165e24f424784190a7e13e41fe4091847a0244905940494db4fdc53640918a764f9c048920b231121ce439835681230244358914b1df614ec0488477241643ac48089a7135e26342c290231346041497e91a3132e1efc19e87db292a5192875d20b25ea11dc29d80911df6482c87d854121d61ac42c2863125fa0ebc4fd833d226a0b2c2ec86d1075e0e444fd52fd891a12a42a086a728de21043ee8821232a0cb40c59464a5eb0ebc50a50eba04650f2165c5850ca60b0c16590eb0ec9482e04892018d620e5c916514b873648b277dc9b51df60e64892c3af14353e661cd86d09df711dc5858b2f01224ebc19b8f0115da21bc49e83970b0a0d6407f91a30f8a1fec96785a316521764763486f84563e62048c53b27ce08f44378b1d10de08f423b809103162c8477d8399218a26ac8a58b009df72c848628af31e422c02437c091031614ec9f3847710de0e6477d91252313523450b51259cf246244d289a7224a26ba8c4ce7921f6452e1d78a0b142a44963528f8f0c624d6287dc3af14193bee77d886f8122062c29d93e708ee21bc87d9124a24f1a9431891270ad944967f989a513623c844d350fb90de02440c584770a764f9c8928e79075e3bac87d8f211415449673c8af9160e24e42478f8f0fbe1f8c3e788471dce3dfca0a8a88a1f70cdc73c853b1dd63c8457b90fb071a50e41ac812515b943ee3188e7914fa51bc42087f70fba20248ca85170eca4fac24482c7024a4f3a790c6a5091e3e3c3ef87e30f9e211c7bf86e5076618c49f28a871dce24da775ce7915de2c1449786a509f218c479486e490df02440c58477275e0cdc585893d15fa3e3c29f848f0fbe1f0c3e78ee7151a43ec1c68aed06b203fc8cf409190de02441cc941e90df024423b853b27ce1a44775847701223c84437853b27ce44941d983a9065a39e41d78997134a26c44d389af0d4e452a892c47701223c84437853b27ce44927f9c5411fe54496a4693811cf2161431886eb1082210c404876505520eb419683af132e26944d386a7091e1fe2437c3990a764f9c3488a1d224a0cf4359839327ca4d441d988e1142a0f5c36885d923d21fd4750886f0c621baa892c399143a14ec9f3912507660ea419689ff141a28544fd8a171416452e2c2946f091e463a892c399143a14ec9f39125142927fe35286a713fd44962c28a0d13f6285c50586a71e0618c424788411012208496387649e43024477dc399275d3bae19e86b307264f941d68ed726a20ef4771811d1df60cac1c181b702e20a72253c3372809024623b84a70d1a1a1c19b834501213a462a0854512ad39e62a09420812314ec712853b1e3e04a400f809107e23f6436b914a9c4b) (q (ReplayFast.packedGroup 6 0x3b7611289dd03523a662a08be18d36512a4ecc69b0bd21b020d4c1a9275d262e4d2848f2676265a41ec631279d1f3e24685e9905a20ac3ee8ea10bd2145a386c2a910121d92075c9dd01d6140c0d4870d0f8a3bcc48847c589ee282a386c9dd01d613f40d48a0881d706a450a80eb0e1a125429c8695044a27740d487cf0d361504432883d0d723c240c587c50dca4de49f19369285a048c85e47c590821f743e290a2907b3bcc488854113f63b7475c47cf8352286a3e2c4192046281a386c22513ba06a438687c48ea71a6c41e470d8a823a8c5048a171dde0cce23a8a0681d708944ee81a90e1a0d7c2c2850d143a4ebc34d8a0b1316123c8898f7f031621044218b4f10421f3c10280eb09ba0ccc3a9818c8e1b08944ee81a914aa286c505870d1efe262e1d983a90316238a47fc539131e262c29f848f1d32238c415883503161f2c3f88ee70ada3be447f49d7a4a6168a47ccf7f17c2210a3e8c4f725aa289a221c6c1105a20ac4048ea120f23c4420b853d0a4508960d4822508861ae43e88695092a3c240cd93b1092a1ae434a8f09033628323e8c443044a06a49fe808d88ee066c24e916d0a5e0ea45a785250ab2155c1de801d004600ac0468426888708944ee847711f21a6c221887f0fa23fcc4ec89c709ee1b04416882b10123a844f38f1113ae0ecc35b826f07520e1c7e69428888723e422193b113ba066c1d483b3075e3ffc905c4f709fa26f27ffc69b25fe269247cc7c510fe277c3e8c3af088706a4905935b035228340d4819b07520ecc2978a0b0fa22822112c1a9044a10f49fe422583524e740d4822527f910f60cd88f922d90896048819b0a5e41c41d483ad21ea19fca0781d90a4608940dc843d08863ffa9cec87f27f94d6e3e281a9241721fc50649dd812206a49dc899f812228624abd3a313b923e62ac90f490ff125c83841a990fe41fc3e281a9133d220611a82450712522a43fd10b024a0d641ad8ed70316482c440853908ee0e2443f48e389ee23e243fd0bd048a08d44ab88e311f221fc8ec495789ee140c26088531d2d238e35086c1105a1f747c7888d23b12206885920b024a0d6c76b819b06b214e44ab8389024a0d6c76b819b0a7211dc11a824511021a849ad88e323b14d6e09286c1105a1fdc1ad8ed7032608ac29c847722d60f5c26284992915255e85e8956910322048ec495789ee140c4ab5359a2d610643fa87db0a31482e092835b012214e423b88ab23b3091411a91351d2e0f8c2625135846a091401641a989fa28a4a498b0509fa1a6c0d49135035217642ee84fd1452524c1c4835706b2223c8088b031d631adc13782c78b26174a0d4c4fd1452524c34d8eb125fa1af4416882b10123a844f389a709fa28a4a4982c716061d942fc863103513ac62ec85dd0bc206a627e8a2929261a6c53f910b125e2c0c5838eb9105a1fdc3e081a906b608ac94a8475159906a627e869701fe476498884b30d6a0f5c1ec8489273a2b3434781a7035218842c98fd894531a6c0cd83a91dae0ecc1ad80ff0d8220b441587c11d4212cca008f10933f2b9c4cf907f0f8a28a41c58eb10a0624aa758c69b1d6244d697e822b266d3ac62ee838b0d2e11dc4438ae50d6e0e24137835706b244d41c19011077e50840a44a299452140c9ac4a2995be29ec2a08edd26b5267e83f87c515ce066c76b835b02363b3c1d682a90d36267ca07838921e9267e297819b22da148c9058417145126564ca933b133d1f1683f87c5275e2bb4a0f8b2f15da2c2c27e933704563b5c0c588f915fa3ac435c88b10bb21774594826f046a0914a3b85d2a83f2cbc58584fd1dde2a3456d86a1283e08ac97e85e108ea2ccaa15c3c1061e0c2c2e8541f86b603fc08d8f1712791f169d7907f15da13f43e289e98336507a3e2c19b075a0aa41d4852f20fe43d4a0781d92162148c0db8489082e03fc25987c50f8e200c41a907913d141fe11e809120fe2c7a9a8c32f0d4e1fe2846c52f03361a34343833d068a41c485885250aae1564a3680b701623c848758427003e034c04b908d037141fe048907f26cd468e35c9456a0ff024483f8b14a32b127c2c993cca0ff4d448d1809120fe465459a5421893e44f28cac09116120e2c49d84ff0a825084518c18b14624652a10c337283f3b5c99bc3891d9d41fe1c583370d2e02440cd852f254a3b5c71283b31d9e03fc1ba8f09093a41fa8d1c09126a22a2c596941f23464a94844818b05522cd42c28b090a824654a0a87e11662200c83c841908ea2b628d1d41f066e0ecc8d18ed703162cd45848541232a3e1478151a3866e0d6c07f811b166a24ec58491a30a824cdc3df541f866e066c9528ed721ea0ecc1ad940f01fe45b483fd07f16695056318946f1e56185aa00c53d27ef122485853ef8be617429f5c23d16194fa611e8091163d4f9e885896491d70cdc1ad80ff023623aa9f0c9af134e265c2c2848d26754f3e2f082caa77701e420a53a3875e2932929c7fb24a54e7619b86971e120eb43448ee30ba50b2e16588170fee20248d682c70ec93ac675886c2a6b73ae49acd10b12554d460488aeaa6771a849dd53059e021f7a97ec6bd1d633ac48d652f58a0213cc4ac52218bc21af4416886f8fee1f048d6886f0965482e28192d8a403188475b508b8d5a422a8ecc4fd0d8220b43e091210966) (ReplayFast.packedGroup 6 0x45825a4c83d22492b06075822703360ea41d98ac123112cfe35b85ce95834fec2f08449a6024eba075c22701d635a422489f315822cac7778ad6958317845608ad5165e0f649754ac1891a3bbc910869b15b527ce5858b05160e1c3631885e11e46478c1d9882d0e1a0e9a4c8c48d258911262248ae6921718c48b291e28893268c574883d15d9110e2478ee4871b11240dc40eb844e066c76b83a9075a0d5c18380eb071a0e24a3640eb83360ea41d68307011a23b44c88551077e42c43428443121620b43e080ea92171b04361869f0d421784554444395ce110c5764227844e242c4f94a39811a0cf43468535033642c429285510a9e15e421381b928da007c0588096889314d422486e093e70cdc9b349e9867a0cdc1a2868d011a14d40cd90b10a4a1544a3680b721d615dc42f49c7867a0cdc1a2868d011a14d40cd90b10a4a15442a7946d084e02c400f91e126fe034a485c08d0d0e453223cc3372879089e1138d6908f22cb41138d6908f2242c04688ed16123bbc56c490b844e35a423c8aea91db15348b64479811a14d453286ef0d621e3c31543998fee4cba113cd69044e2bac1cc8b0915b23bbc596439983360e3487a89e9011a14d40cd8b4f003a0ea41d6830700462b021c6c08d0a6a02f42a890a72571089e113818b03360e641c689f315ce11e457b848d0a8e145c3ef87c324ea0f6456a4399844e066c046853514ca18ac1c6839911da2b747778aca91db1614113818b091e23b42a3890b1dde145c3ef939514f23c04503490b921647149f2490b891e242c50448ed95da3bbc56d439987322d8c4e38b3f259a28e21ccc585011a14d4532862b0dde0e6456f939109161a945668a7f275628321cccb4913be2df452783d9091608b41cc438d811a14d4532862b0c0e0e5c3694227811a14d45328ed707522d3c1d69479044e4e2c74e88ed071a0d5a775c193281d3ba635282250dc93b7624586ad025a422c26e818b0f9a06dc3e091c695571a943538aaa9c4b18347474a558d5e29526b4c473011929563778f1894531a942a3848f22b61b924cfc0b30ac92646046819b169e3ba401180c1083e153c95c498b9e624b3a485cac915ce29ec56e8ead0b0a4c1243fc48d091e2dba165c5db0c5e0b2a3e8c47b08d20302382c96b09f62ed2253d1f51d590236048808d27d508f627b887e81d71a5c76b8f0906b612248e3408d812208f42538091047a5014046812524ca1c12046c70501d6024411e808d0fa11f16281894c811b066c24e843d011a2d3c1d686b90d2e4632382c091047a501438287c490ff140c4ad47c581d6024411e87c50fa31f44a0247c5847a02443e294048e0b21fc0758091047a04941ad8ed703161c1247fd30b11ab13dc5b347d195c62c84a498b008f8b03ac048823d15e613dc5718a2916411c1658088e315e50cce092926481d74fa4048c091223603aa048c091270203ac04883371429024604880eb06660d141a186870d1a14e446a84c1097e048c1f1802c866703ac048870512160cf419987c50fa213f49c647d1a7c2268a3e2c3af066703ac19b898d01d602443828337121643ec19984fd14110cce9d785411d46285c50493b308320cca382c337133e4232048c0911ad2242c2c280eb067a0cdc9fe83af131613dc38289d2812303ac19b833d121635a404887d114aa161419690fb0f8a282c24790a08fa326444c784f711fd02460488d6912161614075833d066e4ff41d7920b131502466b4890b01d60cdc04887d1143a4ebc7518a17131a43ec77583329ad303ac3469070933f3bcc29c833d068a0d0c34692bb033614942ac8e2528da048c05b80b1005a080c21080970371242e04893b901d60cdc4cf48eb8d6a1a3c464c593250d11de23b83a707523b8c0c991f283531654a2c40eb835203ac9db48c389e62efa0d4c1a901d643f2440c7cb1d42123c2a384dd0dd204ac6b4487f8d2a125c0cd887f1e121ae421e41a983520dd6092835906b63b5c0c9853908ee130424c8880835303ac0d48b1086ab066c1d441a981d606a487e408d811a10f20d4c8eb0352242c075847706aa0d5c887822b1dba0dd48d687f51d421fa44f388c311910dd676e86970bba2324280885506ea25b2464c69711922e041bad19522690d5688581a91216161434d80eb11d60dd41aa835b04563acc2ee85d908ee3b744618ef886eb23ac0d480eb06ea0d5c8878ed703363c421bac8eb0d2e06a4075837502a2046c1ad8ed703364f9a1bacedd06ea3c465b9850112c90dd60cd849d087a0ea45a783ad06ea463276ed2f516ca13ec4a548eb8352242c221869b01d63b7447583569dbb3b740d4890b08861a6c075835506b623ae11592fd0bc223aa77cc8c917021ad489a8279058d23ae5708b1308ea447a1aac35511d53b760d4890b088603ac57f49dd891a27362a385e891d70e244758ae088871a6c0cd852f07520eb41d982a9088527061eb941a936f13ec4b9490b81d62c5a0d4c0eb012206a452c42259f0613720d4c0eb012241fc092835b0a7223bc23b91d881d727740758edd09ee140c27e81a9075e27344858ef3138106a64ee8edd09fa140c075822503520ebc4db87049dcf178497c93f4936f2404779938c8e0b150428184f70a1a482c2ad890511c20474a3483d70e0a0f8c4db842b031610649ac834f1b95))))) (q (q (q (ReplayFast.packedGroup 6 0x189c99750f18a5643c28fec0ed23f949fe1e8927e8423032c10847778b821ddc90653e9a14202329f3c26d0b9d4f962d593d123a54f8606f8f78a79f0adc1d553c9845616a29dbc079028206129d9cdc31aca05546f553ab8a823c0a9d4c0bb017a191a9d1c1432471449687d9124a73b04e41c153918d0a1a1c07e537f8a822c0a975d427005a04340cb84a125d5034606880969b5735946d58e5d1caa03148cb53799652161c597427786fa09dc2d693698d161a0c1c0535b8e9a1c422e5c5cb0d1d4d6624684b6a67b04fc0c3532f8b2208ec2d6531f81e606ea98cc0b126192f7e028812896e74f245b98bdea60b2f3c01652ff83b206d297cc59124cd4bc6016819728614bae09d80fca59b0cf483f528f8d7252627f2c10d1fc92df69478b7ca58b076487a51018a062ce2740c54d220136f6a1789e09a9336f46ad8e811a914a1e08e90dc87d70fac24c84c4a4e31ad498c52678c3e4bc2929c11900a948fe0f383a8a3d7065c08981ba9bb312748f54dbf866e0d625d8c1dd01ea051a4e3cbb1138e2f426dcc3cb0059352e6ec8dbf1a9605646dc522181ca04ca6eccd5f1aaa057c6ec4d5f82a605546af521d8c260aba905c3d1084948061c1837f23eb078c0a44b638d1a1a2c5b1499f815e267a8f9d4330a49478e0d281a703114766187864a907f20fc1be4bcf8a5e12940cc8bcf238f51ac2924bcf8a5e2f3c290842703323b2a5bdc87f27522dea0cac1950a41470e343921d284d47060b980fca37f1adc87d868ea32b0bfc2e7515b892e2f3a8a6c38301f21a3a892c6b92631447e2d6868b0b1e16441ad911b822600b2888c339067600b287dc33f21f53d560268f549fe707940c349e3827206024efc9df1fe643f24efc9e313be14fc4e950fb868200b2752c69b1d4943ce34d92709d3b3a74a0e4b738a8a2ec2478d31f16e523a647888e90a7e2362865c8cf09e223624ddc9d71375430e35c84a106821a3a853c5391d2e00b408a84c0a14314d4861508da53615842ad81e524cd422e09e8180a0ff1ae4789507182360d727ffd1dd0d723e0e346837e96e72d942a38b729d233a444b2854712b125a64b48f238a7e258a392c05f0e493c660ca85249e2305148654ef98a6a2992078c0f101e61a3a555c69b15553bbe05980bd04053a8e0ed85629d3b076c0db4e1f8a76415a5eac6d9036d2f3e297851e96fb1a745e74ac5a5f248d24ebc9d709e6275c280892c94df151c77349f393e643fa536c1ff13e305041c791c293b713ec4a849d795ba13ec49549bd9746261c27a8bd293772bac57d84f5127526764ce84f30a0224124cec9bd09f6240a431c68d216111168429088871b270c4e884f512190dd6356848f0832151c22193f30a2903ae075838d088a023429a868d097e13044ce8375067a0d0c09183ed068a0f8c7658427131a11fc29a948d0bc2218a4cec375088a267407549b989d63fa4272499d811a14d434684bf0982048c1f18865284d2666a4e90968e1b2a1c49b812d15ed1116560844488ef4fec1eb91e88893182c7304445871a0dd4075808d0a6a1c3422289990892131c36183d7105a1fdc8f493fa88934feca46811d011a14d4361882d0fee47a41eb84bf0d0a125423b83b3089126661c6870d0bc252324cac69b0d3e2f52222c70d071a0dd4075808d0a6a11144ca85e114da11cc2c2899b0d8220b43fb89992522131c24483d7267645ac116899c9333178453686bb023a0e744cc499b8d361a8456249998b0a17843fb899907ae0f8c8b5842b045a39744ed8419137126662f084bf09124cec5444995811a03ac1c6870d088a0dd429a886390c64fea4abd137036d218e2c286c313ae20b411687f723d20f5c25f8489092a4cec4ca899b133226742a38ea28f1f17742f08a668e1b0dd49fd838d06ea286c3868a1688e30aa45be438d86ea03ac34a808d0a6a0e34378920108e21a343438343067a130408e81230f1e094c1ce8e1f10c626ec99e8e5d131a255c4f8822d14dd255e20c8956931b066c292447186ea0e3423889a126cd11c61ba9367011a0e3407586f108e24a44342878e88e31a5404686f124021b3c238939108d111c604686f10a6a15fc77584710ac90e361ba838d26cd1b3e046849703362d3c0158e9c88d307e40d190f4888b066c95d8eeb21e90e36075808d0a6a2994315838d0d1a111425f438d811a1bbc367808d0a6a299431580eb071a111481e438d811a03ac377853514ca18ac34a838d131a066c0c984690ac93b968e08eac9d3b14d495d90f30a492df620b861a871b023429a90f503f20e324c6c535222226325b1c3d5284d26ee4dd822d144528e62c2861491031a94440437586ea03aa4e3c419168d0dd619b8374931b111426344438a8e110a23cd24f0d79089e246848b175d03ae075833727f611e42c280eb067a0cdc340832d044e02344c686f12402271c51c83af27c128e650689fb140e123435091be938f023429a86810de21b8490089c693d304b46f5498d88f203ac19e83370d020cb4113808d0a6a26344f4862b14721b824c6c98d21f612341d78585142e27ec2f086a1247d11e623c80ea96930f5c20a40eb81d62b0623f808c936b0c041e0498da7c22632075c0eb23122b0411380eb136927ce8998764936b27cca1e848d27f617845a4898d136a1a6c8f192fd069e) (ReplayFast.packedGroup 6 0x25a6748896912e5535635b83869ca738dc6f783671ca5459e2c3862f0bbe459aa69c3130ff5411e34a904681e303c401650dba1b64b82a68c5f926d5533e15c83aca99b1b7c25f4917824a0ebc48b523b8c4e093491d54cb8486532631385aca98f14dc1fc84bea24b449401654c5853e0a8403c839ca47f078491f520b893a482aa61c059019a0ba405554c1868a04a2a5fc2ed106d008e0158023003a50227d5cfab1f4152f635c814109d552ee2a09234844b1a9411286e89eff122c3528f7f0a8a13c411243b98a720ee2068c04301a152e602590e49e2b13f478a51a5891e4692a5bc6310c2d52d6232877ea96718942d954b180924392a57c0ef01e6148276fc5db0c6a1a8c76f54ad86124f82a55c6dd036d2f365e6897f09ea2e62a54c2f704c13e0e3428f828f2b16f417b8794a94f1ad40d482c70059529622b88f2a94703140364efb8a823a843ed8efb0dc9528629b84c68eef115c3bb549f88ae081c3bbc3c50eed526610684570eed458e8b186568eff0c3c32341f383e61d6c3bf4d4f9a9e05940ac8deaa92b03a4099549181d20642a46c7591ec221d2034c1c302b201a2a45c5310afd3eae7d58314a91316f437b548785ee1ec2a3fc3c9089e101aa3cc45b281551de0f2814c8ee7082416087728e471e8c391522d8d660e44916546d81b24132a1bd41d2853075c0db540f81ea50a29fac04502514ece06c8202a6cb16ec907876f0f32178a9add075080e003e0079331802a20c23f3c3cb28d518ee3f3863aa60f11642b553038b1a4c0a977c6d705bd4aa631182dea51305bc8e6c0ed0295463e0f1814ca1df1f049594fb18d3a3ec26edc0cd1bb601b2129c0531fce094a865c4e509d6079424180c0a09f1bbc40350318d621b4247cc4f711f1406624584f3260e12ca1e9c6890a4214941e9946a937f463c37449038a5e439a3f2c7e5121213f4481499d9386278427f890c8fcb140c28089be871b26741c6454b8a9606443a687e4a02719448e685a09f230c4c15243b99d2e12fa156c4a109d5084e10983b905591fee2c287fb10064fd42d14f8fa6621852749c43f21dd394637786ca9c9717042dd8e589b770bac9544d578fee1f042d4834f096d23f683484e491df0adc04648e983aa037c7a848e783621b8200bc7af002d236601980e7019606449ad806a91a307442689220919f115481048cd81b601840f38fdc91830c140604875889e0f242024859886240c242bc569038e3f1a399c0330e6521560e8901290a70f1425783da909314ac944470781fe489a333ce3306ce39422b7c06525bd04c635287071efd015e05c80b50ac6224c0318061119e015c0c281310ade199c42b94371095199e27c93b28adf018c03081851c96214a098c06300c2061409888530a064eca098c06300c2061427b93b3286e397a02bc8cf017202d42b1889300ca018c42c80570d3615bc785882b1d4222342a28f7f1aae39ec7218dff1b76511417b84d711d203940e781550262083c80c456f80ae224c27b888c80af224c42c88cf017202d42b1806300c2015c333854509f213c44258d5710ae233443a818103d623842b787ed0f6e0f5c1f688c108720ebc40e466780ae224c46788d71096234486e88c509fe0e6c42a405790b2233c05c80b50ac6018c030805711ae0e6c429940f1a95015e449806500c6018402b85450d4a212c6ab8e7b1c8637fc6dd88490066135c0aa80e510ae06040f588d9119a4374473856d0fda1fac3ee8ea1041e3a4c7c78f7f0792199c7c848d989ae1a942a2856d0fda1fac3e08ea1041e3b647bf83c50cce413a42cc8cf00c6018442c818103d623641cd88fc91b3236444984f7249220d43f8857090b3236444980b5015a018c030885909f2080c6a548cf817202d42b188ef11b2233c8659365023a216497788fd10964aec46852ef91b202e405a85631126018c924883525761fc44688d5725de37fa9b2c89300c613dc27c88fd10b2212c0bc84d1099e15a46eb50cb919e23bc46c8893219613e408e8858a19723bc46c80b9016a158ca36947e919f23bc46c80ff1126018c03080210032432c467812922421f1c3e088350fda4d940c381eb28da15b29b2c8d9017202d42b180b7249223f4425839311a20f048588e1983364d92477c0ff017202d42b1889300ca018c010801928ee04a40a8888d0a8a355c42588ef1c8637fc72f81791c32032c0e185d50a8a1d4c88b88cca8ef2234a3b88d128f202e405a85631aae212c44980ad00c6047442b84f91bfe05641018e18a8ff018c6f68e5f09a6395aa3cc89309ee1a94a255477892e02e405a8563216151c6779884ca8db018c72a84d91bd5519644988ab10961ac445894598a8a223212cc2590b894e1e2979386a8af115c1038776a88b01940318e4306ce37faa1cd24301194bbe0ac856c91d3170497748d1912623a42a2854111a150de42c854510a5487e35c921ea85f48e492e5163a2c61afa90fc389243d50b634586830705406e01a91832035507e196875ea81f02d40568202a2c3458435e54018fee202489193f58eca08ac9f9c2a905bd497e313925f0b6123be26488d3119a13c44774e1f812a387a4c6c52f1319423e29c908e9d6317e475850b98c4a42e2764c1e71d9100ee064803aa22b1bbc88a4f95818e3e52740c5291d014fae29781a0a65f)) (q (ReplayFast.packedGroup 6 0x2602489c6930d2225e44b08913124225fc2c18915130e16843fa8ea129e214f49968988922b159c36e860b1a4224540de8cad0ad234f420894ff1a56310c6998b8180de24667e98874922b120ca7e820292271a444b8847f0d221a4c4bc8853130e355c40b869112c22624490897f0c6a1942429c6930cf61a4434b867f25a2214c51f8a6114b211fc4908a7314d229dc2c185a10fea3a847c048538d2e1a4c280891510a62462462c10b12ae1a4434a8697118a244c5138a350a0628ac23f8921146e28cc8658a2e918b231434886951702140c5754b8182161a5449548c5918a47e434a810b16ca24845c089570d2a1a4c5bf85830d222e1c34e92f6918b1a54a6f88c4a3f3042c4ab86910d2a11fc8fc894912a62544490894f12aa432e8658f86a3f3042c4ab867d0d221a5434b816323f249ec5b485f91a12310c1429453073949ee349869516ce1a445b78957240b0d3c7d851f9821611fc4ab86930d221a5449091f9174a2e4c5cd94eb174e3ec41d7822b138a1a7434a86db063a0b7c1549167174147e634a869115d6255c34a810b08fe24845728f8721963e1c4158ea10d2a19ec33f84e50a7a4efc5ce50cb90563a8433d867f1f034cb429e84e48b4b19ec33f8559028a13a21a6c5830d3a1afc93d882d069a1fdc2d24f319e621682490c5f91f01234e8fc80c090a71a5c348892111a617e442948d38d2e1a444908f8110a747c448d477785f20bac67d475d840e0bac12e410b80f2054446990cb01fe06040c493e7240a0a1c148829701ae103c3ae803f02151d7661c8ca3199e33bc68d80cb05d652949538d2320023432085c4af0eba30ec65d806f0e223ccc1a7810a8ebb12bc06b83c50eba10bc21f83db10a61e7403787a510ea30f23aed4e100de30b46188c2f1866081c3bb80cf188a400422f8c37090e07142b381ef0a0e1f643ae54e18e1e1c543d287932042141c2268d1d8ace121a429c70f0e221e943c888531a3621d468e4853895e214c1ed83c71a4948c6429923100dd536e2208400a40b05444ab8079188600cc03787150eb61c3c3d280ff29b65384a718d2b082a21d422392051a65538607f94e0a9b734f442b8caca7cf432c07f93e6a19701e4469815101fe19ec33f81ff2196536c27581731a0230d4019806f0e1e1e9443a8d0329f6118474954ff88c2110490254fb8dba53ea902c6dd0d261a541e5920508021474a4054fba50a06eaa76c1cf2441536ea7890cb8d2a2b740ff869115e213f457d48d388fe234a820c6dd0daa07ec5fac5550afd23f60c0829b0305235ea6f867b0cfe23f2469c9570906054403c860b08de310c019806f0e1e1ce45fa904121961a4434a80c129f6234c46b50cb837e075c9108c8ca083054436a86db064219b4184830d061e339c66b82a51a2e41040b98c8c97eb05444ab80790c16310c019806f0e2e1e0423784830c9a03fc36a86db030232b40318bf501820c8467c866d06360c3c68b4bf581fe060409f94e092af255c2ec86930d221a5c5fa8f810f8a432ca7394ed29b5539e34986910d2a2e62865d0cb0bb2539aa78c67b0cfe1392865c5d91f021f14a7b94f1090653eca6f867b0cfe02f486554fd8cf619fc0ed81d709d153eea6f846f018153dea6f94eba9d6424c0fc91f98aa647e2a75d4df0dba1b542bf85551d511f1634987c50a0253dc23f94eb12ea53e62ef8976a9ef140427e94f30bba25aa3e2c6930d2a539423f94f50bba1f145bf54f59702140c4a754eda9da29842ed8a72a9e713f4280896ca9e31a4c348869517321a4434b94ed25a22962a75d4e50bc21774a7554ef89fa14044b74b9997222e8c2ed8b98a9db1a4c34894db020a261c2ed8978a9d714044be4f81a9be1a4c33e867b0d2a19fc2e685d309d61394137830d03ca11940a3801b0052030403b84151f8210025fac5d90cfa19ec7c08bf504da174a5facf810d222fd459385d90d26539c58c94e98bc22c92a73c6810daa1b6ca734bf581fe255c9db8f810d222fd454586910d2e286403c8f8129d2176c2ec94ef29d630c42dd8c45061e53b2a75c151006601bc38a87930a1212b4a7554ef8daa1a4436d830d05fe19b459854eb92ae53a42c194eb065e1aac7c0895729d2160c33d867f10421e34a77836d025613aaa77c3b30b7a16ec69694ed8d024e4aa75c32f0d5619ec33f88210f1a0dac09584e90a7a0cbc3558691104221047818b34a9d31a443498b1ea76f0e3c9db4bf58bb21a4c2ee85df29d213f45fa847f16392fd634986810daa1b6ca738bf4a9d3176434086d50db65394a73c3210cda0c2418783a6a9cb1a4c34a94e51717177c2f08b8aa9cb1a4c34a8b8f971e17745cb54e38cf619fc22e84e49f03255ca6f80ff0cf619fc27584e5027e11747c054df8cf619fc03184eaa7cf1b740de4f81a1321b747c081bc92af1a444ab8afa976f0c8413582a492af03fca6f85010dba1a4c5db93e700f2538c0c48181071e255aa71c69329be14049f384fd29c617840ff930aa9c707fc5dd53e792b617844af4bb7a9be140427e94e3176e11fc4ac4bb783fe1764349867d0cf62ed444985dd03ee07f45db846f29b24f9c06054e389fa03fc23f92f500f25386a55818903020e3c89b54df8d2a2b72a6ec50112b5536e348869712fe041453454d98c7e4f82a6bc03f10a53a4626984d11a51) (q (ReplayFast.packedGroup 6 0x1d046bc81f52a3a350a3a0c7411b1207d46a181371ae21e546ba81bf05d6033c2088d851b0235fc2de83c526b654bc22a876f1b0e1ebc0f2840909a635b279bc36725151d060fa95111a8507d679b8d8903ea35f40ec81e303be079caa28d711ada451c6c380cb081e35fc6c080371ea649b20fad53f0e8235b40eb8d71019607946c381bf1e8a07d42b48d849e8b1d046b681d71ae2032c0ee8d6f00fa07946c387951aea0bdc02e81bf0eaa550c3d84741aa7e1e546ba836705ee3cdc6c487411e8a35c406592592072410a3a0c7411e5a1e546ba83671e6e36240df85d525160334821cd73051a35e279bc7951aea3cdc0658d7103ae07540ec8d6d1ade35f41b3953f1e8a410c76880070e2a01ba79bd2ab0f2a35d40df8d810b7a4d6c17b8d7d2a8a49ac79b8fa2aa8b07640f18d7102b235b2955c09f2556361caa1c4551b014aae3ca8d75037e07940f381db1ada4aac6be552f81521e546ba85bd08aa09846c381e503ce35b41b38d7ca5574aac6b847958f2a54fca97953aaa6f033c0668d71026e350aa97c0bb1af60a1413c8d431ae6551438b87812a9235f4a9b8d6d03ae35c494f877b1aee0afca9755379af60a14aa495431b0e551c39c95371ae207548a3926d1b015526aa387391b0249ae0df81e303be079c6b6914724d6361aaa3c70f0f2a5516038953a9e8b075c0ea8d6d1e8a35baaa1c1e703b654dc6b85541a54635faa9fcd8522ba05940eb8d70aa7b0a1c6ba440b89b2102a3cac7951a8554ee9b28d78aa7341746c45537a6ca02ec6bc8fab9a8635f417680cb22b235cc7d582bf058235dca97c21f05794d9613f8d7a8c8702a404e82e700ca0f249b285b51d2a09d43218d77004e35cc17480351af201b438787a5080a1324a908d6d09b203848128d86aa43078c0a75365813a41bc01a952e9e7303743354a5d850635e22f1cd7f078a178a09bc1370f2b0a146bd41379b0a29746ba95111b12036403084111afe117c6c083c5026e35dc8f383091afa41a43358d871ada11543ca41379aea54446c48d810b7a29742088d7f01b2018409b80bb2a423d2c3b787af2546133c8198d86826f35d410682f108be4f84834866b03b207546b68d871afa35bc26883671e7204da52ec4112a2236246ba8d8b26ca3cd452e5365aa223624327951e94bb35cc52e93648e7f0a5c6bd426385ce0bfc1808d751afa08341b3813784c61cfc09b55359ada0de46be553381b6350aa98c15102b2051c6b6515385d2454aa97cd7b04f235caa96cf351ae554ae009801502661cfc12e47ad8f561eb47688f2d0266004412e550f838a0bb43d84feb9fd641460b98d7a8f670bac1788d790f6635da7f5c141027204f47f580db20a13fae09e806302a20d7ca878d4303120ddc6ba8d81013e02a422684571b1603041848d77041a3fac12d55299af60ddc6ba513f879e44faa93c3791ae9549620385bd1b11548e2698d84aa4305f46bd551f9af2547614a8d7aaa370c24231864a86330b0418c47d786ee35ea2f1c5b914ba44e43eb85e2a48f01fc92355198b82115c7b08769080e545e00a920caa2b0be4a5254799afe47de21d94789e6b0a3c6bd400d8006003479a4fc39ada45747e1515984f235ea389c71300d941761438d7a9f6f115c6c5902523ee11f482a4775837e1dd46b88f9702e603d40a68d6f039635f480b91588eeb07040e381c51ade361c6be8bb1226e05440ba84c91a8636043ba8f611ede3eda3bac3a31aee1dd482e8d7504f209fc6b98d79293308248a9505da26e0e8c6bb8d81176205d46a184c902a241748068d8aa0bb52648a8800920b9544e9068d80aa230a6c6bd550f82ea35ea0f9c77b038a07caa86c2d71ea9542e280850316fd231631183251189542658684fd15c5541e576893d09fe140460055058c860a9a6adce131ab605746e94f6d8ab206526dac15d02c605946da49b381963db24d4c9a3135213f44d9499d8fca26720cac52f0329540e24792d0aa032b7c56491a515b953fe1e29138a9f7350469585c119ad53c60298400a32703148c954db809a1a4c34a83cb29b53f9e3498695003a3f9aa75c4d3099e322aa70cc851a4e31c47488106a9bf537c2dd85bd1a59537e66c85b919a151f691f9096a87f004c20253e7875a077c1d34f0583f615fa28ac48d1e0a1452956d2ad054941460c4905103014f4e13782a4a697122c27984b29e1f0e2478752f787e640f2968c419287e1452956c23f065549ee192866ca3f318a475b50e78d0e1a2c2e650cb891e4aba7e7c6b328f93e0614285d294bf1a1c9564a5d9ae6167c6bf479586ce1e5240fc81f12ff3f3c90146258c4a16aa4abc23f20e1248631190e6922b4f4c8f449139e3e0fb424c8fd8918b08fc16f485387b247a23c7c67d0cf64dea256c5dd12f90d363c78a5d0bbe297a12fc20704bd042e3d287d2820f255c349867b0cfe042c46284af10a604141a6810709ca256a083c34d118a255c08584af10a6041408394f112c5041e46280ff12ae042c25784ad10a60414083897f12250d3646280ff12ae042c25784ad10a6041408389130d2614f448a834d12fe256a1a6c4fd020a12b4257834d124225fe34d8d5726812486349892112e90d36349834d12d61a4c9a5847f12ed245646280ff12ae042c25784ad10a6041408389130d26258c4bd8921240a) (ReplayFast.packedGroup 6 0x7d4a9b8f2d018203e46b681c900fa062c02d80a101c600a400d87270e9a509c0c880fd0a1a03ea37ecf411af2028c6ba80f91ada0d9c37e4f4184c6362c01081f506064aac7e48f2d84c6362c07c8d6d039201f46c0805b0142113423184650e5e360c6c387af1e81267e1318d8b01f235b40e4807d1b02016c0508d792a6e3cb439787af133e118c2328d831b0e3d061e484d90809267e0fa82631b1635e42e48021133d3cb66bc85c904c6362c01081f5089a267e90380c090ab509c1d646fd8b9254dc0518d75242a03e46b6802103ea113406080db01be350c92c8d708b9354dc1318d8b014635d407c818b272235b40e48d810142038c0fa80bf061e0c246be8d7706ce172490a819108aa14346c382ad0ac9098e0518d7501f235b40e48d810142170422b885504c635e4a9b86fd06ce3d046be426390aa36040518d750b8203e46b682fd1aee548c13148559b02028c6ba85c101f235b4071802103ea215406180c108ba116c6c3881f1b0521566c08457014635d42e080f91ada072403e805b01421cb43978f2d0f5e1bf44cf8d7910aa48346a18015000e10340968f46933f03e46b680a31aea35ec6c084570392028403e805b0e5a3cb42e08289241e35ca37ecd8108ae03e46b681c9014201f40518d750b8220a2051cd8101f235b40718021004e07d405186fd018654dc6bc82ff1f8a410c7ef827508b6362c6c3835f0506360c6c485b920cd1bf60c580a3133e03e46b681c900fa36040508f451b1635ec14382851b12350c2dc86fc9e8b01f407c8d6d039202840c580a3133e36040718027061a09d41af8f4e933f360407c8021004e07d4226845708aa362c6c3830d04ea03041a080fd094a03ee250899e8147062c07c80a320ba3d12051c18b24060c2c90e80f91ada07246c080e3004207d422f93e1018235c405180db0e1e350c39c815901f5491e205900d1b0d487607c9537255635e41418f44a407480ca9c52159b0203e46b6807d0392038c0508f4faa463d3a901c18b01f235b401081f50bb23d141869203089a030406f80e101b635c46bc8d431f5705647d5520381f2062c2ec8f45061a4aac2da80f91ada072403e8d81014235ec14286fd1a853d169c890e70b9a1a2407e4f4186020c1c6bc8d772a6e491a3bad00d1af91dce8328d7e84b7418c003825a801b00344144751a6ca35d22e4c74f0ed20834159c36704b503e66c080f90566362c1868d750b920c246bb820d01420c0c6bc825d0b7a36246bd953705221dcc6b945c981f20acc6c5830d1aea017407a8d6f060635e4a9b85c9017e01f405080e300521d9c3b4874d2a3a3d8a159c2b30ece03e43ba8d7905fe35d417e8750856703d46b780f90eea35e417e8d7705fe35d410685c9017e028407180291eae1d3415981910c264cc23bac7751aea3d146a1805901ea35bc07c830b1afa0c146bb953701c648747a04f4581f21dd46ba83051aee54dc3b9827b1ae52156a9b85c1242a54b23bad21d2a6e172402e80f51ade01f40508f632a3236023a8cd77041a544a2e4c0f9016203d46b780a10042026c0e681c10396361c6b88d7d204a04dc1858d8b1a8635d4a528d8081f336043a88d8b004207d407c80c1018617246ba80f51ade02842e084570eea35c40e0935a8eeb030c09b94a51a851d4601081f501f2030442a8d7d0052476432385b51b021d446c1847d084d1d4601081f501f2030406185c91aea03d46b780a1089e4d6c0e08d71026e1bdc6a1452786e635ea07cc7510b9235d407a8d6f01f24aac6c5845d08b636046c385271b06170428887751a8603340658d791ae236142678f45175a04ec23681088eeb04dc0da4751889a21546be80a10ea235ec1b987748ea311342e48d7500ba03d46b7807d014202ac3968f630ea23cb47b092031b1636042e09517089a101aa92c3c9080d480e071846508c6480c6c3551d8322113c998c50d085a360a901d2031b054aae01081f501863de24bfd3310819215607a83b301ee0ea22e4c7d71b02311c07c80f7004e09d42e48d8b0b6a03d46b7885508ae038c22d845d1b06361c1e4897f080d215601081f5018254cc01081f50182030c62380f901ee009c13a85c91b16115c2da80f51ade01f405088550df94a3613e8d7290ab00840fa80c10382172e06f8d7081f7548c09940a381be036c6b88d4302b23e8a050c0a10146362c177953a8147028417380e3004e028c23284631b02361c6c180fb04ea0d7c2e58d6d09b2215476988748b97009c05082e701f609d407a8379242103ee0518d8108c6360c1e484651b0e028405480e30052006c0108c470b6a101c3d3874d284e480c2e480fb1add028e1738021014200a400d8c47284e028c32585c98b92172a051c02905ce038c0fa80f9094a03ec2508d6d085a35bc6c1864b0b6a360440f85651b0d02861738021004e07d46ba82f905d60bc46c58d791aee028415e83270c8d02866ba82f91b16118c6c18d81079211946c3802105e235dc1758d7905ee35f405480a30142038c014801b284e0e8c6b792030e9e3d849468d73040e1bec01a8d43053254923d9c2f91b1607d422f87b2814b02940e9877506e635f2935c05b00ba549c6b6521d88ae3602821c3031ef13d4e065816500d53d16316873f0ba11e563b78f430f5e1c3c203800900dd1d0617a921c83eb)))) (q (q (ReplayFast.packedGroup 6 0x3d0c004825d002a1022003c1371a860014061805b03ea001c41c8146800f04dc6a18d79013635d400684c9000a030c056805b188e1ae40078d8709c61e540368fa31ae600dc003821b227e35fa007c2eb000a115400781c70b95003e00280c3001d026e02d81f501361f5c0a3409b9b02054400280c3026e350c7ac800d02a235e42648005018604dc6a187a51af609e443a8d851ae6360c7d0872f0269003602d81f5029e54a46c08009001a35e417581371a86360402d81f5029e05247f5800501861bda006c05b03ea053c00685271af900360028d8100b607d40a781491fd605441af80c3026e350c04d8d7505ee40e46b9800d0b7a0282006c005018604dc6a182f701ba35c40e2800c81430a346c4409b80b607d43eb814e804b13dc27e8adc800b00146c0400780b607d40a8814706de35ea002c05b03ea00940538005000e13240a48feb029d00960528d750012026c17581371a8654dc37b40098b820022003c00500c6009422780071b05009604d80a51aea0baca9b800f801e0284004c5bd081a362a003c1f51ea2026c0528d7505d604dc6a19537294a362c20683090b7a35dc7a5876f1e861ebc38784090012418a002c09b014a35d417581371a8654dc0fa8d6d000e16d40128d8b081a117c2ec86f708aa361c05185772a4600146be9025285e158a002c36729521dac7a18ed10e1e47ec0029062804b04dc6a1809b014a35d417595372949001e6b6809b014a35d417581371a8654dc02c80251b16170422b80a1114220c441487b1000e04b492a40259ada026c0528d7505d604dc6a1953703ea10342de88a11b76209c4128d831b0e028c0128d771e963d0c387915d1f450096a56929d004a11d4a3540a5814a0c146bb830d1b16026ca9b81371a8641746c4864f22b235cc7b5825f0c261df46c18f6f23ee1dca052c06503ea3d446c18d8100ca07d40528fdd1b0d0296227808100ca026ca9b81371a8602946c4840d1b160bbc0e88faf006a4a320e8c1371a86016c0fa87ad03a607446be8d6d08a6051c3878838814b113c04d9537026e350c0fa80c108be362c2dc82ef104e02946bd425f85d20c62052c0a503a235b204dcd790136102a04ed5311ae1026e3a8809b0b7a360204dc1371a86027403180651ada026c6ba8d81089a097c44183671afa35ec1448d73040e00d4036870f0f4a3d0c3b6825d1b1602a4923425f813a04dc6a180651aea018c04d835f04be35cc1448d7a889b04dc6a1809d00ca35d4031809b0bb2297c226835f0d6e0e0c1448d7304bf097c01a883a889b027422680b703ea0f02226c1371a8601946ba8063013635f417b85c8813b1d442f18d8b026e350c0fa82f9013a03042ea8d8108ae1bda04ec2f9026e350c226809d0dee360204ec1371a86027404d45e383ea03ea09bd51f01b604dc6b8806103ea360440885e31b16117c060830d06120c3c6ba8d771afa3d2c3b4877d253e54b22f1cd812a2236243278f350822178a408c0db2a22362403081f50b7a16e46ba8d8b061a3de23d6c1d103a654d209ac2791ae61c5c3c0870f0ee21eb46be81351ada0ddc40841358e1e1dc43d68d7d04f235cc38b87810e72073c408835f026a134c6c048119d2a35dc06f929f1ae11eb605882791ae60dc413a8e95040a454c6bb4795806a1dd6061806c8edb3d0c3d2920d002a44e22e4cd6d039e3f0a206cd7b1b1254f46c4840b1af235ec2e48d712a6e197402e82eb05360a446a18d73006a081c6c281651f421c3c3b88f4304ba1cfc2da8d7d203a454c6c38d77081a4a746c1473f82ca414a2e4d5370cba117c39f87751aee1c3c3b68d75061a17223bac1371a8601b401b840f1afd1db602d8f431e963c9c2da835f1f2e35b41b38fbd1af91cfe09b8d4301be197422f83090cd635b46c08d8522ba134c7d18fd310ea360c94e872f8b6a47dcaa045c98b8e1912205c73f1b1102760658d7120a254dc6bc81f500ce175403180cb1ae23ce47548eee813736046b6952322ba35b4a9b8d7903ea019c2ea8d81013e026c04e840b1b0e3f7c0328d750b7a54ac3d68406881745746b680670baa360404f872f0b92102c03285bd1ae91cbe3d587af1da21c6481f926c8bab350ca9b8d79013e016c0fa830305fe0bf46c58d751aee16ec7a5876f0f5e36048a88795099205440a4915c8b9307d406195371af2410c6c580c11b02116c89c83c91b05114e3b884530b9235da229c45314ba0204a9b85d51d2a0de49358d6d0f62072437ec3a31add17563d285b52a4a36022e4c61314ba44ec946440d838e460207dc0e12085028e6b88d4302b2027c05380a9014601946ba80fb1afa40341af876c81f7027c053806501f317546ba40a383ea028c1818fde814735c46a18d7901f635d407c80a284c71d647b78f528147350c0518faa81f335c46a180a304c603e49428d83089e360207cc1f5228e03e46b7426383ea3aa207dc81124b20d7c3ba40f9814e11342b1929b099214347cf881281470c341878d7524b235f202dc05b032e35ba050c5c1001f41d4007840c80b7360407c8d6d00b6028403e81c9014635d47a08d79133e54dc2da80fb1b0e136422a872f0f5e25fa07dc6fd1afa3d046bc80212a6e3cb44cf82631b16028c07c818b27223604014801b01f6113c6c18fb70ba6197496b885481f73d046bc85c90042) (q (ReplayFast.packedGroup 6 0x195a6c2c52f2871360e31190469b0347e40464d7f8a723bda6bec541245135ee34f84fd289535e63168ac49aef0fd42614d758c063e626b9c62921d11bde30286f69ae3459435f4d6f88ca191a6b6c62d0b39356e1f78d438c0a4b92623c6b5092a139240ac6350d46205260dc39b0da5305e31486e098031a4c74149e989f627a25eec3d926da4cac2d04bdba57e4d2a5dcca3d08be4daa3a8c6950ea12eb64a58e95074d2d965b28c1b0c6e30825b2c6310c6a305a52ecc1f184a18bc61145c58b0e18dc2e24a518a5e066c06949dd96e214044b149d98c620e648f44815902a194212fc63504bd275629b84be939b037410149b389d603b44dc49a98d623e624cfc12d06d925fe0cd8b4e92cb187c2d6494b861609d230ac1df0781129e20c84a70c2925162c185ca928308ac7be491d8c1a247249fc11b218124762b389a88e4700f41ed8723010d245e2818f0a91b3105c8ad470180be1c02441c4f72491214670d8e1d06ce377a242c48b0d3e458200cc1e7110606e4232900d0336065c0de85650d72121400c806310a2236490f812891b3220c0f381b9033611942b28485201a1ae4031833d00ca0e3c1c148a1838607c2242c30f03ce220c0dc819b25361194242877e910714bc29a929a90ab0584807483b82be236241cc6ed24f520a61f794b28fab048408988c88fa718c43b245078a0e1f4c3ea87a50eb21014053809f03e1042e22a8569099e1014085850684c7098c42b473381ce1cca413c1b9009206da412c04f009606ea408d06b10e91f5e0798a508e571cac8ec83a68f671ad41378f1302821eb634684ea8f2b2dcc60047758b72136a380d4ff08ae1c023b9c6ed25691dbe1ca90708edb1a949658ee92252211c0a992328ed7426c2d746758fee1e1c33a85a28ea31bc4884461997ce18645f144538242114a397c6230482247237ec12121a51bde9f293d12136474ca204643827a0cf499345e3a2220d6a2ead1ab0b5d172e1ec85a08b9316342f594748b3b09bc96f45278b261732271c23f266d114e12590d2881749f420585010a062d92226c45b1e5d10cea7994f4881b11848ba440ba4fa2ef493e84ff16dd0dbe5d6854517b50d8e1b1897112a613c44b0436386c64bd44a5436389fa4b6218cc93f128213f44a2425f8bb6160c809425b883210cc8d2421b9a9e356a10bc495298d07d619d811321ad074619e805a826f0fb4a5041358c4e16c204dc6830d0a3b6a048c6850d0e1ad458b8091013604d40fa81370a7213ec8478917098104d604d86850d0e1ad402d8091162e07444ea813509f6423c48441d181361a1434386b500b6024458b81d11e1603e434286870d6a07d602d8afe83a314e444984fb211e12fc1f183f512ca429c15c83ad074e062c8e241378a8e123c4ec41359e161a1c07cc48f1399024635a86870d0a016c04d8091162e1ad4343813516fe4c2c07c8f0a826b003404640f996fe27745ec40918d6a02444168af10d321b04052c4f315c1028e1b584d11e05026e35a8af081231ad404d809115c21f043fb86af0d3219ec34380a3014a03e44e48ba9091a04d409b8b4107b212dc5dc929504560d3c1ad8a3a826f18a49a18eb6826b1f043c380ff023612dc51d832f104216741a840f9814a122c279809b162e1a1c07c854717ba161499d910b148503e62798f0b10561f2c24586990d0e1d4c26e8363104216142f48bdc81530f5c20b8e1e81471ad40488ae10d0e1a1402d80a2814b1ad4343868500b5028e35a86990d0e028c4e489591752291478b80a51475028e58b86b525ea3c2c04d86870146151c4b489d52582290c3e0934b014b03fc84f40a3891620ac3e586990d0e137409685e912c9024615f8090814313cc9b6409d86b60f5c9e4409b8d6e2a0202dd0b1131a48fca19402f83ce158a00ac24b024e0d6a007c629011900363138243260500261879142800f077c97f400586064122001c003001a35d40028d7d05da54ea002c00d1aea4d94007835f001a35d40038d6d026e350c0048d7102b2000c0548005018635e417782e91b1635dc6c08e950c8616d46c18de528f1003e0038d6d026e350c0048d7102b2000c00280c3001e35e417482ed1aee35f47d183a30e1e3d7c6b7400f81c20012006c003000a02b43d94003800636040038d6d000a04dc22b845501be362c0518d868013037c0024003800e04dc6a1915d0006001c6b68005001a00240e185ca80130024002400d80fe01f437e8d768013030c09b8d4300b23ea2001c0071ada001406181371a8635f40e780031af203746b8815901f254ec001c005018604dc6a18059000e35b46be81cf00063d8c3b487b10e1e00246ba836704b5002600480071ada35f40e781371a86016400280c300061ec4387800f1afe003401780351ae6085c00280b1015a04dc6a1805b04ea16d46dc8d83104e3602006c0071ada35f40e781371a86016400280c300061ec4387800c801f04dc6a18037000a030c09b8d4300b607d403580df0139000e0028d7d0b9604dc6a18003000e35b40ac9052801300246be400d826e350c3ba800480130024005835f000e35b400281371a86037c7c58d708013001c6b681cf000a030c09b8d4300b21ec43aa80071ada073c00281371a86037c4d98d70800f00140708d811af2026c6ba82eb001a1324003870f0f4a) (ReplayFast.packedGroup 6 0xcaa6b5c22b01fe434a60fc453167d06d60cb81b4879b0ae429d8095183e0f341e89056983f015c978802d07464c7a59fc057259242c415c90809163015c090911a91573a7c59a48a784e22cfa44fc0ed029121ee43d835a91330494848868d0985224e09290910d1a1302447c4f51db1223672886852521221e7a1870f20c5199e2ef866690f71a342624865847e424242dce731c7e16f4737484d8c161052366c12510d5199e34e862f1ae1181e7348df48adf14fc2b540b98c4e3be205bc6671bd502d619b835480cb1c2c9a5406381fe4d2a030c4d31c65015e05c88a7016a01940308063113e015c2ec860d0c0a22ac44c869d1efa08ac14e80ad8626458a02bc057017202d405b80ad00ca0184956856e80af02d430388ab0c1a1b4c02b46078c0e181444c80b9114e018c44f85df0d9a018405a806504560a74189869d22c51b3605c88a70bbe3ec2303c0b9114e018c44f85df016a02dc056806500c215bc152822b06260cac1218899259e1fdc40b865680c702e445380b5016e02b4032806300c217e42e88a5f0ade18b415283130656003411f88990d9a22ac303939b10f51b3652a8057a062015a303c5e10d4235c205cc0b9113e17c403285d1016a018433082a48adf02d4032806105450df631190b48173182c1be80b500ca018415182a5064a02e40328c1e8173216c05c860686fb181c05a806500c601842b783b306fa21ec30582a3054a0c9442d86cd0173177444c824701711b361d986cc9097160ca31456f8c5a15bc3038ea7116115be05a860700ca01842ec85dd05460a9444c8325048e15ba366c06500c6394a303c8ab0dda02d430386d328ca1b322b7c85b01730ebc43240b5916243e42b78893017202d40328063110e223402b85630a8a212c45588f909ee43cc1d994450c6a21ec426889e910f018c8b792390a7a35ac44794648adf43e42b78d791119213619a94d48adf213487c8e2511561a6c360882d0f82193405c80b700c615bc44391010b6a18d43248e7f09b2380a443c0610bb2178420a889907ae0fcc76c8886a203018c8808e0109b239f2880c5f9113d3cb67348df28adf213487c8e2511561a6c360882b1d424cb42b786e49c4b193405c80b700ca295444f86490c6a39fc72385bd1c4915be316856f113d213687c8d79109a22326bcc06322de48e429e888f22ae22aa447c88f269a227a447c06524ba4cfc2ec8d78909b43e403180612202223c45584f309f6221c42681ff023a0602447c5350dde445452a884d113e13d44438f2d1132097c76f83d70a8e43c44475101899214d487c80b9016a14f42b2910111561bbc52a889f265a21043fb839b109a13d444390f11e5a0f5c44c91098b06176c2d0510189e613ec4439287109943e6453847f114e224c88090f91155440644989a128b2212a87cc69b21f2221c27e9100a1f31a6c87c9101a89614f42a2922ea1f313dc2819471111943a627d8f0aa1b70144a4043ef87de1892863c60107e61b2c36b86d921f135d63588d7494b71804a0c86010d961a0c2d74a438c5e1942010c02900423c3c8089336943b287452d8a42a18323c45764d9980f602046cc4e718d7213ac91c868d1cd5131e29884c69cd74a3c892436388160d8a734ce6b09b213447344e6b9cd6134c7384c0f97ee304c6078c0b23ca2f9285fc4af021542e62478ade87bf12bc01f83dea1031294840509fa362127c9a4508d83fe14d40db5081894600b283ac54704b52ffe317937110661c2432842f18d3a459a157ce9b17fe2f4c2788ba2841b083417882aea0e30b4ca6249db89e6276a833c4d11db5000617580cd0002376a52dca5b0a8e28ea82ed3d717f1295e8f7908114ad03c6030804501e106d608681b4a0a30de44a54e4b893a13a260fce671c9638da4facc1f184a176c60949eba84e43d24f2c9eb13ea176c4f24a5d96ca29723d6c6870f593f7631385fd1fba4cbc8e950498d1a126424d9135212137c626784d11be1410e343868b0b9d40fe04a86291fb140ce1218134a027531c34490b89fd705041c790c89fbf15547884d4582b635127eec5ab2136093c2d9479fa65e4dd2228c07d0a2211443cf4fd7846609040164de9892a44126efcdef1bbe167c6f44fd38a0244027e4cbff09fe2e8a7e2c39123213f0e572863715cd3ede30194ca9f570a141c34fa985ee0bcc7134fa3863a3f5a7cfc24325b93e5e2ff824328a13e2e209866c89b7123c2a384da9f132aac3568ac6823f2dcc5f941118222047c0164ee983823ba22e2c6a30b8920e630488389077070441d4263806e098a159c2f705653de635292ca8f1f17e43c74f6b80fe530a5e7c1db2065165e0138bce81d7165c07548f5889e23d26adc6291ab51dce30487728a4f1ad42934f5f81c200124abc39512ad3d66a7294e69e9f00c4a514f4782e251b2163c6b5058d3a4e22d8e9288c7118c96b48d182ae2342467c4cf119d230603288c096fb1aec5be4edd89ea3b727a2c6b924fd3d061a0914c9e7311948464bcf80362f3a221c6a508853cd6066906e9abf055c6af4b7d8d362df2797c4fd25e93cb61f990be9e27189c9af4f07867e4f8a77bd5050549013e0278f069dd3031c0f84edb8392525275bc1df22913a0e0ad8f889c3b048c08a88c89b770f6427e90da9b17425c95c4d898a7204748634d878626))) (q (ReplayFast.packedGroup 6 0x2c0a86ccb0f09ee2bd282ec1a705c52f6682e8bd8a023417430c4f6d893a3db27f6c0af23313ce602681bc915711bc4554f2fa1b22102787c3d71db12dfe28f86dd0d1d235646a8b7e9dab0ae416f4e79877a0efc0604e4d88560fc40498fd8977f503c9524149866a0dcc0a480ed06b1277684e8fec92ab049c90648d98ac6078429246df8a72487a31ec33d22020ea22cec6df0db219b2130c02104c21764137859d0c7a297c31f88d9115615542ac8f3891b3167431f85d927121a24137863d1e2222ae24180c084c3008423f82609103277427984fb12a918f631e85d084c3393413088ab11022bcc4968af115ee2b742818917105a2024914862d21e628e429e88d91cf122064558e4d04c22efc586893116222b8427d90e9105a20ac4048eb104de1adc91491e50c5a22048798a3915fe14f446c4bbf8bb209bc27b8bbe91573ac472686bb04c200845768b2f127a2bf45908585115620b4404922923ca18b430b8a39055211d456d84191616066c1d64bbf9e1620ac7508f790c5a17424dbc9b7177e140c4b149b789ee26da130ced504c20e245058a0f243a286a76ace4d1e5e1adc1378ed51e1e0ecc9014ed5927a4af457e4e4da0220082130c02120223cbc13785b50c9a0d7c719808d057e0c9472682eb04c23b5418b50118bb20e3c03c93d3064a02325ddc1e7018100860108bba9df70f8c01647b3871e1eca010d21500413a7e2ee8b24804300845ddd22f1d3d008674f85e115f22eec74f85e10042285c74f85e11df613ec49c4efb9d6209bc35b85e120223bec8f28b070bc249244158881166540462f08939257a2ba25ddd0111d3e2eec91752338bb2099c01683e3082948be2ee94e8a43b15146bd51e58a721a3487d909d87ea42725ddd21d23ca008474f85e112de3c2c4158ea1177648a43168b131ef22be2914c53904de1adc2ec85cf243f1a2490bce1d09812eee74f85e1142e3a7c2f0896f1e1620b43e08b1312722be490b8ae892df487c5dd84fb12dd487e28184f712bd487674f85e1166547961c785d900f209bc15186b723ca3ac47eb808c9d3f3a7c58e4f07828639c274fcf071d3e485635c85d904de3ac49c4859d03524e8c99a802d1ade01d4181841500a60a82907c54d2731136e2a3869f1d421f2c91a85b909b5483608b802ca40f13ec279894ca3eb151c247837f07060ecc0958224a3cb0d049ce4e9f9d3e2c74783c5df16313bee78383e321e13a7e77d91e5202224cc13786b70bb23ac45798b2115c613ec74f8f0710562c0452f88809e0f1a5424b92071e0e048c85351e5a3ca14040108a11257a2bca787c33d1e1e0ea28f2cefb126640461c781ff04de176403c8189023204348f24efb9df62c32787d40f070d0b1e138945280431adc1c583350bb23c3c0108389266e09bc808837f07060b1c8fa52078d2a125c78384c307ea0fb41f191529df73bec58e52018a72176490051fb89c6023277dc5df163247ec1c78efaa403481c9c44efb867a2c848f3920110560ecc92083a91602062c6b68efaa3f7177c58c91fb27060ecc90052079c3a42f2901cd6d1d49480659089330b3a140c3168ea4a3f74e0c1d9826f259a47be59088f915e5479e59089171265479646494529e833d0490051d38fae4f32475c49f11d521b64158ea1105a20243e9886d21fd47160cd8337016a307c0f390f4a37f0f5c6f451bb824a41249484e17812a14ec0dc4131825a04c228dc53b0a35359e6f98d6702b2385a43dcd83011913161a289b884973a5c2604239898a21ec24d8499049608e401651ab83ae05328c8c1251b7d46060f68f24a2f30cdc432517784d2484a8bac189030a07dc0a7516f83c613ba744cbb1286d23ee0928f0e9107077c744470ba42e1c2c441405780ae23ea8b3c05725e539c602b8e70a103015c8404e6b80ae39aa84fc057213d013e02b804ea093015c8244fd780ae3f5a7d1c0571f45044602b81109fbb015c7ee49eb80ae27aa3cfc0570f3d387602b8e1c9d6f015c75b4fdb80ae3f6a3b5c0570ed5178e02b85e2881b015c20647d780ae1f5a464c057119123ae02b88ea8fab015c3ea4f5180ae3d4207dc05701f5002602b800891a7015c469516580ae46fa84dc0572135458602b931a8773015c1dc515d80ae529a8adc05729b1456602b94aca2af015ca0448e980ae23a237bc0570ded454e02b9304a2a3015c978514d80ae4baa84cc05721312d8e02b8b62a23f015c88f4db980ae36e2853c057214d444602b91108fa3015c3e850fb80ae43ea875c05721d53f0602b8fc0a26b015c89a514980ae509a8a3c05728613fb602b8feca287015c9ee513f80ae474a89dc05723cd1ca602b8728a253015c8bb512580ae452288dc05722f10c9e02b8326a127015c849506980ae41a2808c0572021409602b9024a04f015c8134ebb80ae3aea060c05701813aa602b8ea8805b015c0164e9780ae3a5a880d40f070143e634f84f320f543b660b8d68a16b08ac8d6498b8b061aa44c550b186e6463a82bc2a9062647526fac5e11be93ec608d912a9cff19cc2e54e7386922082737c3d91b7619bc33891bb0b4139a69da92e09ca714046fa451b812a387c0dd84170a3538fe115876e9c4b18a404a82e28ca71c24a6986529073188c41c4e19883243b26fad3b5267135e670c898c9ae31a344c640d581aa) (q (ReplayFast.packedGroup 6 0x26cc85e435986ba091411a83589c273db424e93eb27d93816075940497d3008435d8be9173a0d8a5f4c5d90d6a06a45cb8b9d17d2350e014849f13712fa612285d906b210041478414973b0e5449f4b978ede2e5c1ad81210fae26ca5cbc68d067626e21aec35706ba04848884b698bb21ad40d48b690ba209e42ec852721ce22c41ad4359916244441ac4b698bb2149c87388b106b12ae62ec85d104da22aa553c1e703c6139a54dc6b51fc5185619b8ecf152e185476b4a97866e3b3c84283a6952b18fc2e84a8f8d6a48e42e94a67932e08b45414a338d6a486a4b2c61f048e447c4b2868b04a1224e34f86a1154d0fae29c812507d6224c260849b1d75287e123876e93df00842ec866d157218b434d86e693970d3c989494fa1123b5c0ef942a923f2a5c5478aa1153641d454a491b820a14043608677105a167c3e08e0491ff02eca0848f994764d2c51545d5854e0dc4150417f87e614c40bf4139848e1752010c13900420fcc29c817f8bb22edc0bf84be8b231a4c6ec859122a508de8828bb702ff126424d8be0827300844a7817f0bbe04e447f8a1282ff00844a78b69142e04e609c817f0bbe08dc01088ff11f2177c57248f982a2013c5be86c1105a1f041d78e0525660f5c4e582778c4e350a09cc17f0bbe008409c88f915c904e60bf82370bbe00842ec88f916fa24d41c78af509e641ec42193db0c4e090c37b8b41027209dc59183b321fe2ca20bfcb69004217640bf88ff123614041d789ef1649246e5b48ae882ff2da41d7891b02fe2ba248dcb69004224e403c89b10c4e07fc3ba86f682ff2da411b899500423a6c59985d9011a189ca6586f712720e3c03c813926d22c4c57c83b302fd16be89f85ae846f2da401088f90c8208dc5cb8b9d123e177c48d8a330a0211cc4a7920f142a29ac50f8a470c621064743949d1c2528ce01088f9173a247c2ef894f145d246e4a7891a923f00845b48b9d172e08dc47c8641129e28545338a3314ea247c98e850108e6483c5f493c11d0e14f4709c42b07a247725cecb97004208dc47c8b9d0bbe24d49078b0316521a6c5228ae4973b08dc5b48939173a14045744b9d96d2008411b88f9075e2c9449c869d0bb21b04416882b10123a844f78ba5173a359619e89e693df1a74360882b1d4220b440487c1020a381433b83d7045616cc2d786270d1627dc4f389ee972f00845cb824301192e5e01088f91aca2e5c2ef8e13266e1764414858f142a294c50f8a6b22be291c04686270b2e1bda709c02111f217645cb85df046e10cc04686270b660f5c49a8ae51c0a1f1c41a8f0b16512e5e5b4823712a24cdc010808d0c4e1bdc2ec85b307ae2da44148d650b1e08dc47c8597172e1a74360882d0f822ba493a8b069acb00842ec94cb01192546a778b850a0625425f4ca21142a10645254b9794ce2e5c60e8be924f225f211bc14100421a4c6b28249046e39c26b2c141071e2da401086930d7617645368079276e2d0415181870de609ac7618627035e1b825f0c249046e00b2088ce97022119de360882d0f821e1c33b8350976f16bc2d98689299917562ec85af0baa163c2c889548f3f189c3cf4b898de630025b8c2730c8d2da623f8b68822304449484b698042187c37b8029003617649e8808d1f3e0c9412184110bb20a84153837122a12d0603c838f054d278e35c84a1028613aa4a7c247266d245e27e84f3168123fe01088f98bb24e5a471c9691cbd1dd608689e2814b2e2427b8b70804b00940528af089b735946e1815f1c2511f629f8bfa88d711f423580c084c3161c9684225a40e53745b3404f844a2da427d894e8043008423f804e844b1404279895c809f23e458688f916421dd4112826111f200840278af31266140c8f791e7076620ac92084db1601013e34a86b9009d1dd61c7822511f23bcc03c8af309ee0cf4470908f250e0fd4342849b216e2c02112c8f9161a23e4590877511f2245c47f826112662b8c579870b14220e24112477591f22c8447c891711fe098419e838f0d3a2b8c579807902fe0ecc1d492410316238c58042258916151434e8dbf01fe43e489088430f7e3de43e5877482ff15142458225222e3abc07f812b02fd245e47c8b0d11f22edc5f0950b122d2f865db82610d3a23e45908ae317c247ec5084be1926629143608b011056392c9204bb7976e00824b5c96b122f13f44a6426191f2098458c48f984c2177447c8b28809f125443d85390dae42f481e909d022a0f8c853804f011a462c8c6905c91f3177413088f9161d23ee1f190a691f32f842ee8261126a42ec57288fb15ea0cf42ee8261122e23e41d9924101f22c0a47dc2610bba008435c90d911f6284a86cc5dd092a1a541d7887b0a7226b436b84c1207a4274192811507c6429c027918d05bd42ee13085dd17c224d485d8af50e16284c1c48dbf01fe524c88b8b03076602d285dc33d0bba098401090bb14261a5c1c48ecf1b7e08ac122823501fe39ac2c090d926224cac2d350d987b211d456950bb8d3617745228917160620ac1aa8e4ba2da3a841d990ba97c32f842ee826116512f860108261176e177486c8be0976f17641c78079176e1ae432188aa97c31a6c19e85dd04c22c3c7258be115e942de91991f497c315145f04e4b961e01e41c786b9028242dc0c383b303d63abc29e85411c96) (ReplayFast.packedGroup 6 0x1b0441687c11546434c07f8aa995e64d2c5714aa7a3422eaa551c08d047e1a5c2ec86b503520cdc86984530faa474a51ec8651132476c19c83f51df523e6574912115f11c164b785e1047916262988e4a847b08f438244918c623de209dc07903fe14d42ec86b5027610542368fef147a23240288f3884bb1e2c0968ef106da081c17b825d0ece1be42c484910ebd03c64d98689093e1f5c07888f8927f0e540ff893e954327bc123835b049216343498a3304d2474a54ed2db226e423254dc0790a6a07fc96d8189226e51ca1abc24713de0e541ab4a939822177460e4a4f833643d251dc6bb073a289649c89e915f128164738021140a4af455449ef8d160ce419d913f2935276e16b912c82730fcc09c49b99d3e2c724bbc14b239a126c948491f978a17745e544ad895a25da47cc051082919de0c386772a4123c620c8dfc8c7f0ae411445c98c7e3a5a124c2490b91153624e854d26a9239e4ed8b6d0a02257a471c021156a177455d48cda8c228cc186812a87c313f42798a3a82771ad42ec93bb03520f841f8802d0276427a461c631180d1d4e1f982768cef062407681868c971764342864783523a5a31fc2b922ed0dbe0108a9d0bc22a62095c45f0c8d001e560800722f22b04192812b000e188c01086bb0bb21cbc1b783688773077c7a641e983d2429a1b7c2331d2e441c08a8fd703d30f8c1dc412b9582001c8bc8ac108de120c23f80070e5e1b7c43d812b0cbe07a415c823304d20d0c11441e98bb2429c74b83e307aa439ca3e400788ea11bc241847f03d2001c560862300421764192823f12ae1cbc46290b71d2a0a8482e80210622434c47783b3224a233407f8aa7183e493c360882d0f820dbc30c8b930bba2e6a30cd1a126962eca1b7c021249e4174752875306de25a447885dd1e2e18621bed0c517b10c469529089032623bc06041e988fe2b043118325000e08fc17288c50e5e176491d86970042471419b90d305724e9c07f87d5035a06cc8e988b117d20df4a1186c10cbe3ed4416868501221f040f483d4800f2b0401086bb0bb209ec241800684f70c94311800d04860da20ced0c12175001e2ec8ac108fe001c0ce905d00f23f8c237827b0a5e19dc0cd8ff484f71764560847f033a001c82e80790c460c9423780250622030420a82b717f20f5c17080832a12177474d827b108106760ce8ac10bb21aec0108623064a001c1b4823308de1cbc23f831101820adc31f92c90a5e10f40cd8ff7068a47dc9dd8f208c7f008492785610c7e0ecc461864b0bba2c3c9bf8b288c972c8475286191d322c3231fd151074e127c34384e486232b042ec86bb0042188c192836904661cbc05d81930c96167431f831103c6076444181b90fae41c492593e6833b2b04003846f033a19de29785d90d760084311832506d21cbc23f8b3f0ac60c460f3863e833b1764560847f000e008444986bb0c460c941b48677033a0ecc18888c3a8961d4c58b43118622177440fc36f16510c465908ea5218a404213dc7b708722b442ee8ad2833b188c192846f01820adc1708563033a0eac1d3814f034e06ac0d286810dc2197c188827904f6060c6a488e28cef064c05d802111261b0441687c10f0e176435d8ac10c460c941b4822b08de11fc325859d0c7e076444181b901fe41c49f3832d06a22874a2588f88c7f064c01086bb0bb206741d59071037606e40fb914e86d3531474a82de800f11bc5608021000e04ac55386b503262a6c1b44007800e11fc012442989fa13dc5b540a5814a13f4461400788de2b0439780210bb204ac0c9800715361ad40d4836903c6079c277867f0d12127c8b043698752067434689b88257030431f8ab8800f008456094230bb211fc3978325032604ac1d981e303ce076459f909706d208ac21493e705520b4c00381b901fe167431686c11d4a20b440488e70cee2bb2214c5d90d1a1a2c8a483d514be104413c81870436238a1b4c12b03ce425c560872f167e07640f183b3032616d419280210d761764a628369050a37ac72a8e5d1cbe3834074881e86d32b04192862305be0aa435d85d90042531412a9423054e1b04416882b0f822024750878b085218b432f8ea511ce0da44f78aa1155a028454948e7942a289475a8a4e88531764560847f0d760084a1186c1105a1f041ce872f064a16740db80ff021a23242e68415012207a61eb944b09724302095c1930bb22b0423f85b508de1cbc192862300420ea48a3868d065a1a04343868b0b9a297c32f82551b0a10a42ad83d507ae104409582e504f236aa095d42311ce07a409586c1105a20ac3e0878b06da247c93a8ed915451cbe047872ea0e33a54838419f833e3c64291868d247d0676014801b22ae451c15b819d0181043e7ee824d20f6043c1ad4a9b95361a3409f923f09cd43a613f8228a1b317744ad50d582764b6a85dd50115cd235698588d491271a7444950b78bb2091c88f436f86de150498b507b8d160ce419d913f21a941d6349861f27d141260929049220d417621985dd12d53f8e8fb84149f872e4c280897a9f3f2b9428089349d870d147614bf997f617745c984fd17f12fee5cd84fd17f53a6e74d8b0f29762c0a761c247169e03bc8694ebb866e279a74dcb0f09fa3f0a4b5d50b12d53a1e29c8ef31c9539c61fa83e32221392e35a849506bb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1af42f6858d105a526c3e08f0e82930cdc35b826f07124adc1c183bf02911ca635d91bb13751c2e5748e6915ad1b0649b84fb15ed186634b9283047e138c38590d301fe003423991c5000e508c35f89d7105a1f0419b86c10e521d1c30c9019154d1d1e59d894d17262d9c54c837516e91ca68e294230d7e20b43e08337278a1ca443687471286467c07c8b788e53508c35f882d0f82186457646c1905a1f0400386c10e52186480c8e6916891ca65d08b6b01f22dda383c01f012601447ec46c1981a2f0c07c8be289274f9c958436d879e0cc6028840084bb424c0db4249913239c48484143866a1adc1c4826f07061a5c0a194212269089e85a876e842b124c12e41b5866e17e410a82451dae253c0cb8ee322b905fe2fc86b5177104ee4198709220504e6573886d15d9049e85c8adc822f2bdc2798ae6812325541f18117024e43c44aa8e9711924e9c1ea40078122001c01085d90d7604e40bf918904864cbca65800d04ee189c344868b227e0da45d68197075a0b4409d8079021a06d48e082a282771aec1ce813a82ff04e40488007004217642ef817f1b12089c1ab932f2996356c13b85810b1e0f5c89f810d0b2e09240ff90d5153509261248b0f150a2b9458186a1065e13f424691bc849328bc5298a031e2a291a113d345001a023429a81ff119a2a6c08686f70dae15fc240846d1dd647840cd856482ff177c09c8091000e00842ec86bb073a0cc40bf824906ae090c997822686af4f6c5094249a68a00341248357068a470c09483e514a24e9c5b14357801a4d142c6836d28aa3b5c1ab819303364e9c1ea86850ba609b4754436d801a16341f2835706da2d3c0cb913e86db09a414f82a304520bf403b832a86af44c45f04331804204e435d839d012217640468243265e0034113c2770c4e0da418e82750277104415141398122001c01085d902720d5c12389ef06b603fc09d825102261dac57483d713364c4c28089388277024412385d913de0d6c07f83570272177c12881130ed60f5c09d8f9f0bbe008492786c1105a1f0425c8ae48277176404889ef048e0d6c08982510ed60f5c07f835702720084550942313ae1b0441687c1097204064158ea115ce2b7457690ff01f20ecc05a8ade81e31ca41d340918202001c4dc80210122001c080899b0662462407887b703fe2ba409d88f915f22a2427986c1105a1f043ee934b0e0e089a078c00702020cc4048893901e2246c57488f906da281248dc021151225dc51d40f1800e040419889390042176435a8e8703522ba435d839d0a0234140788dc3020a285a47cc00702022c72198c091127e008404891bb000e0404198899b11ce2c74075823f21a61b0407f882d0f821d1c9a58ae88e8f266c4af8b6d1e2e47145d7458b9bf2467a198c5d9042a08fc3a341018bbe178458c81010bc20244010940506622bcc34f858b0f6e07fc57184f30d8220b43e0934b01fe2a722c5c0210bc204045418af301221aec499839d06de2b8c9608a1086df25dc4f44331804217840808091000e176435d86b51d0e06a409d8933073a2b8c2808d0501e2370c0828a10855750ac1d341018bbe178458c85e10122001c01085d90202255c11f91bb042a434c07f82ab124a0dbc5ed8aa48557178411286a10d8220b43e08aa8842b1ad4081c1a9172d04062f08021066e442c3a38a830bc202448dd82250bbe1a843608af3105a20ac3e087cb11362c6c44b893313562b8c554812d111e122c07f810302024a4c26e90d3078a1154203822b0f4e1be4155858b0662083c10a4747866e176435a8b6903522e5c843894e81e31ad4078470b847e434c19b8531002a476c2e484bf11920f8c4aa863f84d218fa048c0910042001c54480210bc22a0c048c00701221d1c4dc409181221d1c385800711f2023228dc3d70a3523e635085d912ae1edc5898ae909fa1b0441688350f821f743f8891b044e166407f88f88b3314bc91390cf03d6023c2b6853d167d089e11384b3096203fc1eb83d90b324cec510851b1495246e27e86c1105a1f0403c841507ae512c29e927326a91ede470908f07ea0f8c24d8fd70b911d1e2f0870b81221764586870b16362bcc27b9249105a20d43db87c10fe21d1c55480ff0ae215ac0f5853f244e2c023a3d469250e23845688b0107ae5032385cb0d00f21a84779841507ae542457186c1289620b429e87c122da49d458047058a7242f481e909d022a0f8c8a48fd7005a0ae41d6824b834e0b72048c007012226e404885df0bc22c62048c091000e1c2c1258b1d06db1a8450b8ae9123624e2125c00701221c2c04680210d421764743824b0e0a1b04415878b142e24e45958af9065e16140968ef10ebe0db41d9848f04aa2c1c52f83548e17024401085d90bc20234586893304961d1c5088af30e162b8a428d1ab13d11d1e2f089331d7220ac750882d0f82284458d8ae328be2c04590916d0a7a51ba125c933161a140c74386a10d8220d43a3882b0f1620b43c386bb073a2844579832f025a0db477882550766092c07f92e702d208ac03382a2849714e47448db7069e21441208233049528f613693a91ade4fb2048c6970d42001c2ec8a3d20922544046823f066e434c22980ff0faa1b0441687c1012223e435a81a923a502460488b8526c61a3a51ec6a10bc2023411f8a3d12d6) (ReplayFast.packedGroup 6 0x95e35e92fd04ae245210ac5850d421af4734882d0fee20248f483d702fe2b5c5ff8ad28293018c0a480150d6a001c35086bd105a1fdc8d6822b23d20f5c40487c11cd21aec1ce8585095205fc5038929065e04142fc8821234237142448acd145a2634a358e128293001c03186a10d7a20b43fb91ad045647a41eb88090f8220ac734858502fe281c4948ad3020a4abc8d08489159a263420b92e915b5018e0a4806301d62b8a031c00700c604040a4821484af20b44048833064a2314311860b05523a543fd9079078e3914a2b8e7c842b1a845718ae50d7a20b441987f710021c248f48259042a290c57442158c16095a0a4c06302070ccc00a40639c0a001c03186bb073a2b8c35086bd105a1fdc8d6822b0292024635d8ae517fe0da457440638d760e7400a80070a723984207903c802b024457b82150e1a001c00a889301221af441687c10206018c573470d81221c3441bc0eb16351c360818091042a005411f800711261af441587cb105a1f044498ae70e1a2bdc24584dd0a7a434c60f80ff23422c1210ac00701221b0c4168a15020608523b7d2fd0b0a24542c5c22b07ae05fa26dc2470c0a0c5e313883684a33b0c37b420b811603020a1c6051cc1018e123876f00c60d6a048d423000e1af441687c10206050c53d892314fa024408092b313f502460a19423000e1af44198709150a02445218a888123001c0a18a7d020629ec2458a8524560cb4a1186bd0c16082c0488a83048e187c128911e812320ac048882c8417182c105414382860c5a1b7c14d226e4734a144317a846001c35e88330e120c5c44e84db06de0c5ca1180070d7a20b43e08103114e091c4668ae50b1624d2466d4230d7a20cc38488cd148624e2466d4230d7a20cc384882d0f82290c1238ae90b171dbc2c548a7800e1af441688a715ca2c649da847315a5229e00386bd10661c2452180070d7a20b45748b1d276a11cc56b436f862e508c00386bd10661c241b7889d95ea290c57c436f913a040c26d83172846001c35e88330e1220b43e0836f048e23345218ae5114e2c3a466c24715d22c4c453d1210ede37e21b7d423000e1af41b788a70c5e1904747489d8206136c18b9423000e1af4302836f113a18140819423000e1af441987091486229e003882b105a2ba40488b1c89b70c5c00386bb073a398430284db15ea22765798bff15f1136e00386bb073a3984081889d0826136a44ec92b122224e4245832f247a24d226dc9e9029a47340eb84da913324441d78900862f182c00386bb1cc20e744b28316906f3afc1fb911e8c7307d47ee43178d76182c00381031cc20e74a1186bd105a1f043fb836f062e0f5c8f4893315e6223c571436f905620b45728b1901222bd218bc0070c161aec730839d1cee508c35e88331002096412b860b082a11d414a828f01a2393c71188371b65095e1a3864d057e08fc19288c51c46393c74a8041062e39143be825711ed06d62ff94508207040c00381b48207040c0a18893000e1af441687f7150e2a0c8f483d70d9a1af441687f7150646b411588330e121aec4fd8a67150a290c54483698c460c9430583688207001c08181b58c0a18e2081c143000e0dbc44c808d0a72224c35e882d0fee20ac35d81b522f20e74453810307ae47a44f4893282071af441587cb0f1620b4404810314222c644998b0d065e04b4778945b1bde0ecc580860b1af229c458e41038a721af441588330e1220b440487f7235a16148f490830082040c44e941b255d2276488812d148637bc3058a168207284c49a889d0205229e57a8af31416161c8f489c1255d22661b7808d15ee24dc29c86bb22f206d41ce89e890df0f5c366436f8286224c00386bd10661c2435d91bb12ee0e747308deb0c161c34512886f06de290c49a486f94862bd231cc3f3082a2edc1478e6084b3161c31c825890b33a5c15c92128f6f26941d78a0a85e30bc482b866689c743dc2714471818a11c23b7c60513dd1dae35a8a628ec713f473747478a7643b2399c69f1f111ca6062900a8e0717ac519463f8b2a229a30cc52f219d026e300809a8bdb037c5e745978052165a2e4c07d1b31028e35280a28a97017c7d6453780523d12271c537122511c601e8858871707342a54383806e20421bdc03520a50bce0b187328557033ca8741f3819e07ca117c04f1799084e1798212842b2b9c49b90ef15ed082e35d839d000e39820dad1cd1d1106761d7899682ff38942388e1e829317e473041438202001c2fc86bb073a3982081c32f042a4cea080c101072a0e2c885811b0d160cec2fc8079173a47448ba81f706f6456c0bf4101820200540da8143266d040600a86b5047e138c2fc8102802b0054080808c812316140a44015847e040435d833721a606741b1801523b617244648f1f0c7e02420cec23f21a603fc19b84e3001a0afc0808347000e1b0c416882b0fee1f043ee880910ca508c55482ab0e0647a48d685850ec60f5c020822f0412082c83c875f082e122470f898d13220672155cb1115ce448457b4245a7ce0aaa0a4c48b283e21ba080c7290c3235a40a483370c32001c8dd80eb0706508c35e882d0f821f7412285ed0b1a091ca4d926721a60f5c07f931302022ba2122c33715a22b8c55480ff21a6091476b8a510316511c5804383800e508c58d8ae715ee)) (q (ReplayFast.packedGroup 6 0x1fdc3ee81f515c61a8435f882d0fee46b48f483d70a6a07fc1288317836e44dc96d42518456046ca1e822780f20cca0fac53503fe423c08e90dd091206f40db886b03160f5c8f48b011d5a111c56841038c66033c18b40a18142040c012822715c22bc424580070d421af441687c11db24d2c1eb80ff04a207d40464251800e283c046832f0c4e48ac8e48b0e844f028412880070d42040c01286bd106a1fc400a8227011a425489542518142040c00a822704a2093650f801483eb09340fa90d70d160ce489f813484a3001c35080250d7a20d43f8882d0f820234313825109b6282c1978599132212c491583d723922bd226dc6a10d7a20b43e08ed909160f5c26d86a10d7a20d43f88d7b0a7e166450644db8c4e472435086bd106a1fc4197922b0b3215bc5814251906a1fc441687dd15ba166456f853f2a01089e086808d0203189c37b40a18206028400386a1004a1af441688090fee2b845868e690b0a47a48d68acf07ae08ac0bf80ea81431a8408180a1000e009404686bd105a20243b7809515c62bcc24586c48143136c0038103004a0054050810115c62bcc6bd85451641040635086bd105a1fdc11340a1800e1a8435e88350fe220b43ee8e0501422bcc56885990201028635086bd106a1fc441687c10fee16148d680a1069e4cec1288add091e166456f44db802a046c07f80070d42040c01286bd105a1f043fb8e05155247a48d683d7045601e41288333a36a0242128c6bd105a1f04734934b1595040e3508015000e040c9a04149892e471c4244139a5c2040e47083d7250e1fdc3ee91e928d236245688b0d15e604068dc8b00802b040449b8101002a14045738103002a140c29c8495097e0f5c0808b110b124bdc59191f11635040e00a84fb15ee040608181011245040e00a850109f604040038a7d14f63a1c994924f07ae0fcc9e28a82820304e449e81031202001c7c3882d1056202475083af12220cdc4f38101126904e600a85010272040c57686a1000e1afc4158ea1105a2024a1e833713ce04045724139820604e448083af2092244209cc139002a140c27d8103029214c497b89a5075e412450541498a721c2a09cc0150a0613ec08180070272412435086bf105a1fdc3db81491bd104e6578833321f9040e081800702724124495893d0d423e1c416880904a2136c49942518b0a4f1475983d907ae08ac0bf89288273005408190490a02140c57085350272136c57141398d42001c35f8697250204e457441038206244419786a1002a001c35d8251125626ec27e893111da24bc49e848d1f0e48ac416893510421614006893284a3040c488832f0d420054003870d0ea60944499470d8a7224c427b892d25ee4ca49ea89328e174bdc5784103802a140c28086a1000e040c570847f15d22bb423cc13b0d7d040e00a850309f61d4c350800708f2040c1978a11141646fc9e241038d7e09445798de902062c82128c6bf105a16149e2882107ae094223ccb0d15e24f5499443618572455a18bc5712896071c79e42578d7a20b43fb91e907ae46b4115858510121c2c0bf89b084a31224882419d8246045484d410390563a8441688091d0e0f8c1fa8b19015b45244f340a19416281c0508a0880c7361c6b94015802a2a1c08180ad02020054003847910661c240318a88820702b4081819d002a03ac1288a82833b1a5c9414103811a095c0818015015a0404003823f09b62a24542869d14ae06741548e2484af023400a80ad0202001c31c924f04ae2a0a0ceca8114f62a0c6dd8a788207040c056414987ae47a4a024143833a27ea056c015000e052454486c310661c24031d1031519005618b80631656001c35086bd10661c2400a93fb02022c8ca098b2e802b0c5c0318b2b0d42005405684db163502b60808b23047e001c35e882d0fee44241eb86cd15ce39a456a80ad1ae5005603180070d760e7450a801502862c6a00ac063126e001c35086bd105a1e1c00a836115ce04145228e6925ce2c1456a822b1eda41647d18d7286c30c5c0318b2b126e001c35086bd105a1fdc00a849506c246bc6f483d722122c8c224c6b513650d8658882bf1656229445180070d421af441a87f110661c242b586510ae2071c32b930705de4602128c61f0bfe4f44128431786c2018c18b88370bfe25921b0c31700c64fea18bc063126e005400386a10d761cbc18b81010be60e7450a8e8715ce04145228dc5160a530421e431780c61aec18b8b1b064a001c35086bd105a1fdc591858306c208fc6b98ad5276a16844378ae686c31aec4a0836885872b2420c8ade80c70d8403180150892040412383eb09b6023400386a10d7a20ac750882d10121f04161833721a623b407f91a11606279c58542c395da268c5748ae512160b0c52b44498d760e74003814300c50d8635d806320ea0c5e2ff8243001a0c5c1b442598e12290a031c6a1000e096408080630d7a20b441588091d422c6475d8b2080c7018c075425980c638120a4c6bb073a1122031c063002a052412c81011632001c35086bd10563a844198801164218dc2e2917b07660d8405a935d2455096600386a10d7a20b440487c10f0e24cc2548a11065e04141a891a1139608ac5808a4907ae45b4297849d1eda23b40cd898d0ce605fca358a2d283905260a4810100c6001c11f86a1042a) (q (ReplayFast.packedGroup 6 0x3f2a339c50112e518ce31788c28b3347cc290458b8fae457435a8a3d0a4d16267e489868adf0f645d145439b9a0fe208fcb730f2a047c29f8bd68a3739ec72194571c4111e6246875e888b1ad446485d687f349c4475802c87c3076c7bb43d3956e2f1c1ba8be486d308a402b85d686a32f942a38bc6862f1a141ea42f19c6605746f042cf859e16ec2de8e5a859f38bc2dc8e38858742c45df427b85a60eb2128ce1b1b420b247134219859e0862126c45d0afd08de5b7812d153d089e35290ff10821f04447421792e204b455842158c1a1b4a0c0c60507e608da0a4cbc909f625ea09cc49702920f2c2924091a27a23248b240638dbe4f6200ac063150e04e40318143012211cc0c0800d00c6085c0488015000e493c35f882d101223b410a9424842f11fc048421594f2106453f4139849a060200ac1390122018c00a800728461afc41687c1153603fc53d934b14f90606003801500c6060454182150b0a38fc7594181800e0054031813903022a0c0a1856f042b1a6c546418182862a0c53c8a8d0d36085209cc01501223bcc128409182720fe40484139842e018c0c08138842f089c04841398122018c00386c3105a20243fb8a83011a161423c91e8823708ac0bf409182360934048411b8236018c09c8181950213f453d413980c62a040038063011a024400a86c3106a1fc4419870902a21aec43c887d030209ec544411b87c202460318015000e29e45418a810ec629ec7798a7d284613dc09c406380c635a40488063002a046c04640918122018c9fd410f8fee1f042d08673096d0196297819b07a5018e04886a1002a001c0878b2b042e07fc03285892256285407f86bf065e20b441987870e12018c1a8406581222cbc0878b2b0d42001c03286bf10661c24006941316450196048801500ca3bcc5738ad51636255c1ec80910d42001c50a86bf105a1fdc12bce7f1aad085e0488007021e2cac00a80651de62b9c58884fd0d421af4419870902a2228c45288350fe2060632885710ad6195c98382ef038e3cfa032c0910d4200540038af7042e2c440ff8181225603fc08e86bf00ca2b9a0c0c09115ee085c5888015000e095c0c08ae7165e0c5c80c425781222b5457b821716221a8400a80071636094457384f31cd1085e048810f1656229445186a1002a054400384f70d7a20cc41a87090fe2085a113d4690029085e2b8856b0ca2071c32b854305de3cfa087c47f0122043c23a8ad4821f1a8404886bb000e005410b8ef315ce2c4427e8e691636043c13d421781222bdc23f8091000e2c44597810389ee15149e340a1a34249d407f851a81230244a2e80148123024408182c28123028404882270206001c12b82170d421afc22288ed0d421afc415836905e204ec9a28b2886d34d141b4444595d204ec57642578d76040c048853b1712089e0488473002a028404880070d421afc41688090fee089c12b84450a1f16149e284798b1646b2222cb0d14022c0212bc49d131a43ac21e42279de6089c571410388ea024600a80910206095c08dc1ff02364184869804b012e02c480b844484af040c12b82c38d42001c9d784792311095e23f8090820700544ab80910142005400382570d4211fc00686bf105a20ac08188091d42281c56d8ad715a623b48eb946f065e143c566410388fe20b4419882b10121c2447681030586440c1b4ca17160e166459242c396162ccca3d8b2884af024431982bf0d42001c1618ad1140e2b2456d86bf278a1614197882d1066208438484ab08fe440c12b42c38122005431980070d4211fc10a8b2108f22c7210ad17110a6089a048c08d002a255c048801501423bcc35d86a1000e1b1435f8215001a20ac08184fd141e0da45874103905a202477982c302051b1635095090d7e161441687f7044e13f42e58ace844f1614759822b278a0f5c11345998b0e12349574091812202321b4c587255e123457f42158c4e1a4c2978597042a1b82048c0a101220da400a44db864e3ee4060436984ee18141fb83e5265e453210acfdd0de5040e57292c315d9024604684db011a028400a80070c66054435086bd106a1fc4419870901222c3444d889715c62b445088215163a19442b89163260e040a10ac6a10d7a20d43f8882d10121f043c3821501fe1664580907d1641085631192e70966468411584890ce62c047b6916d131a155c20b832727e6186a048c6a10d76245497e83d7045646dc0488369042918ce00a8ef3014116260ff8fb08adf1614759822b278a0f5c35f882d101205fa26dc95700290ffe59c84f7166d09ee2fe827a87f3356c04643e19b12005219cc3e1144e13dc515431781fe2a6a128c11d1535049e4c8812683eb16142d089c10ebd043601583251fae188c76a40ad8a3a07847ae40a18142005435080070d7e20b441587870f82202475081f5015a0942031c22b00c502b629a81ff062e03fc08c811b021a4d2c84d8a0b075e4b9c4d2822b0c4e16c498183e515fa02b457a4333967e2b7a128c1810a6a07fc18b811b021a0404a1e41818a6a07fc847811d037a06dc435913707fe0fe40c08e9701a223f499741f5814214d400a81ff000e1a8435f882d0fee1f740fa8251062e1a8435f882d10121f043fb80ff02362aa49a5858523d246b41ec8acb0b161eda128c007002a028435086bf105a) (ReplayFast.packedGroup 6 0xc6635d8fd3063121de1d4834510bd219673685c11c7920fe2a39502896f0f6425b412180420482414c60b2395170e99684cf0b85205e346910486b314bc1ac41398a5604e2399c4c90e65026e04d90c68e0b125438247d58bba48123bac0b52989097629a825c8d4302d450b4673803e3932228c1cd08a117ae9008e868bc747a482f8c188abb06fc2ae44b98b0a4b4212bc7f704ad0f9691f8562822700a408985e284af0f6412b433587b216a209ac1ff21ca418207ec01501fa1adc2c685eb26f503f61f280fd07e604d207ec3e5002a03f419a810113c6009207ec3e504ee0f940da8015067a001c1eb8101004e065c37e83ad07660aa430294c90d12160425c80ff01fa0dcc73041b5a5f200540da86fd077e0fde1de88aa87cb0cd40464351811e494a19ac33506a10dde1bb82a686a3005435d835107ca0fdc4dd881704ed0fde1f28277002a07fc1fb8673213610443ba46738d420f963398351002a02d400386bb07ca1f544dd833d0d261ae4a2786891e123f7c0cb909b0c0a01d4754870d04d60a821f2c3510d7620a44dd83f7002a0cf434986b907ca1a2484d81971e110f9600a86b910520fdc1f2833d0a6a02d4349916121862f7ca41819304ce08a415d8ea89053005405a80070fab29b45be86bf067a1f549d7481787ee1814a6493a321350d4600a80b5000e205c13b8015000e02d440b8101004e1bf41df8350904b046479c4817867a4ebc36187d590563a84416880927f6279c1ab419d8d120674261470384de1c0a37ec3f707ca4542350c605299104d629c8135033a497a339c61f0d26428230ec1e10181166e27e867289731b0c41687c1101212e444986171d4e2e822c8c6931bb2163c2c8458b815e21da2b7c68f04523a5a1c4c3891b7908367938f5b0419146e5a88be50832302a28ccad9165a106458440d3904a034a1d8c6ad0761012e02589da89b7188c26d449f8832477a1bac37516950fae9b78b9087633deca2d4397a69e2e0a1cacbd117fa13c45cf43898712140c27b89048713242427d89c886eb13c45a3435b88e63af2149cb8707b22d2a11fc53b207d08d678c9434844f47fc22540b5816a36fc0898ecf046a0cdc885910d05260234113823f06a30ef4754433b923a278219ac3f30c0a2eda161c56f16b90af61ec8ee484db2e4427f8bf684b300b43eb80ed09d1091e57e84f315d908fe19a8ecf046a089c54b826b107d063657484f315f1048655a85df156502d61c48247002a063405a88c51d2a08fc311832505ca434c0908293072a0cdc10b83970d2e4a0c8e288651162069c1e190f5075202f491f91d909ce0d8c08f851b1d19092e9df863728022102123cac1016906361498395066e085c05a83970d2e0d1c00a8247057e08fc192872f0c464a0c09091c510ca434c17287d5034e474c1b1855b023e37fc707818d0e960ec2123c0b50d2e4fa432c80b5066e09b49f7422781760af49f340b585260e5c00a80b51661048615c824a816b0a4c1ca83370242091c8698015072e2cb449d8b350c62096459385870dfa0fac089909b15d61814414861d15b20f5c11383b3075202d40c591a91611089e9e1822708322bec21e8b0884b3048400688c282430054149839716620a4c1cb8015166a0a4c1cb8121066e0962125c23f21a60cdc24983ad063a092a12cc015165a2c9c58f85db0586096442242c393ce202440b8a42846f0f649a985ca842f2ec487a81e30751048609088c3047e00542fc8293072e0e5434b833721a60b0c07f9091238a0914154821708d214d415b82a90bf204ac2e8827f050a35cc7f18ea903260ea41d9823717ae26245d38c230a322d845f984f511e108de11b8aab093e0cec4e7863115862f4c5f88b5d137a0dd219dcabf173e2f444538bec846f25e45c88ab718262f1c5f283511db9085e00a86f306c6156c08f8d811c423a2c6ff8519163e166c2cf858b1cea08dc9fc84b91d0a1f044e390a9042d0486461823f0bf21ad40d4833b02420d6a19dc6b50bf20a4c1ca868d06761a8451e90e68b17260c4c39415124d048614983950242044c2c588b091870cdc13685f90ba2230c09548e791ce05940ad8d5091cf35740ae8dd484db09b47718492919b239c4de48c9976206da453c5471db91c36070904527be0caa30acfa30541127e4c1849f139e25e228ccbd7131204b4563449f9306261c318898887a73fcc9874359a1021482149c8a708fe229c2398dbf066e44347678615221e091c4538215002a24ec52e823512fe19041ac91910e1a11a410d82931cce1c2c5a689bb01d60f4c60543599d9e091c8c888a7042a185419b8dbf221e1c342348359087a127c27584e70d3214f491f90f5031600543208a5d1276086c1498e670e161b9442087dd08e62d3458485190a2e10642468b9e8c2b0cdc88686150bf209b42e888c3817e1dfc9c948a7866e443404648a3817e4342449c89326422e522c9c4110b2521e62dd85b91c75164ea3388791ded0c5e2c983170b990f56342868307a9227605880b30c910c0e181832a91272e949848ba0911f3d7c152487981c20caa437cba30c622e9a41bcb8f17451c2e38589f48f2b176c4c345278bee149a3c3c6091e911dbe05d80af06551c365d88fb307511c2e54985df0bc2301a362cf8d17cd1af6343868d03ce45ba350c68b0d0e)))) (q (q (ReplayFast.packedGroup 6 0x5ac531413389a638ba009c7a50e721014009813285e303b4022816d14c50b668128e38853f1d544504235846a53e44bc42358bba1e52069c11d046a034c71882d921e20a7a16cce2d078e12a4264903d0366368401e843107b61e743d288751c5d0a7e00b855b12d238d2069c0d308b608d487884250056007c8a14235a3ee10446b180d3018638bc71984bd097612a4718829f1c6a117424382d9099208d42ad42d9802e332c43a87af0e3201c43328e28853f0f2400b84cf0216036c70881ad1b4108160038b2682973b6c704410989a6036e48c902c81a704740698e1107da38cc00b8ccb1c5a275487886850d12125407989250296378406d8d63008a104c3128e370da238bc2e984d312ba43644b040db9c6610bc25480371ea61c3c38887390f220f6c009881309a2156c71a40d3a04647f46f080171c6643dc6e481a31c6a38242689140802f036c70880171ac638cc0b18dc10346042471480db1c22005c6b182f103ae0a7c23680c3040a449471382e90aee38d42b38e3302c637048fe84c91e76034c6d080c500b205446658e091d021144718853706b5081606d8e11040a0a7e061815101b6384400b8d63209a0bc2084c0db1c220424236911b01b63844102c577002e358c1788e3302c637048fe8fff1e75042606d8e11002e358c17881510211005e71984111c5a005c6e084af040a036c70885771c6a159c2098e371c5e133c46787ab0f26001c282401781b6384410285771c6a15ec7198151082238b402281a308e602d47048e2f039a233c00b87a727ea28b43a680e3295e3af452b8190840b054420880db1c220a7c6e08045082602d4717801727ea03b410285ed27d5081606d8e11040a117476642059c6e38cc06d8e1102a238d4273840b1d8a1bb4a01881f0c920b3a00bc0db1c22068c7048e2d078a017c71980d31b4200f403d81e9265243c41028dc923fa38d46f088cf01d2005a14fce3301b638440ab8f471bc1034e06980db1c2206940d68dc1036205447198157286e3782069c0db1c2206b46e081b1034a332c2be8ffd0aea38cc06981631ac6010c20982d9053d299e1678b2694af144471846df9146446a2c4c9510b11036e52b80db1b82058471940db81b6358c20880ed02a2036c6b180b527ea14e499486df02963e0c25f4a63816a04a2530c05f1c5d297e0748de094b3068c7084a579c66056c6f04a539ea61c543ad8fc681b7059471940c39c66030c07080db01ae368406f8e111ac600c47a98a530e221c7471480b10e52021471382bf2109294e388871d1c523fc470d445398ea1b82054c58501510e1612180fc84f743ec1c242398a72049411c411388a60cdc0cb91eb04f6044a528c33d1fd517f615b82e0833b17f40ce49178d4a18c4a0346078c0e3cb21b8c4cf06e116be2a28f291ef1142e05a8a1486e3233c3d587930a1509de0218fbb0ae5099622e8bba84ab0dc412a80b5142602d450885db142d095612a839104f20a1c74a8221175a1a2c1a285ae84ab02d41b88255050e09dc425422184ca0884249437184f20dc413f83911d2a4aa456046fd8dda187c8714371816a095413f8279090611bc9b3862305be3a5446083710326484213bc91704aa09fc13c80b526ce189c13b82df0dfa0dc474a4917816a4cbc9b3484b922e2982400c69d10964dc22e2c38f0029095605a8a1b000e1a6c05a82550d7e20cc4008a4f0b8a2852527c0b51425292e35d80210739292603f902a80333b2400c4625a1361892523c50d0ab5290e9de8a60947b2d545ae932d16c1048e0918e969477001c7534a3383ce4492517c48f0a8e40ea515c00725c5289600394969443133c26c8e00943f093c11d802c86eb0dd459e49d988aa2762502c05f0102113c7b14a0385d64942500c1bd037203bc9fa46df83c6227a362c01504de17cc36f945289873874261437d8d8a0df45e449f582b605746b049df943a0ebc4ef491392264cb24f7cead0fc21eeca0649e38d020eb23b6c4f10a8a122c3b642dba9720b6c2b949dba11e1a1436849d9819a0baca4449cb806641ba44ec7390f4a136422a943f24d9034e80a80d28d8b0df436246499dde227498686489393352c6da89c91abe05846a649c99b6a35146a349c1949e1592473c8e71acd181e6f88606937b15a44ac49b9a3fe4dca4cdd2c5075124963428924932f11942eb49919c5e115471a451b8a36303a4c4c4610ac106761f9819d0b55261e2a08eff2341260e86f8efd234125fe7eb82dc92e33bb48d049658c023f3a4abc56b22324cb22d6c5ab0b5a014c73549558c6a303209ad469026902a64ec80a91f1d253e346833f213a07a21ccc5db224618d41cc45e38e16178a4a1c1a505c1250649381e8927f14e409190db0985249e0918d76924b1a243468f4092371834818491794e6176c53449159e5e3de225ac7c70969244e7b391089217296496a8a3492132d841ec8ba68607227418141fb827a07ec0c345998a561662482c10d0059166624b859887ff245c1ff48fd8d364dda048c33d012123e629e82588fff0ae401145c38ffe21042e148f78d1a39aa02ac08f048201d41fa812300a904d6470811d07ea04d2462c0950a7644ac46281b891e3065c1d644299f263d3a1cbc429072d166e2cd943a91d72ec427448c581de2f7a461ca2d17be3f62453c0ed10bd) (ReplayFast.packedGroup 6 0x4cc065803d1b8200cc71a81e7018611748928e271c663d4c388871d012e3684042872904a238a400281b2812f1c3c3b881e7018611748928e2700723d548128265057e473c17382b081130c6c155877880cf23642ad4039811238d47198e2f007200f46e080671c12039c00b809f01a500e60448e3500ce382401c8da11c66105c0618ccb1ac6073406680cb1c52384422d843f1c5e06c406d86651a39022601c8da11c6600f46e080a7011212bc04b40a78072368401e8dc1007e025e0c88e2c811300f46e080671c12039c00b92630112143401e8dc100ce3824073818e811300e42268da080cf00e46d080671c6a10fc22d8e33034a38442138569007a370400b83c3079638b471784af099e141a033c51d089900e601e8083007238440338e35011238248309284811300e470881af0e6a05da01cce33007a370400b80391ac6031481680891c120bcc0a5816d1c59022601c8d63002e38cc717902d0e2a1e4c38887910e1e1e9420b81ef1c6a00f46e0851d0abe372471684c9095e0f1481092a30a120f7c22b85dd100100e67178e33007a370400b8411082638b471b84af007237840b880971c6a133c46787a70f563ccc3c980890a1238240108bb0812f05c42f640399c5e0f1401e8dc1095e017c01c807b002e030c07284d303e238d40ed809720424a8c05382cf24421bfc02b873b0e86389c3c887d904120f7c7be850883e3234476988ce80cf105c0f78e33002e031c0e3856903e210443ac8e2d1ec2019a0f7cd63018a0736718803d1b82358c019801700d61c3c3d291f71c6638b4033c8cf1c5d001609985d9002e030c033902d103a1c3c15f87a51f2238a40028e3923ee38c471783c9227106ce1468e36832311043f3414b807a3704073870f0e221d2c38e8191018607340e58e351c56118489d911b029505de01e8dc101ce005c7198177201e034c6b141af807a37043a78fe082ef00f46e080cb05e638b42af850d107505b6286855e8217033c0f740db807a37040738455002e133c1c5850d0abe38b404fc8cf012f51248074049806e3d4a01ec0db1c5a00f46d081ad1c22069c70481c1013e159c00b80491ac600dc0658f708093027c717847301b638b41e28e3300be00f46d081ad1c22069c70481c100fa012404f80170186332c04b816d1f760b5c8be85731c36389c71a80410412233c08587a709521be41788a5e82db0afc2b38017199638a406781f10eb23d843b088cf1c6a0b6c2b98e1b05aa01042098e271c6e082411840db807a36840d68e11034e38240e0809f01b604ce2088d6281b7159c00b80cb03e21d643ad8f6f01b63e8470d40db9eaa111c665950d05a60b6c7148e2713223daa01ec0db1c1200f470881331ac6027c71980c50ace005c061902d0e221c5438e875b03e2215c0e28e351c56117475b90270297389c3948e2881b700f4041809f0a6a4bb201ec1331ac600f4716809f034638240a58de123fa132474080170abe38c406d8e2e8297005c0e485771c6a38cc833873b0e9a524428685110abe38c2099c03d01a71044716403d813e159c00b803d018a031c6b18e110aee38cc2098e351c6e38bc0038370807b38cc1eb809f0a6a332c0698de1026600f46b182f102da37a44bb8925097d00f6704803d013e159c00b81af08e240b42178e310e2a116c3ad8ee91c2215dc79d91fd0d72482c272413381a637841eb809f0346384471783c5026610bc2188e310296358c1318e350a3a4e9a0a5c2f102da37a4a074133807a005c0d787231ac612a417840d38266027c0a587ab01a638ba0a5c09f0ace005c768875b1db6228452c8e0881a70f1401e8567002e233c204840510ea38d42da80a708ae38c42bb8e391c221d5c15f8f5f1c520b14a8d8e26813f005c069835b1c5a106c0bb842f087e368401e81af1ac60bc47198e2f1bc2134c04f80870e3e1c6c39e889d1db638d49428e08813f005c0bb842f083610fc6d0835b1c5a00f40d78d631c5e38cc06982f11bc2134c04f80c7204238443d581a31da2052a0d7d02d018a40ba0bbc41b08b6005c0618487036636840bb84131ac6207415f8ac082ef106c22d80d308a238440d784bb02ee02d451684268977116c0618487199648da228ce3306b6034c20d845b0186121c7178017082a3d241788de109a6070c22884e7250a382476d873b0e9a5244286949c88a3034c21243398672242a0d9c41b08b60d6c7168ccb009206cc0d681a7228a384433186e10cca38240e08e370cbe38a403e8e39019e0bbc3808e2e884b01e41b1441b9c66034c21282f11ac60d6c7168e31078e005c717844f08a23684816843101b61c3c26484cf0f3638d420d845d03ca49ba228ce311c5e113c1ad8e2d0186034c21282f11ac600dc02c8081035a069c7088e0901963d4c13181c10e1e38d43d8845d03ca0b9c06044259c6637840998de11c620d6c71680171c5e21d43d387ab0e3a3b4476d8e090346069c7088da1007a031c930435b802e10447198d631c5e0d6c6f084d323ee38c406d88751b421eac76881a702950d6e8fb80d306b6384471784111ac638cc00b8e31097607740d384251b4238d406d845d08a112ee06180d306b6384470481c11c5e38c422784111ac6032c7198017084a38d422e81e501820b9c39284518992158a212c4cf291a215a1adc0ed00a2)) (q (ReplayFast.packedGroup 6 0x243a1a0c00713a6263c34d886d1f0d0c9e29883af134a13ec34f8907121e1afc4a780f886370274003813b136d02762c289d7000e0c6c4b785390d8a26dc5be8f87145620b441587f703ea02741a48870863716144eb80070a6211fc4ca86bf1d6620b441587f703ea0d2435042f5927a13ec57e425193ae43c4128819b0271094687b89d6827704ec7c34121824209420c7d39f031e144c1d84251963e2c9c2ed8b3082430bcc05a8061020a0bd407f8539217a0c7c18d825111c6178409042518a7242f49178251123e177c5e042518a7242f417980210576094218fc3270bc20c7c4714327864e04840968bc0864f17742ef8121063f04b448f431b81fe0bcc05a8061020a0bd4010831f063602d45258dd286370bcc05a8061020a0bd407f81eb02c2054c0af831b00420c7c6f580b514950c7e29c88c886372c9c18f8d551bd60a1418d431f8a7242f40f5940f036d0c6e6f185bd1bed0bd641b8b8b17310bce11a897d12ea0ba62f08b2685b712544d942d99242425c297949c81a7066c06942d7942a001c8d642cf964e297458f905f0fea3a8451e82cf1c322cb2167cbf112262fca163c2e929310aee05a839c8493008435f4125a02603f204ec24923221b34092835301390ac627890ac821f1fdc0878d6b0b51042e0e2810a8023006c00842ab8bc21942145c3411fc909de2ca82c682131a74084410d804e0432136c59506d1098e279848484c3542c136425186be2142118d0bd0db2201a0f8c035110e280a0f7c0211f0d07361cd89da8343090c0d041c38b0e469a035c7c10fba01aa0d9c495128106be18f85fc834317ec37e419f8c6a177ca0b4191921a264c08289c28297293451f814b1445063e2f3945a83130cf407c89668307187c0ce417787b2160c2ed910917ba1fdc2e141718c6228520b6c533182d052e8d28a14826739e400a41098d461aa45eb40e785764f2a072c0e701ca1bc404640f58dc21a041d340e781ca1884073819b13c64fa2073c52d0c42039c07281090dc24e143408b4f057603d2084c51d0dc21a5c84b40f5a47e11aa073c6210a5a03d2072c0e50c4214b407380f58dc219fc4c640e78daa039404a80e681270b949778093057200b2072c0e5083e147470b81db064e475415b846a81cb039429681a10a3e19fc25180e701262412073c52d033e188433285fd08d5039605a909681b7066c31887d314720aa420b80d39ae20eb2054c6310151034635a84ef24ee493434483f8818f155c8b640c389f2151489340a79ab60e12050ca15013f001c9e2409787664842042c547160101ae24680a080c30d34425404b8a66299201fc397072900f65d894771172148201cc3631a71005e5b3895b09fe2ed2009cc2116ba09845f84011804e3c1a002c0051c2200e4718803d1b82005c717844f0022004c01f8171082238b4719886b095e408420989490f4e38dc8188f3312a6403c01080e31ff500fe6b1803d1b8200cc00980391c6238bc00b8b80802738bc71984cf1c6a004c7178e33099e38d426480051c2200440eb9434802700142bb8e10802338bc6f080610022378401c8e311c5e21d401e8dc101ca00e471883c9089e005c06187a70f561ea4768841d24da3b6ca768e351c1238ac81283a3239d00466f080391c6238bc0088e2d0862368401e8dc101ca00e4718844f000a384400b81a51c1238cc0e484d3201e004c39840119bc238bc0088da1026600e47188017021238ca008cde1085e00e47188e2f089e0014708803d1b82005c66581a51c1207240088e290822358c01980cd1c66134c03580130e1d00460d8804d1f7619942ba88b508220612002c0391c62004471683c7000a00f46e080171c5e42fc71940119c6600140e3803d1b8215a4099803314a5001601c8e31000a113c7174005802238e40028e2b038a38cc71a80391c62020401e8dc1018600fc6b1803301963d4c02587110e2a0bb47d4871d0eb638a402b808503c2368470482d105e63d54716403f802238e40028e2b1c6638d401c8e31007a3704061809714c200fc1768fa91c52015c14581e11c3638240738299082238dc716859f078e21541ef87a30e6d025e71a84651c6607ac01e8dc1002e332c06380cf1b4238a402180fb0cc20a647dd81e51c6e0a2c0c1841104ee386c2d98e2d230a167c09b84af129900fe0088e39000a38ac71981c5007238c404087270e3a1ec43aa80851b423d8c3d08017021638a414c84111c6e00fc7164085838a00f46e080171f2a042c15f8f5f1c51012e02c804a8023001471582fb038a38cc01c8e31010200f46e080111ac6016401980cb0097206c7a9401181a6298401c8e31010238cc0028e2b038a0bec0428d630022031c0678da11c520a6471b803f0f3a1e94a7f8e2e807f00e471883c7007a3704257803f07be0f6c2cf842f0096386a008c0391c6202040e282fb010a358c1e3803d1b8212bc01f80171ec61c9c83987350f423d5c3aa83db085e10c46d0804301a20afc085900f1c5200448be87411c4d021602c80cb10360122002ce331c6a07ac01e80c303ce11748928e27000a38b40428d630312016406580491ede409471c8a490382070c7048de101ea39e47f440859c6a030c16c80051c6a079c061845d224a409c2098e291c4e0bd401c8e310c2638b471b864f1c5e53fc2dc863a800b) (q (ReplayFast.packedGroup 6 0x19bc314808102824d1c91c85530622103c240841306a24d1c2aa81410f5a3aa4139826d213d02062808fc3130a251c1ec8419046e27bc040938e802309443c780111fad0e760068250872f00847c38aec85eb00843618f870f66166a128c0211f0e094202ec47f00421b0c04e805d021a0084124869d1f0e0bd411189ec85eb12542f891b105ea0514455405d80421b0c124869d0d323e1c2cd8bfb02821c0c2f891b104ee4d1c3d6867f093a1dac7bb83e1213e01cc845841508ea0db2005c00b00b902260058088872b002c2a5439380163eba1c5c00b20350e260059182870b002c8bf437180161bd2055c00b01550da6005872686bb002c3d8435b80163d8a1a9c00b0e590d3600586fa8683002c418433f8016208a193c00b1e4907de0fb8d048637119401743118d6e514c5b885cc85eb09cc54a4085810a2c82179c8a3005d0b665b08b47167a445c5a542c9816a50f2162c0b527f9093e0c69150847708ec16482cd19b508ee65882c5196507de0838c6a83df075c8ac41ab8c9a16d400385e4833b0bcc2c4905d04c2176c593403f855e18bc01f40fd85fe3a5424940b188ba187204cc225178d02060c591b280ff01ac854407d823e3924593400b80fa22a4040807f001620b440488b321662292005c00b01320054005407d88fe01f204cc1ef116501f644a88a5013220b43ee88092106226c30f800b002a01f4040808d067a06746ad888901fa41dc11d824f11221644840805a8133002c00380990d86213c27e809d1de6222204cc00b0a063ae4361802110f901ee08a81f4801722b417a800a801f0414570400b8016217405a83af10cd002e16c81ab06360c9c00789890015003e193853b001e01f403d807f015e02f40c98d911c2e06ec89d81f7085a4a942718a2c801706ac16c831b0ffa0c9c29d800f00fa01ec03f800b1b22366c70b81bb056e118c3838d9d1b2e0f3404c83c121ea3cec6ca924d1b1a1b8c26c88da813301f403d938b1b264d840bc8eee80170c6c0d58099001601ec03f80b1074647546d489b50682368c4e68f731b3e363c7418da681631ffc0d582d906360c9c6ad853b001e0cfc05880bf11de0c4471291d50ce64a5a19fcfc106350c9e040807b00fe36942e482b703263f0218dc1ab067e17240c982d91d820cfc040807b035636bc03f8da50b920e8c6d688b3064e0c6a1a0c07b00fe0e4c6d1433f85b24e9a193c08100f61b8c22f8db0863706ac03d80810b92064c16c85611b5e22cc448854111290b660d5807d00f601fc297819b0c3217240dc8d9105720adc16c8597064e3bbca0590f10336172403e807f00f6364415c82b705b202d430c819b0b9214bc0dc807d00fe01ec6c882b9056e165c1938861145a51ac18d4327a13204642118eca85b314bc0cd81b90c32003c20f8421213222c416c9069063714bc0cd81b90c324fac290914f0d1a0b9488d83a885b306cc167c52f037221240ed8598835706ac04a807d01020b3c37686231b06240c45982d9063622f445d88b721461f844019083117d0c6e18d889a85b31bb4311809500fa020403f85fb0c720b6470582d321c50c6e03e808100f60c6c46f8ae120ee0f64870431b810201ec18d88c707b210dc3da87e92106239218dc07d010201ec85187e10f76200c21b908307b2232a171c1b315c106ae0d586ed059f025444288a9114a0b3c45941ab83561a4417186e085eb02d44308ef885c702d443042cf810201ec03f90af086909ee05a814284e302d4505410f87b21d8c0878a0e84a302d49d74223857e02320d9c10d1d0e06ca10ecea10fd21b9c3b28c2284273e7417241b3a652084c311810d07ea0f8c24a9107036604548a482b903ea124c0d381ae8427043499483f304260fd41f183d72046452421e8015165a2c9c5988ad9163e2c2431785db1c31084e779810d092a1ac48aa86d906b907d60169149299d043608682330365043699483e3092a249c9328115005a099c24a91dd0d721254275849524ca4ca41f1821d124e045401686950d72463481193290fce1d4c0fa8213021a0e9c8cd87050c820ecc1b983130446008453342238a7a0f5c1679245165e2ca43338b32843b4ca41f18495124e499408a82132362311c0a28189805a09c40c441f58a720e4410986b90d2a07d41e791ed217a125484e81151e3a00b436b821d231a088c13d82df05c650b418081a7028a40a211ecb2d166a14649e04213867e06ca0fad03d0db23f12088c9f5022106363ff808c83131ad400e827704da11142f8905483031a34262414998d61b8209bc6b51a850496555873317ad04768d594770afd045e6eb81651aa504466ac81651bb9017602e948681e7117c836409fa7ea03cc4d9409d813a027c00a80250a6207fc84788e11afe064c24c88250222039c754409f804a11fc0038117031a04ec1234025804a027408e808d013e04dc1c28124813f027c0038af710d60f5c47e93c4813f13dc34f8b1110d60f5c04f4125961a13dc579409d93ae027409289d7030202740a48251002a07bc57984fb0311049605a86bb047a21c409283af04860e2204ec6c1064e0afc4eb831b0a6202742c2801506be001c17a869b1f0e18c4773882d105628ec3fb880903ea074c10994b6864f0274193883d05e90c9e003825113ae005404e831b064e0d0427d890714de) (ReplayFast.packedGroup 6 0x514a7b8681002a41fc0558d04828b19ec3408301079d02ae34a869108662544a8380ab002903f634a82230fc9035606a832901fa04fe3488641041903f606a867b0d0219fc0a280fd1f7e538c1d88fa3027e48fc27440fd8d222c9c34080fd000a0bf62de8d0085a329746854219986a056464f414585a20c7419182190cf61a0433f94e3018205142d28f1125323f541c342d18d22035434b93668433035419486930d2219fc10c870b05a20bf47ef82ff0606018217fc323063a234a030c6970d261a44030867b0d022794754830105fe0dfc5b28289198a08b458f42fd899219ec348867f057626cc0fb42d18d22035434b904129c63e8c9b3421981aa0ca434894e309da083652e8d4082ff081c81b8ff882370314817806c81ab1a5419486930d2e001c3208d411126046c10c82fd198605fc106801506be0044684882d0fee20244a282d1142a08b413f829519ae310c17c92510ece1c7440680d518b90b462c182a90dba1b6c34b86370c5e186c8f48a7516be105c1eb822d08960b444fb420d87ee18dc3178c1082ff001c3208d410d2605fc1ce8c0282ff001c17e82a90d2a19046a0889306261b7436d8015002220b43fb8809164647a4429907907ae083420b844b01ab0b4406a411b86521a5400386411a82224c1898ce7023605fc60c8c150d36458a0bfc69302fe0e763198c0482ff1a544498007002a004441687f710a608340038611002a004441687f70b4608ac8f483d7101205fc6b4420d96ae28945a9411b800e1a4c34b820d0c6e161c3178c1114ea0054008882d0fee20241d791e910a6448c4fb83d702362d7a106c0070d261a5c50a83f7002a0044416825707fe08341ef840520b20e72202cb590c6a2d6a106c015000e1a5c50a83af06be339c17f820d19ad0ffe7b6839c87bf0384060439d8d260fdc1ce848d07bd0fde4aa8c0887bf1a5c50a869d000e00542c1801110561d7c1a48eb2873b2fbc31a8bea86530f7c1ce83290d220a546848d01000a08162de820487bf0a641cec3290d220f7c1ce8b2707ee335c1928d2b0b823d7c6a043f786521a441ce8b27064a3d7ca6f439d86520f7c1ce83f687bf0a3414b83de87ef001c1f0ccc3051234221cec329073a0c8411583df1f7e0a5c1af802119ae310c69c866111ae350465682f90196059481c43df8c160a8a1e7c37f00290e761ce83250d221a5c00a9366879b0c941d8c6970d224d9a1cec3290d02468a194c28105fe09fc194839d076209d21cec4c9079a0e74a718fda879b009c00e86950d2e04a40fb43b18d0219fca7180c11e2205140f390c8873b53f499e439989fe01fe2a0807e86ab15041aa439790160dd6246935086ab12344df43519df20232199c631062b202c42189f286230324166831485eb0a1c68242c9816a2832139cf650f7e0d3c259426d8b060cbc33c898b0f8e0d3c89042518c0a532a124c3ff06e908de2fc925a844f0f3c11341b58c0e2bd404fc09f10b50686777866a831f11fc0d0808c831302d403e4133a3ee019a03ec5ff026601f491f8f1304860adc22e84da82671a2ca65407d80fa04cc34985ff265e189c19e85ad0b1e1a247cb832504860b940269315120904ce2ff800d03423c4c19282431d2a1dd203ec5ff299601f42c785ff265e1cbc8a8407d88de1a2c2c68689212e17fc997847f0e56062436c86ed0a3e04cc1fb801500f904ce39580af077e04cc03ecbad00f906262c6868b0e5617fc313927a82631804728410b8c06306a04fc87910c902060408ae9013e0404575801110661c240108aed0ca20204574863115cd04060808ae5013e17dc7e7410195da027c0408ae9015648b457540ab802220cc3849412813f2bb404f80ab15d618040408ae905923edc0808d5b0d062b9c5648e5115c2457c2cb8ade8157027c05a80a72879027e01e801515d500f604f8ae514aa17d43578ae3016a40147cc86d9007a01ce3578181042e46c491c84e7093a4c8c91f8f76807b24ac5768a7b14120cbc5708add0a8a13e4098812d00e60ecc01e819b06aa35e46ff834508c23a8c42f409f95da0204574863515c6176c2da80b50c1a28240558add100e1ac448d89a9075e268c12f83d7082a0a3c14a809f25de03cc1cc834f1ba102ae30680b5141202045748ae3075e268c12f83d7082a01d476f853d0a8e0cca040c2c9010208ac085824315c502060408aeb015606d457140ab81562bb4573808115d62b9400a9371105a20ac4048ea11ac902060558ae515da1a8c23f8ae101020b2441c862d0dca211c3f8856b0ee6400c49586b109f22b72040caed08fe2b842a28080821711fc085801515d602ac5728a7b0b062b844d08773016a2b744958a09065e063c56f852f12424e32085c10b272a2baa085c0ab1efa2b92055c0b515ce50f45768623001a2b8c2f78aeb0d36001c00a86bf10660c946b687fa8103268456e407395ba28241978adf031e16145734063838a0bb4085875b0155017659093011635004600888fd0491004601082490d3a3e1c594806304921a740108f8716523ac412480210d860e741cb8f8705ea153458582510ce219bc008853500ba01cc239808080e714d4124869902824d1ca5e87ad055a155433f86e10af2062429a8073104a0d4202ec2f50a6a0e741cb80211f0e1534585825100ba1b0c12486990ce2))))) (q (q (q (ReplayFast.packedGroup 6 0x5fc69380fd18ad05fe02981550082021a07ec09501f9013e02981550082021c61d4041809e30e40208c2e810f41a42bb9467085e0554029817f185e32e465f80cd00da1c4438e879129ae319404381ad189505fe834857728ce10bc173815502be05fc749809501fa30fc68f8d2f019a01b41c1870f09921e6c47f850d11e903f62bb845d035a065407e8ea3276e00520cac6910d261a5c52186950d221a5c0ca417f885e1a4402980130d2a1b6c34b82e518aa309c62d83c5019a01b4388879107ba05fc0cac33b045a28620bfc0fd002a0e3c628415f80761c843c0831082ab103c0298013188633e46618d171a56033401a806920d215dca33806d085e111c3888c5d0e3a00ea034cc43006a004c67c82ed195a0714034844f1a66536ca5f8c5c80d3310c0098cf9019a0e4a029c069052209e4348867b0cfa174c0298b270c8203a6a6f94fa80a701a407482790cf60a4433e80530ba6035400980070c8234ac6998c4319f2335c6a08777089e03344794149861e079c754831a827f16f4593413d98e216f463340e9882a0a4403440d58d261a541e5843b080101a606a8c3501d209f46848d0100d216d42dc8d0b0257117c07dc30d0c8901a667f8d01002633ac06686dd0d261b5434a86db0d2e01a4a7883cb1a06272ca3f81490f5e28b438c815100e101a60098ceb019a33fc21d8069232e340a074c0d519fe004c20782a481c31a4452e40d581aa004c6758c351a16038468490650e1e1e94a7f8d0081c330d406a827d000a004c67580cd1a16545468040dd813a297206ac01301aa0a9433d868119d630d40028d01019a00dc17583c520c617e438787111a0a1e944678d07203a0dfc67e80dd253a3374803926906ce038c63f81e5028e053c0a884c903ee3cec8298c9e81bb341461a8037002633ac06686dd0cfe340c2278383072613240df84d318fe4a8489b85251b91035613e8b4880d333fc2238c50809f00dc01a8cb8807323541f5401385fe004c1468283007201e414b804f01aa01a406a86dd0cfe061c06e81e503ba04f4290814505a1037606a930f06be327c0028c35196a032c0bf82f901f6342a034c6dd0daa15fc1e981fb1d51018633d86811fa20dfa027c03902a2004c06a867b0d020a5c30580790bf20a0c1468c35000a32d4103803500de1c3c7a1804f19fa3f341598c7f226e0ea2027c6df06be494432082f91a1500e601c801301aa0c4c348869505320a5c30585f9186a341402788cd045e24ec0cf8880809f1b7436a86db02ba058c63f91fd029100e6009829705320a3461a8cb5006a30d464f80d50dba1b5436d804f0292037401c404f993e035436e80ff036e503c01cc06918fd004e0098061009e0a5401c80d501c230b4095940f01d104ae027829501c20184616801300720354a5580dd01d330ac0ad8c3e81c3004c030804f0072035407080e901ba31ec0ae8ca881d31b7463181b702aa503c63d40e180260184027803901aa1b740ac815f01c206dca078c6081c3004c030804f007205940ac80d51912037636e86950d2e503c4534039852a035406e83e1195a310c01c8567006a495c1088c8d0382503c64b40dd8d2224ec05fc0211f7d013e03086910026342405f804f01d230d464f86dd0daa1a5436d869701c2057c0ee88a70291013e68480d50cfa19ec14080051a0216f42e986910d2a2c9c0278d04817f1a440098d0900c2035406e812b017e0a04002813f05fa2c9a09fc0071a1104ae009869101d1037603086910026342406a80dd017e03a6003893a81bb19f433d82810ba502fe64f86dd0daa1b6c61a80e102be227c0a4406181ba0184095813f017e117c9d040bf81ba0184009869102563424003813f017e2c9c17e8005050230d445580d50dba1a4c36a86910db604840a481ad034647f46288c9118fe072407490091e9d04fe17f80c08257035436e867b0d0219fc0ec81db03ae07541c08d070a4207e40a2406180261a4413f82bb00c2037433d8681139a4c640d081d9070d018613f867d0cf6174c348812b002607e415d813f0d261a44236847f01f63e8c030870a827f04fc19088aa8257035409540398d221a5401c40f19886464c62e401381aa03c423680bd016602fc36e86930d221a5433f846f08ba3f0407d8f512742147c095851b164e2dec08f813f14ba176c009412b813a001c69c40f1825611fc24086dd0d021b540788fa3247e3c12078c6810ede4114078412b8d221a5c0958fa3032a4d9c06a86970cfe277c0e8c1d10029065609580d50602158c0ca8014860304ac7d183b0832b0e3c683412b8cf604ac1c78642825702bc05d807902a2035436e867f025609fc1448195223640d40f381df0a4205140f381df037e32ac6458c41192a3e940749008832b05440ca80d50d0248fc3408d15188233546608035040e0ea403791370e1e322c7a182b2832b035433f853d032a05163488218825702bc05d80d50dba1a4433f812b2252459c290821905a104ae03c80d502560512168c681247e341a10cc015023d0516340818703ba0ea2095c0790ced038610c8c7e81ab051400a83cd01aa17e409580d50ede19f433d80e101f64654195412b81aa0c7433e812b29a105163c780d5828a03543488329052e190416842ff8d020c049ef420d8dba1b54a7e8bf4828b0ca406a8283052e) (ReplayFast.packedGroup 6 0x1324660845702923312033c7a50ee201640098209058e33c467783c525460dc426484d301c631f41bc952080a3004c67c8cc3082a34ac066803500da1c3c3d2947f23ee34ca01fc0fd00a6004c36e86d50db600fc67c8cc3082a34ac066803500ce1324083881108a634cc02880d480cf00fc02985b500161054661801319f21b6c2ea82a11d2a252c18582df19ce009c7f38fc11eaa0b04a90842f03b20444078403f8b6a03f4005805300261a4434a86db0d2e103c020811b010e02ac1b1840b067201bc38787a502aa0a741c78015075e0cec17282df01ae0c1c132803f00cd0556185828702aa061c06f81d9018105560f1905106f2009c80f91748157021c005811b0cf619fc27585b501561324083800b0d22297463b8f9b1a1502ae33f80ab297a0052043c053001603f420785b50082046c1d980130cf619fc240808703ce449413282e706160a740af84eb02aa0dcc00a415f85ce0ecc04e81558db6004c16f85b50d22297467d8cc519d20b046ed881513f1021e07e800b00261b7433d86d50d2219fc272857f03b23aa41858087013a033452e8cfa823716d47de40fd81fa009661d8c3f0cfa19ec34086910cfe116c22e846708da30f462084e516fe009426789c681fb310c2078053001617e47de8c4502360a1c61a4069802633c43ae8cd08017002c02980690bf2330a034c00b00d217e46214069801601a42fc8d2a80d300d400585b5002619f433d8155081e33e468b85d3274203341768069061a01b407e80df0e1e34f43d2840d28fe34ca0aad1b5001503f60e9815480c3004c0368f5300de031464e8163035a31a202fc5b5002634e461f8cf51a4e103c01a80cd1a3e01b41e2870f0f4a3d0c20384571a76171c669804f840e4822024c86f173d002e0058053009e0124320815e80931b5433d805300261b7433f840f09ca15fc020805f009203f467b8d2905da05fc0df81cf03963aa46458c95226e503c135806082ff004c67b80cd0726115c3208d3e81fb004c0e980fd19de346c68f80cd05da115426783948093004c6768049019a41aa07ec01303a603f467a8d27019a0bb40aac455072503f600980c900da1c3c3d288cf19e20bb40aa86411a59032600980cd018a33c40d684cf014b041c634405f802630cc61c8c37187e30ec62082ed099e017c22a88cf03a6041c7b0835b185203240d68c26809f19ec00580530d261a4434a867f009e519c82d815f081e139407e8c39186e30fc6208c4500721b8c052890881fb014c207804128ce416c0bf8e93018a01b438787a50092019c17d80fd02aa0a1c683417f8cfe19ec27280530cfa1a045bf80dd019a021c14383a70cf63a5431e8ee300261b6c17291e324210376009869119ea33dc04e811e809f014c00986db011a0b9416f80d7088e19ec005864100a6004c33f846702be1394027817f010e033406e8cfa82ff230474a82870c8618f20afc013188633e46618d171a7a3504066803505da05560e984590725053e214803a823730e461d8c2f293e30c207ec0c500da1c3c7b787a5009203f46948cd108b20e1207ec05908ae54541ae81d319a903760098cef19e232cca4f8cc8818b004c06680c5189d033e00982a0810f1904029867b0d2219fc207804109ca01b438787a500ce297404e8d272a2a334a033cd2d1a76348c4678d3e809f19043488c3f01ba3112024cd0d1a1e344c4678d1480171174029801302aa01040058d21188633e466180cd0092037c2bb8487085e01b4388871d0f2200ec62e8e931a660f1c1ed86dd0daa1b6c69c84af035a114a024c013001633e46218053198603340aa8041195a01b438b87810542004c67c8d1705da1a0494f831119ce317418280d701620ea2005c05302aa0104027800b01fa01242398087019a01b438787111ede1e6c38e814f019a10bc22e803b00ce0bb439f8ca3194a312421f8ca7070623d450284c90a1a1572033c45d0dba19fc6868d0f18a610fc68883830992019a043c42f00a6010461c8c2d186e30ec61780cf05da07140af805f078a309c21f8c3d089e28140448369064e3d843d087a928fe0f74165841c8093014c020800b01fa021c024811b187230b461b8c3b185e017c1e28c35050e30c4103817f0efa1da41a6928b1e6e038c1af8c2b02de3fa20bfc2ed0ef60c4415f94b1184d046e08d814f996e1cfc64c411b819a01b43878f430236328464f8287193607c479b835f18f605bc7df411b819a1a0439f8d0f19fa0a1c66681f12a2a0bac1af8d191f7e05bc640833f089e344494e83a681fb32fc61f8d131a4e32a406682ed038a01b41c9871708ae113c3c08d3b1a5e4a7c94e8ce2810f021c61f8d13254e32a2043c0410d2a046c04380fd1871046e34a80fd1971021e06681070992046c6518ca509a60f1464f8c7b050e07940438c9a8237058c34a80fd20a6343207ec4af0101021e0f8838b06be038c0a74049808231b46318c290e7e31ca005c01300a633bc6788c3319ea32746768cb3078a032c02481c50e1e1e947a18ceb050e3324103928b1e6e4824005835f18fa100c7df810702de31a2027c05302aa010400990690aee519c217804f19de33c46198cf5010e31a40d6811b189d021e0b19230809f014c0aa8041009e021c65d404f80a60554020804f019a01b4388871d20d215dca33842f0076)) (q (ReplayFast.packedGroup 6 0x136005848300121174009867b0daa1b6c33f804d09d60794060830d1ed10136005847f0012117434083e4804b0c3c5dd40098016004c36a86db1ed2002c33f867b09ca0164028847f0d221b54004847500a6013400986dd0db6197420a838f002a01849fc811f19ee34a469e8d151a620334176844f2912009407a8cd503563a52030c67f0cf619f43408fe316fd0166004800b08ea014c02680590c9a004c34986950d2e34dc67a8d131a4e033417681d308aa0d74387805f0cba105469c8fef00e22764036839501120544669803309b232a45ef880518c1017e009800b0daa1b6c7b44009801600241eb884c801319fc33d84e50d2a002c23f846f0906013400986d50d221b6c02f80610816182c3368d2b1a7a33e48008009019a3234656889d0ad20a7a030cd1f081e34e202fc00b08de120c02680130daa1b6c2ec866d2002002418788ab03be01846448d371952349c0ac805f1f4d01862ec8415001611d436e867f0a424fe434a867b09ca11fc0268691081601846458c8718f631e464285690a2253ac5d4406180263a448a08c8f192a324c038805f913a1c3a029c00b1a0e014c64f847f1a0a15a46828d070cf619fc68084e5099e2bc2029c00b00a634140eb80df1a0e11fc101816b03ee133c68040538cf619fc2748d0718fe01340058d0502ba01440c38185035a3144816870f0e72419c0d18c90809b19ec33f8c41009a30ac61f84e909a2041c614800b00a21a4423f8c3502f230b42b485c5177901360268c3f002630cc00586910d2a1b6c34b80510992041c61480ed07d2453c61382e5185e0b3423f899c80a31a4434a847f06c5013661a8c4102de30fc6148107099e30ea020c3871f7d00fe02b82de8077004c67c8cc30582339a012c7990e3201c40a882ba8017002c2ec8025082900e62ed82e8804b002c029803f0082009401d80391a5d00eea6d843b00a100e60128c3f002633d40298cbf006a418c38787a51a4e00fc00583c91e6a44e42da812b1a750096029800b007e01040098025009a00e47f3805f0076032c64e9069019233da02fc0130db6014c0308f5505be002c2ec80d70d261a5401c8fef1fce0134012803f008219f433d8691019a018c01a906300be1c543ad806700d234a4a708857194a19ac0f7806f08da17340ce406f802605cc153406988ba02c412e848680cf035c34a869717be06b40a88ca506f6215c68782651a51018e06680d700b2010434a86971976113c02f803318ca2f7c0d68151193201c40318715196e1d6c13288571981018601c8fe7009a0094029800b007e0104062803b00c232ec625803100bd01860628fe7008200d483187110e3a017c7f88c5680bf176400986930d223cd440885b51eb209d427a8b41046900ee029800b007e01042ec801319e232cc01a881120de134c2da8c7d06ee09d201cc04d004a014c005803f0082004c34986910d2a10bc2398467088e3f0406281bf007633c46598035102241bc26482af0bb600e201dc0c5007632ec625844f00620e4c79a881105de0bb42da84cf198a32dc80e8cc0807700d483187110e3a00ec62b8f350b6a16e43228c5e809b00940298013009a10bc21d8447197a33cc0a78c58809b0094029800b007e010400986930d2a017c06b94db009a349465e8cf3080200d483183c30e1e1c543d2875b227234d422f84870182159c84981bf1f8e329a02fc02500a6002c01f8041018a004c0288cbd19e631647fc8f931fe1014636e86930d2a0f2c028402580a6002c01f80410dba1a4c34a8025187a0f2ca6d843b00a3035419890db11d206f2020c5d90cfa19ec18685cd0081009602880131866009436e86d500be035c7aa848701820afc2b39093185a15fc0f981e7186d017e0288fe71876014c6178013186600fc00585d90d221a5436d82e5184e0b347f8871f1ec251fc43a85b5099209d45a0838c80a330ec1e4802500a630bc0098c33007e002c2178447184e00ec38f8f61227251fc62285b501f5013e009823b189e312c1608c4c80831a4434980130db60c1416f800713ca038467d8cc5058233a201fc00b0bb2014c067400b8cfa19ec34086910cfe002c22d845f08ba11b45bf84e5007e027408f8d3d1a7e17e452e403f81fa002c22e867b0d0219fc33e845b16fe11b4272845f01ba033434886950d26014c34b8cbf00be349c6978d3b1a6e00d440f88111126297450e837d0faa098a005c0fd0016014c01f8d39197e103c68f805f00820bd46694041806a004c67a90630e1e1e9469383c51ede033402c867b0cfe0bac0f8949f07120d7c69d80e3203a34dc27284552a420d6c810812f191100fe07e800b00a600fc028840f0082019c037808700c2004c36d82df0f4a3d0c055804f0d221a543ae8069199e331c95188cf0582132466a891d0aee02744f040ab995e3d2c658406f81561c3c3d28f4300de004c078804f99e2332467783c5009d03c63ae8069199e0f1495188cf080e132466a845702923362033c053001603f401f8051081e01040338287010e02ac38787a5193e032c0b28d0119fe379495188cf08ae132468381491a1502ae0098f5320c63272043c0df2275019e03380618e1e418c03040678616103c3d2806f00ce337c67092a3119e0f142648ce5080e079c22b8ea9063633a2037ccbb19720f1495188cf080e) (q (ReplayFast.packedGroup 6 0x3c6a02bc0010cc9014e000866280a300042ba404f80021b82026c0010d1d010e356899e8083145c9ff856c807f0a24874403d807a43dc00c403d88e60fb4286808d047e015401581e88077000434488f6804b39e452840098ad615c400481c7064d006e72c8a211cc9006600c922d003200944d08b0700362c0458582c5007e00ec58185db01522c1201dc025003217d401d86b1007900fe00c802500760b140d9810113422c1c00d8b0116161ac456683d904be2c0c2fa803d9f3201ca01dc019004a0b140d9810100362c044d08b07161629542398b03159a0f6412f401b816a28349d88019004a237436b86f70052006c6ba892f0136040405a8a0d020a1ac40988aff09fe18049e8803d16162684583800d160619044ab88f91b9d009600c802501362c2c577810100762bfc27885af007b00640c78b07161618c4582403b8032009404d81011616063c5838aef0a6a1bbc52a813116061acc31a8a7f007624bc08e84f5025a1904701403b82160062012cb0b00322c040128a55160600ec497911508fe14f476f8b0680770064012821502a200640128aef14aa1bbc29a8b0116160e443068a7f023a04b423f8b03160e18d42ed86411c0d009605a80251616156c580801915de2bfc5068a7f0a8a00ec49784f9025a486401e853906de37fa01dc01900761dcc583403b80322bbc57f8a7f0c1a0e6c76389db16060404093826c80670ac44394025a45a00665858b09002a00641d782c8803300644d38189004900c63118095035e0cf42358193077e0ea2012c33d161200444158ea1105a202458289e716062c045828b09002220b440487f700421a6c00c86c50a1e02044298acc80332c2416280a7160e2c24585869b002a00444178b01160a18c419e8314802700040b6400b816a2842004c1ed0ae1000e0548d68800319fc36d86950d221b5433d86dd0002000c004807908264e8400580010826000c9d080130db61b54336807900121a4434a88cd045e03a41428d0b19d6193c684400b899213ac08382f118ee31c422987c500150026001800100261b5436d8f8b0012006400180010d2619f433d86910d2a34e403c82f11a0a31cc14285cf02410066001800100261b5436d8f8b001232240098cf5000634ec00086930cf61a4433f8d390c9e349c27593a10b722c9c03c831f0959002e2dc8b268013000414d8d0480070004004828f000600c408384c900320094004800100261a4c34886950db61a5c005893b06c6058427a8a3517220a6c03b8cc3009a32b411681f9007e0642018c01900a6002200cc025001200042ec80310bb20024000867d0cf63e04001800100f2041c26486930d2201440904003804a00240008003003200c61428cd31a7219f433d86911a4e174c09f401980120a6c00040038012000414d800100261b7434886950db61a5c005801905ca000c500803106c60e340fc9159009d00c600086970d2a01dc004828527ea03b40138a2d008a19ec3408259204a0102001c6db00260064172800b004a002400086dd0d2619f436a86910d2a114c001899d071a0a1423f823713c900663488025001624ec00480010d2619f434a8285006600c401d801918ca167c5c8826109ea11fc04c82370c81006600080430dba19ec36a86910d2a1a5c51681ad27ea0bc4013801904b215fc1b1403b80021b7436a86950db6114c0d682f1195a056c646403388220002018c0010d2a31bc0d682f11946056c64140038026319463482cd000500960048001004a05f405f8001001200940be8031053600ec34a867b0cfe34e4272888080630024018803280a7014c000403180760024000802502fa18b405f8f8710661c2402b803b00120004012817d0061015e349867b0d221a5433f847f09ca23341558224807718b429e803b000e2b1201dc0130db600240008025051e03640ed805705be05f434a869700b2292c02f829b0075017e4878501138901660048033800200940be86970536292c69c40258012000436e8025006603fc02c800b036e0064a07829b0992041c69c40598012000401080791f7d014e14d8d3880670024000803302ea05ec96d4033804a000400486dd0daa1a5436d80191f7e0a6c01082f108a5006600480010cf61a0400c8fab1f7d0096004802500a61a5400086dd0cf61a4434b867f0016280401981a705e20a6c29084e9084a34e469b80210289014e0008413000e013669e8d391a56133c083403398e600c633d86910d2a19fc2728362804b1b7436a857e80130024000867b0d221a5434b867f1a0a002c1b184c909d607dc07693f4801701e40004009800219f433d8691082634246828d01001200142e985bd164e01e43e24009800234143488695061a3aa410680791375000600080090016004c36a86db0c16120c22e80250cd9000634083a90016000430580090016004c36a86db0cda120c18480b08003002c33e867b009a3dd43488001187630c4102860b18850006005804d00121b6c02f84650c9a004c36e86930daa1a5434b867f0062120c23f847501621974173813309920a8412982bf05c2069c0298ddb0066319c229813d0001014e00980a519e900c6004800b0cfa19ec0268f7500be00c40098691090602c432e82e700a633c467c8205199100c60198037006231bc0d38c5480a70334005864d0e25) (ReplayFast.packedGroup 6 0x2baa088c0070a31043e00382928217001c1614107800e2dea081c007023d04060038a5c81fb001c43f40fb800e4d9a07cc007277103d60038b6e81e3001c5e940ed800e2ef2075c007147d03a60038b1481cf001c59840e3800e2cf2070c007152103760038a2281b7001c5a340d9800e2b62062c00716b9029e0038b4a814b001c50c40a1800e2cb204ec007151502160038b3480cf001c6124063800e2d8202ec00717ad01560038ac68083001c5d34031800e29da012c00713a100860038ba2802b4f3c0604011a7d60062004c4970031001e003809d00aa002400a81e90572039c9ab8ea88013002400c8007013a1d4c01e801500220cf4012804100c50026003809d0366125c0e84007813a029c04280211266018c033869b0062291400c850100120274010806f0336001c00a92110766017458e403180422b8a004c063006202840038021010a25ac78588350fe220cc384809d057e2c7458688970011028604e872f002a0084042896b1e1602d4012833d00820382018c09d006214ec04e86290d761bcc0274085813a029c05a8021000e2c8458d8015067a1a6c7c3838f105a20ac4048ea113ce2c641379383259a0ecc579924521fe14f40428d8b16390276046809d08fe019c05a80071f0e20cc384918922064e0204ed3ad00cf019c04e80b5014e4eba033c067016a285c003813b1429027605a80211421019e23f80b500422844053808c80c700845904041905e00842a080f90cb61f3c02081b3168610645e14041971a106459d403180620052012cb0d0043005400888350fe220b43ee87f70042009403384970032125424480c50a720104115809d002a00444168809004a019c24b80190d1a1a243428063018a16148ce82a900aa029204ec0670d1a009400a8011092e006424a80a0808346b42d483d704720b5c33a80ff098e027402040a59d2e099c05240a1805e03e45974041805e2c4429f804080cf00540128927004a42940108011105a1fdc1eb85a10b0247a48f8802507c6019a031c06301420054008833d105e036406d8ada809b130c02640d980c62b52050c02500c603140d980a10c46001c56d8acb0ea2040c56740a180c62b5a02dc49700b5009600a806301b2004404080a1105e0cf456a8ad7004a036e34d83328143004441687f70042172c33780a0804b0364040802100c62ccc56d8df51ca6091c012893c81430044416802107b2095c05a80a081b30084008882d0fee0364115806301b60cd40108011105a1fdc8d68ad481b70084008882d0fee036411591ad15cd036606280d908fe020406280630e5e02d419e80dd01b6038600c859702524e1a06ec011105a008412b810e81b7004441687c10632468450381051251019e0338b2280cb0f9c03240d9864a0e3c4144063818a1aec031847508e61bca06ac53b032e066c46140cf820a0202064c51f0031031e4248018818b02d400a8007018a4ebc34d943d002220b43fb80eb27f635a42c291e910a646b450384ab1ce5031605a803d011a04d406387b701920cf406286cf0031032606386bb016a050c15d897713d22262063c0b511da0064062d3af000e3e1c003882d0fee11dc0468de90f6e205c07c402593e2005401280c509fa3bcc0404025804a07fc7798ae10282031c00c848d0192033629e84e681930cf400885e9162d00960fe8024818b00840f587ef0a7a4d1a05fd16d003102a65618abf22be2a42024cb9f167a012425c4073a44e0062032c3fb214d018625a8788805f2bdc035802f017e188c37680a9159601cc030801915e2106457e8541278217bc57a402f816a00bc53e922d00d500be0178af10a6a2bf40328af315f202a4565806b14aa18347288af50d0a097c1eb83d9097e0202017ca0b00ca2bcc57b858515f2031401782a915fa036ca0a880b0a7a4fdc9a8402f8336159c06992c90756118401740c581522b2c57c80c915ed019657b8af9017e02a4565806b018a2bc43008065019300648af8afc80cb165c032879e818b02fc3138ef900d502a605480bf934a0ebc13840a98152356c57940a995fa01ac05a8a0b075e269431480950a761ff40258af915ee02a405f85d90bb6006457a819b245a1abc0dc8f991dde266c7518862817f01ac05a8a0b075e2694314804b15e21ff457c8afd015217642ed8af5007a1abc0408f99017e24b2035cafb00d620b4008801480d72bec035892d019223841eb80c515e6001c3fb91e915ed032657d80c515e6001c05a8a0b01022bf447e83af1f0e269441687f71012095c565850f15ed031605a8a0b01922bea035c1510d7600540668af3018a02044dd8afd002220b401093b51596033c00c806b1ad1033e0728af900062bda062c0cd018a2bca066c0b5141603261d780a71349031635d809d04e22bdc57d80c5002a004441a87f110563a844198709105a2024010822315e2222c0048af90d8a2bd46b28afc801315ac328865708b20bbc00440c595f600540038af7002220b43fb83af23d246b44d283d70456441426380550246099c42c40bf89fe04144c340018002089a048c001012102ae00089b8814b00042b7409980020db2044c00123fd021e000854280ef00041fc407380024892038c0010e8d01be000928280d300046c0406780024592031c00123f1018600090a080bf000492140598002)))) (q (q (ReplayFast.packedGroup 6 0x356c068c121020203642c38085107e034407540c7875a0eac0f3912e818306240a08139018e3004379814b029e15e441381b90116030415b8087075a426c346834302aa36e481940f988320362075c081036600ba06bc48d0235031e09c814100b2004400c868907a2189c0fa8a1f21b616c202cc14102720562028c19327ce44ec70b403f8c52050401cc0511c2d00c6062863100c500961fa80310a72002c90b802507ea00c42ec800b0d5e174c02c88fa8063002c01286af0bb2191a012c3f500620f8c012841100161764853813504ee09a42e882bb111d00c600583e30822176485382770c9608cc134908f05760a8a012c00b0bd60fd4005864b0062176401f803d230a0f8c1fa8411001600e405a80eb03d2441c08a826905420ebc7eb8024807300c401f803d230a0fcc1f1841100160f5c06b8133098200f48c38039018e03bc4ee85d9016a09a41508fd701f5035e09d803d090e035c8c280a1007a03642c2940d04b61ee43da853f0fe61fa48b5919d016a08ac1548a0f05ba03e201fc00b0bb2117c2e883f504d207a201cc133019100c600585d907ea07a413485d10cbe1964823400b807e016c05a803f07e604ec01c800b0061045e11982a105ba099c74a40318062039a01fc03f00161bb443d403f8016045c01f803d0bb20d7c2c5816b039a50d40a68b13166600bc49c84f90a8a390208bc03f245a2a249ca86ed1b0609ea01fc5d9007e045c2ed8fcf150905ae4d482310d620b6a08bc5d9007e0fcc7e78a82807f002c1fa83e3007d020e0048133098100fe01e864d06be162ca3383c1031a429a005c3d7082211fc1fa83f307c605bc0b9803f0106002c2ec8e510d0e1b4c77085db016a09548538357057208cc114408388fe1764728868708da02d48c490a704660ae407293e70c2900fe2ec847f02e6394434386ef100e00f401f8b1d0bb2223407f8e510d0e3b8458c81170f0a4b9c04192d2822f176444686ef100e3a8408b932d005e14f42a3816b2915045e3c5832f06be176444686d325122f2460d897b022e16dc021403f807e176c57a85db065e176444680ff1dc2306c49a81750f0a1e2c778816d214d05d61d792e7135a020e11590a705720394114403f8bb222341af86d325123b845928ad7005e160c1d789b1183624e408b87b50872429c08a8083057200fc4bf4117825a0cbc3c590cb008605ac2de81171bed05ce09d803901cd05be1f9816f0bb23f3c09d803908fe039a0b7c47f150a2a0c2ed8a8882db0ecc77c8023057218aa0b5c5770346031a0b2c02b1281058e24689ee82bf14342b2415d8a1a15820adc50d08550066290801882b3148c00c41558a4a00620a7c54f0031052e2a880188293155c00c41458ab200620a0c19b003104fe2518018827b129400c41398a5e0062099c52b003104ae2948018824f127400c41118d4a28ba083c33d0301039610f80e4820713c448a40e584ce088206ec4f10b5d034e2c284b1237a1f0c196833281a3161c35181c308321234405944326664f0a05fc06f006101f629e8541017d01aea5b913321fd019606280630922028202dc0b501f5014e029847f016a00c2029c05b0c464df411580b500ca016c02983b3014201f409d806b0242034c0c5819b01a20062069c0a101a6021408893c281a71614069852f082e06e49e1808300c6047c8ef406b80b601ac0cd92c9075a079c19e85f3285501ae03280b50456028403e813b003201ac0c580d18236036424682bc80d7016c03583ac810f0d14478406b8032028405a807d0276161423f822b00ca016c1d98623065a0cf419285f305c2020c03580870d7a50aa043c019020603f409289be80d71614031811f093d01969d2805b864a02d41d180531c2e182c050807d027616141cf82b907460c1c23f805307661cbc03282d3037214e4297859d11564a6c31680bd077e078c39580d100b50196397860b014201f409d8585073e0ae41d182a908fe014c1d9862305ca020c0188065077e078c0f3877506b22eb40438019020e0494081806b0c5a16740db80ff026610643de919c80d716144e792d100c5019618388aa80a70c9402983bd00d5014e029806503b2188c15d817d02e60f04451830f060e0c2c0d791d5255206c40d28291075a410c0908fe31fee034c9268219025502a603c93b280a711fc0ec80df040601e4311806b061606bc0d88053054901ae0ec88aa80cb188c028405b8032040c092810725a2029c1248d7d00c500c63118539036600c404a80e50ab6425c70f805704260192026c199003100c643d81b30062049405081830276161404280a5013a00bc197804d00b600640888a2e80b706cc2cb819b25764a1c09c82cf05e63fa409882bb075604b41698dde809b00bc07485450c461764334824b009900c60d98031067a016c081812b009b17c409040318306028409d858500d606cc19e805b00322664081855b091e00c404280d9022204ac352883f234a40ec090862d0fbe0d241a586b70c7e1fcc2d38dcb07ae048c026403180320284093803101ba1f843f186a50832200c42386e92266186a035c1b300d5024e3148fd71f46024a003c0070151012600380488277001c58f4133800e0b62098c007127504960038124825f001c10e412b800e08f2093c007029504860038b26823f001c484411b800e) (q (ReplayFast.packedGroup 6 0x5041d4405d92da26042a28af480a7014c791897280a7151c029405b95ea2abc2a28abc80b300042fa8a8e80ab13e427a8ae080a715044ac40518bee0002027c6090001012630680018002016a020c40d01763c3201fc4f512e2110a01dc48b0d4a1d7a01cc1e702b900c60ee81d5030d00a657a854708f9009e10b80f7028d008e0a08018803f02d400f81b301f5007e00f90bd0db24552010c1db02b9007e358914b0d620b6c05a922d021a03ea00ac15b28d604e400c40078afe09340af40018142005400f83a3076605040c9818b018204ec00089b523aa001c01081b3024a036420c80850c6243fc7958a38804316140134007800e01bc0734001802a007c1d080070746065c0a0806f077a008c0d986b9000200c4010848d0051000629a8629012a38940008fd68063008c0d980c10276161400a81410316009e0ac863101b21064a21811a804700bc00f83b3002a05040c591130109007e00a8141004e06cc0208027003e0e9c011868d1281007e00381b3002a05040c9818b00de030409d82a90142161400f8031101e200c3f188451d5a036c03189170189009e00a8141004e0e9c05082b701ae00a6060813b0b0a00540a081930316001c03780eb094e1f4406c4027802a050406b8007002a0e940a0818b00de009c05088190fbe3ab406c91d50626039c0758654804f030419b80a5067a04ec0508585010a4d4404e4015800e14d403780c10276005401383ab254a48441d482a90d1a0cb41a280a10b0a00e4018880b0f8600ec02481b3007e00a40db4049824a1fe4020c48f005d00fe0fc81ff028e0cb429a812903760b540278579249a03f409287f8807714d4047893f037600a607f811b091a0152013c007007e009c00985791c2d009e003803f00a6030403781e70766005401386850d121a341d690f505520ae401d8e9702be01641378996804f001c01f8053018204ec29a80a10b0a01bc0f3853d0766005402880290226021c01389eb014a0aa414580310262202c40187c3108a0124338848d0dd20102024c049020a015625b80d880a714d42bb882680a3001c03780c1007e079ca5a853d0766005409d805300a243d41e086870d160c2c2eb80d1014101460508585067a02441d6812102020aa401883fd1016019c08f87f3221100fe01f8051127e009c029c16503e9009e013894080a3001c02880398c5200e2028c03f07660054003806f018204ec028811f0216015402980a080ab030409d83d901b1014e071841910d24f0c07a93550241014600380c1002a01bc09d8051067a0eb415480a10b0a00c440587f30f8645ac0329359010100c630b919d00610146029803f076643d434384e500a1014e01f83b3000e14d40fc83bf03c6220c413805303ea0454273805080a7139c015894100a3005407e8125000e01bc060813b01421614028832d1042210407390ff01090146060813b0142161400a80fd024a001c03783ad055202d405280510c2e273c405805d1e020152028c0eb014100fe1d98015000e01bc29a80c10d0a1a341d682a90572014c05780bd275207e44418051104e3aac091803f0fae07d404c80590bf20c5a02cc0a1027604840808109025e273c3fa811f0bc5014e3468007075a0adc754403f87a2056a00fc2b70fa100560038535003e005402c80190d0a1a340554015800e14d400a81b900a6080401f40538a6a0eac1d482b70d1a424c0a78018802b001c29a808f0116014c0a7806902960052034c0070a6a023c029808b007d014e0088019027e07d201fc007029e28cc0348084803f00fc003c135018204ec050800702720504042801f00a60eac90883a905521a34343868b02aa006420b853d278241e40908803013a3ed442286a72199007e003813902821bcc027808907564a941d482b705aa1a341a281b90376055400c946b08c2007c84c8ea3036604a2044c0070272050404283b300d20ae416a839f037206ec4cd81d9011201640aa8ff7027e04f404b40898142105c9e181210d6e0224a3584270022025e77781191d9501a61d980a1027205041d6868d0d0e1a2c19e81550032105c063900d27860c2c2eb8120800f04d40748085018204ec050800700a64a9405f80f9254a02941d582a92422161483c809d072e0202003c0e70c9a01a404280e9018204ec0508631000e029c20c8869147203b440581b30fe61f0c0878ae1252a4d64032c22b01fe0d3c86980a4800f028431880c1027616142a0915f00ca036c0d980e3091a001c154941507fa025c07040078a8219341d583ad07660cb419e89bf0d4e001a032d15f0c9a123c35280651082202441092c7296d03a6074816303160214060813b02d602d405280a10b0a01a40508541000e1a9c19780f122be18c4a378a291082036c3ee81b322e6038a078c0c5083240ec088848d01e206cc010416b82d602140b180e722be02820b5c0850a82058c0c5816b036600f406d80651f0a3bd20b5c16303160214060813b02d601a6379806882d70cf42a080e322e61f843f18803108e028406280310fa644cc3754163831611d406c8053010a030409d80a10b0a058c3ef87e1100646741549089074e029405f833d02360dd404e41638832428c97d944705c603b20acc0630082047c0b14135a68601a2060c00d018103ae07386310109030606081890142) (ReplayFast.packedGroup 6 0x2c443e990ff0b0a0aa41d9875f091a0222023c7e91d421bdc12883450b0201ac5884019813a23ac00c403d87b2521200ec0a301a2007401e8047003a14c4029847f0092039c34380a3049a044c91f8fa30e1900f6054910507c600f4298909d009203e40d3807b21c9011e00e847f007a026c02480a9220a104405190471282045c315401d803a014c02480a3208e015c02381e9017a0d0c0c6868300ce016c0428229021e0b5404640578152429200ec0a90a7212fc1f180a3009202f4050909d003a228c127401d803a012429c80a3017a028405780b30176017c34384931dae015c04840b38146012405e8687014243d2057c0a3009202f434380a1007a162c87a401d815214e425f83e30146012405e80a10982427401e809b01de00b40578487202e0072057c0a310f502a602480a30d0a02f2051c0a307c60fd4034803d014e025c2c594670782093a051c0a70db212fc24c849b00d200f403c8097082a01d42c59467005a0f040c64083801218d43168069016a2a240788142809f01a449140098c6e142c31b86351656013c05785c10b7602a42c1832f06be18dc31a86a300121b8c1b38b2b010620843e684e1003f036c0174009815e16ec05486370c6a02cc3c688410d460cbc2c180090102007c01780db1655007e2c1832f0d46122c051803b04e50026781836b003e00bc26a85471e62002409983d7097d02ce05785bb0152160c197835f0c6e18d435188211656020e06d802f091e122c0408083011602cc73e84cd1bf502ce26b84cb1c0102be05483af0b060cbc31b86350d4618b459580af010214e407589ae815f036c017848b10421e3402180f1004e2402054c3af015102ae2a08072815318dc31a862d01522c7407889aa8153042459540a5805203ca048c069009245a2007c4ff001d014e0138053012200f429c84c10d0a031445a409180a614e426086850092039a000c2550001022e9448000810b0a14000407981560002033c2950001017613f800080b70a3c0004053800200f40bc804900a6029402d847f10f5016e0008179007a014c050868708d222d2029c0c501ce22d2014c051005100c6246856d0fda1f043ee84b322e603fc0c5941c805300040458001013202f4053806901da3bbc98c80290db21b5c06388b501be00f404a9167037602d4516803105ca389413f805307e2387c23190430751014e51680a7049d00c6120824e8057029c36c810a8053026405e80a70119009e0458000800b13c400240219dde0082012c6d9114e2f5200dc1e3004d005e352848b0a8a488a005c583005e24c4040848b104242aa002d0ad1db1000607d80e90202019c02480bf01221b6434280011cc2002c72f80050166119c22f80c11cc600a472a40058002002c72f80491cc2006c0348067020203a407d80171f7a463c0728e631bd600142dd8af500b604b402e40178002002c72f80491cc2006c048868700d2019c08080e901f6085c1d38e9520da02dc002802b1cc5002e02480910d0e019c080800a80030124048868700ce0404000800b88ba0f92000c10100ce01a402480bf0db202443428687003603ec0748001001600c410b8025095202a400b8414806312a402a84ff15e1005e05a801700a603247498a00804b006c00584a90092024434280bf0db201a403381010152000407480fb08220094a1a814d043600c472f80179bda395c2698085002d00c6033810100a647dc06440258822006c00584a9009203ec0338069015203a405a80bb015e162c77b88c50655006e0348101015201e498780fb00ce162c05780bb00d2012405480e900f200c477b8e170655002e02480910d0a02fc36c810101d20094730801b15ba002c25f40258092024434280bf0db201a40338101015203a407d801b15ba00f426084bf0016162c8c3901f082238547328d4f261e26f200dc0810092024434280bf0db201a4033810101f600f426084bf0b16461c80f80250035044e053857e81cb03944a540a9809202a2088c09d09d6139c010812682173cec74440eda02e412a060d4670b16461c7a880c88153030407680bf0dae0244343810b022203a41d483a703aa3a5405493248223405c451913b0dbe250c4cd410b81820232000c0e901f6019400080bf0122030436b868304a216ac1f78592805716ec02d40298b7200a200ec02b003a0d84085818d08f618aa087c53903720e8c16e808c821b13fc040400192ca0002085c351000104260c780008097012c00041019236000207ec527000103ee3c3800081f32234000409b8136000205cc0b9000103de52d800081eb455400040f190720002076cfcf000103ae490800081d3500c00040e79ca20002071d04f0001038652a800081b7268400040d994ca000206bc807000103468028000818f17bc00040c5a0060002060c6d3000102fe7628000817b1b2c00040ab8d920002053c6ef00010296363800081431acc000409d8d62000204cc6af0001025e376800081231b44000408b87360002008c01110bd00e6000818b0766159c45189fd0282150401c93ab2226210451387dd0d6213a42448516811305041d5408791462702042c95f15ea3b7c4b14069a45a0002020cfed02720504020887680cf085400040238272008a020c041148e04e40a083a90d1a0552032c6030001003e0078a0e80c7))) (q (ReplayFast.packedGroup 6 0xf6402480010106025c07a8069005e11fc0818a80801301a453c4007800e283c024847f0001001e00e80051422020400383d90092281c23a8000800f000c01389111436036c00e808109fe00bc00c8016800b0424032800080070124000c0270006000405a893d1272001c313800d06be24dc0028d5b126224a4004915f00a50036000804e8013007431880dd0101001607180d9009600bc002812a800f000405a8898800b21a44944003800202d444c801d000e000449980050c52025449e80b5126e000c2ed8935005244ac06a8e16800b02d40008007003a020449e893312520f64004893104be001449a802f113202640d48069026e035c36c86d7008e1a2434684a124b601dc7eb805d011e0b92004c01d0102038c017817701c224d2003c939000302d400e8001019e0022000c00700020034034802500120ecc0718a0f09fe03fc0a880d70db23a24007814103260334018400f87523a7492640078002038c507802509fe002407f81eb00e6286c2a080d714622f52000c001004a285c0178a0f143605c43b64001802200341d9800901fe05441af853506de004c0078a41025a03845358001000e01ca000c0e70d0e38041d38001014a378c2dd8e02800f14d405381b70326001a007c00d076600bc07380990d0e293c1d480630106062c514400d801e0034009c01d00760202006c011001e285c1af800d0052004c45186df1f7a05441af91ab00360064700401b82a20d7c8d5801b025a282a00dcde70c9e380a009c151001a00441af800f235600646f9400f801a0544008835f01c6035c777802b0221003600e815100220d7c00480ff001a038c06b8a0f0db2004c007816102ae28dc5ea8e8900723752009c00d01ae1b64071815100220d7c00480ff1d12272404280591436054407f835f0db23a245ea8a0f0d4e004c0a98a131be6020c1dc8e02802702ac757400d8012004c507800d003a003c02a8a26801b00740408a1b001a00ba009c01106be002407f8151014e14d4009811d1391004e008835f00ea021402d80e70d061a1c24080a7001203fc29a857f036e093420880ad03c202c40af83d5010e01340168229056a0c2404f8040802301a44fd400d9efe054c88e4009801a038c05a80690012004450a8a1b014e004c01289ff142e27ec0178a0709ea00fc245812b180200f4508400d8012003400880b5141e01a401284ff076628540a8801b0046260c0108a74804b0074040402187660082011c01d0045008600e80b5142a006c507806902a2020450d89830186014a00dc01d141e05440f5810d142e286c00d807300ae018c1a283e8803700740408a0f22be01fc503400d803a002405a8a0f142a01a400881510042228c3bf801b021a020450b8a1b13f6445c02f86310d4e00bc70185b50b0e0034072835506ca391a010c01d02a202d4033944d00d20044010808b004a00a498c8eef0c9209d475181b4804b00740348067002202d4010808b02a228b4a2688e7008a4542010c01d016a01a40a880d7004201ac5d8802480d7007404e80b502a2239c15693f4804302d403481a31e7600341d480212499019e00e8009016a283c0868dc680bf054450784ff005e284c06b86d9008e261c093404788923a248d8404181c20d5a01dc4f5005d006605a806913f604b40174011816a0044071808c802300749d7815100d200244ff808113f600bc24584f5007e04b48cf87bf0f92050409c87cb0e9213740b3853d03d60042004c069003a006401d80e3005e1a9404084f50916029c00483471512050c0098a87017229e4541803d87b2034a01dc019007600f400e8069068e0544023805f0766008e031868d00460034020405f803a02041a3911700a700340174047803a020427f8986807b00241a38069028500ee004806915010066004801580d22a32004c01d065e020400488af002a00bc09686ad091613d487787450f1a1f340b381691de2010c26e84df038e032c17b845506a61e5c1dd4015803a020400480e3162e13fc0a8834706be4eb400691a1091a1efc00a9379255e2ca200ac0e3013a041c10b82452362139c4778d6f0ed5003600e80f50db2049c00681410292051474e815521ea28b41a280930029002600e86a701020cbc1af834702a200243c287bf0fd64b9c115919f005e0274071803b09fe02f458990fd0dae2c44318801926b212341eb80f7161a16142cf86530f0500660068149028a006201dc01d0102467c01792e7068e0d7c8d080e30456054407a800d0a7a05240a2856b00331b5c87e8fa325de0b94477820a801b049c07a86d90031002600e86a701020cbc3c587cb008e0024071802f007604b47788043091643bc26e83b7076a083c26f87450a9216fc0b3816901960d02004c08d003a020402993f1005e011c197807d003a3a8435380811e061b941d9862d001a00245958b25005203f4127808f00ae14543078478801b0074040946f265a2c8c014800d01fa2c6c127808f00ae0e6401e8ad480af050409c81b880a7011c5898b11003a0d1c87e87e91d421a9c04090ff0766014c115824325ce2c343c487d30f8e0aa48d0808880a743f43f487db00a60aa4a5b87d30b0253245864053803a020471280890756523c5674047803a1fa475086a701020d1c19784f509fe00bc07180d716261b5c87e8047161a) (q (ReplayFast.packedGroup 3 0x2e00e80db005e002c0068081000e003c5698b0f00662ca2007c00901a1003600380e1164a01bc1ab400b800e2c6400580510001002e00380c71631002604b80790001001e0248001003e001c0248001004e009427a84f108fe24c2003c00d00120124003800f003a000404b80f50d560cbc013893d08fe002a007c0490002025c07a8009000e0094007802e801b007400480490002025c0028027000e03d40068933005e0204007c1050d560cbc245812d21de1d143c687cd02d2059c778804309ba137c0658403070a3dbc0368035006e0184973400d802624ca004c069000a2a0c00e80810092000423a8009002a) (ReplayFast.packedGroup 0 0x16a00140048071000219340014001800e002c00080511649)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36983 : (runProg 6 (evenMask 217) (s36983,get4 s36983 0) p36983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h64 h69 h78 h84 h93 h96 h99 h100 h104 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s36983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3789,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u78 Z799 78),Z5319,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1763,(R Z5852 u127 127),Z1763,Z1763⟩,⟨(R u100 Z2706 100),(R Z7288 u108 108),(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4338,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1002 84),(R (R Z5436 u32 32) u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6198,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u121 Z2953 121),(R Z7830 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z444,(R (R Z4771 u32 32) u96 96),Z444,Z444⟩,⟨(R u71 Z1163 71),(R (R Z5626 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2258,(R (R Z6542 u28 28) u99 99),Z2258,Z2258⟩,Z3326⟩,⟨⟨(R Z594 u108 108),(R Z4897 u127 127),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1390,Z5769,Z1390,Z1390⟩,⟨Z2507,(R Z6894 u99 99),Z2507,Z2507⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),Z5370,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,(R Z5869 u117 117),Z1902,Z1902⟩,⟨(R u126 Z2812 126),(R Z7561 u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4451 u32 32) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1019 84),(R Z5472 u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u121 Z2125 121),Z6314,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u78 Z483 78),Z4797,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u84 Z1215 84),(R (R (R Z5642 u32 32) u96 96) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2344 u125 125),Z6622,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3378⟩,⟨⟨(R u93 Z644 93),(R (R Z5236 u32 32) u96 96),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1485 93),(R (R Z5785 u117 117) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6961 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z902 84),(R Z5389 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1957,Z6018,Z1957,Z1957⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7615 u99 99),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4546,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1077,(R (R Z5505 u117 117) u127 127),Z1077,Z1077⟩,⟨(R Z2185 u108 108),Z6390,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z529,Z4852,Z529,Z529⟩,⟨(R u121 Z1277 121),Z5718,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2404,Z6710,Z2404,Z2404⟩,Z3428⟩,⟨⟨(R u7 Z707 7),(R Z5273 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5802,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2632,(R Z7097 u28 28),Z2632,Z2632⟩,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4239 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z942 u20 20),Z5406,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2018 71),Z6102,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u104 Z2914 104),(R (R Z7764 u28 28) u108 108),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4630,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1126 u94 94),(R (R Z5610 u32 32) u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2215,(R Z6466 u99 99),Z2215,Z2215⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨Z559,Z4874,Z559,Z559⟩,⟨Z1352,(R Z5752 u127 127),Z1352,Z1352⟩,⟨(R Z2451 u127 127),Z6791,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3491⟩,⟨⟨(R u71 Z746 71),Z5296,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1739 100),Z5823,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2677,(R Z7217 u28 28),Z2677,Z2677⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3803,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R (R Z5342 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1789 u36 36),(R Z5857 u117 117),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u84 Z2710 84),(R Z7322 u28 28),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨Z270,(R (R Z4431 u32 32) u96 96),Z270,Z270⟩,⟨(R u84 Z1007 84),(R (R Z5440 u32 32) u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2083,(R Z6218 u108 108),Z2083,Z2083⟩,⟨(R u121 Z2961 121),Z7841,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4777,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u71 Z1171 71),(R (R Z5630 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2266 u36 36),(R Z6562 u28 28),(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3335⟩,⟨⟨(R Z598 u108 108),(R Z4903 u127 127),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u84 Z1422 84),(R Z5773 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2524 57),Z6899,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z859,Z5374,Z859,Z859⟩,⟨(R (R Z1921 u69 69) u117 117),Z5958,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u126 Z2818 126),(R Z7578 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4459 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1023,Z5478,Z1023,Z1023⟩,⟨Z2136,(R Z6334 u108 108),Z2136,Z2136⟩,(R u57 Z3032 57)⟩,⟨⟨Z490,(R (R Z4827 u32 32) u96 96),Z490,Z490⟩,⟨(R u84 Z1227 84),(R (R (R Z5646 u32 32) u96 96) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u126 Z2377 126),(R Z6642 u99 99),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3385⟩,⟨⟨(R u78 Z685 78),(R (R Z5240 u32 32) u96 96),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5789,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6979,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3967,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z906 84),(R Z5393 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 Z1966 104),Z6042,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2876 u127 127),Z7630,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4562,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1082,(R (R Z5598 u32 32) u96 96),Z1082,Z1082⟩,⟨Z2189,Z6406,Z2189,Z2189⟩,Z3115⟩,⟨⟨Z541,Z4859,Z541,Z541⟩,⟨(R u30 Z1293 30),(R Z5731 u127 127),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2418,(R Z6738 u28 28),Z2418,Z2418⟩,Z3439⟩,⟨⟨(R u7 Z716 7),Z5278,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R Z5806 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2652,(R Z7155 u99 99),Z2652,Z2652⟩,Z3715⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4270,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z947 84),Z5410,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u104 Z2058 104),Z6126,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2922,(R (R Z7778 u99 99) u108 108),Z2922,Z2922⟩⟩,⟨⟨(R u1 Z398 1),(R Z4646 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1132 7),(R (R Z5614 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2238 u108 108),Z6490,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z570 u28 28),(R Z4882 u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1363 u28 28),Z5756,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2461,(R Z6866 u99 99),Z2461,Z2461⟩,Z3501⟩,⟨⟨Z754,Z5304,Z754,Z754⟩,⟨Z1744,Z5829,Z1744,Z1744⟩,⟨Z2694,(R Z7249 u28 28),Z2694,Z2694⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z827 1),(R (R Z5346 u32 32) u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5861 u127 127),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2732,(R Z7413 u28 28),Z2732,Z2732⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4439 u32 32) u96 96),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u84 Z1011 84),Z5462,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u57 Z2097 57),(R Z6254 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7852,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z470,(R (R Z4786 u32 32) u96 96),Z470,Z470⟩,⟨Z1177,(R (R (R Z5634 u32 32) u96 96) u117 117),Z1177,Z1177⟩,⟨Z2310,Z6578,Z2310,Z2310⟩,Z3352⟩,⟨⟨(R Z625 u29 29),Z5200,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u84 Z1429 84),Z5777,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2542 121),Z6920,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z887 u20 20),(R Z5378 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1931,Z5978,Z1931,Z1931⟩,⟨Z2827,(R Z7591 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4466 u32 32) u96 96) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1047 u29 29),Z5492,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6354,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u121 Z3047 121)⟩,⟨⟨Z514,(R (R Z4831 u32 32) u96 96),Z514,Z514⟩,⟨(R u57 Z1250 57),(R (R Z5650 u32 32) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2386 126),Z6662,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3412⟩,⟨⟨(R u78 Z693 78),(R (R Z5244 u32 32) u96 96),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R u30 (R (R Z1521 u14 14) u29 29) 30) u32 32),Z5794,(R (R u30 (R (R Z1521 u14 14) u29 29) 30) u32 32),(R (R u30 (R (R Z1521 u14 14) u29 29) 30) u32 32)⟩,⟨Z2611,Z7026,Z2611,Z2611⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4010,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z910,Z5397,Z910,Z910⟩,⟨(R u7 Z1992 7),(R Z6062 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R Z7737 u28 28) u108 108),(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4590,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1105,(R (R Z5602 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2196,(R Z6422 u99 99),Z2196,Z2196⟩,(R Z3121 u108 108)⟩,⟨⟨Z546,Z4865,Z546,Z546⟩,⟨(R (R Z1312 u28 28) u58 58),Z5741,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2431,Z6755,Z2431,Z2431⟩,Z3446⟩,⟨⟨(R u7 Z723 7),Z5283,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),(R Z5812 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2662 u99 99),Z7172,(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3722⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4298 u117 117),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z958,(R (R Z5414 u117 117) u127 127),Z958,Z958⟩,⟨(R u104 Z2064 104),(R Z6142 u99 99),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u57 Z2940 57),(R Z7791 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4670 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1141 7),(R (R Z5618 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2243,(R Z6506 u99 99),Z2243,Z2243⟩,(R u126 Z3304 126)⟩,⟨⟨Z577,Z4887,Z577,Z577⟩,⟨Z1372,(R Z5760 u127 127),Z1372,Z1372⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6886,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3517⟩,⟨⟨(R Z780 u14 14),(R Z5308 u117 117),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u100 Z1751 100),Z5835,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u100 Z2698 100),(R Z7258 u99 99),(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3828,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R (R Z5350 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,(R (R Z5865 u117 117) u127 127),Z1879,Z1879⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7483 u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4446 u32 32) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1015 84),Z5467,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u121 Z2117 121),Z6294,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3018⟩,⟨⟨(R u78 Z477 78),Z4793,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1205 u20 20),(R (R Z5638 u32 32) u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6598,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3359⟩,⟨⟨(R u78 Z632 78),Z5213,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1436,Z5781,Z1436,Z1436⟩,⟨Z2563,Z6926,Z2563,Z2563⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z895,Z5382,Z895,Z895⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5998,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2838,(R Z7596 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z329 71),Z4526,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u93 Z1054 93),(R Z5498 u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6370,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u121 Z3060 121)⟩,⟨⟨Z522,(R (R Z4835 u32 32) u96 96),Z522,Z522⟩,⟨(R u121 Z1270 121),Z5710,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6694 u108 108),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3422⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5265,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z5798 u117 117),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2619,(R Z7049 u108 108),Z2619,Z2619⟩,Z3674⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4046 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,Z5401,Z935,Z935⟩,⟨(R u7 Z1997 7),Z6078,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u104 Z2907 104),(R (R Z7752 u28 28) u99 99),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4618 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1118,(R (R Z5606 u32 32) u96 96),Z1118,Z1118⟩,⟨Z2207,Z6446,Z2207,Z2207⟩,(R u126 Z3202 126)⟩,⟨⟨Z551,Z4869,Z551,Z551⟩,⟨(R Z1337 u94 94),(R Z5747 u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2440,Z6762,Z2440,Z2440⟩,Z3471⟩,⟨⟨(R u71 Z739 71),(R Z5288 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1729,Z5817,Z1729,Z1729⟩,⟨Z2666,(R Z7198 u108 108),Z2666,Z2666⟩,Z3732⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R (R Z4317 u32 32) u96 96),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z998 84),(R (R Z5432 u32 32) u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 Z2070 104),Z6170,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7816,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4706 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1148 7),(R (R Z5622 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2249,Z6526,Z2249,Z2249⟩,Z3319⟩,⟨⟨Z584,Z4892,Z584,Z584⟩,⟨Z1384,Z5765,Z1384,Z1384⟩,⟨Z2490,Z6890,Z2490,Z2490⟩,Z3545⟩,⟨⟨(R u78 Z788 78),(R Z5312 u127 127),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1755,(R Z5842 u127 127),Z1755,Z1755⟩,⟨(R u100 (R u84 Z2702 84) 100),(R Z7275 u99 99),(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z809 u96 96),Z5322,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1782,(R Z5853 u117 117),Z1782,Z1782⟩,⟨(R u84 Z2707 84),(R Z7289 u108 108),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z247,Z4350,Z247,Z247⟩,⟨(R u84 Z1003 84),(R (R Z5437 u32 32) u96 96),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6202,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u121 Z2955 121),(R Z7831 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z455,Z4774,Z455,Z455⟩,⟨(R u71 Z1165 71),(R (R Z5627 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2261,(R Z6546 u28 28),Z2261,Z2261⟩,Z3327⟩,⟨⟨(R Z595 u108 108),(R Z4899 u117 117),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1391,(R Z5770 u117 117),Z1391,Z1391⟩,⟨(R u57 Z2509 57),Z6895,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3837,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),Z5371,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1908,(R (R Z5871 u117 117) u127 127),Z1908,Z1908⟩,⟨(R u126 Z2813 126),(R Z7562 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4453 u32 32) u96 96) u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1020 84),Z5473,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u121 Z2126 121),Z6318,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u78 Z484 78),(R (R Z4800 u32 32) u96 96),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u84 Z1220 84),(R (R (R Z5643 u32 32) u96 96) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2345 u125 125),Z6626,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3380⟩,⟨⟨(R u78 Z679 78),(R (R Z5237 u32 32) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u93 Z1487 93),Z5786,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6972 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z903 84),Z5390,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1960,Z6022,Z1960,Z1960⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7627 u108 108),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z334,(R Z4550 u127 127),Z334,Z334⟩,⟨(R u30 Z1078 30),Z5506,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R Z2186 u108 108),Z6394,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z535,Z4856,Z535,Z535⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5719,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2406,Z6713,Z2406,Z2406⟩,Z3430⟩,⟨⟨(R u7 Z710 7),Z5275,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,(R Z5803 u117 117),Z1659,Z1659⟩,⟨Z2634,(R (R Z7133 u28 28) u108 108),Z2634,Z2634⟩,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4246,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,(R Z5407 u127 127),Z943,Z943⟩,⟨(R u71 Z2019 71),Z6110,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u104 Z2916 104),(R (R Z7765 u28 28) u108 108),(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨Z387,(R Z4634 u117 117),Z387,Z387⟩,⟨(R Z1127 u94 94),(R (R Z5611 u32 32) u96 96),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2228,(R Z6478 u108 108),Z2228,Z2228⟩,Z3231⟩,⟨⟨Z561,(R Z4875 u127 127),Z561,Z561⟩,⟨Z1353,Z5753,Z1353,Z1353⟩,⟨(R Z2452 u127 127),(R Z6808 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3493⟩,⟨⟨(R u71 Z748 71),(R Z5297 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1740 100),(R Z5824 u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7223 u108 108),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3805,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z819 1),(R (R Z5343 u32 32) u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1790 u36 36),(R Z5858 u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u100 (R u84 Z2711 84) 100),Z7337,(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4433 u32 32) u96 96),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z1008 84),(R (R Z5441 u32 32) u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u57 Z2086 57),Z6222,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2962 121),(R Z7849 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4780 u117 117),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u71 Z1172 71),(R (R (R Z5631 u32 32) u96 96) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2267 u36 36),(R Z6566 u28 28),(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3337⟩,⟨⟨Z599,Z5193,Z599,Z599⟩,⟨Z1423,Z5774,Z1423,Z1423⟩,⟨(R u57 Z2525 57),Z6900,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,Z5375,Z864,Z864⟩,⟨(R (R Z1922 u69 69) u117 117),Z5962,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R Z2821 u117 117),(R Z7588 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4462 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1030,Z5479,Z1030,Z1030⟩,⟨Z2138,Z6338,Z2138,Z2138⟩,(R u57 Z3033 57)⟩,⟨⟨Z493,(R (R Z4828 u32 32) u96 96),Z493,Z493⟩,⟨(R Z1232 u96 96),(R (R (R Z5647 u32 32) u96 96) u117 117),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u126 Z2380 126),(R Z6646 u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3386⟩,⟨⟨(R u78 Z687 78),(R (R Z5241 u32 32) u96 96),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5790,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2607,(R (R Z6997 u28 28) u108 108),Z2607,Z2607⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3990,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z907,Z5394,Z907,Z907⟩,⟨Z1975,Z6046,Z1975,Z1975⟩,⟨(R (R Z2877 u117 117) u127 127),Z7631,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4575 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u30 Z1087 30),(R (R Z5599 u32 32) u96 96),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2191,(R Z6410 u28 28),Z2191,Z2191⟩,(R Z3118 u108 108)⟩,⟨⟨Z543,Z4861,Z543,Z543⟩,⟨(R u30 Z1294 30),Z5736,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2423,(R Z6744 u108 108),Z2423,Z2423⟩,Z3441⟩,⟨⟨(R u7 Z719 7),Z5280,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),Z5808,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2657,Z7160,Z2657,Z2657⟩,Z3716⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4282,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z948 84),(R Z5411 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 Z2059 104),(R Z6130 u28 28),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u104 Z2924 104),(R Z7779 u99 99),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u1 Z404 1),Z4654,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u7 Z1135 7),(R (R Z5615 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z6494 u28 28),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z573,Z4883,Z573,Z573⟩,⟨(R Z1364 u28 28),(R Z5757 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6878 u108 108),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3503⟩,⟨⟨Z758,Z5305,Z758,Z758⟩,⟨Z1746,(R Z5832 u117 117),Z1746,Z1746⟩,⟨(R u100 Z2695 100),(R (R Z7253 u28 28) u108 108),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3824,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z828 1),(R (R Z5347 u32 32) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5862 u127 127),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2735,(R (R Z7449 u28 28) u108 108),Z2735,Z2735⟩⟩,⟨⟨Z292,(R (R Z4442 u32 32) u96 96),Z292,Z292⟩,⟨(R u84 Z1012 84),(R Z5463 u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u57 Z2099 57),(R Z6266 u99 99),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u78 Z472 78),Z4789,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1182,(R (R Z5635 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2313,(R Z6586 u108 108),Z2313,Z2313⟩,Z3353⟩,⟨⟨(R u93 (R u78 Z628 78) 93),Z5206,(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨Z1430,(R Z5778 u127 127),Z1430,Z1430⟩,⟨(R u121 Z2547 121),(R Z6922 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z891 84),Z5379,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5986,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2829,(R (R Z7593 u28 28) u108 108),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4467 u32 32) u96 96) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1049 u29 29),Z5494,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6358,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u121 Z3048 121)⟩,⟨⟨Z515,(R (R Z4832 u32 32) u96 96),Z515,Z515⟩,⟨(R Z1256 u29 29),(R (R (R Z5651 u32 32) u96 96) u127 127),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R u126 Z2388 126),Z6666,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3413⟩,⟨⟨(R u78 Z696 78),(R (R Z5245 u32 32) u96 96),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1553,(R Z5795 u127 127),Z1553,Z1553⟩,⟨Z2612,(R Z7032 u108 108),Z2612,Z2612⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4014,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z915,Z5398,Z915,Z915⟩,⟨(R u7 Z1993 7),Z6066,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7739 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4594,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1108,(R (R Z5603 u32 32) u96 96),Z1108,Z1108⟩,⟨Z2198,(R Z6434 u108 108),Z2198,Z2198⟩,(R Z3123 u108 108)⟩,⟨⟨Z547,Z4866,Z547,Z547⟩,⟨Z1316,Z5744,Z1316,Z1316⟩,⟨Z2432,(R Z6757 u99 99),Z2432,Z2432⟩,Z3447⟩,⟨⟨(R u7 Z725 7),(R Z5284 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),Z5814,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2663 u99 99),(R Z7192 u28 28),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3725⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4302,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z961,Z5415,Z961,Z961⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z6154 u108 108),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u57 Z2945 57),Z7796,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4683,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1143 7),(R (R Z5619 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2245,Z6510,Z2245,Z2245⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z578,(R Z4888 u127 127),Z578,Z578⟩,⟨Z1373,Z5761,Z1373,Z1373⟩,⟨(R u104 Z2482 104),Z6887,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3519⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R Z5309 u117 117) u127 127),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u100 Z1752 100),(R Z5837 u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u84 Z2699 84),(R Z7261 u108 108),(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5351 u32 32) u96 96) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,Z5866,Z1893,Z1893⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7491 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4447 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1016 84),(R Z5469 u117 117),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u121 Z2119 121),Z6298,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u78 Z478 78),Z4794,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R (R Z5639 u32 32) u96 96) u117 117),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6602 u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3372⟩,⟨⟨(R u93 (R u78 Z635 78) 93),Z5214,(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R u84 Z1440 84),(R Z5782 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2564,Z6929,Z2564,Z2564⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z897,Z5383,Z897,Z897⟩,⟨(R u104 Z1951 104),(R Z6002 u99 99),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2848,(R Z7598 u99 99),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z330 71),Z4527,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1060 93),Z5500,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2171,(R Z6374 u99 99),Z2171,Z2171⟩,Z3071⟩,⟨⟨Z523,(R (R Z4836 u32 32) u96 96),Z523,Z523⟩,⟨(R u121 Z1271 121),Z5711,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6698 u108 108),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3424⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5266,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R (R Z1577 u29 29) u32 32),Z5799,(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨Z2620,Z7050,Z2620,Z2620⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4202 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z938 u20 20),(R Z5402 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6086 u108 108),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2909,(R (R Z7753 u28 28) u99 99),Z2909,Z2909⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4619 u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1121,(R (R (R Z5607 u32 32) u96 96) u127 127),Z1121,Z1121⟩,⟨Z2210,Z6450,Z2210,Z2210⟩,(R u126 Z3204 126)⟩,⟨⟨Z553,Z4870,Z553,Z553⟩,⟨(R Z1339 u94 94),(R (R Z5749 u117 117) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2448 u127 127),(R Z6783 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3472⟩,⟨⟨(R u71 Z740 71),Z5289,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1734 u36 36),Z5818,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2667,Z7199,Z2667,Z2667⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4318 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z999 84),(R (R Z5433 u32 32) u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z2071 104),Z6174,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z2949 121),(R (R Z7827 u99 99) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4711 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1149 7),(R (R Z5623 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2252,Z6530,Z2252,Z2252⟩,Z3321⟩,⟨⟨Z586,(R Z4893 u127 127),Z586,Z586⟩,⟨Z1387,Z5766,Z1387,Z1387⟩,⟨(R u104 Z2495 104),(R Z6891 u28 28),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3546⟩,⟨⟨Z791,(R (R Z5314 u32 32) u96 96),Z791,Z791⟩,⟨Z1756,(R Z5846 u127 127),Z1756,Z1756⟩,⟨Z2703,(R Z7276 u99 99),Z2703,Z2703⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3800,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,Z5324,Z811,Z811⟩,⟨(R Z1787 u36 36),Z5854,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 (R u84 Z2708 84) 100),Z7290,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4427 u32 32) u96 96),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z1004 84),(R (R Z5438 u32 32) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z2076 104),(R Z6206 u99 99),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z2956 121),(R Z7837 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z456,Z4775,Z456,Z456⟩,⟨(R u71 Z1167 71),(R (R (R Z5628 u32 32) u96 96) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2263 u36 36),(R (R Z6554 u28 28) u108 108),(R Z2263 u36 36),(R Z2263 u36 36)⟩,Z3328⟩,⟨⟨(R Z596 u108 108),(R (R Z4900 u117 117) u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1392,Z5771,Z1392,Z1392⟩,⟨(R u57 Z2512 57),(R Z6897 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3839,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z854 65),(R Z5372 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1919 u69 69),(R Z5872 u127 127),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u126 Z2815 126),Z7565,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4455 u32 32) u96 96) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1021 84),Z5475,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u121 Z2128 121),(R Z6322 u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u78 Z485 78),Z4807,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u84 Z1221 84),(R (R Z5644 u32 32) u96 96),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2346 u125 125),(R Z6630 u99 99),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3382⟩,⟨⟨(R u78 Z680 78),(R (R Z5238 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u93 Z1490 93),(R Z5787 u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2584 u58 58),Z6976,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z904 84),Z5391,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u104 Z1962 104),Z6026,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z2874 u117 117),(R Z7628 u108 108),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z335 7),Z4554,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1079,(R Z5507 u127 127),Z1079,Z1079⟩,⟨Z2187,Z6398,Z2187,Z2187⟩,Z3102⟩,⟨⟨Z538,Z4857,Z538,Z538⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5721 u117 117),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2407,Z6731,Z2407,Z2407⟩,Z3433⟩,⟨⟨(R u7 Z713 7),(R Z5276 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),Z5804,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,(R Z7135 u28 28),Z2635,Z2635⟩,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4262 u32 32) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z944 84),(R Z5408 u117 117),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u71 Z2023 71),Z6114,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u104 Z2920 104),(R Z7766 u28 28),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4635 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1128 u94 94),(R (R Z5612 u32 32) u96 96),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6482,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z564,Z4876,Z564,Z564⟩,⟨Z1355,Z5754,Z1355,Z1355⟩,⟨(R Z2453 u127 127),(R (R Z6844 u28 28) u108 108),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3498⟩,⟨⟨(R u71 Z749 71),Z5301,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1741 100),Z5826,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2691 u20 20) u36 36),Z7224,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3806,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R (R Z5344 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,(R (R Z5859 u117 117) u127 127),Z1791,Z1791⟩,⟨(R u100 (R u84 Z2712 84) 100),(R (R Z7358 u28 28) u108 108),(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z4434 u32 32) u96 96),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u84 Z1009 84),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u57 Z2089 57),Z6226,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2963 121),(R Z7850 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z467 78),Z4782,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u71 Z1174 71),(R (R Z5632 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2295,Z6570,Z2295,Z2295⟩,Z3341⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z5195 u32 32) u96 96),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1424,(R Z5775 u117 117),Z1424,Z1424⟩,⟨(R u121 Z2535 121),Z6901,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3574⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3859,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z882,Z5376,Z882,Z882⟩,⟨(R (R Z1923 u69 69) u117 117),Z5970,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2825,(R Z7589 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4463 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1044 u29 29),(R Z5480 u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2140,Z6342,Z2140,Z2140⟩,(R u57 Z3034 57)⟩,⟨⟨Z503,(R (R Z4829 u32 32) u96 96),Z503,Z503⟩,⟨Z1235,(R (R (R Z5648 u32 32) u96 96) u117 117),Z1235,Z1235⟩,⟨(R u126 Z2382 126),(R Z6650 u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3388⟩,⟨⟨(R u78 Z689 78),(R (R Z5242 u32 32) u96 96),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5791,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2608,Z7003,Z2608,Z2608⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3998 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z908,Z5395,Z908,Z908⟩,⟨Z1977,Z6054,Z1977,Z1977⟩,⟨Z2878,(R (R Z7693 u28 28) u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z340 7),Z4582,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1088,(R (R Z5600 u32 32) u96 96),Z1088,Z1088⟩,⟨Z2193,Z6414,Z2193,Z2193⟩,Z3119⟩,⟨⟨Z544,Z4862,Z544,Z544⟩,⟨Z1296,Z5738,Z1296,Z1296⟩,⟨Z2428,Z6749,Z2428,Z2428⟩,Z3443⟩,⟨⟨(R u7 Z720 7),(R Z5281 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),Z5809,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2660 u99 99),(R Z7167 u108 108),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3718⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4286,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z950 84),(R Z5412 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6134,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2926,(R Z7780 u99 99),Z2926,Z2926⟩⟩,⟨⟨(R u65 Z415 65),(R Z4658 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z5616 u32 32) u96 96) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2240 u99 99) u108 108),Z6498,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,(R u126 Z3301 126)⟩,⟨⟨Z574,Z4884,Z574,Z574⟩,⟨(R Z1365 u28 28),Z5758,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6884,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3505⟩,⟨⟨Z776,(R Z5306 u127 127),Z776,Z776⟩,⟨(R u100 Z1749 100),(R Z5833 u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u84 Z2696 84),(R Z7254 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3826,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z833,(R (R (R Z5348 u32 32) u96 96) u117 117),Z833,Z833⟩,⟨(R (R u100 (R Z1868 u99 99) 100) u108 108),(R Z5863 u117 117),(R (R u100 (R Z1868 u99 99) 100) u108 108),(R (R u100 (R Z1868 u99 99) 100) u108 108)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7451 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4443 u32 32) u96 96),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u84 Z1013 84),Z5464,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u121 Z2112 121),Z6282,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u78 Z473 78),Z4790,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5636 u32 32) u96 96),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6590,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3355⟩,⟨⟨(R u78 Z629 78),(R Z5207 u127 127),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u84 Z1434 84),(R Z5779 u117 117),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 Z2548 121),Z6923,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z892 84),Z5380,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5990 u28 28),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2830,(R Z7594 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z327 71),Z4514,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1050,Z5496,Z1050,Z1050⟩,⟨(R Z2160 u58 58),(R Z6362 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u121 Z3058 121)⟩,⟨⟨Z518,(R (R Z4833 u32 32) u96 96),Z518,Z518⟩,⟨(R u121 Z1265 121),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6670,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3415⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R (R Z5246 u32 32) u96 96) u127 127),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1571,Z5796,Z1571,Z1571⟩,⟨Z2613,Z7038,Z2613,Z2613⟩,Z3671⟩⟩,⟨⟨⟨Z87,Z4022,Z87,Z87⟩,⟨Z917,(R Z5399 u117 117),Z917,Z917⟩,⟨(R u7 Z1995 7),Z6070,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z7750 u28 28) u99 99) u108 108),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4602,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1112,(R (R (R Z5604 u32 32) u96 96) u117 117),Z1112,Z1112⟩,⟨Z2202,Z6438,Z2202,Z2202⟩,(R u126 Z3200 126)⟩,⟨⟨Z548,(R Z4867 u127 127),Z548,Z548⟩,⟨Z1328,Z5745,Z1328,Z1328⟩,⟨Z2434,(R Z6760 u108 108),Z2434,Z2434⟩,Z3469⟩,⟨⟨(R u71 Z733 71),Z5285,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1706 u99 99),(R Z5815 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2664 u99 99),Z7193,(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3727⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4306,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z969,(R Z5416 u127 127),Z969,Z969⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6162,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u57 Z2946 57),(R Z7812 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4686,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1145 7),(R (R Z5620 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2246,(R Z6518 u108 108),Z2246,Z2246⟩,Z3317⟩,⟨⟨Z580,Z4889,Z580,Z580⟩,⟨Z1374,Z5762,Z1374,Z1374⟩,⟨(R u104 Z2488 104),Z6888,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3521⟩,⟨⟨(R Z783 u32 32),Z5310,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1753 100),Z5840,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u100 Z2700 100),Z7262,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),Z5366,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,(R Z5867 u127 127),Z1894,Z1894⟩,⟨(R Z2745 u61 61),(R Z7522 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4449 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1017 84),Z5470,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u121 Z2121 121),Z6306,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u78 Z479 78),(R Z4795 u117 117),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u84 Z1209 84),(R (R Z5640 u32 32) u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2336,Z6606,Z2336,Z2336⟩,Z3373⟩,⟨⟨(R u93 Z637 93),Z5219,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1443 u96 96),(R Z5783 u117 117),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2570,Z6931,Z2570,Z2570⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z899,Z5387,Z899,Z899⟩,⟨(R u104 Z1952 104),Z6006,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2857,Z7603,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z331 71),Z4531,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5502 u127 127),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2180,Z6378,Z2180,Z2180⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z525,(R (R (R Z4837 u32 32) u96 96) u127 127),Z525,Z525⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5715,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2401,Z6702,Z2401,Z2401⟩,Z3425⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5268,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u93 Z1590 93),Z5800,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2623,(R Z7072 u28 28),Z2623,Z2623⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4203 u32 32) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z940 u20 20),Z5403,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6094,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u104 Z2910 104),(R (R Z7755 u28 28) u108 108),(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u71 Z368 71),Z4622,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1123 u94 94),(R (R Z5608 u32 32) u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2212,(R Z6454 u28 28),Z2212,Z2212⟩,(R u126 Z3205 126)⟩,⟨⟨Z555,Z4871,Z555,Z555⟩,⟨(R Z1340 u94 94),Z5750,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2449,Z6784,Z2449,Z2449⟩,Z3475⟩,⟨⟨(R u71 Z742 71),Z5290,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1735 u36 36),(R Z5819 u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2668,Z7200,Z2668,Z2668⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4319 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1000 84),(R (R Z5434 u32 32) u96 96),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u104 Z2072 104),Z6190,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z2951 121),(R (R Z7828 u99 99) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z436,(R Z4730 u127 127),Z436,Z436⟩,⟨(R u71 Z1158 71),(R (R (R Z5624 u32 32) u96 96) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2254,(R Z6534 u28 28),Z2254,Z2254⟩,Z3322⟩,⟨⟨Z589,Z4895,Z589,Z589⟩,⟨Z1388,(R Z5767 u127 127),Z1388,Z1388⟩,⟨(R u104 Z2500 104),Z6892,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3547⟩,⟨⟨(R u78 Z795 78),Z5317,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1757,(R Z5848 u117 117),Z1757,Z1757⟩,⟨(R u100 Z2704 100),(R Z7279 u108 108),(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3801,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R (R Z5341 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1788 u36 36),(R Z5856 u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2709 100),Z7292,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4430 u32 32) u96 96),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z1005 84),(R (R (R Z5439 u32 32) u96 96) u117 117),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u104 Z2080 104),Z6210,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u121 Z2957 121),(R Z7839 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z460,Z4776,Z460,Z460⟩,⟨(R u71 Z1169 71),(R (R Z5629 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2264 u36 36),(R Z6558 u28 28),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3333⟩,⟨⟨(R Z597 u108 108),Z4901,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1393,Z5772,Z1393,Z1393⟩,⟨(R u57 Z2518 57),Z6898,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3840,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),Z5373,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5954,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u126 Z2816 126),(R Z7568 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4458 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1022 84),Z5476,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2131,Z6326,Z2131,Z2131⟩,(R u57 Z3031 57)⟩,⟨⟨Z486,Z4811,Z486,Z486⟩,⟨Z1224,(R (R Z5645 u32 32) u96 96),Z1224,Z1224⟩,⟨(R Z2347 u125 125),(R (R Z6638 u99 99) u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3384⟩,⟨⟨(R u78 Z683 78),(R (R Z5239 u32 32) u96 96),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5788 u127 127),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6978 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z905 84),Z5392,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u104 Z1963 104),Z6030,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7629 u108 108),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4559,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u30 Z1081 30),(R Z5508 u127 127),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z2188 u108 108),Z6402,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3104⟩,⟨⟨Z540,(R Z4858 u127 127),Z540,Z540⟩,⟨Z1288,Z5723,Z1288,Z1288⟩,⟨Z2413,Z6733,Z2413,Z2413⟩,Z3437⟩,⟨⟨(R u7 Z714 7),Z5277,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),Z5805,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2646,(R Z7141 u108 108),Z2646,Z2646⟩,Z3713⟩⟩,⟨⟨⟨Z141,(R (R Z4263 u32 32) u96 96),Z141,Z141⟩,⟨(R u84 Z945 84),Z5409,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6118,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u104 Z2921 104),(R Z7768 u28 28),(R u104 Z2921 104),(R u104 Z2921 104)⟩⟩,⟨⟨(R u1 Z392 1),Z4642,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1129,(R (R (R Z5613 u32 32) u96 96) u117 117),Z1129,Z1129⟩,⟨(R (R Z2237 u99 99) u108 108),Z6486,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R Z569 u28 28),Z4877,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1358,Z5755,Z1358,Z1358⟩,⟨Z2454,(R Z6852 u108 108),Z2454,Z2454⟩,Z3500⟩,⟨⟨(R u71 Z751 71),(R Z5303 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1743,(R Z5827 u127 127),Z1743,Z1743⟩,⟨Z2693,(R Z7244 u108 108),Z2693,Z2693⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3808,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z825 1),(R (R Z5345 u32 32) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5860,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2731,(R Z7392 u108 108),Z2731,Z2731⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4438 u32 32) u96 96),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 Z1010 84),Z5454,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u57 Z2095 57),Z6250,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7851 u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z469,(R Z4783 u127 127),Z469,Z469⟩,⟨(R u71 Z1175 71),(R (R Z5633 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2306,(R Z6574 u99 99),Z2306,Z2306⟩,Z3351⟩,⟨⟨(R (R Z624 u14 14) u29 29),Z5199,(R (R Z624 u14 14) u29 29),(R (R Z624 u14 14) u29 29)⟩,⟨(R u84 Z1428 84),Z5776,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u121 Z2541 121),Z6905,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3575⟩⟩,⟨⟨⟨Z35,Z3860,Z35,Z35⟩,⟨(R Z885 u20 20),Z5377,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1924,Z5974,Z1924,Z1924⟩,⟨Z2826,(R (R Z7590 u28 28) u99 99),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4465 u32 32) u96 96) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1046,Z5489,Z1046,Z1046⟩,⟨Z2151,Z6350,Z2151,Z2151⟩,(R u121 Z3046 121)⟩,⟨⟨Z512,(R (R Z4830 u32 32) u96 96),Z512,Z512⟩,⟨(R u57 Z1239 57),(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6658 u108 108),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3390⟩,⟨⟨(R u78 Z691 78),(R (R (R Z5243 u32 32) u96 96) u117 117),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5793,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2610,Z7024,Z2610,Z2610⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3999 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z909,(R Z5396 u127 127),Z909,Z909⟩,⟨(R u7 Z1990 7),Z6058,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2885,(R Z7728 u108 108),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z342 7),(R Z4586 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1103,(R (R Z5601 u32 32) u96 96),Z1103,Z1103⟩,⟨Z2194,Z6418,Z2194,Z2194⟩,(R Z3120 u108 108)⟩,⟨⟨Z545,Z4863,Z545,Z545⟩,⟨(R u30 Z1305 30),Z5740,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2429,(R Z6754 u28 28),Z2429,Z2429⟩,Z3445⟩,⟨⟨(R u7 Z722 7),Z5282,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),(R Z5810 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2661,(R Z7169 u108 108),Z2661,Z2661⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4294,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z952 84),(R Z5413 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6138,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u57 Z2939 57),(R Z7781 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4666,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1139 7),(R (R Z5617 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2241 u99 99),Z6502,(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u126 Z3302 126)⟩,⟨⟨Z575,Z4886,Z575,Z575⟩,⟨Z1370,Z5759,Z1370,Z1370⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6885,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3506⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z5307 u117 117),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u100 Z1750 100),(R (R Z5834 u117 117) u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2697,(R Z7255 u28 28),Z2697,Z2697⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3827,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R (R Z5349 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R Z5864 u117 117),Z1871,Z1871⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7457 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4445 u32 32) u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1014 84),Z5465,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u121 Z2115 121),Z6286,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z476,Z4792,Z476,Z476⟩,⟨(R (R Z1204 u20 20) u32 32),(R (R (R Z5637 u32 32) u96 96) u127 127),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6594,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3357⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R (R Z5209 u32 32) u96 96),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R u84 Z1435 84),Z5780,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2560,(R Z6925 u99 99),Z2560,Z2560⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z894 84),(R Z5381 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5994,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2836,(R Z7595 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z328 71),Z4523,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u93 Z1051 93),Z5497,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6366,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u121 Z3059 121)⟩,⟨⟨Z519,(R (R (R Z4834 u32 32) u96 96) u117 117),Z519,Z519⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5708,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u126 Z2391 126),(R Z6690 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3420⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5259,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1572,Z5797,Z1572,Z1572⟩,⟨Z2617,(R Z7043 u28 28),Z2617,Z2617⟩,Z3672⟩⟩,⟨⟨⟨Z88,Z4042,Z88,Z88⟩,⟨Z932,Z5400,Z932,Z932⟩,⟨(R u7 Z1996 7),(R Z6074 u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R Z7751 u28 28) u99 99),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4614,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1114,(R (R Z5605 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2204,Z6442,Z2204,Z2204⟩,(R u126 Z3201 126)⟩,⟨⟨Z550,Z4868,Z550,Z550⟩,⟨(R Z1336 u94 94),(R Z5746 u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2438,Z6761,Z2438,Z2438⟩,Z3470⟩,⟨⟨(R u71 Z736 71),Z5287,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1712,(R Z5816 u127 127),Z1712,Z1712⟩,⟨(R Z2665 u99 99),(R Z7195 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3729⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4310 u127 127),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z997 84),(R Z5417 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6166,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u57 Z2947 57),(R Z7813 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4691 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z5621 u32 32) u96 96) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2248,Z6522,Z2248,Z2248⟩,Z3318⟩,⟨⟨Z583,Z4891,Z583,Z583⟩,⟨Z1375,(R Z5764 u117 117),Z1375,Z1375⟩,⟨(R u104 Z2489 104),Z6889,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3522⟩,⟨⟨(R u78 Z785 78),(R Z5311 u127 127),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u100 Z1754 100),Z5841,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u84 Z2701 84),(R (R Z7274 u99 99) u108 108),(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),Z5368,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1899,(R Z5868 u127 127),Z1899,Z1899⟩,⟨(R u126 Z2809 126),(R (R Z7527 u28 28) u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4450 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1018 84),Z5471,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u121 Z2123 121),(R Z6310 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3021 57)⟩,⟨⟨Z481,Z4796,Z481,Z481⟩,⟨Z1212,(R (R Z5641 u32 32) u96 96),Z1212,Z1212⟩,⟨(R Z2342 u125 125),(R Z6614 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3375⟩,⟨⟨(R u93 Z641 93),(R Z5221 u127 127),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1484 93),(R Z5784 u117 117),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2576,Z6934,Z2576,Z2576⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z901 84),Z5388,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u104 Z1954 104),(R Z6014 u108 108),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2858,Z7604,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z332 71),(R Z4539 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1076,(R Z5504 u117 117),Z1076,Z1076⟩,⟨(R Z2183 u108 108),(R Z6386 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z526,Z4849,Z526,Z526⟩,⟨(R u121 Z1276 121),Z5717,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2402,Z6706,Z2402,Z2402⟩,Z3427⟩,⟨⟨Z705,Z5270,Z705,Z705⟩,⟨(R u93 Z1591 93),(R Z5801 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2629,(R Z7078 u108 108),Z2629,Z2629⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4238 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z941 u20 20),Z5405,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6098,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u104 Z2912 104),(R (R Z7763 u28 28) u108 108),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4623,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1124 u94 94),(R (R Z5609 u32 32) u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2213,Z6462,Z2213,Z2213⟩,(R u126 Z3207 126)⟩,⟨⟨Z557,Z4873,Z557,Z557⟩,⟨Z1341,(R Z5751 u127 127),Z1341,Z1341⟩,⟨(R Z2450 u127 127),(R Z6789 u108 108),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3477⟩,⟨⟨(R u71 Z745 71),(R Z5291 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1736 u36 36),Z5821,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2671,(R Z7205 u28 28),Z2671,Z2671⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4334,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1001 84),(R (R Z5435 u32 32) u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z6194 u28 28),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u121 Z2952 121),(R (R Z7829 u99 99) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z440,Z4768,Z440,Z440⟩,⟨(R u71 Z1161 71),(R (R Z5625 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2255,(R Z6538 u28 28),Z2255,Z2255⟩,Z3323⟩,⟨⟨Z593,Z4896,Z593,Z593⟩,⟨Z1389,Z5768,Z1389,Z1389⟩,⟨(R Z2503 u108 108),Z6893,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3548⟩,⟨⟨(R u78 Z797 78),Z5318,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1758,Z5850,Z1758,Z1758⟩,⟨(R u84 Z2705 84),(R Z7287 u108 108),(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z3786⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36983 ok36983)
