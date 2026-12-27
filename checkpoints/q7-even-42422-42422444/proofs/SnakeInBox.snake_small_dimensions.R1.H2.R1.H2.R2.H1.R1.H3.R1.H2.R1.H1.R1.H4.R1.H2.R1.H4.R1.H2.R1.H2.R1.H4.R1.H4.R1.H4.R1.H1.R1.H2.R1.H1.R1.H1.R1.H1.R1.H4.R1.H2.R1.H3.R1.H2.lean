import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s28372 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 112159246549068) (lf 155653) (lf 155653)) (node (lf 792728653582860428) (lf 9150449853951027707962) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069898670224) (lf 7305586267904576503816) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3383707) (lf 7231979452087373643814) (lf 3383707) (lf 3383707))) (node (node (lf 1695879) (lf 1053934678895296540) (lf 1695879) (lf 1695879)) (node (lf 532521) (lf 8265105220901695832128) (lf 532521) (lf 532521)) (node (lf 122610379350219) (lf 7674755336560062316552) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211583) (lf 1044943978355015748) (lf 3211583) (lf 3211583))) (node (node (lf 2080595991) (lf 1080990361923141660) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 1117021358502264904) (lf 1613893) (lf 1613893)) (node (lf 13134604253569890156580) (lf 1044949472155140108) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3359091)) (node (node (lf 22542605918217) (lf 8855446054063609479208) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 9150639026026098540640) (lf 42336231399437) (lf 42336231399437)) (node (lf 958563) (lf 7674755346455666966554) (lf 958563) (lf 958563)) (lf 94567060373548))) (node (node (node (lf 73735) (lf 136348502523988) (lf 73735) (lf 73735)) (node (lf 12819243183) (lf 9150503897146556252218) (lf 12819243183) (lf 12819243183)) (node (lf 48934106587159) (lf 7231844327605877866504) (lf 48934106587159) (lf 48934106587159)) (node (lf 3293455) (lf 909818391576526886) (lf 3293455) (lf 3293455))) (node (node (lf 9731940489) (lf 918836583665713180) (lf 9731940489) (lf 9731940489)) (node (lf 104466155454634) (lf 8634112159970596012096) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332690034775) (lf 7231799293808627335180) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490125) (lf 127556637278278) (lf 3490125) (lf 3490125))) (node (node (lf 53328528793629) (lf 7896044225443127574568) (lf 53328528793629) (lf 53328528793629)) (node (lf 98530627489893313900199942) (lf 9150621000632472748108) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803303) (lf 7674584207470803320854) (lf 136905372803303) (lf 136905372803303)) (lf 3391869)) (node (node (lf 128104447385737) (lf 8855274919476792344620) (lf 128104447385737) (lf 128104447385737)) (node (lf 8117504253868195217548) (lf 909804098797781004) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1728691) (lf 7453277327278972731424) (lf 1728691) (lf 1728691)) (lf 102263910105146))) (node (node (node (lf 106507) (lf 1080983766665396314) (lf 106507) (lf 106507)) (node (lf 132503030849705) (lf 8855446063959214129210) (lf 132503030849705) (lf 132503030849705)) (node (lf 122609976533143) (lf 7010510420318724866056) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293473) (lf 7674737340853250474026) (lf 3293473) (lf 3293473))) (node (node (lf 1237129) (lf 1116998268757737500) (lf 1237129) (lf 1237129)) (node (lf 12953575599) (lf 123151745450056) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 7453223273088327909388) (lf 1843297) (lf 1843297)) (lf 3391835)) (node (node (lf 2886000675) (lf 8855301938875533361192) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 131948912345172) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307900137643) (lf 7305793441184017317910) (lf 130307900137643) (lf 130307900137643)) (lf 9328820252)) (node (node (lf 102816082665643) (lf 1008900880974020652) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448523) (lf 792724802137096230) (lf 14027448523) (lf 14027448523)) (node (lf 2023639) (lf 6494001601647080685604) (lf 2023639) (lf 2023639)) (lf 105562445086784))) (node (node (node (lf 918828891648401546) (lf 136348770959460) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8855301943827497287824) (lf 1080969471201968192) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 66526963769429) (lf 7674638242969750470664) (lf 66526963769429) (lf 66526963769429)) (node (lf 3457325) (lf 7969885249331675054128) (lf 3457325) (lf 3457325))) (node (node (lf 85232590957989897477251082) (lf 126450682986524) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115624206496) (lf 1053962166686400584) (lf 106115624206496) (lf 106115624206496)) (node (lf 1013431976714764496) (lf 7969786150348663422988) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3359079)) (node (node (lf 10773348923201055662084) (lf 963862685006069800) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 129206509478091) (lf 9150621006130030886998) (lf 129206509478091) (lf 129206509478091)) (node (lf 13503516619794991923246) (lf 6125057707475405668378) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 918826692020633640)) (node (node (lf 24741897609229) (lf 8634085127377715462188) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192777) (lf 127558247997534) (lf 62128917192777) (lf 62128917192777)) (node (lf 1933532) (lf 7453367401470543560740) (lf 1933532) (lf 1933532)) (lf 119855827861576)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117004866834595916) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062946280693858444) (lf 981886979388538938) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107603027) (lf 8191029983444245594120) (lf 6107603027) (lf 6107603027)) (node (lf 3260681) (lf 7305793449980110340134) (lf 3260681) (lf 3260681))) (node (node (lf 7600842271574581133446) (lf 864785690750451740) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1531963) (lf 8855401031261475225664) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 7969930263337716285448) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408193) (lf 7969930296323065118788) (lf 3408193) (lf 3408193))) (node (node (lf 6375858207) (lf 6862963506918730334248) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 1035940071327039564) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808136231) (lf 7453178242589612261398) (lf 61029808136231) (lf 61029808136231)) (lf 3506547)) (node (node (lf 3288670245) (lf 1116985074618499112) (lf 3288670245) (lf 3288670245)) (node (lf 1495239061920055308) (lf 1117021358502264932) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 974931) (lf 909811794506760218) (lf 974931) (lf 974931)) (lf 981879286095626284))) (node (node (node (lf 1122439) (lf 1008923973335646294) (lf 1122439) (lf 1122439)) (node (lf 1450033) (lf 102261292957754) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 720650714552205320) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227927) (lf 1044953871946547238) (lf 3227927) (lf 3227927))) (node (node (lf 10805715081) (lf 1053944574500093980) (lf 10805715081) (lf 10805715081)) (node (lf 4362575931) (lf 9150666030031676768320) (lf 4362575931) (lf 4362575931)) (node (lf 15101321435) (lf 6125012663782550487052) (lf 15101321435) (lf 15101321435)) (node (lf 3244369) (lf 936859780550099018) (lf 3244369) (lf 3244369))) (node (node (lf 10625756967207516225552) (lf 8633913988392851816488) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 127007486173379) (lf 1008923970718318676) (lf 127007486173379) (lf 127007486173379)) (node (lf 136355549880550) (lf 1044926383081701398) (lf 136355549880550) (lf 136355549880550)) (lf 3506557)) (node (node (lf 1044928033423917192) (lf 864785692092792876) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854109071898083468) (lf 127553416159254) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958549) (lf 7674728328156437577760) (lf 958549) (lf 958549)) (lf 1008908580441292858))) (node (node (node (lf 1155211) (lf 123154631262304) (lf 1155211) (lf 1155211)) (node (lf 132503030833321) (lf 9150620990736868098106) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076798002144061571222) (lf 7674593206973476683784) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260709) (lf 7969903260431649685546) (lf 3260709) (lf 3260709))) (node (node (lf 1777825) (lf 119852807815196) (lf 1777825) (lf 1777825)) (node (lf 864796144299262110) (lf 131948912214088) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1585320401457315920) (lf 6272640659568023879692) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3277151)) (node (node (lf 12013838499) (lf 963862685005971496) (lf 12013838499) (lf 12013838499)) (node (lf 48933166948361) (lf 1080992560946430036) (lf 48933166948361) (lf 48933166948361)) (node (lf 1062978719843958954) (lf 1044942875756363798) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 123154362794012)) (node (node (lf 129205167055019) (lf 1080958476085690412) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966972619) (lf 909820591069544490) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988264583256) (lf 7674593222366639472676) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1008911878976176192))) (node (node (node (lf 647199) (lf 1080992562758418538) (lf 647199) (lf 647199)) (node (lf 1532083) (lf 918839883811356736) (lf 1532083) (lf 1532083)) (node (lf 15101272279) (lf 7969849198544423469064) (lf 15101272279) (lf 15101272279)) (node (lf 3244337) (lf 8191264192615101841456) (lf 3244337) (lf 3244337))) (node (node (lf 119857371897994) (lf 117654455762972) (lf 119857371897994) (lf 119857371897994)) (node (lf 5033730115) (lf 1035951066443415624) (lf 5033730115) (lf 5033730115)) (node (lf 1013430876934635680) (lf 7674728317161321299980) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3359083)) (node (node (lf 94569275629730) (lf 1053934678895657000) (lf 94569275629730) (lf 94569275629730)) (node (lf 120410416439491) (lf 9150593986731289870426) (lf 120410416439491) (lf 120410416439491)) (node (lf 202317723713584) (lf 7453232287984164061210) (lf 202317723713584) (lf 202317723713584)) (lf 1008898684568207400)) (node (node (lf 11068316686594672508964) (lf 9150620983040286703660) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 101553901350691461298487312) (lf 7231754255613330292744) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16510599358) (lf 8191264186018032074788) (lf 16510599358) (lf 16510599358)) (lf 9060515912)))) (node (node (node (node (lf 1597579) (lf 119856096297044) (lf 1597579) (lf 1597579)) (node (lf 7449485359) (lf 1053944574500208698) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 6125012661583527231496) (lf 14698569923) (lf 14698569923)) (node (lf 3244301) (lf 1044942876830105638) (lf 3244301) (lf 3244301))) (node (node (lf 3288473613) (lf 963864884028997660) (lf 3288473613) (lf 3288473613)) (node (lf 32439015923739) (lf 1008911876358930496) (lf 32439015923739) (lf 32439015923739)) (node (lf 999920078253801626) (lf 972852293685411848) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211591) (lf 127556503060548) (lf 3211591) (lf 3211591))) (node (node (lf 14966595743) (lf 7895981175048344272936) (lf 14966595743) (lf 14966595743)) (node (lf 1614018) (lf 9150548943038434689100) (lf 1614018) (lf 1614018)) (node (lf 135805324288199) (lf 6272613643467817746454) (lf 135805324288199) (lf 135805324288199)) (lf 3408249)) (node (node (lf 97318121824421) (lf 9150638995239772962856) (lf 97318121824421) (lf 97318121824421)) (node (lf 121509793849485) (lf 9150666050922397696102) (lf 121509793849485) (lf 121509793849485)) (node (lf 811091) (lf 7453223284083444187168) (lf 811091) (lf 811091)) (lf 1035922481624170540))) (node (node (node (lf 1122313) (lf 1080981567373705302) (lf 1122313) (lf 1122313)) (node (lf 62126769446953) (lf 8265105217603160948794) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311441748167) (lf 7231862342004387381256) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326235) (lf 1044931881982099498) (lf 3326235) (lf 3326235))) (node (node (lf 14027071633) (lf 918839882200645660) (lf 14027071633) (lf 14027071633)) (node (lf 4362575901) (lf 1008918473160097864) (lf 4362575901) (lf 4362575901)) (node (lf 15101321375) (lf 7453178237092054122508) (lf 15101321375) (lf 15101321375)) (node (lf 3424597) (lf 127557845237848) (lf 3424597) (lf 3424597))) (node (node (lf 123708011454623) (lf 7527136365566029725736) (lf 123708011454623) (lf 123708011454623)) (node (lf 1035941177349128326) (lf 119853479051348) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117024664621465768) (lf 7231916392896497319958) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 92368305192988)) (node (node (lf 32438747504683) (lf 8486367059599694495788) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449747535) (lf 972862190162477082) (lf 7449747535) (lf 7449747535)) (node (lf 991351) (lf 1044943975939096608) (lf 991351) (lf 991351)) (lf 1080966174479351866))) (node (node (node (lf 1155085) (lf 1080987064931844192) (lf 1155085) (lf 1155085)) (node (lf 106114751733905) (lf 918839882200711232) (lf 106114751733905) (lf 106114751733905)) (node (lf 1777753) (lf 7231889363602151653384) (lf 1777753) (lf 1777753)) (node (lf 3227943) (lf 1044957170749915178) (lf 3227943) (lf 3227943))) (node (node (lf 1269787) (lf 128649974579228) (lf 1269787) (lf 1269787)) (node (lf 4362575905) (lf 117654455763016) (lf 4362575905) (lf 4362575905)) (node (lf 123710025212121) (lf 7674593209172499939340) (lf 123710025212121) (lf 123710025212121)) (lf 3490145)) (node (node (lf 15235080355) (lf 1053934678895558696) (lf 15235080355) (lf 15235080355)) (node (lf 50033081294923) (lf 8855419057754612645974) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726061) (lf 7969903249436533407766) (lf 15906726061) (lf 15906726061)) (lf 131950455947292)) (node (node (lf 8633913991695816810634) (lf 963864884029325356) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535523156041) (lf 936856482484977732) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712122584) (lf 7453250307880231714852) (lf 16712122584) (lf 16712122584)) (lf 1080969472745799744))) (node (node (node (lf 1302673) (lf 774711497837576220) (lf 1302673) (lf 1302673)) (node (lf 1458340) (lf 981890277923520576) (lf 1458340) (lf 1458340)) (node (lf 1794139) (lf 7969876220142187741192) (lf 1794139) (lf 1794139)) (node (lf 3227961) (lf 1044942878440718398) (lf 3227961) (lf 3227961))) (node (node (lf 33537319477275) (lf 1117010363385823260) (lf 33537319477275) (lf 33537319477275)) (node (lf 14161584323) (lf 126450683117640) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 7969885229540465754124) (lf 7181492323) (lf 7181492323)) (lf 3162479)) (node (node (lf 783718705347707014) (lf 963862685945610280) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8043708269824413548682) (lf 9150666044325327929434) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507057660081) (lf 7453250302382673575962) (lf 132507057660081) (lf 132507057660081)) (lf 1053934681110429736)) (node (node (lf 97318390292645) (lf 7527136375461634375738) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353741) (lf 630578722004631560) (lf 132506252353741) (lf 132506252353741)) (node (lf 3187075) (lf 7674611237864660615206) (lf 3187075) (lf 3187075)) (lf 128652189450312)))) (node (node (node (node (lf 2483101701) (lf 9328951380) (lf 2483101701) (lf 2483101701)) (node (lf 4228243495) (lf 8043699252721969889338) (lf 4228243495) (lf 4228243495)) (node (lf 1531287650886656082) (lf 1044919785072312328) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 3162383) (lf 7674755353052736733222) (lf 3162383) (lf 3162383))) (node (node (lf 5435957257) (lf 1080958476085461020) (lf 5435957257) (lf 5435957257)) (node (lf 94905178115550791936065562) (lf 1035933474257403968) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14832853197) (lf 5682272791614206427148) (lf 14832853197) (lf 14832853197)) (node (lf 3195211) (lf 7969930297422576746566) (lf 3195211) (lf 3195211))) (node (node (lf 12819095703) (lf 7084387486198430908456) (lf 12819095703) (lf 12819095703)) (node (lf 56630151028807) (lf 1035940071327170636) (lf 56630151028807) (lf 56630151028807)) (node (lf 1044962122311188646) (lf 1044923084546768918) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3506553)) (node (node (lf 128104984289447) (lf 837764094328520748) (lf 128104984289447) (lf 128104984289447)) (node (lf 121510062301325) (lf 909801899371872264) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023635) (lf 7453232291282698944544) (lf 2023635) (lf 2023635)) (lf 1116987274916986924))) (node (node (node (lf 9740205152082650513412) (lf 1008926172627337306) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318524526761) (lf 981886980059775034) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311441649815) (lf 1044925282630533128) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178785) (lf 7674728333653995716650) (lf 3178785) (lf 3178785))) (node (node (lf 10256777031044682629126) (lf 105559827677212) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11732417495893935505438) (lf 1080976068271767624) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14967070879) (lf 7674566187574735667212) (lf 14967070879) (lf 14967070879)) (lf 3359063)) (node (node (lf 123708011454609) (lf 8265006128515753967656) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535120453701) (lf 1053965465221333076) (lf 44535120453701) (lf 44535120453701)) (node (lf 13355992209000575549514) (lf 7231979443291280621590) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 105562444922908)) (node (node (lf 90067113590792198824411146) (lf 918828887084433452) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 891800695404544032) (lf 6375989319) (lf 6375989319)) (node (lf 2040055) (lf 1044946174962384928) (lf 2040055) (lf 2040055)) (lf 105562176553024))) (node (node (node (lf 81000834017446539126980612) (lf 126452897726564) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7084346957107568115856) (lf 1008911876090298432) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 53332287348809) (lf 765686710825992200) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244331) (lf 7674728336952530599984) (lf 3244331) (lf 3244331))) (node (node (lf 50031738724379) (lf 1035940071326973980) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691323553) (lf 1117010363385823304) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709890961617) (lf 7969759128750899150860) (lf 123709890961617) (lf 123709890961617)) (lf 3424613)) (node (node (lf 55528357437477) (lf 8265060171711282511912) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291179273090748661770) (lf 8855446079352376918102) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080994218401956012) (lf 936831193247776790) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 837761898727817256)) (node (node (lf 26941055131685) (lf 963864884968865836) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395977) (lf 127556637384774) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007675) (lf 7969786163542802956324) (lf 1007675) (lf 1007675)) (lf 9060384840))) (node (node (node (lf 1433739) (lf 92364614205468) (lf 1433739) (lf 1433739)) (node (lf 516119) (lf 1053947873035190336) (lf 516119) (lf 516119)) (node (lf 12765696389844703002650) (lf 7674737322161552801800) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3473723) (lf 1044953873557159998) (lf 3473723) (lf 3473723))) (node (node (lf 1302559) (lf 126450683117596) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 1053968763756265544) (lf 15235342531) (lf 15235342531)) (node (lf 15772442819) (lf 8191264172823892541452) (lf 15772442819) (lf 15772442819)) (lf 3441009)) (node (node (lf 1035923583015338118) (lf 8265123222106065813544) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058124478159274122) (lf 8634112177562782056544) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132506990543024) (lf 7674728324857902694426) (lf 132506990543024) (lf 132506990543024)) (lf 837764098019508268)) (node (node (lf 97318390243469) (lf 8265006138411358617658) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898670284) (lf 6272568599774962565128) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3350935) (lf 7453277330577507614758) (lf 3350935) (lf 3350935)) (lf 112159514853452))))) (node (node (node (node (node (lf 286725) (lf 1035940073541779532) (lf 286725) (lf 286725)) (node (lf 1062946280693907620) (lf 918836583665827898) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1080987069898653840) (lf 7453160220494521352200) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3178761) (lf 7305766428382346068006) (lf 3178761) (lf 3178761))) (node (node (lf 1433759) (lf 1080956277062172700) (lf 1433759) (lf 1433759)) (node (lf 991297) (lf 963875880085143616) (lf 991297) (lf 991297)) (node (lf 122610379350171) (lf 7969903241739952013320) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277119) (lf 7674755369545411149892) (lf 3277119) (lf 3277119))) (node (node (lf 4228112411) (lf 1117019159478976540) (lf 4228112411) (lf 4228112411)) (node (lf 55530505150531) (lf 1117024657037197384) (lf 55530505150531) (lf 55530505150531)) (node (lf 1603345245796859940) (lf 1044953870201716748) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3391859)) (node (node (lf 3288670247) (lf 9150593959243499175976) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 9150666047623862812768) (lf 44535388872717) (lf 44535388872717)) (node (lf 958547) (lf 7969903251635556663322) (lf 958547) (lf 958547)) (lf 94567328809004))) (node (node (node (lf 188423) (lf 136348770959444) (lf 188423) (lf 188423)) (node (lf 11745452199) (lf 963872580610719802) (lf 11745452199) (lf 11745452199)) (node (lf 52232775721031) (lf 7305631303900850290696) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326223) (lf 7969930279830390702118) (lf 3326223) (lf 3326223))) (node (node (lf 10805715085) (lf 102260219002908) (lf 10805715085) (lf 10805715085)) (node (lf 104466155454618) (lf 9150620994035402981440) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690034767) (lf 7453160222693544607756) (lf 53332690034767) (lf 53332690034767)) (node (lf 3408207) (lf 7969930299621600002122) (lf 3408207) (lf 3408207))) (node (node (lf 53330676293661) (lf 8264979106917989695528) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217785703672605851654) (lf 9150639015030982262860) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404841) (lf 7305658333195195957270) (lf 132506789404841) (lf 132506789404841)) (lf 3416479)) (node (node (lf 128104984289417) (lf 9150422824656682041388) (lf 128104984289417) (lf 128104984289417)) (node (lf 8707800064226900869260) (lf 972854493581082636) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 135255098540210) (lf 7674638256163890004000) (lf 135255098540210) (lf 135255098540210)) (lf 102263641767994))) (node (node (node (lf 221195) (lf 1117012563415990362) (lf 221195) (lf 221195)) (node (lf 132504104607919) (lf 9150593969139103825978) (lf 132504104607919) (lf 132504104607919)) (node (lf 135804116066455) (lf 7231871349203642138632) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326241) (lf 1044943976610185258) (lf 3326241) (lf 3326241))) (node (node (lf 1777815) (lf 112155286896668) (lf 1777815) (lf 1777815)) (node (lf 12953575583) (lf 6711574600) (lf 12953575583) (lf 12953575583)) (node (lf 53332690018337) (lf 7674584201973245181964) (lf 53332690018337) (lf 53332690018337)) (lf 3440987)) (node (node (lf 6644129827) (lf 9150449844055423057960) (lf 6644129827) (lf 6644129827)) (node (lf 48933166964745) (lf 136347495727188) (lf 48933166964745) (lf 48933166964745)) (node (lf 129758144512202) (lf 7453367393773962166294) (lf 129758144512202) (lf 129758144512202)) (lf 117656804573212)) (node (node (lf 129204361732267) (lf 94564711465004) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448519) (lf 891803993939427366) (lf 14027448519) (lf 14027448519)) (node (lf 16577781975) (lf 7231871364596804927524) (lf 16577781975) (lf 16577781975)) (lf 963875882433953856))) (node (node (node (lf 112161729912970) (lf 1053968765702455398) (lf 112161729912970) (lf 112161729912970)) (node (lf 8855301943827363070096) (lf 1116998268757803072) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 66526426865737) (lf 7969786148149640167432) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522861) (lf 1044943977012838448) (lf 3522861) (lf 3522861))) (node (node (lf 85232590957989897410068490) (lf 128649974677532) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953452704) (lf 1080983764853276744) (lf 12953452704) (lf 12953452704)) (node (lf 1013431976714764448) (lf 1044931879968833548) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3408231)) (node (node (lf 11342749859) (lf 1008898681950863400) (lf 11342749859) (lf 11342749859)) (node (lf 120410282221763) (lf 8855491115348650704982) (lf 120410282221763) (lf 120410282221763)) (node (lf 1974385) (lf 7453223280784909303834) (lf 1974385) (lf 1974385)) (lf 92368037117992)) (node (node (lf 33538124898317) (lf 9150593961442522431532) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843385361) (lf 5534653800828964536328) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577716415) (lf 7674728330355460833316) (lf 16577716415) (lf 16577716415)) (lf 119856096297032)))) (node (node (node (node (lf 1335431) (lf 1117004867103031372) (lf 1335431) (lf 1335431)) (node (lf 3288719403) (lf 1008908577555415098) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 1044917586049024008) (lf 6107619411) (lf 6107619411)) (node (lf 3293449) (lf 7453367402570055188518) (lf 3293449) (lf 3293449))) (node (node (lf 1187857) (lf 94562832187420) (lf 1187857) (lf 1187857)) (node (lf 33539064487963) (lf 9150548936441364922432) (lf 33539064487963) (lf 33539064487963)) (node (lf 120410684874907) (lf 1044949471886704648) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522881) (lf 1044949475913236548) (lf 3522881) (lf 3522881))) (node (node (lf 10805829787) (lf 7084324435803647606824) (lf 10805829787) (lf 10805829787)) (node (lf 55531042086981) (lf 1053954470104957004) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400242012121219142) (lf 8191048005539336503318) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3539315)) (node (node (lf 26940786647049) (lf 8634112146776456478760) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510062301387) (lf 1117024657037197412) (lf 121510062301387) (lf 121510062301387)) (node (lf 974899) (lf 1044949473094664218) (lf 974899) (lf 974899)) (lf 1008900883591462956))) (node (node (node (lf 1237127) (lf 1008923973604081750) (lf 1237127) (lf 1237127)) (node (lf 35737416605737) (lf 1053944574500307002) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038939215151126) (lf 6125057697579801018376) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162395) (lf 127554489794598) (lf 3162395) (lf 3162395))) (node (node (lf 11879456905) (lf 1080966172666970140) (lf 11879456905) (lf 11879456905)) (node (lf 4094124077) (lf 112155823800392) (lf 4094124077) (lf 4094124077)) (node (lf 123710025195679) (lf 6272586616372495335436) (lf 123710025195679) (lf 123710025195679)) (node (lf 3342673) (lf 8191327257303536304202) (lf 3342673) (lf 3342673))) (node (node (lf 10625756967207516209168) (lf 8855274917277769089064) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 127008023044291) (lf 1053959967663112276) (lf 127008023044291) (lf 127008023044291)) (node (lf 1117024664621465768) (lf 7453250300183650320406) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3539325)) (node (node (lf 1044931881915957384) (lf 7896071249239915102252) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1695823) (lf 765696606900404250) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 1044942876427452448) (lf 2023543) (lf 2023543)) (lf 102263910334522))) (node (node (node (lf 1269899) (lf 1035951068658057312) (lf 1269899) (lf 1269899)) (node (lf 106114751766673) (lf 8855491099955487916090) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076770979996205891734) (lf 7969741112153366380552) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3309861) (lf 909820590599782442) (lf 3309861) (lf 3309861))) (node (node (lf 1777801) (lf 123151745351708) (lf 1777801) (lf 1777801)) (node (lf 1581121) (lf 136347495596104) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315872) (lf 6494001588452941152268) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3318163)) (node (node (lf 15235063971) (lf 981877083783888936) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852041) (lf 1117021358502264916) (lf 48933703852041) (lf 48933703852041)) (node (lf 129207784521898) (lf 7453376400973216923670) (lf 129207784521898) (lf 129207784521898)) (lf 123154631229468)) (node (node (lf 129205167022243) (lf 1116987273641525292) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966972615) (lf 909820591472197674) (lf 14966972615) (lf 14966972615)) (node (lf 136905775456473) (lf 1044926384021225508) (lf 136905775456473) (lf 136905775456473)) (lf 105562176782400))) (node (node (node (lf 81605370723245044590002182) (lf 1117021359777448042) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466531) (lf 8633995066380284166208) (lf 1466531) (lf 1466531)) (node (lf 16711885015) (lf 7305793433487435923464) (lf 16711885015) (lf 16711885015)) (node (lf 3309873) (lf 909823889134665776) (lf 3309873) (lf 3309873))) (node (node (lf 119859250946186) (lf 1035945568885194780) (lf 119859250946186) (lf 119859250946186)) (node (lf 5033746499) (lf 1053965465221333064) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 7969876222341210996748) (lf 1859683) (lf 1859683)) (lf 3391851)) (node (node (lf 6912548903) (lf 1080956277062533160) (lf 6912548903) (lf 6912548903)) (node (lf 129206509461699) (lf 1117012562409193562) (lf 129206509461699) (lf 129206509461699)) (node (lf 202317723467824) (lf 7674593216869081333786) (lf 202317723467824) (lf 202317723467824)) (lf 1008898684836642856)) (node (node (lf 11068316686594672508940) (lf 8855491092258906521644) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 123709085573325) (lf 7305541231908302716936) (lf 123709085573325) (lf 123709085573325)) (node (lf 1818814) (lf 1044953871812329508) (lf 1818814) (lf 1818814)) (lf 9328951368)))) (node (node (node (node (lf 1597603) (lf 123154362794068) (lf 1597603) (lf 1597603)) (node (lf 3154468903) (lf 1080966172667084858) (lf 3154468903) (lf 3154468903)) (node (lf 119861130453186) (lf 6272586614173472079880) (lf 119861130453186) (lf 119861130453186)) (node (lf 3260685) (lf 7453376409769309945894) (lf 3260685) (lf 3260685))) (node (node (lf 5435957261) (lf 94564711235612) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124558541550665770) (lf 8486511185782886891584) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 990912328639266970) (lf 1044957168468213768) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260743) (lf 7674755370644922777670) (lf 3260743) (lf 3260743))) (node (node (lf 10671579287) (lf 8264916056523206393896) (lf 10671579287) (lf 10671579287)) (node (lf 13691822274) (lf 1008918473428697164) (lf 13691822274) (lf 13691822274)) (node (lf 128108608413863) (lf 7231844335302459260950) (lf 128108608413863) (lf 128108608413863)) (lf 3424633)) (node (node (lf 92919941079177) (lf 9150666016837537234984) (lf 92919941079177) (lf 92919941079177)) (node (lf 121510062301381) (lf 9150666053121420951658) (lf 121510062301381) (lf 121510062301381)) (node (lf 679987) (lf 7674584212968361459744) (lf 679987) (lf 679987)) (lf 1080958477629521964))) (node (node (node (lf 9740061023700435124228) (lf 1117010364392734806) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 91880723694654925561987088) (lf 963872581550260282) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610110881991) (lf 7305649318299359805448) (lf 122610110881991) (lf 122610110881991)) (node (lf 3375389) (lf 7453340383171314171946) (lf 3375389) (lf 3375389))) (node (node (lf 14027202705) (lf 105558753935388) (lf 14027202705) (lf 14027202705)) (node (lf 4094009373) (lf 112156897542216) (lf 4094009373) (lf 4094009373)) (node (lf 122610245099727) (lf 6125039685380314759180) (lf 122610245099727) (lf 122610245099727)) (node (lf 3473749) (lf 127558247891038) (lf 3473749) (lf 3473749))) (node (node (lf 12953329809) (lf 864783493069537320) (lf 12953329809) (lf 12953329809)) (node (lf 1035945575395639430) (lf 1080983764853276756) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355549880488) (lf 7305703369191469744150) (lf 136355549880488) (lf 136355549880488)) (lf 94567328481308)) (node (node (lf 58827026571307) (lf 8633941012189639344172) (lf 58827026571307) (lf 58827026571307)) (node (lf 5302214727) (lf 747685507328426016) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 7674755349754201849888) (lf 7986798679) (lf 7986798679)) (lf 1116994970222804999))) (node (node (node (lf 42334217805837) (lf 1080987065200279648) (lf 42334217805837) (lf 42334217805837)) (node (lf 132504104607913) (lf 105558754000960) (lf 132504104607913) (lf 132504104607913)) (node (lf 53332287348821) (lf 7453250292487068925960) (lf 53332287348821) (lf 53332287348821)) (node (lf 3309863) (lf 7453340386469849055280) (lf 3309863) (lf 3309863))) (node (node (lf 32437673631771) (lf 131948912115740) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738221944865) (lf 1035945568885194824) (lf 35738221944865) (lf 35738221944865)) (node (lf 123710025212113) (lf 1044926382410612748) (lf 123710025212113) (lf 123710025212113)) (lf 3514795)) (node (node (lf 12013887651) (lf 1116985074618269736) (lf 12013887651) (lf 12013887651)) (node (lf 50032947060803) (lf 9150566962934502342742) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175177933) (lf 8191264178321450680342) (lf 16175177933) (lf 16175177933)) (lf 136348502523932)) (node (node (lf 8633913990596238000266) (lf 94564711563308) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750412365) (lf 936856482887630916) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712007896) (lf 7969759141945038684196) (lf 16712007896) (lf 16712007896)) (lf 1116998269764829248))) (node (node (node (lf 1433745) (lf 837761893560287260) (lf 1433745) (lf 1433745)) (node (lf 417831) (lf 1008911876090396736) (lf 417831) (lf 417831)) (node (lf 52232909840411) (lf 8191237149027105013768) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277113) (lf 7674755366246876266558) (lf 3277113) (lf 3277113))) (node (node (lf 1279055281669775386) (lf 1117012562409111580) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 15235326147) (lf 128649974808648) (lf 15235326147) (lf 15235326147)) (node (lf 15772475619) (lf 1044943974596919308) (lf 15772475619) (lf 15772475619)) (lf 3285391)) (node (node (lf 8486285992611741450374) (lf 8634040089182418419752) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8634004080183119200394) (lf 1053965465221365856) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789224625) (lf 7453277323980437848090) (lf 132506789224625) (lf 132506789224625)) (lf 1080956278606266408)) (node (node (lf 97318390292621) (lf 864793388674187322) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556881) (lf 5682272789415183171592) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195139) (lf 1044928583178731558) (lf 3195139) (lf 3195139)) (lf 131950455947336)))) (node (node (node (node (lf 4630585349) (lf 126452897726548) (lf 4630585349) (lf 4630585349)) (node (lf 7449468967) (lf 8265060181606887161914) (lf 7449468967) (lf 7449468967)) (node (lf 1531287650685304900) (lf 693629116787933192) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3211535) (lf 7969903258232626429990) (lf 3211535) (lf 3211535))) (node (node (lf 3288604689) (lf 1116987273641295900) (lf 3288604689) (lf 3288604689)) (node (lf 105015911276715) (lf 1053947873035321408) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305037) (lf 5903633720499123699724) (lf 15101305037) (lf 15101305037)) (node (lf 3244363) (lf 1044949476047454278) (lf 3244363) (lf 3244363))) (node (node (lf 14966579351) (lf 837761894499958824) (lf 14966579351) (lf 14966579351)) (node (lf 56630687899719) (lf 1053954470105088076) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076843046387410583718) (lf 7231862349700968775702) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3187075)) (node (node (lf 128104447402121) (lf 837764095402262572) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306155323533) (lf 909801899774525448) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023603) (lf 7674593220167616217120) (lf 2023603) (lf 2023603)) (lf 864793392096739386))) (node (node (node (lf 9740205152083120300038) (lf 119856096378970) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 106114751783085) (lf 8634058113476532584506) (lf 106114751783085) (lf 106114751783085)) (node (lf 122609976631495) (lf 738665113061720072) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211553) (lf 1044942877098541098) (lf 3211553) (lf 3211553))) (node (node (lf 14429708439) (lf 1035933474257109020) (lf 14429708439) (lf 14429708439)) (node (lf 106115691405487) (lf 1117004865827602504) (lf 106115691405487) (lf 106115691405487)) (node (lf 14967038159) (lf 6125057699778824273932) (lf 14967038159) (lf 14967038159)) (lf 3408215)) (node (node (lf 1008911880453079184) (lf 864783494143279144) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 48933166964805) (lf 1080987063388209236) (lf 48933166964805) (lf 48933166964805)) (node (lf 13355992209000575549482) (lf 7305766419586253045782) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 9060286492)) (node (node (lf 90068884478223274941366282) (lf 94563637723180) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 936836691275677728) (lf 7449731143) (lf 7449731143)) (node (lf 16712130791) (lf 909815093041643552) (lf 16712130791) (lf 16712130791)) (lf 105562444988480))) (node (node (node (lf 112711552868493) (lf 128652189450340) (lf 112711552868493) (lf 112711552868493)) (node (lf 8855301943827497320616) (lf 105559827742784) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 66526963769431) (lf 7231916385199915925512) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260715) (lf 7969876242132420296752) (lf 3260715) (lf 3260715))) (node (node (lf 32437673615379) (lf 1053954470104891420) (lf 32437673615379) (lf 32437673615379)) (node (lf 106115624206496) (lf 1008926169741606984) (lf 106115624206496) (lf 106115624206496)) (node (lf 123709890961569) (lf 1044928581433901068) (lf 123709890961569) (lf 123709890961569)) (lf 3457381)) (node (node (lf 55528088969221) (lf 918826689671823400) (lf 55528088969221) (lf 55528088969221)) (node (lf 99740291233316286277107722) (lf 9150593984532266614870) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129856929895) (lf 1044953870872805398) (lf 62129856929895) (lf 62129856929895)) (lf 837761898996252712)) (node (node (lf 33538393350187) (lf 9150548925446248644652) (lf 33538393350187) (lf 33538393350187)) (node (lf 62127843418185) (lf 972888578441543754) (lf 62127843418185) (lf 62127843418185)) (node (lf 1007677) (lf 1044931881579446308) (lf 1007677) (lf 1007677)) (lf 9328820296))) (node (node (node (lf 1695883) (lf 1008898681950502940) (lf 1695883) (lf 1695883)) (node (lf 319511) (lf 1080969471202066496) (lf 319511) (lf 319511)) (node (lf 12765696389844702937114) (lf 7969885227341442498568) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3506491) (lf 7674737355146901635140) (lf 3506491) (lf 3506491))) (node (node (lf 2214846491) (lf 128649974808604) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 1080990361923141704) (lf 14161633475) (lf 14161633475)) (node (lf 15772442787) (lf 1044946173620207628) (lf 15772442787) (lf 15772442787)) (lf 3457393)) (node (node (lf 1384489) (lf 8634058103580927934504) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 8855473106447699329120) (lf 1679437) (lf 1679437)) (node (lf 132506722107568) (lf 1044942876024799258) (lf 132506722107568) (lf 132506722107568)) (lf 94567060275244)) (node (node (lf 130304007577765) (lf 864793389747929146) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008921229322190992) (lf 6493929528659879837704) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3416479) (lf 7674638259462424887334) (lf 3416479) (lf 3416479)) (lf 963882479772155980))))) (node (node (node (node (node (lf 548869) (lf 1053954472319729740) (lf 548869) (lf 548869)) (node (lf 1062946280693907596) (lf 102260219117626) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728595) (lf 7674521149379438624776) (lf 1728595) (lf 1728595)) (node (lf 3211529) (lf 7453340380972290916390) (lf 3211529) (lf 3211529))) (node (node (lf 1695903) (lf 1116985074618007580) (lf 1695903) (lf 1695903)) (node (lf 991273) (lf 8486466149786613104704) (lf 991273) (lf 991273)) (node (lf 121510733373595) (lf 1044946173351772168) (lf 121510733373595) (lf 121510733373595)) (node (lf 3350935) (lf 7969903274725300846660) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 1117021358502264860) (lf 6375596059) (lf 6375596059)) (node (lf 46734412161093) (lf 1008918473160163404) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 6051225692985136201750) (lf 1892455) (lf 1892455)) (lf 3424627)) (node (node (lf 26940786663433) (lf 1035920280117870632) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495239061920104516) (lf 1117019159478976612) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1007735) (lf 8191264180520473935898) (lf 1007735) (lf 1007735)) (lf 963864887317676076))) (node (node (node (lf 319495) (lf 981902375571374166) (lf 319495) (lf 319495)) (node (lf 12819226795) (lf 981886979388637242) (lf 12819226795) (lf 12819226795)) (node (lf 52232775720983) (lf 7453205256490795139080) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162391) (lf 1044949473899970598) (lf 3162391) (lf 3162391))) (node (node (lf 11879456909) (lf 963872580610506780) (lf 11879456909) (lf 11879456909)) (node (lf 104466155389082) (lf 8855491103254022799424) (lf 104466155389082) (lf 104466155389082)) (node (lf 12913153249393488019486) (lf 7674521151578461880332) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3178833) (lf 8191291228506517274698) (lf 3178833) (lf 3178833))) (node (node (lf 10625612834976808796176) (lf 837761896379007016) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217821735768159698950) (lf 9150666036628746534988) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835915945) (lf 7453232285785140805654) (lf 136904835915945) (lf 136904835915945)) (lf 3441021)) (node (node (lf 792726454291169416) (lf 864785691287486508) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8707854109071898132620) (lf 891795197846405142) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 991349) (lf 7453340377673756033056) (lf 991349) (lf 991349)) (lf 102263910203450))) (node (node (node (lf 352267) (lf 1117012563684425818) (lf 352267) (lf 352267)) (node (lf 106114751766697) (lf 1053944574500438074) (lf 106114751766697) (lf 106114751766697)) (node (lf 9076798002144061571270) (lf 7305658325498614562824) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195173) (lf 891806192090267690) (lf 3195173) (lf 3195173))) (node (node (lf 10805764233) (lf 5637734428) (lf 10805764233) (lf 10805764233)) (node (lf 12819325103) (lf 126450682986568) (lf 12819325103) (lf 12819325103)) (node (lf 53332689952801) (lf 7969732107153134878732) (lf 53332689952801) (lf 53332689952801)) (lf 3473755)) (node (node (lf 11208532131) (lf 918826688061177896) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852101) (lf 1053968763756265556) (lf 48933703852101) (lf 48933703852101)) (node (lf 129758144512170) (lf 7674728322658879438870) (lf 129758144512170) (lf 129758144512170)) (lf 117657073008668)) (node (node (lf 102815948431523) (lf 1035922479140896812) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966989007) (lf 909818392046288934) (lf 14966989007) (lf 14966989007)) (node (lf 2039929) (lf 7305658340891777351716) (lf 2039929) (lf 2039929)) (lf 981890281211904064))) (node (node (node (lf 253969) (lf 1080990363466727526) (lf 253969) (lf 253969)) (node (lf 1466419) (lf 918839882737614912) (lf 1466419) (lf 1466419)) (node (lf 66526963769417) (lf 1044931879700398088) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178801) (lf 7674755358550294872112) (lf 3178801) (lf 3178801))) (node (node (lf 120409073901723) (lf 131948912214044) (lf 120409073901723) (lf 120409073901723)) (node (lf 1597507) (lf 1117012562409111624) (lf 1597507) (lf 1597507)) (node (lf 1013431976714698912) (lf 7453340366678639755276) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3424615)) (node (node (lf 11611185315) (lf 92365688307752) (lf 11611185315) (lf 11611185315)) (node (lf 129206375243971) (lf 9150639020528540401750) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856716849) (lf 6272640667264605274138) (lf 62129856716849) (lf 62129856716849)) (lf 963862688294420520)) (node (node (lf 33538393350181) (lf 1053936877919043628) (lf 33538393350181) (lf 33538393350181)) (node (lf 101553310987325458780586000) (lf 5903588682303826657288) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2015454) (lf 7453376408669798318116) (lf 2015454) (lf 2015454)) (lf 123154362794056)))) (node (node (node (node (lf 1597575) (lf 117656804573268) (lf 1597575) (lf 1597575)) (node (lf 3288719399) (lf 102261292859450) (lf 3288719399) (lf 3288719399)) (node (lf 14698602707) (lf 675614718278418440) (lf 14698602707) (lf 14698602707)) (node (lf 3178765) (lf 7674728331454972461094) (lf 3178765) (lf 3178765))) (node (node (lf 1140957193) (lf 918828887084204060) (lf 1140957193) (lf 1140957193)) (node (lf 33539064422427) (lf 981890278594658368) (lf 33539064422427) (lf 33539064422427)) (node (lf 999920078253867210) (lf 936823496666382344) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3547567) (lf 1044953873959813188) (lf 3547567) (lf 3547567))) (node (node (lf 10805829783) (lf 774711499716657192) (lf 10805829783) (lf 10805829783)) (node (lf 13691822274) (lf 1080976068271833164) (lf 13691822274) (lf 13691822274)) (node (lf 13208400242012121219110) (lf 6051252714582900473878) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3252619)) (node (node (lf 2751766537) (lf 9150620980841263448104) (lf 2751766537) (lf 2751766537)) (node (lf 130306155323595) (lf 8855491124144743727206) (lf 130306155323595) (lf 130306155323595)) (node (lf 1007715) (lf 1044953871141240858) (lf 1007715) (lf 1007715)) (lf 1008900883859898412))) (node (node (node (lf 1368199) (lf 117656804687958) (lf 1368199) (lf 1368199)) (node (lf 62125695672361) (lf 1080966172667183162) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511405016791359471638) (lf 6272631650169745866760) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195163) (lf 7453277332776530870314) (lf 3195163) (lf 3195163))) (node (node (lf 14026940553) (lf 1116994970222805020) (lf 14026940553) (lf 14026940553)) (node (lf 4094124061) (lf 963882476215304264) (lf 4094124061) (lf 4094124061)) (node (lf 15101321431) (lf 7010456379322219577356) (lf 15101321431) (lf 15101321431)) (node (lf 3375445) (lf 1044957172897398858) (lf 3375445) (lf 3375445))) (node (node (lf 12953329823) (lf 9150422822457658785832) (lf 12953329823) (lf 12953329823)) (node (lf 127008023109831) (lf 1080981565829988436) (lf 127008023109831) (lf 127008023109831)) (node (lf 131957033582760) (lf 7674611229068567592982) (lf 131957033582760) (lf 131957033582760)) (lf 3383707)) (node (node (lf 1044931881915941000) (lf 8265006130714777223212) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5436465227) (lf 909811794976522266) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 7453376406470775062560) (lf 8121147495) (lf 8121147495)) (lf 1035930178205564986))) (node (node (node (lf 1400971) (lf 1035951068926492768) (lf 1400971) (lf 1400971)) (node (lf 132504104607917) (lf 9150639005135377612858) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798002144061472918) (lf 1044926382142177288) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162407) (lf 1044949474168406058) (lf 3162407) (lf 3162407))) (node (node (lf 14563942537) (lf 6711476252) (lf 14563942537) (lf 14563942537)) (node (lf 4362592289) (lf 981902372551442504) (lf 4362592289) (lf 4362592289)) (node (lf 1585320401457250336) (lf 7231871351402665394188) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3408225)) (node (node (lf 11476983971) (lf 1008898681950765096) (lf 11476983971) (lf 11476983971)) (node (lf 12101460473106039095364) (lf 1117024657037197396) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16175177963) (lf 7674737329858134196246) (lf 16175177963) (lf 16175177963)) (lf 9328951324)) (node (node (lf 6862972516324592599178) (lf 918828888695078956) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 999913480378728646) (lf 855780694075883568) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 136905708339416) (lf 747687705479266340) (lf 136905708339416) (lf 136905708339416)) (lf 105562445217856))) (node (node (node (lf 1187979) (lf 1117024658043895920) (lf 1187979) (lf 1187979)) (node (lf 12550824099) (lf 9150503900445091135552) (lf 12550824099) (lf 12550824099)) (node (lf 16711950553) (lf 7453367386077380771848) (lf 16711950553) (lf 16711950553)) (node (lf 3178809) (lf 1044949474571059248) (lf 3178809) (lf 3178809))) (node (node (lf 981886983952621706) (lf 1053959967663112220) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 13356277955) (lf 1080987063388209224) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 1044942875085275148) (lf 6913040483) (lf 6913040483)) (lf 3441003)) (node (node (lf 88859811084653856798556166) (lf 1116985074618368040) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314800843) (lf 9150621008329054142554) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507057856721) (lf 8191102050933888303130) (lf 132507057856721) (lf 132507057856721)) (lf 92368037249064)) (node (node (lf 11068316684945203691532) (lf 9150666019036560490540) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 132505178595533) (lf 7453115184498247565320) (lf 132505178595533) (lf 132505178595533)) (node (lf 16510599358) (lf 7231889380094826070054) (lf 16510599358) (lf 16510599358)) (lf 126452897726536)))) (node (node (node (node (lf 106663500660870) (lf 123154631229524) (lf 106663500660870) (lf 106663500660870)) (node (lf 4228243499) (lf 1116994970222919738) (lf 4228243499) (lf 4228243499)) (node (lf 48933972369477) (lf 7453178234893030866952) (lf 48933972369477) (lf 48933972369477)) (node (lf 3293453) (lf 7674737338654227218470) (lf 3293453) (lf 3293453))) (node (node (lf 2214731785) (lf 1035922479140667420) (lf 2214731785) (lf 2214731785)) (node (lf 94905178124558541550665754) (lf 8634085138372831739968) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 999919527894007962) (lf 999873891449683976) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293511) (lf 7969903275824812474438) (lf 3293511) (lf 3293511))) (node (node (lf 12819095707) (lf 8633850937998068514856) (lf 12819095707) (lf 12819095707)) (node (lf 1671365) (lf 8634085144969901506636) (lf 1671365) (lf 1671365)) (node (lf 1108013067185963206) (lf 7305631311597431685142) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3449251)) (node (node (lf 128104447402149) (lf 7084387488397454164012) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306155323589) (lf 747672313188892680) (lf 130306155323589) (lf 130306155323589)) (node (lf 111830139851395718072385586) (lf 6272640670563140157472) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1080958477897957420))) (node (node (node (lf 9740205138888510980100) (lf 1117010364661170262) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 91882494582086001678942224) (lf 9150548933142830039098) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110881943) (lf 7453223270889304653832) (lf 122610110881943) (lf 122610110881943)) (node (lf 3391773) (lf 7305793452179133595690) (lf 3391773) (lf 3391773))) (node (node (lf 1812127763) (lf 963875879145439260) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 1035940071326974024) (lf 1564735) (lf 1564735)) (node (lf 14967070935) (lf 7305631306099873546252) (lf 14967070935) (lf 14967070935)) (lf 3490133)) (node (node (lf 15100813457) (lf 7896071247040891846696) (lf 15100813457) (lf 15100813457)) (node (lf 1035945575865442438) (lf 1117012562409111636) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1925227) (lf 7453277321781414592534) (lf 1925227) (lf 1925227)) (lf 102263909990428)) (node (node (lf 58826892337187) (lf 8855301941074556616748) (lf 58826892337187) (lf 58826892337187)) (node (lf 6375989323) (lf 792721503199559712) (lf 6375989323) (lf 6375989323)) (node (lf 974951) (lf 7969903254934091546656) (lf 974951) (lf 974951)) (lf 1116994971229945914))) (node (node (node (lf 80999653353768227677749252) (lf 1117015861950873696) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132503030800529) (lf 963875879145504832) (lf 132503030800529) (lf 132503030800529)) (node (lf 48934106603593) (lf 7674611221371986198536) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162411) (lf 7305793455477668479024) (lf 3162411) (lf 3162411))) (node (node (lf 32437539397651) (lf 136347495497756) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362477601) (lf 1053959967663112264) (lf 4362477601) (lf 4362477601)) (node (lf 123710025179345) (lf 7231889365801174908940) (lf 123710025179345) (lf 123710025179345)) (lf 3375461)) (node (node (lf 15235113123) (lf 918826688598081576) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 1008923970986836054) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177901) (lf 1044946174291296278) (lf 16175177901) (lf 16175177901)) (lf 136348770959388)) (node (node (lf 8633913991695749628042) (lf 1053936877918912556) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843434573) (lf 972885279906660420) (lf 62127843434573) (lf 62127843434573)) (node (lf 1007723) (lf 1044928583044513828) (lf 1007723) (lf 1007723)) (lf 112159246352456))) (node (node (node (lf 1695889) (lf 864783491727163420) (lf 1695889) (lf 1695889)) (node (lf 417815) (lf 105559827841088) (lf 417815) (lf 417815)) (node (lf 50033349713947) (lf 1044942874816839688) (lf 50033349713947) (lf 50033349713947)) (node (lf 3359035) (lf 7969903271426765963326) (lf 3359035) (lf 3359035))) (node (node (lf 10478020867438799962124) (lf 1035951066443415580) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 13624729795) (lf 131948912345160) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 7674755338759085572108) (lf 15504007363) (lf 15504007363)) (lf 3309935)) (node (node (lf 1035920284480454790) (lf 8855401018067335692328) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8634058124478226456714) (lf 1080987063388242016) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132506990739664) (lf 7453340374375221149722) (lf 132506990739664) (lf 132506990739664)) (lf 1116985075625295912)) (node (node (lf 95119232770189) (lf 7896071256936496496698) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178579089) (lf 5903633718300100444168) (lf 132505178579089) (lf 132505178579089)) (node (lf 3227907) (lf 7231916401692590342182) (lf 3227907) (lf 3227907)) (lf 136348502523976)))) (node (node (node (node (lf 2483134469) (lf 128652189450324) (lf 2483134469) (lf 2483134469)) (node (lf 11879702699) (lf 918836585276473402) (lf 11879702699) (lf 11879702699)) (node (lf 1531287650886656068) (lf 6051252706886319079432) (lf 1531287650886656068) (lf 1531287650886656068)) (node (lf 3244303) (lf 8191264187117543702566) (lf 3244303) (lf 3244303))) (node (node (lf 5436088337) (lf 864793387331960860) (lf 5436088337) (lf 5436088337)) (node (lf 105015911276699) (lf 1080969471202197568) (lf 105015911276699) (lf 105015911276699)) (node (lf 123160135155916) (lf 6051207673089068548108) (lf 123160135155916) (lf 123160135155916)) (node (lf 3342667) (lf 1044953874094030918) (lf 3342667) (lf 3342667))) (node (node (lf 14966841503) (lf 7527109343968265453608) (lf 14966841503) (lf 14966841503)) (node (lf 56630151012419) (lf 1080976068271964236) (lf 56630151012419) (lf 56630151012419)) (node (lf 1108013067185733798) (lf 7305649325995941199894) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3219847)) (node (node (lf 97318121808009) (lf 8486340038001930223660) (lf 97318121808009) (lf 97318121808009)) (node (lf 121509793800333) (lf 765688910319009804) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 747685506456010784) (lf 1859795) (lf 1859795)) (lf 864793392365174842))) (node (node (node (lf 92368641532038) (lf 1053962168901124186) (lf 92368641532038) (lf 92368641532038)) (node (lf 132503030849709) (lf 9150566947541339553850) (lf 132503030849709) (lf 132503030849709)) (node (lf 118211661586583) (lf 6272640657369000624136) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244321) (lf 882798992835510314) (lf 3244321) (lf 3244321))) (node (node (lf 117658348609670) (lf 1053947873035026460) (lf 117658348609670) (lf 117658348609670)) (node (lf 106115691405471) (lf 117653516222536) (lf 106115691405471) (lf 106115691405471)) (node (lf 14967038111) (lf 7231862344203410636812) (lf 14967038111) (lf 14967038111)) (lf 3490135)) (node (node (lf 2617548835) (lf 8486367057400671240232) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 1117015860944044116) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355992207350703931434) (lf 7453340372176197894166) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 112159514787868)) (node (node (lf 90068884532267570048622602) (lf 963864884029227052) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449862223) (lf 936836691678330912) (lf 7449862223) (lf 7449862223)) (node (lf 16712130775) (lf 1044953871543894048) (lf 16712130775) (lf 16712130775)) (lf 918839886428602432))) (node (node (node (lf 94567664820362) (lf 131950455947364) (lf 94567664820362) (lf 94567664820362)) (node (lf 8855234388183685070992) (lf 1035933474257174592) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 66526426882121) (lf 7305703361494888349704) (lf 66526426882121) (lf 66526426882121)) (node (lf 3309867) (lf 7453376415266868084784) (lf 3309867) (lf 3309867))) (node (node (lf 85231410240267290920763402) (lf 1117004865827602460) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953567408) (lf 119853479051336) (lf 12953567408) (lf 12953567408)) (node (lf 123709890896033) (lf 7453277316283856453644) (lf 123709890896033) (lf 123709890896033)) (lf 3506533)) (node (node (lf 10773096719422698307588) (lf 8855355982071061905448) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 113813212455107) (lf 1053959967663226966) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856897103) (lf 6125039693076896153626) (lf 62129856897103) (lf 62129856897103)) (lf 864783496492089384)) (node (node (lf 26941055131661) (lf 9150566939844758159404) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 972891876976427088) (lf 62128917192781) (lf 62128917192781)) (node (lf 208915397509180) (lf 7453340379872779288612) (lf 208915397509180) (lf 208915397509180)) (lf 117656804573256))) (node (node (node (lf 1302663) (lf 92365687947292) (lf 1302663) (lf 1302663)) (node (lf 974871) (lf 1116998268757901376) (lf 974871) (lf 974871)) (node (lf 12765696388194831515674) (lf 1044943974328483848) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3522875) (lf 7969885260326791331908) (lf 3522875) (lf 3522875))) (node (node (lf 2214846487) (lf 131948912345116) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 1117019159478976584) (lf 15235375299) (lf 15235375299)) (node (lf 1603345245797105732) (lf 909804097925365772) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3482023)) (node (node (lf 26940786663461) (lf 9150566937645734903848) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921925) (lf 9150621011627589025888) (lf 44535388921925) (lf 44535388921925)) (node (lf 1085497268139327664) (lf 7453376403172240179226) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 94567328710700)) (node (node (lf 130304007577741) (lf 8486367067296275890234) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080978823360118928) (lf 7010438362724686807048) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3482023) (lf 7969786164642314584102) (lf 3482023) (lf 3482023)) (lf 981896878281670732))))) (node (node (node (node (node (lf 286739) (lf 1080976069815566412) (lf 286739) (lf 286739)) (node (lf 1062944631225090188) (lf 963872580610621498) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839167571) (lf 7969669054559328321544) (lf 5839167571) (lf 5839167571)) (node (lf 3227913) (lf 7969849215037097885734) (lf 3227913) (lf 3227913))) (node (node (lf 1695919) (lf 837764092583575580) (lf 1695919) (lf 1695919)) (node (lf 171531867521064) (lf 8634040102376557953088) (lf 171531867521064) (lf 171531867521064)) (node (lf 122610245066955) (lf 909801898902110216) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375425) (lf 1044946177378304068) (lf 3375425) (lf 3375425))) (node (node (lf 6375596055) (lf 1117024657037197340) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 112156897607756) (lf 55530505183301) (lf 55530505183301)) (node (lf 65428391780423) (lf 6125012669280108625942) (lf 65428391780423) (lf 65428391780423)) (lf 3473779)) (node (node (lf 2751782921) (lf 1080956277062664232) (lf 2751782921) (lf 2751782921)) (node (lf 1495237412451287052) (lf 1080992560946430052) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974947) (lf 1044946174559731738) (lf 974947) (lf 974947)) (lf 963864887586111532))) (node (node (node (lf 581639) (lf 981902375839809622) (lf 581639) (lf 581639)) (node (lf 12819226791) (lf 1008908577555513402) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 7674566185375712411656) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211543) (lf 936839989340799014) (lf 3211543) (lf 3211543))) (node (node (lf 14026940557) (lf 102261292744732) (lf 14026940557) (lf 14026940557)) (node (lf 102816283967642) (lf 9150639008433912496192) (lf 102816283967642) (lf 102816283967642)) (node (lf 123710025195727) (lf 1044917586317459468) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211601) (lf 1044949476315889738) (lf 3211601) (lf 3211601))) (node (node (lf 10625756950164884652048) (lf 8486340035802906968104) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 118211393151171) (lf 981902372551442516) (lf 118211393151171) (lf 118211393151171)) (node (lf 136905372803241) (lf 7969741119849947774998) (lf 136905372803241) (lf 136905372803241)) (lf 3473789)) (node (node (lf 1044931881915957412) (lf 7527136367765052981292) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8707854107422429315212) (lf 972859991139221526) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958565) (lf 7305793446681575456800) (lf 958565) (lf 958565)) (lf 963872584167505978))) (node (node (node (lf 614411) (lf 123154362826848) (lf 614411) (lf 614411)) (node (lf 97318390276241) (lf 1116994970223149114) (lf 97318390276241) (lf 97318390276241)) (node (lf 8191327264458147414166) (lf 7453232278088559411208) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227941) (lf 7674755355251759988778) (lf 3227941) (lf 3227941))) (node (node (lf 1319049) (lf 117653516124188) (lf 1319049) (lf 1319049)) (node (lf 12819325087) (lf 128649974677576) (lf 12819325087) (lf 12819325087)) (node (lf 53332287299617) (lf 1044925282898968588) (lf 53332287299617) (lf 53332287299617)) (lf 3490139)) (node (node (lf 11476967587) (lf 92364614467624) (lf 11476967587) (lf 11476967587)) (node (lf 44535120437257) (lf 1117019159478976596) (lf 44535120437257) (lf 44535120437257)) (node (lf 129758144315562) (lf 7969876227838769135638) (lf 129758144315562) (lf 129758144315562)) (lf 119856096296988)) (node (node (lf 129205167038635) (lf 1053936877918814252) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893198023) (lf 909818392448942118) (lf 13893198023) (lf 13893198023)) (node (lf 8121147481) (lf 7453232293481722200100) (lf 8121147481) (lf 8121147481)) (lf 1008911878707740736))) (node (node (node (lf 385041) (lf 1117019160754192486) (lf 385041) (lf 385041)) (node (lf 483379) (lf 8265060184905422045248) (lf 483379) (lf 483379)) (node (lf 136904298930391) (lf 7453340364479616499720) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211569) (lf 7969903263730184568880) (lf 3211569) (lf 3211569))) (node (node (lf 102265185853578) (lf 136347495596060) (lf 102265185853578) (lf 102265185853578)) (node (lf 4765294659) (lf 123152013983816) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976446263456) (lf 7453367388276404027404) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3457383)) (node (node (lf 11611218085) (lf 1035920280117739560) (lf 11611218085) (lf 11611218085)) (node (lf 129207314784459) (lf 9150666042126304673878) (lf 129207314784459) (lf 129207314784459)) (node (lf 202317723713616) (lf 7231871359099246788634) (lf 202317723713616) (lf 202317723713616)) (lf 981877086803935272)) (node (node (lf 26941055082509) (lf 1116987273641754668) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901283135817486237712) (lf 6124949611188743929864) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2015422) (lf 7674755351953225105444) (lf 2015422) (lf 2015422)) (lf 123154631229512)))) (node (node (node (node (lf 1335435) (lf 117657073008724) (lf 1335435) (lf 1335435)) (node (lf 4228259887) (lf 1035930175722291258) (lf 4228259887) (lf 4228259887)) (node (lf 14430134467) (lf 5903651732698609958920) (lf 14430134467) (lf 14430134467)) (node (lf 3195149) (lf 7969876236634862157862) (lf 3195149) (lf 3195149))) (node (node (lf 2214731789) (lf 94563637493788) (lf 2214731789) (lf 2214731789)) (node (lf 34638576050203) (lf 9150566950839874437184) (lf 34638576050203) (lf 34638576050203)) (node (lf 999920078253867162) (lf 1044953869933281288) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162439) (lf 1044957172494745668) (lf 3162439) (lf 3162439))) (node (node (lf 12819112095) (lf 774711500521963560) (lf 12819112095) (lf 12819112095)) (node (lf 13691822274) (lf 1117004865827668044) (lf 13691822274) (lf 13691822274)) (node (lf 13208400238163494748198) (lf 6125039690877872898070) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375481)) (node (node (lf 3288670217) (lf 8855491090059883266088) (lf 3288670217) (lf 3288670217)) (node (lf 114912724082829) (lf 9150639029324633423974) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007699) (lf 6125057710773940551712) (lf 1007699) (lf 1007699)) (lf 94567328940076))) (node (node (node (lf 1630343) (lf 1035945571099918422) (lf 1630343) (lf 1630343)) (node (lf 62126769446957) (lf 1116994970223018042) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610110882003) (lf 6493992579054663139336) (lf 122610110882003) (lf 122610110882003)) (node (lf 3277083) (lf 7969786166841337839658) (lf 3277083) (lf 3277083))) (node (node (lf 11879587985) (lf 105557948629020) (lf 11879587985) (lf 11879587985)) (node (lf 4362575917) (lf 981896874993221704) (lf 4362575917) (lf 4362575917)) (node (lf 15101321423) (lf 7231817308207136849932) (lf 15101321423) (lf 15101321423)) (node (lf 3391829) (lf 1044953874765119568) (lf 3391829) (lf 3391829))) (node (node (lf 15100813471) (lf 864783492264230952) (lf 15100813471) (lf 15100813471)) (node (lf 963883583311200390) (lf 1117010363385823316) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136355080093864) (lf 7969759134248457289750) (lf 136355080093864) (lf 136355080093864)) (lf 92368036757532)) (node (node (lf 1400875) (lf 864785693166534700) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 909811795379175450) (lf 6376005711) (lf 6376005711)) (node (lf 8121147479) (lf 7674737335355692335136) (lf 8121147479) (lf 8121147479)) (lf 1053944576715079738))) (node (node (node (lf 1663115) (lf 1053965467436007520) (lf 1663115) (lf 1663115)) (node (lf 132503030833297) (lf 9150666026733141884986) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798001593970114710) (lf 747672312316477448) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211559) (lf 1044953872214982698) (lf 3211559) (lf 3211559))) (node (node (lf 118757994446984) (lf 126450682888220) (lf 118757994446984) (lf 118757994446984)) (node (lf 35738356162593) (lf 1008923970718318664) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401054597152) (lf 7453232280287582666764) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3440993)) (node (node (lf 12013854883) (lf 92365688209448) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 8265123247394833252438) (lf 1663051) (lf 1663051)) (node (lf 15906726093) (lf 7674755344256643710998) (lf 15906726093) (lf 15906726093)) (lf 128652189450268)) (node (node (lf 8633859947400709554314) (lf 9150503889449974857772) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 891820486613844036) (lf 1712209) (lf 1712209)) (node (lf 16712122600) (lf 7231889378995314442276) (lf 16712122600) (lf 16712122600)) (lf 1035933476472012864))) (node (node (node (lf 1187975) (lf 1117024658312331376) (lf 1187975) (lf 1187975)) (node (lf 1466533) (lf 963875879145603136) (lf 1466533) (lf 1466533)) (node (lf 136354476007638) (lf 7674728314962298044424) (lf 136354476007638) (lf 136354476007638)) (node (lf 3211577) (lf 1044953872617635888) (lf 3211577) (lf 3211577))) (node (node (lf 18143888236557) (lf 1080981565829988380) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 1117015860944044104) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 7453376395475658784780) (lf 7181475939) (lf 7181475939)) (lf 3457387)) (node (node (lf 127005338443943) (lf 8265105207707556298792) (lf 127005338443943) (lf 127005338443943)) (node (lf 129207314768067) (lf 9150639022727563657306) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507057856689) (lf 6494019610548032061466) (lf 132507057856689) (lf 132507057856689)) (lf 1035920282332479528)) (node (node (lf 11068316686594672459788) (lf 864793387868880954) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 132506252353743) (lf 7674476113383164837896) (lf 132506252353743) (lf 132506252353743)) (node (lf 3162371) (lf 7453250308979743342630) (lf 3162371) (lf 3162371)) (lf 128651921014856)))) (node (node (node (node (lf 872488965) (lf 9060515924) (lf 872488965) (lf 872488965)) (node (lf 7449468971) (lf 918836584202731578) (lf 7449468971) (lf 7449468971)) (node (lf 12544308436063486623812) (lf 7674539163777948139528) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3326221) (lf 7969885243834116915238) (lf 3326221) (lf 3326221))) (node (node (lf 3288473609) (lf 1053936877918584860) (lf 3288473609) (lf 3288473609)) (node (lf 94905178124558541550600218) (lf 9150593972437638709312) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101305051) (lf 127552476528648) (lf 15101305051) (lf 15101305051)) (node (lf 3408201) (lf 1044946177512521798) (lf 3408201) (lf 3408201))) (node (node (lf 14966579355) (lf 9150359772062875484200) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 9150593979034708475980) (lf 1630279) (lf 1630279)) (node (lf 1108013067185963174) (lf 7453205264187376533526) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3473785)) (node (node (lf 97318121824393) (lf 837764093523214380) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912724033677) (lf 882780302010253320) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023651) (lf 7231871362397781671968) (lf 2023651) (lf 2023651)) (lf 1116987274648551468))) (node (node (node (lf 79791760605864921497911300) (lf 1008926172358901850) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 91882494649641645491159056) (lf 8265123232001670463546) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 135804250415303) (lf 7674584199774221926408) (lf 135804250415303) (lf 135804250415303)) (node (lf 3522845) (lf 7453367404769078444074) (lf 3522845) (lf 3522845))) (node (node (lf 5570256915) (lf 1008911876090232860) (lf 5570256915) (lf 5570256915)) (node (lf 4362592315) (lf 1053954470104891464) (lf 4362592315) (lf 4362592315)) (node (lf 14967070927) (lf 7453205258689818394636) (lf 14967070927) (lf 14967070927)) (lf 3539285)) (node (node (lf 15101075617) (lf 8043645199630836695080) (lf 15101075617) (lf 15101075617)) (node (lf 8486466157489704943750) (lf 123152013983828) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61030076604459) (lf 1044931880639922198) (lf 61030076604459) (lf 61030076604459)) (lf 105562176487452)) (node (node (lf 58827831877675) (lf 9150449846254446313516) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 792721503602212896) (lf 7449731147) (lf 7449731147)) (node (lf 974935) (lf 8191264183819008819232) (lf 974935) (lf 974935)) (lf 1116994971498381370))) (node (node (node (lf 81000833945388945089052676) (lf 1117015862219309152) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132504104607889) (lf 981890277923422272) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426882133) (lf 1044928581165465608) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195179) (lf 7453367408067613327408) (lf 3195179) (lf 3195179))) (node (node (lf 50029725442067) (lf 963882476215304220) (lf 50029725442067) (lf 50029725442067)) (node (lf 11806208975238779502624) (lf 1080981565829988424) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 123710025113761) (lf 7453250294686092181516) (lf 123710025113761) (lf 123710025113761)) (lf 3391845)) (node (node (lf 1351717) (lf 7896125290236420390952) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 8634085150467459645526) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906480301) (lf 7969930271034297679894) (lf 15906480301) (lf 15906480301)) (lf 774711504212951080)) (node (node (lf 1417261) (lf 1116987273641623596) (lf 1417261) (lf 1417261)) (node (lf 62128917192783) (lf 127556503167044) (lf 62128917192783) (lf 62128917192783)) (node (lf 1007707) (lf 7674638258362913259556) (lf 1007707) (lf 1007707)) (lf 112159514787912))) (node (node (node (lf 1302667) (lf 92363808899100) (lf 1302667) (lf 1302667)) (node (lf 516135) (lf 1035933474257272896) (lf 516135) (lf 516135)) (node (lf 12765696389844703002698) (lf 882780301137838088) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3440955) (lf 1044946176975650878) (lf 3440955) (lf 3440955))) (node (node (lf 1279055281669775372) (lf 1117015860944044060) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 14161600707) (lf 136347495727176) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 7969903243938975268876) (lf 15504007331) (lf 15504007331)) (lf 3408241)) (node (node (lf 1035923583082487942) (lf 9150548923247225389096) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8634058123378647646346) (lf 1117015860944076896) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132506990739632) (lf 7453367395972985421850) (lf 132506990739632) (lf 132506990739632)) (lf 1116985075893731368)) (node (node (lf 130303739125925) (lf 8043645209526441345082) (lf 130303739125925) (lf 130303739125925)) (node (lf 132506252353681) (lf 6051207670890045292552) (lf 132506252353681) (lf 132506252353681)) (node (lf 3318163) (lf 7305703377987562766374) (lf 3318163) (lf 3318163)) (lf 136348770959432)))) (node (node (node (node (lf 4630618117) (lf 131950455947348) (lf 4630618117) (lf 4630618117)) (node (lf 11879702695) (lf 8855355991966666555450) (lf 11879702695) (lf 11879702695)) (node (lf 1761367) (lf 6125039683181291503624) (lf 1761367) (lf 1761367)) (node (lf 3260687) (lf 1044946175365038118) (lf 3260687) (lf 3260687))) (node (node (lf 5436219409) (lf 102259413696540) (lf 5436219409) (lf 5436219409)) (node (lf 105015911211163) (lf 1116998268758032448) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 6272568601973985820684) (lf 1826911) (lf 1826911)) (node (lf 3457357) (lf 1044957172628963398) (lf 3457357) (lf 3457357))) (node (node (lf 1318945) (lf 837761895305265192) (lf 1318945) (lf 1318945)) (node (lf 56630687948871) (lf 1117004865827799116) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108012517094375590) (lf 7453223278585886048278) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3375485)) (node (node (lf 128104984289445) (lf 8633913990591875072044) (lf 128104984289445) (lf 128104984289445)) (node (lf 8707854109071898132676) (lf 909804098395127820) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859763) (lf 7453250305681208459296) (lf 1859763) (lf 1859763)) (lf 102263641669690))) (node (node (node (lf 1138699) (lf 1080983766396960858) (lf 1138699) (lf 1138699)) (node (lf 106114751783081) (lf 1008908577824047162) (lf 106114751783081) (lf 106114751783081)) (node (lf 135804653068487) (lf 6494001586253917896712) (lf 135804653068487) (lf 135804653068487)) (node (lf 3277089) (lf 7453376411968333201450) (lf 3277089) (lf 3277089))) (node (node (lf 1319063) (lf 1080969471201902620) (lf 1319063) (lf 1319063)) (node (lf 12953575611) (lf 119852807913544) (lf 12953575611) (lf 12953575611)) (node (lf 8265145767599913156766) (lf 7305649320498383061004) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3359067)) (node (node (lf 2885984291) (lf 8633941009990616088616) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852103) (lf 128649974808660) (lf 48933703852103) (lf 48933703852103)) (node (lf 130307900334251) (lf 7969849206241004863510) (lf 130307900334251) (lf 130307900334251)) (lf 9060384796)) (node (node (lf 90068884532267569981440010) (lf 981879282807144492) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100949364644900102929465414) (lf 87969185513504) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023655) (lf 6272640672762163413028) (lf 2023655) (lf 2023655)) (lf 105562176651328))) (node (node (node (lf 112159850864778) (lf 136348502524004) (lf 112159850864778) (lf 112159850864778)) (node (lf 8855301943827497320592) (lf 1053947873035092032) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332287332425) (lf 7453277314084833198088) (lf 53332287332425) (lf 53332287332425)) (node (lf 3391789) (lf 7674737344151785357360) (lf 3391789) (lf 3391789))) (node (node (lf 85232590831888008332066826) (lf 6711574556) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953567392) (lf 1035947767908483144) (lf 12953567392) (lf 12953567392)) (node (lf 123709622460577) (lf 7674638245168773726220) (lf 123709622460577) (lf 123709622460577)) (lf 3539301)) (node (node (lf 10773348921001831055364) (lf 9150503887250951602216) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 120410416455883) (lf 1117010363385938006) (lf 120410416455883) (lf 120410416455883)) (node (lf 110620845065368920025317422) (lf 7453205266386399789082) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 92368037019688)) (node (node (lf 33538124898341) (lf 8486511174787770613804) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843418129) (lf 127557845344344) (lf 62127843418129) (lf 62127843418129)) (node (lf 1941725) (lf 7305793448880598712356) (lf 1941725) (lf 1941725)) (lf 117657073008712))) (node (node (node (lf 1433735) (lf 1035920280117379100) (lf 1433735) (lf 1433735)) (node (lf 4228177943) (lf 8043744292016778559552) (lf 4228177943) (lf 4228177943)) (node (lf 122610379350227) (lf 891787500392595464) (lf 122610379350227) (lf 122610379350227)) (node (lf 3162431) (lf 8191246189211708604484) (lf 3162431) (lf 3162431))) (node (node (lf 6375612447) (lf 136347495727132) (lf 6375612447) (lf 6375612447)) (node (lf 8338874188302428700867) (lf 1080992560946430024) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603345245797105700) (lf 7969930265536739541004) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3506545)) (node (node (lf 2751782949) (lf 8634085125178692206632) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921869) (lf 8855491120846208843872) (lf 44535388921869) (lf 44535388921869)) (node (lf 974965) (lf 1044943975536443418) (lf 974965) (lf 974965)) (lf 918828891312324652)) (node (node (lf 130303739076749) (lf 8633941019886220738618) (lf 130303739076749) (lf 130303739076749)) (node (lf 8855446076609906966672) (lf 7231799291609604079624) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3514795) (lf 1044931881713664038) (lf 3514795) (lf 3514795)) (lf 1008918476045942860))))))
set_option maxRecDepth 524288 in
private def p28372 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39a075c04b01d50cce0178332866b00bc19a432f805e0cba2e6c5bb0b99394e17a8f048d0300b475f461987361782107cdc71de2387a02ec619041e38147298d751c6608340218141017e369404d805d19ca07740c182d50ca9017672980bf1b4a026c6ba80fb1c660504021820d004a01240608c67030a030c73a82d50caa075c33f8e73014e017232ac6550375195e7c78032841f3f3410786568cff131c1a58fa88cc313e400a465784ee37ba167c54f0bc10ae637e8660841f3f247e78277188e35a46cc818f041e025c081828f059e00840228657037e000c01986030e3619fc15c4657859e083c32b871d0d020ae2775c39b1dd53f3e05f86189f9b09dc6fc4fc98182186232ec55704051856022828f037e197436586151f0e000402a4f87808a040c1478f8701b93e9e0eb8f728d4b0494316c0450c7e18ec379871d0cb618b47d346199f863f22035c06b075e131430c871b0c721a94094822f07d13f2e0228049037a075c02e4337805e0cda7c3c1bf0c5f3e1c3174fc583063f127e4ce051f8f09ec69e4fc5830e317a7e1c27704f2349234ec6850d3918ae38d862a807b00a401e4fc1821a02227dfc01306253ef60a281689f7702ec2254fb98796147a035c09f075e01aa30fc61f00d53ede1428a0091b703bc46d4fb581660f0c0444fb3880e194a7d8c0b31f3f0f140444f6d80123e7c30845f78bee0162348cf6d0d2100ee010803a8d331c7434c4faf809a08740444375809e0dd27d6c24f01113dd60358f7501710de602783789f5700b410f80889f5300ec76b81289f4f06fc00380dc9f4b01d41304fa3802e01627d0c3ad00420bac1a083229f3f1c342fa4f9d804202e2354c6070d513e6e16682b89f330a443294f978c3201aa381c7230e0616527cac021030200640194f938c0e19a2341c6f30d053d8e0358f6302513e46365865c9ed701347b545f78bee01aa30dc61b00d53e3e76b81249f1b01c412c4f8b8c0e18427c4c40b094211e2360c02d0d8106e602281b89f0f1bcc32d4f858cba1b2c30a4f83809202940fc805c8be317c43554f59843e05c2389c0bf05bd17fe2ff86b48d83087c7ac46af8e461b02343c7150e251886310806a8ccb1c8c35746558caa199411946758d0e19d27c0c0a31ee53dfe14a86018c0219d27bec4090ca53dee0508f729ed306ec0358f690cad3dde38d86549ec30b2c11b46518e1a194276bc63d0c0f1c3430347258e5a19d211ac6571eee08d2307c71d0c1d194e2ca85dd1dae1c02327c5951ec21b52326cf0709fd188e39285dc82db0114012814102da06ec327861d8e3a195a2fcc02502d917de30c871b0c1917c603585f90c45001632686530be217dc3018695000900de30e806a800b001401b416d828205b2192c2eb084e0c927aec017011a3d727bcc0550466183c7bbc71d0ccd18a638686289eeb18a4386861c8cd717dc3354005800a0c8a7b9c04900b9189638d86249ebb00cc0358f5d0c053dc6379862e9edf1c6c3264f6d8e3a18b27b5c14703a91a3e38d868e9ed31c7430d4f67808a082c16a809b1ecb04940358f639eba18e27b0c72d0e013d7e0268f5e8dd71c8c3754f5f844a07427aec71b0c313d6e01682271eb305140b846fb805a089c0a281728bfb17f437d40ed809603b27abc13705c53c7623283e11e3905460a781510b4517fe2ff87189eab0f842644f4d84a63d3276fc5ad0b911c8606c80f28bf717ec3908ede9ea717242d28f519e8a1c427a7c0b102753d3608f82e28c03180438fc71f0bb93d2e7a384c89e7f16cc18d8428899b17742668f3f0e413d262658f478d9a3d162fd87210bb91a1e30086869e87132c2d484070d9e1ac420c4f418d5e3cfe39186cc9e7b12642f04f3b8b7a11ac2e847058e0a165279cc3f50af11ac638a86b09e6f16e42f34f358a423cce2dd85ce9e631b1c369867a9e5f1ab435fc72d0d7d3cb635f872d0e1d173629085cc9e5702bc12c4f2988f23c9e2ca86c30e2a1c12792c6ad0d731cb435c4f2384ae090c0444f21844a073278fc54f09320d9c1cf4f1d8b921324201c7130e2a1b3a1fcc3f900ea100a78dc5a908aa101c20b4f1985460a9c78bc04d028e08940e74f15857e0a8a226c2f508993c4e02783c705ea0de2332c71b0cc93c461e5811b088212fa787c33f18f93c3613482709e1701ec04080149e13169c2818f078bba1b6438a8724829305240a585a29e0b00bc1e3832e9e070eb41f44f0185e20bcc13785a28753126c1d44eff80de01f409d4efd8aae178277dc5b90ba13be626b8ef7878a100277ac5331de714b42dd85d0833b00a4055819d00793bc601481a100793bbe0b280149ddb16e42df8528889b013c1e38370888f11342cc84469dd713742f04ee989a61782773c3c31dcb00bc17683309dc700a4056803c9dc30f0c1974edf8b4a177276ec5d706aa3b6e23b8ed98bba1afc76bc72d0e3d3b560a681cc9da71c4436bc7230dad3b460f48ecf8bba198437e87269d9b155c765c49b0bc13b262eb835508f93b1e7638b3b08ae2d62763c45b08c22cb2762c2b1056626d245fc8bf055e2262761c22f0ad53b062ec8267056e0aa41494ebf829a088c0bc4ebd8bae128420584769d773aec22d845d14b13aee52a846515013ae61418285126a116c49c4eb7845e07a22e4c5a50b913ad61ed83e1162d) (q (ReplayFast.packedGroup 6 0x94301860b1ede1b4c33585f9046e157475444c58696131c01d8ed7024d0f5e04d8045041a00941eb43d587960cba035c1410136011432a820d004a01ac26283d50251320e04d818305aa0504022865503ae03ec13d8c031ee6029c64080c31906131c0948f0f1d6d354611a81430e17060c7b081d71ef510860f0842084fb005c046827c863f050401280330c0618947b786d30bde1c2c2fc83ab05ca107c18f8d50828735a40a18dee9caf1104197416d814e084c0a080250036395c1cb806103ae06ec0b686590c3a1414303861b1dce00ec18c8e5c9fc30f0c1fd4fdf8ada17827eec0a70732017a1ebc6030c12182c3698fd30c7e19ac16583d69fb319fc1a582cb1fb200ea7edc2cb1fb33f4c3014fd785da0c321eac08b004a082c02286391d6e0f543694fa7829205a27cbc3b11cd53d8604d8141008a0b5432a4eb780e201cc10586410c7219ac7b08fd2846b050c0c181430282082c7cb8097046a3e9c75b8cb69fab02fc7ce4fd382823ddc7e8c1bf1f9f0a241644fa7846a3e5c04b81430282082c05f8f9d1d6f077400b8eb69f13141417283ab063a0ebc6778cf91b6b110419b4d518a0a0cdc67742359aa23e5c04b81430282082c02e827b1a2e046411a8073014e36cc0618db5069600ec3018f77037e0a247c4423584f6345c0618db51f4e08d27c4c2e3059108d608c809702820094105804502da06ec11a86591f223e243038621007604141a18db71b5a110405e462f81ba18bc0df4f799b663bae1d88dba9aa33e5c0a1805d0146043c04b814104163e0405f80c903ae3de40dd82cb0cb2181c01d827b1aa23bac1a58fb49f9b030468b4fc9817e300a1cdc39b00c1083e1cc827b041d3ed613d8d4e9f5317042f24fa38d1617727cec27b19453e5e0a18f97184a03047c24f97818e3e3e05f827b180508d6105823503753e262ae8dba9f0b09ec68b4f0f8aca321a107c6191a9d050e0a18d99041e3e1478746bd8d7a1c027c3c6bf08ed3e160bd82d5013603ec1058f85199e03bc092863b0c1e18740ee8055000606ea7c2c0a100791c6e05a80fb0c1a184c315863f01ba049414482cb0591128e35f84a308ed083e0a18d990136083c623871b0042026c07d820b008a0b547bc81d71f0a006c7058f73014e38647ac803b0c06182430586d30c7e19ac1ebc12907ae08da7c2c0210136082c02280330c06182430586d30c7e19ac7b98129046e029c1eb8e189ef3082c02282330caa19a400188be9eb30d047098ec585da0c425e3c13f00323ada107c1431b32026c107871b999e03bc16a81dd0416011438d80030ca92f162a882048843007409f827d80aa3e140dd420f9b32026c05082d5041e01140ec813f0ca9050e7628143018e3c3a0a1cccf012207745e38bc50416031c6238017017e03240198d251c36180c08080b50c4a3ddc13a827d017206f40dd8421051a050c3294f2187623882787c18f188d3bae02f8eeb02750bce17982f10b453b160638c47031e031c6238097014601747628dc700be3c3c06480330076386c00d834b1c160e5c70c4f0f8c1619ac051810f04163dcc02f81d703fe08cc1658ecb02753b1604b820b0032076409f8eb78376196445fc60700651cb62e0872b895a1792394c3990bc11c9e09f81bb02ba191c32c472381620fea38ec6a10e1101ae04f806a8cff008433f46558416195230ac2150c291c6e0208f788bef01042fb4005804e001238ac2151f0d0c961da83248e1b00bc7da470b81fa3e72382c0411f4505b6109816c8dfb0d2c7874033804200ca01cc021007100d601080348a7b175429e453b8baa14ea29cc5d50a7111ee2eb847a88ef175c23b45018b4e140206ec04301b901660208058837701140dd40df8086037a071c04301c50c8e013832280ab010402a4359808e0d62190c0270641038602180e08173008c05c4357808e0d5a1adc04706b5015e02080568deb0f741c2441d8b52107220dc5a9083510662d48418837f01140df42938bb20a4a23ec5d708f911e62eb84788533176414c42978bb20a5a14ac5d90529105e2d48416837b01140de46f39d8a22fa378c2af1d6d140e2d3850289fb169c27e44ff8b4e13fa377c7150e091b9638a86e48db31c5436c465f8e46197a31ac7230c69002638680088ce31c3433846478e1a191a369c71b1f2d17be38d85ee8d1b1c6c378468b8d1a1a2a33ec68d0cf9198e34686628c6f1a3431b46d18da61b42363c6d30d8d1af636986bc8d6b1b4c35a46a18da61a82374c6fd0ddd1b9e37e86e68d3f1bf434f46db8dfa1b6a2fac72d0be91b8639686e88d571cb437046858d0a1aaa365c6cb0de9192e365864a8d931bcc36446738de619ca31fc6f30c7d17ce38e85f28c8b1c7432245dd8e561772384c7290bb91c1e39385dc8b2b1c2c2ca47018e121652351c7070b2917d63808594877f1a8c1df40098bea00222f9c5f3001117be2f780088caf025401086569e0b00b47ac4ef98bae3e22778c04d1e413b860178ee09dab02c477c4371809e0dc2031c04900c505c6016817086e7013c1b94377809e0dda0bcc02d02f105d6016817482e700b40b94177805a05da0eac04d03a9073602681cc839f01340e741d1809a074275fc04d1da9074e02681d2866300bc19840bd805602f202fc04900bd0186024806081d3012c07440e78096) (ReplayFast.packedGroup 6 0x316633827f1f91019e00182130282019c03580c518ce309414781bf0cb61a0c7cd40c584ee02e60608fc680cf019c00182130282011401280b918ce2fb41478103009206fc30e861b04fe0eac601802b1f8102e600180c51f863f1a033c00300ba019c6338bed051e3e0c7b98c3503fa08e4152854702fe24a2033c06719ca09fc0608ca280d7040c07d8da480cf3dec11c803c800f09dc63340039bde048402e8d691bde01ac6238067199e000c0de8d9901f602e404680170042010c00380b31c32037c01a86030c0a1824369860f0c7e015c1e9812681bf023400b8021068e0d047058e1305da08d4187860d06f6015a003cdef00ba35a40358c4700ce333c00180b9011a06f46cc80fb002e008402180070c06181430486d30c1e18fc1d58057024e0dec26083d307f63862003c21501f602e4110808d002e0084021803302f6388412c81d704fa0154003860d0c2618ac369863f01be0ef41dd812708e2387470984c1023a3c4438d8d24842b03ec05c808d002e008402182cb024a18f431d863f0c0e183c70f803500ae0854090861e842b0dec1d583d11c3202cc2b983fc837b01746f7806b00ce333c00181211ad2311c16c80af0172088404680170842371c10a81bc846b010c79086d2837b02e4046810f05b202bc1108017006605ec12c81d700aa18347bb8fcf03790856302860f00aa075c32040b98442023400b8021008603bc6cc80af05b2043c09d80c9017e386c6928101016a085430186070c4a02e42128e1d09ae388470c83b1042e00da10ac033006a05ec1a582610c22387a001c06b188e019c667808d002e37bc6b4805d1c0a085414781030caa0374001862d0c1a180c0bd805500ae00d40eb837b0cae386431380b31b3208d409382cb0982096404383fa8caf0d1c7ac8e0a8cab019c6b48ccf01de3664313c6271c09190632082588c8f135c09d4627817e3f0a033c06b188e019c02e8f83031a371a033c05d00d6311c6f780670c4e3662314c11d0591000e06e860300660004001871481bb0a3c10a862b1eee037400381be8c4f02540528f831b8e3dcc0eb8121178d019e02e80a500d6311c6f78d690c4e381411082d91f06371c00c862900ce026470c872703ae096412f8573035119060cf8e1e81bb0a3c08180dc8c53043c00c813f0066180c7bb82c9051204840df4627988e3e0c6e38019014a08541478fcb0cb2181c01980991c323e047ee861983fa1782166c215051e0b3411a46118ae63862035c06b02f60174055803c82db0af4044406b9ad237bc0638d9900d6333c02e816d011e03bc09f801d03c20154308864702b901ae02e8d691bde031c6cc84391c0a03ec055802900923e0c6e3813f00d6019c04e8e190aba387406080cb1fba349470d80b5084a02e4313861d0376075c30c80608abb088408e8fb080d7012411080fb015600a40218f7b1f06075c6e380c1019604fc6928e1b016a048401181bb0cb21874314861b01720eac212806b0111131e2798548887303047e1423581f61a920b6c19d1b8d050e2a985e08243085c710406b823a387202ec06b1ae6010c7168df90426009402e823518be3f1413d8d350232131c6d080fb012a048466e801701de00cc32b86030c0a182416586d30c1e18fc7e983ab00ae049c039837b09820f4c1fd8e648243025407d8043042600940908e5d02861b4c3018033007605b41a08e648243025407d80430426009421c8e6502da00cc735860302421b4a21cc09501f604640218213004a3e5c369860300760d2c05e84391ccd131e13d80bf1a6904861098069077a05b473480330242180c2828f6f0bf108d60358df904f6030469a4143877639aa04dc2f3062101ae0a1806b030635c411a8d9f01f60b541df8c530136335c1cbc01701de195a04dc20d0306026c07d82d504f634ac26383971c8d131e33f83e5818639221cbc09b014e3dcc02f81d7072e08cc71b8669003622fa1ebc60105250efe13d80c11a5508d60358091028504ae1e58db482430f2c1df409184f602fc695406b8286050403581dd0122011409081830caa0b542ae412182860504106806b03ba06ec32d863f012208d407d80ef05aa0492035c14300d6060c6588141008a0174320809b05aa19540eb83d700d203f468480c1182a3dcc0538d8102560484031837b0186360c1a5803b0d520f92095c0c31b06131c1a5812b1dae00ea1ebc09b03060b540a080450caa075c3858c151ee601cc03880a71b020f5c019803b00360d046bb8ec51af919060a1806b0abb357c05f827b1a110efe220833480d7050c11a806b0306026c02282d517422e7c07d820d004a3e746a88bed0c82030c67b83bf0036339c2ae803b0c06182c7b78c830da515761a18ec519dd0efe04d80fb0cfe0504022865503b6083401280330c061814304860b1ede3ddc369863f0cd617e40df8129046e0354261855d0be63d1418e83be9aa303047ce46418306026c16a820d004a3d9c092863d0c821944641c66b0bf208dc2ae8cfc80d708d40a1805d1aa2320c0c280fb01360504022820d04f60b5432a81d71ee601cc0388075014e3a0c7ec83d700d600cc01d801b0682352c0618e851d563a541768e569a97350c7628d4a9d070b546a78e8301863a8a741c18501363aa4019803b00360d0c7418ec51d253aa604d8045041a))) (q (q (ReplayFast.packedGroup 6 0x1740028007006e2fb40478f8f184900de06380c1006d001e003808b04f6300c05f8c25013a00ec64040078182022c0038f85013a3ed401dcfdd0bc207f41cd40379f3a023c7c240318dde1b0c23b4007821e0b6409d8f7b00be126c30c40058006001c21c80b88003000c02e822900022f2c5e48d710076061c035806919ae005c01986050c1e09ec02a8d2b000a055c05f8d9f01f60e5c1688ed0800b000402e8003007600146b8818700d2335c00b803304f634ac03586050c1e01540eb8031017e367c07d8397059600dc0598e47098a0f9201bc6030d1a088401b825f04b2004403d85630352148c2b983311c96391c71f821b076214242af403781f6010c012860704f634ac07083ab006e086c725406b9ae201a466b80ef0122367a034c187014a3e0c7b98dd103ae04f400c8f950c0a19140ae4067827a057201dc00100060efc6294005800238cc13b80028003000c02e800100d6001401d8cb1030e005c5d78bad056a084c0a080330c063ddc0df81bb0556099c7bf403b830e001401d806701f20294024822104263dbc7e985f905b209ec6af8d0901fe03846c283cb1b1214246be403b814a0124110803b00cf180c7ca8f831ac500ee1098045004a1b4c1d5827b01c23422002c18700ce041407d82130282011401280050076040c65b8db7002e00cc3018f6f1eee17e40df850501b617bc1728dbb0a1204ac6d6403b800a019c07c822104260b6413e400580ce040408280f90442084c02480d5000a0b647e98603006600ec00d80df005607e42ae812100d107e67c18de88243029402482210682352c0708f831bd20f2c6f240699f06379a002c0a50092041407d80690442084c0818db7005603842ae83cb1b7636cc6d68509068200142fc40d5814a012408280fb01f208841098f950c063f4c16c81031b6e038425d80bc80cf061c033822104260b340fc80710166085406a8017196e33d47ec80c319ed03560a08213024206fc02280250066180c3048f6f0da63f4c31f85f905963de41cb812519ea03547c485ee842b084c7ce8f85002e0e5c7ed803283f3050410981210376075c1108045004a07e43018f6f0da617e4282821502323f4c16582350036005c6738cb7018633dc33f8cf51dce33bc1dd8cfc846b08840a08213024206ec0eb81f90c0606fc10a8119004a011436983ab01c202f47e982cb0c1218fc11a839703c23bac6d9831904ba1dc42b88546863336440cf8db8846b084c7b785f9004a01143698141196e049409480d5018617bc67b831d098633bc2208cf8842b075c7ce8f85046a0e5c10a82cb04b2067c13d8d5483f300cc0fc801b002e339c67d819f061f05a40098310859b019c110821305b2043c13ecfd30c0600cc00b8fd4846b084c022801903c2328c65b80b5063d07e67ca8033002e3302033c21300ce180c0a08f770376075c0528f7281c300ac08c808880cf3e5405282211f0601241098141008a009410a802b0232019a06fcf83042901ae03580df000503762e084ad0bd101ae000800300ba037405280af016601ac0708ce51b4a39cc077818704f6131469e80c31ce9049e00b8347070600d47c5805681c301ac1098141051e06fc0c3812081bb000400181870002000c02e80e101ba02fc03540dd80ba000c00080e104260504022802501ba04840df828f19ca005c01986030c0a1824369860f0c7e0eac05f8da501de015c093837b09820f4c73983ff0ae639da090c213008a009432c861d0c0e194430d8033007617e41d5801b002e0c642828ce71dca33ba06ec05d00060004090821301ba3dca0f1c54f0a9104861098141008a009414781bf0cb218747c186070ca2186c7ca8033007617e41d5801b063214146f08ee51bc90386109814104f634f414781bf0cb2181c7ca80331a3e005c7c18ca281bb075c0fc8bc71bb90006001805d0002037460a827b0182342206ec22101ba01c405580a5015e02cc5f68c25190203bc07d81e30596048407041e381f6084c0228025024a18e436981218762321a06ec22104260504022802501ba08d461280fb024205ec0bf8c35190a3e0c5f680ef03c60494165825904c2075c2b981bb190e320430e83b10c35078e022863b0c7218740f186d28243037411a8c2501f6084c13d8c03023200ac110827d17da03bc2108121186a1cc40cf8c8484fb03ec1098141008a009402480678112019c7b9423581ba3e3a0f1c1bb03ae09742b98c870762320206ec0dd0182031c10981e30842067410ac27b1a3d078e0778f8481bb031c06080dc837b15342a340dd81ba3e72090c213008a009404483ab01c20b2c7b240dd820608841098141008a00947b9805f01ba075c0fe811d0376187430d827b1aa60ebc3948fb4820703ec0808d1681c3084c0a08045004a18847c88fd081bb00a402280491ef60224033c1d707563da2000c00304260504022802500ba019c05580a5015e02cc60a8c67184a2fb40358c81051e03bc316862f037e037409380010c3a183430d83d300ad019e001806701bf09dc6ba40c58ce61922033c00304260504022802500ba019c062806b0206037c5cc8b9b18ce309414787150c2a18b40df80b703c6049c32d861d1ee2186c38f84a301c1037e109842101be06746ee410381de30946d2827f1f99031606380c481bf09fc06082cd1a2d) (ReplayFast.packedGroup 6 0xaac2d285d90092012c3fe8805107a014c64c85dd04f230923fec5b10b4a01e40278049009a003c025854909d613cc0bc80010ffa014c31186531a6a1b6423a88111076352e18584fc8ffb1fe432984090ff934d664c827b1951314e2ef82670b620aac2d285d9009e01343a5881518a6126441c840901b234d44278d3d8a9213ac3294d3584ce0aac6724d2f8a4605e2629c8150e96099c15585a50bb21c2c024804d0ffe014c629884f036e327c693c27907ad314e2ef804f009a1524424859f061609c40ab8f089003013c0268549109213ac18587018e021ce635a841684fb09f42608789055616942ec82671e8a1c44328845b101e1f04400873918a5349616e8053045207aa13ec7890b6209f262fc2ab0bb2180462f427d88c20aac2d285d904f9347e279854a8f9315343e44c5f84ce0aac0db83d7053209e464f8d2f01de032468847898f061ccc62f878d0bb20ab42308d1f0efe1e242d2878f0e121ad420b83090ef9347e2d287090d6a107468bc30b0f1d342624f849498bf1ccc15682670b4a176409b82df056a342424b8c5e9a130ab42ec8cdf18bd33f624b8cde8f13013c0258405081204843c44cfb86220e9a67cc049009a09346564cef8e7a03643fe4ce5836e2eaa66fc04f009612a4248483d907a1d3a66ec35508ed333e204841899833c9420c4cb789de06dc1aa853c975b005c01947318c1219cc143470b975a1cc43858077017a3cec65b8755055a099c660867d052a03643e0884499830ab42ec85dc996f16a44114bab8bb20134025829917561802656c555040919e63748678990f0ad42f34c838e0e319e36d84fc9793056430a4bad856a01dc04580bc8e6301dc05e87390e611dc627784fe8e730ad404547318ee21c2c03b80bd0e722eb42d885df0b4a01240268bc90e66081412282850e612f2613385d900f2013c026800f00960aac1eb85dd0e9e19f42a484f3052a13ac0bc865300021f0423a874687af176415583d6975b1c2c03b80bd0f820ab42d285d90e5a2f242d88bac8ed71e34122876a907b036441e4c5f978e1e223e0c04f00961f023e4c04f009a151a3e2c5d907ad1ef60b382068e731ce403b807905921dc438580bd009e012c3de87c50f83103425a84948f7b0ab4133804f0092012c06c8cad1aea0a5433b86b105061f2424d87c10f7a10241c0841a8f931f245d787c08ee3030c3b84c15856a17a25cfc137173d2f2e0ce82e29793099c5e54baf8812118420c477180ee02f45cc870b00f202fc3b882b505922e7c5d785a50bb20b8c60a826718a62f243a54c538b4a17642308bc90e81309633e8294982b16942ec826717961d0420484190d6a1c2414282ab0e6209143994bcb8b4a17645e4c2ad178f03647bf4baf8b4a17643a385b1055a2eb6400827c97431c442e44b9f895a138a5cdc40107491dc605f82df00ee02f45cc87c50e161ce42d285d9055a0a0c3e0840901ba1dc43ce47c585061f1239cc2830e712e66027804b081a124a45fc017006a3e2c38248019022118441c47718f8211843e447278bfe1062385c077017a170403b80bd0e1602fc393872d0f511c9e79d87b70e4e16c43b8479d8776188a3b8c7b10bca127c78e87a08e53128c20b47279e761edc14283af0eb51c6e2d285c90e221c5636b8f450b1a13fa385c077017a1c2c79d87b68e170a0c3ce46d383223ef20b9c21f028a06440b946a992ca255418389468853161c2c8842887af06dc1eb46a582a605542d1468d816a18b2341cd690702359a033c18100cd19fe0578111011119ae10e81f10cc3051c0e6465b8cb631940c38dfe8cb7060c0c78c4c8c7700ac31d465789de140232ac6330112012c15346518b621722323c6470faa0c24400464786160c143f446418a96153c1b8463b805e111a1abc47306ad18e61a583471a8d18d611082c88c67013411280888c5f303429b8c028c5b008c7ba462b8aca08da089c1130179189e219862587960cd217ac3c705e9188608a829f04c70894164425b84c601cc12d461f91460ac44f9461d88a63d0a30dc6db0c29186613c8d268c2b13b427f4613880e114c20c46118d561b52306c40d091d180e31a86cc852f177433e82968bf315342f042f585ea0cc22f7c4fd0db21bb22dec15704e1157e1f084c58e0e17f42b544a38d6a1c22238c5bd0ba1110613482a68873199436b84fd0b22105a212c2530aed108638386e90a790ffe0e382a687cb1ac433b43d389320d9c24643d186c612321dfc6cd09910eee3588418875f094c171439f8c6e17721cdc59909190c7e24b85e0863b08f47d64319849a0b8a17bc7250c650b360e3854484fb3d442e4423584d20a8210ac24d0af1083e0a381ce83fb011c02281be81eb048c07a41f9878a0fdc04441bf89de14f20ddc5510bc104ae204847c82431264249410386ea0de417783a881f302c432340e18132023404b8cde81bf04440588f9e81b713cc2a140d581aa39841a48e5481ab0cf41a18e5a8173103424640918226039a045c5c10bcd01ae110814304b901a608580e680b3024c00f838300b1017612e808707f900ee27d8660806f0be417b85a2800b0e542f0400389360e7a000c001000a023404a8003006e3f5465b40378002001404c80950116000c02e8037007636ca01bc0bf00be083c7da400785e60c32002c0010006)) (q (ReplayFast.packedGroup 6 0x1d6e08786328eab117c39ec30908711c76159871c8e6b0d9c1d3471d80a61c1c34f83888bdf13bc2f785388deb1c7437a462d855e056411581ee898f013c02684c688571b6427f43378092013412280d382ce080201fc0d30ef200fc3db85a50b621e9419b85c90e22199439a82b3084b3d142c78418866f118c3d043138b4209c20d9c0c705c500fe069877900f601b40278049007e0044026800f00960cdc23883130b72173c21287ad0856149c3e487ab02d21d6c3d08331007a1ebc0ac816b1b8e371465d8dbf1ac230ac1d9831b0366040405a808d0c5910ae21287ad0ef210ac3d887a900f601b4024804d0f4210041f0827b1be233440ee81e11bf6067c6e4442b8f561ec43bc807900da003c3ad825d02d208b40ac816b1b8110963d4877900f601e4036800f0a4a14843ad87a10f62097420087ab02d208b40ac83e11bad0c4e77d80d306263cec3d3431381a611c43d485b708a21e9420386130d5a1ae43be842a81a70c4c238831301a61e643aa842509361cf466f88448e7b1e64155875504ce03643858ce510d51c2e24d82ce884b1c2c03c804f00920134007804b1016014c21281b710d633f442280d91a6a347c0bc4425809201340258cab01b233f4422431381a60c4c3cc82ab04ce176438588230b521e1c3c784250e7a21ac437885700f601b4200804d0f120f843fb47778b6a13c4329473d809e01342a7854909d613cc32985b510cd109606983130f0e1c2c2a98079001e1cf421281710eed1e462df85e68f1b16ac64347778eee1fdc41187990022003c430831102d20c243c644258aa610923c7c04f00961014204812110891cf63cc8079009e0134007854710d606dc39e8d2f02e11cf63fb882300f60044026873d0a46219c198886106220c2471e8e350a1237b239ec7770fee208c3cc8011009a003c43083110e791e1e06983130f321c2c3c3478d82b21dfa3c4c267036e0f5c13c8d2c8f0f202c411885700f601e403680490022013400787f7061a0fec1ec83050f0e38e4674817103ba078472c81911bc51e1e1ec83050f07383413d8d448eff346c13d8dc28e8b0564281473388a23bea189c3130e663cec3a247338efa0c4c19b870b0efe3cec03d80770096209c25f87328eff0cdc385804900223cec2dc8787101e173c3ef87570ff6014c182830d0efd1d5e24c87568eff328413d8ccc8efb16e43a7c49f0bc91d2e27685a70ca51d063a08ca506fa32823a0c37f070235121cbc0fb072d0cde03c800f02f20cdc79943138b720c4a399c0d91a1609ec6b643138626107c03d8077097e179219bc079001e05c4292817886271764027804b0b72173c2e88451066e1244249849f080a1d5c3a0878d0e661e0c3bf8313055a16a41ee8f4a8e83173c2e8875700f601b4024801107f60c343a58741102a1fe43ed805307b233a418388188e970aac2ec874f0e951d5e03d806d009e0124008831107420e9c2b684008e9716a422885b704ce17643f3874b0eae213479f86bb0e0613b4424475780f601b4027804900221484200831107411d2e3f385a9055617643ff83050e510cde2dc85d108a216dc13385d90092004402685df09320c343c487e70f1a1d2c40a87ff060a014c2d48407100233540db884e8627107c03d80790022003c3c1877f0f2a149c290878f062605c43ab8791066e1df4185816b063638223c4c4990b72174422885d90f121ccc3c1877f055a16a420387090d6a345c20b47898bbe16e42e884510bb21c2c0278049009a0aac3e087890b3a15243a78741103a014c0db8b9d18bd1f0624c82ab0bb21d3c3fc47898096013c24a849f055617442ec874f0f12169c40c478988a21c2436884c907b21f6a3a7c5a90e9b1c243a3c6b50c251cf60b4830902b2373a238c5b908cf11b42e8427d88ce11c20d8c2531ead034e3c4827d0e16201439e80d3036220540db826705561d3c5d541b1836e099c15585a5009201341eb8bab036209e464f80ef026e34420d8c2ab04ce06dc5d580d90b4a012402688390f8220ac22b8c5e81a71e2413e870b100a1cf4069884f03620b3c3ff41b18bb2205415585a5109e212438486a106f6014c185874d0712153442983db0fcd034e3c4827d0e16201439e82ab0b4a1764024804b01a620743a387f900a6177433e81b10e9f036466f881081a71e2415585d901a616c42d28f450e22172423187f081a71e2413e870b100a1cf42d882ab0b4a17643a3874d0a9a3d1438880d30b92118c3eb40d38b4a0aac2ec85dd0cfa00443a383130e16012402580530362036466f80d287bf04dc16f41b184ce326413c829481a7014c15585a50bb23d1438887090d42013c026870b009200fc025884110760c2c3288cd519420e246738caf08ae06c405a83ad07be034c316474d809e013402585490b3a124c3fe4747809e0124008874c8e7b013c02480110e961d0441e873d0e8e1d3c3a6c54f19f51d1e13385b1055616942ec8cdf0e8e102432984ef0e9920f615585a50bb2188c36c87090d6a1d3418584fd0b22106a402c2670e161e2413e85a5009e01346298497093620140db883d0e8e1cf41aa8d271a5520f613385a5036e0aac2ec83d70bba2eac15a86631a4a33ba402c78904fa1c2c629849b092e177c13385b1055616942ec87fd009e01343a087470e9e102469e47fd84ce) (ReplayFast.packedGroup 6 0x118c5754d9188c2118c5764d899d7a3cbc3094d85816210026c1c4ed190535f61f088649aef13c42104d75819a0b8a6b9c0b304c135c609184cc9adb116c2328abc9acf16e42f24d63881204ac79784169abf0a144b24d5d861210e43884d5982463d226aacf2d0b91354e142893e9aa3118420e4d3d817a033a69acfaf05b934be7d182d69a5b0c2478d4d2b865e147a693c4510ba1349622a8b009a37117c2298ad4884317542104d1782462192215c42b0dd9344622f846115ed342e22f8461160118ae2d3862a81e7048c0794cfb88b22caa677c45f08a62952674c24d05b9180e09184cf0c0603ca673c14d044607525d5c5b90bd12e7e0918aa8908b117c230845315b118ae2ea84ef084110b62d7842c813f027c315483d879e20f2390c2ad0e4121062a88baa828300940a047b190822112082c1050f611cd624c873480cf0064033432588d22e7a093c093024d0446013832481f3044407c4705811a1c12672c2231d7d337e7208e39067a315266ac59108f933061ee84c883d73b3c0f545258a4a3cca657c59f0a3519063208544994b09a415146c183221b02650c0a700c1327e25a860c885b101c216461f8c3e0aa415688b299330aa415688b4885b10b422b8cc090c30c2c32b442d88ae101c216483d8682218237ec7f319161bf464747f3907a1fca4a2c30b06122512050c0a100bd321e0a3816898e7045c07345f781260ec42fb4c6589ee005262fc4610e35314e2e08444984b02540194c238a9e13e41b28542984305140bc4bab838e080a5cecb9d1026116c4064b9d88c2115c414486f80de3dca428c02b10a20cf41a08d4490d7102420b48678d9a133a432cf47099d218e26c85e090c33a041a38e9a874b12641d245f38436084c7224141808a05042f9482d801a20b2429cc21184e0ce46114851805600a45ff85f1867230121f4c5f107d121360db8ec08bff17fc2e448498b42166c22748459d020d2474e4841867a0d0c746483d86860d04757483190da08bc3e9482d89360c32333c6450ccd205e63e833b18e9201e2aa85e0900332041c08bee8ffb369c1a08da88fe73a6c1a58e9c8e1f17d438747c78b3a165c225417d82fa313228ec56f0a65146628e85970a311dce07e8d5c8edf0d9c2a147478b7e2002346c1010d19186e03e80e886431d1c4018efb08a20c8430d85250a4e11ac3b783e1102620a442387f310951dbe0068311005e00b4015881f10ba219441883090636350413d8e088c371d1c401861b1df60c84017802d001a1dbc14087c70f7e0f8423587d10f8614843e783110f960c6c0b587f88edf1d1c4018efb08a20c843b4876308d61dcc3b687650ede1fce18487fc8e8f3bec40185cb0c360c843dc87e508d61f643ee87470dba1bfc3f982810ebd1fce3f283cf001a149429387f306220f7442087d48c37186c401c5b90b9d186e1908efb108a2124006831108a2020403e802f005211ac30d85210ee61fcc40f885d10620f641848407100e106435986db0e8a1e4c2ab85e1093212fc63983411cfd186e77d846b108a2124228861b0fd22164416883d102d186e77d80c908d6211422888030fb21fcc3ee87ed0a4e0c6420384190ebe1dec35981590c35200e77d80c908d60c844228849001a0c4401780290016200c40d880d103e0c6c29383190ec605a43c081591bbe0d1c619480386420f6477d84510612107435986ad0db61ae4401882f89da13f2401c82f10063bec22884071e7e0c2419083cf010201f401484fd0f1e10a443183411e3e12fc63948499df611443f28813108e214423583090a4220a442587fd880e1ff479f484586423bec2e58451005e00b442287e51026211c23583091052101c20b86b30d5a1b6c35c84fd1e7e13ac28f884a908b003418885cb079e00bc01683e107ba1f643f487d508d616a43ee86130d661ac436d85fd1082211427f84eb0a3d21160ab8f0d0e761e7c2ec82ad0c4521063f48563010201f401680290fda14b430a8157034a08a42b4855b0fde179478f84be907b101c79f8f250c2520ee1a08347107238223b9c5250a421dca41cc00d06211dce3af83e10ee5209e203841690333bfc067432186423bea408c08100de0fec79e880b810201bc20088058aa60fea0bec17d18c92006017802d0a391ffe18d8c008ffb3c9420b47fb849a05a2190c5b908d617942dc85cf010201f425f806f064210041fd856d8ada3cf23fcc3091c111fde01687f7031e06346e047f7805a00a461f818918550c86040807d064212fa35ec755077d191e2d986bd1e7d0c8679b85b90b9e00bc0168029001a1fdc7138e151892191c190802d0052312403e875f0502063c0c687b91bf6372415f82d91b36039c7c1873b1ad603bc6684647805a00a4624802f1c2a003429285270622383419e87ed0fb21fcc323855b1e3e1fba3fbc02f005600a4006827b180a35346ac81870a120c446a2833d0ebe14943f64321867a0c4470642e785ce0cec19047df9e160cc23ebc4f30a291f060a881708f6311cc07147af881e1eb617e85a28f5701bc03687a985de00523d3c13907e613922c5c4f30b16162406d8545069e06bc23b8f3105251e9638386e90a7119ee33d86c708f11b1637486c48f33175c13380d91e511e562df85e48f1f0c243c4c4ef09f91e1e206848d05ea113a3bcc30709f9)))) (q (q (q (ReplayFast.packedGroup 6 0x107c5ce882108a62152079c2b101e5027e108809e9c5f15342a247778a4638ba1afc49906bd1cd62a78734874717543bb43a18746177c1d05029868e006c01a50278b4e3d12812c5d90b520aa425147158b4e1c5211dc24b04760222807c497201d408e80882e0a043059c138501f9e421e4280ec0c909c1406e09c9010a0330abc11782d6a02f17641568f44a02b059c78650138bce404616182c10111403e25484e4a01b048c265500b9b3e2b1c2328b38a0131514672851ea00b401412e4feb8f62323a717c2410af50fee1e083fa9bb301bc04083fa9ba7081c104823d03a907a60db81e899c33fac22b846314a91ea602787a899b304741514cc5998a38bc67081e11bb1331666281d903ce3362662ccc503ba374a803c5191fd2394a788cfe91e2109660438258a00b08742a25003843a07327a8c0711ea13e360418f8c84b301d412c4fd596a63f545b24ff99ff2282c2318a269ff311847fc5001849a08227ffc3ed0af13ff617d83709f8f0f2c198468d884e1a3272fc28112f939666308e59067a397a733cfc71cce2cd27fdc2ed1fed3fe62328a049fef09ac00a4ff59396278c22f89d69fe70f141fd4ff198ba109c5fd4fef9816109c63e4e639a6e109c7314b4f9c9e39e41478d8c882f105c4358407169d3fb66b68a6314fa117c54b4d6d9ada118c2308a58884b16a421242bb87b20c1422f8e8882db0aec0b64de79bce2b1c22e8b2a9fd7294c22e8a6e964f2c9c231845715992c9e593845d157d3fa62e185169a8b083c11a4bff9a8a2ffc1a08d409fcf13bc3bc4fe58b3617427f1c2ed06653f6e1f783f70ca93f6627785389fab0d545884b518812101c5a84fd38b5e3d4a7e8cfad04e13f3e204840714fd3f361858fcc9ef312b43ca4f2f9e5e1c7a0f7cf7903dd3f361848aba9f930c2c7e44fcb8c2a2a8a7e4c309155d3ece2db8fb29f8f10242058b2e83b7156c0ed4fc5858a179a1f9c3f307d602227e1c6c51d913af62ea8ebc9f83170c2d18c6589ea31927dac6ad08313ec600981689f5b058c00a4fa3850624ca7cec49f069e11da71ece3d0da93dee0648f7a9f37193c30a4f978b623552790c7950aee15742ba4dd78d7e3c820efc4bb0bc9076e2d381db1e8a1c7c6eb86f70dc215a40ec8f7e83b7076c37b86d70dd61dc40ef8f7e9c33169c2ea8e189f2b101c73a4ed38b923b4c3b84f91869e06fa55cc30b06122ae27c7c4510d6a21aa7c4c30b1f113e1e7c386d490c30c2c203873910c13e261848ab0908b0c2c22988448d7b117c35e48658db21b3a32bc4531bc110ae7b4865683cb0f7443241db89de15a40ed81e508563dfa799c22f05ae3ccc7b486f09f0b169c6414f7f89de14ea7bdc0bf08953de633186de8d7b0f8435e4f7789e216d42ad850d82d614321afc4b706be12427bac3c9097d3dc600984129edf0b1479b4e199c32188a7b4c1571e193d9e22f8e6a9ecb169c6eb4f61861621ac7acc5830a0539d61858e749ea302141fd4f47828e3c327a1c6ff09913cce15a81af04693cc62078dd082570d3c0954ed99db23c82797c6bf08f11bfe36886fe9e5b0f741ec8ac89e53127c15a8baa9e4f0d543be847a9e4b08bc2b44659845e08b449c442589921b34332842483730c1478d4009827e002432c81b89e43102423c4f1d88123b22787c5890e511c3e2d285ad09e21c3c76f4d6d94e611945294b9b845e1312594c049009e01b403d8b9a908b101c3944459965221146b6845896532ca478e8f0e96532ca459e845d15813c7622b8463159d3c4619785189e1f2bbc22a8b5a88b32cbc22c8aca9e1300a401681aa877f3be425083be9dff0dd4775c3c91acd3b9e278855b0a753b96025804d05493b5e15f82de9da3175c2ea8b6e874f0e9c05384009d9f021c25f4ebf857e17a275ec71f0d7e3b2275bc35516413aae22884c89c8b175c7224ea981920b7a751c45b08ca2b5274ac241034913de27b85a29d270a9c1518225039d3a161ec84c89d073b4c2e44e7f88a23d4a07ac05301e908562aa82149cef08a42bc4e758e721e22739c4071cd70c243c787398e721b72734c4091ccf101c5a94e6581d20a9a730c5b51e4d358e09d846f1a791b2e1858d628d2b1b2c34a4e5d88a21ca272bc5150a3e148c0b84e4b86160c2455b4e4986161ca2723c45f0612105a71fc3c11c7d391620487289c830c2c21c4e3f87e20dd271ec4070be937e66fc86dc9c7316642f446e78e2e1b9c2854e3784a60b72245c48b0b451ca62d487289c6b094c2bc4e339e460b8a12ac25504820222716c5271005389e2cd85ce8f5b0bec3d64e218b9e14845784e1d8a4e173a70dc30b190713bc2ea8c829c331b644304e1380a61c2435083869c0b13bc3bc8a5280a318dc345812305620a9c15080d1056a03d416b8051045208126fcc6b5083937c61e784e09bdf06b405082089bd30f042bc4de788ae118c56a44a3894610726f2c4070f39378e5bb845316bd378618588269bbf048c59b4ddd8816194a6ebc5d509de19323d2c5d509de1e926e8c5c10b45373e2dd851e9b77170c28f4db9878213826dbc28315ed36d62508f488807132c20185c89b5b3cc414c43bf8d5e0efa6d3c40f002904ae068812a9b4b0c742bc4cd58836160e35a86dc8b0333542c085830a7a1b1423e4cd58e3e108435f8cd49b4316fc28f4d9f88c2) (ReplayFast.packedGroup 6 0xdf47a54357876a0d5a09dc10f027601cc1644db3836e3b9a373c6230b1a13f233cc45d06361b9c76f453b8a7619e41494d81855a41f267acdb31b0203bc67a4dcb8146017a33ac2b71d8219d416b4c399b96061c0bf8c388edf153c3b741d38026308c0e950bd86ce06f280fc521203d42ee2308f52a17313ec71850b787323f7a0f7c1ef09fd42d61ee8566a16741442f050b18aa63b2a857c5d108a21072856c2410aed15f62aa824d0af941c62c485850f39336e27a832b0a29331e2a8907083bb07746718cc703b2336a7bac1171ee931ee638834718f542ae2798528a15302cc77b4e138566384a76cc55b0acd04ae2cb859b038e3b6409582a6a14f115c6f04ed98aa2071c2a44e3186ce078a6edc0a71ee5042e08580e89bab175c0f3c5a91db107760ee8e3103c2376a0eec1e703ba3752852c54f01b5428e22d846114dd428624180e8a1370ff484f8efc8c97087484d40678c0a1914033460b8c96182a84fc3fd09361002346c3b90d1942761e2837989aa12fa1b9c37906e6126424746c98bca165c2a143238a120c8a352c14703e2073a349c6a503a91296042807108010ece04b83b285cf108c17384a50d921a4a84dc1f104b9426608c80bca12f0eb41748358a12302ac8485095805202ac044509385e60052848c197007931c68488c7106823a22848c339067a322251dc5d51475423e2aa824920e14236548846114e910c621b84310b4530860bb8c210359422e4d489ad08c226da51dc5d70bb228ea45fc4af0bc91a9e04688be87cf0df41f385370d4e1a641ac508986f60c521f3c37d07cd03960728ca49a2f0ac468b4dcb9b9606346265087854e0454150412f825e139a842c0a707323fca841c2b10552227a840c2af0562222a829c341067231d2415c54d0ba61f248298d670aea127c26a83208e43048c390481584a606b23e2c2a904ce0adc3e2480f901e115c230882a901f203c22d8814a0ff101c22b84188f7b012402687bc9a5f0aa4697507d873e1c82812c30b204941ee2a884c68f4b169c3d2433782220cdc01f5079809e013468f4caf8b36167c28a4cad8e4a3b02627c049009a32b203bc07900ee00fc1644c3d8b3632ba5fcc0cb0ba518be3178bf88d2330f429b8c4e88833b948344111809a012c220410582221a4408250778b7e1f5a27bc5bf09ed41d620881209d073a0c3c44841838e2104103c20720e7029402f507182ce080a837c4b51f5141b68308f0ca0d7147c7298542894f129c2724f8b9f161c12834ccf9007d419e09b846ea0cb147c297438f871e029c1e083fc8c9f193c27e5029823a18ca04cc09920512e765ce88329fd314cc7f450638aa24172830c1c7039605a2286c5b50a19414e2a6857520a615da82fc2bf1e6d41762798544a0b7091c1045059823a12fa374c2290dd1415e0a8851e829f089c7ad8171029e09c282ac2bf05b931ce132827082430484639848c83d30aac0f44cd988722e820a8c1510549199e39183ae846709ac138420b8792036a0c5c11719b106062df851682fb06040be8c388303062c0c281811bb5062e6e5818b1bfd009e0108023004e30020aec10101f62fd209fc097041604fc00c81d9031608cc333815ca0a7359c2ae8f36a0a3125c074504f8bbe08127c3c40909de0c2c27e83551f0d41363c784631d0533762058cdc8917122c153504b89e638ba001c3f100050a961138170851f06bc068828f054a28ba824c3c30669411e80885e88b0317542c040b189c202c427150458b523d121d9c0190765410e00b801d1871410635281cca07f045414f80e6a07b1a9477843b3831600ca175c2eb07660c8a81dc017006940e6038808507f940de1338294995701140218caa8ed302ac171405781de007402b422384f61da20a6c14d044605c2818c555040540b61b38120a057125c254848e9b73129c6dc848c9a6b05b469a82348997128426543e7875a0f9a713ce2704e13e7e2d3871b0b0e16143264ef987920dc2701c5a10b3611226ddcde90a8521561b7848c90a31a040d346e989de1b6c374903109fd10fe21f843b0d49212e0a8817485cf0ee417340ad815a00a408e8f9e83a307440e681550a85211e05684d51fe520de053838f00bd17fe2d785ff0c2520a61568f528d2f199434b481389e60b323fcc5b90fa51f9606c8ef88f17047c76b476984f2380a3a4c33d1d15107e3fc88551b76212c2d6841f105200bc01590370e921684225845110a21f9440987110cca40d441b886b0612211a3a4d0370ff221548158769083e20a46dd884b0b5a1694017802b204209c4423878b02ae1d2430a82b30db61c6c38384510bae40b42255037883e170441450358b8200bc015840d096a113a6ddc7e5206a211c20f88290ff22154017802d10260c246dd84eb09fa1b6c2d887170b9140d63fc885508c6204a6a0c5b11da521463fc85c910a9107e3fc88550b5e107c4098b9d20651fe6190849f10a21fe4414846b0c751fe66a08321084e204c3f2802f005a003442383110ff1350613d8851900640ac3b4808100de00bc0158029001a149c42887e508023534600834706223502428d02b0ed2149c040806f08021f94006831110a140ce20387278e4e1722818cf7f02ae06bc101502f8aaa09342bb502d881a20da815d02b050a2152815c77d06410b362a882cc8423)) (q (ReplayFast.packedGroup 6 0xa40d2825f204216842cd87cb0f7200bc01587370f7e114422a844b0f851cde786879b0bb21ee439b87bf055a2c323e7c27300fe01bc01680290eba098432d4275805a00ac13c82771a5109ce3fc87b904ea1f3c5d2807d00fe0b2413985e6974b3c340ab87bf0f96118c18484ed1bf2140213ac7f9005e00b4142875d0a461462139c7f9010200b4006859704e61f3c142875d0a463c42139c2730b821f0a139c7b906361fe422e85ab005e00b401582731786348c13a911684e71fe43dc831b08ba00bc015827b04e62e9488bc7cb0f7e13b418484070e011fe63dc87d3001a1fe42e885cf0a42149c3e587cf0eba1efc1888309005e00b40b58e09063611ac3e1511589e63682889c5a71b0542ae2df90ab0f2a0f5428f48298b5e20a27dbc4a11f6d44462db8ad8a21f0aac156889aa21709448854749907a322c3a48e9a9be737cc0c38c56a21b0b642f3510b82660b8a880c5330a35414e15582ad11153ff6142894e9feb089483a483d907a414c63e4a1f943e280c1ee8a12943f0f641f08a1e8acf0a1448d45398ab614e42b34ea5a022022a1dec11d0f290ede33181e8820f041c7fa43b187620ef41db8ea4832705140c991009fdf067405482e29d3b3a3474e83391d5d3ede2058f2e99633384545845514f9011e2138e84808301040238cb0890f121c1e48ffc9d8f1aac2874eab845608c44f64cd78b4e16a45a14045808a01040238cd68d1b010c3464e859d0a2a2c14289349d0b0a0c14089769ae7102c53844c3855a130a6a7c5a31947104400a494585620ab47db891891f323e4480c98905022a7a47cc285050624ea47ac8f505020a1446048f5910a0a0c43a47418e82251465183831a9d23ae22b846112dd23865548281132522ee4c98917045e250a44ac18d184921fe6b9808721e51d163be88f51df6238423588eb119e200c22886cd1d563a141e783e111b224042a9852711f221fc1848d2d0d661b6c3a28579112a093414088ba9a1f175c6c14d0788ae437a607c3f70af12fce7638b8316ce114c5a647738d0206920aecfef192503ee0ae80fb0202343a0aec7731a0d03f60ae8c0f01fa2fca884c4d507f12f160e38bc4a20f31bc2724b1992ba014c441429d822a0a740734b09956a2c241848b188a730df429c51058b5a3a0a881c2bf054134667488e3b0a6e3a1a083c46308c2270207fc0ff020e3462011c023004a34a2880c03d00e605c287fc0290029274622e846313a143f62cc8597091e177c2a250fb95722c7287ccd5b21ef09ec714499985662662086c119021a0b7c7c650f581ce03ac03e849906c63fda879c0b30801406e16e839fa0360b8a079c39f01e507be157822b02b207ba86bc30b1bf2352a34bc59b0b3e145a1a6c4551e361a5c1a64df189da1de21c2c49f1be20e12864d0bf0a3d375606c8d0a9b03169c80b44c3881203642ec8dd50f3a130c6c050a18b8243242f447478a461d1a054c0a90079425e45b84611165421615b8d5181b2102433dc67b206d2eb60468bac9a170adc81b4c9f860a117c2514a1b942e118450d4449881a12d464f85c101221122100c19919ce08025cfcb83173e241a3c3cd0b170110d621a87868c1b0c146a84435886a024430650758b361684349495b8b3e166c67385168927256c249503b8bbe150a818c4f321ad0d8e1b1907480af023c02b4db9892e36e26ddc54d1b751d1e3a38790a0030df484b4f758aae3cf266dc5c319b53cce0fa8c869e43134c84240038aa6000a73ec4f3030139ee046903a9ccb09348184dd38aaa40023d3c49b0f4d077e2e081de9a57153406d4cab808232aa63dc2af1e651c062d4870098f315546e946038562180a07ac2af01e931c62dd8d2a83b717540ed47478e8e3c82637c4971cc912262448f7498d7045c850434398d631c41a1833f067631ba635cc7b18d60d241a28c7898d739ec1a58c6a98f731ec73e50f1844e05da413c4ed08ae209a877c79520fa1e42697c5d91a5d3366185846119b13b9e2d2846108121c2472286c71dce11da787cf0f217543b627686570b06352a875cf4507c21b343a784c8a1d316c47a950df8b5a3d4a413d0df104d439e86a8214a1cb16a43ce50e3a1be34b2797c0d91e5d2f1e1338bc6a1c30ac43114f078b4e13b47838778a1bf160c27e4e998566188a63dcc7b1d3143762548d6689c302c41fe84e09ebb433434082a0804301040108f5c9d7f12e475f8491091a045471c50db811212dc2f6c5ed1d7f177c36445ed8922123407385990b3a3afc2f686210a95436625b85e4a1af036c2a5855119c9435677485e1210a0822869c5a70b522b0a868c16704123f742f050cf834a433611381789fcb3f941384fc386aa3f0c29c50cb857e179a864c2b5206d105620a8652a18f17641338702a18b12d420683d2a1871be4372850ca05b38c42ce902c961b0c242514ab995722b241838b0c913b101c2d787268abf17542af48898b7e22fa443c89d11120aa4443489d855e0aac44e49ad85660ac44d64ffb85660ab44d14d43805e3fea251c5a90945256e07380eb022e12321bfcc6f06fe31b24a2c7411a851aa64a286a912b5430600b801d003e30c285fc037065d41f611386288d531aa44a28305129d25164a286a89e9716fc2f44d659b1e32cc0f08d94995332a46b281e11ac10f061e083709dcf) (ReplayFast.packedGroup 6 0x9c4786873f0b42166c3d182b30b62112c2ec8e7e805b0034005841f08c2136c2d885c90e22169422e802d0ebe1cec0cf8f0d202e1e7a016c00d083e11842d885c90e22199403f845d0c1a01bc1f0802d04a609143a88793056600a4813885c805b107c006800b08c2136c2d885c90e221994306845d0a3a1d84667802c80df0034005846109b616c42e487190da21c44332845d0992127c4188271199e067c28e806e805b3cf43b340298b0a163c393400d801a114422e807f09b61dd4122800b033e3c34016875310423fec2d4879d080e102441990351085003622e807f09b61dd412287970016067c017802b0fa21d4c15982711e1a16842cd88210f6a112c2ec82110d6e20ca005c00b10be003422880290fe900b603f85d917fa1ed2014c45d00fe136c3ba82450f2e1d4c15987b90f6a17645868820801b01fc26d800b0eea00a422e8253010200bc3e887f521e61bf2005c02f0052003400587d1083e1b3c1888feb0059002e228800b005b117426d807f005a00a43af873b048a06a43bd815705663e7c3f4400b871a11a422e84db09aa1d8c3978275001609c478688310eb2127c1568d51206a1d9a005c38d08ba11a426a800a80df1d9c79e87608017117403f808100de00bc014800d001605a4188824d21361d2226ac07f010200bc014800d04a643cc1888748871b114403f845d0452136c03e802f005200342378bfd01ce1db412983110ca21c4438b86650bfa0e343ec881f107a15aa1c6c451010201bc0178029199e1f2c3a4883d10c6136426a83fd071a15ac248883e8f9741fc3ee476d8ec61d9439787590c37101c2ffc2ad0bb2439222ec07f1eae107c2ff807f08ba0f3c040806f0c36217c41084010fea117c1d7873d023e219a30dcf09083e01fc1e7808100de10041d78523023e1b3c30d84ce8d9f119423087d88c371b3c34386cd0cca3b7c2e487ed10b2206c2c48e468bff01fc22e83cf09b61dd43fc841f0ebe202c6ec84651e7a0b8c3b18767023e102426786cd0cca391c3b6445d805e00a43e5861b0ff2107c23787fb08ba1f642ff87dc8c3730bc3e584db005a00a420f861b0ebe1f640d2846102ae20e43f485b10b92336476987110faa1fbc3328f1f175e1f8230dc02f0052186a3fdc83906851fe67ab807e8f9700bc01487f50c3720e41a1807f09bb032417144db850a1fd426d841f09ba177c30d87f90f960f842bc886c8ff30a1403f861b05c6047c26d841f0fea0f3c40888431042102422f84cf0d9a1994723885e8c3705ec3fc861b0ae61fea30dc2850fea00bc016882d0c36061c41d461b89b6107c14287f509ba20b41ec88091042117c3a984990c3601fc3fc824d10de00b40148849189630445f380ef0192307a424c02b005205fc4248b9d84f62fda424c07f0ff209340bd800b02d120b603f87f9049a05ec0168029001620b4624817f02d230da416c17b005a002c0c6818702d237223fcc4db083e0a143fa817b010201bc016840110da0f843fc81870a6638923fcc2850fea21b426d841f07c205ec0378081080200a42998c8a8f971fe401680291bf6061c63044dd82f600b401484dd0cb61f2c5d2853289bb05ec01680290016178428e88491871136e03f84dd09b604dc5ce44db850a1fd426e886d0ea6020403e806f005e00a424b9051105a126c84f8843104220241a185d70b520f6c18284db0ff213146d480f11af1137614287530fea01fc037802f0052310424b882d0936210c410880900be319c3cb831909b613741a14c67860a16a42eb80290566014c38e8e4506962fa2620c17b174a1fec3e5851d0bc12e760bd802d005214cc5ce8c38985f11a43e84bfd81923b5a5e1c407218d2e96005880702d12e7603f800b0bc20b8c424c1fb02d120662508818842308445ce4831805e00ac4244819855a3cba3fbc2ad1aa11f2e3e581870fed1fe60168029031e1fe2406c33d1b5d1fee03f802d0052002c32d87fb18711f4e18484ed21c51f4603f802b005204dc06747cf84d2440a3e1c49d0bc11d762ad8f248e1f175c31145038942330220cc5d50e1d09ce1548d0a844713b4633407f84e60a0c13983210832114403f807d0fea1ee416487b5056e088c281833d107200b4015875d1a711ee678681571042217c1848f5908391e6e15886b78b52379231dc76520fe1d8a22ec63b08c61174406463b8fba115c3ec4419805600a4067811f0f361064256863a883309cc14187b90f360c84139807f00de00343fa88330ea6208414082b1080e11543ba841920421adc3cb863701ee014c404885f062242c4184825f1062396a3dcc32104e601fc03e802d005609a416482830fea20cc41087b508aa0adc703827b1a7d1e6e01580291031088e017802d0056088a3aec27b1c010c8677d85b908da1d3c1904223844634ea281c02d005600a4620827b17f909ce3dc82730fa2020403f806f005e00b401580290a061d74130879b0f9e0a143e9846b08da1f0c20f840106420f847f887f9830631223e7c50300fe09cc03782610eba1ee4017802d001a061c0c78df7067a0c446fa479b8a061e6a3e5c0290fee05fc3dfc183185d1e6e3e782731de91cde5fa833d1a29140e01482730e6e1f2c3dc8157005e00ac3df88390612140c36e86b51e3610743e184510c76033c76a83428e6f09cc03f806f005a))) (q (q (ReplayFast.packedGroup 6 0x2bdc57882ab0b5a341c85d8ad101ba2b9a13ac2750b7206ec81e427586b6089415a81af21a601fc14b81bb039a054c27b827514122b7455f8adf055a0e0213ac225039a13ec0a9831521a601fc29490411ba216ac2f1832104ea28145618ac5157a099c15684ed1bb90e061859112852f01fc5578a0301b20ab414b435b844a0c542f0855120823bb42f188c9118a2334461830b064109d6204830b04e90c867478e8708e635ea13acad115ee038e22b872680ff038c03f8f36820312641b38e31207e1242071c2750baa038c58081012016379c2e0800c820317540718ac70baa00a458040e384ea17542ec85d707220c8425a84b908de116426784990906120418a8bb117b62f5405e82e9174e02d408080e30c621a74800835b17ba0e047908ba2899f0e4413a8321096a116426744d595963f3457b44cf8bf20e4423784cf0b7e01fc2f344cf8a522f7a22ec00b1946215400a44038b2e00321c8c27509520c8603f85ea8077002c01d409180163f4203fc00b00fe0b1c13a80910baa0c843dd8a5f0806298c142892f04d20e44138440381220c842ea8a5f04ea163477d906f08a229540408a5114b6294c6a585831bc10ea61858a52864309d41d485b921ba359c77d906f093e114403f85d50bb60a042018aeb04d209c40ab8af311a21c54190440380fe09a4088827108a2100c4a68949128e21dc8068f410c25100e00581631f5a13e46a743a9801601fc16382750baa09a4088827105060a0458089530723058c7d68ca309f20dbc2d185e30bd90db61b690da84eb02442eb8a5707222b8c201827515ca149c1d4441f8912150a201c5d70baa2b841c88ae31056107a1c8c4cf1006175c0488a57099e359c1c8807f08062b6c1408efb129609a413880c9033e11721c8c5d70baa2b8403f8229045e26fc2a881c7059a17845e2854709f20e4477c44cf8bae107a22ecbb70246232220fc27515c9100e2eb827508e22b921d4c28112950e9627c8ef884eb175c04882118506295a048c07f0baa175c0488211095212bc13a8ae0842301fc10890cb1dae166c0858f148423024403f84b7042209d600582bf1dca432c82a8ed70b3619fc0e491028423024425a849f00fe17542c28aeb04222c04751878b0805084682f807e82ef15342bb409180fe0afc2f5407f842217642eb8a0902ee282c2548091023e125c2f285990b0a138c2288a150b921c443328a0508d201fc50342118bb2175c504817721ba282a0bbc5d902ee28542b385d9042209d44f78f4d012105de00585d904ea27bc2ea8a110422175c504854d0f4216e470e901f1e6e359c86c891b141e0b04161816b02ee3c8c2bc8bc1015a063c5ca42118bb2175450882110a9e175c79e8a08871b41bc23742118bb20842048c00b0bb209d44f785d51422175c50487a1012228542dc90d9071a0e945d5904705860ea4505845d0266107a22ec49906ce109e0738490883f17641fc8a1f17790ea62ec809108e228521d2c38d0bae1764504827513de17545088091142a16e486c87a10952282c1d490f31e6e002c2ec901105b202945de8a1f06ce153c1d243a98bb2175c50484a914160e342ea8a110752153c108c21114090ea600585d70bb2282425a84a9071a284c13a89ef0baa28440488a150b7243643d08f37202204cc5db8bbf0aca2ef41fc836701b6175c2ec8a090baa28440488a150b7243645078335177214245d98681217243321c6c00b0bae1764504827513de17545088091142a16e486c87a11c3a153480f85e71236359c50782c1202205ac0bb82571766037c2bc40918016176413a89ef0baa28442eb8a090f420244837854d083e165c2df8e2f0ede150c507868106da394c1c685eb2022095c2bc8c0f0e462ee45df850917650e362eb85d9141241bc1c68a06812317642eb8a09075241bc503838d083e1664776848d091e2f84729809117b2109c5d4441f8bb2175c504906f140e0e342f243a9801617142ec827513de175c50487a1092e126450583f9143e3fe45ee8bbd08de04cc2e090d920250e362eb85d91412161424f84a91416116c201437f8952138a13ac5d9140a176413a85b906fd09d62ec8275141611c41bf42758bb209d422884610ba2285213ac5d904ea0dfe1418a1484eb17642eb8a090b9e227c13a89971eea280c6b38a0d093e3904190c6cd201909d62ec889f0bae282450683210422126413a43218a4e14846b3891b141e127c5e48865201909d62ec889f0246175450885d71412284c108836304ea0f3c1888f1e84eb133c37f8ec28423176450684c11406287c1fc831506162f4a040c499059d01fe2ec85d51422175c50483d31406429c506407d8aa60ea2037c5d71db500be27985510a9633946e7402d86fe2fa2015c33d1c19002e190800a801b12a42f2400b801a00b420f802b09b6002c3b2845b0b5e172438886650c75002e006800b08ba067c037802f005a00ac108402f8ca21c442d2873f1e1a00ba037c45d00fe0914016802b001a107c23086510e22199434384610b4a00a430987851d321d0a016c02b001a1694005845d00fa1f44228802d033e1944388866504e23c3407385a1205601bc667907f104901be39f802fa02e1e8a016c4db001a00ac3e884510eca22743b1402b985e0034005845d09b601fc0168763048a067c3c0802f0056) (ReplayFast.packedGroup 6 0x1ca46cf843b8e5a379a217c2ad0b7e23441c8c74f1f0d08ce56e8af308120c841198edc870328445068a09142a10241758e74821314a41c083910616042457f8b0315f6209c8828ad70e5a3642084c30b02122b7c570855b1d210426185810915f2320c15688ce82130c2c084882e87730aa4641439195ba2bcc57a8af10812156c2788fc301b223321c0ca11141a28245098a0f06aa0c2c2ad85ee81db17942f3811d01d909d60f38233893e1e52017c0eb005d08663968ad282131b7435a8409083500be08485990b3a168413a828b0432359c06d90310f22347c01785511de200dc21f83cb18e1086613a823304310c965e489b884670424145859d2076042413a828b046606ec77d8f371ace3bc42178f7084eb04242d0859d0b3209d4173828b2062147c3ca8037087642aa175ca051ff2115c3968a0685cf41dc73e844d206109d608485a121a601fc13a8a0315662ad413e82ea84eb042486982e704ea2b0c56282fd0b4201fc175c7070db616f430a42758212167413a85df0a860a2e2cc84870bc909d6084852905ce101418a90d307220c2c1758d7b04ea01fc1458afd0e52115c2308ad3064a2ba213ac07f04ea444c52e427580fe09d456f835381b2233a175c52921a60aac2f0855106a62714185828b851635ea173ca0d140a2854507830b0b5a209c66c8a070e5a282a10cca0315562abc20490d304fa2acc55a807f0e0e1b6c30a8157099e3f92084c109043211c424e429580fe360a084c2190bbe04242df84f320f2036c2d185e7089a32bc82b8da103320bac24e410980fe04245578abb14062aac5598ab5081216b413e82670e9509f615688c2821314a410c90d300fe09f455f8a0515862b2c5628381069e113417e90df22261c7c35f8725093a231426080d908fa11ec6bf859307720b9c084829487032afc2ef807f05fa444c24e88c501b2361c1be8d8b09a61b2217ec2ad118909f6294831521a601fc13e834f089a11cc1858d7b0702102418582fd08e911ce869807f15ba283457b8af108120c8486f8d0700de1144568849f18a50c8615688cc84fb14a418a90d304fa0c2c03f83210703282456f9113055a2322190c30b1af61024190838105fb0364467828b80fe13b441791130daa01fc14585b50be909f6294807f15ba283457b8af104fa23341568d07051b1cb4568427d95ea0fe457383dd08c23a9c6c58edf08e61c643688cc08433434c03f8219069e113414685b91dd60dc417e85a304ca0e7c13e8aaf15562acc55a840909da120e6b3849f1cc211da1cfc5b91b9e3cdc292815084fb002c77585b9009e0d3c869807f073e2afc5028ac9052e06ec4dd8f371ace127c13e8a532022200c296849104a22b0417183dd023e133213ecac900fe2e6c0378f2d08162b0413e8abc873f434c03f839f14122b7456f8fc9105e1b640dd84f7137d0e7e1a790d3073e120c1858efb08a21b2c43580d90d661b6c41788ce8907434c0dd8482899f1144872439f881201fc5068a0f061613b41c2c5b50c9d0a361468abb14062aac2d88351055606ec4dc435180fe42ec7a98ab108ae1cb4556428d8432113414690770a66002c279844d1b4216fc02787950792179c1a8907c86b716c466c42eb801616fc3ca88890bce0e7c83e428d843211341468add157e2b9456f8fc9104e16b45668cd90e5a2b6a146c00b009e434c03f828d140a2b0c5658ac5052e1c1c36d861502ae06ec4dd8bc9128e09c42cd82830bca294c1e4835a852f0aac2f0855113750a361758529062a434c03f8409051a284c5818afb15ea2ae42d684ed1af638ec148864e851b10241758529069e0c54869807f07220c2c6bd8e3b08ea0a3437a829715d21c24722806f0d4211441c24475861628545078381104e20bc50386dd0b823e3c222439183760d4a175c5410bc1086610c82eb037608cc5578a03155626e420482ab1df6114455590d3072108ce68f81bb00fe08cc68f853521a6133c27d8a0513760aac56285b900fe1c7c38387250db618540ab827104ca09ac2f382b5219a16d414a800108ea1d2a27dc30b00fe3bec228886b0d661ac436d882f141e271427bc2ab0c45136e15582a91349133e2dc90d3141a270c57a82ab00fe1c2436885d11e76119c2288ad10a062b9a241cefb08a2120a248c00b2026094480d448393860aac204839180fe1e72175c2191a3e434c03f81bb05d62abc55d8a03155626e45598ab508120aac27685ad04ce194a175c1bb1a3e0c5403f823321a601fc294835305d6281456289bb05561c1c36d861502ae09c42cf854a86b7179c1a8d10b20210bae29a807f08120c2c71d83211af63a1c1a883810522152c74884eb09f2085c3278fc71d02141c1ad82ea87030c2c50a8a0f0b5a33644138a0b095a281a1a9c07f141a2b0c4e18af715e20aac2d68d0721760c8e568872d15cd09d61549112843309d479b8218852f01fc889421984ea1e4403f81bb04322aec5018aab13722ad42d682ab1ea642ec22b8ab101ba2ab210cc27503761e4403f82190467282456e8abf15be26fc7e482ab222508663c88ce5062a434c03f8529052e08645028ac513760aac38386db179218544a38157034e08cc801421999ca14d41858e711d0e0c84708835106a608642f38e910b821894740850906460d6e34a8560852f01fc5068ac31386)) (q (ReplayFast.packedGroup 6 0x14dc3498dec86470c2c1a8840900fe0e1479a8af8852b16e403f8add141a2bcc20483551c42098e2788294837716e42a687c90bce359c16182c104320a2c0dd81f90939029e018802f21a6029c5578a03155629442048263156e0c8c1d143b79792056411583a5876e1b7a191ca51140616e41918ab50b9a148487786970a320f2c21990be874710243ca8ab506470aa413383a283f3002c45f81f91b490a2e11281d1051640f2053c031005e434c0538abf04c62b1c5028a5306460e462058f3b15790d4e562901f0f2a155424f89bb08ee1b1465b4323855210fa14ac2670905029e018802f21a6029c131827d052a0c2c57083b914ad0a56185807f08120d4452f82a9052a2be472e85cc852b0aa414a427d94120d4450842638b72179c6b3811d04c60862053cadd141a296c20482a9014e1e5423a849f1dba2bca053ca0d14b60aa456e8409014e10fc57940a795e22b7405385b304673cec56840a79ace127c2dc85e7023a10240534219837a0e9471740a7856a283452d82a900fe0b241338225043213ac7174031805e434c03f80a7155e2aec5018aab156610241198a5104ce09f43ca879108ea127c15a8ab709de16c4018829189de01fc2fa86d50dde19dc14887710a6e055c14982ab1372155412690e6852301fc37785f50dda1b547bf8771035e06dc0ab8e65137109f655d8ab50b5a2acc2768409218e1c4413e849f0f32230a13ec5e50b822ab422b8ede8467280c55d82a90465086637780310cee0d3c14981af0379029e01790d304fa086414883230b7e1e543c882c105c2029c5708abf15ca3f2427782670b6201fc66c864f15b6101c7bc8acc814f002c3c882c105860ad43ca849f00fe0d4c56387db15960d5427782670b6200c42058abd03be3a9479183d71376155410a80a71ba63dac102435386a613ea1b8c2670b621bba1a9c00b0f220b0416187950b7e0e443f885b119b22bac7bc888903f2379c79182150af63d844e3852302b22542170c54d09e634ac105844d05c20dc2191c00b05220c8c3f18abf15ca3f2456f85ad104e33645668adb03be3a9425683f7027211a4273432380160a44869835306462b1c3ed8acb158a16b4133850308162af40ef808b1d4a0ad41eb89bb205e442c297450389de0d5403f86ef0d461bb436d853d196e18540d789bb02ae3992191c32309f72c042778409061601fc3c483910daa16ac26bc2670be90c8e20483231cea0e4422b85c109ae2b4a191c30b00fe0c8c57c43538016434c2a687c906a613ec2058abd03be1cb4752825702ee15e4333852e89f7002c1338acb158a13b42d887c921a601fc86386a30e221b6c30a8edf0a0613ec22c81df22163a92281c52f128e40bc0ac89ba89f7002c09b87c90a9a094c71a8c0f07de408a1a9c07f061610241a98afd070b13b4133838486a71534204830b00fe135c13385b10c9e33642758ae90a861cb41a78ad308ae0d4c36544d7861601fc191c4ed0b5a099c3274291a1a62b745618af708120a44579835509ae2bc43ca8323093e3e5c23b44d788122bdc27885ad064610be8638ba085230a442df84f30f2a34ac3c88ef9089a0b04170c0131cad0a462a6829115ee16c4561807f05c242ec57342e195ee3ff4005854d0fd6094c71a8c0f07de40442f584d705c10a4615589c3205e093410a90d10a5d086613e90d300fe086456e8abf15ca295c15486230d62429c5668fc900fe1cb456d84611e1d086613e842f043211ec1488795093e13ec7c38a5e89f71e5424f830b05523e1c3ca849f00fe2c047738e4515d63de46f342918616434c1488a6314be297488284f79fda1cb4670429185521024185807f09ee0d542778f870f12127c36a86db0bca1afc37085ab1e3a14f414886a289ef01fc6c18af8899f0d542f74219843211ee565828314a50866017821908eb16fc2798d2b0f220b9c226828b0a46415a10cc42f061608645318a5d0b5a209c52a8cd90e5a296210cc27d21a60862239c00b0a9a15d40bb87c90d92150c2ae85970bcd0866154830b00fe188c72286d91a9620bc2c38afd19b2115c10c8ae8885f09f401790d300fe2b0c57b8a5b08120aa42178af306aa3af476e849f0f2a2bc42d684f11f3235da217caf7055210242a68323085e2bc43ca8d2b0f22127c1a782b508ee162c6aa442f8b5a10ba191caf71a220c8a217c2a9070301fc7a2871100fe172485d832388ae0c8a13eca0d140a282450a830b140a0bac43586b50e321942084c28313dd00be869802f02120e045578ab715562acc204827d00fe3d940ab8fe508a21e7213ec38104fa280a1c0c02f021211cc1c08abf15c213bc77d845121ad0e06239802f021210bc869847508f60d4403f871f0d7e0e04793447b821211cc23a8351005e0bf4217447588e600bc084842f158e392c204847500fe1ccc3944475855a2342239c02f021210bc8698ac315e60c8456e8409087f1df476e442f942228345028a0906a31df47c3410982122aec5018aab04fa08ce2d88350821300bc869807f02122afc5028ac715860d541198ac50b7e0bf438f86bf0bca127c23d838181b22312119cac90ab60bf43d24109a1a600bc18a8109070208cc185842f15ca2b843c486dd0d6a429c56685b119b23de456d442fa1a600bc18a8109070208cc21784090616320c185807f1602) (ReplayFast.packedGroup 6 0x2b1c3ca84ef1d0614e4562438d862a00bc27b83f909c22aec58184d515de0f741c684fb1d11140e2998e8a89c313dc14680cd005e138427dd06f08b1138621f82ad09c113de017848308a20a3486984f7087e2aec26a807f0e52188c2c886d91a95120e24b84a9090513de14680cd055a235427084570e5a231a270c8c307230c2c1c8806e8907003427085991b7110e65288a631fda0f5e1d18a5886431e5457e42958f122c02146c0cd15862bdc2d8828d15ce01fc19090ba851b2b0c57b828d0b62033403f83211ea50a3622b828c819b00bc21c83b908720a542dc83d7005e43645028a0d062a280c185800b0b72387448d87a11df6200c2f390130a420b0c12b8a0f02d638cc0a78df5019a11de0c78c4288730a54506802f1426281421c8a031e7a3dd42a789971422076c5078525123605647b282b3113d10e62dc90dd1416349c217c30b08721b343be8cc087af0a54502802f21a601fc4f7908321ba282c31186b120de184c50343b98aa63cf21d1c30b19b20e462c385890e7213f214aca15005e281414a840720de281a053c3dd1d1101be7208ba0805f002c869802f00de154c05383a320d2407c1eb83b9157e2b0c4628ac50722120a1dcc3d7005e01bc05383a321a60ee21ebc4fb14090ee685883d7100614842dc8e1d0bce0ad423b894b15be099c2da83b9080e10ba1dcc4ed00fe1a8c36d8bc9077226fa23bc8030a4242c423b8ae9119e0ab427b8d5088ef10242dc8e1d00fe13b4281850708ee13b403f82670b6a1a8c36d8bc90772222a283c3b920a5140e03f8877055a11de06c82670b6a11da27dc06f014e0e8c0178a0d1412002c2a987a1203e283c2dc8e1d12363bec22883b9132e2f2436e86b5199d13de79d84a115a5120e27685b50efa1e6223cc3f504ae15e223ac74f08f110fe2d8843e88cf166c2cf826b0bce3bc4717443f80fe3d4a1dcc00b19f209342a98ce9063204cc7ff90108703344457341d583aa0c8e11285e68527002c12782490a5e1e543c88d2b20960f2481442918aa611cc1c5857484c713cc804406fa1a6029c0378a0505fa2afc2dc807f0bce0ad4131406f814e16e4017806f15c6284c14889c905563cec2338ad715da12845098ae30bce0ad46a888d2852316e42ab8ecb11a62bb41568f3b15ae179c25082b51aa101be869802f014e0ee421f85b900fe179c15a84751e76414c03789bf159a099c20385b70526194c3a58ae109d60e0456f406fa0a616e42338f3b0bce0ad420482670522153c191807f118e232c25085b700de1d2c7a2834f01b61d12148d05305210a4e27781b7052614ec33b855b0db22b7c3b8852502b2252a23bc6ef0cee40da1f2c3e5206d0a46133807f0522222c1a988d088eb16e423383d6887f2824204899700fe3bec228889f08770acc872442f9e762b321dcd0d3005e029c1d183b90aae3b2c03f83d7085e232456d82ad0e121ad479d8613159910be8698409085e0ab403f8290885f102477d84511006155c76590d300fe232c1338f3b074a231c29685b7199e3624356834f0bea036c27788d087af16e456e8321119a2b9c20485e701b20ad433d84a104650ee62ab8ecb14162824204889f00fe3bec2288f3b140e4394078c4a1199e187435680f11bad0e9612284dc8747029c79b8d671df60474164808708da11ac25f43818a9e036c72990088523036438f8f2f0e4a0a421b8c3a50ee10c8e3be8d5085233ca481b41e7850221da053c0a703ce0a4455f42eb8db2164427f4291940a0bf48698291056a2b2c2d8807f1ea6179c2e083df08b10a4617e807f04c72f1c46241e7814e00bc14882eb04c62b9413a840921a601fc0f38aef0e121774363867d11aa036479787e5206e127c1918ad883cf434c0f389cb04ea102424d85e10a9e2c0427781b706e20ad41ef437184ce01fc14986770dde1cb4888435389de0f5c3c6865283cf09d403f85571d96235457780d903ce177424f84a10cfa428456c43238b82305213ac2ad11a9098e869802f05220c8c17582750b62098a13ac07f0c4610242d8837121763d4c27782750a9e10ec57542759d9601fc20482670b621d2c85d8ae91196036413a432385220bac15688c9005e1024869832320a616c415685571d96234446584ef08c210ba191c409055a153c76588cb0b6211842e487110d5e431c27688cf01b63e743ca42eb942a282420482958b620bac3934291a1a6283457b83210b620e02108c5b12175029e053847a83770a0c56540a78422434c05381bb0212298c03f85dd0cfa342c06c88d48377029c08490d3037600c4204807f0506297c27783710c4509f62fe86e90ad106ee0dd821184222b92131c07f21763d4c56d872d164d06ee869802f0062029c2a7807f037604247a285dd0e2219f41318a630b6213dc2e442639d8206bc141905d15f906ee204807f09da099c2da865302130aa415688ae814f042450a40319b6e296a017d0d3005e00c405381bb04fa2adc5578a0315562acc20482631e6a2ad2131c26700fe098c2da8f371ace0ad4148427d806200bc05381bb21a609f455f8a0515862b1c1c8800b06aa1f6c03f826306a509f6018802f014e06ec77f831521a60a54005827d06462b8427785b91c3a252c3f1830b00fe3cd456f838502d620bc20284070daa212c56686ab1c16077c752850d00e6))))) (q (q (q (ReplayFast.packedGroup 6 0xbf41a9ca55118e2ab456a82b11c350bf686982fd0527115c14942fda1a6298c26a8b0111aa0ac46414293880e16bc1dd806f00fe294487088c284670524119848308a20a4c56c839115590a4e119848308a2052420385e10aa20a4a119c149005e0a342f0855105fa0d4c5668a55155a0c2c1194353880e115c14942fda1a62b9453184d515fa4204687429385262aec5289081087d0a4e03f830b0e5242041c88a628467178401790d3051a1544569823313790a3613485bf111213cc85f90770a3e14cc0ca8f0c84670abc6874149a1a601fc57b8a5b15a204262038457019b2334030c3bb21c100be017814900c203342dc90d920d2002c2dc901300e204cc71940cd819a294c03081491c5a0a044a340cd805e41bc0178293093208cc066810900c205248698f3505fa10a4869802f019a0524030810904660a4c24b8f3505fa0a34869835285fb002c24c84970bbe04242dc90d900fe1f242f38d67093e12e423f8481070a06f42a1903d09d60c742bc83cf05fa29546b888c685fb114c1cf90d714a10a4e0178293046603340848149005e018486982fd21ba38b414683a31e6a0e6c52a8ad512922b4c1db8f7513790e8e869802f019a0524030810904660bf486e828d1c5a3cd41d18429955a386c56a44219cea297a1d1c453080e434c03f86230e521b6418586a916122f2440389b8851b002c7168a590fce2bac1468553203e2ba44a683b70a190bf60058233019a0524017806121a615343e4882b04ea021480f8527070a0424869807f100e0bf21cfc453080e01fc68b87290616230a1c2c07f159e3e245748407070908ce030823300c200bc86980cd21ba2b9c1cdc10906a701fc3a642fd85fa188c36c86b107362f24354882e85fb01fc4dc884513790a5e656871e852712d43ca842080c300bc0a483b900c1021600585530f920d9c85e808503a23afc0e1831d1e72436a0e8c55306ce42f43b781d10b2e0c8a030c149019a00bc030847b118a0ab4149800b0fb612a414b4293a0de2b2c03f8abd08b23f4a030c02f20de0a4c03080cd21a6116417e8353087e2aec56c8f9516010d4e03f82ad11aa230c46388d1080e429c2d784ef09ae1ab217ec07f15ee23344148ad08527002c1498149005e12a467e82978a0e0fdc1f784f680c30a4c18a8149019a00bc2a687c920de021414b845908de0bf48298061087e2aec26a89cb11aa014c675406199420184052857885fb002c3e482151ea21c8c719429780161f2425485eb0a0e0fdc8084293819a00bc869829700620a4c08482fd096a1e5403f90d30c461a1c1cf84fb06a50e7e86984d519062c021a9cedf156a0e8c57442fd80fe04247a286cd0c461ac436c868708b20bf421484ef1dbe0e6c3ca849f06a60db61cf8a5086a7352c558900d11850a4e869802f019a052414b803120de01fc14984db06a6188a042c00b010e01d4042836c86a71ac4214828306a510a655d8ad90cae2bba1cdcab515d2195c56942938a9a201c1cd85eb0d92179424290fd03860b247a88579052615d21cdc00b100e1f242a684b70972120418e8d2b08e615e4297816721a90a5e0a480cd005e434c254849704ea1e542108807052e0e6a210c5c1086a112214bc275052d0e6e26d849709522bcc57889c309e206dc210834f073600321afc4b50bc90a5e26d835f052d0e9e185882686bf01fc311871f0d621c941af8a5114c60e7e8538a5486bf213417ecab71602429c56a4297934a0a0c4e542758952003420185eb0b3238bc310902a829303340178275052e12640a48ac915860bf477e90dd13760d7c56381db158a14947b28159128d0d7e03f83670a9e036c562911306023c7c1cf84a501ce0d7a0a4c02f04ea0a5c86e84991dfa0334829836321a601fc0058efb10061d5c22885b90f3a00547fb8405029209c21cfc54f06ce12641d38f1e871b3c7c6ed8734864313b42d98f9a852f09d406690d3071a0c845558ac11e5a0a5c24f8efb08a21324366901711890c861c68275019a00bc869807f052e127c25a851d1df611441908aad080e230c156879c8643127c1858e410d760c8456b84071bc239d43598aff0db6352c41784eb08522bec18b8dcf0a6a0e7a190ce410d9a1aec185849f0b7210bc1908acf0d66101c36d8e751a9620bc57584eb08522ba418b85251e6e373c82b8535890e40c228ed0d315ea2acc5738ad107ba114c26486cd202e23321c6c47104e90d4e5288a5919de378452a43219bc2330456742979ace09d2146cf8919062baa13ac0cd005e434c03f828d052e12641c68acb04ea0c8424f84a9096a2bbc22c8ad9080e3d1439486cd060213241e78f1f16023bf44e5826706a50c8613382751596126403f8efd1396147456c84070b6e1d2c190451d89321034862848d16020d3c0db862a871b0a5c14680cd005e434c1c684990a3a114422484588a3b10fc17e85b1055617243888f750102271c27790c7080e41bc4de450d9eea270227dc2831fd90e360178297095233f41c684fb0a0f04dc80744fb80161e9c1f584f7a02217aa1c6c02f071a00342e084e1850633821c6c02f019a0a5c1c6807f1ea616ac006438d9eea136a14bc0cd005e0e34565829709f601fc17e90e8852f0e345658ac9051a2aac066802f00fe12a424b848308a216c47a985c90e2e17f438886eb052e) (q (ReplayFast.packedGroup 6 0xb22095c239048e022208fd03909c903d625d8088805b00b4400837d07062fb203bc07706390336444849080ff16742d090c88063077c1a9402f805e00c4028c2bf1dca09a43e78ca504e2415476b81f1028e08740968133021600540e7836f073d00c601884511df60142018c03114a6033402890d3158201fc46282b102461df47a440cd88e20142030c4ed00a607ba028c47b006303d439980610062434c03f811f0286126452b84090f3a018408f803101ea00bc0a1849914ae014445781e50b723f1452c87bb073603c452a81df019a022208fc06114b601fc528830b023e0e6c251411f80c22944017803100a2296c0958a55023e101c21040f580c201447f68a6314b600c401790d307ae29442a985e10932295c07a8135850a24ba07ac40900fe40541cd879c80c303d43998060819b0fd42a98111026a15e2030c051006203d4066806081bb12fc6b340cd9c5a050c24c81e70562434c03f90450c461b3435883f3199e2b6a030c051006203d471690d300fe03341dd812b0736188c36c83d300c212d43ca84a306161aa41928b0880c301fc7a286cd01ba01841f9c77d20190f4e837849d0bf101860308ab0877738b4140894e819b014407a85b9006200bc869807f019a0eec31186d90d62173c78690af0a42055c185861516110eee1cd82b1023e231c4618f9511a10336869807f15a2101c066400b8016404a1dbc00b1a9d0e8e0058ca2873f002c86d4255801609521c4c00b1b4d0e1e0058c648703002c7e0435380163a921a8c00b21250d3e00590468477002c11d431d8016404217ec00b1a690bae00587a882db002c0b642e180163fda16bc00b07e50b3e0058fda859b002c719429580163eb2149c00b0eb50a360058fae8467002c31941498016195209ac00b0639037e00580de8213002c2ae410780163c8a07bc00b1ddd02260058088802b002c00a40f58212014401880f5005e0a0c57788d502460ac413481df0b82434c03f85dd0d16002c2a98fc50bce0ad4163865505ae0fd473b40f58212014401890d300fe03d4095839b020e177431b828315de2aec46a812300a603da07ac051021200c4869807f1b6e04ac1cd85dd1e8a18dc366828313962bbc55d84d511aa384c07a8e491c8a40341a780d1080a3424572412b900e41bc24e411f859a071c2cf8597037a0a9c24485e4821304d408480310aa6178424c805108b2434c03f828315de23545728123056236d2084c10900a2116408f812b026b0a0c56c412b80fe101c72482831575047e158813511a9042657b8ad121a601fc084405188e2014206ec8c3023e2322028c031005e014452d8a6321622944185872d14aa0db441386ad14ba1afc2df87951f8a003424f8a5719ba0b8452f405181ba00c4017805121620a0c46a84d515b2101c20d90b115761acc35686db05721a7c35f81490bbe125c572812b1396014c1c483870c5a0f3c1a7835512a62c042398f0d0377067c2bc412b95ca0a540e3812b043217920a4c6db0bf210ac58041358562231c46184570b5e01ba06ec031119a0ac457b802f21a601fc0288ad1073e188a028c00b04d217040ef84ad01ba11a47e282c71fb6195409a84e6806300bc869807f00622b245298051158223141588123037608cc7968aab00fe0ac42ee86631e8a1a240918c7b1df626ec228846b1eea3d2455e84a1157d0146018847108f500c686980310292296c530805114b222bc03f8efb08a211ac2178a5514a2101c3ce839b01e23dd452b42338efa13320a4c031005e434c03f81491df63c342288157046600bc0188f0d02ae200c77d846b08a20524134805121a601fc46588c7080e184c3ce86b307361b6c81087710a5a204c468423385624384175879c83cb09a4163818b1755052602880311e7623341588ae721a601fc3a68ad0823f0d4446840a789f23cc2030caeb06a22b6a028c471006300bc08f803100a2298c7f680a7005e0144018811f1fda298c0a480610b62172438886d70d5e079452f8f690ee10796134839b0b8243141ff8a5701a2102423a40518062052408f802f21a601fc14188d515de0ac48228689056201fc58185dd0cc6048c1348c7b1396155c02881c707462c020a4c11f21a6052421c90d3023e0fe418a802f00fe0a0c5818abb09aa235457783dd0e3a140c80a89ca82930e040a4411f8e5a0182053cf691f3d018603f8061023e1164053849903ca08cc53188d515de2b94158904502461b342654233913a079208fc061005e434c03f84970936047c1198a55118e2ab41a982b106160a346c18ad28467018424d802f092e047c869807f05260bf453184d511aa0ac4889828d15f9047e8698af714b62b444668add05620e7c3874061823e116403081e595b2079452a4061823e1164869807f080e08cc531806111a908ce869823300fe0e7c3118efd073508ce08f80a788de116486980a7029210e414981e5918e0ac421f414980fe2bd452d8ae7119a2acc09182b103c9029e1fc831516062aec26a80a715dd047e01790d3029208cc167811f14aa231c56a82b107473da47b2411f859e002c203807f02223bf41cd86231e8a17743448663073e2c0c5318b011396076c63d8afd023e16fc7e2879d08a2138c27484b107e50e7e203845707750e6e84088af056626921c2c4a907a508ce0a490d30466) (ReplayFast.packedGroup 6 0x1c4467085c886db13bc2ea86d70e061dc413285bc800713bc36b86eb09fa1dc418081571e1a0db43598f9100051b9e0ab85b10b4a101c639870286db199436b836d0dcd17be7e785ee8c771754277864e873716c41428ebb0baa172438886d70dea1ba431d84690d121e3c1cd46e99d76172438886d70dda19942ea86e90c751bd62e2813511f21e3c49946ed94aa2a0c3c78a6e8dd3405483f861e84db09b40e282a7854e421c074436d8dd21e3c1b646e78dce29d2374ca751506296c0dc8a688dcf381453245fb8b921c442ea85fa899f0c2c26746cf892e201a366cb0707ba2cda365cf5b029a08d2364c55500e6093c83a82028d8b2d145858df1158d1aee4d48a7b14ee36cc4f946b393e606dc4d446aba176299a274c55702ce092427486938d260822351c3e1162503d625e80f48d2742dc2bc4675843e05e232ac2b1055e223a2d7c6970c3916b64ec884d146511e613480908263125c09842bf8aa611e203bc2bf00ed136e2cd84da80fb0fc403e436380322252021c49906c5010602180408b23169466b429b85363fd22bfc5d91e5d0f9e2d386e6875b0eb41f345618afe41c2147c2b5051d0bf608882fc88970aa433a43ff8aa22102090c4990241034e34a83370bda034c22883ff0b86103c195823908890ffe0698695066e1714066845881a715841ff80d30b5a1a5432883370bda0cac20785c3078e18cc017831507f20e9422580c10685158606985610b2216b635086a30b1216ba2c8c695066e17b427a85c502ce408412283c70c66164401785a108de0c5410081b30349158680a8f0d0b62055c2e487110cca158476986930caa0acc4e345618b5a158483f82b313b1195633286930caa0acc39e89d48d471a8c15689988d47228c155888e8d431a8415982ab11511a864cf82ad112d19564f282b311f5164680a82452042059c2c886548d2b034c3518695086a034c351869507fe0e6c67082af13a11a5680a86a10c3d10ee64c843b0d291a8e06986a3086a1a8c0698f0d02ae199c6a084688d47034c80a862b0c3e164c2c4c02f209a162473546a188c600ba34fc9ad116d1a5e4d582b311691a5664c89f48d27238c83f88ec8d1326a415988b28cff19fc45882b3134d19fe15782b11119199e33389b3056622f2333c2af0562225a037c4b700de187a25bc4b713e20ab4458462b8c5627fc15688bc8cbb166403f462b85620aa445444b785620aa445040d3896e034c31985571d9640543154633a04240540b382450cba339c7fa81a5018e0b6a069c4b72042166c80a8633048a179c1718ff51b96034a319c4b7202a18ca02dc55700b6416a28dc2ff0b32146a316ce8f1d3e0cf4649438f8b86167c31682e08403148c100851303360bfc1c7834289b7168426d902a8cab06b44ad80a101a51946291833704a60ebc06f8e368c77176c7a940df8f2a0b0406f857a89770c241838a16885743bc2154239897608e2316c32b0a3d12de2df85c50c5a18ec19b90cb019a442c22c800b0bca12dc51d90e88c7716fc319811104d218340488f0d002613d478c83b701d118ce31686330c6f13848744633850611fa316c3ff0c5a0cdc318c1df04710ffe08883fe8c5b16fc395862b805e133487485d90b0a175421485c91aba28aa310c269013518768228a6e82930b1c16281488c1b0b1c0c58f4a8bdf35cc53745ed85c202422edc2831d7512462488873056624222e6c08b09760c722d7c5af114e0acc4cd45af85560ab444945ad93a60acc46f45938b26229c15889fa8b3b167445582ab1131167615682b3134116462ab85908b270aa415688b88473170411c459182ce091480a902112b6080a2c5c13707be046669e8119019d132e02884ca878b0f143ca45878b7e00322b3c5d50d6d158646f907f11d115762d0859b0f821a5a2a0c4bd1f51041605a8104884309a4210453d984206aa29dc0e91e3110fe21f82af0552267226bc5d90baa24a2234c46909ae22e229cc4ad10ea0abc438453585062a4a28ec28315090876204821c8a1b0454073409d813a0fa223ec30b0e0104c6098847c8a0f048c6974503850a0a0c48c44f7825a033a274d08f02ce092442844e384ce06dc06c829889b712a414e85e889af0acc4d744cd8b8a13ea265c5d90baa292a256c2b30562242a255c083057a3512248c2ad055621c2244c3051639121615e816d059b04cc166448390ea246406c893688ff17642ea89fe817312d405c4439a03a1392084c2df09c6042427442b991d610e20f4c1e905721aca23ec4ab09c9116e511845b144d11ee7a88f4e88eb017c102447387ea0fb40444469855e0ac444944498bb21ca221fc9b1055627f221ac887086a0ab4159899488531764214443b8562229221cc96108b6258a21ac2b1110d10be2ef84d90ae910ae28b851909ea0f521e8c41107a110a62ea8a44884303dc1384135850604d220fc40708750ffe134827107e7058c1ebc389070104e609c825105c50f4e1b78542878f09147ab43bb862a0bfa1cfc7d7078e036a145c267036e0a2a1c1c4a10f3108662a682190bcd050e3ca81430f210df62a6808b0bce17ac2cd8597083e0a8a1a9c4a108161e62145c355081603646d6847c84330a2c10c40cd8b7e0332192c6d50dc23dfa11cd10b0015087606c8ec883df16fc1c385a283cf3cdc0a1c11d1d9e))) (q (q (ReplayFast.packedGroup 6 0x1b24228859f20ae394c762831d04ba02cc052802f0f2a0e8424f85d10cf216742f9c18d030e37346df85371b8d17461d086b30ba200b438e8b131f122c122e8c5d10032063439345d18ba20d1c3bf431d84e2166c2cf85a105c60544125873f18e2004418e45d19a4209ec6e4459d805a43ec38e401f9e6e00bc3a1873d024a007c036807504960e1c7de8169002631c2025cc430672311200fc743024a1cf42dd85d1018609bc7c186c9044209740b2864b1eb6075c16c82290b761744228809b0e8a1af485f8dcf070e012c02785e5093e007c01581870cf21acc3b5401f804e1ccc07e871d0d2216740168339003e17cc2fb8c7e8e8b01ec7858387006e0c4a3a1c73d0b7613742e8473f8f2a0f2c82b473d824a14b2346cbf1181a306c6468c7f192a024c346473b830e00ae015834706823822015c02b1c291cd6668834719991cce5f48bef06722faa397cc5b06723172348c691188d1cae0d590cd05b9078662881e11861049601786c9024904a604a81288e4f0a1c3398609184a2eb464d827b19651c766288c770a6e31b238ccbff0e2f0d1c19e8d4c8e2b0a1c3398609184a0d5e5d683568d3303f438a8647011e04a217fd0cf05b9049609282ff10051a565d684819a020d1c67643a583420d760658fe485ff0bfc77d40e1813e03845d68033069f006c67542ffa21614942e583a50d2a0d742ac84dd033e09c42d0859f04d60cdc75485e1002a0a7424e82ff09020da41a742ff85fe125234ad10b1dee359a1aed10b074a3dcc1d0804f0bda0d740054687803632f2323cbe304f62f9a092c17b05960a1c33786710ce61a6431e860910061ccc092459d991a320429b8c5487c72eb41b1c70106823402178cc8518ae14dc64b4125824a06840d18d751fc9049618a82f109320e4c77d831105de0b940088013062a18cc8858f730a4a3f8c0bd85cb05e6188487a812485e30c5400282f11df5027e6448c63013e3242178c31105de442c18a86331ee60bc41728011002614947f1817b0b960bcc31090f50926049613780c901863aa417190cd045204945d6835706c6330c1a08cbe86af32e41a08cb4824b0c541bd8301059603f438a81250b3a1a1c2ea86470d2a128c5a0412587c604a409283e10d6633d41ab8c1687c70f8c0478bee8e2b2fd413d8c1e8d670f84359470f8f62205a02ec0b300b91c0e7598e510a6e3ab2380cea11d2e14dc72145659d6239bc2b28eae8dff18946b346f5945206dc4e946ed861237e43c746eb9eae0f7c11082c30b16067405582710b3600f419b88bf21291ba60db89d68dcf23fc52387f716d51b267ab846d1fca06742c543c5878a1af68798d8505c50c4e28f90570d820c4a359cf430ad5191e2ea8b7b16b22bb45208b3b04ce13c420385a90e9e191a34ac7890daa1afc34a8b511ecd1a565968a2d0fca2cca343c8fd11de39cc472467992d6261c73989748bff2d2c2ff80511499199e4b4816b1689115622a8ad5158e114c57544558cce346c22a8b568ccf33ec59c462b818e2f2a265c52508da3cec06482e30452067c13882650c56132c5b18b8d170e2d242db84ed0b4e0c24203864e8c5718745ab8b3916f21f4c5b9461d87c216bc2b588fb11c61d5437b45fb86123d6469645af87c215ac37b86650b5e184c59f8d8100a228aa2d7cb2b0eaa2d7217fc62705fd162644082ad125115863a786bc89d3430c85a447f89da435a1a6c31b0699106620c8a74887729fc22b8a708833115c54144158ac23d4a1f3ca67061629ca1cdc6c900be31e2071c78f005d01be7f3802e80070a0c001806f0b6229e41cd840701c50e6e3968a8680df000c03785b1152a29e4333841486ff1c4434386d707cd01be03785571d960a0c00185b1152a0e6c1bf847f217629e21bfc00306fd1056230802921750e6e315837fa02a354a037c28300dd085e24b837e80df000c5358a9b14f20c2c142893f0d2a4054550847f0c56444a001c28300061cb410b806f0b6210d42ea85c51fda3d4a037c00300de085c2d88269050a09c40ab84150b8a0e6a20ac5c104d23c6408884790f5e179c16380e90173126405c439b91ea23e44998939095a317a10bc06f0aae3b2c2ea85b10b8a0e6c84682171ea50e6e03784150aae0e6c2d8904d005d0e6e2ea85a514ea29ec142839b12661c1c34a827d0ab629da20ac06f0b620a142e284151ada17242c487110f9a23e43329015199e17b40218a8c882b24cc34a84e880df01bc396800287530c1c1d4406f850635b4037439b8c3e4054499406f850617542d8806f073611a47a9439b8b6217ec33f869f06b61a22037c5b10bf6171403782178b26405447c406f8b623b4c0ab8f0d00dd000e141800283fb0ac4157865508ae22420dfc0d904e500260fe8fd9037e085c004436d8b360a6c2f340038baa16c42e28003150623e453a840708ae1a5454c84191ea60994810846880070a142d885c50b4a000c20a839b06da1c442e484571d0a26ac544869503b614721cdc4ef050a16c41cd441589de17542e285a50b5e0db438885c908ae3a1480a90210876099420a8f8486db175436b836d0ee2101c0ab861d1e1a10ea2d7c4ef073729bc53d89330d2a29dc2ad867914a5000e1cd85b10dd2000c35984ef0baa1b5c2d786e70ee1000e2d886b30b620e6c00186e98b4a1b3c2f7836d0d67) (ReplayFast.packedGroup 6 0x301c13f8c688043383c19e8e16803f0edc24e83a11ca6147a00cc01f003200e4010827104d6031c3b4803d01a6019416d90cd034d01960638769007a032c06085c5032e120487c40218b8a06740c98f5708b211bc71480651c52426413d8d5a8033007c010827104d600e400c80d3023306b40d4823f02f1006600f85c5004209c41358039016e006401740b7859604dc06480bf08b2356c6478deb016e39bc09f827b1c9e053471440b785b23c1473c827f1c510066138826b0b8a0b2c0358f05003230e4092831520e61aa41ef8dab19da31d414e83971af501ae7ab82db08de046200cc27104d6099478685c50b4a0b2c7828c39024a13041ef8ecd0936426414d829d044200fc035801500ea029405982e50aba16c419a874906021eac178870107c600641b183410c0a18ec8218e4d1c4a362c05b8140824b11642378e290232019613b8e788073027c00f401980ca04940b08019027a00e4305815e82c309ec6868d05072e3272092c0fb024a006401c86050c12191431f816102523592092cd8f1ac20e5c65d406582e206d400c813d02be1914092860500ca00ca0dac27b1a420d0468e417181f60c7400c812502be05840da8d6519520e5c66441258c92191431f860502520d5a086c11104d20eda07fc119021a0b6a010c01f0b8a027c010812d026e1164237805901a6058c05e8d5b04f609e471490cd1cf1016609b846f08b2323c096805901fe02f46ad8fbd21ed03fe737818f026e04b40b280ff1c5209ec05f8d5a81ff3d6c0a686cb02e2039c0438b4f1b0a15944954059826e11bc22c81331f060b6473c805904ba087c282405988b211bc6818c8f03ae07ec02c85e106220c541c982ed06f61bf43534021803e027c2e2812501a6058c01080cf072a03fc240c6eb08b103fe64780ff1b790e560d590cd05b503fe0bd82cb1f06340c1cb81131b1900860928167003e17142378f5707be3e0c0c88f1704de008418a809b1d96126c1ca85e309c900862e2846f07be030c7ab823f027205ec04f802f066e0b0c03b83ab095e06043a48e5305e234643818481068e03fc0108e4d042638920c0c86305ae1562092c12501c1026684c871280b311646818c8f01323a34302860f00b21c14757837b07f1049600f809f0b8a11bc7ab83df044204940b4825d1f7a004c059818106220a3e19980a8824b17142378f571d9a07ec4318f5707be0884352809f062a3d5c01786c10e92394c09286a91a3102a63a4802e813f171429480d30a65007e05480cb0dd602a40638769007a032c060801f013e11640b9c2e3032e43e2054c0a9003e00bc138826b013e0a3c0968133026e032422c8173035a06a419b823f1f5600540bc8329195d05ce6f58c8f031a05ca147c0a9003e09c4135809f051e06b40d4823f0cd205e2147c02f04e209ac1478d3d0b16046404184591cf205c4282c2771c510a3e228846f1eae3c1461c81738cf225b2054c0a902ce05cc7ab819d03221bac165813707be04e47b984c102f60a1c33986090ce218f404f80c300a20b0c0738699175a334c13d8ca682e70b2c054817b050e19cc304801f02ce027c14781331ee6031c237845902f605ca20fc23f032202241948518851f2f2c00f846f051e046416d428f803e11bc22c82cb015205ec14386730c12027c7c18173991e2eb468140a9813e007c0b9812d026602a409b845908de323c1478e6f031e25b44bb89531ce62622147c2d90c9608d473c8e4f01ce36345a7828f142a28d47398a4682e73fbc31985051eae0f7c11086eb0d4a3e0c00f809f0baa11440b9816904ba004c03a80b306220cbc3a4841e82e711440b982cb03f63b3443183150c8e2b2c57e8af708fe2aea282c01f1fde1412319c01f013e18cc7ab845908de323c737818f12da254c33cc6ed131118ce04f801f1f061b0428283df0b16088435281811d9a0c54319418182d2052c0c0463388a2055c16581fb1d9a178443184970c66191e3a48e530c8e0bc2319cacb15ee2b947b08aba813311642378e8d1a06323c04c8e7b1d5e1ec4100c3c321e5027e33c809f066e17b4138859f0b423c3400f8529005e1a3c7ab845908de0b8c06381a519ce080438a8f8119890806319831504011a3e04f801f0cf209c42cd910d0cdb068c2948669866e0334282c46f01c3046416f409f803e19e4294850502ce06840cf817b05963d5c143845908de19b433886730d1e19a4304871d05c604cc7b980e11d8a0c44177809f175a33dc67f8fa119e11c7600f8679033e3d5c1e28528800b0e4c002471593ae1bb44f34695818e1a1e3b4803c8cf3007c299441f95b22354565841f13951446288866f806e3c2c85f45378a2200da086c0cf021a34f2092c53705e1007e092835d003e200a323c7491ca614dc39886948a6f061c6f98e2b0a6e387a1aecfef06b9007e092801f0a59137e0c7818d030e370202ec05d09be0b8a093c18d030e363c65d8dc91b86358407781268bef174406282ef0d2217dc09e817f050e19bc322815f003a191a2fbcc35187614dc61640c58e66012c86085f3027a05fc0af80c5050d17ce6198c37067230c22e8c59d05de17cc38a80170032327413d8cba8b3b1cec38a801700321a1a025c04b18910c766e283411b91007e165801f1fca0324171822904e21684092859b1d52054414d82210186)) (q (ReplayFast.packedGroup 6 0x301a00bc0d5041a00cc00b834e803f09bc1718133025a0b747ab8cf902ca155404b80f70a5e021c6f484f50a22085404f851e80370064360856f049a000400d801f004e030c07f401f817e015a00dc019049a006c06180bf01fd006e1378019049a3c6400f830f0486083c3608f830ae615bc11481570002158c1658057019e00f42378e53098201f42f08045092e006c0c3802d156e26e450188c3155e06dc06c8c12803703ec01a801b1b32365c6ce8cb31b363654174808d0759015e09b82d901921164055403d803209341878f830ade0004067846f00fa00f418f8fb106ed01164a8890d1292251c48d895303d241fa01ec0190002033c23782df0ae615bc12b824d0bc213441e68076806b1a440168ab680370254094863d0c0e39ec01a801b1999007e00c824d0486083c2b780010132007c01382d9046a01a2013c2df019e00f4237401f800200642b986c1049a0c3c013856f1ca617847c183170486083c2b182cb003e04dc16c80c908b200e404780259c1e0d1c711401f808a033c23784c109a2125c02b8025011e03f400f802d013a2f946148c270762024c1f4409d803e03f4012804504f6300c6028c09076a0272047c3a1030e09ec3a0895f12aa10b44ab4057874203ec02b8691183e2f9c608802d11b5015e1d08735011e0234094863d0c86181c3428bad00ae0a14077890511ce2374479830506aa382a047cd97068e366a02bcd691ad61a0c781402780320934187826f0d823e0c2b9856f00020d0c2378ea90186009c01ec1152165009e01584c1004e0b641268243041e0b2c78c8cab20d2023c07e8733003e214c01e83ab020e047409880570d19023e015827b0e31015e08183b0807b023c7b1401f8426086c62c400180320b2c2e286c90a4200f41388f0d1fca16842cd826b20d211440648ea90186212c00a831905c60a6c14e82570ae63dcc37f801f005e0b9416580c506020c54177837b0086000402b8667083a1ab435c80d302fe061c5ce40d392e625fc4c5897b080e128479f4057859601dc1d583590d361a743388617050e034c60f8be71856015c60840d3831a0c72062c02b0cce167439980c50be60c240bf81e11229007e37f85c5005e034c17781390ba2007a09cc5d10d21034e01585d10bee17cc376817f12ce258413d87fe807b00f417180cd81923bea01ec019049a14840b4830f00260ccc017824d02d2052c009826f0ae6095c1a185cb007a3aa2059c0b30306061c63140b39896063c6fe40218042312a055c0ab04f609dc69f40ab8c32381a04fc5970b3211cc7f083ba812f15541268293040a11d485b82148067025c0c282371f2600ca032cdf5067a37da01ec0770b464364209401f84f618ba00cc01f0032012c04f80651eae0f7c05590912132032c01e81a321f1027e00f804b00321154237809f0d2a03040638172813f007c04f81a30365027e34a801e80970d741d28bf8803f027c00f801900961b241ef8065019a09c40d4826b219a034c05940cd8032012c3648065003e0f7c09b8f57047e04e41e38f17066e162c0b886a1005e03341618181201e28ec0ba90e9169505d603290e916ca2e243e98b8e82e309bc2558f1918de0bf40c084a701d101966f38b651a4a2d2a025c01908aa012c237801f013e323c19b85ed005e019418a82ed000a1fca025c09f100500ae015804a813f007c04f86c91eae04dc336409f803e05c4786801902ea3f9422a809f171200bc4828b651696293418484070bb20ab43944175803211bc265802e82e3027c0ab801903263bec00f8161833e1372059c90516ca2d2c20385fe803f007c059816104e2162c1358533016e01ac782812482c3007c059853300b20382059cef30ba5007e2288019003e09c4786826b0166058401f8d4302e2166c2e78caf02ea30e44c88969113a25ca0b8c0b3003e09c47868161007e350c06482df04e216842cd859f20ae14b2059c01f01923c34228801902c205c405988d115aa2b1c30d8a1082e33c3400c86a104e209ac2cd85cf00d63c1461c899112d2135c20a40b3816614ca093c905169629346a88b6e8167058400f80c904e2166c2d0801908da0b7c171822102a20a74114825d016602940b88127043e18745c38b49036a27aa10fcb3916e627840dac30902b230c20b8c88112fe16bc4c74161803e09c40b88161005d05c600f80c904e209ac2cd8f0d08a200642e7806b1e0a30e44c884d70b6206d20b0c0c90b3e166c2d080190a5a14cc23682df05c6092c39f81610015007e00f830f02e2007c18a88031d9a11ba0b8c01f1d8a14b4299831109ea05046e7401f88a2006400f81710b8a11bc7ab83df044209bc10f825d00ea02cc13c8ad5113a2b1a13cc749066a16fc85f421f82e2171423783df026e09bc7ab82210d4a007c228816503f6178443184d1092e087c51d802f00321d2433785ab036b06d47a9421f857a441a0dac2850b1105c60ab801902e2064e5808b65169617ec5c441719006007e017801f003214b429985bb08da05842f382c1028203240b4838705c6004c12e807518e1007e00c852d0a6616ec23683c5028205840b2826f01920b8c7c181fb0bc20e1c00f4161909e216c40e856110d1057e137851082831b047ad82dc827f3a346478feb068e41247574065991e3a347f583471d5e0f1482440399896) (ReplayFast.packedGroup 6 0x6942d08513018903561fc8315005e1aa403e8e8a81a702641fc8533005e0b8c0648096818b3dec17140bf8186111205bc1630a521caa059c533195d02be7d883308133000479d8099013f095c1268001006a00c204ec0bf0192111a015c5c3070e147a013c0270055026604c82e302660004834803081330b8c09982dd021e00040888269090a3c3406480bf0132027419683270af617b4297409d888e1f1c2598dbb042a14ea04ccfe11fe6111a03ac08700ea097204bc6fd1fae01aa04ac70f1fd5023e1a383411ca9023629783f9015101ae035808d06920d14645408d98ea0d2c745407f8aa617841c9857880fb01f41ec83e112b901f64c083db12b101de1e186bc80d73a347578347191d01765818abb07ba2bba025c01304d60242013c27b17fe1c5c0134035822200fa013c5f11801005e01581830e76317472c833918b500060008017004e017413883370b36167c13580c1018e43fc1d787690096032c0358077006a150a03bc5df05c60424294819708b243e2035c027002e017413880c700d6394c17181a3032e30f2035c027002e0174138859f00023c3406385a10a86177c2a782e30926068c173405d8c56009a02bc04f06ca17b2022c40100f6015a013c017004e09c4135804504a6194417f4045802e009c19b827105c209ac7868001008a06b40d2805d00d604cc096852902de02241b5903080bb149417f4045804e005c12282511e1a09c41359003066e0b842cf859b008a000202cc31505d6078a022c0350a95009e00b8001004e0ebc0d882530a9a0cdc2f6803b1c6a308c6dd8722804f005c0b18001008a009c0d5805900d60cdc099812d0bda0b7427c8227219a0224194836b0a2a308c2cc83ba80b314943954027808a005c000805d004e01dc09b812d08b20cdc2f68059005e094437e841f1fc604fa03bc0e1004f005c02e823f03220944022816302f6000423790670e160f7c18a80c3066e17b4017803b059601dc01387491ca6189481d84e4804f00ec7c183fd2092442426c903906d618b422e80e90a96009c335828900fa313463e8c0b190a325c60c8509020901f619e8db11afe0e5c6794077807601dc3a48e530652152c0b6866a80ef40e4386851880bb0114401405998460fe2022c01702c600040cf8f57008a14a4237805902be0cdc2f68c23062a0d0c0174059802e067c7ab80450a5200041fc854f098e015e61185ec808b3bec0b08016806b0dac00540178d2a005a016ceb5164a2d3415d8b828033412c2974017803200042a682cb00ae011401a82711e1a389c00b80ff05c60b7c2cf826b20d2143423782571e0a150c00a870b1ee630e4177802c808b006402b80010a9a40bc0224057800200642fc854d00ae09c4786859f04d641a400a8059026e150c611836f093901662a6831905c6400c01c405780ba17e402b8133026e01dc297854d00b234aa03bc54d049a011202ec54d00ba09c47868fe50b3e09ac06482e30632400c2a2405d819a015a02cc0250af1015e2a68319008b321c01c40198032000416582711e1a09ac0228057016e01ac7828c39024a1c2c1ef831520e61aa4286802680af14cc022c01904e2166c2e7852d00323f9475480c905c60884138826b0b3e3c3400080451ca6150c2a585510399011600c8fe51d5209c413582a50b3600f62cf851e8033014400c4033815e401200cc0330032200c02c403381c20064401846f1eae19ac000870b062a00cc01e816900ba004c147403d8aa200e62a28547009e00ea019cf570cd6418c7de8e7c80333bd40648018803715442a2401985c63bd4299866b00020b7c2e5852d044209bc27985a3003209747de807500fd0066279855120f603dc17d8548802f15f46e98fdd100d000600c80170002006400d82710b3609ac2e78033102a00d6138826b0b36173c05b403385960c641d782e305be03fc12b8f05053a11bc7b98c3921620c54016c6a9004f36ac6bd8ced072e31d200dc0190002006c12981630ca21caa00dc0010032009c0968137019202fc2e98459205e3e0401682dd0da6006c187813f005d006e16e8441020e090c1c38519200e0c5c38683290aea005401c85531f7e00bc047801a805b006400080270192174c09b8459017e00b437d90f8805b40bc16c8169001e037a013c019063203fc00c82e3004e000418c802d006610bc2728627061e02a2019c01900020c6417180271f7a00b428c842f09ca0f2c0b48013065d00b62b88862804f0004401846e804b0e2c1fd40018032000400bc0c7075e1a1a000c0190002094c2918017003f09c413582fe802f00bc00c8001075e02fc137910b02ce3dcc0ca8527036211bc22c8253002e38d42a983150036009c13d86391aad006e0128c4a802f0b2c7ef801707260c52000c0190002006c13885a10b36007c7ab82e305ba1164237813302a20a6c0598e651ee6331448b8911113a243a00fc01b1e1a0064834827104d600542cf859b00023c1404c801f019e04b40839065065214ba00fc01b04e200642b785e10b36000423784d10bc9006e00d82dd003e0144286401f8032000400d8f5708de116416e82e31eb6007c1878f81016602fc1378f1909ae12440168947082a254a016c0b30596005c1a18e5307421aa4010cd4704f6383a00bc563002e412429b8ee0802f008400b802784f6)))) (q (q (q (ReplayFast.packedGroup 6 0xa0c4fd89f1075213f2027c0010006060402781930366000426641b3886a43a20c9c435000617642c281ad218a06cc0c985c906fe0c041c6411584e6045476041b388b6115c2308a30809f000400185c5030210d40d9906f036a43a42e38283212e4234845804f0376074c13381ce83a714d41f39112839f16942ee867d0c461b642308a7114ee29ec06c861507ba0a640ec84c483771aac532404f8b4a27dc50d89fd009e27ca0dac5d70bb2161402c8a251432336451b41b3886a06c62d885a5036217647a287110bb617220d8c28313fa27cc4fa89f113f643b44fc41ad8bae176414189f6835715340bb85752006004c1e041a981ce01a481c900e83470004001870b0301067e2a785bf214a394c131419b8b8241bc0cbc2190bc904062548403070a040471c4193850627ea0c8c4a9092e1172057c37d058e0444162854d1e1a02cc2fc847300021534059849d08f641bc23780af1a79061627c85bf006e36840ca85148303060414185b1000209a4088869f08f2029c05290a320661a5a0c0c2831e1a055c0008269022211e405385b11d761c6c2d88a83206629d208ac1af01a240b2051c0a3022a26da0aac2a702aa05ee749817982e603a208ac0a3022905d642987fd068e20320b9c083039e421a0b8caa703b626da0b7c30b19aa352a0a0c05303d5027e30f809f0b2500b601680cf1d1104e60a0813882db41242ba40af833a02ba099c707044604ca0b0ca47036e279a0afc7871619054629480de826f04dc51041458e6e344a0a0c2ab055e280209cc9a3055226da09bca6d139e21345914133887e3e145c7413189da142c30884fe825b2d2c3748a2e82532aa41548a4e807b13e40e9803c812f13e404b412589ea146a08cc1fd055e0456158889a821f3a740878e8b067e3a02087c34506763a6a084cb3d169a0f7458741078b4e187c7c28d831689041628e828308ae29da081c2070405034e2288fbb08b1033e06780d3168503fe050877281fb09cc59a80d911cd03ee19585ec81bf06b433a81a881ab165c04b40d3860a0c2458f40cf860e0c24587405d9d6a0172062c057016f153c2a140b3837615d2057c1a10aed02a6234867f0722029632a868881470acc15788c0811b020c04685290a79027e1c884b6813b0e3c0cd8cda8133169c32640978a9a150a046c08300e2097a03fce6921c901de3738b4280eb175c2ec8a3c805343a47cf85d700522cc2036c59f007a0b8202cc5d70bb228e2027c30b1a1d0126407882310ae114c41a403d86ca078a01acb2316962e3c23f8b88801738a40c18e6e8003002c0008695001609140d94001801618ac00580c70d0e00d4138800b0002032c06082391c0500ce2448b4080572cdc1828b12803f2cfc1828b1a80230c1c1848b048017002c39680008017000479d800b003e0b8c01e801100fe00ac17a8049006600c4000404987ea028c1d0403fa21e3fec456402b800200f4005801f005600ce0888c4f007d00ae0368794803f027c005c011001600ac03b801f0a623b1401784dd00d5007e05b801e805700f4005802b009a0124088803f209e025a015c00100220cb400580331d8a1af4137802b065603dc2998169029600bc218806a8067000419580d28057037c0d685130349002e01e80110402013c01582f500163e0c019404f8092013c019cec50741002e17a800104e2166c1358d43002a0c9c87983a1014a002a015c011007a0004196832b21e600ac069826f006605941eb403384de3e0c19690f3061e0e1c1c083a10862103421e8f13019e153c019402b802200042e1802f005609c404d8163033e03ec035402b8002004419582e0802300f4000801100560164171809d00db0afc2e64059802200ac0008257006100ae00085c100b209bc008802b00da14c401e80010136023407b8075005e137404a407580ea43cc054408d8136103c3d78f7b017e0b8c7c190a907410166008802b00da00f40008f0d04e216842cd859f04d6212c7bd80bf05c20b8c85480590496173202cc531005e1bf42288749187212440e9805909ae43a44c9896d130615844c4406d80da1704000406d802200ac03682710a5200040b18389013602fc39590a9015101b6137809880230044036807b066e044401f9069213614cc18880a88057000401e808d0aa61d1c0578271028200aa057c0010b8602bc0998030815f167c171831305bd023600085c301660234057814b028a4402059c631000102be13783d6812f044404b803e813309c413585290231025e2ab8b28811b02cc138403d807a3cec000403d81320fe400080c5011a0cdc11f803d015e03540b1819f04de03ec04b802e81f710c417c801481c3327c5c140d58a520352057c09907f202bc01e80990a5102fe05f844e81ab09c40d4826b02f100f60468337000200f41958295066e034e1708270807b0234062809907f200f4057c315015100f600085c3033e066401e8270811b0314070809901a609bc04680af000205943ef8011006e0c9c11d8437088613da046c3150119034e29880d301a9038604c83f90a660c54070802f0002170c04c83f9012e10cc2f240e18a6602a2069c271187209ac78240af80ea02ba062c09901a603141fc83150a5214f40d5822705b600bc064806a818b034c19b8001018a037e13783f2818b00042e18271035a) (ReplayFast.packedGroup 6 0x17e402c806b02160152019c31b0261007e2d381328037033c26a400f803e408400d800f06da423a007c00f1e76003c000872d003a00bc18a852907f2016406781291d6a3a2a00dc01f2042167c00785c10002037c00d401f801e17041af800f003e00740cd8e2d0065007e0078f3b003e000421a801d00b200ba04bca6d152e29f464f8a628067024c000843501aa00ca02cc31507f214a40678bd71d163ad408480e11649012e2c68058803f1cb4007c0971c5a11c477d85b90dfe0fe401783150196030c007902104d6012a007c0971df6030c06586ff005e0c542388e2d07f203240ba80010176114400788030b7210d402f809f003e10d40c0871f0e0e2c3437086db0d761b1200fc3f9062a02ec21a809f05aa007a04fc5a70b5203ba00fc435062a0fe438386db003e041c5868ab90022157c362401f803e06640134097801e007404f8167204209ac1cd802d0736136c0758096813f003c0008435003a0004017859102e2024c04f400f8002003c0b390210aa2166c08180df838602a605485e6812f0c5429481a50142037a007c09708e21bfc77d8e2d07f200bc18a80cb018616e4007804a8177176405d84bb172e2f4c1a08bce817727ec51f8123114d012e05d8026801f003c02540ef8302377c46f4097812e03ba0daca49146a28845238a4321da28ba0d5cb61168e2c8432b8b7c83532d7c5a1861316ed03be077801d005a069e25484970352123c2cc800c834b00bc067806a834729244818dd516d9065e133832081df00740758063005e0c54067806b012f119c04b8270812b0adc523406b8a5233b408b8d7b01de36ac06480c7012a01aa019c435163e2e2452388ff16d6058406c83550b01007e21a84290302065c00f803300560f8466f8e590dea08bc18289cc832f10a40cb85a908521ca438f84070e4a16b45ae419796822cdc36688df17a2345a083cb0d020d060653a8a91193e29a20b8ca9f1712291c3e289e682c305845c4416f81a606e45b289db109a28d20a8cb1f1712291c47f8b6b13ce0a2c5af413d83ce359a095c01d0059047e54f8aa314da2a2c54b90ed14f904665b08b4708a62df2016c315005e116423783f90059045e48188f111ce1f4c47f410580520a5a02cc5d70bb2163c02c8a1902de289207fc5dd21ca19f406940d5813e00ba069cb4b13ae213451740c189da101c23e4095a092025205dd0cd0bcd02d605189b7118229b45458a01151e0a2c553409f8b4e1774383867d0db604dc3bc8df109de2e3a049c5d90baa2932036caa9153e05c4551405580aa03a202fcf5f0bcd016e0db844a80ab045c08f404f951e29f4022c4c3152d01062bc88370a8500a615882a91159008e77885e6803b00040148167000615443de8271003a308c170401d8052059c00080030aa200742df88130f7a008c73e839f05ce37bc1238fab09721e52011c02902ce09c400080030aa2007427985bf0f7a008c0cc838f20d5008e01481670002000c2a8801d20c6070c409820900be01c41648790803b00a400080030aa21ef40b381d70b8a013c02d8ecb01763c3413885a10b36167c13585ed00ae01b487a82e501561a040e18089013e07cc020852901be031c06080cb008a008c1d08d4301a637ac6de8e291b1a340c6ad8eaf027a007404980ef00aa02d47b6409f809e02ec2e28529013d02ee0148001000615440b3880704921a4c148409f800200a40018167034e1a04663404f8052035412480d50052059c138826b0b3e000400185510f7a171402785ed015604ac25e80bb1c06032c0a8404f80520004001855102ce0354138859f0b36168478687bd01fe17b4055812b0bb6027c1b7804e813f06d42d8809f1ea503fe01480d5048e059c138826b0b3e000400185510f7a17142f680ab025612c429480df01960ff409740d580520004001855102ce082407f8cc681570dac2a140a98c521792027c4b90bd2143424a404d8072013401d83d3002900a602780290002000c3e4854d0b82077c837808b0e5a15042f2818104aa0b2410c8579044a06f41c585f8809f000405484e1009d02a60148001000615342e280b3012e060477483ef07ee00e4052c5eb058e08ca04bc54d0166058c00080a5015603540cb80a90b2e025c71786611de206ac04185eb034203e469e40d587e20fb406a8e2f0b2e179c82c85e481ab19847788083097e17aa055c0ab06de025a055c1630f920052052c54d0166029405581970152165c04b8e2f06d6198404183791de217aa055c3f108dd02a60cb83c101a9029613a846e809f00a400080030f92013c0258f0d0a9a00e46728ef12006069406080aa809f1f240258f0d0a9a032c01c8ce51d2a0732014c029039e09a478681630002000c02781110322055c0d185c50b4a11e40538185020a02a42eb81d90e0e19fc23480a5023213b47e7816e83b31b6c30a8283083102a6141843a805300040e781a301523c340b18003009e04440c881570051073e027872d000213840278001000606ec0e781b283a72c3401741cf8002000c2e285d9035a04040178529062a2f5c25d8a29060a2872034c217001a1664034902a837716fc27987950f2243bc39684b10a3e0b2472982251a3d013e00080030b8a060421a804f09f643a2027c04f0002000c27981810b1a17642c28ff90b921c4436b81ad0ede)) (q (ReplayFast.packedGroup 6 0x12f41648073215a20143bb401f801e1494007808f011a00740008029003e40842cf826b009e01340498049005a0052026c5510099007e00785bf0002007c053402d808600b2053c01d014e024c000808d01cd02ee22c81d2817323fc5c589e702c22ddc54f8a47024608bc22540a7811a003c00e819f0059023e04680010286003a046c08d001e3b3400e80010b0e16440cf80930272177433e808f136e23045008a8f09c62a9a047c1390b22067c04985dd0cfa188c36c817101a6023c071809f920a06fc5b7408f81261c2435a80d51469023604690210002007426d808f005300a446082ad1401023e2c880750bba19f4047809181de28ba047c5910e121ad400d809e811b003c2c3801d0002003c0dd8093027202d42c885dd0e1219f435a813702de00ba027c5bf0a46013c3ca406d8b7e013e3c8907d0a2d01068778e7c803f148c2158794801f003c79d801e8067013c16a8174801f007c0368f0d02c6055c13490210222003c0008f5d1ede200c7168efb0b72079437f802f0342114405e80411e32083c04883510f5a023415384990822043424684eb093e0324047803314f62a743768aa4806700cc2348a9114ea0f84212408f9e1a055c04786f3004e0f3c05384ff0dba1b442648b3b0dda2dfa053cb41084a2dd2047cf0d04d23c640688157014e13fc36e86df0dae1b4434586630dee3d547868157011e009c1e7856b1d860b4c7b289e0814f11a405383e1084a180c46f40a7966e2dcc2b38b54806713fc36e86d11eaa2a54019855b1525023e0ba8c7b079e278476c89de811b0034074404180da0444020800e80db007c0078001100601b409e80430eae17b2036c471003d00ce5408a930b6600ca027ce59011e1cba00fc01f04d24084007801f00da154c2f0849904d20444027817b002611e2036c01f202a01b42e0801f04d204440078479014e3cc43d780b902a901b600f82692042013c00f8269003a0004051808d00da09c40ab8f1901a202ec2ea8b8916962e3c5b28b810c2a160c30940bb8b221c2431186b50db206a408180f30c2a2df2046c04f003e09a4088800f093611e4009817b09520f4203fc269194a03a40c585ea809f003c00f81110083308c23c402580ea01fa00fc00f009e154c00f81672042423c124859b0b3e09ac0ea80410411007e027808d0002003c2a98f3d004a007400f40258002170402a800f0e5a154c05481bd00e609042bc80250bf1007e2c88171018a01d421a802f0612007a046c01d009e003c05d81d10126023400080e7886a11642c880c5005e2c340b840c58b22024c5178a7d025a041205dc08d003a00042c88044811b013c858800e809f003c00e8001011a40842ab82650f7a3b2c2f68591008603142c88043015601d438385dd0db619f4073804f034620bc05d80fc81cf01d45248a2f147a13b42da8f7c81572a7c52388ff16d62ddc05582f70e41011602280c58052013c500404580ea188c2ee80450e110236046800f01ce003c00e8001086a01d42c887070bba1b6c33e80ff0b3e0314036817101a6068c05d882e81ff000400e84350b2216f404a404f809e2302077c0fd14f9039e24c8043173217b204ac0750e0e177436d867d0129012641a882300921ada070c90316c22db43f28b7c81bf23fc5b58b5f0fca2dda06acd2d005d02be2c884350e0e1b6c0578591086a1c1c36d80d50bba19f406f80e10c2a2e42070c615120627a45be82b7045e141a06fc11502e103565248615148d02ee184802e811b003c05d801d0002023406a85d901261edc2a783670076150a06ac591086a1c1c31185dd0bfa1ac4345867d020603545458a970c2629f206ac0d501be03845b386131705038607081230c26276c15b901881c32df44f1875d022a2e0206fc11501a5023600785910086126400e8001086a01a4254810108a2032c06484e5012601b407f808d07d610140738373084d011635886c70cfa035408180df01de0114070410391ce23c430988f681df037c0df80e196a6184c5b440df965e2cd43f28b3c81ab28bc51a8613148502ee00e859100ea000421a85dd0cfa00bc05d81a300ea00bc08b80ab22260c2451781bf1669025604a80af9f962a7a04ac1a3015e185447f4077953e025403b40b3805e02cc08b40bb953e2a8c54587d314f902ce2c880750e0e188c2ee86db0d6219f40578a9f151634b453e40af83461854055ca47037e2daa04fce69083501ae21a89a3113626dc4e589d713b6277415b8f1b01b20f9202ac323015100861ed86a2801f01548378055001e3c340b18021100638b477d85b90dfe06540d08315005e043420183f900b3030c013402180aa003c13490211e1a058c00e80591e3205cc7ae811300d60224237831500361164010408984d2125c25484390bd60b14167406b8ab242cc016405980aa003c786816302220644057800f00aa3c340b18111032204aa02ac00f1e1a058c0888055071209a4810817b054e374429f872d0f8501560078f0d02c609a402a88031c5a079437f8f5d03420c5401780bd08e20fe4013405580aa12742ef800f1e1a058c134902102f60a9c0e4806302220074000847909f202ac02c80b31dd20fdc2f582c70111016624e8315034a03a4635808d2072032c0974055803a003c786801b062a09a481080010146058c0bd8063005e) (ReplayFast.packedGroup 6 0x16a40558069120213bc2d4803d005202bc067826701821bbc55186770345033e18584ef149228d451e816b105e39d47c386d508463b1a060c2670b5213c437786c305022a3c10e88c08157000c0498991131a24b4442894312fa13c413380d90b2a19f4139409780ae000c014800f015623e40018096815700f40498991131a24b44bb896d09e2099c20385a90ca500765c48b8b16ee2e1400e8b1e812f00a40498084811f1c9413940858b4e3d14371828101a90186000800280af008c007855100c20c7c02b80850002023c01480fd012b176401e859104ce23e404a80970156033c185811909da030432740cf81a62c5a055c5d9007a099c04a80ab012d03062038e84815702ac057c28114d902ae1858e491b06101c5b04097850229f204ac98d12ee25b406f80c112bd015e011855100c20c7c2c8808f007a025c05780b70aa20c7c00780df1eea099c2ec80ab012a0ab402b40ab97e617645a388e7021202aa05bcde3168502be04b808f007a008c0308551063e003c7ba82670bb2164407380af016e025415688f711e2240c87688dc812b1c1c31186db0d6206ac276874b1a96025205bc5d911fe2d7c15686b6815f17642c88b4711ce04245a18b4d015713b415684c50312026204bc0230aa2018418f808f1eea06d2047c02300c2154418f800f016e023c2d8800f004601842c882850b921c440578f750b921c4404b9017015502be6af8d8110f102ae72088d711b213b45e1408f80c2003c14289250102023a030c00f015e01842c88075004a004c05580e301be033c02bc05711ed033e133803d1cce0ab406786e301c203ac3a580e481d72df45ad84ed02d61e64211850e81c7164401280ab007a399c03a80e3120613b413380ea81c70ab401e807504ce038c5be84ed01d717d47da40e381c61d2c5b040e380ea00f415682671f6e03863a58b6c819f00f435780e109da431a055c03d1cce2d1c59e88e7165e02ac59a4025915a28f451a8a43145e114c0788024816f0a1415c40af80020184385800f015e00cc480803d1cce1644014807504ce02d4185864f09da2a8c30081a2816b29b4140895e806700cc53e40af80c200a403a85910e1629245238a2f1442027e1858d8280c3000403040978bb225944c2887d12e20ab4683408f923e249c49083a71239018604b800f00c2099c2ec85b111ea0a0c14289450bde1d2c49e4061801e23e2022c061008a023c01e8e8501b2169c20584a10f3219ec27682b71545018601e806112f9025e0078502811f0a0446040618b4e26344bb888509da0d4a022ce5f151d00fe54b82811305008e0008022807b16d42db8b608047003c071803f008a09ac2cf859b007a02dc1b383610046190201fc03f086a003c077403f808a003c26d808f000600fc05a809f012e01a4115815906e20182047c04509b609ac2cd800f08ce008c12d852b015e023c04b826f00c60772057c045001e136c085404580020112009c013035102562038b10808f2d945c0845316950116023800f008a025406780af01d60744140809081d7003c0238045012a033c07580af8b222a7c4a18a0114fa176405740eb801e0a0406f895f125a2624812896c819f000c0e88283050a24ec7d1893906b624c204ac435008e025413840b381fe2a9a034c00300970a045534045808e164402580fb0089012e2c88435009601142ed90e8808f000400780b30952125c03480eb04ea000c21c80c301960fc4017852f20920c54067862d1a92011c74040eb816601a4007852b04b612a406180c9019600bc0d3900f0202010c824800306223a14316815d1cc6063c45d40b3801e09c46438169029602cc8588e2f0006027c14080b4816709c40ab843501d602cc3858002821710d474281ad21d2115c1428fa281d703ac21a8063062a06940d68636820f0a044db4061949222b45108061140100fe01f815081ff08b42ad85690df21b947bb409f807e027a071c5910006024c062809102e20a04057c0e3136d02562c88157001e03bc07d8095015e176407ec92d0502280207dc00f03263ae40d940ef8362047c14080e792da257c4c1898d131243b44bb40e596c2114c5a3409f813e245a04ec09d1285038e5518a8b1402099c2da84ed1c7a2f2206fc2b9130625dc229896c8123000c26b89430122245a06ac00315462aa47bb8aa681a7114c58840ab89da0e0a053ca3d146a290c2508d58813f25f44c8888512ee24b4145895e813b25f44b68885210a24b204bc281122d02464c8896d125a06dc2d48104811f01d45478a9f128626dc5518a8b1402102c2d38159032d01761fc805d046239b2046c075151e29f44608a8b14022a5c2f785a91031015e22988f0809f027c5264049845a05ac0298cca80670a044b6401d8ab613c427440138d5a291c35f80de801f003c2df801d04d2044480a84791e1a004c27a8185021a05ea016c2c701c9007e01b87ad024900760078525003e41bc00e8075000200a4024804f0156164401686230bba1b6433e804d012100b681085a1001e000400f802d003a00a42e1855120f60e3c06d85ed00ae0bbc1958cdb013a025c1fc8199005e3dec019404f803a0004024804f005201d40558591018a188c36c804c809f007c007800109e643bc83c80fb1b410136017878f02bd0126396801e805b148c3ca879103be))) (q (q (ReplayFast.packedGroup 6 0x1eb429981248037003c0048269054e05340d780070a5600342ab81c71d96000c7688f0d02ae07c400f865b0196002c08c8bf3008e156c00d4023801e41b4004401b808e006c05b401f9322008c442894313120ac404c4019805e0ccc23780191dc6043a00cc02f08b211bc09f4007801209a40888019001a0a9c0e08007100e1e443ca860d00661272003c00904d200642df800d000e003c153814d0222011402b801f01ed006e192877080330024134800f00320a9c0e38003004a201c2aa849d062a14bc017816d00363a040188e871c7e15d2019c5550bc607e2012c019001209a415381c70006003c0a6852b004a00cc01d4035808e00d201dc269054e01fc14f8315034900ce05090731e6605f2018cfd506362db475b8b8e804b264401e89930ab6263200cc009004a006424e80311e1900660048269054e00647a3817a8033003c0048269054e053401281110bf215340e581c90076006400a85431f1a09641468f2b0f5a0bbc22680e9017a42541fb85ab0546178c273845100660124013828114c50126013895280670a142e487110cca3a1483f8fa2806309a42fc80311e32051c0bc40198a9a05dc2bc8c0f07de134c0528018804b0024134800f04b60a9c03181af029a00940198281007d01167868008807f23045368aa3155201244db40338146245c4b6888512fa257c45d85a90bae0502012c269054e0a142d881af001e0094786815700661c442e4813508c63e8a019c65f0cca00cc15786f1163207b2019c91120fe243a018c269054d00a612d8917110a257c45d805319c5009643a8937126a24f449984ad0bae341a006c009001e3c341348c87054d002600485c1001a00a41af80248053077c834803100e20b32012c025001e000c00480330e5a00fc0148a3b120200bc22f8b0c804b003400485c10152022c01282252095009600680090b82003c054808b044214bc0bb400d80020032009c87b055a248a006c00d0012003c01280290026024c0228a9f0b4e1cb431186d9009a29f2022c025001e00240068013012603f42c882810052177433e906f00d500960068009001e000c009c4f321de3fa2006c00f001a238400680290012003c0128013153e280455189430b4e176427685b504ce194c04290c5151e102453e4013801a004c012800f0aae00a40228093009e021447c404f931a26444c4855b0b4e09f43834045801200940068029001e431403a89010b4e177407e867d050201aa012c00d004a29b45518a010bb200a454f8f0714c50096140800d001e257c49685d9131a00a44c485a7013e25b2006c285001a003c141893d123221d42ec82ad001e24e486f8465125d004e004800f00261cb4001802513da293c4c98aa9173e2e4c115805a804b0024009872d0006003c012804f154602cc4db4013801e004c4708013001a00240078045218a00fc0278a0111822a3c53e85a90985013e007800d00260a0401240458026003c0068025086a01145008a97136e29b42ec822d07ba13142d38a9e808b003c0068013004a096c295805c804b096c4c1892d110a22ec4a182b7024634bc5da813b1799004e142800f086a003428185d9050624cc1088938801b1cb4004c013001a00243ca8791100e04740128001059100962aa8073047a089423a8205073215e2004c061009e00040308009004a0034009800f00da015407e80930b22003c034828114fa2a7c0228a8a80db164427985510a8a1dbc0d780fd0bb20414020ca7d153e2a5c536884515150096030804f0002018400480251cce003c2c8808d05020102035c06d110901a6553828113210026009858700c20024027c00100510026030800d1d9a004c2df80ed00d222241ba81d7001e01ac0048013001a01a4766800f0002099c05a804f0b6e25dc1408a8a809f024c2d385dd0cfa188c36c807700de013a03bc5a7154e2a3c277865308162a2a036c943037e25f2004c093001e24b44568a35149a1ecc51e8a2108160d542d3871f1eca3e1475e86e102b60c0c06b800880d72e2452388ff16d62c7c06c83550a66361a034cecd0b7e003c27985510f2a036c18f8791090e113482b405f89e615442a2814d20d50036000800c80ab16440498991125a25dc4b68989008b13bc1338fb28083260c4bb888500be25f2006c0130b7e003c21a800d00aa412c0018041018a16440018171012602ea020c7910f2a16fc02a904b00060ad424f8435095201dc04e81271cce00bc020804502b208ac3b883710dba28d451786b51a5901164eb830900d5010653e8cb11cd50036009800f001a0114020800f0122024c21a81070096025405c405f894215fa022c0450005003600780130b7e00342df804500be000c12d80ed00da025c083822d050201a204bc9ed149e241c5c98aa916e206dc06c822b1add01a64608a01154e01a4547409589de056404c406d84b6245c4c8892d110a22ec4be8069836e03646b7406180c2000400985bf0082015482540418026010402bc00f0a6501163ca84f30a6601b2009c001002500f64af897d13122644267896c804713bc27889848027008c02b8097007a000c0498029001e01a47ba8033007e004c02285a9005222b451a8a0108a6029a034c0030052003c04a8a35149a291c5218a2f1442101c2298e74807b000c01e8093001e3b3436780331cce) (ReplayFast.packedGroup 6 0x43aa015c93f1102048c4bf402580ae016c030401f926a120c1df893680270134027841710f625e449c86ad01b2023a004c3e1006601f2002c02f000a014c00180131e1a3bec064805100020054015846b0b72006c0078f37007e012c004811d00f2021c77b82e101ba010c03e86a91b51004e029800500063bec0008015100611ac2dc801b001e14b4064826f002604441c381ef1ace3ee432e401380063bec000846b0b72006c0288f370013012c08e8ef7059201040ba400580063bec06580031df60004235801b001e001412d803b008a0c547ba80dc800b0c040018efb0002005400e846b08a2003c00283e1009a0c540048f0d0046013c009801f12dd002600185b9001e0c3c04d80190aae3bf41b6839d04090016001801b1df6000400e8015004a42242288009000a0fe2004c001001e2ef45dd8c270062368c6cd800903ae196429c8d7c8013003c0048cb9005a364c187831503fe0e742f0402d80ce0eca012c0cd0005007601280031df6006c017800f003a000423580350059006600d800f00063bec2358018805b29ec54489b5005a2a72012c0031df6006c0178001100611ac228800f007a29ec54484070a5a2a740128e6b154900f600d8035801e0a0400e40338016017a00ac015000500c661381871b35005601e80151e1900a632c89128037000c77d80cb00063bec79a85b9003611ac019401b800600a418a85530b72188400d83cf000215e479b8221007d00a600d83cf00063cd477d802f001e00d402c401b80063bec01480c3003500a600180311e6e3bec2358d67023a42741dc88468037000c2dc880300623cdc77d846b1ace047484e800101f201540078f35006a189c2b9802f00ba006c354802900920b546fa806184f634c200dc01b00bf017c62d81871be9017e0c1847680370a0402d801b0306063c54c8a830636311202ec003100600c46b38efb1e6e0474235856d2139016e02b827b17f60cf4699405780ca30fa024c04902890156310831500860c42018c00f00063cd40178efb00620144313803508d6014c013811b0179014e00180cb1df501466b380028063000c6b38003062a154c2dc80310006000478685791e6e047431a40319e020c42014c02900610076000894111060ac40068981005e01444958f0d12d6055c00e405192d600bc006898108be1764000894111060ac45868986803b117c00e8986809f003c4918001050227e2026c04d000229ca026c281001e258a01fc5b91ace18a42f34025800616e42a88d6720ba204c10585e7077a012c11940198b7217942f38019100614b4279805f222a00fc7dc90bf004a054c778404b80e601c4164404984f6365a022c0830089011e31a8221008b01c41304041810e42fa01fcd1f1ca6445201ecf3720fa359a01dc0871f4900a6014893a8073169c2d48964806b43c479b40338c4a1792018c93d12660d3449a402b805605fc0c68c1e805b05642fd402992660c24497401d86120072011c023005100ae6c78187183900a626f87bf1855008e0c4817f031a30fa00fc40708910076251858d0b1e1ce4280401b86120c1c5324019801e053a00ac00f0d9500460f28002801b11c4001400b802200aa004cf8b1759001e0078fa68007001c2e0800904d204440068003081a12d405f80370841000e0048269054e003400580070b8200241348111001e05340e381c50382014400a8003071207bc3d7803705e602fc0c580f501d20a8c786815703ea07c40fb85e1093a0e841fa80ad0a56196c00c400d800e1704004800f001a10347d38f0c80171cb4003c001000e006c7ba800a803326442ea801e80170024088801b008a001c0b283a304d207bc00d801d004601140048007005a002c127819d1ac5002e004800f0032000c011804502ae00c4365800a803b00240078019004601140ab81110036001c0b283a304d207bc0018031023e007401a87711eca1b7415886b50205008e00481110036011400381650746003c36581570032000c13486cf09520c7c24b8f75091a07dc0fd801503de0da4150852b029202c422880230196196a00dc0190006001c004800f014600a40228157006623e400d8f65009500ce24c802d022212a42f582c505ae407480740298032000c0518007001209a4007804502ae3c640688591005200c447a88f9009600cc2ea80f3008100ce59e8b171c322e02018c0df004500a6016831f01121562011c99112be26244b6886112ed0066003800900321544040803107fd00660038081001e00240038269003213cc83680228033003c02280330a9a00a47d8830d003100a600780330a9a096c0048007005a011405e80630d9612a43ca852b007200a401f8eab1a6e09ec6ff4039801200cc00384a9001e15343ca852b008a1b2c12d81570072196c06380cb042d00e647a88f91d0a3e8c25684571f3d00ce02280318012003c8308038804716fc2458d1e803726442ea8030803314ac00c4007801209a40888007054e006c8588553001a070401185bf0f2a183404d8473097e15e41e481f30741008e0078009000e006c13482a70046000c006814d1e1a07c400790b11da200cc005c52f08b211bc005403392da22144a1897701be1e6a018c96d12ee037c35b4025801e41b200dc00f001209a4153814d0222006c2df800d04da011407b8351006e)) (q (ReplayFast.packedGroup 3 0x14400d800f100614b4009846b002212fa009c07b070e3ee2008c0030002020c008803e8013001400d800f0006200c77d852d00a2000400a846b0b72026c18a83110b3e09a41378fb90086008c02280dc800b000c77d8019005e003c0008005003a11ac22885b9007200ac2ea80090602026c18a831104d2010c00983e121d60b4400f4009801e000c77d8001000a006401585d5003616e401c80c3005e200c2968051002a007423580251ca60f541e58f370cba00dc08e8269097e011c02581211dee00243548782804b003c0018efb0002014400a801d08d611442dc801b004e0fe4252887f213a00947ba80290a72) (ReplayFast.packedGroup 2 0xd00063bec0658051093e000c77d8001002a0074401846b08a216e400d800f0a5a00bc00c80c3000a0024009801100160fe443f8f7500461974003400b8002003c00b822904b63dd4359804d00161e0c1ed80210dda2c5200bc017004609bc85f4011800616e477d8001002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28372 : (runProg 6 (evenMask 217) (s28372,get4 s28372 0) p28372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h46 h52 h54 h64 h74 h76 h90 h94 h100 h114 h119 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u73 := (R u90 (R u76 (R u74 Z469 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z478 74) 76) 90)
  have u66 := (R u90 (R u76 (R u74 Z480 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z482 74) 76) 90)
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28372 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4530 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1123 u94 94),Z5519,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2081 u100 100),Z6757,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3341,Z7597,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z329 71),(R Z4917 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 (R u27 Z1399 27) 28),Z5618,(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨Z2323,Z6869,Z2323,Z2323⟩,⟨Z3608,(R Z7801 u52 52),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z716 7),(R Z5048 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,(R Z5703 u100 100),Z1712,Z1712⟩,⟨(R Z2585 u54 54),(R Z7029 u52 52),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3833⟩,⟨⟨Z973,Z5175,Z973,Z973⟩,⟨Z1931,Z5848,Z1931,Z1931⟩,⟨(R u57 Z2935 57),Z7383,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4582 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1163 71),Z5540,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2193,Z6785,Z2193,Z2193⟩,⟨Z3388,(R Z7622 u119 119),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z361 71),(R Z4968 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5643,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2402,Z6909,Z2402,Z2402⟩,⟨Z3677,(R (R Z7832 u52 52) u119 119),Z3677,Z3677⟩⟩,⟨⟨Z762,Z5106,Z762,Z762⟩,⟨Z1787,Z5745,Z1787,Z1787⟩,⟨Z2697,Z7210,Z2697,Z2697⟩,Z3874⟩,⟨⟨Z1012,Z5232,Z1012,Z1012⟩,⟨Z1972,Z6079,Z1972,Z1972⟩,⟨(R u121 Z2963 121),Z7438,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4376 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4640,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1215,Z5569,Z1215,Z1215⟩,⟨Z2233,Z6809,Z2233,Z2233⟩,⟨Z3473,Z7668,Z3473,Z3473⟩⟩,⟨⟨(R u76 (R u74 Z574 74) 76),(R Z4989 u78 78),(R u76 (R u74 Z574 74) 76),(R u76 (R u74 Z574 74) 76)⟩,⟨(R u127 Z1588 127),(R (R Z5665 u100 100) u106 106),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2454,Z6953,Z2454,Z2454⟩,Z3735⟩,⟨⟨(R u1 Z823 1),Z5124,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,(R (R Z5776 u106 106) u114 114),Z1825,Z1825⟩,⟨Z2755,Z7265,Z2755,Z2755⟩,(R (R Z4084 u78 78) u106 106)⟩,⟨⟨Z1051,(R Z5251 u100 100),Z1051,Z1051⟩,⟨(R u71 Z2007 71),Z6407,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7490,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩,(R Z4432 u106 106)⟩⟩,⟨⟨⟨(R Z297 u78 78),(R Z4688 u114 114),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1233,(R Z5595 u100 100),Z1233,Z1233⟩,⟨Z2254,Z6834,Z2254,Z2254⟩,⟨Z3531,Z7714,Z3531,Z3531⟩⟩,⟨⟨Z623,(R (R Z5016 u78 78) u106 106),Z623,Z623⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5683 u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2501 u128 128),Z6988,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3784⟩,⟨⟨(R Z890 u26 26),(R Z5148 u106 106),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨Z1900,Z5809,Z1900,Z1900⟩,⟨(R Z2851 u63 63),Z7307,(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z4146⟩,⟨⟨Z1082,Z5294,Z1082,Z1082⟩,⟨Z2047,(R Z6703 u52 52),Z2047,Z2047⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7540,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,(R Z4482 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4546,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1128 u94 94),(R Z5524 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2089 57),Z6761,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3355,Z7605,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z333 71),(R Z4924 u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1447,Z5622,Z1447,Z1447⟩,⟨Z2336,Z6874,Z2336,Z2336⟩,⟨Z3615,Z7808,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z725 7),Z5059,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,(R Z5712 u106 106),Z1726,Z1726⟩,⟨Z2632,Z7182,Z2632,Z2632⟩,Z3840⟩,⟨⟨(R u28 Z981 28),(R Z5181 u114 114),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5858 u114 114),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),(R Z7387 u119 119),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4224⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4594,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1182,(R (R Z5545 u106 106) u114 114),Z1182,Z1182⟩,⟨Z2210,(R Z6792 u119 119),Z2210,Z2210⟩,⟨Z3425,(R Z7628 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z365 71),(R Z4975 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u62 Z1504 62),Z5650,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u127 Z2430 127),Z6919,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3691,(R Z7836 u119 119),Z3691,Z3691⟩⟩,⟨⟨(R Z783 u12 12),Z5111,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1803,(R Z5754 u106 106),Z1803,Z1803⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z7225 u52 52),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3878⟩,⟨⟨(R Z1020 u92 92),(R Z5237 u106 106),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1976,(R Z6227 u52 52),Z1976,Z1976⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7463,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4396⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4652 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1221,Z5579,Z1221,Z1221⟩,⟨Z2238,Z6813,Z2238,Z2238⟩,⟨Z3493,Z7674,Z3493,Z3493⟩⟩,⟨⟨(R u76 (R u74 Z585 74) 76),(R (R Z4994 u78 78) u100 100),(R u76 (R u74 Z585 74) 76),(R u76 (R u74 Z585 74) 76)⟩,⟨(R Z1600 u91 91),(R (R Z5669 u100 100) u106 106),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6959,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3754⟩,⟨⟨(R u65 Z845 65),(R Z5129 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1833,(R Z5783 u106 106),Z1833,Z1833⟩,⟨(R Z2770 u125 125),(R Z7270 u52 52),(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4094 u78 78)⟩,⟨⟨Z1064,(R Z5255 u100 100),Z1064,Z1064⟩,⟨(R u71 Z2018 71),Z6469,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7496,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,Z4444⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4712,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5602 u114 114),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u76 Z2275 76),Z6852,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3547,Z7720,Z3547,Z3547⟩⟩,⟨⟨(R (R Z647 u73 73) u78 78),(R (R Z5023 u78 78) u114 114),(R (R Z647 u73 73) u78 78),(R (R Z647 u73 73) u78 78)⟩,⟨(R u1 Z1666 1),(R Z5688 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2506 u128 128),Z7011,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3801⟩,⟨⟨(R (R Z913 u66 66) u114 114),(R Z5153 u106 106),(R (R Z913 u66 66) u114 114),(R (R Z913 u66 66) u114 114)⟩,⟨Z1908,Z5821,Z1908,Z1908⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7326,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4162⟩,⟨⟨(R Z1098 u54 54),Z5305,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2054,Z6723,Z2054,Z2054⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7554,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,(R (R Z4490 u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4560 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1139 7),(R Z5528 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),Z6766,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3375,(R Z7610 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z337 7),(R Z4928 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1464,(R Z5632 u114 114),Z1464,Z1464⟩,⟨(R Z2345 u125 125),(R Z6880 u119 119),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3644,(R (R Z7817 u52 52) u119 119),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z740 71),Z5064,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R (R Z1762 u66 66) u100 100) u106 106) u114 114),Z5723,(R (R (R (R Z1762 u66 66) u100 100) u106 106) u114 114),(R (R (R (R Z1762 u66 66) u100 100) u106 106) u114 114)⟩,⟨Z2647,Z7190,Z2647,Z2647⟩,Z3859⟩,⟨⟨Z997,Z5188,Z997,Z997⟩,⟨Z1959,Z5866,Z1959,Z1959⟩,⟨(R u57 Z2945 57),Z7405,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4236⟩⟩,⟨⟨⟨Z141,Z4610,Z141,Z141⟩,⟨Z1200,Z5552,Z1200,Z1200⟩,⟨Z2217,Z6798,Z2217,Z2217⟩,⟨Z3449,(R Z7641 u52 52),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z369 71),(R Z4980 u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u62 Z1516 62),(R Z5656 u100 100),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u127 Z2437 127),Z6926,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3710,(R (R Z7851 u52 52) u119 119),Z3710,Z3710⟩⟩,⟨⟨Z794,Z5116,Z794,Z794⟩,⟨(R Z1814 u100 100),(R (R Z5762 u106 106) u114 114),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2717 u100 100),Z7240,(R Z2717 u100 100),(R Z2717 u100 100)⟩,(R Z4052 u78 78)⟩,⟨⟨Z1025,Z5242,Z1025,Z1025⟩,⟨(R u7 Z1987 7),Z6279,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 (R u27 Z3022 27) 57),(R Z7472 u52 52),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩,Z4412⟩⟩,⟨⟨⟨Z247,Z4662,Z247,Z247⟩,⟨Z1225,(R Z5587 u100 100),Z1225,Z1225⟩,⟨Z2242,Z6821,Z2242,Z2242⟩,⟨Z3501,(R Z7685 u52 52),Z3501,Z3501⟩⟩,⟨⟨Z599,(R (R Z4998 u78 78) u100 100),Z599,Z599⟩,⟨(R u28 Z1618 28),(R (R Z5674 u100 100) u114 114),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2481,Z6966,Z2481,Z2481⟩,Z3762⟩,⟨⟨(R u65 Z853 65),(R Z5134 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1873,Z5793,Z1873,Z1873⟩,⟨(R u126 Z2807 126),Z7279,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4110 u78 78)⟩,⟨⟨Z1073,(R Z5268 u106 106),Z1073,Z1073⟩,⟨Z2031,Z6609,Z2031,Z2031⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7506,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,Z4458⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4904 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R Z5609 u106 106),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122)⟩,⟨Z2295,Z6859,Z2295,Z2295⟩,⟨Z3583,(R Z7774 u52 52),Z3583,Z3583⟩⟩,⟨⟨Z655,(R Z5027 u78 78),Z655,Z655⟩,⟨(R u65 Z1694 65),(R (R Z5693 u100 100) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),Z7018,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3818⟩,⟨⟨(R Z964 u91 91),(R Z5159 u114 114),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1919,Z5835,Z1919,Z1919⟩,⟨Z2920,Z7337,Z2920,Z2920⟩,Z4176⟩,⟨⟨Z1103,Z5510,Z1103,Z1103⟩,⟨Z2070,(R Z6730 u119 119),Z2070,Z2070⟩,⟨Z3318,Z7573,Z3318,Z3318⟩,(R Z4500 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4568 u106 106) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1146 7),Z5534,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2159 u10 10) u46 46),(R Z6777 u52 52),(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,⟨Z3382,Z7618,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z341 7),(R Z4934 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1472,(R Z5638 u114 114),Z1472,Z1472⟩,⟨(R u126 Z2382 126),Z6901,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3663,Z7823,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z748 71),Z5102,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1771,(R Z5738 u114 114),Z1771,Z1771⟩,⟨(R Z2662 u119 119),(R Z7200 u52 52),(R Z2662 u119 119),(R Z2662 u119 119)⟩,Z3863⟩,⟨⟨Z1003,(R Z5225 u106 106),Z1003,Z1003⟩,⟨Z1965,Z6005,Z1965,Z1965⟩,⟨(R u121 Z2956 121),Z7417,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4248⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4624,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1209,(R Z5560 u114 114),Z1209,Z1209⟩,⟨Z2224,(R Z6804 u52 52),Z2224,Z2224⟩,⟨Z3469,Z7662,Z3469,Z3469⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4985 u78 78) u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1577 u63 63),(R Z5660 u100 100),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u127 Z2443 127),Z6941,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3716⟩,⟨⟨Z804,Z5120,Z804,Z804⟩,⟨Z1819,(R Z5770 u106 106),Z1819,Z1819⟩,⟨(R Z2740 u54 54),Z7257,(R Z2740 u54 54),(R Z2740 u54 54)⟩,(R Z4072 u78 78)⟩,⟨⟨Z1044,(R Z5247 u100 100),Z1044,Z1044⟩,⟨(R u7 Z1995 7),Z6323,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7477 u52 52),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨Z270,(R Z4674 u114 114),Z270,Z270⟩,⟨Z1229,(R Z5591 u100 100),Z1229,Z1229⟩,⟨Z2247,(R Z6828 u119 119),Z2247,Z2247⟩,⟨Z3521,Z7707,Z3521,Z3521⟩⟩,⟨⟨Z609,(R Z5007 u78 78),Z609,Z609⟩,⟨Z1640,(R Z5678 u100 100),Z1640,Z1640⟩,⟨Z2491,Z6978,Z2491,Z2491⟩,Z3778⟩,⟨⟨Z877,Z5141,Z877,Z877⟩,⟨Z1894,Z5799,Z1894,Z1894⟩,⟨(R Z2821 u114 114),(R Z7286 u119 119),(R Z2821 u114 114),(R Z2821 u114 114)⟩,Z4134⟩,⟨⟨Z1077,(R Z5279 u114 114),Z1077,Z1077⟩,⟨Z2041,(R Z6647 u52 52),Z2041,Z2041⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7518,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4474 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z4911 u78 78) u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u28 (R u27 Z1347 27) 28),(R Z5613 u106 106),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R Z2318 u46 46),Z6864,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3594,(R Z7792 u52 52),Z3594,Z3594⟩⟩,⟨⟨Z705,(R (R Z5042 u78 78) u114 114),Z705,Z705⟩,⟨(R u65 Z1701 65),(R Z5698 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2550 121),Z7024,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3828⟩,⟨⟨(R Z969 u91 91),Z5165,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1923,Z5843,Z1923,Z1923⟩,⟨(R (R Z2928 u119 119) u128 128),Z7372,(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩,Z4200⟩,⟨⟨Z1114,Z5514,Z1114,Z1114⟩,⟨(R Z2077 u100 100),Z6752,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3328,Z7582,Z3328,Z3328⟩,(R Z4516 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4534,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1124 u94 94),(R Z5521 u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2082 u100 100),Z6758,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3351,Z7598,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z330 71),(R Z4918 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u28 (R u27 Z1401 27) 28),(R Z5619 u114 114),(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨Z2325,Z6870,Z2325,Z2325⟩,⟨Z3610,Z7803,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z719 7),(R Z5049 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1718,(R Z5705 u100 100),Z1718,Z1718⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z7032 u52 52),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3835⟩,⟨⟨(R u28 Z975 28),Z5176,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1937,Z5850,Z1937,Z1937⟩,⟨(R u57 Z2936 57),Z7384,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4216 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4584 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5542 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2194,Z6786,Z2194,Z2194⟩,⟨Z3390,Z7623,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4969 u78 78) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5645,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2403,Z6911,Z2403,Z2403⟩,⟨Z3682,Z7833,Z3682,Z3682⟩⟩,⟨⟨Z774,Z5108,Z774,Z774⟩,⟨Z1788,Z5748,Z1788,Z1788⟩,⟨Z2699,Z7220,Z2699,Z2699⟩,Z3875⟩,⟨⟨Z1015,Z5233,Z1015,Z1015⟩,⟨Z1973,Z6087,Z1973,Z1973⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7439,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4642,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1217,Z5570,Z1217,Z1217⟩,⟨Z2235,Z6810,Z2235,Z2235⟩,⟨Z3475,(R Z7671 u52 52),Z3475,Z3475⟩⟩,⟨⟨(R u76 (R u74 Z576 74) 76),(R (R Z4991 u78 78) u100 100),(R u76 (R u74 Z576 74) 76),(R u76 (R u74 Z576 74) 76)⟩,⟨(R u127 Z1589 127),(R (R (R Z5666 u100 100) u106 106) u114 114),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2461,Z6954,Z2461,Z2461⟩,Z3737⟩,⟨⟨(R u1 Z830 1),Z5125,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1827,(R (R Z5777 u106 106) u114 114),Z1827,Z1827⟩,⟨(R (R Z2766 u119 119) u125 125),Z7266,(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩,(R Z4086 u78 78)⟩,⟨⟨Z1053,(R (R Z5252 u100 100) u114 114),Z1053,Z1053⟩,⟨(R u71 Z2010 71),Z6423,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3058 121),Z7493,(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4434⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),Z4694,(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,⟨Z1234,(R Z5596 u100 100),Z1234,Z1234⟩,⟨Z2256,Z6835,Z2256,Z2256⟩,⟨Z3534,(R Z7716 u52 52),Z3534,Z3534⟩⟩,⟨⟨Z625,(R (R Z5017 u78 78) u106 106),Z625,Z625⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5684 u100 100),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R Z2503 u128 128),(R Z6990 u52 52),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3786⟩,⟨⟨(R u90 Z892 90),(R Z5150 u106 106),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨Z1902,Z5811,Z1902,Z1902⟩,⟨Z2878,Z7314,Z2878,Z2878⟩,(R Z4150 u106 106)⟩,⟨⟨Z1084,Z5296,Z1084,Z1084⟩,⟨Z2049,Z6714,Z2049,Z2049⟩,⟨(R u127 Z3256 127),Z7541,(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4484 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4548,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1132 7),(R Z5525 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),(R Z6762 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3357,Z7606,Z3357,Z3357⟩⟩,⟨⟨Z334,(R (R Z4925 u78 78) u100 100),Z334,Z334⟩,⟨Z1453,Z5623,Z1453,Z1453⟩,⟨Z2339,(R Z6876 u52 52),Z2339,Z2339⟩,⟨Z3619,(R Z7810 u52 52),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z733 71),Z5060,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1729,(R Z5713 u106 106),Z1729,Z1729⟩,⟨(R Z2634 u52 52),Z7185,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3841⟩,⟨⟨Z982,Z5183,Z982,Z982⟩,⟨Z1952,(R Z5860 u114 114),Z1952,Z1952⟩,⟨(R u57 Z2941 57),(R Z7390 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4226⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4596,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1193,(R Z5547 u106 106),Z1193,Z1193⟩,⟨Z2212,Z6793,Z2212,Z2212⟩,⟨Z3441,(R (R Z7632 u52 52) u119 119),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z366 71),(R Z4976 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 Z1509 62),(R (R Z5653 u100 100) u106 106),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2431,Z6920,Z2431,Z2431⟩,⟨Z3696,Z7837,Z3696,Z3696⟩⟩,⟨⟨(R Z784 u12 12),Z5112,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1805,(R Z5757 u106 106),Z1805,Z1805⟩,⟨(R Z2714 u114 114),Z7232,(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3879⟩,⟨⟨(R Z1021 u92 92),Z5238,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1977,Z6245,Z1977,Z1977⟩,⟨Z3018,(R Z7466 u52 52),Z3018,Z3018⟩,(R Z4400 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4654,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1222,Z5581,Z1222,Z1222⟩,⟨Z2239,Z6814,Z2239,Z2239⟩,⟨Z3495,(R Z7677 u119 119),Z3495,Z3495⟩⟩,⟨⟨(R u76 (R u74 Z587 74) 76),(R (R Z4995 u78 78) u100 100),(R u76 (R u74 Z587 74) 76),(R u76 (R u74 Z587 74) 76)⟩,⟨Z1606,(R (R Z5670 u100 100) u106 106),Z1606,Z1606⟩,⟨(R (R Z2477 u46 46) u64 64),Z6960,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3756⟩,⟨⟨(R u65 Z847 65),(R Z5130 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1836,(R Z5784 u106 106),Z1836,Z1836⟩,⟨(R (R Z2771 u119 119) u125 125),Z7272,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩,(R Z4096 u78 78)⟩,⟨⟨Z1067,(R Z5256 u100 100),Z1067,Z1067⟩,⟨(R u71 Z2021 71),Z6471,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3105,(R Z7499 u52 52),Z3105,Z3105⟩,(R Z4446 u114 114)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4716,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5604,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u76 Z2278 76),Z6856,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3550,(R Z7722 u119 119),Z3550,Z3550⟩⟩,⟨⟨(R (R Z650 u73 73) u78 78),(R Z5024 u78 78),(R (R Z650 u73 73) u78 78),(R (R Z650 u73 73) u78 78)⟩,⟨(R u1 Z1672 1),(R Z5689 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,Z7012,Z2507,Z2507⟩,Z3803⟩,⟨⟨(R u27 Z926 27),(R Z5154 u106 106),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1909,(R Z5826 u114 114),Z1909,Z1909⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7327,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4164⟩,⟨⟨(R Z1100 u54 54),Z5307,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2058,Z6724,Z2058,Z2058⟩,⟨(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R Z7562 u52 52),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩,(R (R Z4492 u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4562 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1141 7),(R Z5529 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2131 u73 73) u106 106),Z6767,(R (R Z2131 u73 73) u106 106),(R (R Z2131 u73 73) u106 106)⟩,⟨Z3376,Z7612,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4931 u78 78) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1469,Z5633,Z1469,Z1469⟩,⟨(R Z2346 u125 125),(R Z6881 u52 52),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3647,Z7818,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z742 71),Z5066,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1763 u66 66) u106 106) u114 114),(R Z5732 u114 114),(R (R (R Z1763 u66 66) u106 106) u114 114),(R (R (R Z1763 u66 66) u106 106) u114 114)⟩,⟨Z2649,Z7194,Z2649,Z2649⟩,Z3860⟩,⟨⟨Z999,Z5190,Z999,Z999⟩,⟨Z1961,Z5869,Z1961,Z1961⟩,⟨(R u57 Z2947 57),Z7406,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4242⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4614,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1203,(R Z5553 u114 114),Z1203,Z1203⟩,⟨Z2220,Z6799,Z2220,Z2220⟩,⟨Z3451,Z7654,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4981 u78 78) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u62 Z1520 62),(R (R Z5657 u100 100) u114 114),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2438,Z6933,Z2438,Z2438⟩,⟨Z3712,(R (R Z7852 u52 52) u119 119),Z3712,Z3712⟩⟩,⟨⟨(R u76 Z801 76),(R Z5117 u106 106),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1815 u100 100),(R Z5765 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2718 u100 100) u114 114),Z7241,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,(R Z4056 u78 78)⟩,⟨⟨Z1027,Z5243,Z1027,Z1027⟩,⟨(R u7 Z1990 7),Z6299,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),Z7474,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4413⟩⟩,⟨⟨⟨Z267,Z4664,Z267,Z267⟩,⟨Z1226,(R (R Z5588 u100 100) u106 106),Z1226,Z1226⟩,⟨Z2243,Z6823,Z2243,Z2243⟩,⟨Z3505,Z7699,Z3505,Z3505⟩⟩,⟨⟨Z602,(R (R Z4999 u78 78) u100 100),Z602,Z602⟩,⟨Z1620,(R Z5675 u100 100),Z1620,Z1620⟩,⟨Z2482,(R Z6969 u52 52),Z2482,Z2482⟩,Z3763⟩,⟨⟨(R u65 Z854 65),(R Z5136 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1876,Z5794,Z1876,Z1876⟩,⟨(R u126 Z2812 126),Z7280,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4114 u78 78)⟩,⟨⟨Z1074,(R (R Z5271 u106 106) u114 114),Z1074,Z1074⟩,⟨Z2032,Z6611,Z2032,Z2032⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7508,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,Z4462⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4907 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 (R u27 Z1343 27) 28),(R Z5610 u106 106),(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨Z2310,Z6860,Z2310,Z2310⟩,⟨Z3585,Z7782,Z3585,Z3585⟩⟩,⟨⟨(R (R Z675 u10 10) u46 46),(R Z5034 u78 78),(R (R Z675 u10 10) u46 46),(R (R Z675 u10 10) u46 46)⟩,⟨(R u65 Z1695 65),(R (R Z5694 u100 100) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2544 121),(R Z7020 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3823⟩,⟨⟨Z966,Z5161,Z966,Z966⟩,⟨Z1920,(R Z5839 u114 114),Z1920,Z1920⟩,⟨Z2923,Z7347,Z2923,Z2923⟩,Z4178⟩,⟨⟨Z1105,(R Z5511 u106 106),Z1105,Z1105⟩,⟨Z2071,Z6748,Z2071,Z2071⟩,⟨Z3319,(R Z7576 u52 52),Z3319,Z3319⟩,(R Z4502 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4570 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1148 7),Z5535,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2161 u10 10) u46 46),(R Z6778 u119 119),(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,⟨Z3384,Z7619,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z342 7),(R Z4935 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1484,(R Z5639 u114 114),Z1484,Z1484⟩,⟨(R u126 Z2388 126),Z6902,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3665,(R Z7825 u52 52),Z3665,Z3665⟩⟩,⟨⟨(R u71 Z749 71),(R Z5103 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1773,(R Z5739 u114 114),Z1773,Z1773⟩,⟨Z2663,Z7207,Z2663,Z2663⟩,Z3866⟩,⟨⟨Z1006,(R Z5229 u114 114),Z1006,Z1006⟩,⟨Z1966,Z6007,Z1966,Z1966⟩,⟨(R u121 Z2957 121),Z7418,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4370⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4628 u114 114),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1210,Z5562,Z1210,Z1210⟩,⟨Z2226,(R Z6805 u119 119),Z2226,Z2226⟩,⟨Z3470,(R Z7665 u52 52),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z526 76),(R Z4986 u78 78),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1581,(R Z5661 u100 100),Z1581,Z1581⟩,⟨(R u127 Z2444 127),Z6946,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3718⟩,⟨⟨(R Z808 u78 78),(R Z5121 u114 114),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1820,(R Z5771 u106 106),Z1820,Z1820⟩,⟨(R Z2741 u54 54),Z7258,(R Z2741 u54 54),(R Z2741 u54 54)⟩,(R (R Z4074 u78 78) u100 100)⟩,⟨⟨Z1046,(R (R Z5248 u100 100) u106 106),Z1046,Z1046⟩,⟨(R u7 Z1996 7),Z6329,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3046 121),(R Z7478 u119 119),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4424 u100 100)⟩⟩,⟨⟨⟨Z289,(R Z4680 u114 114),Z289,Z289⟩,⟨Z1230,(R (R Z5592 u100 100) u114 114),Z1230,Z1230⟩,⟨Z2248,Z6831,Z2248,Z2248⟩,⟨Z3522,Z7708,Z3522,Z3522⟩⟩,⟨⟨Z611,(R Z5008 u78 78),Z611,Z611⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5680 u100 100),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2493,(R Z6980 u52 52),Z2493,Z2493⟩,Z3780⟩,⟨⟨Z880,(R Z5142 u114 114),Z880,Z880⟩,⟨Z1896,Z5800,Z1896,Z1896⟩,⟨Z2826,(R Z7288 u52 52),Z2826,Z2826⟩,Z4136⟩,⟨⟨Z1078,Z5283,Z1078,Z1078⟩,⟨Z2042,Z6659,Z2042,Z2042⟩,⟨(R u62 Z3183 62),(R Z7520 u52 52),(R u62 Z3183 62),(R u62 Z3183 62)⟩,(R (R Z4476 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z4914 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 (R u27 Z1349 27) 28),(R Z5614 u106 106),(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R Z2319 u46 46),Z6865,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3595,Z7798,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5043 u78 78) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),(R Z5699 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2551 121),(R Z7025 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3829⟩,⟨⟨Z970,Z5168,Z970,Z970⟩,⟨Z1924,Z5844,Z1924,Z1924⟩,⟨(R (R Z2929 u119 119) u128 128),(R Z7375 u52 52),(R (R Z2929 u119 119) u128 128),(R (R Z2929 u119 119) u128 128)⟩,(R Z4206 u100 100)⟩,⟨⟨Z1115,(R Z5515 u114 114),Z1115,Z1115⟩,⟨(R Z2078 u100 100),Z6753,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3331,Z7583,Z3331,Z3331⟩,Z4520⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4540,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1126 u94 94),(R (R Z5522 u100 100) u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2083,Z6759,Z2083,Z2083⟩,⟨Z3352,Z7599,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z331 71),(R Z4919 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 (R u27 Z1403 27) 28),Z5620,(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨Z2330,(R Z6872 u52 52),Z2330,Z2330⟩,⟨Z3613,Z7804,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z720 7),(R Z5052 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1723,(R Z5710 u106 106),Z1723,Z1723⟩,⟨Z2613,Z7174,Z2613,Z2613⟩,Z3837⟩,⟨⟨Z976,(R Z5178 u114 114),Z976,Z976⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5855 u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2938 57),Z7385,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4218⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4590,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5543 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2196,Z6787,Z2196,Z2196⟩,⟨Z3422,(R Z7625 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z363 71),(R Z4970 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5647,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2426 u63 63),Z6912,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3689,Z7834,Z3689,Z3689⟩⟩,⟨⟨(R Z779 u12 12),(R Z5109 u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1791,Z5750,Z1791,Z1791⟩,⟨Z2701,Z7221,Z2701,Z2701⟩,Z3876⟩,⟨⟨(R Z1017 u92 92),(R Z5235 u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1974,Z6207,Z1974,Z1974⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7455,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4384 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4644,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1219,(R Z5573 u114 114),Z1219,Z1219⟩,⟨Z2236,Z6811,Z2236,Z2236⟩,⟨Z3489,(R Z7672 u119 119),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z577 76),(R (R (R Z4992 u78 78) u100 100) u106 106),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u127 Z1594 127),(R (R Z5667 u100 100) u106 106),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2463,Z6955,Z2463,Z2463⟩,Z3738⟩,⟨⟨(R u65 Z840 65),(R Z5127 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1829,(R Z5779 u106 106),Z1829,Z1829⟩,⟨(R (R Z2767 u119 119) u125 125),Z7267,(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩,(R Z4088 u78 78)⟩,⟨⟨Z1054,(R Z5253 u100 100),Z1054,Z1054⟩,⟨(R u71 Z2012 71),Z6425,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3071,Z7494,Z3071,Z3071⟩,Z4440⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4698,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1235,(R Z5598 u106 106),Z1235,Z1235⟩,⟨Z2259,(R Z6837 u52 52),Z2259,Z2259⟩,⟨Z3545,Z7718,Z3545,Z3545⟩⟩,⟨⟨Z641,(R (R Z5018 u78 78) u106 106),Z641,Z641⟩,⟨Z1659,(R Z5685 u100 100),Z1659,Z1659⟩,⟨(R Z2504 u128 128),Z7003,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3787⟩,⟨⟨(R u90 Z895 90),(R (R Z5151 u106 106) u114 114),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1903,Z5812,Z1903,Z1903⟩,⟨Z2888,Z7320,Z2888,Z2888⟩,Z4154⟩,⟨⟨Z1087,(R Z5299 u114 114),Z1087,Z1087⟩,⟨Z2052,Z6716,Z2052,Z2052⟩,⟨(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),Z7546,(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩,(R Z4486 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4554 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1135 7),(R (R Z5526 u100 100) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2121 121),(R Z6763 u119 119),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3372,Z7607,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z335 7),(R Z4926 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1455,(R Z5626 u114 114),Z1455,Z1455⟩,⟨(R Z2342 u125 125),(R Z6877 u119 119),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3620,(R Z7813 u52 52),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z736 71),(R Z5061 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1760 u66 66) u100 100) u106 106),(R Z5714 u106 106),(R (R (R Z1760 u66 66) u100 100) u106 106),(R (R (R Z1760 u66 66) u100 100) u106 106)⟩,⟨(R Z2635 u52 52),Z7188,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3854⟩,⟨⟨(R u28 Z984 28),Z5185,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1953,Z5863,Z1953,Z1953⟩,⟨(R u57 Z2942 57),(R Z7393 u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4228⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4598 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1195,(R Z5548 u106 106),Z1195,Z1195⟩,⟨Z2213,Z6794,Z2213,Z2213⟩,⟨Z3443,Z7637,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z367 71),(R Z4977 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u62 Z1510 62),(R Z5654 u100 100),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u127 Z2433 127),Z6923,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3707,(R Z7840 u52 52),Z3707,Z3707⟩⟩,⟨⟨(R u76 Z790 76),Z5113,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1808,(R Z5758 u106 106),Z1808,Z1808⟩,⟨(R (R Z2715 u100 100) u114 114),Z7233,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z3881⟩,⟨⟨(R Z1022 u92 92),Z5240,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1981 7),Z6269,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),Z7468,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4404⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4656,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1223,Z5582,Z1223,Z1223⟩,⟨Z2240,(R Z6816 u52 52),Z2240,Z2240⟩,⟨Z3498,(R Z7680 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z590 76),(R (R (R Z4996 u78 78) u100 100) u114 114),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u28 Z1612 28),(R Z5672 u100 100),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6963,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3759⟩,⟨⟨(R u65 Z849 65),(R Z5131 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1839 u52 52),(R Z5786 u106 106),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 Z2800 126),Z7273,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R (R Z4100 u78 78) u114 114)⟩,⟨⟨Z1070,(R Z5262 u114 114),Z1070,Z1070⟩,⟨(R Z2024 u119 119),Z6497,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R (R Z3118 u122 122) u128 128),(R Z7500 u119 119),(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩,(R Z4448 u114 114)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z4722,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1279 121),Z5606,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2287 76),Z6857,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3581,(R Z7725 u52 52),Z3581,Z3581⟩⟩,⟨⟨(R Z651 u73 73),(R Z5025 u78 78),(R Z651 u73 73),(R Z651 u73 73)⟩,⟨(R u65 Z1689 65),(R Z5690 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),(R Z7014 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3805⟩,⟨⟨Z940,(R Z5155 u106 106),Z940,Z940⟩,⟨Z1911,Z5830,Z1911,Z1911⟩,⟨Z2916,Z7329,Z2916,Z2916⟩,(R Z4166 u114 114)⟩,⟨⟨(R Z1101 u54 54),Z5310,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2059,Z6725,Z2059,Z2059⟩,⟨(R u127 (R (R Z3263 u119 119) u125 125) 127),Z7570,(R u127 (R (R Z3263 u119 119) u125 125) 127),(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩,(R Z4494 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R Z4564 u106 106),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u7 Z1143 7),(R Z5530 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2138,Z6773,Z2138,Z2138⟩,⟨Z3378,Z7613,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z339 7),(R Z4932 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1470,Z5634,Z1470,Z1470⟩,⟨(R Z2347 u125 125),(R Z6882 u119 119),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3649,Z7819,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z745 71),Z5069,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R (R Z1764 u66 66) u100 100) u106 106) u114 114),Z5734,(R (R (R (R Z1764 u66 66) u100 100) u106 106) u114 114),(R (R (R (R Z1764 u66 66) u100 100) u106 106) u114 114)⟩,⟨(R Z2660 u119 119),Z7195,(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3861⟩,⟨⟨Z1000,Z5222,Z1000,Z1000⟩,⟨Z1962,Z5979,Z1962,Z1962⟩,⟨(R u57 Z2948 57),Z7411,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4244⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4616,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1205,Z5557,Z1205,Z1205⟩,⟨Z2222,Z6800,Z2222,Z2222⟩,⟨Z3452,Z7660,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z398 1),(R Z4982 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,(R Z5658 u100 100),Z1553,Z1553⟩,⟨(R u127 Z2439 127),Z6939,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3713⟩,⟨⟨(R u76 Z802 76),Z5118,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1816 u100 100),(R Z5766 u106 106),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2719,Z7242,Z2719,Z2719⟩,(R Z4068 u78 78)⟩,⟨⟨Z1030,Z5244,Z1030,Z1030⟩,⟨(R u7 Z1992 7),Z6305,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 (R u27 Z3033 27) 57),Z7475,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩,Z4414⟩⟩,⟨⟨⟨Z268,Z4666,Z268,Z268⟩,⟨Z1227,(R Z5589 u100 100),Z1227,Z1227⟩,⟨Z2244,Z6824,Z2244,Z2244⟩,⟨Z3517,Z7705,Z3517,Z3517⟩⟩,⟨⟨Z605,(R (R Z5000 u78 78) u100 100),Z605,Z605⟩,⟨(R u28 Z1623 28),(R Z5676 u100 100),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2485,Z6974,Z2485,Z2485⟩,Z3775⟩,⟨⟨(R u65 Z856 65),(R Z5138 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,(R Z5796 u114 114),Z1879,Z1879⟩,⟨(R u126 Z2813 126),(R Z7281 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4116 u78 78)⟩,⟨⟨Z1075,(R Z5273 u106 106),Z1075,Z1075⟩,⟨Z2033,Z6615,Z2033,Z2033⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7510 u52 52),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4470 u100 100)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4908 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 (R u27 Z1344 27) 28),(R (R Z5611 u106 106) u114 114),(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨Z2313,(R Z6861 u52 52),Z2313,Z2313⟩,⟨Z3589,Z7783,Z3589,Z3589⟩⟩,⟨⟨(R Z676 u46 46),(R Z5037 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u65 Z1698 65),(R (R Z5695 u100 100) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),Z7022,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3824⟩,⟨⟨(R Z967 u91 91),Z5162,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1921,(R Z5840 u114 114),Z1921,Z1921⟩,⟨(R (R Z2925 u119 119) u128 128),Z7364,(R (R Z2925 u119 119) u128 128),(R (R Z2925 u119 119) u128 128)⟩,Z4182⟩,⟨⟨Z1108,Z5512,Z1108,Z1108⟩,⟨Z2072,Z6749,Z2072,Z2072⟩,⟨Z3321,Z7580,Z3321,Z3321⟩,(R Z4506 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4576 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1158 71),(R Z5536 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2162 u10 10) u46 46),Z6779,(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,⟨Z3385,Z7620,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z343 7),(R Z4966 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1485,(R Z5640 u114 114),Z1485,Z1485⟩,⟨(R (R Z2396 u78 78) u106 106),Z6903,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3670,(R Z7828 u52 52),Z3670,Z3670⟩⟩,⟨⟨(R u71 Z751 71),Z5104,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1777,(R Z5740 u114 114),Z1777,Z1777⟩,⟨(R Z2664 u119 119),Z7208,(R Z2664 u119 119),(R Z2664 u119 119)⟩,Z3868⟩,⟨⟨Z1008,Z5230,Z1008,Z1008⟩,⟨Z1968,Z6053,Z1968,Z1968⟩,⟨(R u121 Z2961 121),(R Z7422 u119 119),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4372⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4636,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z1212,Z5564,Z1212,Z1212⟩,⟨Z2230,Z6806,Z2230,Z2230⟩,⟨Z3471,(R Z7666 u119 119),Z3471,Z3471⟩⟩,⟨⟨(R (R Z545 u73 73) u91 91),(R Z4987 u78 78),(R (R Z545 u73 73) u91 91),(R (R Z545 u73 73) u91 91)⟩,⟨Z1582,(R (R Z5663 u100 100) u106 106),Z1582,Z1582⟩,⟨(R u127 Z2446 127),Z6951,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3722⟩,⟨⟨(R u1 Z814 1),Z5122,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,(R Z5772 u106 106),Z1822,Z1822⟩,⟨(R Z2744 u54 54),Z7259,(R Z2744 u54 54),(R Z2744 u54 54)⟩,(R Z4080 u78 78)⟩,⟨⟨Z1047,(R Z5249 u100 100),Z1047,Z1047⟩,⟨(R u7 Z1997 7),Z6331,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3047 121),(R Z7484 u52 52),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4428⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u78 78),(R Z4682 u114 114),(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨Z1231,(R Z5593 u100 100),Z1231,Z1231⟩,⟨Z2250,Z6832,Z2250,Z2250⟩,⟨Z3524,Z7712,Z3524,Z3524⟩⟩,⟨⟨Z620,(R Z5010 u78 78),Z620,Z620⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5681 u100 100) u114 114),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2495,Z6986,Z2495,Z2495⟩,Z3782⟩,⟨⟨(R Z885 u26 26),Z5145,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1898,(R Z5803 u114 114),Z1898,Z1898⟩,⟨Z2831,Z7294,Z2831,Z2831⟩,Z4138⟩,⟨⟨Z1079,Z5290,Z1079,Z1079⟩,⟨Z2044,Z6675,Z2044,Z2044⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z7533,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,(R Z4478 u100 100)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R (R Z4915 u78 78) u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u28 (R u27 Z1351 27) 28),(R Z5615 u106 106),(R u28 (R u27 Z1351 27) 28),(R u28 (R u27 Z1351 27) 28)⟩,⟨(R Z2320 u46 46),(R Z6867 u52 52),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3596,Z7799,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5044 u78 78) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),(R Z5700 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z7026 u119 119),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3830⟩,⟨⟨Z971,Z5170,Z971,Z971⟩,⟨Z1925,Z5845,Z1925,Z1925⟩,⟨(R Z2930 u128 128),Z7377,(R Z2930 u128 128),(R Z2930 u128 128)⟩,(R Z4208 u100 100)⟩,⟨⟨Z1118,Z5516,Z1118,Z1118⟩,⟨(R Z2079 u100 100),Z6755,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3335,Z7584,Z3335,Z3335⟩,Z4524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4542,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1127 u94 94),(R Z5523 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2086 57),Z6760,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3353,Z7601,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z332 71),(R Z4923 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 (R (R Z1420 u12 12) u26 26) 28),Z5621,(R u28 (R (R Z1420 u12 12) u26 26) 28),(R u28 (R (R Z1420 u12 12) u26 26) 28)⟩,⟨Z2332,(R Z6873 u119 119),Z2332,Z2332⟩,⟨Z3614,(R Z7806 u52 52),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z723 7),(R Z5054 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,(R (R Z5711 u106 106) u114 114),Z1724,Z1724⟩,⟨Z2630,Z7175,Z2630,Z2630⟩,Z3839⟩,⟨⟨(R u28 Z978 28),(R Z5180 u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5857 u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),(R Z7386 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4220⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4592,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5544 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,Z6788,Z2207,Z2207⟩,⟨Z3424,(R Z7626 u119 119),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4973 u78 78) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5648,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2429,(R Z6915 u52 52),Z2429,Z2429⟩,⟨Z3690,(R Z7835 u52 52),Z3690,Z3690⟩⟩,⟨⟨(R Z780 u12 12),Z5110,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1802,(R Z5753 u106 106),Z1802,Z1802⟩,⟨Z2710,Z7223,Z2710,Z2710⟩,Z3877⟩,⟨⟨(R Z1018 u92 92),Z5236,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1975,Z6219,Z1975,Z1975⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7461,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4388⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4650 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1220,(R Z5575 u114 114),Z1220,Z1220⟩,⟨Z2237,Z6812,Z2237,Z2237⟩,⟨Z3491,Z7673,Z3491,Z3491⟩⟩,⟨⟨(R u76 (R u74 Z583 74) 76),(R (R Z4993 u78 78) u100 100),(R u76 (R u74 Z583 74) 76),(R u76 (R u74 Z583 74) 76)⟩,⟨(R u127 Z1595 127),(R (R Z5668 u100 100) u106 106),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2472,(R Z6957 u52 52),Z2472,Z2472⟩,Z3739⟩,⟨⟨(R u65 Z843 65),(R (R Z5128 u100 100) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1831,(R Z5781 u106 106),Z1831,Z1831⟩,⟨(R (R Z2769 u119 119) u125 125),Z7268,(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩,(R Z4092 u78 78)⟩,⟨⟨Z1058,(R Z5254 u100 100),Z1058,Z1058⟩,⟨(R u71 Z2016 71),Z6427,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u28 Z3081 28),Z7495,(R u28 Z3081 28),(R u28 Z3081 28)⟩,Z4442⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4704,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5601,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2274,Z6850,Z2274,Z2274⟩,⟨Z3546,Z7719,Z3546,Z3546⟩⟩,⟨⟨(R (R Z646 u73 73) u78 78),(R (R Z5019 u78 78) u106 106),(R (R Z646 u73 73) u78 78),(R (R Z646 u73 73) u78 78)⟩,⟨(R u1 Z1663 1),(R (R Z5687 u100 100) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2505 u128 128),Z7010,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3789⟩,⟨⟨(R u90 Z901 90),(R Z5152 u106 106),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1905,Z5814,Z1905,Z1905⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7324,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4158⟩,⟨⟨Z1088,(R Z5301 u114 114),Z1088,Z1088⟩,⟨Z2053,Z6718,Z2053,Z2053⟩,⟨(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),Z7552,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩,(R Z4488 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4556 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1137 7),(R Z5527 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2123 121),Z6764,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3373,Z7608,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4927 u78 78) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1461,Z5630,Z1461,Z1461⟩,⟨(R Z2344 u125 125),(R Z6879 u52 52),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3642,(R Z7815 u52 52),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z739 71),(R Z5063 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1761 u66 66) u100 100) u114 114),(R Z5715 u106 106),(R (R (R Z1761 u66 66) u100 100) u114 114),(R (R (R Z1761 u66 66) u100 100) u114 114)⟩,⟨(R Z2637 u52 52),Z7189,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3858⟩,⟨⟨(R u28 Z987 28),Z5187,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1954,Z5864,Z1954,Z1954⟩,⟨(R u57 Z2943 57),Z7398,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4232 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4602,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1197,(R Z5549 u106 106),Z1197,Z1197⟩,⟨Z2216,Z6795,Z2216,Z2216⟩,⟨Z3446,Z7639,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4979 u78 78) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u62 Z1515 62),(R Z5655 u100 100),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u127 Z2435 127),Z6924,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3708,(R Z7844 u52 52),Z3708,Z3708⟩⟩,⟨⟨(R u76 Z791 76),(R Z5115 u100 100),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1813 u100 100),(R Z5759 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2716 u100 100) u114 114),Z7234,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,(R Z4050 u78 78)⟩,⟨⟨Z1023,(R Z5241 u114 114),Z1023,Z1023⟩,⟨(R u7 Z1986 7),Z6271,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3021 57),Z7469,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4408⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4660,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1224,Z5584,Z1224,Z1224⟩,⟨Z2241,(R Z6817 u119 119),Z2241,Z2241⟩,⟨Z3500,(R Z7683 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R Z4997 u78 78) u100 100),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1614,(R Z5673 u100 100),Z1614,Z1614⟩,⟨(R (R Z2480 u46 46) u64 64),Z6965,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3760⟩,⟨⟨(R u65 Z851 65),(R (R Z5132 u100 100) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z5789,Z1871,Z1871⟩,⟨(R u126 Z2806 126),Z7278,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4108 u78 78)⟩,⟨⟨Z1072,Z5266,Z1072,Z1072⟩,⟨Z2030,Z6603,Z2030,Z2030⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7504,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,Z4450⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4724,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R Z5608 u106 106),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R (R Z2289 u100 100) u106 106),Z6858,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3582,(R Z7728 u52 52),Z3582,Z3582⟩⟩,⟨⟨Z654,(R Z5026 u78 78),Z654,Z654⟩,⟨(R u65 Z1692 65),(R Z5691 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z7016,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3806⟩,⟨⟨Z950,Z5158,Z950,Z950⟩,⟨Z1914,Z5833,Z1914,Z1914⟩,⟨Z2917,Z7332,Z2917,Z2917⟩,Z4170⟩,⟨⟨(R Z1102 u54 54),(R Z5509 u100 100),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2064,Z6726,Z2064,Z2064⟩,⟨Z3317,Z7572,Z3317,Z3317⟩,(R Z4498 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4566 u106 106) u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1145 7),(R Z5532 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2157 u46 46),Z6774,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3380,Z7614,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z340 7),(R Z4933 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1471,Z5636,Z1471,Z1471⟩,⟨(R u126 Z2377 126),(R (R Z6883 u52 52) u119 119),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3653,(R Z7821 u52 52),Z3653,Z3653⟩⟩,⟨⟨(R u71 Z746 71),Z5071,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,Z5736,Z1765,Z1765⟩,⟨(R Z2661 u119 119),Z7196,(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3862⟩,⟨⟨Z1002,(R Z5223 u100 100),Z1002,Z1002⟩,⟨Z1963,Z5999,Z1963,Z1963⟩,⟨(R u121 Z2955 121),Z7415,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4246⟩⟩,⟨⟨⟨Z164,Z4622,Z164,Z164⟩,⟨Z1207,Z5559,Z1207,Z1207⟩,⟨Z2223,Z6801,Z2223,Z2223⟩,⟨Z3458,Z7661,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z405 1),(R Z4984 u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u27 Z1554 27),(R Z5659 u100 100),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u127 Z2441 127),Z6940,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3715⟩,⟨⟨(R u76 Z803 76),Z5119,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1817,(R (R Z5768 u106 106) u114 114),Z1817,Z1817⟩,⟨Z2735,(R Z7246 u52 52),Z2735,Z2735⟩,(R Z4070 u78 78)⟩,⟨⟨Z1032,Z5245,Z1032,Z1032⟩,⟨(R u7 Z1993 7),Z6307,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 (R u27 Z3034 27) 57),Z7476,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩,Z4416⟩⟩,⟨⟨⟨Z269,Z4668,Z269,Z269⟩,⟨Z1228,(R Z5590 u100 100),Z1228,Z1228⟩,⟨Z2245,(R Z6827 u52 52),Z2245,Z2245⟩,⟨Z3519,Z7706,Z3519,Z3519⟩⟩,⟨⟨Z606,(R Z5003 u78 78),Z606,Z606⟩,⟨(R Z1630 u64 64),(R Z5677 u100 100),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2489,Z6976,Z2489,Z2489⟩,Z3776⟩,⟨⟨Z864,Z5139,Z864,Z864⟩,⟨Z1893,Z5798,Z1893,Z1893⟩,⟨(R u126 Z2818 126),Z7283,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4124⟩,⟨⟨Z1076,(R Z5275 u106 106),Z1076,Z1076⟩,⟨Z2038,(R Z6623 u52 52),Z2038,Z2038⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7517,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4472 u100 100)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z4909 u78 78) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 (R u27 Z1346 27) 28),(R Z5612 u106 106),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R Z2316 u46 46),(R Z6862 u119 119),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3593,(R Z7785 u52 52),Z3593,Z3593⟩⟩,⟨⟨(R (R Z678 u10 10) u46 46),(R Z5040 u78 78),(R (R Z678 u10 10) u46 46),(R (R Z678 u10 10) u46 46)⟩,⟨(R u65 Z1700 65),(R (R Z5696 u100 100) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),Z7023,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3827⟩,⟨⟨(R Z968 u91 91),Z5163,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1922,(R Z5841 u114 114),Z1922,Z1922⟩,⟨(R (R Z2926 u119 119) u128 128),Z7371,(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩,Z4184⟩,⟨⟨Z1109,Z5513,Z1109,Z1109⟩,⟨Z2076,Z6750,Z2076,Z2076⟩,⟨Z3326,Z7581,Z3326,Z3326⟩,(R Z4508 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4578 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1161 71),Z5539,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2189,Z6780,Z2189,Z2189⟩,⟨Z3386,(R Z7621 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4967 u78 78) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1487,(R Z5641 u114 114),Z1487,Z1487⟩,⟨Z2401,Z6905,Z2401,Z2401⟩,⟨Z3675,(R Z7830 u52 52),Z3675,Z3675⟩⟩,⟨⟨Z758,(R Z5105 u106 106),Z758,Z758⟩,⟨Z1782,(R Z5741 u114 114),Z1782,Z1782⟩,⟨(R Z2665 u119 119),Z7209,(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3873⟩,⟨⟨Z1009,Z5231,Z1009,Z1009⟩,⟨Z1971,Z6077,Z1971,Z1971⟩,⟨(R u121 Z2962 121),Z7428,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4374 u100 100)⟩⟩,⟨⟨⟨Z194,Z4638,Z194,Z194⟩,⟨Z1213,(R Z5566 u114 114),Z1213,Z1213⟩,⟨Z2232,Z6807,Z2232,Z2232⟩,⟨Z3472,Z7667,Z3472,Z3472⟩⟩,⟨⟨(R u76 (R u74 Z573 74) 76),(R Z4988 u78 78),(R u76 (R u74 Z573 74) 76),(R u76 (R u74 Z573 74) 76)⟩,⟨(R u127 Z1583 127),(R (R Z5664 u100 100) u106 106),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2449,Z6952,Z2449,Z2449⟩,Z3733⟩,⟨⟨(R u1 Z817 1),Z5123,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1823,(R (R Z5775 u106 106) u114 114),Z1823,Z1823⟩,⟨Z2752,Z7261,Z2752,Z2752⟩,(R (R Z4082 u78 78) u106 106)⟩,⟨⟨Z1049,(R Z5250 u100 100),Z1049,Z1049⟩,⟨Z1998,(R Z6347 u119 119),Z1998,Z1998⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7489,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,(R Z4430 u106 106)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u78 78),(R Z4686 u114 114),(R (R Z295 u66 66) u78 78),(R (R Z295 u66 66) u78 78)⟩,⟨Z1232,(R Z5594 u100 100),Z1232,Z1232⟩,⟨Z2253,Z6833,Z2253,Z2253⟩,⟨Z3528,Z7713,Z3528,Z3528⟩⟩,⟨⟨Z621,(R (R (R Z5015 u78 78) u106 106) u114 114),Z621,Z621⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5682 u100 100),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2498,Z6987,Z2498,Z2498⟩,Z3783⟩,⟨⟨(R Z888 u26 26),Z5146,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1899,(R Z5805 u114 114),Z1899,Z1899⟩,⟨Z2848,Z7301,Z2848,Z2848⟩,(R Z4142 u100 100)⟩,⟨⟨Z1081,Z5293,Z1081,Z1081⟩,⟨Z2046,(R Z6695 u52 52),Z2046,Z2046⟩,⟨(R u126 Z3207 126),Z7539,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4480 u100 100)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4916 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u27 Z1358 27),Z5617,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2322,(R Z6868 u119 119),Z2322,Z2322⟩,⟨Z3606,Z7800,Z3606,Z3606⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5045 u78 78) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1706,(R Z5702 u100 100),Z1706,Z1706⟩,⟨(R (R Z2582 u52 52) u54 54),Z7027,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3831⟩,⟨⟨(R u28 Z972 28),Z5174,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1928,Z5847,Z1928,Z1928⟩,⟨(R u57 Z2933 57),(R Z7381 u52 52),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4212⟩,⟨⟨Z1121,Z5517,Z1121,Z1121⟩,⟨Z2080,Z6756,Z2080,Z2080⟩,⟨Z3337,(R Z7586 u52 52),Z3337,Z3337⟩,Z4528⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28372 ok28372)
