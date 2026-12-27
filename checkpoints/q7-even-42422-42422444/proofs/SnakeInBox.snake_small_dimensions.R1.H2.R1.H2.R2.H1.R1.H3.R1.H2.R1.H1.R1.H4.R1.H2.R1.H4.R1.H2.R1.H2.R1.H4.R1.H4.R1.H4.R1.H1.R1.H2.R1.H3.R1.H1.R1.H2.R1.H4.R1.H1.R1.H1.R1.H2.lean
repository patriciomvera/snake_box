import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s22946 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 117658213859356) (lf 90117) (lf 90117)) (node (lf 1351106279510409228) (lf 8634103170363527299168) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 66526963769431) (lf 141304358756543)) (node (node (lf 81605370723245044590002182) (lf 8486457131592242069548) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915996881045) (lf 7969759128750899150860) (lf 103915996881045) (lf 103915996881045)) (lf 7181492323) (lf 3547567)) (node (node (lf 14563860629) (lf 128655343566906) (lf 14563860629) (lf 14563860629)) (lf 55531042021443) (lf 1062978719843958954) (lf 3391869)) (node (node (lf 11476967587) (lf 8634031101774372962380) (lf 11476967587) (lf 11476967587)) (lf 13893198023) (lf 679987) (lf 15436144742))) (node (node (node (lf 1597587) (lf 8412670146501176623132) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 9150639028225121796196) (lf 1433647) (lf 1433647)) (lf 14967005339) (lf 3187075)) (node (node (lf 5436088337) (lf 116560312827956) (lf 5436088337) (lf 5436088337)) (node (lf 135252682260630) (lf 7453250307880231714852) (lf 135252682260630) (lf 135252682260630)) (lf 13134604253569890156580) (lf 3473749)) (node (node (lf 837756402579759250) (lf 116561923440716) (lf 837756402579759250) (lf 837756402579759250)) (lf 125907840311429) (lf 69826572574823) (lf 123154362793995)) (node (node (lf 125905692565667) (lf 8634112166567665778764) (lf 125905692565667) (lf 125905692565667)) (lf 1745107) (lf 958549) (lf 1008922873824018516))) (node (node (node (lf 319495) (lf 8634103132980131954716) (lf 319495) (lf 319495)) (node (lf 16040583343) (lf 1103486372243030036) (lf 16040583343) (lf 16040583343)) (lf 69825364418639) (lf 3375389)) (node (node (lf 14161240211) (lf 9371864822732938641460) (lf 14161240211) (lf 14161240211)) (node (lf 846779546229620890) (lf 1071978764487688286) (lf 846779546229620890) (lf 846779546229620890)) (lf 61029808136231) (lf 3506533)) (node (node (lf 1302559) (lf 139652204838996) (lf 1302559) (lf 1302559)) (lf 1622212) (lf 131407411994799) (lf 1008900880973791243)) (node (node (lf 11745419427) (lf 9150593983432754987092) (lf 11745419427) (lf 11745419427)) (lf 102762974708232082422267924) (lf 2040055) (lf 1080989263955099748))) (node (node (node (lf 95118293082253) (lf 112161729380396) (lf 95118293082253) (lf 95118293082253)) (node (lf 11289668610479358230546) (lf 6272568601973985820684) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 9371954918370892693662) (lf 3326257)) (node (node (lf 99516339626117) (lf 8634103146174271488052) (lf 99516339626117) (lf 99516339626117)) (lf 17114325151) (lf 66528037642343) (lf 3441009)) (node (node (lf 1318945) (lf 131956697071716) (lf 1318945) (lf 1318945)) (lf 51132727140427) (lf 1657386792661942320) (lf 12483354682)) (node (node (lf 129204361715875) (lf 8486511197877514797142) (lf 129204361715875) (lf 129204361715875)) (lf 103367511432038939215151174) (lf 140754200461528) (lf 9150359765465805717532)))) (node (node (node (node (lf 286731) (lf 128653330300956) (lf 286731) (lf 286731)) (node (lf 103915460059301) (lf 8634112177562782056544) (lf 103915460059301) (lf 103915460059301)) (lf 14564384981) (lf 1153061708850118846)) (node (node (lf 1695889) (lf 9150548925446248644652) (lf 1695889) (lf 1695889)) (node (lf 1098981675319459988) (lf 7969786150348663422988) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 15369789603) (lf 3227975)) (node (node (lf 118757994446996) (lf 9150503897146556252218) (lf 118757994446996) (lf 118757994446996)) (lf 13758931139) (lf 15906726093) (lf 3506557)) (node (node (lf 12013854883) (lf 8486466156383682871372) (lf 12013854883) (lf 12013854883)) (lf 16040714439) (lf 2007251) (lf 16107044871))) (node (node (node (lf 4630585349) (lf 9150539909450900865052) (lf 4630585349) (lf 4630585349)) (node (lf 7449468971) (lf 9150639029324633423974) (lf 7449468971) (lf 7449468971)) (lf 14899888282) (lf 3482023)) (node (node (lf 11879587985) (lf 126455917625396) (lf 11879587985) (lf 11879587985)) (node (lf 1531963) (lf 8191246172719034187814) (lf 1531963) (lf 1531963)) (lf 125909316706469) (lf 3408215)) (node (node (lf 10478164982626875768844) (lf 126457528238156) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 12027736546106338197510) (lf 69826438324271) (lf 10470088732)) (node (node (lf 12148056197) (lf 9150639015030982262860) (lf 12148056197) (lf 12148056197)) (lf 14430134467) (lf 2007253) (lf 1080980467862077524))) (node (node (node (lf 1630343) (lf 8634112140179386712092) (lf 1630343) (lf 1630343)) (node (lf 11879702701) (lf 1103512760522489876) (lf 11879702701) (lf 11879702701)) (lf 17114603743) (lf 3277089)) (node (node (lf 46732801187861) (lf 8634031088580233429044) (lf 46732801187861) (lf 46732801187861)) (lf 12685058221) (lf 127008828350631) (lf 3424615)) (node (node (lf 6375858207) (lf 128657222615126) (lf 6375858207) (lf 6375858207)) (lf 1663051) (lf 140203773452463) (lf 1080958476085461003)) (node (node (lf 11812520100) (lf 9371972926716181774420) (lf 11812520100) (lf 11812520100)) (lf 119311307415701) (lf 16577781975) (lf 1053968765702455398))) (node (node (node (lf 112710479093893) (lf 125355869110316) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170899) (lf 7453178237092054122508) (lf 12148170899) (lf 12148170899)) (lf 53332287299617) (lf 3424565)) (node (node (lf 1237015) (lf 8855473082258443518004) (lf 1237015) (lf 1237015)) (lf 13356277955) (lf 1630363545429098538) (lf 3391859)) (node (node (lf 10805829789) (lf 131956831289446) (lf 10805829789) (lf 10805829789)) (lf 12249052438445024641036) (lf 140753663541484) (lf 13690830859)) (node (node (lf 1053937981860438178) (lf 8486529212276024311894) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 122610110881991) (lf 2105533) (lf 7896017197248293535772)))) (node (node (node (node (lf 1106053) (lf 7822338307344378200092) (lf 1106053) (lf 1106053)) (node (lf 130303739125901) (lf 8855491120846208843872) (lf 130303739125901) (lf 130303739125901)) (lf 1777879) (lf 17249067257)) (node (node (lf 1433759) (lf 8634103141776224976940) (lf 1433759) (lf 1433759)) (node (lf 12819161239) (lf 972854492306014220) (lf 12819161239) (lf 12819161239)) (lf 15772442819) (lf 3440973)) (node (node (lf 1269787) (lf 9150539925943575281722) (lf 1269787) (lf 1269787)) (lf 125907840311491) (lf 16175177901) (lf 3408255)) (node (node (lf 8338730055520019054755) (lf 8486511192379956658252) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12396716473473078771728) (lf 2023603) (lf 16644104312))) (node (node (node (lf 11074117765) (lf 8855401011470265925660) (lf 11074117765) (lf 11074117765)) (node (lf 11879702695) (lf 9150666053121420951658) (lf 11879702695) (lf 11879702695)) (lf 6510321741) (lf 3260681)) (node (node (lf 10134659219) (lf 139650057355316) (lf 10134659219) (lf 10134659219)) (node (lf 1414162721943142426) (lf 7969786166841337839658) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 9003074083391570215076) (lf 3408225)) (node (node (lf 88521223348365) (lf 139651667968076) (lf 88521223348365) (lf 88521223348365)) (lf 14430101703) (lf 132507192090799) (lf 1026906483658555403)) (node (node (lf 8412526040113556504708) (lf 8486466160781729382484) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1744981) (lf 8121147495) (lf 1117009263874179083))) (node (node (node (lf 221195) (lf 9371999917527620468764) (lf 221195) (lf 221195)) (node (lf 16174686381) (lf 134706147213416) (lf 16174686381) (lf 16174686381)) (lf 140202833862815) (lf 3244331)) (node (node (lf 99516339626131) (lf 8634040095779488186420) (lf 99516339626131) (lf 99516339626131)) (lf 1564735) (lf 1108016365720846534) (lf 3391851)) (node (node (lf 14966595743) (lf 125359358771296) (lf 14966595743) (lf 14966595743)) (lf 15772262603) (lf 9372026984762365821102) (lf 954862086109429812)) (node (node (lf 1441956) (lf 9371981933915436531796) (lf 1441956) (lf 1441956)) (lf 1098995421161226388) (lf 8121147497) (lf 1080992560946429963))) (node (node (node (lf 918820095555379332) (lf 139649520484396) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12550824099) (lf 7453223273088327909388) (lf 12550824099) (lf 12550824099)) (lf 140752589668568) (lf 3211577)) (node (node (lf 14429642899) (lf 9150666023434607001652) (lf 14429642899) (lf 14429642899)) (lf 13624729795) (lf 130307900137643) (lf 3408249)) (node (node (lf 15100813469) (lf 136355146301546) (lf 15100813469) (lf 15100813469)) (lf 129756131049612) (lf 140753663541424) (lf 14362402902)) (node (node (lf 1417261) (lf 9371972927815693402198) (lf 1417261) (lf 1417261)) (lf 8191327264458147414166) (lf 140753864851644) (lf 9371756723147742019612)))) (node (node (node (node (lf 1204359) (lf 8633995046589074866204) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488486564) (lf 9372026976508780085344) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 16711885013) (lf 17249018081)) (node (node (lf 1140957193) (lf 9150638997438796218412) (lf 1140957193) (lf 1140957193)) (node (lf 104465551376534) (lf 891795196571336726) (lf 104465551376534) (lf 104465551376534)) (lf 57731139264581) (lf 3342673)) (node (node (lf 12550643867) (lf 9150611983537613340730) (lf 12550643867) (lf 12550643867)) (lf 15369674949) (lf 8855504637150434525356) (lf 85770966892555)) (node (node (lf 10773132750418740527108) (lf 8634103159368411021388) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 5704933395) (lf 1108019663920054450) (lf 1026932871938015243))) (node (node (node (lf 13221798021) (lf 8634085118581622439964) (lf 13221798021) (lf 13221798021)) (node (lf 12819226795) (lf 1103464382010146836) (lf 12819226795) (lf 12819226795)) (lf 6241755165) (lf 3244303)) (node (node (lf 10403111059) (lf 8486421107193269551156) (lf 10403111059) (lf 10403111059)) (node (lf 105015911211163) (lf 972886378143219782) (lf 105015911211163) (lf 105015911211163)) (lf 57731273482311) (lf 3375461)) (node (node (lf 846764701413228692) (lf 126458065109076) (lf 846764701413228692) (lf 846764701413228692)) (lf 127008023109831) (lf 140203907735759) (lf 11543830572)) (node (node (lf 1368227) (lf 8412724220483030745172) (lf 1368227) (lf 1368227)) (lf 51133264076821) (lf 7986798679) (lf 1026943867054456843))) (node (node (node (lf 42333143932933) (lf 7822230229749414133804) (lf 42333143932933) (lf 42333143932933)) (node (lf 1466419) (lf 909820588183601160) (lf 1466419) (lf 1466419)) (lf 17114587343) (lf 3457325)) (node (node (lf 14295474325) (lf 8412724202890844700724) (lf 14295474325) (lf 14295474325)) (lf 12819325103) (lf 1108016365720617126) (lf 3539307)) (node (node (lf 12819095703) (lf 136354475212896) (lf 12819095703) (lf 12819095703)) (lf 15772246211) (lf 62129856913489) (lf 1080962875676033076)) (node (node (lf 102816082665643) (lf 9150666041026793046100) (lf 102816082665643) (lf 102816082665643)) (lf 48934106587207) (lf 1153058410315284696) (lf 7527046286976412385308))) (node (node (node (lf 139275) (lf 8633995055385167888428) (lf 139275) (lf 139275)) (node (lf 3557187605) (lf 7231889365801174908940) (lf 3557187605) (lf 3557187605)) (lf 140752589619360) (lf 3473723)) (node (node (lf 10671546515) (lf 117660227125306) (lf 10671546515) (lf 10671546515)) (lf 15235375299) (lf 129207851638955) (lf 3506553)) (node (node (lf 2617548835) (lf 139654620758136) (lf 2617548835) (lf 2617548835)) (lf 7449747535) (lf 974931) (lf 15301640199)) (node (node (lf 26941055082509) (lf 9150639020528540401750) (lf 26941055082509) (lf 26941055082509)) (lf 9076798001593970114710) (lf 1720444884563509310) (lf 8633913981795782049820))))) (node (node (node (node (node (lf 286725) (lf 123155772080156) (lf 286725) (lf 286725)) (node (lf 97318390292645) (lf 8855464099248444571744) (lf 97318390292645) (lf 97318390292645)) (lf 66526963769429) (lf 140204310388927)) (node (node (lf 1187975) (lf 9150539918246993887276) (lf 1187975) (lf 1187975)) (node (lf 1098981675319574692) (lf 8191120057635816423436) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 15504023779) (lf 3178821)) (node (node (lf 14563942551) (lf 131953878499386) (lf 14563942551) (lf 14563942551)) (lf 55531042086981) (lf 1071985919098699946) (lf 3416479)) (node (node (lf 12013838499) (lf 8855392030659290234956) (lf 12013838499) (lf 12013838499)) (lf 14966972619) (lf 13651122103079349665842) (lf 15435874315))) (node (node (node (lf 1597603) (lf 8486457122796149047324) (lf 1597603) (lf 1597603)) (node (lf 3288719399) (lf 9150666049822886068324) (lf 3288719399) (lf 3288719399)) (lf 14966939803) (lf 3260675)) (node (node (lf 5436219409) (lf 117659824472116) (lf 5436219409) (lf 5436219409)) (node (lf 1107989973884518550) (lf 7969759141945038684196) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 13134604255219358924836) (lf 3490133)) (node (node (lf 1286173) (lf 117661435084876) (lf 1286173) (lf 1286173)) (lf 8412670172895966150788) (lf 62129856897103) (lf 125353386082315)) (node (node (lf 12148121765) (lf 8855473095452583051340) (lf 12148121765) (lf 12148121765)) (lf 14295916739) (lf 958517) (lf 1026937272333533268))) (node (node (node (lf 581639) (lf 8855464061865049227292) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 1103490770289606676) (lf 1450033) (lf 1450033)) (lf 69825364418591) (lf 3440925)) (node (node (lf 7748434236364146507923) (lf 8265096207105371308084) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685107381) (lf 108203214782563847118798918) (lf 3539301)) (node (node (lf 2214846491) (lf 123159664394326) (lf 2214846491) (lf 2214846491)) (lf 14497136836) (lf 140203773485263) (lf 1026915279751708683)) (node (node (lf 15503581351) (lf 8486529211176512684116) (lf 15503581351) (lf 15503581351)) (lf 102762974726246480931749908) (lf 17114783975) (lf 1080989262411497483))) (node (node (node (lf 112710479126669) (lf 116559775957036) (lf 112710479126669) (lf 112710479126669)) (node (lf 1482931) (lf 6125012663782550487052) (lf 1482931) (lf 1482931)) (lf 53332690018385) (lf 3277107)) (node (node (lf 117108525670533) (lf 8855464075059188760628) (lf 117108525670533) (lf 117108525670533)) (lf 1144019321196232862) (lf 66528037642341) (lf 3457393)) (node (node (lf 53328528793629) (lf 136354743648356) (lf 53328528793629) (lf 53328528793629)) (lf 51132727140421) (lf 1657386792259289136) (lf 12482723851)) (node (node (lf 129205167055019) (lf 8634085150467459645526) (lf 129205167055019) (lf 129205167055019)) (lf 103367511432038939215151126) (lf 25502318684) (lf 9371720694350722990108)))) (node (node (node (node (lf 548875) (lf 131951865233436) (lf 548875) (lf 548875)) (node (lf 95119232770189) (lf 8855473106447699329120) (lf 95119232770189) (lf 95119232770189)) (lf 15101272279) (lf 1153061708849987774)) (node (node (lf 1302663) (lf 9150593961442522431532) (lf 1302663) (lf 1302663)) (node (lf 12819259559) (lf 7453367388276404027404) (lf 12819259559) (lf 12819259559)) (lf 15772475619) (lf 3260743)) (node (node (lf 14496743572) (lf 8265096210403906191418) (lf 14496743572) (lf 14496743572)) (lf 14295802051) (lf 15906726061) (lf 3539325)) (node (node (lf 15235080355) (lf 8855401037858544992332) (lf 15235080355) (lf 15235080355)) (lf 16040845519) (lf 2007219) (lf 16107233392))) (node (node (node (lf 4630683653) (lf 8412679153700431380508) (lf 4630683653) (lf 4630683653)) (node (lf 4228243495) (lf 9150666050922397696102) (lf 4228243495) (lf 4228243495)) (lf 14899822746) (lf 3514795)) (node (node (lf 96767761850508) (lf 128654940913716) (lf 96767761850508) (lf 96767761850508)) (node (lf 34638576115755) (lf 972868785957175334) (lf 34638576115755) (lf 34638576115755)) (lf 1099008066820260036) (lf 3424599)) (node (node (lf 88521223397525) (lf 128656551526476) (lf 88521223397525) (lf 88521223397525)) (lf 13893165251) (lf 132507192090855) (lf 10469212171)) (node (node (lf 15369412773) (lf 9150666036628746534988) (lf 15369412773) (lf 15369412773)) (lf 14430134419) (lf 2007221) (lf 1080980466318344203))) (node (node (node (lf 1188959098322862084) (lf 8855473069064303984668) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 132503030849709) (lf 134701986414640) (lf 132503030849709) (lf 132503030849709)) (lf 15101321375) (lf 3227941)) (node (node (lf 10537312403) (lf 8855392017465150701620) (lf 10537312403) (lf 10537312403)) (lf 12685058205) (lf 135805726941383) (lf 3457383)) (node (node (lf 10805829787) (lf 131955757547606) (lf 10805829787) (lf 10805829787)) (lf 13893214411) (lf 9372026984762366017742) (lf 1144008871808172039)) (node (node (lf 11812520100) (lf 8634112170965712289876) (lf 11812520100) (lf 11812520100)) (lf 1098997070630109380) (lf 2023655) (lf 1080990363466727526))) (node (node (node (lf 112711552835717) (lf 126455380754476) (lf 112711552835717) (lf 112711552835717)) (node (lf 1532083) (lf 8781343810401557757964) (lf 1532083) (lf 1532083)) (lf 12986944728738600517712) (lf 3473717)) (node (node (lf 1252017190627065862) (lf 9150620987438333214772) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 13624713411) (lf 1630363545428901930) (lf 3506547)) (node (node (lf 123705863954589) (lf 136354877866086) (lf 123705863954589) (lf 123705863954589)) (lf 112713566560397) (lf 1153054011731837104) (lf 14227767303)) (node (node (lf 1053944579064430763) (lf 8634103164865969160278) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 122610110881943) (lf 2007277) (lf 8412526031313100505116)))) (node (node (node (node (lf 1204357) (lf 8265060165114212745244) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 9150639026026098540640) (lf 97318390243469) (lf 97318390243469)) (lf 15101272277) (lf 17249067249)) (node (node (lf 1695903) (lf 9150611975841031946284) (lf 1695903) (lf 1695903)) (node (lf 16577454247) (lf 7453250299084138692628) (lf 16577454247) (lf 16577454247)) (lf 15772442787) (lf 3457357)) (node (node (lf 10671595675) (lf 8412679170193105797178) (lf 10671595675) (lf 10671595675)) (lf 14295867589) (lf 15906676941) (lf 3441023)) (node (node (lf 1351717) (lf 8855446073854818779212) (lf 1351717) (lf 1351717)) (lf 1728595) (lf 1859795) (lf 16643981323))) (node (node (node (lf 13221601413) (lf 9150548916650155622428) (lf 13221601413) (lf 13221601413)) (node (lf 12819243183) (lf 9372063010803357253738) (lf 12819243183) (lf 12819243183)) (lf 6510321693) (lf 3326217)) (node (node (lf 10403094675) (lf 7822338320538517733428) (lf 10403094675) (lf 10403094675)) (node (lf 105016045559979) (lf 909820588586516522) (lf 105016045559979) (lf 105016045559979)) (lf 1099008066820014244) (lf 3440993)) (node (node (lf 103914654638221) (lf 117661971955796) (lf 103914654638221) (lf 103914654638221)) (lf 15503843527) (lf 140203907735783) (lf 1053928083772227612)) (node (node (lf 1368103) (lf 8634040113371674230868) (lf 1368103) (lf 1368103)) (lf 48933972369429) (lf 8121147479) (lf 1144030862645379156))) (node (node (node (lf 352267) (lf 9150666010240467468316) (lf 352267) (lf 352267)) (node (lf 132503030833297) (lf 765688905285599240) (lf 132503030833297) (lf 132503030833297)) (lf 14967038159) (lf 3309867)) (node (node (lf 117108525670547) (lf 8855401024664405458996) (lf 117108525670547) (lf 117108525670547)) (lf 69823216705583) (lf 1108016365720846502) (lf 3441003)) (node (node (lf 10671579287) (lf 126458870415456) (lf 10671579287) (lf 10671579287)) (lf 13893198019) (lf 9372026984762097385646) (lf 1008905281637974068)) (node (node (lf 1400875) (lf 8855491114249139077204) (lf 1400875) (lf 1400875)) (lf 1098997070629994644) (lf 8121032793) (lf 1144042957273284714))) (node (node (node (lf 918828891648401540) (lf 7822338316140471222316) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550824083) (lf 7969732107153134878732) (lf 12550824083) (lf 12550824083)) (lf 123709958062240) (lf 3227961)) (node (node (lf 1302679) (lf 9372026952319524274228) (lf 1302679) (lf 1302679)) (lf 14161600707) (lf 131407411962059) (lf 3424633)) (node (node (lf 123705863938193) (lf 139653681234026) (lf 123705863938193) (lf 123705863938193)) (lf 129756131000460) (lf 140753663525040) (lf 14362001419)) (node (node (lf 26941055131685) (lf 8634112172065223917654) (lf 26941055131685) (lf 26941055131685)) (lf 9076798002144061571222) (lf 2089087) (lf 102265050841116)))) (node (node (node (node (lf 1335431) (lf 8855355975473992138780) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488486540) (lf 9372063005305799114848) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1843417) (lf 17248952545)) (node (node (lf 3288473609) (lf 9150666019036560490540) (lf 3288473609) (lf 3288473609)) (node (lf 135252682358950) (lf 7305676349792728727578) (lf 135252682358950) (lf 135252682358950)) (lf 57731139018789) (lf 3375445)) (node (node (lf 10671579283) (lf 9150620990736868098106) (lf 10671579283) (lf 10671579283)) (lf 14295801989) (lf 1957999) (lf 98965106622475)) (node (node (lf 11611185315) (lf 8855464088253328293964) (lf 11611185315) (lf 11611185315)) (lf 5839151171) (lf 2007157) (lf 1053954470104891403))) (node (node (node (lf 1105927) (lf 8855446047466539712540) (lf 1105927) (lf 1105927)) (node (lf 16040452267) (lf 1103469879568367636) (lf 16040452267) (lf 16040452267)) (lf 1826911) (lf 3293455)) (node (node (lf 12013723795) (lf 8633995059783214399540) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 999907975907491910) (lf 102816351084699) (lf 102816351084699)) (lf 61029942616135) (lf 3391845)) (node (node (lf 846764701413228684) (lf 128657088397396) (lf 846764701413228684) (lf 846764701413228684)) (lf 8486466157489704943750) (lf 140203907735727) (lf 11543085067)) (node (node (lf 15503515811) (lf 8486511196778003169364) (lf 15503515811) (lf 15503515811)) (lf 51132995510293) (lf 17114800375) (lf 1080987064931844192))) (node (node (node (lf 42334217805837) (lf 8633886968994110799916) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959857203) (lf 118754235842568) (lf 3959857203) (lf 3959857203)) (lf 17114587295) (lf 3506477)) (node (node (lf 12147925125) (lf 8486511179185817124916) (lf 12147925125) (lf 12147925125)) (lf 12819325087) (lf 9076870067985174806694) (lf 3285391)) (node (node (lf 14966579351) (lf 139653010145376) (lf 14966579351) (lf 14966579351)) (lf 1053955576194228418) (lf 62129856716849) (lf 1080962874132037643)) (node (node (lf 102815948431523) (lf 9372026969911710318676) (lf 102815948431523) (lf 102815948431523)) (lf 52232775721031) (lf 140754200477940) (lf 7822194192156302082076))) (node (node (node (lf 253963) (lf 9150503889449974857772) (lf 253963) (lf 253963)) (node (lf 3557072917) (lf 7305676342096147333132) (lf 3557072917) (lf 3557072917)) (lf 1859683) (lf 3522875)) (node (node (lf 14429642899) (lf 123157785346106) (lf 14429642899) (lf 14429642899)) (lf 8338874188302428700867) (lf 1071986469458690250) (lf 3187075)) (node (node (lf 2885984291) (lf 8265096220299510841420) (lf 2885984291) (lf 2885984291)) (lf 6375989319) (lf 974899) (lf 15301927012)) (node (node (lf 1351106279510458404) (lf 9150666042126304673878) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1777753) (lf 141304358953199) (lf 9150422815860589019164))))) (node (node (node (node (node (lf 548869) (lf 125354795368476) (lf 548869) (lf 548869)) (node (lf 103915728511147) (lf 9150612004428334268512) (lf 103915728511147) (lf 103915728511147)) (lf 123709622509781) (lf 140203773386943)) (node (node (lf 1302673) (lf 9371900847131911159852) (lf 1302673) (lf 1302673)) (node (lf 1098981675319574676) (lf 8781415867995595816972) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 15772459235) (lf 3195205)) (node (node (lf 14563942549) (lf 136351925076026) (lf 14563942549) (lf 14563942549)) (lf 55531042021381) (lf 16175177963) (lf 3441021)) (node (node (lf 15235063971) (lf 9150539935839179931724) (lf 15235063971) (lf 15235063971)) (lf 16040714443) (lf 2023669) (lf 15704580202))) (node (node (node (lf 873787397950718084) (lf 8634031075386093895708) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 4228259887) (lf 9372026978707803340900) (lf 4228259887) (lf 4228259887)) (lf 14161633435) (lf 3293443)) (node (node (lf 10805715085) (lf 123157382692916) (lf 10805715085) (lf 10805715085)) (node (lf 2555956) (lf 7969786163542802956324) (lf 2555956) (lf 2555956)) (lf 130307497681093) (lf 3539285)) (node (node (lf 10478164982626875818004) (lf 123158993305676) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1630279) (lf 62129856897071) (lf 128651921014795)) (node (node (lf 11611185285) (lf 9150621000632472748108) (lf 11611185285) (lf 11611185285)) (lf 14295916691) (lf 2040053) (lf 1053958870097805396))) (node (node (node (lf 1237127) (lf 9150611967044938924060) (lf 1237127) (lf 1237127)) (node (lf 1369121227842879504) (lf 134700107169812) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 15101321431) (lf 3490077)) (node (node (lf 1220629) (lf 8412670159695316156468) (lf 1220629) (lf 1220629)) (lf 12685107373) (lf 108203214782563847118798886) (lf 3359079)) (node (node (lf 2214846487) (lf 125358687682646) (lf 2214846487) (lf 2214846487)) (lf 1769670) (lf 140203773485231) (lf 1035922479140667399)) (node (node (lf 11879637157) (lf 8855464092651374805076) (lf 11879637157) (lf 11879637157)) (lf 102762974726248130400518164) (lf 17114783959) (lf 1144039658738401380))) (node (node (node (lf 112711552868493) (lf 117659287601196) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550840499) (lf 6272586616372495335436) (lf 12550840499) (lf 12550840499)) (lf 53332690018337) (lf 3375413)) (node (node (lf 117110136348821) (lf 9150611980239078457396) (lf 117110136348821) (lf 117110136348821)) (lf 4765294659) (lf 1621361844068098150) (lf 3482023)) (node (node (lf 53328528777233) (lf 139653278580836) (lf 53328528777233) (lf 53328528777233)) (lf 51132458639373) (lf 132507192107185) (lf 13690830855)) (node (node (lf 129205167022243) (lf 8855446079352376918102) (lf 129205167022243) (lf 129205167022243)) (lf 103367511405016791359471638) (lf 2105589) (lf 98966515908636)))) (node (node (node (node (lf 548899) (lf 136349911810076) (lf 548899) (lf 548899)) (node (lf 130303739125925) (lf 9150621011627589025888) (lf 130303739125925) (lf 130303739125925)) (lf 15101272279) (lf 1153061708313116862)) (node (node (lf 1433735) (lf 9371954890327439704108) (lf 1433735) (lf 1433735)) (node (lf 12819259543) (lf 909804097522712588) (lf 12819259543) (lf 12819259543)) (lf 15504007363) (lf 3293511)) (node (node (lf 14496825494) (lf 8486457139288823463994) (lf 14496825494) (lf 14496825494)) (lf 15369543875) (lf 16175177957) (lf 3359103)) (node (node (lf 12013887651) (lf 9150548943038434689100) (lf 12013887651) (lf 12013887651)) (lf 62128917192781) (lf 2023651) (lf 16107044875))) (node (node (node (lf 4630814725) (lf 8486466129995403804700) (lf 4630814725) (lf 4630814725)) (node (lf 7449600047) (lf 9372026979807314968678) (lf 7449600047) (lf 7449600047)) (lf 14094516378) (lf 3178761)) (node (node (lf 1543675923) (lf 131953475846196) (lf 1543675923) (lf 1543675923)) (node (lf 1414164371814629418) (lf 999890383721447462) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1099008066820260004) (lf 3490135)) (node (node (lf 88521223397517) (lf 131955086458956) (lf 88521223397517) (lf 88521223397517)) (lf 14430036163) (lf 140203907735787) (lf 1008892087498440732)) (node (node (lf 15369281669) (lf 9372062994310682837068) (lf 15369281669) (lf 15369281669)) (lf 1728707) (lf 2023543) (lf 1117009263874179079))) (node (node (node (lf 1188959098322862084) (lf 9150620974244193681436) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16174686383) (lf 16442523728) (lf 16174686383) (lf 16174686383)) (lf 140202833862871) (lf 3162407)) (node (node (lf 12147925139) (lf 9150539922645040398388) (lf 12147925139) (lf 12147925139)) (lf 12684992669) (lf 131407143297191) (lf 3228009)) (node (node (lf 10805829783) (lf 136353804124246) (lf 10805829783) (lf 10805829783)) (lf 13758980291) (lf 9372026984762366017710) (lf 12080701492)) (node (node (lf 1360036) (lf 8855473099850629562452) (lf 1360036) (lf 1360036)) (lf 1098997070630109332) (lf 2023639) (lf 1144040758250029158))) (node (node (node (lf 112711552966797) (lf 128654404042796) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466531) (lf 6272613637970259607564) (lf 1466531) (lf 1466531)) (lf 12986944728738600517664) (lf 3522869)) (node (node (lf 1252047977422446598) (lf 9150639001836842729524) (lf 1252047977422446598) (lf 1252047977422446598)) (lf 14161584323) (lf 1630361895557480490) (lf 3252619)) (node (node (lf 15100813471) (lf 139653412798566) (lf 15100813471) (lf 15100813471)) (lf 129756131049668) (lf 132507124990128) (lf 14228185172)) (node (node (lf 1053944578930204834) (lf 8855464093750886432854) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 122609976533143) (lf 2007229) (lf 8633886960198017777692)))) (node (node (node (node (lf 1335429) (lf 8412634117704157593628) (lf 1335429) (lf 1335429)) (node (lf 103915460010125) (lf 9371999954911015813216) (lf 103915460010125) (lf 103915460010125)) (lf 15101272277) (lf 17249067233)) (node (node (lf 1695919) (lf 9371972904725949218860) (lf 1695919) (lf 1695919)) (node (lf 16577454231) (lf 8781650059574266019860) (lf 16577454231) (lf 16577454231)) (lf 8634112179769926238370) (lf 3490125)) (node (node (lf 102814874558611) (lf 9150548933142830039098) (lf 102814874558611) (lf 102814874558611)) (lf 15369609413) (lf 15906676909) (lf 3473791)) (node (node (lf 55528894275619) (lf 9150593979034708475980) (lf 55528894275619) (lf 55528894275619)) (lf 5839167571) (lf 1859763) (lf 17046757502))) (node (node (node (lf 11074183301) (lf 8412724189696705167388) (lf 11074183301) (lf 11074183301)) (node (lf 16040468655) (lf 9372063014101892137072) (lf 16040468655) (lf 16040468655)) (lf 6241820749) (lf 3244301)) (node (node (lf 12013707411) (lf 8265060178308352278580) (lf 12013707411) (lf 12013707411)) (node (lf 105016045559963) (lf 8191264189316566958122) (lf 105016045559963) (lf 105016045559963)) (lf 1892455) (lf 3490145)) (node (node (lf 103914386137229) (lf 123159530176596) (lf 103914386137229) (lf 103914386137229)) (lf 15503909063) (lf 132507192058063) (lf 1053928081825431563)) (node (node (lf 1324083581831888902) (lf 8855401042256591503444) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 46734814781461) (lf 8523800679) (lf 1008923973335646294))) (node (node (node (lf 614411) (lf 9372062967922403770396) (lf 614411) (lf 614411)) (node (lf 16174686353) (lf 909804095508938760) (lf 16174686353) (lf 16174686353)) (lf 17114587351) (lf 3375405)) (node (node (lf 10537312389) (lf 9150548929844295155764) (lf 10537312389) (lf 10537312389)) (lf 69823216705567) (lf 1071983720075411622) (lf 3457387)) (node (node (lf 12819095707) (lf 128657893703776) (lf 12819095707) (lf 12819095707)) (lf 129206509461699) (lf 9372022478413690945710) (lf 1053941277911760948)) (node (node (lf 58827831877675) (lf 9150639019429028773972) (lf 58827831877675) (lf 58827831877675)) (lf 1761367) (lf 13872496543863466164312) (lf 1144046255808168048))) (node (node (node (lf 918828892453732493) (lf 8412634126500250615852) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1482805) (lf 6272640659568023879692) (lf 1482805) (lf 1482805)) (lf 1153045214564909216) (lf 3309881)) (node (node (lf 14429708439) (lf 9372062981116543303732) (lf 14429708439) (lf 14429708439)) (lf 15235342531) (lf 131407411962027) (lf 3449251)) (node (node (lf 15100813457) (lf 136355548954736) (lf 15100813457) (lf 15100813457)) (lf 1695823) (lf 974965) (lf 15033491552)) (node (node (lf 26941055131661) (lf 9150621006130030886998) (lf 26941055131661) (lf 26941055131661)) (lf 9076770979996205891734) (lf 1720444884563640414) (lf 8264979100320919928860)))) (node (node (node (node (lf 1597575) (lf 9150503880653881835548) (lf 1597575) (lf 1597575)) (node (lf 8707709974640019669132) (lf 9150621013826612281444) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 16711950553) (lf 1157564758855909600)) (node (node (lf 5435957257) (lf 9372062976718496792620) (lf 5435957257) (lf 5435957257)) (node (lf 135252682358934) (lf 7453250302382673575962) (lf 135252682358934) (lf 135252682358934)) (lf 13134604255219359170628) (lf 3391829)) (node (node (lf 12550660251) (lf 9150666026733141884986) (lf 12550660251) (lf 12550660251)) (lf 15369543813) (lf 62129856929895) (lf 116557292929035)) (node (node (lf 12148056227) (lf 9150611993433217990732) (lf 12148056227) (lf 12148056227)) (lf 5839151123) (lf 991349) (lf 1080976068271767563))) (node (node (node (lf 73735) (lf 9150593952646429409308) (lf 73735) (lf 73735)) (node (lf 12819226791) (lf 1103473178103300116) (lf 12819226791) (lf 12819226791)) (lf 69825498701911) (lf 3227927)) (node (node (lf 14161207443) (lf 8855355988668131672116) (lf 14161207443) (lf 14161207443)) (node (lf 855787295844221098) (lf 8781650087062056714310) (lf 855787295844221098) (lf 855787295844221098)) (lf 61029942616103) (lf 3424613)) (node (node (lf 846763051944411276) (lf 131955623329876) (lf 846763051944411276) (lf 846763051944411276)) (lf 14497136836) (lf 140203773485287) (lf 918828887084204043)) (node (node (lf 1433767) (lf 8634085149367948017748) (lf 1433767) (lf 1433767)) (lf 102762974726248130400632900) (lf 16712130791) (lf 1117015861950873696))) (node (node (node (lf 81000834017446539126980612) (lf 9371756731943835041836) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959840803) (lf 6124985642184786214924) (lf 3959840803) (lf 3959840803)) (lf 140202699579599) (lf 3522861)) (node (node (lf 14295408773) (lf 8634085131775761973300) (lf 14295408773) (lf 14295408773)) (lf 17114325179) (lf 62129454243941) (lf 3375473)) (node (node (lf 14966841503) (lf 126459138850916) (lf 14966841503) (lf 14966841503)) (lf 1679437) (lf 1657386792662138960) (lf 1116991672695062580)) (node (node (lf 129204227498147) (lf 9372062998708729348180) (lf 129204227498147) (lf 129204227498147)) (lf 52232775720983) (lf 1153058410315284696) (lf 8486276978811053899804))) (node (node (node (lf 385035) (lf 9371864818334892130348) (lf 385035) (lf 385035)) (node (lf 11363716796102272647188) (lf 7453250294686092181516) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 6913040483) (lf 3162431)) (node (node (lf 14429708439) (lf 125356808634426) (lf 14429708439) (lf 14429708439)) (lf 1613893) (lf 1071986469458690218) (lf 3219847)) (node (node (lf 3422904355) (lf 8412670172889455689804) (lf 3422904355) (lf 3422904355)) (lf 7449731143) (lf 811091) (lf 15301640203)) (node (node (lf 1351106279510458380) (lf 9372026971011221946454) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 53332287348821) (lf 141304358887647) (lf 112160655638556))))) (node (node (node (node (node (lf 286727) (lf 126454307012636) (lf 286727) (lf 286727)) (node (lf 97318390292621) (lf 9371972933313251541088) (lf 97318390292621) (lf 97318390292621)) (lf 14564384981) (lf 1153061708850118878)) (node (node (lf 1433745) (lf 8634040091381441675308) (lf 1433745) (lf 1433745)) (node (lf 1098977826827436180) (lf 7453277316283856453644) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15369789635) (lf 3162439)) (node (node (lf 10738647188) (lf 139650460008506) (lf 10738647188) (lf 10738647188)) (lf 11953868503918561476612) (lf 15906726117) (lf 3473789)) (node (node (lf 11476983971) (lf 9371900864724097204300) (lf 11476983971) (lf 11476983971)) (lf 14966972615) (lf 2007267) (lf 15704342539))) (node (node (node (lf 872488965) (lf 8855392004271011168284) (lf 872488965) (lf 872488965)) (node (lf 7449485359) (lf 9372063007504822370404) (lf 7449485359) (lf 7449485359)) (lf 14899888330) (lf 3318163)) (node (node (lf 11879456909) (lf 125356405981236) (lf 11879456909) (lf 11879456909)) (node (lf 2556024) (lf 972867686445547556) (lf 2556024) (lf 2556024)) (lf 130307497681061) (lf 3359063)) (node (node (lf 10478164980977407000588) (lf 125358016593996) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 12027664488512300269574) (lf 69826438324327) (lf 774704900767711243)) (node (node (lf 15369347237) (lf 9371981929517390020684) (lf 15369347237) (lf 15369347237)) (lf 1761491) (lf 2007269) (lf 1053958868151468043))) (node (node (node (lf 1368199) (lf 9371972895929856196636) (lf 1368199) (lf 1368199)) (node (lf 11216124826914795126800) (lf 1103503964429336596) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15101321423) (lf 3522845)) (node (node (lf 46731190509573) (lf 8486457135990288580660) (lf 46731190509573) (lf 46731190509573)) (lf 12685107357) (lf 131407143526599) (lf 3408231)) (node (node (lf 4228128799) (lf 126458199326806) (lf 4228128799) (lf 4228128799)) (lf 1769668) (lf 140203773452495) (lf 1053936877918584843)) (node (node (lf 11812520100) (lf 9150611997831264501844) (lf 11812520100) (lf 11812520100)) (lf 117112149942421) (lf 2089207) (lf 1144039658134208523))) (node (node (node (lf 95118293049477) (lf 123156845821996) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148170915) (lf 7305604284502109274124) (lf 12148170915) (lf 12148170915)) (lf 53332689952801) (lf 3391797)) (node (node (lf 7822230220957683957892) (lf 9371972909123995729972) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 5033730115) (lf 1630363545429098570) (lf 3359091)) (node (node (lf 10625756950164884652048) (lf 128658296356966) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 12249052440094493458444) (lf 141303419363505) (lf 13691314252)) (node (node (lf 837765199746654370) (lf 9150593984532266614870) (lf 837765199746654370) (lf 837765199746654370)) (lf 103367511432038939215052822) (lf 2105581) (lf 7822230220953321111580)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139648446742556) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915460059277) (lf 9371981940512506298464) (lf 103915460059277) (lf 103915460059277)) (lf 16711885015) (lf 1148553160883421374)) (node (node (lf 1695879) (lf 8486529189186280128556) (lf 1695879) (lf 1695879)) (node (lf 12013854871) (lf 8781559983183671934988) (lf 12013854871) (lf 12013854871)) (lf 15504007331) (lf 3391821)) (node (node (lf 14496825492) (lf 8855392020763685584954) (lf 14496825492) (lf 14496825492)) (lf 117111747289283) (lf 16175177933) (lf 3383707)) (node (node (lf 15235113123) (lf 8412724216084984234060) (lf 15235113123) (lf 15235113123)) (lf 12396716465226540220432) (lf 2023635) (lf 16643981319))) (node (node (node (lf 10000375941) (lf 8634040082585348653084) (lf 10000375941) (lf 10000375941)) (node (lf 11879702699) (lf 9372063008604333998182) (lf 11879702699) (lf 11879702699)) (lf 6510321749) (lf 3227913)) (node (node (lf 3422724115) (lf 136351522422836) (lf 3422724115) (lf 3422724115)) (node (lf 1414164371814629402) (lf 8781650069469870669862) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1099004218327990436) (lf 3318163)) (node (node (lf 86322065875085) (lf 136353133035596) (lf 86322065875085) (lf 86322065875085)) (lf 15503777987) (lf 132507192090831) (lf 1026906486007955484)) (node (node (lf 125905692565637) (lf 8412679184486756958292) (lf 125905692565637) (lf 125905692565637)) (lf 1728659) (lf 8523817079) (lf 1117009264881107028))) (node (node (node (lf 106507) (lf 9150638988642703196188) (lf 106507) (lf 106507)) (node (lf 11879686289) (lf 134704670769240) (lf 11879686289) (lf 11879686289)) (lf 140202833862863) (lf 3309863)) (node (node (lf 14295408787) (lf 9371900851529957670964) (lf 14295408787) (lf 14295408787)) (lf 851282596235411612) (lf 135805189808295) (lf 3359083)) (node (node (lf 12819112095) (lf 139652339056726) (lf 12819112095) (lf 12819112095)) (lf 129206375243971) (lf 8855513644349823500462) (lf 12080021515)) (node (node (lf 1441958) (lf 9150621005030519259220) (lf 1441958) (lf 1441958)) (lf 9002984002601856041108) (lf 2039929) (lf 1080992562489983082))) (node (node (node (lf 774704907479523460) (lf 136350985551916) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1466515) (lf 6272631652368769122316) (lf 1466515) (lf 1466515)) (lf 12986944727638820388896) (lf 3178809)) (node (node (lf 1237139) (lf 9371999930721760002100) (lf 1237139) (lf 1237139)) (lf 15235326147) (lf 131407546245291) (lf 3375481)) (node (node (lf 10805813393) (lf 131957099724906) (lf 10805813393) (lf 10805813393)) (lf 112713499443340) (lf 1153054011731837104) (lf 14227767307)) (node (node (lf 1053944579064422562) (lf 9150611998930776129622) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9076798002144061571270) (lf 1941693) (lf 9150395794262824747036)))) (node (node (node (node (lf 1597573) (lf 8486421093999130017820) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 9150666047623862812768) (lf 130303739076749) (lf 130303739076749)) (lf 1777877) (lf 17249018097)) (node (node (lf 927837191354318982) (lf 9150620983040286703660) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16577257623) (lf 7969786155846221561878) (lf 16577257623) (lf 16577257623)) (lf 1876069) (lf 3539277)) (node (node (lf 10537361555) (lf 9150593969139103825978) (lf 10537361555) (lf 10537361555)) (lf 13758931077) (lf 15906480301) (lf 3506559)) (node (node (lf 55528894341157) (lf 8486529206778466173004) (lf 55528894341157) (lf 55528894341157)) (lf 5704933443) (lf 1728691) (lf 17046683659))) (node (node (node (lf 13221666949) (lf 8486511165991677591580) (lf 13221666949) (lf 13221666949)) (node (lf 11745452199) (lf 134700106678280) (lf 11745452199) (lf 11745452199)) (lf 6241820701) (lf 3162383)) (node (node (lf 14161191059) (lf 8412634130898297126964) (lf 14161191059) (lf 14161191059)) (node (lf 105015911276699) (lf 909820590197129258) (lf 105015911276699) (lf 105015911276699)) (lf 61029942616163) (lf 3514795)) (node (node (lf 720662262378037388) (lf 125358553464916) (lf 720662262378037388) (lf 720662262378037388)) (lf 127008023044291) (lf 132507192058031) (lf 1080949681536499740)) (node (node (lf 10847144907794593103878) (lf 9150548947436481200212) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 51133264076869) (lf 8523800663) (lf 1080981567373705302))) (node (node (node (lf 1155085) (lf 98967589650476) (lf 1155085) (lf 1155085)) (node (lf 1080961229026328720) (lf 765696601867108360) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14967038111) (lf 3440941)) (node (node (lf 12147990677) (lf 9371909858729212428340) (lf 12147990677) (lf 12147990677)) (lf 1432179320012783646) (lf 1108012517094375590) (lf 3506539)) (node (node (lf 14966579355) (lf 131956428636256) (lf 14966579355) (lf 14966579355)) (lf 15772278987) (lf 1974385) (lf 1080962874132037639)) (node (node (lf 90067113590792198824411146) (lf 9371999948313946046548) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 52232775721043) (lf 141303956299993) (lf 94568469331996))) (node (node (node (lf 918828892453707908) (lf 8486421102795223040044) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3557187621) (lf 7453232280287582666764) (lf 3557187621) (lf 3557187621)) (lf 140752589668512) (lf 3359035)) (node (node (lf 1761431) (lf 116560715481146) (lf 1761431) (lf 1761431)) (lf 14161633475) (lf 131407411765419) (lf 3473785)) (node (node (lf 1008894837821505680) (lf 139654083887216) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 6376005711) (lf 974947) (lf 15033171979)) (node (node (lf 24741897609229) (lf 9371981935014948159574) (lf 24741897609229) (lf 24741897609229)) (lf 9076798002144061472918) (lf 1720444884563640382) (lf 8412553052910864777244)))) (node (node (node (node (lf 1335443) (lf 8265096193911231774748) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488437388) (lf 9371981942711529554020) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 2040025) (lf 3162371)) (node (node (lf 3288604689) (lf 112162266251316) (lf 3288604689) (lf 3288604689)) (node (lf 135251876954262) (lf 7453250305681208459296) (lf 135251876954262) (lf 135251876954262)) (lf 13134604255219359170596) (lf 3424597)) (node (node (lf 12550627475) (lf 9372062984415078187066) (lf 12550627475) (lf 12550627475)) (lf 117111747289221) (lf 69826572574827) (lf 117656804573195)) (node (node (lf 15369281699) (lf 9371972922318135263308) (lf 15369281699) (lf 15369281699)) (lf 14430150867) (lf 958565) (lf 963886877550231636))) (node (node (node (lf 188423) (lf 8486529180390187106332) (lf 188423) (lf 188423)) (node (lf 16040452263) (lf 1103478675661520916) (lf 16040452263) (lf 16040452263)) (lf 53332690001951) (lf 3277079)) (node (node (lf 12013756563) (lf 9150503893848021368884) (lf 12013756563) (lf 12013756563)) (node (lf 855787295844221082) (lf 1071975465952804952) (lf 855787295844221082) (lf 855787295844221082)) (lf 57731273252903) (lf 3457381)) (node (node (lf 846764701413179532) (lf 136353669906516) (lf 846764701413179532) (lf 846764701413179532)) (lf 14497136836) (lf 131407411994831) (lf 954857684640038923)) (node (node (lf 1892519) (lf 8855446078252865290324) (lf 1892519) (lf 1892519)) (lf 102762974726248130400632852) (lf 16712130775) (lf 1053967664244621323))) (node (node (node (lf 112709673787525) (lf 9150422824656682041388) (lf 112709673787525) (lf 112709673787525)) (node (lf 3959840787) (lf 6272559594774731063308) (lf 3959840787) (lf 3959840787)) (lf 140202699579551) (lf 3178801)) (node (node (lf 14295670933) (lf 9150593965840568942644) (lf 14295670933) (lf 14295670933)) (lf 17114325167) (lf 66527500755045) (lf 3408241)) (node (node (lf 8191210140627843104918) (lf 128658162139236) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 44535388921925) (lf 1657386792662138928) (lf 1144013270459334708)) (node (node (lf 129205167038635) (lf 8412724221582542372950) (lf 129205167038635) (lf 129205167038635)) (lf 52232641372183) (lf 136905708437720) (lf 8633850931400998748188))) (node (node (node (lf 647179) (lf 8412670155297269645356) (lf 647179) (lf 647179)) (node (lf 99517816152213) (lf 765688907835981836) (lf 99517816152213) (lf 99517816152213)) (lf 7181475939) (lf 3350935)) (node (node (lf 10805764245) (lf 126456320278586) (lf 10805764245) (lf 10805764245)) (lf 46734412128323) (lf 1071986469458493610) (lf 3375485)) (node (node (lf 11208532131) (lf 8486457149184428113996) (lf 11208532131) (lf 11208532131)) (lf 7449862223) (lf 811059) (lf 15435874311)) (node (node (lf 1351104630041640972) (lf 9372062999808240975958) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 66526426882133) (lf 141304358887615) (lf 116558702215196))))))
set_option maxRecDepth 524288 in
private def p22946 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf25c3c453074e109a0a9c153017204825c2c41b08e52e0e2cc8183004a121c0d84b81874e11142134b7f8166052c095812089cb174c2724b7d824203042134b7b89362a325b2c49316c92de624a859896ef0cec1a04b758b8e181a179c2f505e616625b9c2cb05052ca659481b696e30b3410e4b6f8a72181a5b6c26305052dae1c3833a8cd319a413e4b69808a056404b4b678b8a1854226860a95cf1424280470f890a12aa385c5050a5a13fa384c2e3058e1c220a6c04502991c2613582c08dff057437f4707880e0e7c0c547058a5e025a37ac38b0de91c0e14a828d0b311bfe1208ae68dfb141428046f58c0a1bd210bc25b0559085610b82150be11bd612085528ddb03440ce80248dcb1404242849303611b6e174833a8dab060c0d845ff848217fc1714133826601ba367c5090be11ab657584a08177007c05d82850361160e35685828d9b142c10d464b85de0bb42cc45dd8c22177231dc6150b8a113430341998332192c32842a18e021ad4235429985321644150427f808218ea026c03704fd010e021804c87230ddc1c8405d809e0172250c59f094106d602081b48653010c194432780860c9a0dbc041036d03b601f80ec81d700fc075427d8b4609f21e0c5a107810f162d083c4878716841e143bf8b420efa1dec5a10779128e2cf84a2893b167c24e449f8b3e127a2ecc5a50bb11b2637a86c88d571bd435546bd8dea1af235bc7030dfd1a3e381868e8d031bb436646738dda19ca325c6ed0c9519ee340867a8cdb1a04336465d8d021972323c6810c8d1ad635b86b48d5b1adc35646a38d6e1a8a34ac6b70d29191635b86448d971b9436a46c58dca1b2a349c6e50d251afe37286be8c4b1c3c31246af8e1e1b3a34cc70f0d8919fe33f86988ceb1abc33a42618db60982324c6db0c911a1637e86848bc71c2c2f147018e12178a37fc7010bc51bae37f85e28dcf1c1c2f146638e0a178a2c1c6eb0b051896373858284c3198c130400f8c4a003a311c623001d2c261618b0895f3169457c45e18b4a1782571c5a515c512b62d384ac850f16ac14343cd8b520f32255c5a7095512ce2d384b2895f169c25744b18b4e12c21e9c5a907a50f3e2d483ce879716a41e543d18b520f42142c5ab05090a262d58288850716ac14145db8b4a176a2efc5a50bbd2c362de8b0c95e316ac5784b658922009232cc6e50cb1176620785bf0bb12d8e28b836c8677012419d4b6188c22d7e1d3842c96bb0084191414d829a025a5adc02306452d6607780c296af0cd41fa4b558476155237dc0a304891a2620d84788c731a1c3164637883611c2040c22f012d012e1298096806700cc0384005810218dc31c86fb0dda18b4344804b000a0c9a5a9c03100ed0176013805c96a300cc037463b8c7606da374c7030dd2160a01ec03d00950e462338390969f056414d4b4d846a155231ac2350ad118be31786349697055459541d780a6075a313c0a70426189a5a4c187046e07ba329c653001e1abc3124b478bc61bc438187008c5718ac35146f38dea1bca5a2c6ad0d6e1c5a34ec7030d392d0e0de829a968316dc21e85f882630294098470d8e1e1c345894b3f82b20b8a59ec5730aa118be376862e8cef1c3c33b4ad38b06178c56986e696772c9c2fc4b398b3a2c4c593c5e315a61c32346cac50d71193e24f864d8b062c9c35c4627806201ba310c03300e50136326864f0c42189c316868d00992cde31c80809647082c0e3404d9646013259ac23903dd2cce0a782e28c7b020431e86ed0c712c8e0028328826304c45914b3182aa0b8a594cb290c992cbe37d864c964302145904b2d843e06040f746878df61a1a595c23305c52ca637d862c964f1c3c3734b25847a0a7a368c7110cbf1c0c368463b8c9e0204313863a848b0914040865f0df618da591c02f00dd1b8e2af86298c521b8a590c08705c52c7e2d785f7158f2b1c2ea4b1d870e11c258dc6130a6618220c5c5a906260f2a0c4c18903161662315c62b0df12c6607b829e962f018c1b94b1585fa0dca589c5af0bf1199e381866696230b2c06b8b0f8b56098c1424b0d8b4a185c2ec4b0b83060092574c5a9073e102406c83cc8cd3178c5748668961316a413280df0509190e321869f8dea1a7a583c5a50b7a176a582c5a50bb11a9e38786a696071bd43344b01803e008424a4aff8472079a341c23703d1187e183800f0d061bec30f4afd8a120d441b646dd8bea1574386870f0db92bee37986f50d652be630885da95ef0afc160818115eb08e40f44af3830208240f3499b9336268e4d184dd09c626924d1c9ab09be268a4cdc99d133613844cb45e18c321782345c2c5058119f637d867c8c7f1a2c36d863e95e30b0c132828295df023c0124aed8b3e128c575c5e30d7a2ba637a87048307060c0c2859895cf0e2c04b4ae58b1a164c1f94ae38b7a177a13fc02105da0bbc073827f0b312b86041808b02ed2b7e43782c512092b762d285e08bbb16942dd85dc95b702440bb4ad98152095a1fbc2350aa50fc61fb858f07e12b5e2d581ab09652b5616685f095a71c3c37f4ad1830e079a567c6f10d771c0c35d4acd83f62b2e2f186590dca1c1a564c5890a2e17c2563c6ef158b1c3c38649e58b1e162430c841d0bb926d64da89bf07fe27924dac401080626d2561c3a3074a00922eac59d0ba9) (ReplayFast.packedGroup 6 0x1540298b97178e1f1a667c79d1996333c28a873a999f1e7402a804f00a6333c27686d70d2a2e4c1b48cd119a71df43bb83030bce11c4209876e99a311243bb4ccf88fe1df2666c5a31761332e2d1805500a62f8402a804f00a62b2c0fe855b198f1b9c34983668f3b1e7428987688f3b331c3be479b972e065c5d286d88e7b332c02780530f3a1cf428281970f3607fc32a8b969997144428b879c998f332c66385170ed1332e2d1804f00a6065c664cacb03fd331e2d1873d0a121d1c662cbb1172d330e135829a9983107c56e4cbf880e0f2a65ec41317f118e616182bc800b0014000800b0c7104ce05281329977165426b4cb9890a141c25644f78b2e0a7a0dac26505860afa021c385047613dc2a740038006010a0bcc179036932de22a8c02996b18543054cb3806a039a658c30318490f961ff839507c932be2dc85b30b6e28ba4d0cc0d093e11fc4d04213814e084c12b4cad8b96120c2684cab8192301a654c9cf06062692630c4a318c2157a653c3a1085132960ab8c009947123c0124ac78b5e2b1c2fa4ca1885e100c5cf4683830e1a0a27ccc350b3213e40f74b7596ea0b8a64fc50909220d3c27d4c9d808a0a5c14781890b320be4012454d8a9a24d41ff89588a9b0ff4200893e8a97152c04a854c8f6b077c10c479f8f6a1e84200879e8f6b100c1ff87b4983b04b403841b782f206da579cc1d08dd0ace1598af294ef013c02a8a7699370064008841501cd326629084c2992f012402285930b1a0fe264ac11904d60afa649c5c719252fae24184ac9713164c2c683f4960b11f424e44d989b2163426a4ac18b5e17d255ec35109f52aee28b806d06e500360cb84a2800700340018b88955f14342554aad872a0ef2554c08f011601240228aa908c112fe0248045073e0fd225dc41f0bbe107c25f85bb0b7a2b7430b84bb0f0112fe047808b0092011425f861108c216fc554c3a707e912fe047808b160a2fac2dd84608977023c0468049008e12d42a984bf155a2aa425d8aae897f12fc55d84bd157912fe25f84c11581324e023804505ba09ac1514af98b762be2648c047008a098c14f427f8092011c111c48309ad06de111827e8087010c0db4c8f8b26165c0c84c8d858a0afa00ec017003a008c56183ce96df184c5b74c8b8a7e122c2684c898b8e1822643c2f90b310f2601b832307920d122b6c56d0bce15c25c3c34b170d32162268615081611c2641c38509e6320617c835a98ff05ac23b4c7d8dce1b2c27345338a66170c3034c7b8b62175263cc5cd0b3131de23f849c98eb053c60d4c738b5e17521dac57d076a1282603c42f180d31c624184aa98df1a543604c6d8b9a0fba5fac51f08fe2fd42734c6b8a3a12042734c69859a145c036821a98cf0c3418e802496bb004c5ae4c65882a2fa2631c39315a5318635e86e098bf1a9c1f14b1b8b862c6a62ec47d0b3e2b4a150c38d054119d6121820085cf0b9c007c675001d316e60e846c98b32fb46054c578d460ef262ac4170799314e28d85f698a3104419a83428cd71afc3354c4f8bc6191c0934c4d88fe127a625c6e70c52157233cc6cb0cf11b8e37186e698931b9c35f849c988f12043174c458d9613a2317cbb109d1017659385f6804f009c01e862f00b918ae31583be98872ed43314c4197da0ef25cfc59d173d30fe2bb857d07c130f629386b70e2230c261dc1d518731bac33b82ac986f179461ac18d031e1662619c15505720482618c5b50bed30be0548c2d829e025a615c0a9157f054404b4203845e080c55cc18103cd1c3638686ee95572afc55584c1157130a61968024984301146104c27874e2ee2612c47f0941308e31486f68c7318e41934c2180920fc260fc3890c0d307635a8700983708e404b4c198072009260bc17b03ee075a60ac6150c0d18f624685cb0b310df6032821a828b0df425d832881db051431e80ec9827098c165828498230ae457f4c0f89d2178616881d30579107620e85e0981b11f424f4c0b872a0ff41df4c07872a301a327c47d0c9d302623686b50e2d301e1fe8b41077e1a7c38940d781ae0a12602c5c10c2e176a601c3a708513006059812097ff147c2fb4bfd8742062a5fdc6cb178d2fe61d083ca97ef14142f84bf5893a2fce35e86d297e3185c2f84bef8a1a15ca5f6c6a30e012fae2df8b0497d30e841e64be78d3a1aec24e857d07792f96132828497c701b408c813c97c31bac35784ea97bf06ac1434bdd8b9a0fe25edc26317952f662e6829c97af186c2f84bd58c3611e25e9c6e70d9613b25e8c39f07992f3e13182868cab1abc32a4bcd88260f2a5e5c5cd01ee0a725e4c1df0d152f1e28f84ea978b121427d4bc386a2109a5e0c411068d2efe2e680f7177b10441f94bbb8b9a03dc20483f2977304642144bb78bde17a42b44bb58d3e0efa5d9c489090e00925d8c6af0dd52ebe2018b150779092e1d084268097092c0254bad858a17c20b9c53b012d05ae0b9816b012d2eae06c83cc9753196433c4ba78192049a5d2c65d03fd2e8e20984709743077c27e42b18dd6096c33b82b0973f2d1c2ea4b9d83be0af25cdc25b05612e660c081e8972701540278b92972f01540298b90972b1bcc3694b93871a0d9a5c8c47f09d92e3e1c2854e971b029404b409b8bde0db2014c029013600f25c5c48b09f52e2619486398c72)) (q (ReplayFast.packedGroup 6 0x7c0c381410296039c51e8a3b148e29145208a3f008208ac050837704891b5e46c85fb11b91a1e0ec811d012d19263a9872d0ae21e8208dc20b023612cc0e983490c5a168c31cc93b0c6717ec49b4631847230cc0aa8019012d18b646288c90c43167c2fd411b841612cc08d45d78e6e1f2c3ea87b70192149c21e8a948237015c08d85a10222074c1a485d70ae20ac43fc87f70bf711fc5e945d78222076408e80970e5215c62d080c9189d14ce0248340899708ec2a8411b8b42081c21281d30692132c00f8019023e046c60d81ef047615b429988ab09ab22c426088ac8997083c1038c33099613542f285330ada1d340128c350c3a16fc2eb85bd06760cf2299c5c70c1d146620183fd11a9135661985f10ade18342d281d30692135445788a708ce138c45644d58b42100c26a44cb841e081c26544ed829605da265c23b186613b42f285190aaa1d340128c3509960d0228cc5fb186e1d3401244ed8be216143058b3c89ab23d447888ed09832ec45e34467915e22ac45388b118e611fc5ca84ec87cb06a437640bb816202ea1c8c5b519310ca61d38bbe864f16cc1f242b38a161ed2106c233185d04b61638be28207186c2b940d78a1e15ca03fc2cb01ad01f626e8c0c80f710bc605407984ca18e2029c507178900f611c82b28017184c2994003846e2b42000c0010e9e179c028804f00a61444282850f0a1a040c21c812d001601ec532820d06b60e141c08a7f14f60d8c53c8003084600f45374003809e014c542807900fe01f401c81b114a605fc0018a74841b01ec28885050a1e1d3c000850d020610e4096800b009e014c1758a7906c629fa005c5ef04220154005838306b6108c01182f905e2333a096c04f00a61cd4393879b0e61040e286850f0aae1cf43cc407b8a221414287878d01120e04310834080eb1444282850f00aa01ec044874300e901ee28885050a1e01541ad8743002e01da02ac329042201ca000c0010a0a1dcc28387c30e9e013c029850b0e92065c0ff865d0b46178a014c031036100063b9874f0f3a0d742d1802900f600040818519009e014c02a8a7d0f3a145410687c314e22e5c36b869516f60da2081c07b0002013c02a851100a629f43a785e7020629c40c081e9047608bc2b841038a1a144439d403d809e014c53f805114ca2a0c13d8a5f025629b423b84670e82065c3dc400b80a2013c3418009012a0e141c081e903d6063c08c842914c629ac533858f198900261ad802305ee2ee40f64001825a01ec027805314fe1d3c3b9800915061e741ae878d070229ec5298079000200f403c800b00fe013c029862d0c661a1c33f832707220f7c1ed8a6d14c2040c5404211802a005c0b3c1e9012a0d6a096c74f0ee6135434180290f3a0d740b3809504760d6c178812c82cf1a0c3ce835d03d2008c1ad8385070204b602a805309b21e0c666848109d9000e260800280f71d3c3b9800900521e741ae85a30e8e084428c807b0bce029423b80a70052084402a804f00a614340968ab515662a7c23387410f361ee2096c0870d0607a40c081ca80f700a4108879d06ba01d409185a300f2000403d805100aa013c02987a7156a2a7452c812d153e00f4318864902ce119c66347a786ba01cc01880150d06295a10ac119085508463ce85eb0bce015402780530a2a144410a82110f862a845cb86d70d2a0da424d8ab68e8f1d3c3b9879d06ba1d1c044878d86b60bac17883408e8f1e741ae84d50c4201cc00b835b07020d023a1c5ef0e7f046432dc4290b2e0b0226ac5110f1900a63ce8055009e014c01444bd80a2014c5cd4329810e02240f4802306b500263b9874f0f3a01540278053001200a63e887470a1a1efc0cb81ff0cb61a541b482fd06061ddc3d340098e9e1dcc3ce835d0b46015402780530e860ca40048a7d0052064c01880770bc62e9439f402980a60154550804f14fa168c3ce874306ba12f403b802f005112f602a805300a22a740278a7d025e00a613d8a9280131d3c3b987ab0b461d0c3418009010e07a40c08255039500263a785a30ee61d0c34183290f561434004807d00aa013c54d8a7709aa2a1c0e58181036207a45468039047629545458a8f005212f459444d580a2013c02a8a6902ae1a0c53b8565045e2a3454781e9097a006c0c7878301020e1c26a47c78476025a39dc7c70e752a6e341879d06ba01cc00a803114af07a411781ca86531d3c3b985a30f3a1d0c1ae85ef00f2002c000807f00a20154029838306b6008c00b82f905e2108c6678a9b14ae00f43168687065233462408bd2999f0144027868303da07a40438239047601cc15f8a6b14ce298c2c88cc58982136c3c147ab8b461e743a1835d0a331d2428c86e700aa013c02986590d261b2c0ff836909da064c17e847b095d1d0e28a8511198a1f0a39fc79d00aa013c3d587490a1a1d0c5cb86d70d2a0da417e830319961cfa3d5c79d00aa013c28a85110f862e5c36b869506d20bf418187ab19970e8406c83d08e8f1f4428887468ee71dcc3a74787871a11aa3b9c7730b461e1c28585071596013c029873b03fe1f1e0cb877c8f2f065c0ff47778742105c1e547738f3a01540278ccb199e1cec28a87c70dae1a545c9836919a61e746678ccb0e7614543e386d70d2a2e4c365871508761e5c28f85f50eee16dc22287728f8f) (q (ReplayFast.packedGroup 6 0x6c04681ee825b01b4166834b069a04640ed812d027610a405b80ff0b1e165c6468321004a083401a821e81db01b4166811903b604b409d8429016e03fc2c78597007632341908c748033006407681ae840714744e841af8852164c1d78253069a074c1a481af12760dec31841af869a074c1a4837b0c5903b600c825308520ebc2c9858918060d341a4820901da08ac0d7837b03a6083a0d7c34d040a06bc36b818109620dac10184ca840b16840e98349040a186c2fd82ba89ab16dc28d8b550bea135c38983250d560f8215dc5a1128a20144a880c918b108162f8820501ad08ae0e9834909aa0d34265861b03a60d2415d81af04560604258836b0405132e2f882050ae503b61298429075e164c2c78393069a074c1a484cb09f21854308837b0b4217ec0768be10bc6146c33d860f05a2085c48c856b0fed13e61a484290b1e074c303851b0b422f82265c349069a10a42c98253075e074c1bd82bb8b42166a104c01904a610a41d785970b26163c1c98c0311560aec1048b4909f216841a686ed0c3225244b98649099618ce0c084ac8baf1a8c37c8c7286f706bc1bd86d689f3186c3194209857622ac2cb85930b1e16241c985f104121bb427c85890be2081406b89e50bad1bb65a486328daf07bc04680248c672554404894912e618cc1fe843d019216dc16883bf0d360a8c260c6a701d20f8a15dc8ab0b26163c15d8cb505a2074c37642bb8e5a184c30882bb0dae183c11c84c08daf1b5c15dc5a112de25244af89710a9a16cc15d472d83a6182c16886ed8b42240412d8c388daf08ec260c1ef06f7060427c42bb8d6e138c276425388520ebc2cb85930b1e1624601834d03a60d2416281db191a17c415d85a306f6186c30a861904a6130449d4253869a0d243248253004a06bc10742538b46094c3ca46498f0a00940d785d78b4625cc4a484cb92de257c4b883ff09c61c9a1bdc1db03b20d2c0e9837b05ba132c1bd82dd0b460b441a683490bae1924260c6d7035e00943d484c10f651b5e2fd89c509822722324c9d7137a26cc21e85b71675175e1bd82dd0b460d341a486490dae06bc0738025008e012426d86ed0bae1eea376c4c117a612043e646d78b4617ec39686d718b2032442384c110851b5e2fd89ed098227c2324c95505a218ce4048949195625ca318c5a30c6515ae20184eb8b460f7e0648c4286f7184c1a5834d058a00ec5b485a305a20d241908025035e0dec2fd893712ca254440280c9180e25121bdc93b12e6255440480c9180e2522190c047053d0aee2148589058a17c42cb8c8d05a2076c1d7859318060d340e9834906420aec1bd8619115622c44568bc70a3e1b2c38a85f70b5e16dc46a437b869a0aec168834906f618b43a881af00490dee2d0837a86ff1c545a0437b86920dec01281af114a1bac56286af06fe17ec27588e70a3e238a1bfc8ef168223421bdc7550ebe13043ac42bb8c221cd41a488ab0bf61d3415d8024864310a42c482c50be2076c1d7859303a6186c30b88ab0e6a0d341a485fb04560aee45381af864206bc258422b81ce009404ecae10dd9010618a834080330d2c0208019000b02740ed811f0696001430a861b069a0d2411585a303a61e543c2825389821e2a04ec0050c32185430d81db023e0d2c1a681d306920274115c687004a019408d409d8eaa1d743af87590b3a1302002c0050139083e2d186d6813b0d2c00cc20f0c622d240a98298800b00641a5834d03a60d2416282b90be216143058005099602740ed811f058a1cba04ec5a7002215ac0a082ba800b0b142f881db023e00641a5834d08e2001401dc08300ca094c01240058b4e0ae42d181d306921a1c01d8045008e012464d856b0c9203245238a41147228f45218a37148a0524115837b07be027400242bb808e161c2c2804909b6169c2d1837f0c921f3c3e987c90192148452440198696074c1a482bb041e18c4398801909aa22aa39ac59d0b42233226ac8a10b421352399c5211861006610784770296048400f801903de020415847318696183411d81ef08ee006c0a5809685770d2c1a682c5023e0aec15c81db0be21cc4397c687004a019423b837301521cba398c585008a011c151425384a60dcc397c039043d1cb62fd86e714062fec50344f9862a12c2076c4f912a100fe01f80ec8083010411047278d6e1bc463946ed808a041a36bc5fb12ca13044b0437f8bf61b9c3e28bfb0f8108861bf822084071b5c2b6820309591b5e2f4856704762cb2276c6f10ba908861108141041e054c27681068b3717ec453437f86e60d340e9811f03b6166c1b983150b42076c08f8373069a074c1a4831706fe0092324c72f0bf61cca2cdc349062a0c5c012856b8ea21e943d184f98b4617ea1bfc77b0bf61e12158c23b0ad5088600a801303de0244090420f810e02140f7801f0241050605980e682370c5c1b94041884a04441a5834d03a60d2402b820b040e0dac107806b00ca18c408d80410bca19243438153028212c42ca858d09f208dc15141418562168c11085a30ae20502158c8d90c422372020c11103a60d240f885f10b36169c32486870dae0104110c2b11215010608886490b36074c02080c902830ac43fa40418c6205040488221047608dc6008a49147a291c5228a41147e0dfc02081490df5050631881ef012e) (ReplayFast.packedGroup 6 0x94c1a482b10442019c26d897080cf088400285a102ce004402a868303a6094c1a48687125620244af82c7023204f4181870100ce03143df46878b42136e2fd8bd317c2201423d84810a3604644ae84db0b1e10a2110c0050562059c00881d3069208844978971115e258c437847f06062e440cb8bf309410ac630b863306b6008c15881e88c67185c39e4221800a059c00881d3069216841be822110da24ac4af819700b63322110c0c90b420d242fd8869124e016c36b87b500cf0fec2d083491806019a076c5a101d9059e00f802102cd03b642d88e111760c0c01dc05b00331c0434a8368802308443a0835b0c662bba002c01106960014162803b0cb6047408c801901da07660ec893481db10bc21b8019100500ee008834b069a001407687510076076621987fe80771d4400882c50e3e0d340ed803b0696076430d8ac908521db434341d983b20d2c3d080970d0e0b6c1104751800a10dc2178011058a1c7c1a681db00760d2c07688030c362b2421487290d0d161e2c38725102210c440f4725886610e44bd4587886a10bc21b8812802300440028585802a13422a6c82908722612268c92108721ffa1efc9810872209200ac435086e1ff2002c2c5041218e400a893b000a00541ef88a1127e168c3e08253069225043758ac50a9a1c942c285870b4e24dc027851b0a4e134449c454d928216bc2d182c5126a1534393826b057a1d8c16889370bee2d0426f851b12661d4449c454d87f6153463689328f6f1edc13e40158c7200523e2c4df18f5005600a87c38c36190a00ac2c507be1d8c00a47c18b2e1094345476384a2069c10c401587be00141a480150ec625523dbc58107851d8e2d082c512a21d8c49247b5822215c200ac005002200544b888090b4222ac4af892b01920c0c38086a3025900561ef8005069200542d082c512c624bc3b1c3030e021b9c34a86bf0f6d005632183df000a004416283490bca1ed400a88050ec61ff200ac2c504a6004400a87b98cb6032421284030b4209ac2e582bd0b320b4464187510f7232ac4a2892306061c623dfc6a307891eee2d9894e802b0b1432d8425069200542d0826b057a166416885cd0f7232ac4a2874f128d1ee606485a118b2253a3dbccb106d2064c02b821c8f6b0b141a488a7113e1d8e18182510432086c0c98057196231bc1b447518b960fe414884d8802b0be439d835b002a0614044807104391d3e293804e8e770be424a472b84a207421efc3df0e3b094438e47258c362eb2391c1a709591c8663384aa8e3f0ebc08f84288e3b069c0e8464987f60ffc41783a70ea118e6309862d85ba171c30543df83a60d2431685a30c720f7c1d3862d03a6001412980110692192438e83fb18d91c76310892b06061cec2d187188c930f7c1d3862d03a600141298011069219241fd83ef0b0a16fc2e48bad0c361c74510840314011c762d18cd112b919264af85a317a61c042be86a3077e032432443df8c5a168c0e983490c720b1410483de8c8709442b943df8c5a168c0e9800500220d24321862107be1c7442789a913f203241818611872a184238ec3fb00cf019c38dc61b08e10f7e31085a312920f7c404471997da0f12321c62d000a00441a486430c361c641fd84708e33168c4a2880507bf0e541ef464392be168c0e986490192251462c89508c5b0d240e9862d0c8316841bec8a70bf622aa190c43d18b5094e178838106b5088621485971919019e20183ff13c617ec4ef4011858a0464214865b075e0bdc0ed835b15de019c06a813c800b0b14002873f0021082e135809d85b60af2028c5af0b6a2872008c00506960b1432d811d00320144008814101390146002834b058a196c08e811f069a012c028819b0431049e23f808195d6127a00cc2c50c362eb42c58585057a006402283208033012c00c82410add0146025802500d6086a027c47f18f90066025837d012d00160408019000a1d3c3b7872b00a2013c5d386410cee12f43b14005824e0014129412783b60064028804f069a094c08f87230442082c1b5806b0962009464b871b0e421c7438c871f0192049c321807a84430884129472384a6047c1a681db0032074c1a48723004a01ac11047238e46188439247b38b8a16623d5cc6b172a1cda3d4c47b09551e9e35e8c248f4b033c5ac47a3870a15b23cec46d15f617523cdc59d0b3e23923cccb7f08e91e361d0818b882e062a3b9c3a900491d7e1e283bd04f60ed23aec20912c51d660b480968eab06fc26c47538de21a745d747518b920fba3a4c5bf07dd1d1e35186c08e830be417584aa856308bc1584633831e18ca39ec3850ad11cee06488088e6f138463d4731862a31c2397c2fd09551cb62c083be8ddb138c2af46d797a6198c2be8bb48c93168c2fd88048c6311f426e8c488c33069c259461197da0f0a307c5b50a4217d227cc4f913a516f616d829c8b3716f4268456b92de14844b344f98a42272a265c51f0a4e282a1bdc51f0a4e273215dc51f0a4e23a2115c3ab0b31083e1d580fb17b908262d28bf0840b186c23b4019810200620d7c23918fd04b620183c481030d341a5806d025a0814166813d027610a41d78081043e060401a86d6810306bc054816901010816096834b069a045c089806d059a0824102821e841306bc1278080840b06040d286d6835f)))) (q (q (ReplayFast.packedGroup 6 0x48c63a813b00ae2e4436c865d0c4210bc3cb8866841713541a585a10692082c3eb81970c6e195621788028c6f1b9c35f85e0841709ac2d083490bd2200c394842f0bf6013c0e9851b04160af42b682d904aa025a26ac805058e046461384290b2e25944a8894508cf0afc217843d05a22ce20d7c01900220d2c00284670c361f9416381af0b1617c2233c8a706960d242e787e51162229408c8c2707be100c21488a303a61a0c23383930b1e164c21e84df09aa134c45441af858e04641ef82bf0e9a06ba1a9c2c702320d4a2f0c47f184a0bf41b985690ae6015c28d824309ce1954100412380c605bc09d40198022001409180190bc218cc66089708c67185c4b845e192be032421b85e10c6e21b40cb85a112aa100c2c445e18b42186c4aa886d0806065c2c4c66316061a7c396827c86fb0e9c096c5cd01ee0fca00cc0050022048c21b85a1069200641be84370b420d2409686e70d96258c4b282b1160e25721bec5fb03a60df42d0843703310df62d084370cc61af439285890222065c2b8837d184904b630b896280330d240028011024604b421b85a1033209ac1a480050022048c09680c9086e168400c847708e205841fd86630bc61a7c32383c502520df617e805706e504b630d80c9086e168413580190bf6198c0e98b030d3e1c9432081110ae2015c4338b150259006606484370b4225944a886630dce1a7c365807b0562251400c895c824722ac1be812289a317842fb437d886e16841a583490e9a229c1be804f03a6146c392811d0ada0d9612a824d012d048e453843706921a1a02ac6831985006607b81bf0b9a0a7a00ac05b0031004631c8055002200541ef84d0802b0f7c00a405580220f7c02a87ff00aa24ec02a825306920d943a0835b070a1a5c09189410c66168c37386cb056224e2319c8c70e6a1b5a1b2c055000a0d2412987a10f96168c1b287c08b372c1c4e143658b460d2437386cb05621f242f1865d126e065c027851b0b36016c1b2459b84a625fc4c2859b0c6632023e4c34910fe1f2444147cb918a23342cf87c9809e185c0c647a18f42218c3dcc59d0bc61974490805b0f7224da3e0c5e30cba261c44289c900b61ee60cb804f0f6b080428d82430ad91e862ce88591166016c1b4c7010d2a0da439ec2fd0681015600883df00aa1cf440446498606192442787638b421c0433186a30d7a12842be847d077a21241fd8b0c8c931684380866315da1a8c35e84df094221242be864907791cf600883df00aa094c39e874106b60e1434b85a106921b9c365880f0562201a39ec005002201541a483df0e7a1cfe3fe869110091cf61ef87d68d230c0c2d087010cc617ec34a86bd06d207dc65843df858e1cfa02ac011000a01541ef86910e820d6c436873d0e4a24ac088805b0ae11a46002805507be094c1a486910192168412983490e921d8c02d80191442185c38086950d460da417e85d9067a27ac1fd8395077d00662d0830300311d8e4d485a504d61704319835b05ee321a3a4c5a110f2224444c83030e021a8c1e283c307f60e4c1ca8749110d1a462d084691256016c380869506d20c0c4af44698192168443c889106061c0435183c507860fec1ff839318da221a1efc5a10692216c1ef80ec80ab0044129800500aa11a43a0869106b51b5e37386cb05611a461c286970b421a4437386cb0dae016c2b881110ad21c962f4865a8daf0d2449882b112511a5e5f584d9038a15b2348c5a1069221c437386cb05620e14656886a88d30154008800508d1136e06483690d221a5c34f864707862e9c1c98111085111a612984db0dae168438086a30d2a178c32380c906921c943b1805b0d0e15c41b3812902220584214847707260bdc1df835b08d218cc50247638b421b9c36583490ea20ac40cc899d160e265a3a8ccc113591c962f486170cb604442b8805b125d1b5e2c485a10dce1b2c1a48687112a224c1588b07111d1a1e2d081988b13185c43744db8692136c06485a10bc619b438086a30c82191c2c4892700b615c4094811102c210a4601847707260efc33ac3ff0806277a320c5a1032e049c13e85810ba60efa2c4c5a10dce1b2c1a485e50bd2186c32d81110ae2016c49882b112521ee449244db8192136c2c485a1033221a22c4c5a10cc61af438086a30192186c2c4886110d2219c658849b025916262d087270806219a26dc5a1112a21f4181870103321a8c30d812d1119015600280550b42215c1efc5e30e02197434a8349113e016c1b482fd095612cc641819306cb19d42b642b18902149c2734199809e063628d856882f70c0c0b3c05b06d1048e30b856880cf314c2b440558692190415488a7113e0c0c2d087010cc6013c34a86bd04520da4658805b00b205ec0cc8c16802300141a481d302ce0044033818d02460ac40048365104900260b3821100aa1a0c00443658fb62044410819717221b4c36c86bd0cba30941b281fe8247048c21c872507be21cc459897d1722065c36c865d03f6090c0814353885216242f8418d800a019c02a821102ce1a0c00a800980120b1c08c813b06a62bbc214813d031a163c07f829e80cf00140b3801100ce24ec0e983490c4224da158c00502ce0044108805504a61f9c00482c7023204ec1a9813d0646041419f42218b96330a033c5a1000a059c008868303a6) (q (ReplayFast.packedGroup 6 0x9c613882bc8c73120428e84e884e70afc138c27104e6009231bc26b05ba171c02a4635835a12ba150c431054118ce1cf8cbe8c4312042938c0f186117ee2e581bf0906134a2f0c5210db910662e084190bbd169629084e10ab90da618c83688b37144c398457b887a1004563457184d60b7415f4557883e2b8a294c19715d9139623e807d0d721afc56286990dee183c1c883db0e6d136e2d88b9e89630c643bb44998a1a12ca234c24d038d0d9e0cb836688cf15fc13e405580aa0af2232c5cb091e16621ccc2c115ea0afa1cbcacf0ba90dfe2ca82bc86cf198c58186bd04fa0d9c25042f785ee25621bac489033e12b21b4c50d18e1062e2d785b1134d000600083a103160004129841706890d9e17e80c507a10bde219880c845308a440e8431107908a621c84331329082e105843108662052110c211124a10e44014211886210cc3fe420b931e10e441a4205874200e401a83d083ff169413585c10b3107f662b86c083af0c0c49741b7860621820a1c49915a504a6181820881db031413e40a18e022b4c3518279077d01d629385b50be901661818be6803306fc110400984f22b4a003c2fd15750016052806e800300142f3862d000224ec00285110a1e002400080070ffd005628d856c800f005400385a3000a143c000850d0bce0d2400c8075032e0164287892080eb168c287850d0a22179c1a4888510e6220c21c8b07096100662d189c912fa271c21c86eb0d5e0ac42cd4015800e000400285a30a1e14342888349002a00640cb892100b310e402d86e7009e19643da401b8d7a303200cc5110a1a143c00a85a3069222144398439009e12c428d8018802b0d244be887f08721ee2003c0050a22143c004800104a614341a487e7118a167c42c88b300b610e41b44001800a179c31680050a1e094c286851106920024000800710821fb43ef8819032e10d432440078a1e143428885e7086e1684003801b019201640cb80150dce1c0433186bf0d462c0c13e857f0b02127c1df83fb0ba62b744d44015886e005202cc0c9086e11a43a4401b886e03b2003c4370b422664470889100b603242b88701022219143518c03025227ac0b0807b040a2802000c0050a1a144428780090002016421a800706921cfa000c0590036001c00285110a1e002403a80010bde016c06484350b421c7c1a486e70e0215c432c86930c8a04441b381290852196c0a180a105ee074c341821106b633440fe81ff01ce0dd40db8a5c80b30014288850f0012016428787fc80b3006c00380050a1e14342f785e7069201644938197019210dc2d085fb0e02198c0e986450d462c0c32d864104fa04442c082590af604941df82bd02c20fec1688add08ea2cec232899480b3143c28685e7133e032421b85a10ea21c0433186a316061902003c0050a22143c004800700b106663df86c080b3001428887d6800f082c1bf8303086a0014288850f0012006c0cc84b50002155c15483490192136c02c8397060610d423f85a1009e1b9c2fd8701045214a435f86a3000e075c24e83c50ca21a04272439786fe0d24002843504160c0c00d84db00b20324288800105521d2c114c303086a168402786e70bf61c0411486bf0d460e5a1bfc0050a22143c430420b800a144428688688333000428885e70692066423f820b06060dfc3ee87e305621b4c35e849d09be33043f0437f860610d428882a90692032426d805906fe0c0c21a85a1009e1b9c2fd87010a52149c35f86a30e8a0e5e65883c3032a305c1cb83990ca50dfe288887084171684287851110ee21f43ec8527086e013a0ccc5a10a1e14342888875112a223c21a86d680370014288850f0012094c28683490332082c00d850f113d082e45b87eb00b610d42d08368833300142888856831b10f42fa400980121d0a00dc4350d21006628782530ea9001631c8004802309542b940058022001400c8199031a006c3ff418d8332006400880050692082c30d83530fb620943f38821032e0632105c3490032066449d87ff058e046461383df0852074c2cb8937126a25044998b91057e1b2c168837e8333004438f8005033200640088005041622844318937032e119c49d44b190fe1d3c440420b800a004400c84b1041610cc49a420b90c624ec1a485a30dce1afc2f1865d0b4624dc0cb804f184a146c17e820b0ad912c64508019800a004400c871f03310dae31a857282472d342b9401b858e0d2c08c83df0852164c2cb8af7057e12c411c836b03d204ec091801b18e913562e5829e83330c542558595008201240cc41af874e31b20ccc5a7062a0dcc25584b30b2616340188b82803300640088005035e066430d835309aa1f943eb81971012119e30d8349031b11fc0c642098b4231020ccc1af0032004400284d5033218cc1a98466833313542d0834903320b1c1ef820903a6256421785fa833313542d08349101a185c401842f0331135640282c70eb9119e2d087ed10721f7c427842f032e185c3b185e305fa197406b820b86e6090c02b8200835f00640d7820b0c360d4c404420b90120b1c08c8c270852165c4b9894908ce25520d7c1af00320044002820b0c360d4c402861b069211fc3eb8197031b178435c86af031a139a105c1af003200441a580050692135410582c702320f7c21481d30b2e0afc11c81e90036) (ReplayFast.packedGroup 6 0x16dc5a0843d07fa1f5253bc39f177529d628984b294e702cc05b842890af16ac2cc448d8b1e215a0ddc5c9037612340124a718a96153c1c5860a94df09042a84a6d986a079a535c15505722df2534cc3515fd299e0ab812094cb12a452942f187020bc419d4a638e2a10b421484af05d61a62299c5070a6529861a8842c94bf11242144a5d888e11c252cc0f70219295e01c8b5b0361295624688810f91294e01c81b09493099c01280cd0509291e30d8ba2948b0a0c2f784ac891b123419b84d694870e541ff85d7077d29062718a3f8b3e2e7c2bb808085df14340d5837515ae12b414382ef006e033401240e581ca304a38ac593085210b417c86988ac3171422a860686c31c4438a865f0d6e18a463583610ac1139624584d286ef1384272414986ee052411248d18d8a1c523cfc1ab16d91d761ac84268d1b1ccc346807c8e47106c239467f807223422acc6b10e2211ac2ac85f48cc3167c3ae438f808a09cc05c8024848f052c09040a38146091c1c7867f0cc108de11b8096831f07ac0f3818f09f516fe28584850e4514ce24284fc81171dc404585bb008e011414f85970b7d022e045874d0eea1e7c3b6842f147e2ab417e8532947f168c5f6408b95f2022a2dfc417008a04345d58ae0811716ec0468047008a022c135829e8b7716ec3ba84bb080217343b845bb947e12ee3ba8791097616ec2df8795087a1dc251fca3f0eea17343b8843d0b8e1e5251fc7750b3a012402380450b96171c14c87810f2a0b44589870d0e22137c3bd80410ece10c435b40ad815a0e741f1478788621e1a157c25b055d28f620b8be89477090c0e34a39872a0f8251bc319155d286602380450b2a163414f4a0f84b61892315c62b0ba9282e3098c88940f0b145ce47bd8b9632423d7c50b17411e7e1ea879f0f5e0ff43de4a0385922c3a500c5150c310ace16282b293fb10c45c941a18a2a06824fbc2c317c91e6e2d1879a93e30cd4208834493db167c35b44778c2a11da4f2c2c903460a0a4f1c5c30a9218224efc4ab06ea319a4e9c2c90be1274620a83cc82e714e40b949c589c22e7a4e1c235185511de22484768247048c2b447a981ee104408546358cc61a7c1df820904f20bf43d48ad284ff09bc13685cb04fe120c3e68c670c6a2202386c70d18e526ce07d8b888457220411549af81de0a7a096c0f7025a165c5ec49a7849a14dc2b6499f8b1e1644061499991a210b24cbc0f30219264e14c81c5095a263e2ca858d0539261e0dc8190930306f417147f98b5e1fe24bec15d05c525ee2e584d6834312240d084ac92570e54311490b891207e2480c26b0f911cc62e68730908332bc42048ef83aa07ea476c4451805239e06c8c6491cb17a409f48e391c62704218898491c710bc21a899483f3143425641f7910e15b20fac15d057d07ce0f98ab1151207dc55241f383ea07cc0fc8a8083eb29cc0fa8aa291c3220446c48dd90c610bc433446f885e11ba117c22f03d523661d38c7891ab08bc11a84fc91a30bac01247358b461cd23fcccaf0ff123265548c20913b03a431146418c8210b2448c8911139014e242850d00a614040c08268918b098c63c48bb869a0db245bc3af022e22dc34c842c916f109c214835b022e2bba089c1130851226e2e588810b31225614f80bd0b31224651981d5123d08ae2e6822a84d3140429881e681a30344012426784ce09a4012488184da2202447c047011a022a084c0ef0211221e04380890aa92206137802490ff17d42da896a90f30a7c14d887784722cfa43ac5cd075609bc2cc48739586009406983cc90db01b41b8485b81ee0a6242bc597053511ce0b88472909303f45ee40b5816a02dc2cc484384de0a6a3acc16f0eb104f609d81050279022e022808b05c60a62420c5b113ed20be1d6835a903f0e1c1a24819865a0d123ddcc730f761752409c5af0b6627f2408c11908591fe62da89f48fef225c0cb88ea8feb05c423c416b88e211e4227816a80cf16bc38880668fdb1f3c14147eb88362f523f1c89b032e23c23f0c41b068d188e2db87d50be9098613086228fbf193403e412789ba147409347dd880226ba3edc0d918a90d9e2cf83668d0709ac34147d9891a328a247c50f06260db20ddc48f0376135a3eacb4507c51bee0748298844b089437d4683858e046457b82c10d0607323e9cc5f0ddd1f462038bd08f9f06740d480248f9b172c0df848d065e135a3e5c50f0ad11f262e68b188f6b143c1b941998606066465841278b3e1adc37581270dbe1abc2af81f30f691f060cb88888f7f09542b646658baa2b3c626405584d601521ddc47f0b3e0e5431286b90cca30941dd827c8dbb01a409f44cb89961b7450c45f9981217e23dcc38d15e5103e2df840e8f6b11fc27447a1885e24da3cbcaeb18ed1d8e32e86c28bbf107c2e085de8ebb1b9c23f8c448ea30c4c66543f188ba0cc41f8474f86821d2e179833a8e93167c0934745811211823a1c2c7023215c21d4c3a90f651d061a4836c8e7f06ac257473187521662396c38d0ac11c9621a89928dbb1474507440f881e177a36cc31506d91b5e218842f11651b4e35b87110be91a661c1835a8d23169461187368d0f14e42b4465b8b96196a340c50d17d5196e19a84d6827304e409e80a500e5194e2bc82088ca306b425946498b622742320c38308c1))) (q (ReplayFast.packedGroup 6 0x54c17c8c8309e604845ee801f098e1254313854e93030e9c22a8cb70b8a054c1f944c989920a7a2ddc29f13020a72124c249049e025a25fc4090fa21e645ab85bb097d32366418426990f0e9c22a8cb70b8a182c3d98155017d17662f485d89903012c63fc5e90bde15ba554c5bb15511e6647684450f3131f62498b57819e037401248d189ba23422e4c5c916ad06362db818c95c30d3457048b7803e22da63cc417079d274e28b89d28e0b184c382453d891614f2532c18514c929f62048a7c98eb08cc5994237808e08da3fcc5f30ff121062e788408b8718542e1470f8a0e1c3a22ec5c508b927162d889c490ff2b0443f489584de2252134c50504d11c9e2ce8726916f004c45b4199886a066205dc013017523162d588c4908316bc42046878c261a1a232c26d08c91f1e27d850107121f1a60ec0a518392c2e01a8b0a98e308c46154297852e0bca637cbb908f113de2c784f68d2f143429a83330d2d1b6628986d898a711f426f83ff18a50ad615a8b4a89db10c4181840309d92dbe06f87d08e8f11f41de84dd0e8e303a549c5111525116622c8b6e98a7314c556406180c202aa636c3470db60d12635c3a10fb50f3e06e831b079d310e2d08c4298bf0c2c1e54c598836043a3e9c7d30ba9315e0d38a7480b310d402c4c538e8e12725ebc5a917ad26662cb826b04da04844cc4c4f893e19ae3358c2c9893312451585271461312628f8521145131165178a350a3a28ca620ca491873036c5874c37928203244074acb80b610e45658200986b0b1c08c813898670c5455748d188fa183c46883909863140427d823b0aa5270e4e18572985f07940c84c2d84b609f2614c2c702320e6209ac13506e50df622a837c984f10ec3074c2388aa0ca2231c4630c1d30865da84d2973707545cd43bd87fa0ef237ecb650df9306e2ca826f04da319c55745c38b86113c2a3860697072e0c63680fb18511c662d087188ee7170c305467983aa18e2274c0b70ee50ab6274867905592a2e19685cd073e16a418d888101e21f240c4802480e32a2c5af402f805e01c258cc61b17ed0cde2e481bf1632216c07b89010b2e162c2ca83f307ea2c841c3815d066e025c44d8233180e071a5abc41116ad2af62848abc83db008c0f381ed0476327a385c3510e1530662498bba982f2ecc257450b8a16077c162821c93bf143c5eb47058a5a182205cc0b9053919464ef83751766319c32845bd81e609ac2de45318a621c12607c3030939302e13180db050d30262bc84371885301e01a810a980712b42f78b6c97f7098c3e44b8582ea2e125f9c26313c92fc620580f707e12afe1c18abe97d7163c2cb829c9757011c5d54be587d20e1c5e34be385fa0e5a5f0c05b087233224e9c5ab13a52f461ff83bd872a0c0c21a83bc978f05742304bc58a16077c2804bbb86a22b9a414c829086e10cc4e04bb98bce0db2436c51710d92ed62ca858d05352ec628a81a717d5232604585bb11912ebe1208c2c8a97152c2a983850a012eae0bf8ba0899f10042018932899313242678598974f0ebc0614b3786f208b459b41ef986a07ba266c4cd029b0e2419d40a9815205325d2c3890a9d2e863258c18973b03cc14e423f84aa07420acc5c70c260b7416186090a5a015207ac4cd047e0e2407a815906760bc417a86fd05c215520acc0f502b2053c0a5c411021903f64a88403126d03d626680fd05e2104407a810d02a2052c6014b979282256c2018978972b100c0648802972724fc40680c9115d2e464408bd8970717341f941f58c2607d207ec4cd047e0e2407e833b05ea1bf42aa8613099a08fc1c485550b8e116c30540fd899a08fc1c480fd0bce14140fa855481fb133411f83891706184c07e4b83899a08fc1c481f501fb1554280859501fa2f620a2c2e502892dfe6548a1c96f7113c5b7409980720c8a013c099004d2d6e01b80e696b303bc08541b5823a06d2272c52b09c92d360b68474817f02fc0904b3f856a2c8259ec437087225fa596c1710fd5068e0d181ce9653096c5694a75862a29d258ac0c907851ee621887b88c6b0e5431a4b0d872a0ffc1df4b0788262f5257fc3190c651f2e30987ca8347068c12b404f8b3e013a57dc1bf039d2bd62c88cba89af06fc26b85950535189e2f485ef062a0dcc259862701ad29162c6859114892bce28984aa81e3033c078840902152b8e21c86b695c300841d68a67885a299c2134add9016203c3998806872f0e5c63b483d858a081c11982c102aa025a414c829085e20f256ac433085e2082138c2c504e6076c1384273804a047c1394ad18696111c2134acf843a029c0384ac98b3a1384371476384021d8c2504ab7848213f2559cab311992ad60c981d08bcb17942f5857295670c0c45f4ab186620fd200dc27b0036198a552c25101ad1936326849c954711f4624445d88ba2dba008c5e50bd60042550c33106892a7e4268a9d89ba214a54dc3890689093612681bd039d270e4e18568952b05d423c4a938b522b52547c2dd00312a362168a8b994a109a276cbe709d92a2613f829a950f069c542c515095908ae115802493870e2c4e14a8386a208520fac5c508be182a0abc15703e914f62e1853d09a52a06435896703aa23fa53fc5ef02751e961d0826b023e1e9253ec39f14f7173407b83f494f316a42f847d5872a) (q (ReplayFast.packedGroup 6 0x137c0e681cf0ef6064c1218251008206ac51b8aaf0ece1d343b682fd086a080402d865716061a7c3db8aad018a1ea43b8405b8e720124020805b0ecd022e03384bb011e0804156841b0822022a156c049008e2aaa100c0490ac9023e02381cd0326011414c82d1143213dc0248c91118a06ac2e387710ef61e5460686b90d7e2b1437b8b1318e60f741ed8a9880b708040fd805b03a61ca429986830f0a23bc3b04067808e011403382d10531019e28d84b50092011c022829909ee019c047874d0ace0ab4302873917ba022c2edc5110f85023e50c8045008e13dc14c851b0976023c0468c91118a180c3b88795111e155458f82c30a0a10041ff877517ae1db2156c0670a360ab42b3c4bb00921e5458f856587f60d12033ca1909761674024804709be073c3bd85650ace010451b87670eda10d42ed87950d6e019a2edc4bb008e073c1288739039a137c3bd81ab0e9a146c156cc930a5a1d843c2825b03aa120415644bb8f22185c20e84bb0bb52a5e1ff8aac94db11f426e849c93bf0b0c4ef4a358b3e18c2508c4fb0a0208ec536435f86be15724ccc5c71331278e2d480b5078e2c2a4e2c26f179507d617081f493331a0c16e8704827f04fc2f783728cbb197447749798b6616bc4a7490f8b9a0fd45c48597045516862cf85a1138d243620983d28e632b0c1e8422b8e6208aa476c94307fe24d2470c61513c5235e2cc83af875e0eb401248bb8a2e0dca43fc14f02ed207605b8cb28f5f11e40a88470847b08f461847998c2a11c23cbc43507fe27123c9cbc5070a1eba3c7c9b5142e27ec1fe89d88f1306e40e346cd858a077c36647218996284215bc11f174d02fe0aa82b7017d139e2488c7c86bf0d7c2734137819604da33bc3a707e515362a68437086a2072339c8d707fe233a281c49106b2140a32aca2f146a137451345ed861222ea2ecc5e70fe917266248c448843108465283cc8b7716442ca84d28b6b0dc45a8836c8ac70b3440641dd83ba124c4c345418b8e112465a44c983ba064225fc1b90399126e128849a897b167c3cb449b8bd22fba235c38d0ac5114e1cf87d1081229f45ab82e90795052e07b814a87ab10ec5df42d58bd217bc2b942af9006100c3ff42a784a22fba124c5e91639039e010801701cd06262e68188847b15045c5418987ea2fac11e84f682c722040b141658336069401241638b9a2c945c8403f807e102c2f482c5007e0b3447681530f32042a01fc5cd0bb20b1416682f9059200fc0b189790e6a0be42f788b1120e203c0ec8941172e30dc331871918122c0c17e8b9f185a064c24d84b312c9058e16282cd055e2d7c1d3842905f210245548188807f0e9c157842916be176416682c9007e05940b1418994fa0fb45f483a7079600dc175888108ae0be42dd416592b2102445785a3101a10cc3c8843b074e2fa41e582eb006e0b5459d85b512d629f444083ed0991058e1d3842908ae114c21d85d9058a0b3417c82c90e6a20a435b871102c60fec55480f70b9225ac43f851b0a4232044ba41638e6a20a435b87110d62256440687930f1e2e4c49f8c5b08d605946048163167617d459b8673054d00fe1d382af0852115c229843b059a0b242f485ef0b3a16bc32a803f03b21adc331871116061a7c560851b03121c9c12485590ad224f4456880b01920f1461682fd0326126c259896083130e9c15784290876167416282cd05f200fc0ec86b70e222b0428d865508ae114c1fd8403155203dc2e489390a42320449e403f8caa0e9c157842908ae114c21d8b5f058a0b342f685e9007e1fcc3b0843316720b4412483fb17d20f2c53e82eb006e0fb444084bf03120a8a124c59d059a0b143f984330d6e1c44560851b0ec216bc39385591902240a01fc3a7055e10a45af82c5059a0be42f685e9007e0fec5548be907960bac01b824885ab0b4453e83ed172109261d3842908a62d7c25f870706b6124c470403f8caa16bc2ce83a7055e10a422b845308760b34164803f0fca1d3421986b70e4e1c442ac8ac1115a146c640403f8caa0e9c157842908ae0b1416682f9007e1ca4486403f8b5e167422b845308760f542f485ef03e210cc59c86b70dd6316c39382d505a61ac4388867702ca15642358ac1097a0de428d8569007e1e2c3c480f7049210241228a968cab0e9c157842908ae0b1416682f9059217bc3ba88fb114a1954390890d88121f441e580cf01ba266407b85ba8e43200c2ce81d9126a198c39380c916061a7c1e28c2d05fa126c0c984b312a1195616488a5058a23ec16687750b3a0e9c157842908ae114c2f685e90bde19540ec89350cc62e545818c2d04922ad232ac3fb0eea0e9c214843b16be2fa41e582eb006e29f447083250e0e2bfc19a8c8312a215a44a988d112ad189e48784e112190abe16282cd02a6189c6528457017e1c84157843b15be195459c4adf859a1f440ec42af858a0b3417c82af101e10cc4ad42af859a0b1417c89070e42167416282cd0c4e115c05f815302220be416486eb0cee0abc4584721858a0b343138457017e054c08885d9059207c456f8959101a22bc21985a30dd619dc157c2af0cab0b4414e44c98bda1322313c3a7058a0b340a98bbc83b3076421b86548ac316541378720898f0d441b842f98b9a0e9c2f685e908aa158465b860b190e0b7c1708427070a) (ReplayFast.packedGroup 6 0x1f341f28afb039a085c3a6816515b2162c2d48417078f043c1a383c710e5162e00c84e312ae0064271894b0032138c0df858b12ee1c5c49e458b8b1600623aac25b008d1c5e1ca843d0802172c38b8595176a0a7c16880e90fa91c5e2d785cb12f6134c192851b07c22d14560471384b610bc384c395008d188e0df81cc8b1713fc54784e30ba224f42ce896f1206255c4a588ad08fe10bc1ca8b288b07102c07b8a5902ea05b42ac81bd0532240459581ce8ab3102c5508096888b102c0b88a58835f11140d745498c96152225bca5514921c4c25b80248a930bcc1a144b7819a042a00cc96100321c5a245c41b0c2a270c46b4233861620ba10bc5cb0465006610b801905431f340df85cb08362bec0e682a107ca1d340b28cb3021e2b64119c233046a30821f2c26f135d0a862d483a118ca033c4394217902a006410b8241918a05ae20d816a842f0064014c171037e172c3e6841b021e04340e680d5019603cc3ae8795004a0a6c2698181048200a408c8708803300644a84215822e2e9a102c25b0b6216741ca820501d2041c062807b0d362b1450784b71581081631183e3096e160a00cc9610916006416584e118262db41f287cd12b904de2d482050da900a60df87cd15f604dc0e6401980321384245859d0ba623f44ae85cb037e1f340e68afb0326085427f8547042e210c14d848d02ca162c13685bb10e600a452985490eb2239409f877308760a84493421784860b4417082df012e093c453886912be07544778ba9042d085657d81bf039a1f342e585d312ca1d5409b829b053212342dd80e90fb6146c4a28937087a24aa09bcb21046631d45a58257042604dc0b2401984d6138424585cf12ba172c0df80190f9a2a3c2de8901053e0b6430e8afb039a03bc0b282570d060224230821489172544245896080ab171c16e805489172014245855890571e54440448b89c225742e884330b3a172c0df801905a20b74415848b09a6146c02e8964905710cc35b871112be2ffc4b2475588220cda2acc805102a20842ac45478666151c3aa48218f9a172c0df8263053e1c4e52487128ab320543e681bf0ab22bec0e6824311fa208421989509043229c0c9859d12be198c3738b030cb230b447780c5019221a449b8165082e2d6240ac9610e2f13844ae471394aa03bc012455992c213844a885d10ba629c42ac883f108e172c24581bf0cb6134c4bd882b0a360c9421e818d0e261c5c35586b507c20f9c3c38393072a03a440a8bc310420a645f28bfc8ab325444b08a7109c21564245895c8ab313844ae865b086617442e9859d12ca15644a2465b837e196a1c3c387012d156621e86b70ab129c627084ff12b929ae079809694ab06e40ce81cc949306a46054a198e9a073241acad5086e20d233bc4450ced278e1ac84fa93bf037c632453f8a7e322c1c08b8a81172a4c2d4808a938711445a6490f8f0a0a1a296c52d0ad1022e163808a91c329c430448d7952a025a02ac2e500a923260438ada8c1b18340a78b74918b0b7c470437f86fe309244dc1b900491fd620a87f4808b01144f14731808a1cc2447c045121d220602288d6875f01141d7422b808a08aa273c04509cd114e022845290e70114585483d808a31c20b2c04502c920be0228b5682c701140b147c7808a1f1a2b0c0450ac11fb60228c408fbf01144e14365808a0d9237ec0450df91f660228a8a8f9f011460b47c3808a306a3dec045157d13a602284e88f2b01143ec4791808a2e0a19bc045066d1e2e0228a548a6301142984785808a2e8233fc0450cfd1e060228bae8ef701145c84775808a20f2138c04504e11dc6022889a84e70114139476d808a2eca0ddc04503750bbe02282ee8ecf01145244173808a05ca328c0450ca11d6602287588ec301144394267808a099a3aec04511011d3602287ce8e7301146334737808a30aa106c0450419012e022804a8e5301145c643e5808a0f9204bc045012d009602280248e17011456147058b56277a1d4c49107511bfe21d86768d8709ac16e8bca82d7011430a816a8473112452f882f0855063e287852d06a21c2c55e818f0b1a08e4382465d8a5a195e2e383dc8c2f11f42dc87de8c0b065c62744ed96fa10aa0fec435060613b42bb857903fa1272301c193018a2f3a2eec37f189913fe0df853c86ff1974361405f808a298408f8bc306a2141415c86fd09fe1bfc02f837083bf077c1bf8bc48acf235405382568acb13c415c8a608a670e2c5b044f18a120d445dd84ff09161bd225dcbc31506164c1a88bbb14d610aa1efc045075e1d7401243538892164c2c6842709e60f7210ac21506a613c41ef44b5808a2d9223bc4490f3111d60668306883f05d423b43dd88923052183c0450fd90b96022819d0f9e124446b42ad8892185423a4201861e0f2a068c04501c203420d1c61b0ad1050e1728306811f0e54621408d8a1e29e2045cbf70d05020e1638c9480cf06ac65c405b85fa2fe2024c437152d011e0a18208808b011402d808d0106011c0d18066808b01143c8841f0bba1074464404580b61e2c0228781011a020c024804700ce073c0c98257034e1dec03e86bf0dee159439b40458092011c0228af509a9016e02d87810f7a016c3c08067008e01240e78251068229944bd4067808e073202dc067097601240238a190116))))) (q (q (q (ReplayFast.packedGroup 6 0xe2c539436785c6024c1ad8366899f002c286865100260dd43e185a70b96120c44044c198da0d1404483570f8d12e639c876d095512de01088b683ef104455840338066029c0fb448f878a031415b408b811615b2228c0f305b60a62210c7e7116600ec42c4407819604220e1c5cb0a6e070c26943e79292228c47c8b9b10c90d9e5e38b3108550c1626788ec808314343288c33090e163453a8315068e01041f28411038a13342b642ef822e030a173c2f106dd0a3e13182ee80031a64000408b9192221c045855484bf14344c9825510fd0976044808b812605da00cc5c705c21144305400f80520842005c019001e002c045821082530e5409442118c36106c1a28347163a1b6a046c435102d022e014800e80970c0c38c400f801e2544005800f09be254a007c00f0032084414b86130016012c072808b04ba04d4046895f0b3a257445388fd124e16c4240825b08622b4c1c987da811b137c4b38613011904d624783130ee50236549859d115221ac47f894704b616cc12f843112520e842878313011a04d41e8425f88fe318c1b3425d8c262a4c07285a90b8e07d422e839f080e18cc1b283cf06161b543c4876080970974007801904220a5c005895d126e257c2d88403085e12040258743128a23f41ca859d0dd6310c50780c51826229a12ec00f0032084414b800b09be012c1208939128e10bc1ca825d025224a212ec9670c261f2c552851b13322a0433040c7885e10c44bf404b8032003c108845d082209343ac8a58801f0c140078951001e201400c8211051e0a5c2d8800f15aa24dc4af84030902012c4a2839509d6229c5f988690ef21df42ce815911fa08245698c4303aa097c152825d018e0b9c5e9404b8032012c108428f851e003e00584df001e254a14bc505052d003e0078305842216a42e383a1046606e40c181cc86032c0443a42978c2614b2120c401080626c2007c0190422012c00584df0f06184c2ce877f1272201c0ec8403128e16cc1ca829711522fcc0ac88ff041209041528301060a097c12e800e852f0e542e38755019223fc03d826b05ba18b434d829d08761302025c61303ea11742088a5902ee0d9400883470096074406b829714ad084610883e712a108ce20b8be904662fe21f3c21112ca108425b85b10422162c20b8bfd124e10c44a284010b3a0f9a210c21112a2108425b85b1042225942678937015a2512236c3e10b6908161ca843d085e16c42ce820504b6058423686b10d661ba435584b9187d10862a3800b084200622a3c019049a14fa25bc211051f002c4ae421189be002c4b685d304220a3a210c26b0b1610443d48901179606e41a2834706620cb401b82d9064613a43df805f110d08462d7826b09be002c4a98421128e08442a38c6b1271084626f800b04d616bc210894712a6167410885471272105c1f3c43d06421adc0b086a9021a0f9c1a2442192a6173407b858b08222f2c086893905a2058421786ff0bf10a3e26f800b12da174c147401d81be12dc185801c851f16bc00c824d0a7e137c005859d12a6251c14785471272105c12383e108422fa422b83830f7a265c230428f91fe2c444548713127216a420b80d919961f6c085810f0636163c2cb83a5051e2ccc14d424797d2329c5398153048e04322a3c5af015914fe2e680f70b1610443d48a5916662f6c4e28beb07ea0cc41a3875916b5012e288804b0ae50e0e653838308af0e8454643e38b26109a1f0c0850e8905162d483a10b3103ae20d8a94815b10bc21e859d0dd61c0459d8c5b158a1a9c3518147015a0632030c759012e012c03040ad961a0e5455680ad07c20f8c075863f02890cd63ee89b8863f03cc14c430f85be025a16cc2d905b6025a150c2a1079a0f2c187882e85430e8c385882f063e0f4a107c16d0219072e30d850f0e361f7c5ea400b8032002c0ddc1bf0a7e06ec22b80468377196c2c981bf0a7e0cd4107884903760d940e580390681002e00c844d0542002a29fc53506661362150c9a708360a841a28afb066609541068b690219135e3df809680171f340df85cb07ca286400543e7864a03a41f3400b80320a84168800b037e16743e6824d15f60734121825104aa064c29f84d70326172c2ce8547100624d4433841715962ff4492454784222ce421e8933026f0e8409b421183b21e3410844d79282203c4388acb0f1a24c2150c1bf0b960a6c26b82990b760e2407980468017006400582a0889b151c58d82e1008f0d9457d400b87621f340df85cb07ca093457d81cd04a209540c9874d0016113429f8cb3008e0fec43f810e808f06fc02388a3114a1c5c4584047876216740ec85d10b060e5402382791885160e40080c90b1114fe2e585830b7a1a0c04b85050a7d160e63a82e301e60a7c08380d50eb911360df85cb09ae0a641998a6a854300640df824d15f609540058951128a1c5c4b2400b8a8e002c58d815d012d00a620580f70b062d9c226863b07e229645c28780803300a415080188b17101c1cf8a7d15d229dc0788c7914b20cc4196802511921cdc0dc81ce8543138c26f8968852f03dc2088a49096e2954196888e805327c400c84df09c600a44b44241886e1c22014c29700520a8414b4029848200a214bc01909be138c2c58968851f06e4147802506160a5c1a1477385e20d022c5c5cb037e) (q (ReplayFast.packedGroup 6 0x2e7215dc6230002002c2e382ab837e120c2d388950f9a01da130c48b089e1e62111c6130ad1045600582ab04c2088c08a81ab02cd045615582610016000408a831d061a1d7415d879f15e22dcc17c42bb84460aac13081668447002c57f82ba822b088c08a8291039904f609e84e1018d0aee005800104ea0bba08ac22305be045425784b30b26179c17f82bb06810bfe2e38607174a2f72111c5c7044603ec32885e70c160fb41f5833c844704542e38223033e0a742b085e708aa182a111c4af096616542f3822285df169c07b87a9082204341f88bc1063a0c343bd8163041a1d640e88b5b095221d2174cb670c760b7c5f8854e85770fa41a342ab8002002c30981f508ba02bc04b82a384aa2fba130c00b04bf120c32d42238b8e0a8c0de88e082fb08fc04b415f86ca2fba057c2df0a76282a01dc3190075000600080ad8962002a01dc413179a00ec1d183a500ed02862188b270319022e2578593090e122441783d0805725f4214400180560dac00084e1001600ac65c81ab014222a2000c00b005632e40d58001014222b2015c0a10002002c12f802b0116138410a88c681170854465402b80160854050825f02be002c00080a101160ba401588f28117000400580a101160bf418e8315015a234c45e83ff072a0c82056c1ab015900ae00580010142022c17488d307fe028445580010116234c1ca825f0576002c11188410b3a0da445584810eae1d6c45e843518862b4c3178209187a00ac155817d015e0bfc13042e9835629245e780cd0f9d088e474821583562924056cbcf180603343b640a185de1384000800b014224e4174822281430bbc04580ad06d62104005870f05fa141c1ba84e10ca2158418a85d3042a028421a84370816205a10ac98901de10d438c80c50192085441640ad85de138412f896d05de138412f808b001602b421083ff072a1f8417e8315041210d4494424182e2043a056c2ef04be138404580ad04820ffc4f040ad81160bbc12f884109c210840568952884313844a3440b81de0e660658214844717ec2e581bf04460e245378a8885df000449e85d308160bbc045800b0e1e0bf428383750002204c2b08651062a0e642108435086e206c20d8171080d108628380a08733262c21a83988817002c177870f0002022c4da82fd0a0e0dd440985610ca20c5409e80a1073303bc38c80c501920854418436b80160ba63878cb9035a141c1ba84850b4e172c0df822305d21d7444042ef8002097c045893d00020bbc1b3c3ff12950bbe000800b06d20bbc21a892c85df0d9c0008813129625bc1ca82ee86d31b6418a877286cf00044b44321886a0822050c39507fe0284104847b0e5d0bbe24080a18b3a0282176c59504de1ce425742b786820bc41b6425f8002002c2e581bf0bf6088c1c48a6f0016172c0df8a88840b045420581af0b9a144c32880fb0ced06be5c08253035d059e456815f89c222a2063c0c7132210d44dd413d827a26fc2188982827b10bc39241158b9a169c242850719721c3c0398a8706ea040e03b867f0f0a0bb41358a10811703dc00585a7011606b40cf8411111e0cb43ae88d9016f12a41a3408b81ee000400585a70b9e00a420881d1039a043430e81bd15b214fc28a8bac80ef06b40cf802480831c2c020403b895e164c1e5400f8ac22202000c00b0a1a000430d836b02061f0c00782550a1a19442e58697037e00ec04b4041905e274201dc0f9053d0006005850d0ca203bc0058001146e163418c84990a1a19441b480210f8618cc14f81c50ada05341a040018016143432880210082000401d85bf116d01ce2d3848510e900ee000800b0a1a194400980410f8603bc065824d020e042c0b7807300760b1c08a813c80772ccc5f582ee8003002c38e84cf00161434328801306ea1f0c2d38001090a08ac01d83fb18da024c260403b80161f0c28686510026169c1ba8001090a08ac077802100ee097c2b681cf099a0d1408282b700ee002c28686510f86004c2d38375000212141158161099e1c3c17e8399051e010402983490b0e167405b8941011630dc42e803b1181022e0458940816f161c2ce80b7126a0c8449940b79082022c05b815e807700ec10483950fd1057e45180ad114902de064880710021fcc10288028117161c38c40778116002c286865101de041c06280010e1e0bf43e1839903260a3c020858700ee250424786a50cda22c413e880f0b0213aa03bc08b099e002c3e1850d0ca2004c2d383750002121411588410082161c2ce8b270016143432880ef020e02cc0098485008201dc05b87bf0ada13ec4c9835705b1022e00083990016014c1a4850d0ca203bc08380b3018a133c3e180130b4e0dd4242822b10821c3c17e8193008201dc1478587011625041e286a10d4a1a4c336854710ba23040b387f08117002c242850d049a0dd40f384fd0e1e0bf42ce80b701161c4205bc51b0a1a17dc2fa82d10876264c0af80ab0a61022e333869d078a108461688f680030e64005850d0ca203bc14784cf00821f0c29b808b0002041a045c25f0115000601080b3016e0d9c000842c86cf093401083670a1a264c2b6852d0aa9151e61689068a6f1f240a581c501150e66005824d0a1a1944077804100420dd43e184ad197207444c7825504be041c0a580b306ce0e6416c8bb70a5b) (ReplayFast.packedGroup 6 0xfac32a465b860624fa325ca2f141a10f44fa40818b3e0202134c50504d213ea320c0210c590216048808504ad06664ff8a1b13ba0ff40cc463f942610f44fc404b8b0e1e3c4ec8a23009626aa31ecae1004918263048b9e89c7148450444e18e922bb44d08c0d0606272a1e2c5d50e4e1bc435d869d07890fae1f584e109c6287a1e2c4a3078918be0f3854a8c5b0d645334627812e0ccc1a24199946626b44ee8199144d187628186f507bd18661a78ae68c1b1904214460b86062762304c16b0cca122a1e2c3c513910fbe1fc810107dd07ae0f581908bf70d3c00f454b8a9613f211dc23b03cd17e625a84fc8987075444143dd8902149c03a83db09850e161c28936835f2ff40d7438587fe251211cc0190b8e17dc22483dd09da0e141ad8239004204822fbc2dd0a81170e40784371281099e1338932883f00642e188c5083e025a2fac63d0f2a1dc22e9c5b10b66251a2bac5c70ae9174622b8b9e846f1ea407b85cd04d6240434581b9046e13a40fb45bb818a18aa141c13108f104ce14182870bde17a406d837302661a222d0c5b308022e7a245c48b085e10dc41c45919546259a260c6f30981162e24e857d078511be201846e899b0e54266458992a6100c49c458387f610aa2c0cae1003d15d6309860a8ae72e7c2b98921086224d22b9c59d0d6e328421a89248a9f08845cf454785fa1dda29fc41b0b360c5429d86d880672ec401940bf817e166229dc2f1067d14de2f487f481c70bf450040599246016449940d381c6034c3b64535835629d20edc70b03b6323a296c61315250f3613283cc89d7168c57142178462085a26cc5a3141d07f620181fc817f164405f41df858a077a00cc6150031133e2ce85a086c314741b0401b8b46006a266c42f0ea513062cf8662897317343c544578aea3022038c3a700e10e0e22b835b012630041c140bf8b2e02fc52f44b38c9600de01b83228953165c1d283a30e9a0a1a253c80f087224c21f4c61b07d10d9e1b3893c894b255c217893c89372bc4247cb2b038d122e4de84331049122650a842f13ad11d652a802484cf10dc400401f84ce007a22fc305173d10ae17e83468843236c21788c687db106c1f680cb0bb21942209c8b9086a231a00fc767003e0c1a204c34704de0c8a1cfc41b073d0fb60b88c5887d7289426f8a2c87d3104c5fc8bfd14ba059c185835a87cf24dc21b8804879b0b0c23a89f6873f0c541a3436b91460ffc450432f883611da12cc259085e10dc41b4259937610cc411408d84b22cf404640ad815a0cba1b4c0c916190ce619c8827086626fa19cc42f086e20ea19ac10f01620432197c9830872209a01ac31b006a0f4a190c1a503360c4638582ff882e0f3420b8c5f105d0bb61a28347065e0c8a0abcbb118ae00ca08ec11d059610ac2cb81568597047421642bb929e0ffc4a042a78b8a025c5b4845f07e50a363d0895085170c0c49c42898cea0cd2142cbd1128d09be208881884b32cf44114249910e1efa09ac7070269038636b88c3086a22d2068c0e103520674068422392b610bc4a040e185962dcc14480e104cd0346165826701a20a1210fc26505862bc45cc82bc843b037c51e4201980e06c20f7c927087220120b5cad5106a26e2019c51104a2126c30c81a7054e087c309803282131634084416788ae2fa205fc449017d057e4968439101502fe05f8cb4827b10241cf8201105e1f4208ac5af0bed02b621b84351035022e3ca84d2805f14d419c84d8800302b4000400b8632022a000c001001600bc081c4850a0e32e43878a8706ea06b424285a70b8e040c13788808207141c24285a7020500be0178215001504262c98449191a0f72060c0f9053900be15d81150002171c00585a701821854017819f027a106c1b582df05ba0d1c1a284a90e720c340a68b6b016a1834084413d8c2a00642e38b7b02bd00be00080c10c2a0aec08a85c70016169c111841b14ea0c840e6836b0b2606f416e8291068e05ac0f782ff021612941a28c6d047e00bc124821c818300042e3800b0b4e0bb40d6819f04b209bc06084a911010306000825904de171c077829d05ba0b4400582bb05da06b40cf8369034e064c08a834707f603042c9847b094e0adc09e828d018604440b3859d0516174413c85e315a60fa433d839507cd0a36005800105760bb40d681a70b8e045412c826f01de030425382b701661c52145c3eb0b02096c6218626818300842d384ab016a166457985ef020e030409c825d16ed0966005800105760bb40d6819f06d2069c0c981150b8e169c3b680770ca21ce418885e7027a0dac16f828b039e095c56c808906821d2c12c828d020e03140b383eb8b3a19a2145c76d0b4e0a2c440436b8b8e238430481bd046a073a1b4c5c70a1a184c25c83e5038a2fba176c00b14ea00042e3811504460c842c982bb03a207340de81b9090e0dac17680ef131e0b842d382dd03de0da4252813d07d608fc1f680b314c50fb60098107018630745b8817687d70bf416882ff15b20fec08380c507d61c6446384e111950fae38c862704b60fa62ce862710c630ec49d436994020da21b5c6510e7214541b4c25701122dda190c1cd03720bb42d384af0b320c741d7431186222bca17fc1d115b2043211fc24f03a1088e28682230a7202bc2e381f9047e165404b82ef85c2))) (q (ReplayFast.packedGroup 6 0x98c5ed8bfb01ee07840de8021019a0eac06183cd166102ae16b81a9011a09a406680ab020a0f34228814d0a5e0d940e7414d896a114428285f909f6078c1aa84d6820b0b5c0d4819d011a0be4082814d0681041613480cd05ae06a404685050bf2093455c40ab84d2033416b8b1116a602340e282d305ce14bc636852f020a02ac16c81b50a610afe16c82be85f70b6c0da42e783520674046850505710b4e16b8269019a06a40ce808d00060b4a0a6c14d05e21a4a134c28305ae06a40ce808d0a0a27dc58785e905ce09a417ccb5d064619fc34942e7811a2c3c2f485050ad108b6131829f169e08b216bcbcf04c62dcc5788283011a06462d58a49019a0642129c4b503da00920f0ca4904c616ac5fd81b906a5064625a83390b1e2a341ac8357004a06e40c881e100560a64079825280572cc401542d3804a0d6437e42b9896a278c0124283852e0232129c365038d02b615c861c811b02b4046801d87f60072056c821015908b6131849b053502b604683fb04c616ac524822d15e20f340ce83af015a17341798a7a815b02b41168af1162227dc0c983cd011a0fec000830504a60d341848bb905060aa2129c3850b3a161412942a986120b9c19e425395d6138200fc19d1492007c012828116b108b6056822d033a2c44524808d07f60ebc154874d15c2299c33f825306850aa61fd82f8845b08b40568a49162202341318bcf019a0aa4117c1b9038e02141178b2b176a0642154c3af004a299c570825305d60bea152c7af012d08b604683fb14920be402a822c84eb171c16f8b42845b2c44056808d07f611241be8304828f327c34b806f06120dba056c2d3079a12442d58263011a0b0c57889f7033a06a41c483af06b2051c2848bc3015a327a0a3cb110b0a0b4c57881a913ee03340ce808d032616ac131800105860e2458883cd092208ac1ef843b075e0d642168111018a0aa42ce8275070a27b438882a50cde19f415d8ac11626178c040822d05ae191c23e8147024a201a1c4c5c705ba15c4661829d01662eac1c782f305f50d4e25a822a85a702341fd82d3033a0d4c1408a49162219843f6435394922c445ac833b833a0ebc316874c85a70b4c1d38b111492023413185ab179e2db406684b50672163c5338359004a06e40c881e1060a1a6c12b81c6867322040dc887903210b4e169808c85f70fec1a142d394922c442e383fb04c616ac1a982d305ca0be60668b5885a7292413185ab179e2db406685ef096a220401181b9038e159c2a5808906760cfc263832284b31c9c4b2417989521cc442b8b010711050e39d8a8c826716cc2d889e8811b0874588808c81371d043d5408d84c616ac524809b15e227dc0ce80cd011a172c41540ad871630c2046ca4901362bc40ce83af13ee033402a80c503260f34161800104c616ac04685cd17b600a407b82f305ca0b445ee843b0e1a02b412c816b091616c433240ad973e0eb42bc8c42811b16ac42085d50de21aec5cf808d015a0ce44b08133181a2732046c84107ce175437786a70de21aec24f807d0cca128c23d808d05fa0d345dc842705f61b3c21d8325139628e44f9405595e20b0c13185ab00a9026e410809b0002098c13a83a71082175437886bb05f20efc0a180ad12c224f4099c43710963034582819305fa04ca0a1c3e71082175437b86c50de21aec0bc84370872170c1528267127219c41bb847d160a1a140168143072105e642085d50dde2b1437b86c509e2170c1528267100e2b74337837708fa14841698b2f02f213121dfc001173d0be600088410baa1bc40ec853a81372084524809b0087010c224409b8002115c17c858702d60ce412c848b0b621eac33283970692064c17e809b16d90be6000859d0a761bc463d85d50aee15e42d986630d7a1a7c17c8193093e257217ccbcf16da031417c83bf136114ee2ce86b688af00041a984570b0e05ac12c87c50de21aec3558b0488af00042ce853b18f617542bb85b30cc627a441689b10d7a127c30184568a7716745a344f191ee10dc3f943a797b62fec1d381bd12fa2efa224c5410032112432b82df171e13b21d4c351033a08ec52482630b560b941d780ef131e2f0c53484f086a7292413185ab05f20ea400f40438b8e098c2d580190892195c1a984ed1102010c0ce898686db14ec1b645738ae61bc2358c5870d6d1aae17e8afc8d5310444c046a591f610bc47b41e988921c7c1ef4145896a051204ec09103d20272350c63913a9049e4b8812710dd18c64b5892f060618c233dc317068d16d62f385b485db0bb433d426984d20d02143c1ab03f2165414343898b56243a134c2f1029a0e2401182f504d2048a34dc41b0bd22a522a5c8d504ad13e625483d089c724640ea8892830f0254044854b04ae061c0e344cb85e62bbc3a544c386ca0742244c04f14650ed6101842f0e42132c271848886f7275426189108407080c1bd84f884131b9c38c82090d7e0ed230cc30906d907b60f686188d2f021c04485528d271244134420393b6080c4eb450382ea04321d6c9db14822722165c3ad0a06078c165809684332b3c10c467b8836102410842ed88360bb2094c6630f4e04a233acc390b0119a612e8c6c825327544d4812913f1199e50d89ff135a0ef44ee466180420d641d78a6684771424573823b09f5195621b893e87d7) (q (ReplayFast.packedGroup 6 0xac57881a9033a0ebc4fb83cd019a12441ac83df085a111c0568c3100f2179c27780eb0595013e0158af1035206741d781ab13ee09942d5804f0f66171422a806703c21252033c4550b8a06a413285ab0e3e0b92027caf90056099416189e50c6e00ac13289e502b200ac57881a9033a07a4025c043003a00ac57881ab04d1010e584802a807b133c2a6803d0dce1c040258b7f0d7e1a8c03e82d6807b133c169899d108a2f84449402b8086177c1d3803d04c616ac015804f00ce06740d581a90285019e2d5802b0086098c01e804f16da08b42f781b900ce024c2c98a490671024e546873b0b31019e56b84ad061a164c033404f803a010c5f9802b007a03142c7858d151a0d2403382eb009e1cfc0c9821d0a9a024c10882f4809f00f42c78a8d00560d240218bf3003a08742a68a45099e024c10885c90506013c4b84093899e153438086eb05061a5435186af0cce0b9c15889d5109e26a40bd8898812317a420d869b0549019e546835b0d32024c6008428805700f40628043003a2fcc13185ab00ce037c2a680910056064c0ce81a905020bd458c83af06762a3405d8a7306ae2f1c14e402b8b5600f4021826317e6019c06f809109662db411685ef000600ac14e80950b261dcc2804095816216ac5468c0b193900ae0de81b9181600aa048c03d01be019c2c78a8d06b200dc3b9403d84c600742d58b0f179e064c0ce81ab035208742a6803d012a078c048829f05f22202048c043161e2f3c01e801d032606ac10e854d012a078c108858f01220a640a9842902b6183204ac4cf02f902462c7803d00862f3c0d5821d099e00742a68bf303520674168802b01220254090802106b6109c5e38211026904862d6858f14ce04841a484290c1a10ec10885c905062cec244403d808608745e781a9035606740da803d075e0c8c0a9826310ae10a42488b6b06810c8e5e781a9033a098c14f829d037a00aa01ec043179e2fcc0d4819d161e163419d803d01de17bc14c81e3042900f62f7802b007a2ada07cc15301f218320a1c3af0286220217cc1530e290a0e5108a1d0506334203ac07512e105f637386bf02fa258a17ac4cf0dce1afc4b182d316fe01f416a428f8b3e1ab210ac1b9037a18ba021c6a915f2010c06f80cd01b616ac10a82630b8e2954265828f09660d0210ac01d0086037c10a826305db09d41304215842a09a2173c9f5139e26941de8a0c85af27bc4e3807b14090b5630589aa85a71c0437386a30d7e12842be847d0786273a021c01d0b56280c0218263179e2f7c10e8af90472161c0c985c7099e0b4c22c874b05aa0b5c39e812885af0fec63642d5933a2114449828317c10b4e26786eb0dce1abc35f82d302fb05f45bf807d146226ac65889d885a728845118a1d050618e2130c41b04c10a5e32d892e8507138c5104043852e2be4524804300ce087400e826880871974021426992ea258c4b5892f129a25643a3893e83d727d44e783fd141906d60d48b5d067504d6267813512e905f62508c2508fa28a2093c97512c6049c4b5413592c618c449f401d97e60072089c02509d202c41f940ab88b6044a00ec21510420072046c5cb037e139200ec0ab003a0b0c04685cd13ee2bc41318af7016606a40ce80250b560bcc274809d882229ea046c0ab04c600741618af1033a27dc57b80b3035200940468159013a143c3828683069a0ebc072c46d084d027600e8b090156098c00e8af1033a30a4046801d02b22104055826305862bc40ce809d13ee2bdc05981a9004a03140c9800105da09241268587012e0cac1a2834107f60bf41e2401d81ca02ac5fd81b9037a00740838bcf019a06d200ec01d01ca2f6c046845d0c26052c10680d681cb023400e813501c905e623481ea81cb023400e80e504220fec5888a49068e2954636830904ba0cd45774155803205ca072c08d04222c44524801d0156000404680e5108209240378b9f091605ac5f187b481cb023452a801d1492143c05582630b56171c343874b06820c2400fc4951101007600f8b6f003e00740aa80ab003e039404683e910820004072854e82ab171c00f80ab04c6292406f8bcf033a05e200fc1550156007c0be8107833a16ac5ed8bfb01ee06f45998107060206d20aacb11000202ac0be8193003e05540d482ed0119078e0e282d482ab21042ce858702aa1b9c14486bf0e9230344f985a11411078617a83ee803f05f400f81a90822102200fcb11015600040be85c70326098c04685ab03c607841fd8549003d078e0d482ec83c3161c30485770b6616c404089e882fb02ac2d58bcf02fa07842e68301045a06e40de81b483c305f41318b73000202341088841060a05520dac5cd04c616ac5248bdb01ee25f411584e9004a0bd41fc407191b21cec038402b875e00aa0bec08d015e06d422e81f502f906d60e6808d037216ac1318bcf019a2db42e38a49099612cc2f781d10d0e0d0c5e785c704c6040414e82e106c905562c38b9e818706a40ce8263161e0b545db8255038a094c29880f909ee0a6415a80c2815702ac14182d703520234282814d05860f342fd8618829b06a40ce814d036a1414587825301de0f944cf82990b1a2cfc0aa8c110a6213f20a6c1a9033a07140a681b5819a094a0a6cb0f0bd2035a055c283020a0b5c0d4819d0156037c3858c54820b) (ReplayFast.packedGroup 6 0x16743318b0302a6065c00d84670101054e450804d1151006e064801b127104262ce86630d7a00043ff87e50fae0c0c006409d84d6142c50382b3013a1e4c223835707c502fe2d483a1021202fa0a6c2fd064a0cfa0a4ccbd1141051e38886df08c61692069c0d30c65050e23f86c70d921aec32f86e106be31da09ac5210b4a1ccc307814900dd04c60cb8a3e825f16743dc412788060c0c60788030afa2c52091c30301c901fe51f8727032e01fa090c60f08762e8a08fc60f07b60e42076c197001a020417e857f01da2432051c55b0145041e20d8626820b124c61741018742190207cc405035d03ae2cf864c81a71f6453e401b89be006a066c59f0c2d017e02f85650975029e1368560813b029c3ba407f911a21f40fe88848017188c03f800b013a0334257409d863201fe04e8a01013a12642d380d30296073425781d1037a16542c6807f04ad0276005809d19720c7428a84b70eda12b204ec2fd00160c3418e809d01f203ac1fd80d3020103ae005800101c616c42e980c7082203dc07583f102c61d64080c4071136073207cc41b001632e418e84b70eda1764256409d863a32e400581f9121616542c6809c81d71c9c07180e50c91038e2b985d4813b169c25b809c81a30b7c0de885a8067111c1ab824a8017002c01940bb85ba09c205cc1b9099100ce00080d1017200cc05d8a850b2a09d413083048177174c2c28b9e806732e401980b90ba6161406880010b3a2e7c542847b0d6e1b1c0e881cd048606cc05d83ff040601bc26289cc81770aec4a580bb129100ce65c803301a102e661180d1007e32e4071851514020c7405c821881c7000406880e307f614543288a8503a203ec4d9824f13260cc416c40e38b0a1c9c4a080e301cb167435b86f10ca6175206fcc371161036e0aa863a81a3000406d80d10b0e174c22f40d1997208e406840db9846034606880db01be0c14069814a81bf000406880db0b0e034c0a58841173d036e0688587000207e424c890b090e0c7406d8841173e0fec01281d101de0cd44c7825d0419036e2c68593082203dc572814b03ee058c39b81d081a332e400e841b01a2034c087833516b60d1a069c1d1039a08c456c40d18836143430d81a31536048a066c59301a60f42061c16717d22fe417583828177147c03740b996922a140d08b35176901762ce85af00b902c62d987d2815b04c452c409d8eda220203fc0890e9d0186288861300c214e42b7407d83062de203cc5450a86025a037c59d0dc501561ce861e805700ac4ca404d86062a8a00bc01716d5012e4fc8a1307fa2752021c67f0e1d00ae1fe898c803b208400e401f93820c0c4ca401d8bbe007c1618b6d035206742d58265003a08ac58784e90b9a1e7c025801f00aa041400ec01f05862c3c5f9826500560074287804301a21a0c64f834f0a5e0dc40978063057d010e00f8bf3003a0564015850f0e0a0b0c5b681a9033a2c3c132804315ee0ebc0598307069a0392021c01f17e600740ac802b0e0a0b0c5b681a9033a0f3464f852f05f60ebc2308bc2803b007c132807f003a007c161879f17e601e4021801f16120b0c5b6819d161e2fcc132807900562bdc0598307069a06a41d785ab15a201bc16c817500fa040414a804d18dd01f620d850280df007c13282c3161e2fcc5b6807915ee02cc18381a90056087c04381bd00de0a6408082a880f3007c02a82c317e62db40d4802b079a17ec0a3405585862db40d48bf304ca171c16e857101720152038c9d5086e213a00fcb11003d019e2178958803f007c03c807d00ce041c2e682630b562f3c11681b900e101e601580ad013a02b403e8079003e2fcc131802b019a036c31e81b9045a16340bc40ad805601e400f8263161e2f3c0ce81a9042217a40f1863d075e03e45d38299056a035a03ec079003e2fcc015814d00fa01e400f8263032101f60158079003e2fcc0618bce80f300ac03c807d013b06a4140858080fb01e400f809d04c62fcc0158ae1019a036c117802480f302745f9801d179e06ac03e8079024d02760158509003e2fcc04e80cd01b612d410a81ed0e9a094c0e3818707ee2af204ecbf300562f3c0ce8351047616341d4407d80560c4c27c401f805601f430989d3003e098c2e3802b00fa143c30985ab15c211642f88281019a036c0498365012b1e2401240938b8e0bba00fc2630b8e00ac03e85ab179e0a1c0ce81a9031e007a03ec07d00560b2433a407d80fa03340158ae1149211d203ec02b15c2171c5e7819d04c62f7c524802b0b5622043a683a9160101e632a880c803f2b8400f40678a6a00aa027c9150cf227e2021c2f7024d00f640f8c6c80572c442d5802b04ca2bc40ce81ab03520ebc01e85cd0456010c025c49505e60272021c04f020a00f6027802b13ee031457881ab03260994161801d0096010c0338587007a3014267819912e21adc38086eb0e221a8c357862105ce0b5a01ec04300ce00ac1618af104ca279402589f7009e03140d58193003a177c26781990b921ac401e87f90e221342033c211003a012c0158af1008610740d5854d04ca2794093404b8056013c17d8af1035206744fb82c30b56012c2828b19019a0ae4297846107bd012e027802b15e206a40ce83af04ca0b0c2d58067009617040ff82e50922047c13982db0c19012e0258067809e)))) (q (q (ReplayFast.packedGroup 6 0x207465981a50ada1d745df807d016621d4279815116c1009e08b800701fa01940008007092e03f408b8027034a0d7407b8411170e052c3d481050246154c0514027822e001c07e802700cb10445c3814b020a04b40e84027800e045c01f80fd000206941ae80f703e210445c387a90246296c073881d004e1dec5488065054d00fe08b8517000e03f407b803f0b9a0fec5c3814b0f52041446480e7037204b40e881a519661dec089815d012e1ca410d811f184617942b6824909ea02d208fc497000e03f43d480e70b9a0fec08b8b87020a06e40a5812d03a2069408980f70ef62324000835d023e1bd4051412d907a04b2051c0e703e2069465981c502821dec3ae8b3317920c045258a4d14a2089c1bc80a2825b0834096411f9846001a08bc497000e03f400081170036064c0ec8a3e822f0fec3d480e7006e0d1a07ec7070036066c229406180c20b8422d8574800f03f40a183050ba600042ea86f1028a045c08f800717cd05162e9800101c503f60a185d30002076407e414398d61e34190801a80d701ac18b88ba827313342ea41358b2e0f3a095c2e1063d049e3d4814b01aa04ac0b4816f082203dc09185cd046e025c1f881f705c62faa091c163065a062208bc5d3060a175437886bb0246045c21041238de21aec377859f023e10bc4a9894308fa30341ca82770c49047e37886bb022e24e208ec8b31196233c1b1869080b3174c08e85d50de21bbc35d869d00b21a9c08f8395064e05341e0411f9272250449e89210d220d8c582411d8ba60d9c15d8109086a0ffc49141098b3e24e4084893308fa09dc08d86e907ae0f64468411b8d8e1c4408f40e3860a038a08bc0071609042649c8377126503e607c8901091e216a082c14b01f2216c10681c6803300640de82608203167c3318aa30d3e251c40383691271006600c86150b8e145c20d83e50d121f8423881750612113c0b280ed0f7a1ca41b840fd860a13042ea405d803a161400d8193000201740408aed08fa0a2a07cc5cd003a1ea41f28cb28183025c17080c081e3004c08b80cb027101a6034811a81a706c40c086e480c714241a8844708960dc40318097047a164c25a811714c102fe16380d30b2602fa06fc0d50db9034e1a88810817f0d4455e8a830232047429940b985a21a32026c04d18b902464ad894101be01ec4a7405f86a22f140ef859300bd021e21e87868037002c00d8927003a024400d800b010e082c00089450b422542043c0910036002c0f78805128a021c4af80b90472259205cc8a7000216cc39384eb0d8e1c441ee862312b9021e048800b003607bc05c808712c902e6000872707f60e143118bf912ba084418d830b12c201042908ac9037228ea048c0d3012102560dc87c88123007400085cd01ee002c00d8805126e229c06481ef0ba20fec33b80fc80df248c4988a431241006e00e801b000201bc1108585082a0e84014847717f20bf431182ff042206e40e38243094e24a40af8b050a421aec36f86ec80df024400d862300de00043fe8925113e248c494840118f61bc435d869d06d2248420b8095125a151c536409583a20944553819710c10246208837d01a6006c311818b0296058420880f70b9a01bc0008921124a100c37f879c80df006c00080290c46084402e861501f101762e9859d0ed21d9444f8923126224a4496852106ee01743698c4b00de065c22084430449013613b808080370134110801d0002013400d80910b3a025405f84010c4602e44a340bf8c4602fa04ac01b00022e7c31185d281230c1409189350b4224ca00dc04d02961ea4464825d003629f453b80f101ba0cb439b80948037013400d84110b9e02441be8b96812301340a581610002048c51f89351142065c09788630e5624f200dc04d0002006c04886230b3a198c35e86b700021c9c08085a1128e30340a3819712961cac4324101809a000439383050b3a02fe4a980b98a8e2a8a048c8a50b42228a00dc01b14ee10ec59c82d1179609b4229401b809a000439382af0b3a198c34f86bd0d6e1c4436f83fb0be60cdc0a9801b02aa049c3958134809b024402684390b0a105423b880e809b024402680b9017d03e613080ed85be06f46448235038d021e30a8261010e01e205fc0010b3a188c4b6841517f20bf455140b98b8e02fa026c091009901e600c85c700f2181c644844f061d0136014862300020134197894081230074048409d86060f0a048c1590122027420a80c307422fe44e880cf0b52037413585f505fa03e40008233042206e40e38243087216bc2ce8807101220040af852706c20e5c0a183dc813b0564048862300b700042ce872707f6016c25e8590812302e4135809d074200cc4e887a501ba051411981e5020a070414980910579027605c809d021102e60ac85a9000203b421c83a102021fcc3f289d1105e0314273846504da201c05c847d0c0a1f5a0adc5a90742119411940ed8c460564000872707f603b41d0810117d208cc1e7875d09ce02e2076c59d0cc61af4581872707f616bc0ad88a901da21aa0adc6630d7a1bac1d8847d1546303417e83cb0726189413b814882b304243118585000200a40f8859d0d6e1c4436f85db009a04d63b5876f127204d449e404d8b3a198c34f804d0509042600085850212188c0aac59d0036218c026886a8037) (q (ReplayFast.packedGroup 6 0x28346118329184e286a050c59f0e3209ec104401f804a001c2ef8297003d026629080a0803f177c012801f007e026400388e3146a02ee003896a8133001c2ef88e3003a125c05a83fb0f1e1ea401bc34704de00da043c43d0da5007e01280871846001c2ef809905aa238c00f80bb1952253449f8747125d02ee2ef859f151e2bec3118243032613fc3738659017606dc44140bb83f60dec18189a911de242204ccc230bbe001c00e88e30132030c05d40cf91be146446640bb91c602d62cf86e70cc61afc34f80bb14da02d205dc8f10ebe276204cc5df11c6167c24b86230f9a064c04c84ff068e0fec0944087800e177c0128297010d02a603d8888810f00940548007003a177c471859f0176021c02d87a902960174062825d020a04b455a82d2810f238c04380c383d628d43c740bb87f61044043c8e30b3e02fc3738663010e1afc34f87e309ba02d64e7875f11d502a624b80070aae188c3e68193013227c41a383fb052e021e471859f0e02082435a89dd138226144ec8087136d00960548025082a291c58380a302ea09341c38344814703cc1074025804a02a4051861504c200cc0d280ec814702a4012804101ba03e41884041882a27441e983a507460c6c0b280d9008100960548c6501ba009401984150542016c24b80a3003a022a012c0a918ca0374012803385da09b418840258152319406e83110372073c00380a90eee0bf41218c6502b6107406288e7004a172405a80bb01c2064c0618c60804b02a40ad803318ca03740678025082a31b2061c9a309ba10e442640bb90a610e44d54023882e08cc06180230175009602d8a7d065a009207cc19b097d03660dc81db01b103a60cd81dc81531e3420c800718d608a405480c502b602d2070c1cd037220bc1858776816b167c3318b030dce1afc00e82330eee06e417e81cd032612842bf847d04fa23aa054c4170f52043c08588c904ba02a457d80b4817f167c05f8aa3112d03660dc8c8f091a21dc27b40d58c7e28ca05fc59f0a522a8c47540a38626001203cc59f0c9d0116532804480df06fc26a401780f20ba2003c01d092e001c00b8059014601bc64280b181ee1034281814b02da03e40de855880df001c0518017092e016400081d902961ea4208825d018a04140df812d184601bc2c4847d156a0202037c06f0e4e174440740a3802e025602d805c80df2284098886280bb03dc2e687a90822032c06a802509d20cb41fa405b84da025202cc70715d22dbc2e681370035005e00e805b00b2001c000806f0146084400282fd062e0c243ae82ed002e22a445188a1115a22c40598c53086e1f9200bc5d3002e0d9c15d801702120ffc4a380b304ce040200bc5d50de21aec34e805c800b106c1b6833f0bce1764178868908e20dbc00b80048147174c18285d50de2028c45288a1085e27b2051c5d3060a175437886bb0146303449c8ca112a5028e5cf819711b901be02d8007000206fc311819315f6090c0378a8f0a7a107c1828a3f11ba1a942ee893b085e2552037c007037e2bec12186230326016c02c849701160c1400087bb0dde2b1437b86290de21aec4bc86650b96127c23d857d09a6146c2af80a30a5625cc4aa806f1291028e00087bb0dde2b144bb895700de252a045cafb042e172c0df83e50c46106c3f081cb068a19ec52983330116060460c855080bb0174251407f817e1a0a037c001168210f416886fb0161017603f849c80b71e3402cc01d000e016c02e849700b2006c52b87e080b3000402d805d092e016420d80a308ee174c0b8841b021e031459680d906ce0dac15d806f02120ffc18180b3128d03662e98b9e80b3016c02e8001092e0164051c7cd0c4602643f0405982e2106c08680e9021e03141568b2d00b2104c05183670ce602cc17e83b7029102ce58286b9158a309c39140a388261eec37886bb160a047421a889e80ff15f40cb827b0782218a02ec01d028a01fc0c98305000228fc0008afb048601fc0c9800701c601742d98a8f09fe237435285dd129101fe311814480bb0c1402e80e1147d0176182807f044616bc071405b8146277c051841511ce006c01a8311030a016c3f5821102da05d40e1810680b7028c00380d911ce006c20a8035062209b40bf805d030206140c985a9000202cc63280c507421ddc07e82fd05820af4251811105a21c0c3608503021a191416c81610066111c125834901fe1d24092805b10a103fe00d81930002128c35c8ac5094e04540af8bf50ad503f6051800711ce006c20a803506223194059802307421ddc54682f1092e0f2206cc0a3000e14dc167869b0bd2006c20a8035062205fc6328a5d05b20a6407f8478816b19a408740b3882e172c2d481bf0f9a2bec1f2821715b20f1a051c0b30326028a059c41717d2000420b80d904420d1c17e8aec800f007400340a398d6006a003c007007f172c0df83e50f9a05943114007800e00a400385db007d01f609d8473084621b201fc007007e01ae20d803d08e501762e3826105be0a6a01fc007007e106c03587e1007a31b4184807d039a06e402e8aee80fb00fc003841b007a1f84184816500bb03bc539810a807f006c0d2819b062201741978006804f00f46368c1f0689001e0038127000e000424b80fd022e00fc0138c2304a217342088b8702961ea40e88a4f01ce) (ReplayFast.packedGroup 6 0x38449f403980720ed2031c5b30b62278202fc1bf035a12e202bc00300b224da026c5df0097000c4b1404784d60b7431b82750bd2238201cc485157900be2408008805b09ac015c4ab095a00e41154029859a012a013c26d01d1009650d842f13b9003622c83a1003a14b405581370985001e0df802f03ea011a002c067127d000e001800d0bee000c20e8025003a001c2cf8497006200dc1088027000a00ac03587e105fa2a7c21b80c912d6137430889fa800b009c00e80250006003424b8031006e0844002841d000e00a43f082fd005900a6162841b04d6107421b8435005201343f082fd160a1ae456286af00ae1884025805f00e1012e20d804a80af012c42a404d858a09ac20e854d02e20464041810d02761a2c1488207164500a620d89a500962132013c0250006107406c4005883a106c0038497004e24fc02683eb00561fe401482fd060600144d140298b3e198c34f8b03014200a406283b304f203240878c5d02e22132026c04d000a0bf405f404d927e075c05f4027883a24fc21b8435009a203420d8026809b15344d5887b134a26b445f8083032e02e2014c3c30f6e0e543e0402782e20b1c34180df00c611ca006c003004a125c018800d0052007e30a85c70836009a006c497004a000c018841b0146107400e80070b3e00dc108800d127e01343f082fd129a0e54331802d0d3e00ac1e1806b003d0136108841b003a10dc21a8563125e1f8417e894d072a32bc02587ef109a1fec23e825b153a03aa025c17100da01f201bc4450161003620d801d0b3e084449f800d005600dc331869f009624bc636803d068a0224238847305e216d2025c94d072a02740628241003d00de49f841b086a24bc636803d069611cc276402b91e21374475401f872a09ec064827910a60334426400d806e24bc00282fd129a02fc1ca8caf086e00ac00688f511d602cc3f7400d995e0e5400f83b9001a11f458280eb0d76096c08d891e801b246c44b87f70cd6003201bc435060602fa018c01d007e188c3f08a57083e022a016c59f154600b4475402b91e224740158a2a805b167c576866304f61af434f858a803f007c44b885f005711f412d80ea803f065c00686c10d460f0413c807912d5000e00f8025003a125c126800301ee016c0dd87a90296104402e80e704ba041409681d1180e207410087910ef614440a887df0c020b8c01b856d00be1552001c01f0062184c00185110c85000e0038025003e00c4025844d0c26171c026802b01ae1f2c12a81730256024c2de800301ea0d0418483170eb900ae602801d000e167c016830319522acc015898d08fa16e4004402d800e033c23e88af000e0a3c03d802c809b001c012801f180a24fa025c6130b8e301447188290a1e035c03484590bda1d7404983648063007c6028025000e00c401f893f00960bf4181892f0ee62d8a025c251009607440c9859f041207ac23e828e80971444471882900da0dc4634856d0f460d445aa4031803e3014012801d000e167c06c80570062237c4f3888b1436065c2db86e70d7e012c0468a0d08fa00242c184a08097167c37386bf13ce007446f8a13009611fc17e800907f60d1a018c007004a007c00e8c0501b2015c018807f009a22ba03fcc0505fa0c0c03f850f056d01fe003892e809b0074026847d00f7167c37386630d7e1a7c05484a08063001c012801f180a036402b859f037e2bec31187cd011a064c37386bf00960c0c49782fd0a1e0d04199836506e603cc018875d09a9012e2cf8c250096082202bcc05003a125c4718829085e143c034807f11be279c4458a1b122e065c2db825b0776284c0468afd06a2283417e80d306e211f40e8805704861d8a02ac251037e12e40d281c8809b10bc067401f8bbe021417e8bc1003d00b60cb888a803f009400f8085016a0bf400e8007011e030c016805511be28344f384dd072a16e4076847d0099015604780bb003a001c457842f0b3e1c04351847d09ba0204003827b00f500b617e835d003a001c46687ad0f6226dc4e780ed09ba11f42dc8081005a065413b8c5d07360152043c5b90a42021a076cabb1051030e0038959000e009405a801d011e24fc217886f115e25ac0cb847d09ba0202054c19704f602a2047c00712e900261ca8009011d02d62ef808505fa31442e581bf07ca021417e801f004a001c01f8afb0c461f3410b8ad90426095c1a383fb0186036405a8007003a2534070cb93011d02d61b780b5162d0366003893e81870dbc4148373016b04fc2f58a7f084a21ca042c5df010901ee03d894c810b0074012801f01b2001c042893f0186167c05a805b0f52017406280ec816b001c51a81eb0169033e2cf87f703d60822061c007105210bc46f8a0d08fa137453686b90d821aec56286a30186279c1ca85b901d6136413c891707821d0c08d8a1a810b00740df803f15f6188c1218085042e2b6412b819313e224fc0678829085e038446f888b122e03e427f837f142503e6217891704b6279c50d82e307c216dc2468bc30776284a067c01d0b3e178c336820907f6033c08780c517da1eda070ca8f00fd036600f8025003a001c50b89d9085e036407087a9018a016c02e859f01db01940c982d281c3001c4ec8a17085e1e3c00380a111e10366012800713b2285c217801d11e227c43c780a08187))) (q (ReplayFast.packedGroup 6 0x2514001800503e2008c4ae85b9126e012c00085d5124e1bc437b86f9071a1a3c31486b513fa1574235878708de1494291809f087e1de4122402385120ff44e3400798d6177c00c8005000600fc4b0894512a2257400389650eee08cc18d80270045001e3cd8521000e02644cd40078af6001c5024019800a000c2ef8021128a1f8417e8313003200a44b289630002201449b804907fe175a010c005007e145c001802100da1d444a2895d12a216e40268001060a04e449b4021800a00fc2ef800300121e344a2895d0b72258c0008805060a24dc1ca862b0192229a003c051133a27bc50e838d087a1782002c00701ee0014206805b0a06114c01080db006d00860028007002f016c22980f7081a140c4f880370c2a005a003c005000e106c1088afb0146093412a8626800f001c0028021008e0094005819f035a106c1d78345007a31b41c08426805700f438f4021804a001420d80070002000c4a289270b6600844738171126e043c1ff8395086a16ea010c0070006249c002841b003611dc0c98003000e201421c886912c2001420d80010b3a259412c83ff0dd62f8449b8ac503a600d4188802112ba09b409087330c1e17a4168843b057a091a012c0050836001c0008003073e25844a287e106260c5c1848025126e00c43ae880507fe0e544ae82ed02e21c8c4b2810d0876148444e402585fa0c4c49b83ff086e0392003c007000a08140124007800a009420e802b07da253420d80070e6a24fc5c983950cc61a7c21583c28057009401d8004804b0014009c003083a258a007c41b05da04d401940078a7e1532002c003000e003c00285cd12a2097c02d80f70296104402e85a70a1a1f0c0168bd9053e0974015802f025a2b9412487bf0bfa2fba007c0130b4e003c002c0050026011c003800100c612c401281d901c6144c32880a7081500960028013000e12c40238001060a018c5cf4013800e00360018950801300e41054007800a004c0048613001a11740fa836517de11740fa8365000e184c000800301ae249c02b895d0862100c26d400d8026002430980af0b8e009400980090b8e00140018945008610cc2178805001a24da021c0010b41002600980090086169c02d80f701a2052c2088ad903a206b4447832d00ee0d1c5328874808700240098005000621a402b805b01ee03440a584110f521b0c20181e715b2080405681f2801300140048047000a004c00480010ba6010c21784b1060a038c18a8513094a24e4081809b1275010e00480050002174c027400980260014000859d000621a40048623151e13fc0108afb032624dc121842f0b422b3448981d513d500260018133000600044a284010baa1bc4004853a80731e340b54013808600e42868375008a014c0168012808b010c01c850d000a0004022894f0f86194425880ef08021eec378869d07320242022c005008600e428687c30ca212c4022840b03b1011600084b1060a1c9a01cc0390086001400085df00b2011402d87a900ba2bfc062880f12822e5c2e8405995fe02540ec4045800a16bc01c80430002011c6508aff127a011449c4039800a010c0238841000200e44a784010962088c5cf4039800a010c0238059085e12c42528039126501660028043008e2104000804f8962117a022c59d0089011e2d385cb0f9a166c13f81bf0906017c00540398802000421e8ac70a3614842588039018d011639386b7028d010e002804300b603dc02c841100ba0804032801a8087000c00089450802002412c4021882e172c3e6862315f6085c56c8777008a043a004c43308620a344028751124d001600285df12b100160048005004202bc309845d03ea025c151804c80430014004804d0a1a014c0168375002719441248013004203ec3bd802f8296017443f40058bbe22bc00480050b8e02bc309804d004b14343e182a30ca21a1c06040058012168c2ef804d0a1a1f0c32884b101de01bc0128005005e1adc388896b129a10f403a402581de01bc28685a30e1e0c544718025005f27fc4ee8caf07fa18d2012c0ef0e1e0c5447182fd1972064c01080130b461adc2f187010e2219b43518025005e26dc3db80c9018a30d4419402f8a1a0dd40c68b410a360b444c98c7f04e500962d188e30bc619b44828c2d07322e4a004c0090bbe012c2d3800f8b9a052c02d80f708221ea402e88c915b207440d6888f09d20cb443980b710e900262ef88af009a00942e38043009a177c25880050bbe25ac012804d0206177c01784b10b8e003c0048974805f171c02340098b461b9c365802f009e168c2dc83fd001212044b8402f86f61a82007c5a3110622241fe85b9001e00bc44c400f8b4e1c3c65c84850a0e0c740cf800e804b177c01288ae80bf01bc14d8077017a1c0a012c04d00be177c4a6804d0b4612c42ef8069004a1a0c414806703d60ff403589dc80d3013425885df0e1e32e42428507061a0c540cf807711c601a4038806b12d501c64ee83fd01c20b1c078406b810e25d2034c62f042a23540e7405f8b96010e1558622804b1724021842f004a276444189b7139e24444ea818d0da219e2021c5c90d6e1b9c02187110d961fe4369818d0c9603544fd88890cf22452021ca331122311c517402d8a1a0dd42d38485005a010a029c05f0d01010e2868375197201cc021805280cf) (q (ReplayFast.packedGroup 4 0x32e40ab4003800a00042888251000e173407b805b00aa10443d4814b03a2004c07381a519661dec089800f029e1f7c00887bf014a17fc36683008003001c00b8005001a002c00680070006016c00087a9029625844a889270026058449b8403025d0006003805b001a00040028003027a00fc3d4814b00ba00244ae8951126e03140b085b1080618ac3ce839307a900360028007001a03dc28a81a70ca2104411f81d1001e264a009ca7d065a20ba006c00312c6103c003c005000e176c00680050026002e0d3800a802700340008005000e0944001894512a20084493801312ca02bc00a806110090056001800d128a16cc00084010baa1bc42ce8ae2802700542bd400d801a001c38e8004801b001c602804a801729d40054007800a003400385151762069c20d8651003e2a1c0e880ef066a263c0158c74801b001400385151762069c2ef84b118ae28042df865100160bf454381d1047e03bc121898f001e0fec4ba800d1299003e19a810b029e032c0bb400d91c61cd435b86630dbe1a7c55689cf13aa27044c2851d0e59001e0018005000e003449b894512c2006401f895d00261e5c493400d8006001c006800f12c900360038003083a001400c85f318d6010406e83110336006c4b14007800625842ef800700320014001803f001a) (ReplayFast.packedGroup 0 0x7400280010bb6000c04a8006800700140008003034e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22946 : (runProg 6 (evenMask 217) (s22946,get4 s22946 0) p22946).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h54 h61 h64 h69 h76 h84 h91 h96 h100 h104 h109 h110 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s22946 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4982 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5839,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2248,Z3247⟩,⟨⟨(R u7 Z317 7),Z5272,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1331,Z6978,Z1331,Z1331⟩,(R u57 Z2518 57),Z3620⟩,⟨⟨(R u76 Z576 76),(R (R Z5517 u32 32) u96 96),(R u76 Z576 76),(R u76 Z576 76)⟩,Z1720,(R Z2770 u125 125),Z3874⟩,⟨⟨(R u65 Z843 65),Z5713,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2016 71),(R u57 Z2947 57),(R (R Z4450 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5015,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1129,Z5858,Z1129,Z1129⟩,(R u109 Z2334 109),Z3318⟩,⟨⟨(R u7 Z343 7),(R (R Z5342 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R u91 Z1392 91) u92 92),Z7506,(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,(R Z2585 u54 54),Z3712⟩,⟨⟨(R Z646 u69 69),(R (R Z5598 u32 32) u96 96),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1757,Z2830,Z3947⟩,⟨⟨Z897,Z5743,Z897,Z897⟩,(R u121 (R u109 Z2115 109) 121),(R u62 (R u57 Z2971 57) 62),Z4562⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5043,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1175 71),Z6134,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2418,Z3451⟩,⟨⟨(R u65 Z431 65),Z5372,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1498 u125 125),(R Z7852 u116 116),(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2632,Z3782⟩,⟨⟨Z705,(R (R Z5616 u32 32) u96 96),Z705,Z705⟩,(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116),Z2864,Z4227⟩,⟨⟨(R u91 Z954 91),Z5772,(R u91 Z954 91),(R u91 Z954 91)⟩,Z2160,(R u121 (R u91 Z3048 91) 121),Z4682⟩⟩,⟨⟨⟨Z287,(R (R Z5236 u32 32) u96 96),Z287,Z287⟩,⟨(R Z1256 u27 27),Z6905,(R Z1256 u27 27),(R Z1256 u27 27)⟩,Z2452,Z3551⟩,⟨⟨Z483,Z5404,Z483,Z483⟩,(R u91 Z1598 91),Z2671,Z3828⟩,⟨⟨Z758,(R (R Z5640 u32 32) u96 96),Z758,Z758⟩,Z1926,(R (R Z2902 u54 54) u64 64),(R (R Z4370 u32 32) u96 96)⟩,⟨⟨Z1062,Z5797,Z1062,Z1062⟩,Z2210,(R (R Z3123 u92 92) u116 116),Z4935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4987 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1107,Z5843,Z1107,Z1107⟩,(R u76 Z2272 76),(R Z3259 u125 125)⟩,⟨⟨(R u71 Z322 71),Z5283,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1340 u92 92),Z6988,(R Z1340 u92 92),(R Z1340 u92 92)⟩,(R u121 Z2542 121),Z3645⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z5540,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,(R u100 Z1739 100),(R u126 Z2806 126),Z3878⟩,⟨⟨(R u65 Z851 65),Z5720,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2022 71),(R u121 Z2952 121),(R (R Z4457 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5019,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1145 7),Z5864,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R (R u109 Z2344 109) u110 110) u125 125),Z3335⟩,⟨⟨(R u71 Z368 71),(R (R Z5347 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1447,Z7615,Z1447,Z1447⟩,Z2596,Z3718⟩,⟨⟨(R Z678 u30 30),(R (R Z5603 u32 32) u96 96),(R Z678 u30 30),(R Z678 u30 30)⟩,(R Z1788 u36 36),Z2840,(R (R Z4070 u32 32) u96 96)⟩,⟨⟨(R u84 Z904 84),Z5748,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u121 Z2123 121),(R u126 (R u121 Z2997 121) 126),Z4578⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5047,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1209 84),Z6166,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u109 Z2430 109),Z3472⟩,⟨⟨Z459,Z5378,Z459,Z459⟩,(R u126 Z1544 126),Z2655,Z3787⟩,⟨⟨(R u7 Z725 7),(R (R Z5621 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1871,Z2869,Z4243⟩,⟨⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5778,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,Z2177,(R u121 Z3058 121),Z4694⟩⟩,⟨⟨⟨Z291,(R (R Z5241 u32 32) u96 96),Z291,Z291⟩,⟨(R u121 Z1271 121),Z6926,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2472,Z3566⟩,⟨⟨Z493,Z5409,Z493,Z493⟩,(R u65 Z1689 65),(R (R Z2741 u54 54) u61 61),Z3835⟩,⟨⟨(R u76 Z785 76),(R (R Z5644 u32 32) u96 96),(R u76 Z785 76),(R u76 Z785 76)⟩,(R Z1949 u54 54),(R (R Z2925 u104 104) u116 116),(R (R Z4427 u32 32) u96 96)⟩,⟨⟨(R Z1072 u69 69),Z5802,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2220,(R u126 Z3203 126),Z4943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5002,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1112,Z5847,Z1112,Z1112⟩,(R u100 (R u76 Z2277 76) 100),(R u126 Z3291 126)⟩,⟨⟨(R u71 Z330 71),Z5299,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1384 91),(R Z7032 u116 116),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u121 Z2550 121),Z3674⟩,⟨⟨Z599,Z5549,Z599,Z599⟩,Z1744,(R u126 Z2813 126),Z3882⟩,⟨⟨Z859,Z5733,Z859,Z859⟩,(R Z2055 u36 36),(R u121 Z2957 121),(R (R Z4462 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5026,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1161 71),Z5869,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u62 Z2362 62),Z3355⟩,⟨⟨(R u65 Z415 65),(R (R Z5351 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z7639,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2611,Z3759⟩,⟨⟨Z689,(R (R Z5607 u32 32) u96 96),Z689,Z689⟩,(R u100 Z1796 100),Z2855,Z4099⟩,⟨⟨Z915,Z5756,Z915,Z915⟩,Z2136,(R u57 Z3020 57),Z4583⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5053,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1221 84),(R Z6710 u116 116),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2437,Z3521⟩,⟨⟨Z472,Z5386,Z472,Z472⟩,Z1553,(R Z2660 u116 116),Z3803⟩,⟨⟨(R u71 Z740 71),(R (R Z5632 u32 32) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u109 Z1905 109),Z2875,Z4274⟩,⟨⟨(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),Z5782,(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116)⟩,(R Z2187 u110 110),(R u28 Z3080 28),Z4711⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5246 u32 32) u96 96),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u121 Z1279 121),Z6953,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2501 u104 104) u110 110),Z3582⟩,⟨⟨(R u76 Z523 76),Z5415,(R u76 Z523 76),(R u76 Z523 76)⟩,(R u65 Z1698 65),Z2755,Z3859⟩,⟨⟨(R u76 Z797 76),(R (R Z5648 u32 32) u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,(R (R Z1974 u104 104) u110 110),(R (R Z2929 u104 104) u116 116),(R (R Z4434 u32 32) u96 96)⟩,⟨⟨Z1076,Z5806,Z1076,Z1076⟩,Z2237,(R u126 (R (R Z3210 u110 110) u125 125) 126),Z4951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5008,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1124,Z5851,Z1124,Z1124⟩,(R u76 Z2284 76),(R u126 Z3302 126)⟩,⟨⟨(R u7 Z335 7),Z5308,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R u91 Z1388 91) u92 92),(R Z7276 u116 116),(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,Z2563,Z3696⟩,⟨⟨(R u109 Z635 109),Z5575,(R u109 Z635 109),(R u109 Z635 109)⟩,(R u100 Z1752 100),Z2821,Z3899⟩,⟨⟨(R Z885 u20 20),Z5739,(R Z885 u20 20),(R Z885 u20 20)⟩,(R u57 Z2093 57),(R (R u121 Z2964 121) u125 125),Z4531⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5038,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1169 71),Z6102,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u62 Z2368 62),Z3385⟩,⟨⟨(R u65 Z424 65),Z5368,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1487,(R Z7828 u116 116),Z1487,Z1487⟩,Z2616,Z3775⟩,⟨⟨(R Z701 u110 110),(R (R Z5612 u32 32) u96 96),(R Z701 u110 110),(R Z701 u110 110)⟩,Z1808,Z2859,(R (R Z4202 u32 32) u96 96)⟩,⟨⟨(R u91 (R u84 Z945 84) 91),Z5768,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,Z2149,(R u57 Z3032 57),Z4651⟩⟩,⟨⟨⟨Z265,Z5198,Z265,Z265⟩,⟨Z1235,(R Z6823 u68 68),Z1235,Z1235⟩,(R u109 Z2441 109),Z3531⟩,⟨⟨(R u76 Z479 76),Z5397,(R u76 Z479 76),(R u76 Z479 76)⟩,(R u91 Z1590 91),(R Z2664 u116 116),Z3809⟩,⟨⟨(R u71 Z748 71),(R (R Z5636 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u109 Z1914 109),Z2884,Z4302⟩,⟨⟨Z1051,Z5786,Z1051,Z1051⟩,Z2191,(R Z3118 u116 116),Z4926⟩⟩,⟨⟨⟨(R u7 Z302 7),Z5264,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u28 Z1291 28),Z6974,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R (R Z2506 u104 104) u110 110),Z3594⟩,⟨⟨(R u91 Z531 91),(R (R Z5512 u32 32) u96 96),(R u91 Z531 91),(R u91 Z531 91)⟩,(R u65 Z1704 65),Z2764,Z3863⟩,⟨⟨(R u1 Z814 1),(R (R Z5652 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1987 7),(R u57 Z2940 57),(R (R Z4445 u32 32) u96 96)⟩,⟨⟨Z1088,Z5812,Z1088,Z1088⟩,Z2241,(R (R Z3234 u61 61) u64 64),Z4975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4984 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1103,Z5840,Z1103,Z1103⟩,Z2254,Z3255⟩,⟨⟨(R u71 Z319 71),Z5275,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1336 u92 92),Z6979,(R Z1336 u92 92),(R Z1336 u92 92)⟩,(R u121 Z2535 121),Z3632⟩,⟨⟨(R u76 Z579 76),(R (R Z5518 u32 32) u96 96),(R u76 Z579 76),(R u76 Z579 76)⟩,Z1729,(R Z2771 u125 125),Z3875⟩,⟨⟨(R u65 Z845 65),Z5714,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2018 71),(R (R u57 Z2948 57) u61 61),(R (R Z4451 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5016,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1135 7),Z5860,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u109 Z2336 109),Z3323⟩,⟨⟨(R u7 Z344 7),(R (R Z5343 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1393 91),Z7508,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R Z2586 u54 54),Z3713⟩,⟨⟨Z652,(R (R Z5599 u32 32) u96 96),Z652,Z652⟩,Z1763,Z2831,Z3951⟩,⟨⟨(R u84 Z901 84),Z5744,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u121 Z2117 121),(R u62 (R u57 Z2972 57) 62),Z4566⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5044,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1182,Z6142,Z1182,Z1182⟩,Z2420,Z3454⟩,⟨⟨Z436,Z5375,Z436,Z436⟩,(R u126 Z1533 126),Z2634,Z3783⟩,⟨⟨(R u7 Z707 7),(R (R Z5618 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R u100 (R Z1868 u68 68) 100) u116 116),Z2865,Z4231⟩,⟨⟨(R u91 Z961 91),Z5774,(R u91 Z961 91),(R u91 Z961 91)⟩,Z2161,(R u121 Z3055 121),Z4683⟩⟩,⟨⟨⟨Z288,(R (R Z5237 u32 32) u96 96),Z288,Z288⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6919,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z2459,Z3559⟩,⟨⟨Z484,Z5405,Z484,Z484⟩,(R Z1603 u96 96),Z2677,Z3829⟩,⟨⟨Z762,(R (R Z5641 u32 32) u96 96),Z762,Z762⟩,Z1935,(R (R Z2904 u54 54) u64 64),(R (R Z4371 u32 32) u96 96)⟩,⟨⟨Z1064,Z5798,Z1064,Z1064⟩,Z2212,(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),Z4936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4988 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1108,Z5844,Z1108,Z1108⟩,(R u100 Z2273 100),(R Z3260 u125 125)⟩,⟨⟨(R u71 Z327 71),Z5296,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1378 91),Z7010,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u121 Z2544 121),Z3647⟩,⟨⟨(R (R u76 (R Z596 u68 68) 76) u92 92),Z5544,(R (R u76 (R Z596 u68 68) 76) u92 92),(R (R u76 (R Z596 u68 68) 76) u92 92)⟩,(R u100 Z1740 100),(R u126 Z2807 126),Z3879⟩,⟨⟨(R u65 Z853 65),Z5722,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2023 71),(R u121 Z2953 121),(R (R Z4458 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5023,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1146 7),Z5866,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R u109 Z2345 109) u110 110) u125 125),Z3337⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R Z5348 u32 32) u96 96),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1458,(R Z7628 u116 116),Z1458,Z1458⟩,(R Z2607 u116 116),Z3719⟩,⟨⟨Z679,(R (R Z5604 u32 32) u96 96),Z679,Z679⟩,(R u100 Z1792 100),Z2852,(R (R Z4071 u32 32) u96 96)⟩,⟨⟨(R u84 Z905 84),Z5750,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u121 Z2125 121),(R u126 (R u121 Z2998 121) 126),Z4579⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5048,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1212,(R Z6526 u116 116),Z1212,Z1212⟩,(R u109 Z2431 109),Z3491⟩,⟨⟨(R u76 Z467 76),Z5379,(R u76 Z467 76),(R u76 Z467 76)⟩,(R u126 Z1545 126),Z2656,Z3789⟩,⟨⟨(R u71 Z733 71),(R (R Z5622 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u109 Z1899 109),Z2872,Z4249⟩,⟨⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z5779,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,(R Z2183 u110 110),(R u121 (R u91 Z3059 91) 121),Z4698⟩⟩,⟨⟨⟨Z292,(R (R Z5242 u32 32) u96 96),Z292,Z292⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6931,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R Z2475 u64 64),Z3568⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z5410,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,(R u65 Z1692 65),(R (R Z2743 u54 54) u61 61),Z3840⟩,⟨⟨Z788,(R (R Z5645 u32 32) u96 96),Z788,Z788⟩,Z1957,(R Z2926 u116 116),(R (R Z4429 u32 32) u96 96)⟩,⟨⟨(R Z1073 u69 69),Z5803,(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z2222,(R u126 Z3204 126),Z4946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5005,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,Z5848,Z1114,Z1114⟩,(R u100 Z2279 100),(R u126 Z3292 126)⟩,⟨⟨(R u71 Z331 71),Z5301,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1385 91),Z7112,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u121 Z2551 121),Z3675⟩,⟨⟨(R u109 Z629 109),Z5553,(R u109 Z629 109),(R u109 Z629 109)⟩,(R u100 Z1749 100),(R u126 Z2815 126),Z3883⟩,⟨⟨Z864,Z5735,Z864,Z864⟩,Z2083,(R u121 Z2961 121),(R (R Z4463 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5027,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1163 71),Z5871,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u62 Z2364 62),Z3359⟩,⟨⟨(R u65 Z418 65),Z5363,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1475,(R Z7673 u104 104),Z1475,Z1475⟩,(R Z2612 u116 116),Z3760⟩,⟨⟨Z692,(R (R Z5608 u32 32) u96 96),Z692,Z692⟩,(R u100 Z1797 100),Z2856,Z4106⟩,⟨⟨Z917,Z5757,Z917,Z917⟩,Z2140,(R u57 Z3021 57),Z4586⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5054,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1224,(R Z6719 u68 68),Z1224,Z1224⟩,(R u109 Z2438 109),Z3524⟩,⟨⟨Z473,Z5387,Z473,Z473⟩,Z1568,(R Z2661 u116 116),Z3805⟩,⟨⟨(R u71 Z742 71),(R (R Z5633 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u109 Z1908 109),Z2876,Z4286⟩,⟨⟨Z1023,Z5783,Z1023,Z1023⟩,(R Z2188 u110 110),(R u28 Z3091 28),Z4718⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5258,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u121 Z1280 121),Z6955,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2502 u104 104) u110 110),Z3583⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z5416,(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,(R u65 Z1700 65),Z2757,Z3860⟩,⟨⟨Z799,(R (R Z5649 u32 32) u96 96),Z799,Z799⟩,(R (R Z1976 u104 104) u110 110),(R (R Z2930 u104 104) u116 116),(R (R Z4435 u32 32) u96 96)⟩,⟨⟨Z1077,Z5807,Z1077,Z1077⟩,Z2238,Z3211,(R (R Z4966 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5009,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1126,Z5852,Z1126,Z1126⟩,(R u100 (R u76 Z2286 76) 100),(R u126 Z3304 126)⟩,⟨⟨(R u7 Z340 7),Z5310,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u91 Z1389 91) u92 92),Z7336,(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,Z2576,Z3707⟩,⟨⟨(R u109 Z638 109),Z5579,(R u109 Z638 109),(R u109 Z638 109)⟩,(R u100 Z1753 100),Z2825,Z3911⟩,⟨⟨(R u84 Z891 84),Z5740,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u57 Z2097 57),Z2965,Z4539⟩⟩,⟨⟨⟨Z88,Z5039,Z88,Z88⟩,⟨(R u71 Z1171 71),Z6110,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2401,Z3388⟩,⟨⟨(R u65 Z427 65),Z5369,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1490,(R Z7830 u116 116),Z1490,Z1490⟩,Z2619,Z3776⟩,⟨⟨(R Z702 u110 110),(R (R Z5613 u32 32) u96 96),(R Z702 u110 110),(R Z702 u110 110)⟩,Z1817,Z2860,(R (R Z4203 u32 32) u96 96)⟩,⟨⟨(R u84 Z947 84),Z5769,(R u84 Z947 84),(R u84 Z947 84)⟩,Z2154,(R u121 Z3045 121),Z4662⟩⟩,⟨⟨⟨Z267,Z5204,Z267,Z267⟩,⟨(R u57 Z1242 57),(R (R Z6879 u68 68) u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u109 Z2443 109),Z3533⟩,⟨⟨(R u76 Z480 76),Z5398,(R u76 Z480 76),(R u76 Z480 76)⟩,(R u91 Z1591 91),Z2665,Z3823⟩,⟨⟨(R u71 Z749 71),(R (R Z5637 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1920 u69 69),Z2888,Z4303⟩,⟨⟨Z1054,Z5787,Z1054,Z1054⟩,Z2194,(R (R Z3119 u92 92) u116 116),Z4927⟩⟩,⟨⟨⟨(R u7 Z308 7),Z5266,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u28 Z1302 28),Z6975,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2507,Z3596⟩,⟨⟨(R u91 Z535 91),(R (R Z5514 u32 32) u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,Z1706,(R Z2766 u125 125),Z3866⟩,⟨⟨(R u1 Z817 1),Z5710,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1995 7),(R u57 Z2941 57),(R (R Z4446 u32 32) u96 96)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5814,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2242,Z3242,Z4977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4985 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1104,Z5841,Z1104,Z1104⟩,Z2269,Z3257⟩,⟨⟨(R u71 Z320 71),Z5276,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1337 u92 92),Z6981,(R Z1337 u92 92),(R Z1337 u92 92)⟩,(R u121 Z2538 121),Z3633⟩,⟨⟨(R u76 Z585 76),(R (R Z5519 u32 32) u96 96),(R u76 Z585 76),(R u76 Z585 76)⟩,Z1732,(R u126 Z2800 126),Z3876⟩,⟨⟨(R u65 Z847 65),Z5715,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2019 71),(R u121 Z2949 121),(R (R Z4454 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5017,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u7 Z1137 7),Z5861,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u109 Z2339 109),Z3325⟩,⟨⟨(R u71 Z362 71),(R (R Z5345 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R u28 (R (R (R Z1415 u12 12) u20 20) u27 27) 28) u32 32),Z7518,(R (R u28 (R (R (R Z1415 u12 12) u20 20) u27 27) 28) u32 32),(R (R u28 (R (R (R Z1415 u12 12) u20 20) u27 27) 28) u32 32)⟩,Z2592,Z3715⟩,⟨⟨(R Z675 u30 30),(R (R Z5601 u32 32) u96 96),(R Z675 u30 30),(R Z675 u30 30)⟩,Z1765,Z2832,Z3959⟩,⟨⟨(R u84 Z902 84),Z5745,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u121 Z2119 121),(R u126 (R u121 Z2992 121) 126),Z4574⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5045,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z6150 u104 104),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,(R u109 Z2428 109),Z3456⟩,⟨⟨Z440,Z5376,Z440,Z440⟩,(R u126 Z1535 126),Z2635,Z3784⟩,⟨⟨(R u7 Z710 7),(R (R Z5619 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u116 116),Z2866,Z4233⟩,⟨⟨(R u84 Z997 84),Z5776,(R u84 Z997 84),(R u84 Z997 84)⟩,Z2162,(R u121 Z3056 121),Z4690⟩⟩,⟨⟨⟨Z289,(R (R Z5238 u32 32) u96 96),Z289,Z289⟩,⟨(R u121 Z1268 121),Z6920,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2461,Z3563⟩,⟨⟨Z485,Z5406,Z485,Z485⟩,(R u1 Z1663 1),(R (R Z2691 u20 20) u36 36),Z3830⟩,⟨⟨Z773,(R (R Z5642 u32 32) u96 96),Z773,Z773⟩,Z1942,Z2908,(R (R Z4425 u32 32) u96 96)⟩,⟨⟨Z1067,Z5799,Z1067,Z1067⟩,Z2213,(R u126 Z3200 126),(R (R Z4939 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4989 u32 32) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1109,Z5845,Z1109,Z1109⟩,(R u76 Z2275 76),(R Z3261 u125 125)⟩,⟨⟨(R u71 Z328 71),Z5297,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 Z1379 91),(R Z7025 u116 116),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u121 Z2547 121),Z3649⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u92 92),Z5546,(R (R u76 (R Z597 u68 68) 76) u92 92),(R (R u76 (R Z597 u68 68) 76) u92 92)⟩,(R u100 Z1741 100),(R u126 Z2809 126),Z3880⟩,⟨⟨(R u65 Z854 65),Z5723,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2044,(R u121 Z2955 121),(R (R Z4459 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5024,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1149 7),Z5867,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R (R u109 Z2346 109) u110 110) u125 125),Z3351⟩,⟨⟨(R u1 Z389 1),(R (R Z5349 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7630 u116 116),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2608 u116 116),Z3722⟩,⟨⟨Z680,(R (R Z5605 u32 32) u96 96),Z680,Z680⟩,(R u100 Z1793 100),Z2853,Z4094⟩,⟨⟨(R u84 Z906 84),Z5752,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u121 (R u109 Z2126 109) 121),Z3018,Z4581⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z5049,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1215 84),(R (R Z6682 u104 104) u116 116),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2433,Z3498⟩,⟨⟨(R u76 Z469 76),Z5380,(R u76 Z469 76),(R u76 Z469 76)⟩,(R u126 Z1546 126),Z2658,Z3795⟩,⟨⟨(R u71 Z736 71),(R (R Z5623 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u109 Z1902 109),Z2873,(R (R Z4262 u32 32) u96 96)⟩,⟨⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),Z5780,(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116)⟩,(R Z2185 u110 110),(R u121 (R u91 Z3060 91) 121),Z4706⟩⟩,⟨⟨⟨Z293,(R (R Z5243 u32 32) u96 96),Z293,Z293⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6934,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R Z2477 u64 64),Z3570⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z5413,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,(R u65 Z1694 65),(R (R Z2744 u54 54) u61 61),Z3854⟩,⟨⟨(R u76 Z791 76),(R (R Z5646 u32 32) u96 96),(R u76 Z791 76),(R u76 Z791 76)⟩,(R (R Z1971 u104 104) u110 110),(R (R Z2927 u104 104) u116 116),(R (R Z4430 u32 32) u96 96)⟩,⟨⟨(R Z1074 u69 69),Z5804,(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2233,(R u126 Z3206 126),Z4948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5006,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1119,Z5849,Z1119,Z1119⟩,(R u76 Z2281 76),(R u126 Z3293 126)⟩,⟨⟨(R u71 Z332 71),Z5302,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1386 91),Z7171,(R u91 Z1386 91),(R u91 Z1386 91)⟩,Z2556,Z3677⟩,⟨⟨Z631,Z5557,Z631,Z631⟩,(R u100 Z1750 100),(R u126 Z2816 126),Z3884⟩,⟨⟨Z873,Z5736,Z873,Z873⟩,(R u57 Z2086 57),(R u121 Z2962 121),(R (R Z4466 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5036,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1165 71),Z5872,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u62 Z2365 62),Z3375⟩,⟨⟨(R u65 Z421 65),Z5366,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1476,Z7675,Z1476,Z1476⟩,Z2613,Z3762⟩,⟨⟨Z695,(R (R Z5610 u32 32) u96 96),Z695,Z695⟩,(R u100 Z1799 100),Z2857,Z4107⟩,⟨⟨(R (R Z938 u20 20) u27 27),Z5758,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,Z2145,(R u57 Z3029 57),Z4594⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5056,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1227 84),(R Z6725 u68 68),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u109 Z2439 109),Z3527⟩,⟨⟨(R u76 Z477 76),Z5388,(R u76 Z477 76),(R u76 Z477 76)⟩,Z1569,(R Z2662 u116 116),Z3806⟩,⟨⟨(R u71 Z745 71),(R (R Z5634 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1909,Z2877,Z4298⟩,⟨⟨Z1032,Z5784,Z1032,Z1032⟩,Z2189,(R Z3092 u64 64),Z4726⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5262,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1288,Z6959,Z1288,Z1288⟩,(R Z2503 u110 110),Z3586⟩,⟨⟨(R u76 Z526 76),Z5417,(R u76 Z526 76),(R u76 Z526 76)⟩,(R u65 Z1701 65),Z2758,Z3861⟩,⟨⟨(R u76 Z802 76),(R (R Z5650 u32 32) u96 96),(R u76 Z802 76),(R u76 Z802 76)⟩,Z1977,(R u57 Z2933 57),(R (R Z4442 u32 32) u96 96)⟩,⟨⟨Z1079,Z5809,Z1079,Z1079⟩,Z2239,(R (R Z3232 u61 61) u64 64),Z4972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5010,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1127,Z5855,Z1127,Z1127⟩,(R u76 Z2287 76),(R Z3315 u96 96)⟩,⟨⟨(R u7 Z341 7),Z5312,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u91 Z1390 91) u92 92),Z7337,(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,(R Z2581 u54 54),Z3708⟩,⟨⟨(R u109 Z641 109),Z5584,(R u109 Z641 109),(R u109 Z641 109)⟩,(R u100 Z1754 100),Z2826,Z3935⟩,⟨⟨(R u84 Z892 84),Z5741,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u57 Z2099 57),(R u62 (R u57 Z2966 57) 62),Z4543⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5040,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1172 71),Z6118,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2407,Z3425⟩,⟨⟨(R u65 Z428 65),Z5370,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1495 u125 125),Z7831,(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2620,Z3778⟩,⟨⟨(R Z703 u110 110),(R (R Z5614 u32 32) u96 96),(R Z703 u110 110),(R Z703 u110 110)⟩,(R (R (R u100 Z1865 100) u104 104) u116 116),Z2862,Z4211⟩,⟨⟨(R u91 (R u84 Z948 84) 91),Z5770,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,Z2157,(R u121 Z3046 121),Z4666⟩⟩,⟨⟨⟨Z270,Z5207,Z270,Z270⟩,⟨(R u57 Z1253 57),Z6888,(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2444,Z3534⟩,⟨⟨(R u76 Z481 76),Z5399,(R u76 Z481 76),(R u76 Z481 76)⟩,(R u91 Z1592 91),Z2667,Z3826⟩,⟨⟨(R u71 Z751 71),(R (R Z5638 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1924,(R (R Z2899 u54 54) u64 64),Z4306⟩,⟨⟨Z1056,Z5788,Z1056,Z1056⟩,Z2196,(R Z3120 u92 92),Z4932⟩⟩,⟨⟨⟨(R u7 Z309 7),Z5267,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1313 u30 30),Z6976,(R Z1313 u30 30),(R Z1313 u30 30)⟩,(R u57 Z2509 57),Z3606⟩,⟨⟨(R u91 Z538 91),(R (R Z5515 u32 32) u96 96),(R u91 Z538 91),(R u91 Z538 91)⟩,Z1712,(R Z2767 u125 125),Z3868⟩,⟨⟨(R u1 Z828 1),Z5711,(R u1 Z828 1),(R u1 Z828 1)⟩,(R u7 Z1996 7),(R u57 Z2945 57),(R (R Z4447 u32 32) u96 96)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5815,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2243,Z3245,(R (R Z4980 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4986 u32 32) u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1105,Z5842,Z1105,Z1105⟩,(R u100 Z2270 100),(R Z3258 u125 125)⟩,⟨⟨(R u71 Z321 71),Z5281,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1338 u92 92),Z6986,(R Z1338 u92 92),(R Z1338 u92 92)⟩,(R u121 Z2541 121),Z3642⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u92 92),(R (R Z5520 u32 32) u96 96),(R (R u76 (R Z593 u68 68) 76) u92 92),(R (R u76 (R Z593 u68 68) 76) u92 92)⟩,(R Z1734 u36 36),(R u126 Z2803 126),Z3877⟩,⟨⟨(R u65 Z849 65),Z5716,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2021 71),(R u121 Z2951 121),(R (R Z4455 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5018,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1139 7),Z5862,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R (R u109 Z2342 109) u110 110) u125 125),Z3326⟩,⟨⟨(R u71 Z363 71),(R (R Z5346 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R u28 (R (R (R Z1419 u12 12) u20 20) u27 27) 28) u32 32),(R Z7562 u116 116),(R (R u28 (R (R (R Z1419 u12 12) u20 20) u27 27) 28) u32 32),(R (R u28 (R (R (R Z1419 u12 12) u20 20) u27 27) 28) u32 32)⟩,Z2593,Z3716⟩,⟨⟨(R Z677 u30 30),(R (R Z5602 u32 32) u96 96),(R Z677 u30 30),(R Z677 u30 30)⟩,(R Z1787 u36 36),Z2836,Z4055⟩,⟨⟨(R u84 Z903 84),Z5746,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u121 (R u109 Z2121 109) 121),(R u126 (R u121 Z2996 121) 126),Z4575⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5046,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1205 u20 20),Z6158,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u109 Z2429 109),Z3458⟩,⟨⟨Z458,Z5377,Z458,Z458⟩,(R u126 Z1536 126),Z2651,Z3786⟩,⟨⟨(R u7 Z713 7),(R (R Z5620 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u116 116),Z2868,Z4239⟩,⟨⟨(R (R u84 (R Z1017 u68 68) 84) u92 92),Z5777,(R (R u84 (R Z1017 u68 68) 84) u92 92),(R (R u84 (R Z1017 u68 68) 84) u92 92)⟩,Z2171,(R u121 (R u91 Z3057 91) 121),Z4691⟩⟩,⟨⟨⟨Z290,(R (R Z5240 u32 32) u96 96),Z290,Z290⟩,⟨(R u121 Z1270 121),Z6925,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2463,Z3564⟩,⟨⟨Z491,Z5407,Z491,Z491⟩,(R u1 Z1666 1),(R (R Z2740 u54 54) u61 61),Z3833⟩,⟨⟨(R Z780 u12 12),(R (R Z5643 u32 32) u96 96),(R Z780 u12 12),(R Z780 u12 12)⟩,(R Z1948 u54 54),Z2913,(R (R Z4426 u32 32) u96 96)⟩,⟨⟨(R Z1070 u69 69),Z5800,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2214,(R u126 Z3201 126),Z4942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4990 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1110,Z5846,Z1110,Z1110⟩,(R u100 Z2276 100),(R Z3263 u125 125)⟩,⟨⟨(R u71 Z329 71),Z5298,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1381 91),Z7026,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u121 Z2548 121),Z3672⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u92 92),Z5548,(R (R u76 (R Z598 u68 68) 76) u92 92),(R (R u76 (R Z598 u68 68) 76) u92 92)⟩,Z1743,(R u126 Z2812 126),Z3881⟩,⟨⟨(R u65 Z856 65),Z5732,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2053 u36 36),(R u121 Z2956 121),(R (R Z4461 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5025,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1158 71),Z5868,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u62 Z2360 62),Z3353⟩,⟨⟨(R u1 Z395 1),(R (R Z5350 u32 32) u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7631,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R Z2610 u116 116),Z3756⟩,⟨⟨Z683,(R (R Z5606 u32 32) u96 96),Z683,Z683⟩,(R u100 Z1794 100),Z2854,Z4098⟩,⟨⟨Z909,Z5755,Z909,Z909⟩,(R u121 (R u109 Z2128 109) 121),(R u57 Z3019 57),Z4582⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5052,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1220 84),(R Z6694 u116 116),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2435,Z3505⟩,⟨⟨(R u76 Z470 76),Z5381,(R u76 Z470 76),(R u76 Z470 76)⟩,(R Z1547 u96 96),Z2659,Z3801⟩,⟨⟨(R u71 Z739 71),(R (R Z5624 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1903,Z2874,(R (R Z4263 u32 32) u96 96)⟩,⟨⟨(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),Z5781,(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116)⟩,Z2186,Z3071,Z4710⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5245 u32 32) u96 96),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6947,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R Z2480 u64 64),Z3581⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z5414,(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,(R u65 Z1695 65),Z2749,Z3858⟩,⟨⟨(R u76 Z795 76),(R (R Z5647 u32 32) u96 96),(R u76 Z795 76),(R u76 Z795 76)⟩,(R (R Z1972 u104 104) u110 110),(R Z2928 u104 104),(R (R Z4431 u32 32) u96 96)⟩,⟨⟨(R Z1075 u69 69),Z5805,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2236,(R u126 Z3208 126),Z4950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5007,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1121,Z5850,Z1121,Z1121⟩,(R u100 (R u76 Z2283 76) 100),(R u126 Z3301 126)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5305,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u91 Z1387 91),Z7244,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2560,Z3679⟩,⟨⟨(R u109 Z632 109),Z5570,(R u109 Z632 109),(R u109 Z632 109)⟩,(R u100 Z1751 100),(R u126 Z2818 126),Z3885⟩,⟨⟨Z882,Z5738,Z882,Z882⟩,(R u57 Z2091 57),(R u121 Z2963 121),(R (R Z4467 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5037,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1167 71),(R Z5958 u68 68),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u62 Z2367 62),Z3382⟩,⟨⟨(R u65 Z422 65),Z5367,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1485,(R Z7676 u116 116),Z1485,Z1485⟩,Z2614,Z3763⟩,⟨⟨(R Z700 u110 110),(R (R Z5611 u32 32) u96 96),(R Z700 u110 110),(R Z700 u110 110)⟩,Z1805,Z2858,Z4110⟩,⟨⟨(R Z940 u20 20),Z5759,(R Z940 u20 20),(R Z940 u20 20)⟩,Z2147,(R u57 Z3030 57),Z4610⟩⟩,⟨⟨⟨Z247,(R (R Z5195 u32 32) u96 96),Z247,Z247⟩,⟨(R Z1232 u96 96),(R Z6767 u68 68),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u109 Z2440 109),Z3530⟩,⟨⟨(R u76 Z478 76),Z5389,(R u76 Z478 76),(R u76 Z478 76)⟩,(R (R Z1574 u27 27) u32 32),(R Z2663 u116 116),Z3808⟩,⟨⟨(R u71 Z746 71),(R (R Z5635 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u109 Z1911 109),Z2878,Z4301⟩,⟨⟨Z1044,Z5785,Z1044,Z1044⟩,Z2190,Z3103,(R (R Z4924 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5263,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u28 Z1290 28),Z6965,(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R (R Z2504 u104 104) u110 110),Z3589⟩,⟨⟨(R u91 (R u76 Z529 76) 91),(R (R Z5511 u32 32) u96 96),(R u91 (R u76 Z529 76) 91),(R u91 (R u76 Z529 76) 91)⟩,(R u65 Z1703 65),Z2761,Z3862⟩,⟨⟨(R Z808 u96 96),(R (R Z5651 u32 32) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,(R u7 Z1986 7),(R u57 Z2939 57),(R (R Z4443 u32 32) u96 96)⟩,⟨⟨Z1082,Z5810,Z1082,Z1082⟩,Z2240,(R (R Z3233 u61 61) u64 64),Z4973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5014,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1128,Z5856,Z1128,Z1128⟩,(R u100 (R u76 Z2288 76) 100),Z3317⟩,⟨⟨(R u7 Z342 7),(R (R Z5341 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u91 Z1391 91) u92 92),Z7428,(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,(R Z2582 u54 54),Z3710⟩,⟨⟨(R u109 Z644 109),Z5586,(R u109 Z644 109),(R u109 Z644 109)⟩,Z1756,Z2827,Z3939⟩,⟨⟨(R u84 Z894 84),Z5742,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u121 Z2112 121),(R u62 (R u57 Z2970 57) 62),Z4554⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5042,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1174 71),Z6126,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2408,Z3427⟩,⟨⟨(R u65 Z430 65),Z5371,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1496 u125 125),(R Z7851 u116 116),(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2623,Z3780⟩,⟨⟨(R Z704 u110 110),(R (R Z5615 u32 32) u96 96),(R Z704 u110 110),(R Z704 u110 110)⟩,(R (R u100 (R Z1866 u68 68) 100) u104 104),Z2863,Z4215⟩,⟨⟨(R u91 (R u84 Z952 84) 91),Z5771,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,Z2159,(R u121 Z3047 121),Z4679⟩⟩,⟨⟨⟨Z286,Z5233,Z286,Z286⟩,⟨(R u57 Z1254 57),Z6889,(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2446,Z3545⟩,⟨⟨(R u76 Z482 76),Z5401,(R u76 Z482 76),(R u76 Z482 76)⟩,(R u91 Z1597 91),Z2668,Z3827⟩,⟨⟨Z754,(R (R Z5639 u32 32) u96 96),Z754,Z754⟩,Z1925,(R (R Z2900 u54 54) u64 64),Z4310⟩,⟨⟨Z1058,Z5796,Z1058,Z1058⟩,Z2207,(R (R Z3121 u92 92) u116 116),Z4933⟩⟩,⟨⟨⟨(R u7 Z310 7),Z5271,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1322,(R Z6977 u104 104),Z1322,Z1322⟩,(R u57 Z2512 57),Z3613⟩,⟨⟨(R u76 Z573 76),(R (R Z5516 u32 32) u96 96),(R u76 Z573 76),(R u76 Z573 76)⟩,Z1717,(R Z2769 u125 125),Z3873⟩,⟨⟨(R u65 Z840 65),Z5712,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1997 7),(R u57 Z2946 57),(R (R Z4449 u32 32) u96 96)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5816,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2245,Z3246,(R (R Z4981 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22946 ok22946)
