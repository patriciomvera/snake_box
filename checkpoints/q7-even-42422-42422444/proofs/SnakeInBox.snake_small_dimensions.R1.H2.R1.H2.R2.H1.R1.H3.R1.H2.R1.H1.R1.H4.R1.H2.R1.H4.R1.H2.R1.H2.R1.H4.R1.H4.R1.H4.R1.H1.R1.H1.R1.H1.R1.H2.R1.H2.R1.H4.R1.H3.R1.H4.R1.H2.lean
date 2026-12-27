import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
private def s36054 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 57349) (lf 57349)) (node (lf 12819095707) (lf 819738698689445912) (lf 12819095707) (lf 12819095707)) (node (lf 869299194305118368) (lf 8412670162993851039802) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892579) (lf 6124994649384040972300) (lf 1892579) (lf 1892579))) (node (node (lf 40134926082057) (lf 83571943735320) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540203047) (lf 954863182198259752) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912455614661) (lf 8486511200076538052698) (lf 114912455614661) (lf 114912455614661)) (node (lf 130857051963562) (lf 7453250299084138692628) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 5435957261) (lf 119852807651339) (lf 5435957261) (lf 5435957261)) (node (lf 4362461229) (lf 8412553061706957799468) (lf 4362461229) (lf 4362461229)) (node (lf 5436465225) (lf 134705745281094) (lf 5436465225) (lf 5436465225)) (node (lf 17181868220) (lf 1044942875756363798) (lf 17181868220) (lf 17181868220))) (node (node (lf 1261025489527668744) (lf 1035937874518523976) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1414164371814563866) (lf 1026940568519524404) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 16711852233) (lf 7674566185375712411656) (lf 16711852233) (lf 16711852233)) (node (lf 3293463) (lf 7674728330355460833316) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335429) (lf 3244369) (lf 1335429) (lf 1335429)) (node (lf 15100813471) (lf 7822257240352062128152) (lf 15100813471) (lf 15100813471)) (node (lf 13624729795) (lf 8486403099391829803072) (lf 13624729795) (lf 13624729795)) (node (lf 1099005867797004452) (lf 1044926382410612748) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 221195) (lf 94560953106439) (lf 221195) (lf 221195)) (node (lf 22542605918217) (lf 1116998268757737512) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638077641) (lf 1103463281693196296) (lf 15638077641) (lf 15638077641)) (node (lf 974899) (lf 1044943975133790228) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 864791188308672523) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 9371846803936382615596) (lf 12282388627) (lf 12282388627)) (node (lf 14698586323) (lf 828739306377019400) (lf 14698586323) (lf 14698586323)) (node (lf 1153061708849987774) (lf 891813891624452122) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10805780617) (lf 1008926172627337306) (lf 10805780617) (lf 10805780617)) (node (lf 12685107373) (lf 8043618185729653817398) (lf 12685107373) (lf 12685107373)) (node (lf 794715) (lf 828755799051681800) (lf 794715) (lf 794715)) (node (lf 3227941) (lf 7305793449980110340134) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483101701) (lf 3539301) (lf 2483101701) (lf 2483101701)) (node (lf 11208532131) (lf 9150566928849641881624) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 9150620994035402981440) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805324288167) (lf 6051207677487115059220) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11610988677) (lf 125353654517800) (lf 11610988677) (lf 11610988677)) (node (lf 1417261) (lf 1117012562409111592) (lf 1417261) (lf 1417261)) (node (lf 14698504387) (lf 1103512759985618956) (lf 14698504387) (lf 14698504387)) (node (lf 2007269) (lf 828750302432985110) (lf 2007269) (lf 2007269))) (node (node (lf 46732801155093) (lf 954865384644313146) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512784544503578646) (lf 9371972904725949218860) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295802005) (lf 7453151213295266594824) (lf 14295802005) (lf 14295802005)) (node (lf 3285391) (lf 891813892027105312) (lf 3285391) (lf 3285391))) (node (node (lf 8043618172539877081226) (lf 1117015862219309152) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405495) (lf 8043735279319965663286) (lf 106115691405495) (lf 106115691405495)) (node (lf 140202833862863) (lf 7453340364479616499720) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522861) (lf 127556101013566) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221666949) (lf 3506553) (lf 13221666949) (lf 13221666949)) (node (lf 55528894341157) (lf 1026915279751708712) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736542807803314182) (lf 8486529204579442917448) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136904835915977) (lf 7305631310497920057364) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1433745) (lf 1008900883591462956) (lf 1433745) (lf 1433745)) (node (lf 385063) (lf 1026915279751774252) (lf 385063) (lf 385063)) (node (lf 6375989323) (lf 1103490771497566246) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 7674593214670058078230) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256632915856673923078) (lf 981890277923356683) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9076653869361651925142) (lf 1026926274868150324) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577716375) (lf 1044917586049024008) (lf 16577716375) (lf 16577716375)) (node (lf 3178765) (lf 8781541979780278698016) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 900803493189976088) (lf 1302559) (lf 1302559)) (node (lf 7084410014100092207262) (lf 9150620988537844842550) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 17248821471) (lf 5534689831825006821388) (lf 17248821471) (lf 17248821471)) (node (lf 3440955) (lf 127558248497246) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548869) (lf 3293511) (lf 548869) (lf 548869)) (node (lf 14966841503) (lf 981868287690702872) (lf 14966841503) (lf 14966841503)) (node (lf 1153027620231119008) (lf 8412697184591615311930) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1859747) (lf 7674521151578461880332) (lf 1859747) (lf 1859747))) (node (node (lf 79791760605869319544422404) (lf 819738704125280280) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 88859811120685952419553286) (lf 864793387331960872) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027399367) (lf 9371972930014716657754) (lf 14027399367) (lf 14027399367)) (node (lf 8523735087) (lf 909828289731313684) (lf 8523735087) (lf 8523735087))) (node (node (lf 270353) (lf 123151745187851) (lf 270353) (lf 270353)) (node (lf 4362444841) (lf 7379562415175108132908) (lf 4362444841) (lf 4362444841)) (node (lf 12396644407632502259728) (lf 1103512764146368586) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1720444884563640382) (lf 8191246163922941165590) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 88520954929289) (lf 1144024265575612488) (lf 88520954929289) (lf 88520954929289)) (node (lf 105016045559963) (lf 1026943867054456884) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711753881) (lf 828752500516749320) (lf 16711753881) (lf 16711753881)) (node (lf 3490073) (lf 1044949473765752868) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335431) (lf 3211615) (lf 1335431) (lf 1335431)) (node (lf 15100813465) (lf 9371783742546483036184) (lf 15100813465) (lf 15100813465)) (node (lf 8338874188302428700867) (lf 8265096213702441074752) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 56631493189671) (lf 936849886958714892) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1269899) (lf 100059182333963) (lf 1269899) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 1008916274136809512) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8560226109437932765320) (lf 1103473177297993736) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2023669) (lf 1044946174157078548) (lf 2023669) (lf 2023669))) (node (node (lf 5570224147) (lf 954863185889493046) (lf 5570224147) (lf 5570224147)) (node (lf 29140480991253) (lf 8486457131592242069548) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728707) (lf 7674476113383164837896) (lf 1728707) (lf 1728707)) (node (lf 17249067201) (lf 6125057710773940551712) (lf 17249067201) (lf 17249067201))) (node (node (lf 1269787) (lf 1035947770391609434) (lf 1269787) (lf 1269787)) (node (lf 1548461) (lf 7379562420672666271798) (lf 1548461) (lf 1548461)) (node (lf 69825498701915) (lf 7674611221371986198536) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227943) (lf 7674737338654227218470) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 11476983971) (lf 9150611964845915668504) (lf 11476983971) (lf 11476983971)) (node (lf 125908377215173) (lf 8412670170690432434248) (lf 125908377215173) (lf 125908377215173)) (node (lf 127008828350631) (lf 7305586274501646270484) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 253969) (lf 94561490010119) (lf 253969) (lf 253969)) (node (lf 1351104630041640972) (lf 1117015860944044072) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027366541) (lf 1103496267982045206) (lf 14027366541) (lf 14027366541)) (node (lf 8121147495) (lf 7674566193072293806102) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108257235091) (lf 981886979388424203) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015777091751) (lf 1008906378532012084) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728663) (lf 8781316786604770230280) (lf 1728663) (lf 1728663)) (node (lf 3350935) (lf 1071957877122252832) (lf 3350935) (lf 3350935))) (node (node (lf 10403094669) (lf 1117018061242564708) (lf 10403094669) (lf 10403094669)) (node (lf 106115691372719) (lf 9150539923744552026166) (lf 106115691372719) (lf 106115691372719)) (node (lf 14967070879) (lf 8191237149027105013768) (lf 14967070879) (lf 14967070879)) (node (lf 3309873) (lf 999906881764573252) (lf 3309873) (lf 3309873)))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (node (lf 125905692565637) (lf 100059182432296) (lf 125905692565637) (lf 125905692565637)) (node (lf 127007083520195) (lf 9372062992111659581512) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108541542600) (lf 8781370836397368541204) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1695883) (lf 1116987273641295883) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 6863008545114027376684) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 1103512761730449446) (lf 7449862223) (lf 7449862223)) (node (lf 25233924214) (lf 891813891356016662) (lf 25233924214) (lf 25233924214))) (node (node (lf 10671562903) (lf 1035933474257109003) (lf 10671562903) (lf 10671562903)) (node (lf 106115288719513) (lf 1008916274136809524) (lf 106115288719513) (lf 106115288719513)) (node (lf 1745097) (lf 7305604282303086018568) (lf 1745097) (lf 1745097)) (node (lf 3162383) (lf 8781587015776552484896) (lf 3162383) (lf 3162383))) (node (node (lf 6375612447) (lf 1026904284635398168) (lf 6375612447) (lf 6375612447)) (node (lf 9371810785588483047582) (lf 7822284280641524072506) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101206689) (lf 6124985642184786214924) (lf 15101206689) (lf 15101206689)) (node (lf 3211583) (lf 7674737355146901635140) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 548875) (lf 3490121) (lf 548875) (lf 548875)) (node (lf 53330676293657) (lf 1116976278525083672) (lf 53330676293657) (lf 53330676293657)) (node (lf 5033730115) (lf 9150593969139103825978) (lf 5033730115) (lf 5033730115)) (node (lf 1603336999258325028) (lf 7453178237092054122508) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 684626317392527492) (lf 954846692946640920) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005875298467) (lf 1008908577555300392) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490512009) (lf 9150612004428334268512) (lf 13490512009) (lf 13490512009)) (node (lf 17114718415) (lf 1044939577087213588) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805715085) (lf 126452897726516) (lf 10805715085) (lf 10805715085)) (node (lf 532497) (lf 8412580083304722071596) (lf 532497) (lf 532497)) (node (lf 14027399313) (lf 134706148212846) (lf 14027399313) (lf 14027399313)) (node (lf 141304358887615) (lf 8191291199919214952470) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10268893321) (lf 1008922874092453972) (lf 10268893321) (lf 10268893321)) (node (lf 105015911211163) (lf 1035953265466703924) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909905995) (lf 1044925282630533128) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277083) (lf 891813892429758502) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597579) (lf 3408225) (lf 1597579) (lf 1597579)) (node (lf 123708011454609) (lf 7822320290746845429784) (lf 123708011454609) (lf 123708011454609)) (node (lf 11953868501719538221060) (lf 8412697187890150195264) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13208400242012121219110) (lf 1044939576550342668) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 9887652990688889487364) (lf 105557411561483) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11745468587) (lf 981901273039798312) (lf 11745468587) (lf 11745468587)) (node (lf 1486237360290619402) (lf 1103492968507588616) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 2023651) (lf 1044957169273520148) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 1008906381418037302) (lf 14161191059) (lf 14161191059)) (node (lf 169328347742228) (lf 8412697176895033917484) (lf 169328347742228) (lf 169328347742228)) (node (lf 1744981) (lf 5682263782215928414216) (lf 1744981) (lf 1744981)) (node (lf 1157564758855778496) (lf 828753601639006240) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 85232590957989897410068490) (lf 1144034160575987723) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956087) (lf 8412580088802280210486) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913153249393756454942) (lf 891813890416492552) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162411) (lf 8191291208715307974694) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 15235113123) (lf 94561490010152) (lf 15235113123) (lf 15235113123)) (node (lf 15369543813) (lf 8412697192288196706376) (lf 15369543813) (lf 15369543813)) (node (lf 135805189808295) (lf 828747003763834900) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385035) (lf 837764092583575559) (lf 385035) (lf 385035)) (node (lf 103915460010125) (lf 1117019159478976552) (lf 103915460010125) (lf 103915460010125)) (node (lf 13557596300) (lf 134702523777060) (lf 13557596300) (lf 13557596300)) (node (lf 7986798647) (lf 7674584207470803320854) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295408773) (lf 1026922976333217803) (lf 14295408773) (lf 14295408773)) (node (lf 105015642841255) (lf 900822184887795764) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023623) (lf 6124994647185017716744) (lf 2023623) (lf 2023623)) (node (lf 3547567) (lf 1044939577892519968) (lf 3547567) (lf 3547567))) (node (node (lf 12684894357) (lf 1117019160754192486) (lf 12684894357) (lf 12684894357)) (node (lf 140200686117023) (lf 8486484158687564480566) (lf 140200686117023) (lf 140200686117023)) (node (lf 9371954918371161129118) (lf 8191246156226359771144) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3473717) (lf 999907981276201030) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1122439) (lf 3441023) (lf 1122439) (lf 1122439)) (node (lf 125355399856260) (lf 116553870114856) (lf 125355399856260) (lf 125355399856260)) (node (lf 8486430125394151096454) (lf 8412724220483030745172) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040878283) (lf 8191093040436098662420) (lf 16040878283) (lf 16040878283))) (node (node (lf 1433759) (lf 102258474123275) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 8264961094718503436332) (lf 7449600047) (lf 7449600047)) (node (lf 16040730831) (lf 16443572408) (lf 16040730831) (lf 16040730831)) (node (lf 16712130745) (lf 1071957876451164182) (lf 16712130745) (lf 16712130745))) (node (node (lf 12282224791) (lf 1144019866924613643) (lf 12282224791) (lf 12282224791)) (node (lf 1116998273120780440) (lf 1144024264971190324) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 2040033) (lf 6051252706886319079432) (lf 2040033) (lf 2040033)) (node (lf 3293455) (lf 7674593222366639472676) (lf 3293455) (lf 3293455))) (node (node (lf 4228112407) (lf 6715389545532692463640) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028256) (lf 7822320309438543102010) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859683) (lf 7231790286609372577804) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 1044949475913236548) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260747) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87046201075363972919787536) (lf 8412535036313332006936) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13356277955) (lf 9150620990736868098106) (lf 13356277955) (lf 13356277955)) (node (lf 128108474425509) (lf 6272631652368769122316) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 900803498022609030) (lf 1035911486239457304) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1035927981061849222) (lf 954868679756480552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455598217) (lf 9150621013826612281444) (lf 114912455598217) (lf 114912455598217)) (node (lf 1144045712428351662) (lf 8781532965983954173972) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14027071633) (lf 136348770959412) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 8043681230626878980140) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 5903588682303826657288) (lf 6107603027) (lf 6107603027)) (node (lf 140204310257855) (lf 7453223280784909303834) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 101715094446217) (lf 1117009264881107028) (lf 101715094446217) (lf 101715094446217)) (node (lf 855787295844155546) (lf 1144040757645852724) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122060489244874) (lf 7305658325498614562824) (lf 122060489244874) (lf 122060489244874)) (node (lf 3244321) (lf 127555698212902) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7158066364012550996100) (lf 3375461) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2885984291) (lf 9150485864056349065240) (lf 2885984291) (lf 2885984291)) (node (lf 13490495683) (lf 9150593972437638709312) (lf 13490495683) (lf 13490495683)) (node (lf 135805726957799) (lf 8781541968785162420236) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 9731940485) (lf 116557292929064) (lf 9731940485) (lf 9731940485)) (node (lf 11745452195) (lf 1117009263874179112) (lf 11745452195) (lf 11745452195)) (node (lf 14698504387) (lf 1103512759717183496) (lf 14698504387) (lf 14698504387)) (node (lf 1859763) (lf 7674539171474529533974) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 864793392096739386) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 8486511174787770613804) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531270608053633044) (lf 828743704423596040) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3219847) (lf 1044926383752790048) (lf 3219847) (lf 3219847))) (node (node (lf 12550627475) (lf 1035951068658057312) (lf 12550627475) (lf 12550627475)) (node (lf 69823216672815) (lf 8043681236124437119030) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025195727) (lf 127555697967112) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309867) (lf 127555698245674) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (node (lf 29140078370853) (lf 900814488306286632) (lf 29140078370853) (lf 29140078370853)) (node (lf 56629748359235) (lf 8412724213885960978504) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076843046387410583718) (lf 6051252713483388846100) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81605370723245044590002182) (lf 900814492802809900) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 846771849111306380) (lf 900814488306352172) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465223) (lf 134705745002532) (lf 5436465223) (lf 5436465223)) (node (lf 17114783975) (lf 7010510428015306260502) (lf 17114783975) (lf 17114783975))) (node (node (lf 30238650343447) (lf 1116994970222805003) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322663) (lf 1116994970222805044) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967005335) (lf 7305586267904576503816) (lf 14967005335) (lf 14967005335)) (node (lf 3227913) (lf 8781532972581023940640) (lf 3227913) (lf 3227913))) (node (node (lf 103364831690900) (lf 774702701744554008) (lf 103364831690900) (lf 103364831690900)) (node (lf 140200551866543) (lf 9150593966940080570422) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332689952801) (lf 8191291192222633558024) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424567) (lf 999910180299456586) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 94567060045835) (lf 1122313) (lf 1122313)) (node (lf 30239724216359) (lf 136347495333928) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453641) (lf 9371972926716181774420) (lf 44535120453641) (lf 44535120453641)) (node (lf 15973761226) (lf 7305658332095684329492) (lf 15973761226) (lf 15973761226))) (node (node (lf 1187857) (lf 109960223064116) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 7379535393577343860780) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 1103496271069052996) (lf 14966972615) (lf 14966972615)) (node (lf 9445854497302812360888) (lf 8781505945485701529622) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 13745439023113) (lf 981894679258415176) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 1035944469373550644) (lf 1531963) (lf 1531963)) (node (lf 2039961) (lf 7010483398720960593928) (lf 2039961) (lf 2039961)) (node (lf 3162391) (lf 891813892295540772) (lf 3162391) (lf 3162391))) (node (node (lf 10805829783) (lf 7822194189957278826520) (lf 10805829783) (lf 10805829783)) (node (lf 141300197744825) (lf 9150485882748046737466) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504023779) (lf 8191020978444014092300) (lf 15504023779) (lf 15504023779)) (lf 3178821))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 90117) (lf 90117)) (node (lf 14966579355) (lf 837753097467363352) (lf 14966579355) (lf 14966579355)) (node (lf 1153027620231151800) (lf 9150539925943575281722) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15504007363) (lf 7231799293808627335180) (lf 15504007363) (lf 15504007363))) (node (node (lf 79790579942186610048679940) (lf 83572212170776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88858040197222780681601030) (lf 981884780365135912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512069) (lf 9150593986731289870426) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 855785094202769428) (lf 1957999) (lf 1957999))) (node (node (lf 2214731785) (lf 119856096297012) (lf 2214731785) (lf 2214731785)) (node (lf 4362461225) (lf 8486340038001930223660) (lf 4362461225) (lf 4362461225)) (node (lf 6510223433) (lf 1103512763877933126) (lf 6510223433) (lf 6510223433)) (node (lf 2089087) (lf 8781532967083465801750) (lf 2089087) (lf 2089087))) (node (node (lf 84122774184073) (lf 1035937872303685643) (lf 84122774184073) (lf 84122774184073)) (node (lf 1414162721943142426) (lf 1035947767908483124) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16711950537) (lf 8191075019440519381000) (lf 16711950537) (lf 16711950537)) (node (lf 3326231) (lf 7674737337554715590692) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597573) (lf 3260753) (lf 1597573) (lf 1597573)) (node (lf 106113677910169) (lf 8043618169236979400728) (lf 106113677910169) (lf 106113677910169)) (node (lf 14161600707) (lf 9150485886046581620800) (lf 14161600707) (lf 14161600707)) (node (lf 1099004218327990436) (lf 828755799320117260) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 352267) (lf 9060122664) (lf 352267) (lf 352267)) (node (lf 2751782921) (lf 1144019866924613672) (lf 2751782921) (lf 2751782921)) (node (lf 14027399305) (lf 1103464381204840456) (lf 14027399305) (lf 14027399305)) (node (lf 811059) (lf 8781541973183208931348) (lf 811059) (lf 811059))) (node (node (lf 3422724115) (lf 900819990092513334) (lf 3422724115) (lf 3422724115)) (node (lf 12550824099) (lf 8043735273822407524396) (lf 12550824099) (lf 12550824099)) (node (lf 14295916739) (lf 7231754255613330292744) (lf 14295916739) (lf 14295916739)) (node (lf 1148553160883421374) (lf 936849887898239002) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12416458905) (lf 1026940568519524363) (lf 12416458905) (lf 12416458905)) (node (lf 1548475) (lf 8264979114614571089974) (lf 1548475) (lf 1548475)) (node (lf 745557) (lf 7231889363602151653384) (lf 745557) (lf 745557)) (node (lf 3309861) (lf 7674728331454972461094) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3359079) (lf 4630585349) (lf 4630585349)) (node (lf 11476967587) (lf 9371927857734559154200) (lf 11476967587) (lf 11476967587)) (node (lf 14295834821) (lf 9372062987713613070400) (lf 14295834821) (lf 14295834821)) (node (lf 128108608413863) (lf 6124994653782087483412) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1155205) (lf 126450682626059) (lf 1155205) (lf 1155205)) (node (lf 3020251173) (lf 1144034160575987752) (lf 3020251173) (lf 3020251173)) (node (lf 14027415749) (lf 1103489670777962516) (lf 14027415749) (lf 14027415749)) (node (lf 2007253) (lf 7010483406417541988374) (lf 2007253) (lf 2007253))) (node (node (lf 46732801122309) (lf 954865381221548043) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015777091763) (lf 9150620983040286703660) (lf 105015777091763) (lf 105015777091763)) (node (lf 1098995421161226388) (lf 7674512142180183867400) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293443) (lf 936849888300892192) (lf 3293443) (lf 3293443))) (node (node (lf 10805797013) (lf 1144037459715145824) (lf 10805797013) (lf 10805797013)) (node (lf 106115691405487) (lf 8265096208204882935862) (lf 106115691405487) (lf 106115691405487)) (node (lf 140202833862815) (lf 7674701293364533772296) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178801) (lf 1071961177267748926) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221798021) (lf 3539321) (lf 13221798021) (lf 13221798021)) (node (lf 55528894275589) (lf 1035922479140667432) (lf 55528894275589) (lf 55528894275589)) (node (lf 12027736546106405347334) (lf 9150611991234194735176) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 136904835899593) (lf 7674566191972782178324) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1695889) (lf 1026915282100977708) (lf 1695889) (lf 1695889)) (node (lf 516143) (lf 1035922479140732972) (lf 516143) (lf 516143)) (node (lf 7449731147) (lf 1103492970520854566) (lf 7449731147) (lf 7449731147)) (node (lf 2023607) (lf 8191102048734865047574) (lf 2023607) (lf 2023607))) (node (node (lf 10256632915856606773254) (lf 1008911878707740736) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076626847213796245654) (lf 1144019866924613684) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577519767) (lf 5903651732698609958920) (lf 16577519767) (lf 16577519767)) (node (lf 3195149) (lf 7674755349754201849888) (lf 3195149) (lf 3195149))) (node (node (lf 2214846491) (lf 954846689523728408) (lf 2214846491) (lf 2214846491)) (node (lf 9371810785588751548590) (lf 9371981917422762115126) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15101321377) (lf 5682263784414951669772) (lf 15101321377) (lf 15101321377)) (node (lf 3473723) (lf 130857454469230) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548871) (lf 3342663) (lf 548871) (lf 548871)) (node (lf 8191210140627843104918) (lf 1008889885857579032) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1153027620096901280) (lf 9150566947541339553850) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1876069) (lf 8191029985643268849676) (lf 1876069) (lf 1876069))) (node (node (lf 79791760605869320014209030) (lf 837753102634795032) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 88859811120685952352403462) (lf 900822184887795752) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035271) (lf 9150621008329054142554) (lf 128107132035271) (lf 128107132035271)) (node (lf 17114718439) (lf 936849887495585812) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436088337) (lf 123154631229492) (lf 5436088337) (lf 5436088337)) (node (lf 368681) (lf 7822284272944942678060) (lf 368681) (lf 368681)) (node (lf 14027448521) (lf 134705745363024) (lf 14027448521) (lf 14027448521)) (node (lf 1720444884563509310) (lf 1044943975268007958) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 101715631349911) (lf 981901276059746388) (lf 101715631349911) (lf 101715631349911)) (node (lf 103916399583387) (lf 1035951066443415604) (lf 103916399583387) (lf 103916399583387)) (node (lf 1117015867118911640) (lf 7305649318299359805448) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3162395) (lf 828755801064947750) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597575) (lf 3277151) (lf 1597575) (lf 1597575)) (node (lf 12953329809) (lf 7379562404179991855128) (lf 12953329809) (lf 12953329809)) (node (lf 1613893) (lf 8412670166292385923136) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 999900281742016524) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1400971) (lf 102258474024971) (lf 1400971) (lf 1400971)) (node (lf 10994466657705893576714) (lf 1026930672914726952) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1663051) (lf 134702523547656) (lf 1663051) (lf 1663051)) (node (lf 2007267) (lf 8191291198819703324692) (lf 2007267) (lf 2007267))) (node (node (lf 10134659219) (lf 981884780365135883) (lf 10134659219) (lf 10134659219)) (node (lf 169328347856932) (lf 9150539918246993887276) (lf 169328347856932) (lf 169328347856932)) (node (lf 1728659) (lf 8190984947447971807240) (lf 1728659) (lf 1728659)) (node (lf 17249018081) (lf 7305649331493499338784) (lf 17249018081) (lf 17249018081))) (node (node (lf 50031738740763) (lf 1117012563415990362) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 7822284278442500816950) (lf 1564735) (lf 1564735)) (node (lf 69825498701903) (lf 1044928581165465608) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260711) (lf 8191246172719034187814) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483200005) (lf 3408241) (lf 2483200005) (lf 2483200005)) (node (lf 12013854883) (lf 9371972893730832941080) (lf 12013854883) (lf 12013854883)) (node (lf 125907571875973) (lf 9150539933640156676168) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726941383) (lf 7674521155976508391444) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385041) (lf 94567060111404) (lf 385041) (lf 385041)) (node (lf 103915460059301) (lf 1144037459110920232) (lf 103915460059301) (lf 103915460059301)) (node (lf 13960298692) (lf 134705744887830) (lf 13960298692) (lf 13960298692)) (node (lf 8121147447) (lf 8191075027137100775446) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408787) (lf 981886982677020730) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091735) (lf 1026920777309929524) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827015) (lf 5682272789415183171592) (lf 1827015) (lf 1827015)) (node (lf 3449251) (lf 7231979448788838760480) (lf 3449251) (lf 3449251))) (node (node (lf 12684845205) (lf 1144039658134208523) (lf 12684845205) (lf 12684845205)) (node (lf 106115691372703) (lf 9371900852629469298742) (lf 106115691372703) (lf 106115691372703)) (node (lf 140202699612367) (lf 1044942874816839688) (lf 140202699612367) (lf 140202699612367)) (node (lf 3375413) (lf 127556503666756) (lf 3375413) (lf 3375413)))) (node (node (node (lf 188423) (lf 3359103) (lf 188423) (lf 188423)) (node (lf 94569074278532) (lf 102258474123304) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893181639) (lf 8412697198885266473044) (lf 13893181639) (lf 13893181639)) (node (lf 1117020816129425608) (lf 6125057704176870785044) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1302663) (lf 1116987274916986924) (lf 1302663) (lf 1302663)) (node (lf 7449468971) (lf 7379517379178834346028) (lf 7449468971) (lf 7449468971)) (node (lf 14027448523) (lf 134705745051690) (lf 14027448523) (lf 14027448523)) (node (lf 25233924214) (lf 936849887629803542) (lf 25233924214) (lf 25233924214))) (node (node (lf 12282175639) (lf 1116998269764829248) (lf 12282175639) (lf 12282175639)) (node (lf 136902151184567) (lf 1026930672914726964) (lf 136902151184567) (lf 136902151184567)) (node (lf 2040021) (lf 7453178234893030866952) (lf 2040021) (lf 2040021)) (node (lf 3211535) (lf 1044957170078826528) (lf 3211535) (lf 3211535))) (node (node (lf 2080595991) (lf 1116976278524985368) (lf 2080595991) (lf 2080595991)) (node (lf 9371806279240076607646) (lf 8265006138411358617658) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17248821409) (lf 6272559594774731063308) (lf 17248821409) (lf 17248821409)) (node (lf 3244351) (lf 8191246189211708604484) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 286739) (lf 3162443) (lf 286739) (lf 286739)) (node (lf 10625612834976808763408) (lf 1143997876691959832) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 5033746499) (lf 9371954898024021098554) (lf 5033746499) (lf 5033746499)) (node (lf 1603336999258325028) (lf 7305631306099873546252) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 7379382255801213173892) (lf 981868290710913048) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005875364007) (lf 1026922976333217832) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147913) (lf 9371972933313251541088) (lf 128106595147913) (lf 128106595147913)) (node (lf 17114718383) (lf 7305793440084505690132) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940557) (lf 126450682724363) (lf 14026940557) (lf 14026940557)) (node (lf 11215908652483279650832) (lf 9150449846254446313516) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 15101206673) (lf 5460866824533992112136) (lf 15101206673) (lf 15101206673)) (node (lf 141304358756543) (lf 1044949472826228758) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12416393367) (lf 1026937269984591883) (lf 12416393367) (lf 12416393367)) (node (lf 102816351084699) (lf 1117018059967332404) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909840411) (lf 828753600028393480) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293467) (lf 909828290939273254) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1335443) (lf 3440993) (lf 1335443) (lf 1335443)) (node (lf 8265006124671624741008) (lf 8043681219631762702360) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 11953940559313576148996) (lf 9150566950839874437184) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407277777123) (lf 7674728317161321299980) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1206973497100812292) (lf 109960223064104) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11611234467) (lf 1008922871206674472) (lf 11611234467) (lf 11611234467)) (node (lf 12175256455500754599946) (lf 1103496267042521096) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023635) (lf 5903651740395191353366) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 1026920777309929483) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 9150566939844758159404) (lf 1499191) (lf 1499191)) (node (lf 5704933445) (lf 5903624711100845686792) (lf 5704933445) (lf 5704933445)) (node (lf 3162371) (lf 7231871362397781671968) (lf 3162371) (lf 3162371))) (node (node (lf 10671579283) (lf 1026943869403299936) (lf 10671579283) (lf 10671579283)) (node (lf 69823216705591) (lf 9150449851752004452406) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913288357932668928030) (lf 909828288926007304) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3195179) (lf 1044949473899970598) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000343173) (lf 3359091) (lf 10000343173) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 819749693805658152) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182341) (lf 8486484168583169130568) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870068535266394310) (lf 7453178241490100633620) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 385055) (lf 837764092583575563) (lf 385055) (lf 385055)) (node (lf 103365704237220) (lf 819749693805723692) (lf 103365704237220) (lf 103365704237220)) (node (lf 13960249484) (lf 1103489671851704356) (lf 13960249484) (lf 13960249484)) (node (lf 16712130791) (lf 8191093041535610290198) (lf 16712130791) (lf 16712130791))) (node (node (lf 954846693886673028) (lf 1035930177937129530) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642841239) (lf 954865381221548084) (lf 105015642841239) (lf 105015642841239)) (node (lf 1630359) (lf 6272568599774962565128) (lf 1630359) (lf 1630359)) (node (lf 3383707) (lf 7305793446681575456800) (lf 3383707) (lf 3383707))) (node (node (lf 12684894349) (lf 1144040757645852683) (lf 12684894349) (lf 12684894349)) (node (lf 105015911309487) (lf 9150566945342316298294) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843297) (lf 1044943974328483848) (lf 1843297) (lf 1843297)) (node (lf 3506485) (lf 127556637884486) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1237127) (lf 3539327) (lf 1237127) (lf 1237127)) (node (lf 1026915284114751620) (lf 119852807651368) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 9150593983432754987092) (lf 1646665) (lf 1646665)) (node (lf 16040878251) (lf 1044925283435839508) (lf 16040878251) (lf 16040878251))) (node (node (lf 1695903) (lf 105562176487476) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 8412535047308448284716) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 1103496270666399806) (lf 13893198023) (lf 13893198023)) (node (lf 17249018089) (lf 7305766419586253045782) (lf 17249018089) (lf 17249018089))) (node (node (lf 6715326495144419672198) (lf 954873081225707592) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136351858475160) (lf 981901273039798324) (lf 136351858475160) (lf 136351858475160)) (node (lf 1843353) (lf 6125039683181291503624) (lf 1843353) (lf 1843353)) (node (lf 3326223) (lf 1044926384021225508) (lf 3326223) (lf 3326223))) (node (node (lf 6375596055) (lf 6862963498122637312024) (lf 6375596055) (lf 6375596055)) (node (lf 106115691421881) (lf 8043681238323460374586) (lf 106115691421881) (lf 106115691421881)) (node (lf 6913040483) (lf 7305577262904345001996) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 1044949476047454278) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (node (lf 10625756967207516176400) (lf 9150404799263056248856) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 13624713411) (lf 9372062984415078187066) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 828752500785184780) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 900803498022609028) (lf 1116976279532273688) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1035927981531652230) (lf 981890277923356712) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15638012101) (lf 9372063007504822370404) (lf 15638012101) (lf 15638012101)) (node (lf 909393) (lf 7453376399873705295892) (lf 909393) (lf 909393))) (node (node (lf 936836693155217544) (lf 139647037456436) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 3959873587) (lf 8265042159511796252716) (lf 3959873587) (lf 3959873587)) (node (lf 5704933395) (lf 6051162634893771505672) (lf 5704933395) (lf 5704933395)) (node (lf 140203773386943) (lf 828753601236353050) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10268876937) (lf 1117009263874179083) (lf 10268876937) (lf 10268876937)) (node (lf 846779546229620890) (lf 1144050653250650164) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122060489244826) (lf 7453232278088559411208) (lf 122060489244826) (lf 122060489244826)) (node (lf 3277089) (lf 1071957877524906022) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1089541) (lf 3391845) (lf 1089541) (lf 1089541)) (node (lf 2886000675) (lf 9371846792941266337816) (lf 2886000675) (lf 2886000675)) (node (lf 125907571876035) (lf 9371954901322555981888) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407277777095) (lf 1044949472155140108) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11611021453) (lf 116553870016523) (lf 11611021453) (lf 11611021453)) (node (lf 12550791339) (lf 1144030862041055272) (lf 12550791339) (lf 12550791339)) (node (lf 1663171) (lf 1103463281961631756) (lf 1663171) (lf 1663171)) (node (lf 1728691) (lf 8191048005539336503318) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 864793387331960843) (lf 14161240211) (lf 14161240211)) (node (lf 65425170161703) (lf 9150593961442522431532) (lf 65425170161703) (lf 65425170161703)) (node (lf 14295916741) (lf 7010429355525432049672) (lf 14295916741) (lf 14295916741)) (node (lf 3227907) (lf 7305676353091263610912) (lf 3227907) (lf 3227907))) (node (node (lf 14698111123) (lf 1035951066443415563) (lf 14698111123) (lf 14698111123)) (node (lf 96111964126363120197550110) (lf 8412616117599299239990) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140202833862875) (lf 1071957875511640072) (lf 140202833862875) (lf 140202833862875)) (node (lf 3391789) (lf 882809992917844030) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (node (lf 55528357437477) (lf 954857684640038952) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630151028807) (lf 8486511190180933402696) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870068535266164902) (lf 6125039689778361270292) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187979) (lf 954857688062918700) (lf 1187979) (lf 1187979)) (node (lf 103365704188044) (lf 954857684640104492) (lf 103365704188044) (lf 103365704188044)) (node (lf 6376005711) (lf 1103512761596231716) (lf 6376005711) (lf 6376005711)) (node (lf 2089207) (lf 7231871356900223533078) (lf 2089207) (lf 2089207))) (node (node (lf 84022336846697872777953286) (lf 1144016568389681163) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505322647) (lf 900825483422728244) (lf 135802505322647) (lf 135802505322647)) (node (lf 14161600663) (lf 7453160220494521352200) (lf 14161600663) (lf 14161600663)) (node (lf 3260681) (lf 7453376406470775062560) (lf 3260681) (lf 3260681))) (node (node (lf 103364831690892) (lf 83566373699608) (lf 103364831690892) (lf 103364831690892)) (node (lf 140200551866527) (lf 9371954895824997842998) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510223393) (lf 1044949471886704648) (lf 6510223393) (lf 6510223393)) (node (lf 3522871) (lf 127556906319946) (lf 3522871) (lf 3522871)))) (node (node (node (lf 40133852209157) (lf 109960223064075) (lf 40133852209157) (lf 40133852209157)) (node (lf 56628003282983) (lf 139646432870440) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120437257) (lf 9150621005030519259220) (lf 44535120437257) (lf 44535120437257)) (node (lf 15973761194) (lf 7674593213570546450452) (lf 15973761194) (lf 15973761194))) (node (node (lf 1140957193) (lf 109960491499572) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 7822257251347178405932) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 134705745264708) (lf 16040714439) (lf 16040714439)) (node (lf 2105589) (lf 7305793441184017317910) (lf 2105589) (lf 2105589))) (node (node (lf 18143619768329) (lf 1008916276754251848) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576050203) (lf 1117009263874179124) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101239497) (lf 7231844327605877866504) (lf 15101239497) (lf 15101239497)) (node (lf 3211543) (lf 909828290805055524) (lf 3211543) (lf 3211543))) (node (node (lf 12819112095) (lf 8264916047727113371672) (lf 12819112095) (lf 12819112095)) (node (lf 141300197744801) (lf 9371846811632964010042) (lf 141300197744801) (lf 141300197744801)) (node (lf 1876195) (lf 1044916486805815308) (lf 1876195) (lf 1876195)) (lf 3195205))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 155653) (lf 155653)) (node (lf 12819095703) (lf 864774695634239512) (lf 12819095703) (lf 12819095703)) (node (lf 9445602264933595545760) (lf 9371900854828492554298) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15504007331) (lf 7305586270103599759372) (lf 15504007331) (lf 15504007331))) (node (node (lf 79791760533807327459983364) (lf 83571943833624) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811084653856798556166) (lf 1008906378532012072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595147973) (lf 9371954915616207143002) (lf 128106595147973) (lf 128106595147973)) (node (lf 8523735143) (lf 882806691967041556) (lf 8523735143) (lf 8523735143))) (node (node (lf 139273) (lf 123151745187847) (lf 139273) (lf 139273)) (node (lf 385065) (lf 9150422824656682041388) (lf 385065) (lf 385065)) (node (lf 5436416017) (lf 1103496271471706186) (lf 5436416017) (lf 5436416017)) (node (lf 69826438225983) (lf 7453376400973216923670) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101715094462613) (lf 1117002667811340360) (lf 101715094462613) (lf 101715094462613)) (node (lf 11584834533905444192282) (lf 1117012562409111604) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101141145) (lf 1044923083607244808) (lf 15101141145) (lf 15101141145)) (node (lf 3408153) (lf 7674755351953225105444) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1138823) (lf 3342673) (lf 1138823) (lf 1138823)) (node (lf 10805780625) (lf 8412553050711841521688) (lf 10805780625) (lf 10805780625)) (node (lf 15235342531) (lf 9371846814931498893376) (lf 15235342531) (lf 15235342531)) (node (lf 1099005867796758692) (lf 882806691430170636) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 614411) (lf 3489988619) (lf 614411) (lf 614411)) (node (lf 2751766537) (lf 954873077803057192) (lf 2751766537) (lf 2751766537)) (node (lf 128107132035209) (lf 1103469878763061256) (lf 128107132035209) (lf 128107132035209)) (node (lf 679987) (lf 7674755343157132083220) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 954863185621057590) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 8265096202707324796972) (lf 12550824083) (lf 12550824083)) (node (lf 14295916691) (lf 7305541231908302716936) (lf 14295916691) (lf 14295916691)) (node (lf 17249067257) (lf 999900282681540634) (lf 17249067257) (lf 17249067257))) (node (node (lf 12416393353) (lf 1035947770123173978) (lf 12416393353) (lf 12416393353)) (node (lf 12953559213) (lf 8412553067204515938358) (lf 12953559213) (lf 12953559213)) (node (lf 794709) (lf 7305676339897124077576) (lf 794709) (lf 794709)) (node (lf 3162407) (lf 8191237165519779430438) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3424615) (lf 1409392645) (lf 1409392645)) (node (lf 12013838499) (lf 8486511163792654336024) (lf 12013838499) (lf 12013838499)) (node (lf 15369576645) (lf 8043735289215570313288) (lf 15369576645) (lf 15369576645)) (node (lf 131407143526599) (lf 828744804740546580) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11610988677) (lf 136348502523944) (lf 11610988677) (lf 11610988677)) (node (lf 3020251149) (lf 1026943867054456872) (lf 3020251149) (lf 3020251149)) (node (lf 14027415693) (lf 134705744871444) (lf 14027415693) (lf 14027415693)) (node (lf 2023543) (lf 7231844335302459260950) (lf 2023543) (lf 2023543))) (node (node (lf 10182981044251920580612) (lf 954865384912748602) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107957927) (lf 864791188308672564) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827027) (lf 8191020976244990836744) (lf 1827027) (lf 1827027)) (node (lf 3318163) (lf 999900283084193824) (lf 3318163) (lf 3318163))) (node (node (lf 10805797005) (lf 1035953265466703883) (lf 10805797005) (lf 10805797005)) (node (lf 106115691405471) (lf 8412670160794827784246) (lf 106115691405471) (lf 106115691405471)) (node (lf 14967070927) (lf 1044939576281907208) (lf 14967070927) (lf 14967070927)) (node (lf 3211569) (lf 891820490707484740) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88255274378863047984037892) (lf 1116987273641295912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736546106338197510) (lf 9371972920119112007752) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1117020816129425608) (lf 8191075026037589147668) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1302667) (lf 1026915279751708683) (lf 1302667) (lf 1302667)) (node (lf 909359) (lf 1116987273641361452) (lf 909359) (lf 909359)) (node (lf 6375989319) (lf 1103496269055787046) (lf 6375989319) (lf 6375989319)) (node (lf 2039929) (lf 7305676347593705472022) (lf 2039929) (lf 2039929))) (node (node (lf 100615582834835) (lf 1026926274868150283) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 954873077803057204) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568218308758) (lf 828747002958528520) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3244301) (lf 1044946174962384928) (lf 3244301) (lf 3244301))) (node (node (lf 2214846487) (lf 981868287690604568) (lf 2214846487) (lf 2214846487)) (node (lf 9371810785588751548574) (lf 9372062982216054931510) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 123710025113761) (lf 5903624713299868942348) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522875) (lf 7305793463174249873470) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155659) (lf 3408201) (lf 155659) (lf 155659)) (node (lf 1318945) (lf 1026904284635496472) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 9371927876426256826426) (lf 1597507) (lf 1597507)) (node (lf 195719848542276) (lf 8781325796003048243212) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 110511187370117) (lf 864774695634010123) (lf 110511187370117) (lf 110511187370117)) (node (lf 100617059360931) (lf 954865381221548072) (lf 100617059360931) (lf 100617059360931)) (node (lf 114912455614601) (lf 9372063002007264231514) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911055) (lf 127555698065428) (lf 16040911055) (lf 16040911055))) (node (node (lf 663569) (lf 125351036878855) (lf 663569) (lf 663569)) (node (lf 532525) (lf 8043645201829859950636) (lf 532525) (lf 532525)) (node (lf 15101206735) (lf 1103512764549021776) (lf 15101206735) (lf 15101206735)) (node (lf 1720444884026638398) (lf 8781541974282720559126) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10805780631) (lf 981901276328181844) (lf 10805780631) (lf 10805780631)) (node (lf 105015911276715) (lf 1117015860944044084) (lf 105015911276715) (lf 105015911276715)) (node (lf 1794139) (lf 7453223270889304653832) (lf 1794139) (lf 1794139)) (node (lf 3195163) (lf 855785095410728998) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 15100813457) (lf 8412580072309605793816) (lf 15100813457) (lf 15100813457)) (node (lf 46734143692867) (lf 9150539929242110165056) (lf 46734143692867) (lf 46734143692867)) (node (lf 65427854647335) (lf 127555697999884) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1663115) (lf 102263909990440) (lf 1663115) (lf 1663115)) (node (lf 10994520702000933650442) (lf 1117002666804314152) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12175256455500754599946) (lf 1103489669972656136) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007251) (lf 1044949472692011028) (lf 2007251) (lf 2007251))) (node (node (lf 10403094675) (lf 981884783653765174) (lf 10403094675) (lf 10403094675)) (node (lf 169328347856916) (lf 9371900847131911159852) (lf 169328347856916) (lf 169328347856916)) (node (lf 14698569923) (lf 1044912088490803208) (lf 14698569923) (lf 14698569923)) (node (lf 17249018049) (lf 7674584212968361459744) (lf 17249018049) (lf 17249018049))) (node (node (lf 10404224882845061103626) (lf 1117012562409111563) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356244535) (lf 8043645207327418089526) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701855) (lf 855785093397463048) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309863) (lf 1044943976341749798) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3441009) (lf 4630683653) (lf 4630683653)) (node (lf 15235080355) (lf 9150620972045170425880) (lf 15235080355) (lf 15235080355)) (node (lf 15369674949) (lf 9371900862525073948744) (lf 15369674949) (lf 15369674949)) (node (lf 135805726941351) (lf 8191029990041315360788) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647185) (lf 94561490010123) (lf 647185) (lf 647185)) (node (lf 95119232770189) (lf 1117018059967332392) (lf 95119232770189) (lf 95119232770189)) (node (lf 114362766885004) (lf 134705744969760) (lf 114362766885004) (lf 114362766885004)) (node (lf 8523800679) (lf 1044923084546768918) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268876933) (lf 1008908580172857402) (lf 10268876933) (lf 10268876933)) (node (lf 101717107859607) (lf 1116992771199516724) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023647) (lf 5903633718300100444168) (lf 2023647) (lf 2023647)) (node (lf 3482023) (lf 7305766425083811184672) (lf 3482023) (lf 3482023))) (node (node (lf 12684845197) (lf 1117019160485757030) (lf 12684845197) (lf 12684845197)) (node (lf 140200686117047) (lf 8265123229802647207990) (lf 140200686117047) (lf 140200686117047)) (node (lf 17114587343) (lf 8781532959386884407304) (lf 17114587343) (lf 17114587343)) (node (lf 3391797) (lf 1071964475802632260) (lf 3391797) (lf 3391797)))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (node (lf 125355869642914) (lf 105557411659816) (lf 125355869642914) (lf 125355869642914)) (node (lf 15503794375) (lf 9150566961834990714964) (lf 15503794375) (lf 15503794375)) (node (lf 136355080093896) (lf 7305649324896429572116) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1433735) (lf 100059182432267) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 7822239236948668891180) (lf 4228243495) (lf 4228243495)) (node (lf 14027448519) (lf 134703463465030) (lf 14027448519) (lf 14027448519)) (node (lf 3080313) (lf 999900282413105174) (lf 3080313) (lf 3080313))) (node (node (lf 100615985488019) (lf 1116998268757737483) (lf 100615985488019) (lf 100615985488019)) (node (lf 105565532897432) (lf 1035937872303685684) (lf 105565532897432) (lf 105565532897432)) (node (lf 1745049) (lf 7674539163777948139528) (lf 1745049) (lf 1745049)) (node (lf 3244303) (lf 828753601907441700) (lf 3244303) (lf 3244303))) (node (node (lf 4228112411) (lf 1143997876691861528) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 8412580091001303466042) (lf 1581121) (lf 1581121)) (node (lf 141302345375905) (lf 828743704692031500) (lf 141302345375905) (lf 141302345375905)) (node (lf 3309887) (lf 1044943978355015748) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548883) (lf 3195211) (lf 548883) (lf 548883)) (node (lf 10625756950164884619280) (lf 7084369463003828371480) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5570617411) (lf 9150611983537613340730) (lf 5570617411) (lf 5570617411)) (node (lf 195719848296484) (lf 7674566187574735667212) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 900799099506311300) (lf 1008889888475185176) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 819750800901554310) (lf 1116994970222805032) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027399365) (lf 9150621011627589025888) (lf 14027399365) (lf 14027399365)) (node (lf 140203773452495) (lf 7674728321559367811092) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10805715081) (lf 136348502523956) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 9371810775139363586092) (lf 1466419) (lf 1466419)) (node (lf 1008921229322158224) (lf 5534653800828964536328) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 140204310388959) (lf 8781587010278994346006) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 88520954912905) (lf 1035944471588290644) (lf 88520954912905) (lf 88520954912905)) (node (lf 855787295844221098) (lf 1144039658134208564) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610245066907) (lf 7010510420318724866056) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178785) (lf 936849888703545382) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 8265042148516679974936) (lf 1335331) (lf 1335331)) (node (lf 11953940565910645915652) (lf 9371927879724791709760) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 128108608643271) (lf 8781532961585907662860) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 9887652990688889487364) (lf 109955994943499) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550774955) (lf 1026937269984591912) (lf 12550774955) (lf 12550774955)) (node (lf 14698537163) (lf 1103503963624030216) (lf 14698537163) (lf 14698537163)) (node (lf 2023603) (lf 7231817313704694988822) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 1116992772206690358) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680295) (lf 9371927868729675431980) (lf 34638307680295) (lf 34638307680295)) (node (lf 46734814781461) (lf 6051198663690790535176) (lf 46734814781461) (lf 46734814781461)) (node (lf 3187075) (lf 7305658338692754096160) (lf 3187075) (lf 3187075))) (node (node (lf 12550660251) (lf 1026943867054456843) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705583) (lf 9371810780636921724982) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913288357382577569822) (lf 936849886690279432) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244331) (lf 882806693443436586) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 837764092583575592) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 9150566955237920948296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266394278) (lf 7674539170375017906196) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 647199) (lf 864785690750451723) (lf 647199) (lf 647199)) (node (lf 95119165653132) (lf 837764092583641132) (lf 95119165653132) (lf 95119165653132)) (node (lf 1695823) (lf 1103490771363348516) (lf 1695823) (lf 1695823)) (node (lf 2040055) (lf 1044925283570057238) (lf 2040055) (lf 2040055))) (node (node (lf 1237015) (lf 1035930175722176523) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 1008908577555300404) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023575) (lf 828744803935240200) (lf 2023575) (lf 2023575)) (node (lf 3178761) (lf 7674728328156437577760) (lf 3178761) (lf 3178761))) (node (node (lf 12684796045) (lf 1144050653854679160) (lf 12684796045) (lf 12684796045)) (node (lf 105015911309471) (lf 9371927874227233570870) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510338129) (lf 8781541966586139164680) (lf 6510338129) (lf 6510338129)) (node (lf 3522869) (lf 1071965575314260038) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1368199) (lf 83571943604235) (lf 1368199) (lf 1368199)) (node (lf 125355869642884) (lf 123151745187880) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535120453701) (lf 9371954912317672259668) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040681643) (lf 828753600833699860) (lf 16040681643) (lf 16040681643))) (node (node (lf 1695919) (lf 105557411659787) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 9150404810258172526636) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 134705745215550) (lf 14966972619) (lf 14966972619)) (node (lf 17249018041) (lf 7674701301061115166742) (lf 17249018041) (lf 17249018041))) (node (node (lf 1253401) (lf 981894678989979720) (lf 1253401) (lf 1253401)) (node (lf 1116998273120780440) (lf 1008922871206674484) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 2040009) (lf 6272613635771236352008) (lf 2040009) (lf 2040009)) (node (lf 3195157) (lf 828755800930730020) (lf 3195157) (lf 3195157))) (node (node (lf 6375858207) (lf 7084324427007554584600) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421857) (lf 8265042167208377647162) (lf 106115691421857) (lf 106115691421857)) (node (lf 6778806339) (lf 7453151215494289850380) (lf 6778806339) (lf 6778806339)) (node (lf 3522881) (lf 1044957172628963398) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 1138821) (lf 1138821)) (node (lf 10805829785) (lf 7084387477402337886232) (lf 10805829785) (lf 10805829785)) (node (lf 14161584323) (lf 8043681241621995257920) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 828753600296828940) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1138699) (lf 1116976279800709144) (lf 1138699) (lf 1138699)) (node (lf 8486322024707295297670) (lf 1008911876090232872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490495625) (lf 9372063008604333998182) (lf 13490495625) (lf 13490495625)) (node (lf 24696963152) (lf 7674737328758622568468) (lf 24696963152) (lf 24696963152))) (node (node (lf 1204243) (lf 139646432870411) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 8412616112101741101100) (lf 12550856883) (lf 12550856883)) (node (lf 6107586627) (lf 6124949611188743929864) (lf 6107586627) (lf 6107586627)) (node (lf 1153061708850118878) (lf 7453250302382673575962) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 12416393365) (lf 1117009265149542484) (lf 12416393365) (lf 12416393365)) (node (lf 855786745484361882) (lf 7379535399074901999670) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122060489179290) (lf 7674593206973476683784) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326241) (lf 7305766428382346068006) (lf 3326241) (lf 3326241)))) (node (node (node (lf 872488965) (lf 3424613) (lf 872488965) (lf 872488965)) (node (lf 3422871587) (lf 9150539907251877609496) (lf 3422871587) (lf 3422871587)) (node (lf 14295802051) (lf 9150611986836148224064) (lf 14295802051) (lf 14295802051)) (node (lf 131407277777063) (lf 8781587004781436207116) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1187981) (lf 123154362794024) (lf 1187981) (lf 1187981)) (node (lf 12550758563) (lf 1008926169741606952) (lf 12550758563) (lf 12550758563)) (node (lf 1794251) (lf 1103496267310956556) (lf 1794251) (lf 1794251)) (node (lf 1108019663920054450) (lf 6051252714582900473878) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7748434236364146507923) (lf 900822189115768890) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 9371954890327439704108) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916693) (lf 7231790284410349322248) (lf 14295916693) (lf 14295916693)) (node (lf 3252619) (lf 855785095008075808) (lf 3252619) (lf 3252619))) (node (node (lf 14698373275) (lf 1117015861950873696) (lf 14698373275) (lf 14698373275)) (node (lf 96114251527134608856891438) (lf 9150485880549023481910) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 123710025195679) (lf 7231979435594699227144) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440941) (lf 891817192172601406) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 55528894308389) (lf 981879282806915112) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027628456416746422278) (lf 9150593976835685220424) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 9076870067985174806694) (lf 828750302298767380) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187975) (lf 954857684640038923) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 981879282806980652) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 134702523793446) (lf 7449747535) (lf 7449747535)) (node (lf 17114783927) (lf 7305658333195195957270) (lf 17114783927) (lf 17114783927))) (node (node (lf 10256524826167014998022) (lf 900825487650652224) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 7010591510958326464662) (lf 954868679756480564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577716423) (lf 7674521149379438624776) (lf 16577716423) (lf 16577716423)) (node (lf 3293449) (lf 7674737335355692335136) (lf 3293449) (lf 3293449))) (node (node (lf 103364428988556) (lf 837753097467265048) (lf 103364428988556) (lf 103364428988556)) (node (lf 140200551833775) (lf 9150611981338590085174) (lf 140200551833775) (lf 140200551833775)) (node (lf 1585320401457250336) (lf 8781587002582412951560) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3359035) (lf 999913478834339920) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133852274697) (lf 123154362793995) (lf 40133852274697) (lf 40133852274697)) (node (lf 56628540153895) (lf 864791188308672552) (lf 56628540153895) (lf 56628540153895)) (node (lf 1477224663142154308) (lf 9372062998708729348180) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 15973564586) (lf 8191102047635353419796) (lf 15973564586) (lf 15973564586))) (node (node (lf 2214731789) (lf 116557292929076) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 8043618180232095678508) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 1103512763743715396) (lf 16040845519) (lf 16040845519)) (node (lf 2105533) (lf 7674728322658879438870) (lf 2105533) (lf 2105533))) (node (node (lf 18143619751945) (lf 1026930675263766600) (lf 18143619751945) (lf 18143619751945)) (node (lf 1414164371814629418) (lf 1144030862041055284) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16711950549) (lf 7305631303900850290696) (lf 16711950549) (lf 16711950549)) (node (lf 3227927) (lf 936849888569327652) (lf 3227927) (lf 3227927))) (node (node (lf 14966595743) (lf 8412490000317058220056) (lf 14966595743) (lf 14966595743)) (node (lf 106115557171361) (lf 8043735281518988918842) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369789635) (lf 8781316788803793485836) (lf 15369789635) (lf 15369789635)) (lf 3227973))))) (node (node (node (node (node (lf 286725) (lf 3260743) (lf 286725) (lf 286725)) (node (lf 14966579351) (lf 954846689523826712) (lf 14966579351) (lf 14966579351)) (node (lf 1153027620231151776) (lf 8265123232001670463546) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1859779) (lf 7453160222693544607756) (lf 1859779) (lf 1859779))) (node (node (lf 79791760605864921497911300) (lf 83572212269080) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811120682653817520134) (lf 1026920777309929512) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 110514274869385) (lf 9150612001129799385178) (lf 110514274869385) (lf 110514274869385)) (node (lf 8523735119) (lf 891813891221798932) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435957257) (lf 123154362794036) (lf 5435957257) (lf 5435957257)) (node (lf 532527) (lf 9371783753541599313964) (lf 532527) (lf 532527)) (node (lf 6510223377) (lf 134705745313866) (lf 6510223377) (lf 6510223377)) (node (lf 1720444884563640414) (lf 7674737329858134196246) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10268893333) (lf 1117002668079775816) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559979) (lf 1144034160575987764) (lf 105016045559979) (lf 105016045559979)) (node (lf 16711950489) (lf 6272631650169745866760) (lf 16711950489) (lf 16711950489)) (node (lf 3424537) (lf 8191291207615796346916) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1204359) (lf 3391829) (lf 1204359) (lf 1204359)) (node (lf 12953329817) (lf 9150422813661565763608) (lf 12953329817) (lf 12953329817)) (node (lf 15235375299) (lf 8043735284817523802176) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 891813890684928012) (lf 1892455) (lf 1892455))) (node (node (lf 1155211) (lf 100064618266664) (lf 1155211) (lf 1155211)) (node (lf 1400875) (lf 981894675969933352) (lf 1400875) (lf 1400875)) (node (lf 15638012041) (lf 1103472077786349576) (lf 15638012041) (lf 15638012041)) (node (lf 1666396739890462770) (lf 8191264177221939052564) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3422740499) (lf 954863182198259723) (lf 3422740499) (lf 3422740499)) (node (lf 837769598262853778) (lf 8412670155297269645356) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1794259) (lf 7453115184498247565320) (lf 1794259) (lf 1794259)) (node (lf 17249067233) (lf 7305793443383040573466) (lf 17249067233) (lf 17249067233))) (node (node (lf 6789122479188201341064) (lf 1035947767908483083) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1581245) (lf 9150422830154240180278) (lf 1581245) (lf 1581245)) (node (lf 1826911) (lf 7453250292487068925960) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 7453376409769309945894) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3457383) (lf 2483134469) (lf 2483134469)) (node (lf 15235063971) (lf 9150593950447406153752) (lf 15235063971) (lf 15235063971)) (node (lf 13490495621) (lf 8265096218100487585864) (lf 13490495621) (lf 13490495621)) (node (lf 131407143526567) (lf 7231799298206673846292) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1417357) (lf 136347495235595) (lf 1417357) (lf 1417357)) (node (lf 3020201997) (lf 1035951066443415592) (lf 3020201997) (lf 3020201997)) (node (lf 13624713357) (lf 1103489670912180246) (lf 13624713357) (lf 13624713357)) (node (lf 8523817079) (lf 7305631311597431685142) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268876947) (lf 981886982408585274) (lf 10268876947) (lf 10268876947)) (node (lf 101717107957911) (lf 900819985864507444) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728711) (lf 1044916486537379848) (lf 1728711) (lf 1728711)) (node (lf 3326211) (lf 127555698163744) (lf 3326211) (lf 3326211))) (node (node (lf 12684894363) (lf 1117018059967332363) (lf 12684894363) (lf 12684894363)) (node (lf 140200686117051) (lf 8486457137089800208438) (lf 140200686117051) (lf 140200686117051)) (node (lf 17114587355) (lf 7453367386077380771848) (lf 17114587355) (lf 17114587355)) (node (lf 3244337) (lf 936856486981271620) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 125905692565667) (lf 1144008871808172072) (lf 125905692565667) (lf 125905692565667)) (node (lf 113812943986883) (lf 9150620998433449492552) (lf 113812943986883) (lf 113812943986883)) (node (lf 136355080093924) (lf 1044923084412551188) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1433739) (lf 1035922479140667403) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 1144008871808237612) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 134705745018918) (lf 7449731143) (lf 7449731143)) (node (lf 25233924214) (lf 882806692101259286) (lf 25233924214) (lf 25233924214))) (node (node (lf 10268893331) (lf 1035933476472012864) (lf 10268893331) (lf 10268893331)) (node (lf 9076653868811560468630) (lf 981894675969933364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843413) (lf 7231817306008113594376) (lf 1843413) (lf 1843413)) (node (lf 3326221) (lf 1044949473497317408) (lf 3326221) (lf 3326221))) (node (node (lf 4228128799) (lf 1008889885857480728) (lf 4228128799) (lf 4228128799)) (node (lf 9371810785588751483038) (lf 7379562422871689527354) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 17248821457) (lf 6051198665889813790732) (lf 17248821457) (lf 17248821457)) (node (lf 3162431) (lf 1044943977952362558) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 286731) (lf 3457353) (lf 286731) (lf 286731)) (node (lf 53328528744465) (lf 1035911484024455192) (lf 53328528744465) (lf 53328528744465)) (node (lf 4765294659) (lf 8412724206189379584058) (lf 4765294659) (lf 4765294659)) (node (lf 195719848542244) (lf 6272586616372495335436) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 110511187435657) (lf 900803497418096664) (lf 110511187435657) (lf 110511187435657)) (node (lf 127005338427555) (lf 981886979388424232) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012103) (lf 8486529217773582450784) (lf 15638012103) (lf 15638012103)) (node (lf 16040911023) (lf 7305766418486741418004) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940489) (lf 125351036878859) (lf 9731940489) (lf 9731940489)) (node (lf 532521) (lf 8265006130714777223212) (lf 532521) (lf 532521)) (node (lf 15101206729) (lf 134705745477726) (lf 15101206729) (lf 15101206729)) (node (lf 141304358887647) (lf 7674755344256643710998) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 101715094462601) (lf 1008922873824018516) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015911276699) (lf 1144037459110920244) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376087579) (lf 7674584199774221926408) (lf 6376087579) (lf 6376087579)) (node (lf 3244315) (lf 882806693175001126) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335435) (lf 3342687) (lf 1335435) (lf 1335435)) (node (lf 15101075617) (lf 9150449835259330035736) (lf 15101075617) (lf 15101075617)) (node (lf 55531042054213) (lf 8265123235300205346880) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400242012121219142) (lf 7453340366678639755276) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1155085) (lf 105562176487464) (lf 1155085) (lf 1155085)) (node (lf 102816082665643) (lf 1144024264971190312) (lf 102816082665643) (lf 102816082665643)) (node (lf 1486230763019452426) (lf 1103490769484300296) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2007219) (lf 8781587009179482718228) (lf 2007219) (lf 2007219))) (node (node (lf 12013707411) (lf 1008906381149601846) (lf 12013707411) (lf 12013707411)) (node (lf 1387137825643986964) (lf 8265123224305089069100) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698569875) (lf 5534689829625983565832) (lf 14698569875) (lf 14698569875)) (node (lf 17248821441) (lf 1044925284241145888) (lf 17248821441) (lf 17248821441))) (node (node (lf 10404368998033136959498) (lf 1117012563684425818) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823350956091) (lf 8265006136212335362102) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451359) (lf 882806691161735176) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326247) (lf 7674755353052736733222) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630814725) (lf 3457393) (lf 4630814725) (lf 4630814725)) (node (lf 12013887651) (lf 9372062965723380514840) (lf 12013887651) (lf 12013887651)) (node (lf 14295801989) (lf 8265123239698251857992) (lf 14295801989) (lf 14295801989)) (node (lf 131407143297191) (lf 1044917586854330388) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 253963) (lf 819749693805658123) (lf 253963) (lf 253963)) (node (lf 103915460059277) (lf 1144039658134208552) (lf 103915460059277) (lf 103915460059277)) (node (lf 13960298636) (lf 1103473179177041956) (lf 13960298636) (lf 13960298636)) (node (lf 8523800631) (lf 7305649325995941199894) (lf 8523800631) (lf 8523800631))) (node (node (lf 14295441557) (lf 1008908580441292858) (lf 14295441557) (lf 14295441557)) (node (lf 135802102669479) (lf 1144014369366392884) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826967) (lf 6051207670890045292552) (lf 1826967) (lf 1826967)) (node (lf 3514795) (lf 7674701306558673305632) (lf 3514795) (lf 3514795))) (node (node (lf 10805747853) (lf 1117019159478976523) (lf 10805747853) (lf 10805747853)) (node (lf 140200686117039) (lf 8412697182392592056374) (lf 140200686117039) (lf 140200686117039)) (node (lf 17114587295) (lf 7674737322161552801800) (lf 17114587295) (lf 17114587295)) (node (lf 3424565) (lf 936857586492899398) (lf 3424565) (lf 3424565)))) (node (node (node (lf 581639) (lf 3408255) (lf 581639) (lf 581639)) (node (lf 1026915284114751620) (lf 109955995041832) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503777987) (lf 9371927890719907987540) (lf 15503777987) (lf 15503777987)) (node (lf 136355080077512) (lf 7674584206371291693076) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1695879) (lf 102263641554996) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 8043600165833586163756) (lf 7449468967) (lf 7449468967)) (node (lf 14966989007) (lf 134704134553680) (lf 14966989007) (lf 14966989007)) (node (lf 16712130793) (lf 127555698081814) (lf 16712130793) (lf 16712130793))) (node (node (lf 12282159251) (lf 1144019867529101376) (lf 12282159251) (lf 12282159251)) (node (lf 136352328261814) (lf 1117002666804314164) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843401) (lf 8191047997842755108872) (lf 1843401) (lf 1843401)) (node (lf 3260687) (lf 7305658340891777351716) (lf 3260687) (lf 3260687))) (node (node (lf 6375596059) (lf 774702702281457688) (lf 6375596059) (lf 6375596059)) (node (lf 4362592289) (lf 9150449853951027707962) (lf 4362592289) (lf 4362592289)) (node (lf 1153045214564843680) (lf 7010429357724455305228) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3350935) (lf 8191291225207982391364) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548899) (lf 3244363) (lf 548899) (lf 548899)) (node (lf 10625756967207516225552) (lf 7379517368183718068248) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 6644359235) (lf 9371972912422530613306) (lf 6644359235) (lf 6644359235)) (node (lf 128108474425541) (lf 8781370831999322030092) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 900803497552822404) (lf 1026904286984699928) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1035923583015338118) (lf 900825483422728232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035269) (lf 9372063005305799114848) (lf 128107132035269) (lf 128107132035269)) (node (lf 140203773452463) (lf 8191237155624174780436) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14026940553) (lf 136347495333899) (lf 14026940553) (lf 14026940553)) (node (lf 3691421747) (lf 7822320301741961707564) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 5682227753418909384712) (lf 1728595) (lf 1728595)) (node (lf 140204310388927) (lf 1044957169407737878) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10805780629) (lf 1035944469373550603) (lf 10805780629) (lf 10805780629)) (node (lf 855787295844221082) (lf 1117019159478976564) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245001371) (lf 7231871349203642138632) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211553) (lf 999900283486847014) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (node (lf 2617548835) (lf 8412616101106624823320) (lf 2617548835) (lf 2617548835)) (node (lf 11953940565910847266820) (lf 8412724209487914467392) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 128108608643239) (lf 7674737324360576057356) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1206988890464952330) (lf 109960491499560) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 102816082649251) (lf 1035944469373550632) (lf 102816082649251) (lf 102816082649251)) (node (lf 1695947) (lf 134705744773128) (lf 1695947) (lf 1695947)) (node (lf 1859795) (lf 7305604289999667413014) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 1116992772475125814) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 8412724198492798189612) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704818709) (lf 6124985639985762959368) (lf 5704818709) (lf 5704818709)) (node (lf 3195139) (lf 7674593220167616217120) (lf 3195139) (lf 3195139))) (node (node (lf 14698143899) (lf 1026943869671735392) (lf 14698143899) (lf 14698143899)) (node (lf 69823216705567) (lf 7822320307239519846454) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101321435) (lf 999900281473581064) (lf 15101321435) (lf 15101321435)) (node (lf 3260715) (lf 891813892698193962) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (node (lf 55528894275619) (lf 864785690750451752) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630279) (lf 9371927884122838220872) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 8191048004439824875540) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 647215) (lf 900814492534374444) (lf 647215) (lf 647215)) (node (lf 103365704237196) (lf 864785690750517292) (lf 103365704237196) (lf 103365704237196)) (node (lf 5436465227) (lf 1103496268921569316) (lf 5436465227) (lf 5436465227)) (node (lf 16712130743) (lf 828753600967917590) (lf 16712130743) (lf 16712130743))) (node (node (lf 30238247673875) (lf 1116994971229945914) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015642742935) (lf 1026922976333217844) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967005383) (lf 7231799291609604079624) (lf 14967005383) (lf 14967005383)) (node (lf 3211529) (lf 8191237162221244547104) (lf 3211529) (lf 3211529))) (node (node (lf 87971266199692) (lf 1144050653250650123) (lf 87971266199692) (lf 87971266199692)) (node (lf 140200551866551) (lf 8412724203990356328502) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510338081) (lf 7674755336560062316552) (lf 6510338081) (lf 6510338081)) (node (lf 3359031) (lf 936859785516154954) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1630343) (lf 9060024331) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 125351036878888) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 9150611997831264501844) (lf 40136939708425) (lf 40136939708425)) (node (lf 15235375275) (lf 7010510426915794632724) (lf 15235375275) (lf 15235375275))) (node (node (lf 7600842271574581133446) (lf 105562444922932) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 9371765739143089799212) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 1103490773510832196) (lf 16040714443) (lf 16040714443)) (node (lf 16712016057) (lf 8191210135125922136086) (lf 16712016057) (lf 16712016057))) (node (node (lf 18143619768341) (lf 981894675969933323) (lf 18143619768341) (lf 18143619768341)) (node (lf 136352328261784) (lf 1026937269984591924) (lf 136352328261784) (lf 136352328261784)) (node (lf 1646745) (lf 828750301493461000) (lf 1646745) (lf 1646745)) (node (lf 3227925) (lf 7453250307880231714852) (lf 3227925) (lf 3227925))) (node (node (lf 10805829787) (lf 7379472332187444281368) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389089) (lf 8412616119798322495546) (lf 106115691389089) (lf 106115691389089)) (node (lf 6778806307) (lf 7674512144379207122956) (lf 6778806307) (lf 6778806307)) (node (lf 3547567) (lf 1044957173300052048) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (node (lf 12953329823) (lf 7379535382582227583000) (lf 12953329823) (lf 12953329823)) (node (lf 15235326147) (lf 8412616123096857378880) (lf 15235326147) (lf 15235326147)) (node (lf 1099005867797004484) (lf 7305658327697637818380) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 106507) (lf 1143997877296545816) (lf 106507) (lf 106507)) (node (lf 2751782949) (lf 1026926274868150312) (lf 2751782949) (lf 2751782949)) (node (lf 128106595131529) (lf 1103458883646619656) (lf 128106595131529) (lf 128106595131529)) (node (lf 974947) (lf 8191246162823429537812) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 864791193073483830) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 9150485875051465343020) (lf 12282388643) (lf 12282388643)) (node (lf 1745107) (lf 6272523563778688778248) (lf 1745107) (lf 1745107)) (node (lf 1153061708850118846) (lf 882806692369694746) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 101715631349897) (lf 1144030862645379156) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953559227) (lf 7822257256844736544822) (lf 12953559227) (lf 12953559227)) (node (lf 120410617757850) (lf 1044926382142177288) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195173) (lf 1044939578295173158) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409359877) (lf 3457381) (lf 1409359877) (lf 1409359877)) (node (lf 6644097059) (lf 8486484142194890063896) (lf 6644097059) (lf 6644097059)) (node (lf 15369543875) (lf 9371972915721065496640) (lf 15369543875) (lf 15369543875)) (node (lf 135805324288199) (lf 5903633724897170210836) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11611021453) (lf 123154631229480) (lf 11611021453) (lf 11611021453)) (node (lf 6862972516324592599178) (lf 1026940568519524392) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698537163) (lf 134705744805900) (lf 14698537163) (lf 14698537163)) (node (lf 2040053) (lf 6125039690877872898070) (lf 2040053) (lf 2040053))) (node (node (lf 1220629) (lf 900822184887795723) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578662) (lf 9150611975841031946284) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 117112149942421) (lf 7305577260705321746440) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260675) (lf 882806692772347936) (lf 3260675) (lf 3260675))) (node (node (lf 120409073901723) (lf 1117015860944044043) (lf 120409073901723) (lf 120409073901723)) (node (lf 96114251527134608588390430) (lf 9371846809433940754486) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 17114603743) (lf 7305766411889671651336) (lf 17114603743) (lf 17114603743)) (node (lf 3457325) (lf 936853188446388286) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074183301) (lf 3473785) (lf 11074183301) (lf 11074183301)) (node (lf 55528088969221) (lf 1008900880973791272) (lf 55528088969221) (lf 55528088969221)) (node (lf 98531217785703672605851654) (lf 9371954905720602493000) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608659657) (lf 7231844334202947633172) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1302673) (lf 981879282806915083) (lf 1302673) (lf 1302673)) (node (lf 385067) (lf 1008900880973856812) (lf 385067) (lf 385067)) (node (lf 5302214727) (lf 1103489671985922086) (lf 5302214727) (lf 5302214727)) (node (lf 2023655) (lf 7453232285785140805654) (lf 2023655) (lf 2023655))) (node (node (lf 10256632912558071889926) (lf 954868679756480523) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076653869361651925158) (lf 981890277923356724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14966907031) (lf 8191029983444245594120) (lf 14966907031) (lf 14966907031)) (node (lf 3326217) (lf 1044943975939096608) (lf 3326217) (lf 3326217))) (node (node (lf 103364831641740) (lf 864774695634141208) (lf 103364831641740) (lf 103364831641740)) (node (lf 140200551833759) (lf 9371972910223507357750) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101321425) (lf 1044957168468213768) (lf 15101321425) (lf 15101321425)) (node (lf 3391803) (lf 127557308973136) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40134926016521) (lf 126452897726475) (lf 40134926016521) (lf 40134926016521)) (node (lf 56628540137507) (lf 900819985864507432) (lf 56628540137507) (lf 56628540137507)) (node (lf 1477224663142137864) (lf 8412724223781565628506) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 15168258218) (lf 1044926382947483668) (lf 15168258218) (lf 15168258218))) (node (node (lf 139277) (lf 116553870114827) (lf 139277) (lf 139277)) (node (lf 3154485289) (lf 8264979109117012951084) (lf 3154485289) (lf 3154485289)) (node (lf 1712209) (lf 1103496271203270726) (lf 1712209) (lf 1712209)) (node (lf 2007229) (lf 8191237156723686408214) (lf 2007229) (lf 2007229))) (node (node (lf 1261021641035644936) (lf 1026930675532202056) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1414164371814629402) (lf 1008926169741606964) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101239449) (lf 7453205256490795139080) (lf 15101239449) (lf 15101239449)) (node (lf 3277079) (lf 127555698196516) (lf 3277079) (lf 3277079))) (node (node (lf 10671579287) (lf 9150359763266782461976) (lf 10671579287) (lf 10671579287)) (node (lf 141300197695649) (lf 8265096210403906191418) (lf 141300197695649) (lf 141300197695649)) (node (lf 15369789603) (lf 5903633720499123699724) (lf 15369789603) (lf 15369789603)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p36054 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4292885c1ed00da0ce4885514d8f220ab287fc5d10fdb149c2cf4791a1fe1e42204c82d0fd9100620486fd0801206e3f7881a8123014c048478b90ca1e2a3d6c09f01fe0b1c02380b08e8700643a187aca25b047c0bb815aa1bf0904138501d848209ba3d2d0df05591df602b901c8edf01c402a809481b31dbc06c418389de03da05ac7a5016902460c180908137064404d476d80d20364034876d10aa1df4896815aa297028c39e514990021d528a3c12503d61cf28a2c6c720e5450e20984b2a28313f42b250aba1560362841c2e7210544fe401881590ce20523b4c06901b21da44328755010e001c13a51298c5644a289ec47b0a1144e60f680a1227144ee19c908ca273049419c873ca26f00f405a513389ae01a42099132a26b01a4899c47908bd44c606c876d0eb2021a897c5e90a291dce3b980d88e0b1c142da415d80d205ec0ae512d86660a52895c759104144a63a28462a20705ec88151278ed2036213ac2750509449637b8370a24701a4150804101051f1e3ac87c6a16f05ec08182a305c2423603490b7105a1eb41418013000e423285bc0690eba1e0485b50aba1560a22890c06902f6058288fc705077d4476857878e895b006406c84ad0e6d1ee641687b88ffb21543fe511b84e2446612182d6a22f04ac871480b8fde202a3d2c7a501b1445602d82cd2227090c135476b8ed6036239cc37b01b21ce40d6502581b214248128768a223436c109509f8482427a887c05f21c944363ac8764a21704940ad42a986f60aa2884c0a30551441e17a82d28f9b21a43e6510590de1f7e43487dea20701a408181e50426056c880d0af0f3143fe42487b6a1fb20943f78766a1f7089c0ec50f990b61fca87bc3af21a51d0e4168742a1eb0674202485b90ba216a3b8c77101b143ce839832c904f21a441350f186320cb2823c31906fd1ec63d89047062543be18c832aa1db08041f5486b86360ecc1bf47dd90da21ac83a475386320dfc3a987dca1d704540c48090a1d313c407b50e789fa1742872c24104d5438e0398205069605ca869c31921a5438615590df81b212b43d950dd90ca1ec2824c05520911ea642a87a8a1b71e643acc8550eb1432e03682a321954366199873ca1af01ac0ae50d582f6084a39ec06b0e79434e195906706fd434643687dca19f04642f48232a19b03cc1f55073a0e61ba2865c03f01051f363e6832a8ec7219c3b150bd814601b411d90bd055643263d390c790ce1eca855d0ab0f51431603690bca14f078c06c80b30f4b1da443287608e93014402981dc8e8b202c06c87490ee51cd63d287ad0e6a1d143aa8809214d430e3b680d8a14f429c04350c181b2117c3b6880590aa201285fc7ad105a202285ec23b050942ee2098464a173049485450b7810600140ad502980aa40a285ac0b106261d8c3e2c8670f8942ce05690b189d603da856d0ad01b142a685480d8a15f21543be50ad8efa42ae42a876ca1531dbc81d815a8e7b03643b6873d0efa058a3e4c7450f91429e004845e8ef321943bc509180d64242852c1750121428e0358041020605ec850c083210303648408754a13f0be403a8349052942764248790a11342243d2509b83d6056a84cc8650f49425e03880908f1b219c3c6480190ca200240cc0d90eda1cf4402845c8e83036439cc78d095b219c3b5400b835e1e343c887390e821dac40c80d9001612b284ac79110922062849c79504294246092908f81b21db439e877d02b91dfe3bf88490f5542360ad808321171de4844c8650ea9421e3cb877590ce1dd2842c7450f5909d63d680d90e8a1dc2136c26d004209d20e0c0a90381420e11d8282838304cc0e047c3862603643e1908190ca1da283fc07505f2090414a409780e2025a427c54102a51d363a6884ea00b008c01b826a8933015c24c47db815207021f2c6c720090f8e1f280f107c51d463a887daa0cf419c3ee507d8496093435e505d874e417283dc7d720f31d4c4355077817a134a83ac6c70e15418e83187dca0e72164838c8690f991d4e3a988570dd541be36386eaa0db091c01c506b8486016c13750698b4a2c9a3ebc6cf0e151f3e43687d68e971f3c1f8874b0fe5419e43687caa0cb11bc2144789862e0cb23a7c74f0f11418e4368856a0c321743e7505f817a08b40ed505d845602f40ed505b8d56405282cc2f5057d415e22684caa0ab12f4265505390b6217441950518d9e0ec419f504f848a090c1cd504d84860b2c15f504b8abe155c09e504980e2129c04b504790ca1f0a822c3a107351f9e43287e6a0871ca4820c3a50e0140fe03b86df08e140f6403903b90921dfa81cc4710c6a18fc35e503781d203bc01c4247848a091c35e50358dee40ce0d1858aa06301c408c81a10946024a817c4fd01ed40b608a807103421274049502b832e162a814c071094a02522f2c5e509de1452813c071093e0252812c8651039408e2f68700a0431cbc380501f89da01dc240841908e1126603881170932025280ec071022e1264049501b8d5a40661d48700a02f1ab480ac3a70e01404e12482bea0231ba4307900f90b220ee434883aa01b1ab4380500b8d761acc0ff820106c1402603081dea00f1b1c32e8683200b1ba43848857200721b443550018d961baa7ffc5230a4a00e27fec6a106553fee18d83ad06f93fe612482f30539) (ReplayFast.packedGroup 6 0x1c9c2d089baa47714842cc522b91861c9c4dd80a1014616944cb85210b3606f49155239837a48ce293859a845b43e41f84221845a088407b48c3a46626ec2df887f013a230c4d384bd0b3a48e42cc48c38142027c05185a3118548e6359872104021c7417e8691246f03dc289822d0bdd48d615a867aa467028404f80a30b4a230e4cb86c30e020ea41d1891311ce255418c838311861f8a918c19d03b1230e3df82c904b2230a917c3a312a948b615a8394a4572554914c913244f0c641c1522586360ecc1c250ed85ea0e4487652238db61c8a910c06d1012201484290c3001e0a1290fc0a509c6204a90ec0a7022203da90dc01f04d5486682e83a701ee029c0ed51b1842646c4058521780be09c290ac7631005484e22f9211a292021a907c1fd0232060a429c06b10a640f40b1520d808a01ac07e80b110a2482e3bc8760a4130b8c1f783baa40f1b0413852058c0219e2901c2e307de1dc420483baa40303fc02480b4a3ff010c23b845f23fb4524042514f8266453a2e2c5c523f7149c2cc51f981c618048c4502780ae409a8fbc1f10672056a8fac5270b6e16628f9c101009202c28f8c05523df129c04a51ed8bd61c028f5c4a3013147a625090b4a3cf031c0ed51e58082021a8a8c60922a1478e322864b0d79108e21284230d794786405845c8e73028c17487388f4b028c174837b0f49477e2768470a3bb1ea414151db846e448c8448282a3b3124404951d7890a11c28eac75523a7136c40951d180e6081407b51cf8db61c9c2df8720a39b00f423d91cb810a472688680b2a1271de484951c78bf6187a8e0c3e707d20e8c8e051c58e521c7a8e1c37b03da06b28e0c31d073546fe1e280f6a37b082481747a184720aac3d08264a3771a648dcc6010cfd46de207845ca2af08140399156a36b08548d9c0b323631d8c3cb51a789fa469a8d7c35b06a61af2817c2fd205d46b62fd867ea357180432c51a98eea051286dd0db0429469e38d9188a34b0c641be51a3893a025a8d0c33307c1467e1238270a33b1bdc337519b85a21c028ccd1010425465e1fc8376a32b189c336519387f21c028c8c71b0d31450e8a18754a31f204c3b987551016021c8c6c00908b9440688090d6a317204c849518985fa1a628c3c5df0a294616827826aa3071c4c3805175a2ea0f828c0c02904d545fe1bc81aca2fb091c139517b810e422484151798eb2021a8bbc4fb083211c28bac2fd0e3945ce207845ea2e30fdc1b6516f840a45b60958172a2d707ac09290d6a2d310642428454a2cf1c6c17e83e8a2cb00cc13951638c3a11528b0c5d30b15457e1bc83ed07c1450e3bc815ca27b106422a47b181460b0c11c87b0a2731d9489bd0af21ad107e20f841d0d7944d60f78812a25b020c845909aa24f0bf438883e8a17b1c9c36d85bf0e391ed63bc90d68f431e843da4195822a0654851c053212d011e07f8047058e428a85dc7ab2076058a85bc17b213542d637b866ca1571b8c1b343658dc60d7a1aec35d0d6a0d92853c12502c51db603a876c8017029400547b185be1ec2851c09f216902d604f80b484eb01b413a503980da42aa3a9c6cb0ea521b607e90a690d301dc81c473580de1cd2433c1e521451f1617487c48553028c1544865820e44f242ec0a522851c16274870490ab0bb489c485389c242ea428c1e5225905760f2815c9093079485b484789b244d2422c09f226d210e17390bc907f017c135408780d2021a041c069010502260348088810b01a4042408b80d2022a0d6c0a103590a0e03682828557028c15541af814206ba0d8c0a103611186037846088bf01bc22f40b1813e02c2257c0a5095d1176037845c88cb01bc232446380de118a143c06d050d0a2e036828a850b01b4142428980da0a220b1c06b02c5057e035815e82c301ac0b0415b80d6056a258c0a5096102ce04f80b2816f027c05b42ad81460ab2259c0a5096502460398090907b217442247d990ba1f623c3c85d0f0d20de42e883c8f7721a43dd473b90aa1cea3d0c8550f411dde42a877690272194893473390ca1cca3fbc86510251fd63fb87f48fcb1fdc3f247d58fee1f523e0c7f70f8120d641b8834902320dc408482f90a2211a407c851101d20b6428883e8d4f21b4353482b90da210a3f7c7ef105d20963f788248fff1fbc3ff47a3905a1e8a3fdc84910551e6e424879a8e6f219c39b479f90ce1fea3a3c8670f3d1a9e42986a680331d1c00c473f8e7e006239dc73b00311cde39b80188e671ccc00c5111820601a4888515d86f607b417483baa10701b4841509b824a01ac84d515383c6454a8adc10f00a2425a82cc0ab20b14136055904c8bcb04642f246218d82188214ac07505290a7603a829c853301d414c429780ea0a5a14dc07505350afe05582bea02702ac809447180ee11c20b9c07302e5024e0388092813301c404c461f8d82187a312c6c10c49188e36086228a871b0c2a1409580e2025237cc6bf0df1445e0c29116a053045c814502d80ae40b27fcc0751ff145663938700a2af0bf487447b18f620aaa875c07300a243aa8aac07303f2062c0b95111a222020a8a9c0a1024206b28a8c60700711efe42887bea1970414865514f80e607e40c48172a29b0b8c08483ef06251f1605181ed06f645340d647b38f8a1eca820c72f20814296028810f00e2)) (q (ReplayFast.packedGroup 6 0x3ba46d8935182f63d029a7c29f1b114d3603a80711b260a947b6534b84ea4d2600b8464a68f0a8c440534580e601c47758db502f63d0a9a1c5a511214d0603b80750bf2196299fc07700e236c41508f78a67b01dc03882a31b614cee00d802904e14ce607780dd0a294cde2538098a66b1d6c403847908ba0024042520983ce4822999d08b02c14cc617082748e6b1cd4142532f827204bc0ec532d85de0a128bcc50922f22082995c051021e024a8d1c05723454ca681b8470a64f13ec23853258c021a02991c64325394c8636e871ea63f0b9407f90c28b2b16543ed531da0fa0a5298dc3a30e014c662c981b0a14f07ac853531780d607cc3b844278a52109c35e531585ce0a2a989c1f102c54c4625a85c4a61f043c04a530d88a6017c311530b84224c2611686ec846308c428985eea60f0ea4982c1db03be04b43ed5303844217ba4d3c39f134d4c0603a8297005e03da97fc8591076183297ec39f0e014bee36c871ca5f31b2437352f78a3e4bd637186bca5e7014c04b52bf8dba0f3495f52f18a4e166447385649fab07ec9364e23897a13424c8c5f91321270625b84ce935f0ea44d0c0c705ad267605680ab2371253e7e68dbb08ee3f524a5cd931f1e11dc7c84837906e21324a2c5f908da1962494c72d0df11fb63f68929125a253a494c5a50b422514965894a8fdb24b449487ed133a270496585a1135d267649487ed138216944ce49918cbe187a4c6c2c71c451fb62b587ed131a26442d189a0931b15ac4c6527da4fa1592977c0ad01521672498c2e7102524a64948930a5c702b405591ad014e00c400e92e2926324b449886cb125a0e9c05380a903ba04fc4859073a0e643c2976c7290e0124a6494898d2596029c05483a703ba04fc2d0890325ce40024c6c5a50b421fb44c652eb8d321a02974c6830e114b9e42c907121e14b960a090f2a5c71344267850f08a94b862218514a5bf029c05582d6a5bb183c96dc82d0fa14b4e05380a903b924b61d380a701524b4a494c5a5125a24a296cc3b307c94b5e42c907121dd4b5605680a90b761672969c22f03b54b461d392cf8e5a1afc38052cd814e00b400e80a902a60772496d2cb0b4224b2965c0ad01524b26290859ea58f089c1b952c5803a00bc13552c3814e02ac16c52c1807a020a95fc7290e414af631986bca5771d3434e52b9874a029c00e80ab005e410c90382d8a56f17e435e52b5803a00bc13852b38d964ac61a086eb255f1d4443152ad8a2a133a3f6c0ad01521fb2955c0a7015208a40ed52a9814e02a40ed52a7a37619f2952c2f304920a5a951d08b02b54a8637d929f849e094435e519189fa464294ec241052d4a6e26f841308ca44fc259473380da08dc39951d78832475a94cc4e3082618ac23252978c56118a94ac0a509c2204a949c2ed03ea430a948c0ff02123462947c6cd0e114a360fd80f6a51707f407b528984860afa943c05501251f763ee8856a5074a0c1ba52858e9a217a941c1fb250547f68fe845ca50715c4119528189f61c7293fc119022237da908c4d908f24844231527d8a96109438e864508e149ee1fb833303460db293cc03d016549de2c984b2a4eb017c0a952738c9e0a72938c1eb024a06b2937c10709ae423a936c0ab05ea03da933c11f024a378a92fc1390fb5491639b8756a11f01ac847522f80c648ae30e8270a453018c01c50ad8e4e1c7283dc1150342024a05fc3a5017e0b5a3d9c2df06261ecc8844e3b85be08e416182aa93a703d4071829700420252473c4f311cd273e0f290ad02c12716100839105ea0f824ddc39120b1269e1e0831d0729265e1d9907a9307031c0ef49558be6183a489c2f507d1230e46189cf24be26ec2d2856b132d239e21084709187499c47389c51076244c46189d30d8e1b9404f925f137616944cb851f0a8610ac30686e70be2217c221874d13061994281869d0d0619e426384c31c75239e92288590fbe269c4dd86c111ce255438049698a42150a4aad229245d239e46189d30142028c3978969061a239c915895524d70ebc1c0522b90fe0274050809f014648aa4d3c913134e16944cb525b8d8e17ec25e859924b619e24d3c5a1134e1484934c44d0a8549963718564a4c71b8c1b0525b8d06169c3835255862e0ec41a04913a4aa269c489899724b6145c35b852f0a5a498c4e2926524cf21649225265827e21fc04e87df104e48a429c895508560e8c0de862300be413c01c5263a4b6145c48989970b4a26ec92a89a7027e491442c88270a7210ac21789830a1e415292dd255134e230c4e986c724b62164373525b8fbe48a492d5261889a188a92fd255134e497625e91f49227244c92a89a70a4204fc922885920e243c492dc95524b306f492bc4bd0b3d49562d085a31376159c4cb52538dc605ac1b05251856a4112927c5fb0cf148a605080a3245149361178404a49712f42cc5249837a166a923c5ff00714916461906f13a5490e3608700a45717ec06386fd056a19fc16c8e0f097609a413381b90071230e91587e1106e216c4618725139e1c9c4dd85a5132e490c215844d138a1b9c34f860ca487230c39389bb0b42269c2d289970a4248ac3f0885b20c21c944e78543027e244c91f832ca48305442a1523d8bfe17f401c522ba45648f42e389a6a45748ac91e89a6a47f1a84375523d9186) (ReplayFast.packedGroup 6 0x73c1f68e37279b0b8402353cb874e0dda9e4c0ef01ba01dc03a80730a2a3ea47838f83854205ec4404f81a70611cc3318fdd033a162c361850301de037403b807500e600a47c084771f0620fc1b9837706660e9438083ff0a2a3ea478388491eb93e0e07780dd00ee14547c14f81a70611cc3318fdd273e140c07780dd1f024e0c23986631fba4e7c9e44f818a2a3e029e4c0ef01ba00a441f851527454f1e2f9860ca78b0bb489d53c388e6198c07780dd273e4f1423b93c2a78b03bc06e80770a2a3fca9e1c5151fe14f0644c85a5029e26529c1c50308e603bc06e9383277f1454756465ba0e20cc232bc65b0d62195a9c1c50308e603bc06e80772706145474e53838a0611cc23b93391d2a4e0c22686630cdd4e7607580dd27394e0e239847726723a5403a8e7b22c639bc1509382998700ac00d86c30d82115466153bd83464de27eec50308e603bc06e8fdd0a2a3a2a7eec5031fba065c9ddc4730cc601dc2c5854127734ce49db4fdd88e6198c0398fdd02ea4d4c23b858b0a823b9c0bd8f3e9fbb140c239866301de037403b8fdd0b16150428a93b69f973f2c23b8fd2a76f3f3c9dac4771f8d3f76281847300ea01cc0158027003600a42b693b108ee4ecc6778fdd1f2a3bac7a18fc71fbe15342a2810303ca11548b186171efa1af489187550ef205740b0812506660ce47918327071e3efa9d9c4732671458e015801b22c54d36151934ca76303bc06e80770a2a3f3a7dbc2c51f6d4ebe30e933a84f3027c01e80b30eca1d843ac90af1026020c13c815a9fcb05ec7a94f279fca215479353ad80ee01cc76381791cc14eae43b8812a4d3147c93453a98d8e1c1a9d3c4bd0cf14e9619c82ed139d4e8e06384d28e8b1d1423253a187ee08ca9cfc19d0a82162a9cec1a3046541d61d79074a7270e8c1f3538d83d642429adc0eb004e4c6c3ed535981da03ac1f983e8a69f0e9c0a78370a67b1f3442c52e784ba43ba894d2e70dd93cf619c90a89b67098430a46ef81d603740ba8233114d1b5e038809f014a34842638db28cc74d6436b935b0dee1bbc79e856b08e601dc03a80710056006c8948db11f22228c22a933d0cc544a6239807500e200ac00d847908ea364c6d784550cc618749a74f3d8dee01c407580dd004e006c2bc8233112a229c9a9847908ea213c6d7487b914636c23a5c503125d1bbe9c6935b0dde1bdc36b80eb01ba01d40398027003605d411988a7027e21ec1ae836302a60eac18e8581127a25749b288f90e9643c243dc57501d61b5c06e817504664d6c37b935900ee01d4039807100ce21ec9b289231e823cc46bb8ec11e8a136419c810702b23cf48b38f4905de44a29adc6d726b24d6c2ba856b27254e6e0388db8a72f01c46a3539381d603740ba823300e2009c00d8153272e4e4c9c8939502ee351a9cbc02702ea006c0a980eb01ba08cc9b28973272e23e29ccc017000e484a9cbc1411ccd4e5603980711ac14e4e03b807308f23c2c0bd8f5ea72301c46c2535ba6b24d6c9c6c57927194da61d19368a71b15d4447537b8b12054a36bc5790dae4d642ba938d111d4d6e2bc938c8daf1cb435f8027003605d436b86f70ad6054c4538e73a6f21c0272ec0711b5d24a603b892908f211ec749492980ee01c469f84751a79229e03980711cb9055e0ac81570959228e23c847b1f891be63aa880108b91bc690a80b28daf1b5c2ba86f08daf1b5c1b589288de305d4396935900e2009c00d8e730df2229c23c86f1114615ac0a9935b11711bc6453847900e201d46cf86f1003600a49bd934104e20a7c6c8537b80e2229c03a847926f6367a453c07700e2374c0ba807700ea01cc0408fad114e3c2a37cc6d50df14e3e23c8dde9ce7248c0ba8075004e006c36a856b12e623e40a981411cfe23e4459801b005209f44c0934112fa09c412e8e72a71b140c44a46638cc6140c459538ba2461d541408812a6f7140c9bd51ff881e47fa9c4c07700ea01c46cc9387854a3dba9c2c5a113153dc603a80711b3a0a947b853838b4a22e29c0c5a513294dfe2d28924a6fb255496d832aa6f724bc13e89b8a6eb228c0a088b8a6e324bc4dc827d117939767228e5d1a7201cc038936d82ee355272ec0731c8a01c46bb4e459cba05ec0be8e449cbb39740bc8ec0a6b34db42ba935926e142ee85d828aa6bb009c00d8152a6b34d649ba86f726724d747b3807302f63c4a9acc0eb0ad615340ba80dd004e006c119933926b24dec0a98e8aa6f701cc0388db526bf05e4775535982ea1bdc1b5935926bd4dc62b59370a6f303ac06e9377874e08ca9b8c57526e24ce47ee537581de037428a9344a6e34db437b9370a6e705e40bd8e64a6df01cc0388d5f26de360a9b8c17500e2009c00d81531bbe4dc40bc8eb0a6e301cc78b536f82ee35129b6c579112a15ac9a1536b8d0a1c1a4c1c3a913054da60de81d8a6cf41c4196536592f6223c108895ca6c7047c847536182f605f4725535f91462204013801b1172054c0a08eaca6bb01c46ed535b8282351a453c36b114e220437b8027003605ec0bc83390ad6054c73383f71d214d66038801b00523e2413893411bb601d40408923130209f47d95357910a43bc44548e384b2097447148ef928223bc0a0888aa6ab01d403983d7063a0d9a7c4c07500e2376c7d982a11f114d4e03b807300e2))) (q (q (ReplayFast.packedGroup 6 0x4eda0abc6a50f8a055c239807700ea01cc015801b109e09e42ef85e30bc23a9c0818f25033a15fc7c084550d821c040e58e551dd63c8c7ca81251fbe458c41f8f7c9cab11cc081807700ea01cc23c8ee91fa63e440f291631caa3de27c0c8a31f8d3c963e286a51d63159c9ae4ea780ee3a5c72b8f4308f23d0274bcf5308f23d5213cc2791d2e11e474f8ea71d5715049ae4ea7833a065c7a24e9f9fde17a47ab4e9780ee3fac7e88e578a8238aa13cc077004e006c13c8feb1fa239362a08d6d833a054a13cc84f08e611e46b685e70ace09e47e48e2b833a4d7213cc10300ea01cc033802b0036115436084c309924d74380819d03963c947cb8eed1fb238ac09281eb04f135b6081807500e63fbc7888fb11fee15040f291631caa3e1a427c027003605d4427807700e635b423c8feb1df6178c7f24d6d9ada3fbc77e85e302f63d526b6c5df0bd23bfc0bd8f568d4b1f140ab8663137a393472b89b90d921b9c42c9071104e3a5c23c84771ada4eec2b6898f0a721a9419689069d2f393433187c508e603bc06e80711d2e395c3318e6588e619b272bce4d02ae198c4de887d0f8a11cc07780dd00ee01d4039807100ce00ac00d8e651d3e395c215939f0a823e046db8d552056162c22a86df1aee05d430b85150cba36d4282868309b24e946d683e50e36270a72bc1570f8a393474f866308e6395a74fce650cc611cc07780dd00e23a5e74b8dcb08ea14546ed4e9788e601c49cf8db89ccb11cc07780dd08f239949e185151fbd399623c866308e603bc06e80751cca4e7c2a091630a2a22f47ca82a11ef9399623c847301de037403b8515276e35b60ce8d6c9c9b1f147268e650cc611cc03b80710b1606746d888a32761399673281570ada35b273ec3a911c1399672686631cc939c6239866e9ccb01dc03884731ba6395e07780dd0a2a006c0148129274609aa726c1570f8a1504331847300ee01d49cf8f911fa6458c99f88bc9a8b1a841964d3b90b241c43c447c59c9a1f1403b80711a7e055c6b681570f8a01dc6a28e9d1c9a15b403b80711a7e3a8449480751cf211cc8b18d3b1cd939363e2807700e234fc6a28e9d1d42041c4948e9f00e6392403a8e7902ae11cc2f18e6103ca05ec726857f22c639b472ad0db2245393603880771a7e01cc7248e9f0bc639840bd8567112216dc719c5a31125351603b87c51d3e330e2ef93b28f8b11cc07780dd0f8a11e46618ead230e3ac2661c7c502ae11cc66193391a8936a615188bc9a8b11dc23c8d451d2935b644a8081117935166a293af1cdd351603a8e7b1a770a8445e4cc388e61f1423b8479198534c607580270fb60e8c26481de84f3137c13c4cc3998601d403980670ace34c47558e7d1c9a3a5c2b985e90bce458c7329373098639c4081912310ea47d47538041046e1d5c9ad84131cae049439b4d318ace330c03a80730b6e177c7258e7b1d2a458c2f185e11cde4d6c7318e5502064d84092883fa286448a3e2c7c50ae2198a3e2c7c5272d20ce28a8d428f8b055c0388d450f8a15cc4de887d02ea01d469b80731a5e328469c847301da03ac033802b003608fc99c8d43125213642b6903508aa15142a68d330c2e1af40f2810b274a273c84883371a760ccc6988d490e360e3c1f547c580e201d469b80731a5e328469c85450a9a1f142df85b70bc6177c2f08d331a86079408584d9047e4d6c3808d310142049442a873d1a760ccc9ac47c580e234e423989bd2766350c9cb84d9106604348ca887d0f8a26e2419c07300e234bc07580dd03e2079469d93a11a651f16038823f00ea34dc0398d2f1942019c19b87c51a920c5495e423f80e201d41708d36847b08fc11e86a68f8b430c4028465002a105c20a873d067a1e1a19bc62b05de430c4028465002a105c20a873d067a0cdc3c3c6e70d4e215a32bc42b0be2185c30689b282af01c42e985031c66055c9d98d428c33201c402903b2186003486b41578ba638cc281847301de037403b807102ae14546e7415782ae38cc281847310664e0c30c87870c56195a30cc4730cc603bc07580dd00ea01cc0388027003600a428a8cb31bb236746ae8d8f1bba49d429e854d1bb609c441f837706e619b430c90430c4e1af42e883430b1a370c94d8dd70b2e19d46b68da9024a08ec3e253c1a7961c023c3c0ef01ba01d403885151b39195e34186630a0638cc0ab847301de037403b807500e2006c01482ef0cae14546ec8d8f04e219b42a686190cb9195e27386832706198c2818e330f0e11cc03b807500e601c40338d610cae07949cf93c110fe372c107840f0e8920ce2818e3308e603bc06e8071033a20ca9c1c0ef01ba11cc0388e330a0620ce28a8db48f0f01c42ee883310b61e1c0c08fdd033a065c6bb4fdd8dda226a0abce3308e603bc06e851502ad3e0e2fc86209f0301d40388d93273e365a408c29f1b3d18b60ce83768c531bb423f881110c1055e03885031b6a09542398663273e376c094c66f0cda17e4311412785c2019c3b5877126621cdc842862d0c52049c09482830d4e055c42b86e7113538ce28184730cc601d40398fdd27064e7c0ce8f81279211dc71993391f463e0c77e486d814221b2719c663273e03bc06e80750a2a3d547d1939d039e0a841f693cd1c654f260ce80ef01ba01dc03a93c90a2a3ea47ae82a1273a) (ReplayFast.packedGroup 6 0x3a4c67b847d104e14647a9888583a247b228cc0771f8a3fa426d8e93033a01cc77d817b0a31209e03b8fe909b6041c0ce80731df6209c74b85d902f62252413c07700ea3e840398efb01d6037411983f703863c9a23ec47301de037428a807b0a3601dc0398efb0bd23d4c0bd84ff1f8a3a4c0ce8fed08fa1bdc407889b0a73217c376451b8a72146c0ba847908ee01ec41385390a3611dc03d80730bd22214723817b1cbd221629c851b02ea3ac229cc51b02ea11e423b807b08e601cc44285391a6205ec99c8efc9a633c9407580dd26723d540e8823307fe1c02442c47300ee4ee228dc47908ee055c03d847301de037403b88850a364edc28a84e50ae6146228dc47300f611dc23c851b033a15cc29c48279d623a5229cd3391d29146e0ab847300f611dc23c888509ca03bc06e85190a2a3a5403d847708f203bc06e847302ae139444285190a2a3fc4282c5a71a62141228cc1f30ba615c42b3889b11221bb442c88270a72146c28c8d49a1ae16c43f787829a6301dc03986df0aca14f4715488581de03740398ee7198e3bf47238f010dee067444d85150dda179c42c9071110a43c498d888a8a0b1bdc73241cb8aca1b8c1b9407b8396009c00d8e4d00f509fe039807103d207cc6a6412780ea01c46ce810b1ae501ee0ab8d3109ca01d40338505024e09fc0f9807b272e3ab473f84c30bd23aa471f8e669a83200c419c815095d01ee0ab8d310a0a049c2e984e508e601c403d8d431a8213242f48d131a6603f46a4856722c634d203dc1cb0dee055c6988505024e09fc0f984e500ea20cc72084c9098e01ec73d4e4180ea019c6fb8de9098617a46fa8de51c7f02940bd8fc89067139413f81f30dee39bc2f480fb007a027c0f984e508e601d4033866f0c3a20cc040817b1cb6359c72c483380ea019c7e48e6b054a15cc440427f89ca01cc72584c90bd2378471f81e900e601c469780fb007a393c03a8e4300ce006c01482a305c2359c05a8e9b1c81049e28281571a6213940e5847300ea01cc4198e6d0dee4ce47258e7b03e63f646fb84c700f73a9420980a505c20a8c08280671f92430c0ba807b100a049c232801304fe1cf27ecc473267239be07d803d00ea39ec033801b00520a8c1708d67016a39bc74dc2c10c3a09ba736c0ef01ba4efa419c07101de0374419450582ae34c427281cb08e601c423c8d471cda113428285d30bb240d4699450580e2350430e8d350a0a35226a0c09f014a344c2638d409a9301c403a8d37046e08fc0398d2f03e6019c3b987ef0b66352414f82749a931c0c07780ed00e2189c34286991a9139b66988479039601c46a38e578dee39c2698c1cb02ae01dc6988e571d3a01dc0388d3f1d423f6437b80731c9207cc26d810700ea39e423980671d36430c3ac87a90cde187473682a1046e448c433828302ea3984199833906e20fdc7474fe5846e0a0a7ecc07500ee0b8473c4e9b80ee027c0528df3098e3a6a72bce57039518be342862e9d1301dc03986b70d62159272ac68507624a3a698c1cb02ae4ecc72b80770bd234c47304e5181d6009c1d187da9a6301c403b8d3f00e639240bd810303e6174c2648df3007a46d20e5cd31039611cc72a93390ae64d72698c1cb08e6130c038815701de03740398e890a2a17a40d388a723ea34c444985931ca139560e584731ca93aae2f493389cab03bc06e85670a29072e03b80710396150469c8e8708f23a2a0e5c07102ae11cc03a807300ce395427281cb1d1636d47758f9503e63f7c8b18eab1efa4d147a180410542040c041875510021de40b0815d001a00549c584648397055c72a8473003601c40138479273634e47558d77021617640e5857302a5072e0388eab1aee01cc6aa81f30dae01d46c984e50c5a019c7ec870126ba072c0ba85791aca4e944de8125066e435c1f287830fde16ca7ecc07100e6355403a8d9300ce1bcc2c589bd02ea0cdc9d28dbb07ca36b438889c29cab055c03b8e871f9e3aac7a085d91ca93aae0cb8eaa9cab01c403b8db126a639547a04fc9820a0a8c1708813211e1d5400280829f6333fc23d8cf69f0f08ec13a4f8184c20cc47b7d2db0c293c8e17390c49c3f0a848ed4ddf9b46041403b80751ede387c02082c7108a44340414da385464e226c3c1f122751f763ee906e9acf0b8411b82c7016a02c422d87650f520a1241fc29f26611f16076807100520b0415f87c51a360b0c68f47c5858a0b1c6c346a58d161c7a316c02b00361b0c360845482af1a943e2807102ae20fc2ef85e71b6e377c0388cb5202a1bdc316483f82ae1f14038883f1ace37646db8475033a3aac6e44d678f8a1a940ab883f00ea01cc03885e30bc23c8c23a8d6702ea06746c98d55195635dc38081cb1aca0494170847500e236bc36b810b00e635540f284d9211d359e0388da31ace3aac6d74da380ea01c47558d969acf3c947c087010dee359c6d14f25804e006c7924da381da01c4014935d0a820ea41d182bf1b453e060388eab1b95359e26c810d05ce028c0398071004e006c0a986c30a821c046ab81cb269e359c19991469e4b1b0c0a94f2382ae01c43e286a504f236d2753c1bd063a0e5a427c6dd26a920fe0ab86a50f8a01c403b8db104f3067475841578d4a1f140ab856708ee11ec215807704f2177c7158fd084f301dc013801b1ada)) (q (ReplayFast.packedGroup 6 0x470c0d68ee506f2131c15f8f050582135c3e183ed0859361e039807700ea3b749d78ecf046e0b8437b81a30c5a0fdc6c3833305061e9c3b18519085a38126bec33700f6048c6b481a31afa4d1c23980771d5635b49d786f7007e01d40398edd023e01cc03b80751dba041c0d1887500ce368c04187550ef236647ce82e303e2204c26b8ddf098e3e9a6ccc07300ee01d476e81a307ee361c9ce83330bc6056c0f98faa9b0f0fdc1b84d7d866e048c23980771d56068c03a93471f5135b60d18d6d02f221d46be83f7273a178c0bc807700ea019c7d68ff31fea0b8408390cb03e647526becd6d00ee01d47d68ff31fce0b8408382a31b0d35b603b80731e1535a6091833700ee11cc6b48eab0af935a6091807b027e11cc6b48157206935a619b807702461d1c7d885eb0e020ff421684d28e8f11cc755457d9fda11ec7f9442da73a17ac10dc1d30e01048e03d8123066e01dc0398ec7023e04fc9d680751e6a432c3aa877923ee3d343ab87470eea1d8c082803f00ce0514298821b1eba15f47a9842d016634947098f3b222a3cac39980a5098a3d6a2bec077099202cc709421b80ea01dc79a82a308e603b4015801b005213fc23d8e971ebe458c22a8f2b0c1608dc13282c105863cec15f89bb07460762091c07b066e00fc239807700ea01cc081817d0afa35a406981e503ce3ba476e8f0708f6140c86582a31df63c2c3aa87570eb61bdc84c87750e8e1e6c10d8d6d0a620514009812305064acc4de857f113535b6039807700ea3b74015801b22c61154767860b046e0c341324d69866e01ec0be807700ea01cc6b48fa91e0e34fe08f8d3e9ad30cdc03d817d020600fc239807700ea01cc23d8503042a1e643ac87770106368c8658edd1f423eb48b1811f0a6205126acc1450a62458a6a1c11f228534fe8a190ca9987432c17090808afb15f40f2807300ee07a46618f088afb11cc07780dd0afa145269ed10d219515f619b807b02fa040c01f813f0afa1e643ac8083003600a44c1826b1b4534ce08f91369a5f006c8c0457d8ba60cdc03d817d0206085219bc07700e201ec6d8857d1afa34bc6998dcf0212174c038807700e635640bb8caf066e3282699c5d300e201dc0398d5903ca047c0bb90d7215e1e6408582149a5f01c403b80731ab201ec6d8857d1afa079408f817721ae42bc3cc84732672373c085850304293496051823b0e6d21fe022879781fa02ca2bec07700e201cc6ac811f08e615f43cb93391b9d1e5e9ce807100ee01cc6ac83f71b7e07c403a8d9905c20ce408685010e7a215404f8d69038a34922bec07700e217a40398d590bc637440f9807100ee373c2f18dd109b617ac03a8d99195e03b403380290e02074c1d183a91a4a0afc04f8045020202cc6d2847d92621d8219bc07100ee01cc6ac81e5023e01d46cc80ed01d6019c10a87990f2e42bc3c6885123ee0ccc6df83f307c20de41c491531ad108fe00d8029233609aa107c6b70a8501ee23980ef01ba08fc28a807a8397162c0abc51f0a8501ee23e807b00ee01c40ab8db11b5e11d46da415780f611f4442857d047e055c2d3847300ee01cc038819d0dee072c2c5853d1a46159436f86db1a5e083c6ea8dcf0bb226e434289c2841f01ec23e857d110a067437b847302ae169c03b8073047e162c29e85650dbe1b6c69781cb1a4609fc03a807109ca09e410784750bb2365c6e6862b1371083e03a807100ce36746ee862b137222644e6887f041e0cda697c0ef01da1a62691c07700e235ec6c084751af9221603b80711ba6146e6e584751bb5072e0ab85a700e611f403d857d033a08fc23980770dee40d429e81ca8a0b11d46ce42d19a5211d4691423f88fa01ec0ab807700e208fc28d82d10a0a35f44428d3e8a0b0b4403885051a7a22146bd450580e234bc2f48d330a0a3612697c47505a201c42be88851b0133de04f82e101fe1dca28dc23f08fa01ec03b80711b6236bc6bb84750bd236d211fc51b0ba611f403d815700ee01c40f4823f195634e46d88daf08ea103c6da8ced19ee34840ea8ca099ef1d9c07e8049016533b603880771b62139407780ed10161fbc23285b30c4e18ac38186991b7508fe23e815708e601dc038823f1a7e374c2d38cf69943179c380492980ee01d436f865884f301cc0388d5708ea357211fc15700f611f4168823f0e02179c13c857d80e224a46a142d180e2009c00d86c31ada328211fc07300e208fc6978d61033a1bdc9e5423f89ca07a42d3847300e233b4168857d0dfe01c4033801b00521bdc67b8d13047e09ac04f80fd208203641bb836f207605d4199816085a3006c01482d104d533b62398ced0dee04a2676c0710afb09e46a3451b88fa01d40388d9304f234da23ec1570b4e11cc03b80750a3611f47c88e7919ee3eb223ec47d0086146c0ab85a708e601dc71f8e410ba617a42f38e4303d215f4676870100e601dc7748103003600a41d48d3104d64cfa2bec5e700ee391c6808ea10e0206749ae857d2795391e08185e70ba601dc0398e471c920a8c6984e478dee067479293c09c8701dc7308f4119ee3d7a720d3b31c7f11f423d851b02ae169c23980771f9e3a7467b8ff29c570ce44244d3182f6436c0414cf78dee067403b8073004e006c0a9853d0cda209e36f85648a330b1c058447d8a3601ec0ab80771f8a) (q (ReplayFast.packedGroup 6 0x1ec03e8343110a327c9d94d2ba27221fa65ac6ad0d52159264fc1750346327c65a811f0ba6177c6b5804d03ca01c42628d75019a13948da8d2a9aeb079408f807500e204248da8d1d1afa34aa6b5c1e500ea01c46cb8dc905c20424272908e996b047c239807500e235cc17093390bbe360c0f984e5211e1314948488580fa1d1c1a18c9f0246068c0ba807b023e01d40388067110a32d426f84131ad6365c6bd8dbd05c207940848f3c9ad7047c03a807100ce01346b58d731af20b840f891f7067242a43bd92910e6e349411b8d75222a35c26b5c11f00ea01c46938d9505c611f2693c11f0cad32d623980711afe37040f2810907de440410c85d32671221603e87470686327c09181a302ea01ec08f80ed00ea01c40338029196a35fc6cd8dc703ca103c0268109110a1e343b187371a4a08dc6d38d8d1a4e26ec15f8d6b06f249c2693c2c1059a02c46934d99870e413265ac12300fa1d1c0d1817500f603b4075807100ce137c2098cb507e613440e68d9907c20ccc419877b10a2426c6b14d998dfe1bf498d465783ca195a23ec1e508f932d603e81230e8e0d0c64f81a302ea01ec26f811f00ea01c49d985df194232d46528ca91afb07cc32b4c9f993e347c052847301de037403884c5196235f264fcd1f013e11cc07780dd00e2327c6becca10a29347e050809f014603b403880291afa345c68f838b07520afa6bec0a1014a01c40e684c51ad522163bd90d686871d1c091807b0686068c69181090346348c0ba81e5023e46621a1c0710e8e01f444281230346348c1f683ef1afa13641a18dc29afb1d1c03e81231afa01ea6c3c333138935f60d18d230a0a0b8408481e502ea4d8c1878876868701c465980ed01d6139c2728ddd1bb246448b386390c660d0c6acc5450d79355607e91b09a8740f4232450580ea01c42828d968e8f1d1c3a5c4730ae64ce23a3c07d08f211dc03d803f0246068c0ba80750e8e040c69f8fb31f46350c04193af1ee11d1e23b8479007e047c03b80751d2e3cdc7b3874b1c2a4ebc3a38f2c8e971d2c9d78f2c8e9701d479b803f00ce08dc2638f63014a104c92290ca8e8f08dc150809f01f6448c3aa877921321ccc86b845901a60a1238cc07505463ecc7b891631f451b5e8d4877a8caf0b8423ec109211d0cf635d8366824701ec09f8123114e01c403e847300e60cf46aa84791d564d7a19ec07b024605e419e807100f604fc09188a700fa11cc72e84751d5636d219ec65700e2048c03d8179195604fc453807d08e63aac6da84d9067a1bbc2f585e31b6e07cc36b870100ea01c46c980ed00ce00a40e983a90746348415f8101016611f46d0433d80e2048c03d817908e604fc4538eab1b6a0cf4091807b027e08bc453433d80ea01c4091807b02f2364c655813f114e05d40399379067a1c0232bc07500e2048c03d81791b2632ac09f88a702ea03ac06e8073008a01346908daf03a613243808db50bd608cc19ec3fb06ba36b419c874a824701f403d807300e2048c6aa811f0e8e36d423a84d91b5e0cf40f9807100e6355403a8d9305c2043436b908e867b3564091807100fa1d1c6da84751b5e4e6c03a8d9300ee01cc6db85e30a06198c4de833d125e0d741d587dd13861c6c38c8dbb06c618ac35c865d13710cf633189bd00e236dc0398d5500ea364c03b8339067a36b43ee86e71386216438d8719107636ec31589b90cae19726acc12300e21d1c6da807b00e6355408f8d7703ca042c281913700e201cc6aa81e519db1e6410a474780e201cc0918d5500ea364c03e8d591b5e103c6be87830e8e35dc0f293b30ba6177c6768db69afb11cc7558071024601ec0398d55023e35dc0f290d69ab311cc07780dd0a2a01ec03881230992348402280731aaa047c2f48d7703ca44e43cb4123820a01ec091807d08ee01d46ac90cb1f1d356603d803f0246020c6ac93af26993566091807b00ea432c7cc412380fa11e403b87550fee048c7e58fdf09863f6c3bac4df066f104c25741238eae048c19b877500f601f423c8763007e131c0598e288eeb01ec03e847900e63bac08f80751f2a1d5c3ba8755007e11cc7eb80a508261ccc6ac8f7c866f1d1c19b807b00e61d543bc807d08f23d0c7758d6d83ca35a608f90d6866f11cc07780dd0a2a1d6c3cd80730ba6177c19b8ec11dda07a410a433780f61d543bc811f066e3d14280c1f321ad0cde6a1807a82471d543bc807d08f211dc03d80731f8e3b9c08f81230bd2057479f412380fa11dc23c93b31f8d01f623980ef01ba01dc19b812300fa14044518d688a0301dc03e85011fa535a68978fce8a0301ec039807700fa3ba419b817900ea3e440918473003600a47558fcf020e14043aa912324563de2280c07d066e01cc03b8ee908e6048c7558fcf020e14042f18fd103e6136c03b80751f22019c15182e12755140619b807700fa11cc0918eab1f9e140c03a8da91f2106b62c781ae80fb11cc6b4807b066e048c01f807700e63aac6b686f7275e368c6be817900fa3b3c6c38ef30a0238140d681c502423ada280c07300ee01d40bc8edd034600fc023c23705c2011c28c83ed0eca1ea4141833306e106b6039807700ea3b7417084730c5a3aac7838067038a06b475b909d014207b428080d8835b01cc03b80751dba0b8407680670052071475b80a103da) (ReplayFast.packedGroup 6 0x5e403e8127023e139428085670f0622443f78930847b01d40338f571e6607cc2728fc880570064093807b023e048c03e813f08e601c40158177047a146c16884ff0bd2179c2ef8ca51d12145c282866f047e188a282c0710bd2329429a42d180f601f40918127003200ac0bb851b00ee01cc69185e3196a01c403e801900f6048c093802b02ee146c69185e305a2372423a8dd885a301ec03e8123024e006401581770a36348c2f5811f047a13940f9850500e21c041fe842d05c20b441b8809f01fe436229acd192522164228dc13f08e6072c11ec47300e21bdc28d84ff0a2d00ae00c8127024601f403d8473005614d411e858a8a6b04fc0ab423d88e601c437b93390a3500ae093802b0ae2226a015c127003201ec08f807d0ace2244015847509b2168c2e98071112616dc6e481f31a9100ae09380190dda217c407885920e2215c03d8567112221d408f807d00ea01c4033847f081e013429a842f112e1b042eb889f0d8e08f46ce8ca10bbe00aa11ed003047a1cfc81d850123ee1c2a2ebc1270ace224421788970d82006439385bf0e0200ae7448c9f0c450066093812300f610ac00c802b0dee175c0bb889b0c52048c01586f7024e01ec2eb817703ca047c239803f0cae162c29886d721ad195e2e985d7020601ec091802b0dee049c0bb81e5023e435c857879904320fb41bb45d7824600ac37b80190856049c03e807b08e601d432b85d711361c648b188810dda217c407847f05460a947944719824600ac37b812700f601f400c86570bae21e232bc12300561bdc00c8473024e01ec7558737007e05e438c85670cae414c7ee471988561c64440473788e6048c01593af1d561bdc00c842b00ea01c423f8d9d1b1e203c42f86ed053e231232bc11f112a162c2ee85310dae14022ebc6f708e618b408f813f00ea01c403381791ae636042648d19008a4a442c8858b089a195c3e2459180e201d46b982e1013e019c2e98ca10bbe4dbc0f984e519ee1cf43f78333067216cc6bc870326b100ae00c847300f6175c01581790a2f01c46ed8eab1b0900ae015856b0056049c44885710b4a2252015c12710ea175c00c8473085601ec08f807d0056006c44d8d1708aa162c448887d0dd6217c42b880f107e227c68d93411132116422d847f007e145c0f981f10fb9145e2e9807500ce435c3bd87830fde1cdc28b8eab0986177c79c8f6b1eca08f42c885b08a2f01dc03a80731f663d9c11e85e30a2e159268dc127113600ac00d84731a2e115443e862d0b161bac42c90710bae00643588621193e328438085eb1ecd345e09385d7003221e603d811f00ee01cc29d8567112a3f7442c88610fbe20d42ee85a703e614042d085650ef6224c37186db0f1a48e4444889f035e21ac44545d7803210ac093807b023e04fc23980ef01ba006c014817703ca21e42e985d70b163f7442f90d7101e40ec3ad926908fe00fc081808304e24b847c445d790f2174c2eb8662993f09541d1935690f301ec0bb8127112a15c403d8177024e225423981e5023e01f4015801b1136159c22a889121ae1e0c3f7887d10f21394498c5a30b6121f636286c92682226243cc473024e01ec0bb889b0ace2244015801b08aa21d40f280190856047c03e86eb10be215c4079003107e227c385870709ce0bc4847810308fd20fe03986db0b7e4d049788e328e9741e4383401980f600640bb85030216079443e4343846e20fa00cc07d08f211cc093807b024604fc00c834327221bdc2c592690e951f1699d8d708e9701f423c81231cae4e421a1d3790e9618b43804019868601f423c84730c5a049c091807b00e200642f587c51a5a08bc21647c58c5a4ebc37b84d900ea01c438083fd085a0ea41d181c71a3a0dc43e28d17021a0b841998879228d006603884791a32131c03a8d7308e64e4437b84ff0cde415c00c47478e961c021a1c07b00fa048c093834308f211cc3168747089a327c9bc93910dee24c264fc7010dea1d2c498c4791ce24e423a5c3ff27391d1e03d807d0246049c2b383428caf08dc170829f0a32359c3b2815923b90d0e0808045015e11e427f84730c5a047c03a807100ce0d0c32b86f722c61d1c6b98d710e9617846c181f3053e359a3a5c13f0bde16dc9ad81d68e8f01c42f585e30e020ff40e380b306e21d9419990af214e058c0f98d6e8caf11cc31684790686040404f84d901da01d4038806700524e446cf85eb0bc61c049c781f307520e8c05982bf0ec224c46d5434388e6162c37b86f51ce64e42093c07d00f6048c3a386570e9613fc0d18343024e140c0388075034635cc0f2817510fb047c84990d6868715cc03e807b02461d1c1a186570e9613640d18175023e15b400c81e50216140c43e82e1211d006623984d9023e01c40338d7f2722029420991631ae2012c11b8019110b206c257474b8e96068c0388d8100e2375c26f80a500ea36740ba8d268caf0d0c263847309861d1c03a80710cae027c6948d1d0a0634b443e857f22c6346c14f88768caf0d0c26384c30e8e048c0d1807d00f604fc03886571b02346426c9391021a22140f981eb1b06358c2cb8e5103bd2216022807100ea35cc1708067016a0b1c9d78d708caf0d0c26384c30e8e05d403d811f00fa01d403888851a52347426c8656910b07940ba807b023e34aa1a1c7470246))))) (q (q (q (ReplayFast.packedGroup 6 0xf5c6e64dd18e521c726e7c6df0cb9373636e87229b93419c8d24dc7875e41bc83191a49b8745148784d798d9a35e44384dc1888a26426dfc68507c936f608c85149b6f4cf437646cd8d9a4daa32dc65b10b136ae01c83251b5314ac35e4da787561f726d2c52b0279368e03182709b3b008c1384d998d521c026cbc1f7080d363e1d78c149b1b11143114d8380c6134a6c0c5111aff111c2694d3b9a7640026bec22d200135ee22882690c4535e642d906e9aeb1a149474d6f83ee03da6b5c45109a5273e03589ce91f3006447c4d678daa1af24b9c01912e5358e12182709abf13a405a4d5d8d0a4b626adc6c70d962d3a698c1031a61355e0839178932f1b3c4cb473983da1ce23d2c1ed0f4918be366862e9aa7041c99a4d4d813e4c7a6a5c06d25253526083921090a707cc429457d89fe15f22c8c0a70b2134960368d249a7f07bc98c4d3d8d864bda697c4e7252d34b608080b29a5701140584d2982024732154c2e90551349e26f885c8e0b07d4382438983420e22168c20305a1348e17d92729a3f0ec43eb4d1d8412459a428c06b10a1346e07d8844901f1ca440745958406165268cc2f51b310146028930e9a2f0bcc8094d158c56195a67bc1bd0b361aec1cd4cc78142028c9134cc389fa329617b80f699470a7c1518d8c993f1ad41ca493184c20b2244bc13f0661220611785ee90fb06f428b487984820a5243ac31d06bd20fe12e860e907b0f1c38f480f879a4c823ecc25b12a91f16019801f04e11e5e36d91c48f0f090414c4775802211723a5c6b90cb11d1e2fd86208e7f041432b47378d760d8a39ad08b01091cce1fb92828e3301548724713881e118236bc2c32299195e9cc87348c5b13f4104871b0ba118a611d93148bcf1c9c390457d88f215f22ebc6e10bf2194a2cac13b0b291646038810f205d14d60c884a32655146e11b82ed05051466121826e8a2f14842cd45058c0a00e2256c6c70e9511661f583e9073e0e6a216c63b264d0b2e30e806304de19bc16586f30e010ff615193868713045499b42d189ea165c2e842cf8c0e12ec33c427f8dbe194a13cc2b505a508f6342870910e21f6441e833f0d4618c2093d11d0361048e20784d923e61d9403ec80508b901ee02b849f0125019e36485f325fe1ba2023c5f30f0d00ae315932c803301cc0388019024601f402381270056019c65187471a99019e23980ef01ba1454239847708f209fc03987471d9100ae093804700e6006403e807b08e601d411e803f08f205f401593391dc2382469e8796805711cc07780dd0a2a11cc23b827f02fa040c23c807301de03ac03a806700563b8426387011e1e029426f841305c2432c3aa87f7102612cc0f381e90b1a3bd478887130ba108f603d823d041a049c09f81de847b01c400c8073008e4ecc6ae8503018e238418588bc824f011c00c807d08e603bc06e8127085611dc28a8278824f048c02393bd00e601c400c807d00f6049c6a68d57047a357426484c31a2a356c02284df08261e5c11fc7610fee12ba11ec071003201cc03a8d5100fa01ec26c939502164ebc6a7804b046e0b8411f823d1a2908fe28182c71cf9049e9de8073027e01d401f8479276600ac7898ee1275e3b441508ec926c2040c89187550eae1d8c84c807300ea3b8411b82e1050a116428c8e09039a3ae405081210e65011e00c812300fa01ec2398127047e11dc0238ca104ff01cc3168cc6808f11dc01f85df0bd203b4075807500e609fc06980c9008e05f40f181e703d23c5c77f8ebb1dee3b8c9d7838907e60f8476983331c3d011e06480d300e603b407580751d8a3afc7668ecb09921bdc9d781ef03ea37fc75e8eb31d860a8c1c483f307c20ccc8ed8175008d09fe23b803f0bbe17a4039807500ce09fc7628ebf1d9a3b2c26484e51bfe027c07d82e10ed61d8c9d785191d7909fe23b85df00ea01cc033810302fa09fc1678eff1db6380c27281cd1d6a0b8486580a121010b3e039807500ce13242618e011c16381c27280a5198509fe0be8103007e174c8da423f824e177c2f4807300e2006403e807b1946357c13f8ca1059e347c11f8d14859f13940398071099207346ab84c51a96103c6ad81210b2612cc84a81ae847f01cc0388019024e01f42f485df1abe09fc2728d4d00f6011407e807100e601d46a8806705c21dac3b185190162353c1608d2e847b08f4039807100ce07346a584c703a604846ad8d4d0826078c256423d81da01cc03880290146027c0508d531a2a352c167838b057d049e00c812700e601c49ca807d005608f49d78d4e847b01cc00c8071024e01ec2b980751aa20a7c440856726e9049e239807d003200ac039812300f604fc03a803f08f23c4c77081271d924d84081823d0afe458c76891230eaa1d5c3fb87630f2e382426387751e1d08f600c807300fa11e403a93471dc1049e37b80730c5a4ebc2f58ed1020a01cc03a8ee10542068c38083fd085a011c704402b80e609e423b84791df9006603e8077003200ac23b8479047a049c1688e970bc63a7c0f9823e85a301f4015847708f2006411e80751f4601ec0bc8d3e824f048c03e802b08ee11e400c823d1fe21bdc03d8127027e11cc0e5423d88e63aac23980ef01ba1454093807b005605e443a807d08ee006403a85df047a079411f8d3f1f4908fe2e9807b0056) (ReplayFast.packedGroup 6 0x3cec01c533d8bfe099c310533b83ee1f6a99ac1df03b604b493a4c4386421f6a60dcc1b18854cb60fd81d69e6700e40dc8f32a63f06e409e4b758dc62dd298cc5b7246539167228d7726da34e297ac31925e936a636f8da8a62b07ec9378232a61f02a4055839aa60f1bf40ef498d931a3dd26ffcdff057d4bfe3ed81daa52f02b494b52f784120e5a97ac3af06fd2c3e58585a5161d4b861af8f6306ed4b3e8ed92c8a20306ec88052c98a4e4bd295bd0ff0b3949162fd8621248a4ace031861e9a5b012469652ad83fe04cc0b952a984021f6a90dc03324354a5e20d8038a5270be414b41b3836607640fc813ca4ab1b3c92a4c1b98360eb45f25291875e0fc2942c1b70b353cee0a583a3037204f40ec818d1e754a0e00c8d89116549ce0208d48a38b1b848ed86bca2c7458c8e25271875e2e728dfc03f010936268df8d8905463db27d1c25921dd31d67d18c74a4df038406f83e6a4a715142a68246a48f1b8c6d452458bf619fc8898620a3b70c7c8ed5231868e1af2908c55523bb152435e51db864200e28eac0191165473617d82969f9301b47e4513ba2763c428e2cbef07662eca8e1c1bb0b3d46fe152829f1b2546d66dc91b185463e628d4c6e30a560c8435e519b950616a454251999e8e36e47778fc11c563e628cac5a7095905a60b4820aa323031c26751818dc61aec1af5179875e0df28b3c327083d4596030815297d32fa41d98baaa2c70ec41d78ba6a2a706dc2cf5147875e0df4882870ca28b04bc09886bca287038c0798232843b089410e513b83fa076289cc5290851372687783af1b9144de11981d6a2474b5c83747a584761e9288ec22101ee02ec98351018a5e166a872c3af07c9436e1d482d2a1b315cc93a50cb856a26ba862c3c3237d3ace1308eb2a1731b7c32a4f6f9ede0caa46bc01911ad429e0de859ea1372d0c1308b96a12b168c5c3509384c242466db86a30a71421e2db9238a1030e8c1ed81b5072d3c3e1ec8f0f072941e6289850d01ed419621e9064a0cf1b7c35e85058c06141282bc1bd072d414e21e85428a7314e430750358b4a2ac2817cc912027169463b4ff7a1fa14227fac7f70ec114e641685389fdf173438e4e959dee03da63fc5a318fd2cbe59785a3164931d674a8c749fdb030c0ef4ddd862e377273cc2611cf13aee12e8eba978709845e14feb835207627f4c05f22c939e673c8ae69647169459147c184c236cc16487c1108131ae2d285a118d53f9e2d285a118893f7612d89da9fb709f43184185830a062c0ec4ddf8a16377a7ecc1bd25913f5e72c825915553f46586825b15353f2e0ec81db1f8f01640a94fb38db21c7a7d8c30d06162a627d6c30f16113eae2948e1e9f530c341858a9a96eb14a435e4b7396ea16942d08b729f4f0c3c52e4fa580ba07727d1c5a10b4a31ba7d0c3151c95244e1cd8913072d3e760d192309f130c347c44ead83d23ab27c4c30b15393df6772928525f13de642f882f0c613d962fc8f649ee30bec14a4f6786d2494a7b2c46d04fd2dfe18b834096eb2dfc5ba4f6382d642aa77ac3c11de939963608e649ebf171c91c4f5b887e188a5e6c5a30b4a2f325e3c6cb0d922f1a6b5c0c31ad5320e367870898e7320c639423d8d9e08f27a2c3170d960cfa5bfc5a316fd3b8e3988ee2990716942d18c8298e73d146394c2f8b4a168c6174f55814e02b406d80e92559223e00c888e804b02a40128f329ea73c5c1ca4f458b4231b27a1c11920ed2f8e36386cb0d922f8a79ec5a116cd3cee1d18f11072e3cd60fd81d89e670e5c1cc80ab1e2d3cb605480ab07313cae28f8e1e9e4f036c072823325513c5e191832500713c4e052926e880b0f1c2024f1183b2077408882329e1f0bdc38f4f0b885200e2784c6730d793c1e0a2908704293c1639483c70e413c0635d86b307ae0d8277fc6c721e53bf62b485149df701ac85c4ef78456101a77ac6e310e93bb612c832a9dcb1a1434e4ee38d824c6a770c13f24d13b7609f90f29db7091c1354ed38ad61cc2768c31d07ae0e5a767c31d07ae0e52765c2591cb13b2613087cd8d8e41bc80888590d461f3232dc65b0dd93b1e130825d14bd3b1664385a119213b0e130825d14c93b06061844f09a53afe5eb85a1179d3af612e8a629d77098452e4eb98d720e5275bc31d1a793ad612c8ac49d674b741984eb1863a0f4c1ca4ead82120d0a755c5211d53018c02f85429787418472c4bc1978216845e14b23964616845924ea5841a35f2750c31d07393a7e130825d14ad3a6e03184549d2f168c2d28b7e9d2b168c2d28c849cfb1aa435586529cf7096455a4e7984ba299a415c82b10ad39ce2f986c9202139c6312862108a2491a737d2db066139b637083629ccb1b8c95b4e479c8e400272ec3ab0729396e1308e59862e0caa67bc3a319ed395e1cf831d07820e5a728c3171c95393629392649c9709541954e4987ae1b743904c9f993e1c82723c3172679390e2fc8e418dbe1af271fc4eb0a2938ce32d86ea87d303cc1f44e1f8db61af270ac44f2481384e1d292ce930b00644c2495d80322572705c3b11af9382609486249c0f0bd410083e69c0b045c04a4e038352489a700c0350046054a6ffc0330fb530a62d08c289bbf144407b4ddd82820cb26ecc5290071375e36783b10e11087610e80f69bab04fc0d481dc9b9b)) (q (ReplayFast.packedGroup 6 0x509635786ff261e1fb20afc11f02bd508e36086bf0cde33c2763ca751712096c56f4eb59d8e3ad459b54218d460caaa0fc6c10d7e199aa0ec6c10d7e19baa0dc25b15b550660de8e56a82f452477c5415856a269aa09c23705c20a12a08c0170509503e8a480888ff320043fc540d8de23be2a05c763016550260f88d68a6eb041c9ba540784864e3289ec6c10d8644f2a02ca1104c22922a01ca4d02822e5aa00c6e106cd4ffe2b28569264d4ff685c8dcf08da19ba9fdc6010cf54fe612e91229fb71b447ed53f79f323bbc19c8fc0a7eb0f1c1cf93f38e52100a9f8c6010d1619ea9f7c6c320314c7632e8545263a0d4435e531d85f24c729f6c13f22514fae341869ca7d3097484853e78d16203a9aad35500714f9636d85cf0e414abe1d986cb12f64abc83752f789fa13d4902519784064bda4bdc27d12f53dce7b988111b213dce15182a51ee51bd637a9196a7c70c3c52d53e18bb2085a9efc069020a0b7c06c53dd8a924c729edc037005e00a401083a31ea5485e12092168f8f4ee415287c6a7b31b0c3804f07823e07947834ad596022b5412e8a54a7af0ecc18d837ca1d302ac17b90e885130bb41444d1589ce34529eac0fb010d4f4e7bf829f1f314f46394936b0e4146ae8d58698a79f2b3453c826114c94f3612c825b17252bce9e68b4b04b22bca9e6c25d04b62b4a9dcc04127714f2e0208084a7930a8c9b953c38d1e0ae433d53c1874e076a9dfd29f057d4ef6124863d052d09ce30e8272a7774a7c82c47c78f8e0c4a9dcc2a501054ede20984df08bd4ece01e808486ff0c6c1bf4e0f8146028470747b19bce1ec46f55167806e00d48b353b182ee37b23b3c7ff0ecd47ae08b91eaa75f015430f8270a75b09241798294a75721e402a80e1212d3c4678881f903b14e960298152a73f0454119539d8022005c13a4707893642d22d5c6870b561c1a414c2fb053509ce03182728c07180c23786588b6316c40d7878d105120de34e88370c194e6e1f283ab08054e6637086010ca94e5e2608598a72b0da41138400a723043426d87c2a71b018c94b537b8b8e47ea9b8c62b1fa51cfe170873ea16307dc0548119216144c60349130a683190c8eb528f807e048408181af269a0212916c1f31ad1060e08b80710412060a7f8c0ab05e603da77cc4df08261172779c12103c606ba76ec2bf04a219e276cc3fb07ea1c02747c1f302c5361643f920b10a127362fd867a931f263c3f849c3820a021a4dec25d26f926e63ad80849367180491a4581804e006c2c0937a935706f435d8396932b0e8c1cb498f8fbe411a4bdc31b067d258e0d4886a929b11dc7f8490780ee01d40398ef91db218ac77946c5920e1b1436a856913091b1648386df00321b142b489808d8b1b8c483894d00321b142b48923062e258c76e815692c715a42158019089a019c4be494d8ad223e2497c5a51331241e36d86df0dc61b542a68907139a24544cc8027003626142bb889b02a6050449785a3247226aa497c93513aa03b4075807700ea255c1f590f107661f2c73b8e8f200618ac9474907920e11242d288fc920f1124371937f0d8a1b7c48386eb10b241c400c8995130215dc6ee8898920f1b1422486eb10ae400c2a686db11c2267c34286cd25b216a44a09239131523862d28448917b1b6c03b80730a4e171c2b2489582f205dc6c247cd86321a9a330cd930c5636c2224c449117914e618d83ad067d11264838895003225ec47085390cbe26cc12e8661137a112434587cd1385238633089bd112a112434186b50dc21b6449789c325b20f94185894d07562384369c3a1245914e633089bd120e225403b80750cb24d042f889b304ba14e2330c01912f6225403b80750cc61b4c33085a71d12196244ac89512c6112407780ed13721b2434c86e910be20bc341885920e24e349b886310be626cc3608729120e263c97e894c931f1b044c7538d80ea01cc1e686dd109e0d9c4a689070d5e263e7d1904311c111262248895937a00642ba897a8893258c9c689b90d921ba442b87cf0892270c407892f26e2225419f831b129a0f1c3cb489592c60eac3cb44498d921ba442b900310b241c400c897b00ea01cc6ba83ab06164e441d9892f06ba0da4483889521e243bc0a0813f04aa09744c789b30892083e1078622a72323844a6839f271f48d415a8eb892c70c3c4b1538d80ee01d43008dcea717193c8e64743846e1d0c28d4d5389b2354a6b6c1771ad910163948404a70f031c26848818e5e22022c8c2090b2109e61d082789a5703f469542cb892e0b2a9c1c06d27154de603693a4a15301ac854520383ce480a30cc06b0c3142fe3159299217e0a229bac47b008602129b9c7ab0eb6020c0038284a3fb05ec6a984792076057400a800523f94dbe050938ca6c71c9c9b1536d80a6024a34bc6d90d2e1c7a874c11921d108b611686e8a6d70f441e780f6a6c716ec2f74405873e10129b0c5a90fad4d7e05d82daa6bb015c04b535b8cf6345c32e5359814e02b4268535791ce477c2655355a3b6491a89bc0a9014e036c0729136a6a71acc35a813c804b0e8c05480ab01ca039c8e08024a5ff037c11292fea69f1ae43588360a69b1e343ab5347874e08bc0ef45c58b32167c2e2820301ed4d1637086589e773c5c79d533f8a4214943ed52d3a5a6053c7934f3b9ffe) (q (ReplayFast.packedGroup 6 0x51cea399096a92b09fca58538b84fe378406f80f102ea4e2c68990970042526c14a538b84fe37840788ded28fa0d3443c427f81e209fc19994951a2601fca08817b010237f46f2947d03ee07f4120929d24ce37e49c586271be63a3c27294f684ff037c07882950042090413f8175212e51f4689427f81e20a5401b807f04fe52f46fd427f81e20a6ca62827ea9cf435c100926684ff37cc07882950042037c03f8095275a37ac051824d053607846fe84e705d609fc23983891bca12946fb810b28c15256a4a862701be37ec31e86431bfa37cc6a1902782ea4cda6a1c4e701be409c6f8833307123794a7d8df7094a350c6f7810929cd53ee273840f021611d4a73845f1bde201c10082092076499c7478df8a92b037c0788297004248a604a8641894e37ea0b0c4e71bf901fe0788d1300fe4a74a3e407f9bf6344c03481e101e2189c31e86430c8237f46f984e700fe378410281ff03f237bc6f18de505e2028408191ff0ed637c48638161052a4eb411a8deb06160aa20b0c0eb01ca32ec148922906aa05b420f8de680ff37ec31e8dfd0c8637cc2738d1300fe344c0788295048251f203fcdf31bfa189c0f0833302c21e0c405846308ca01fc008801521520bc417594951bdd53e607894c5052d53de3c1880b08c553b63fd8806a8235044a768de4a82337ec0788cbb02f637846f694111bd20d3414d82950c82152483e5411a9ea05ec6f085531be6040c0f08069040a37bc17881ff1bc6028486187a9100a53dc697846501025042a7bc62b29dd53b60fc94ed1bc153d627384e929e737cca78c54b1bf153be2a98df2a9db05ec6f28dfb01e6037c34d8df729d7128489754e986664eb46f582eb014603c414a82411bce0934010829b0d06078406f94e9012a52942398df309ce51840858df7094a09faa74cd1310ce37ec27386431be5539e0f082f109ce18644e780a329cb00446f584650c4e4a92a71cdfb1a26040c078824126464a746f986270c7a37f427391ff245e37c285bd0b71bc553869dc8de6a9bf4eb40518dea8edb049405081e101e21db2a6ec3330529536e0839130a92b52546f5522b848248aaa6cc4d7082212baa6bc6751bd5350e17c8117071237940f28499012a37c4010840f052e189c6a1816087130e246fd54d583e201ac19c90bb21861cf43d48013051542ee006800f2175534e051823b06864cc46f382a30ede344aa68c2d505860a9452c54cfa9560862a66c3ef10261e541a690d51bc1532e0f281e7299337841ab8deea113422404354ab82ea05ec8afc1731bc1442616f82c30f8e457c884514f83e607bc0f48de11bc637948a794ab1a25531ea498ff9298b18f46fd54c3891237daa60cded213e379aa5fc013050952f6249864313a611c2a5dc4790bbe37daa5cc1e705c6204aa5bc0a305d2430aa5ac2832112022a914c2a11bda0d346f4441f883e48a2a59c07519764ee40418de7007609040218039083e37c2a58cded069a3782a40d4af02160834209806f09ae02949de9441102e430c0f081e503c637846f184d709661634a4081c0a77b0b7416f82e105ca37ac6f493bd1bf952be23a8df100ae11cca56d48b012d52aea4e810d054a0104043875510021a6c6fe84f71df237d2a54c2c31bd5529e08a927f1a2652741528041293d529665d824d049651b20c1c4e5030637e2a51c69b1bed52862528098a93f041c043549d88f211d4689902d1be1526e1a68deca93321e46f3549783221df2a4ad3ad29270d246f64487890e51327c3c0a31f0d52462a78de0a91f40a46fd548d853e0a8c6fd8de71a261a6c8148df6a91706946f65489821a0bbc15184791a29060e26f84d91bea37dc0568182a90f130c6f854859bc2157c6fc548383c208340f281e31bc2378c09985970fb652061d181dea8ff062c6f6547d854a379aa3dc1931bd951de17e871b28b1062ea3b8de522aa062c0998de303de07b46fc8def07ee1ccc68e927f28f31a6c6fe547783c6378c0c992aca8eb0264a39c18f1bd951c6315840f09ce119282cc3870752416295ec63925791216242842ca8df0ea405d81de9b1f363c61e4bed97be30fc1d68c16976351bc5d883b317d951be1d883af174951b62a885470d7915762ab855d20f9306e8b18c1a97d740045ef4baf975e0ecc5f550d582064352a35c57706ed51a62b186bca8cf1d948578d6c996332b42638cb0a1bf1b0486f5465804611c2931c37724c5518e35f836f19e144f602e913ca8c3423c30c945f802a1172a2ecf7f1f320a846dc545b96922bc41308bd6a8b31ae4339845897470ebc1d88ba2a8af174495b80f6a8ab06948f55453822e4db2938c3b124e151465368e9f153d372e23c84751b95513e0d28098a89b015c04a4e418a3e3902a25c0ad015602a41ce86bb0b3d418e80090631ff5512605380a92781511e2269358a56f03a407280ad01524adaa22c39f261d4c9605680ab26493a0e0bc8e829cef05e473b54438eca51064028ef8a87f0c749874fb79f6e389aa1ec0e701ca1fb41f0474b8d6a1d2a975c0e901ce02b405592eaa877150422a5439815602a4a1bc39f073150d630086bca86700dc01a8326841f11341074e9587523a52a18c0ab015a46b2a17c5ff04ce4982a13ccb7284e342aa16c2fd0cf5462627b9188a857443468d5429896e19e2a13c4791a01) (ReplayFast.packedGroup 6 0x3c246f48027005a01fc6fe816701f2087407b8df709da13bc2758df31bf237d42c9929929da1c120b3cdfd0266378c0f68f091bd201b405082d5216a412c3b890c3210a20140b385531be618aca388d2f08ca37c42398017082e105413a828b06760cd49ae8ded0d4e344c42b80810dce37ec37b8a4ca16b1b7c09b8135197650d2825c135026613a42738df9209637ca784d49b1e11194632486510d79422e65d86df0d7a409e31b8dfa85ab4e2c81382d5064232ec17882e91bfa37ac3399246a04f4e2c16e8f0980660a524e7cd3f1be91db623c94af1a251da638b8f08877f1c0c6f281e5066603e417d817b1bda0d246f782e307de0efc6fd87eb0c7a1d6494e94e08e6b05ec0f280052221186626e82f12185146e15189c284f7189c6fd84a72169081e14f948f1bcd02263d7909910161d5422f8009011105b60c690ce81a3186422e407f8e6a1da4689816d08e6146c6fb821d040e37cc03f8de903c203cc06f84db04f605d494380931bce008c238862701a20d0a13dc7691a2605b423980df04f651d46f0427b8a3637dc26d87691a260e246f2816d08e608741038df300fe37a43b682011bde0bb419c827b0c4e239c6fa80a5139d1db603f8de905c2378c28d8df709b608749b7476982da11cc28d8df7043a081c6f9807f1bd203cc23d8df11bf6475c2a586270c76154c6fc8dfd1bc240a4a0882ef29aa4dbc6f782011bc505b628d8df702da136c39acdf9040e0a062a58df282db05b4689948b02da344c1038df30922422a13dc07f1bd2146c6fb821d05da5352068c51b1bee087403f8de9014203446f181ff04023784a6a8dee82db05b46f2851b1bee087403f8de904f60284001800d1bc607fc1008de11bde05ec39a91f684f737ec1038df304f637f431d8ded091e42d213dc51b1bee08741038df300fe37a403681e128220bbc8618759010a00148478d4282db146c6fb821d02da01fc6f481e1071207dc0fd8d131bc637bc05082ed05461da210ec107021608720b6c627040e37cc0b68d130922081c6f9851b01e611c44738419099905b631382071be601fc6f4806d03c203cc0b6937908e2239c20684191bea37c4052804321861ff42198ded1bf6182c8ce416d80fe37a4176828104f637bc3b6902702d94de61038df32217123c6fd477f814602943268dea8b67010c6f8420780fe37a43bf8de1040a37bc17681e103fe378c050851b1bee07e46f2810b040e37e403693791a2611e426c80d90ff6430c40285d901e603c488585b2a6f31dfc6f086410322422a896c475236d442e2318d2f0e06189c34c8dfca117037c04c477f8a3637dc3bf8de509b2042c8fe8d1301be37ec253944f1bd91dfe28d8df709b201fc6f4838903ee07ec6898de31bde041c42a451b9bf6422c68983891bca01fc6f482e10212422c68984a501be146c0ba80988a37422c68984a500fe37a43bf8df920524de4050800d1bc607fc1008de11bde4f7419c851a8eff1dfc1038de08eff080c6f182091bde01fc6f483392216146e3bf851aa05313948968df28a3737bc03f8de92116344c8148de7053e146a9bcd08b1a26129403f8de900da078406c903b292a4de46f0549581be51d2a2ac18f01314de68458d130712379403f8de927ba499c10093791bdd4f760f090d6a3df51546f6508ba11637bc0fd8205040237946f0926723de48a681d815ca3df37ec8458def041237e43b682051bc2080493381fb1bca040c8f792291be644b46f180a100fe37a403681e127ba0362896c4e909c237f48968df4a7bb01fc9c5c2e11bd148a68458def0402378c05082091bf208146f0876d00fe37a40f084e51f9147be23984971be2010c39a8500a25b1084216508ba11637840fc8de5020607fc6f180a1040e37e403f8de905da37ec03681e101e6037c25085150ba6154c6f984e501b21e6c1f78216a11737ec07980df211605ec25090b7a25e3792845c07f1bd20a8c03f8de903c204149e25027a116022a6a1c5531bc11db60fd82051bca05ec6f0464d8cea37d21cec48911cd09fe0848105043b37941c48d1283fb04149dc416d83f608141008de5216e378203fc1fd00fe344ca4d827e80ff07f40788cbb00fe50446fe8ded069a0a6c32693dc80ff05b40fe81f91bca040c1028def00fe03c4041875d0f92087414a93ad048237ac36b8de6843b526c0fe416d83fa03c407580e5197601040218de71be2090414b82950dc20d540b6841e83fb07f406f8dfb204e087216ad4931bdd087613f821d1bfa378406f80f105aa37cc6a18627052e00848f742d581e2092ea528643052d07f610e8dfd1bc2344ca08912d03f90876a7c80df004248a410e912d1bc1087612082491bd6092c03f8de503ee07ec6f1839d1bde0dec6f58de705aa0b0c52a41fd9bca07ec6f781fd1bf207dc6f1821d29f237f427482f1020a1db210ecde503f637bc0fb8de300fe03cc07880eb01ca092c1248deb073a0dec10e89dca25b344c03f810302f644b46fe94f9048209246f38deb0082020c3aa875d0ef21f249c586d71bdd4e2e0f094e6a25b344c0bd94f5225a0104a718de6a25b05ec03f94e9020607848968083001a4a8a896d41100d201fc0f0810329d244b48508de305e208046f7427f81e20a5406f8021212e15dc04a407f81be03c413f8de1271601fca4a82950042)))) (q (q (ReplayFast.packedGroup 6 0x1fc07c821d01ee37dc27784eb1bf2214c6fa413784fe06a419a81370066062c259413782c637cc04d803309ce37f417d813705390cd613f8dfb0c6e18f419a81631be637f427384b38136378405081eb023a0b5439e433586664eb433d41638136378419a86511bd20b5413f85b30966189c3228d1305463e1c6f5809b1bc2058c19c8def0d4e37ec259863f0c6a058c1998035003e009c016803300fe32ec2958dab07c20fac82193ba8d4f0bd46f5827f05463e1a328c4b30c97190c6fd4645896611b400f94ac8b6719142d98dee8c8b12cc0b183330136378419c8de90c9e4eb49fd45b38b66344c26a84b3004e00b403f864501ee49b417e93fa8c8b045c2a58df709b637e22d9c4b302c60ccc04d8de1006a007c013802d006601fc65d86510b6605eca7a8ded1bca37f4691864b0c8a37a419c8def05fa0fdc6d583e08ca312cc6fd8643054637a22d9c0cd01aa12cc313809b1bc20b5408e90d720764dcc6f4864f29ea37f227ccdef24da37aa259c035096611c427c94c28ac71a6c8d38dfc89f353c410e8035096611c404d8de103e6136c27c84911a2513e601a84b308e211cc04d8de105aa047427c90d7211e40ec00189b889f3058c199809b1bc205ec6f68de509f237a419c927b1bdd15861c88dea89f300cc14c44b382c60ccc04d8de105aa047400f803301ea038c26a84f909e613b414e8df91bea37dc6f481f3014a087419c8def1bda423c0ba910b01261ccc689817b1bc9058e04d8de105aa04740b184d509f213cc2768df91bea37dc0f980a5043a1cf20b1c01f221612cc6fb81631c0a344a0b1c4b31bee00d4885852b08e2026c6f0811d0a9637e40f98163207615840bd8de524fe44ba2b0c27f0c4e026c6f082d519764f246f486510c9e04e46fe8de309d24dba259d4f1043a00d488584710c4e14ac04d8de105aa047465d81f309b61cf405090bb1bc637a409c865088b74d046fd434b8696021a20ac2a30a360d2e0038282866b07cca7842a985aa0474019873d03170ccc14c41378642369209ac79308121ee43c787a904760ce415482830612457204dc2d5023a32ec0998135026e378c050809b03160cd46fe82fd05ee0bec6f78deb1bd209fc1bd806d069637cc2af8df90d4e37d469f84e10e810d2e00f809b01c20cd46fe82fb1bd212cc17b8deb082a37b411d82d5050a1584689806d04fe062c0998de301420d2c3ab876b09be136422d8df51bee146c26185b28697026c19a8dfd05fa04cc17b8de31bde37ac1bd82fb069515860c7909689670a8ca398d12882b026c19a8dfd05f637a40998de305fa37bc17b8deb06f608ec16a856086b7122c6fd434b9bd208ec16a84b2866b0cd46f48ded026a04dc019834d21160a6219ad48d04fe153c6fc84e9031601b40998de301420b5486188050ee242142a98df30c5607b69a4802a831704cc0b3cde303de0cea04dd4ef02ce37f40f6802d004e01fc04d80f701f23c246f481331bc6028416a862b09ce062c6f281e324424d2a0c5c0f9071249fca4e8d151a25059e19a809b0d3232ec03f8133026a04dc0b38def031637d419a862723c60d2c6f9418b8ce219d40c586bc869707b4016802700fe026c07b80f902ce37bc7848de90266378c16a811d09be0cec03680a103de40e406c8333213a0fac1bc8d3e866b00b4013807f013603dc07c81671bde3c246f4806d0266378c0508137026a0b5465d87030e2e1c6c35e8df903de19c46fa84e10b2603643fd85b483db026c09b8135006a32ec6fd81ed1be6123c43441ed9e1237a40f6948d1bf907b604d8dfb02ce37bc09b813519764af40f68deb0d3204d409b876883db04cc09a8137013600b4013807f01ee32ec7848de91bf64af420a80f902ce37bc0368de301420b54153818b0d7a07b438d8df903de1dcc40d85630ce237d20f6c07f08b20d2c6f6418b8e2e0d6c22c409b84fe059c6f7809b1bda0d2c0c5409b89aa3c246f4806d0266378c05082d5003e1dc48618773210a201440d81ed1bfa0cd427984eb1be637dc315809b002e5234015409b89aa038c22f884708e6026c68943358266378c78483351bd10cee2a78df8866b37d426a80a105aa01b43b9881b066a164c6fc84f9066e37ca19ac4d5096107b626a84fb09fa13dc6f98df90ac637d20b3cf091bd201b40998de301420b540f68167066a0cec26a84fb09fa13dc3b98df31bf237d440d85638b26217219dc167026e04d465d833b257a37ea2b0c7a70967431c156433b82ce0cec19a81331bc63c246f48135026e10540368cbb0ac21af433987048677059c19a81331bc6028416a81ed1e1237a40368135026e10543b9881b0676427408e8cbb1bf21e946fa85931a7e0dec6f586730d7a12cc20985631be51e966f1806d0cea1c163d28dea882b32ec20a8df909ca13846f98df50d4f19c4a3444159976157c6f986a709be37d219dc167066a04cc6f181ed1e1237a403680a1026e04d416a803501b210546fc833b09b2157c6f9433b806a04d409b81670266378c0f680a105aa3c246f4806d066a0364016802700fe135407b84151bf21eac65d8df7022e344c151833b1be6137c6fa86a70c4e3c8ca6b46a78d3219c420bc7150d790cee65d833a882b32ec26d84e51be60cee8f194c3264d0cd6013802d00fe03e410e80f709e237da0b3c1331bc6) (ReplayFast.packedGroup 6 0x26c03f81e903e637946f083891a263be4404880b210a1d7c045834b02ea0cd2242c1e91bc910266fe84f71bea13f46fc876d08260294037821d09aa09041248de71bd60b7c40c914f077f07cc0fa94c886f70ba415380a3077e532c081807500d2026c1bd82a51bda37ec6f3834d299a09046f084d5081216cc04284851be2018c2ae45b389aa01d404d803b008637c42aed297268237d426f8df288130fbc204448588e611dc81494f288131d6c3cd90d486f70efca65833304fe026ca498def07de0dec6f6834d069e0d146f094b30e6a4a8a1bdcdef1bd602a46f18ea106f622b21dfc17b29610cd6199817285ab37ec31d8dfc855317ec311420780820b9413f8d15010e37a43aa807521ba01fc1728e3b1a2a37ac7f88de883db02946fa418b832605cc2a48555246103360c581171a2637ec2788ded030607b46f482a305c2379413f809b00fe32ec10386270c7618cc31c8df309421bdc33780cd0cae11dc6f8861d1bce08dc14290990eaa4ee40bd94ab1bc20d1c8ee40cd819a37e40179490840f37ec8f48dec83db038431e829b0d320d341df8de0831713c46fd807f03da0b846fd818b1bda060c6f2827f09e2128437b85150cda177c313863b1bf237cc06681e9026d062e278807f031637a415182071a2507b66f4818b85f618f49804183823213c4a75416388321212093c7db1bc5035e0f49294819b13946f9848b205100be6f28d13019a035c04d802f003a00c40568df51bf6137c6f9863b09164ca2066c13502f6033406a809b00fe01d403b8de91be6212471582a309be00641998def1bea022c68e871b0eb60fb40b183eb0f36499c6f18379299e174c09340d79bca344c09a84d500fe03dc0c18de9031637bc06b83bf0bbe0ccc6f283ef1a2604d406a84d500fe32ec2e881ed1bc644843c0840922ba37ac33992c9068a37b206bcdef07de344c09a817b019a035c43c8dfb1bce18f43e38ff9295107b665d81ec8317379468981831bd204d465d871b0bbe062c0f6c2d11bea137c6f9864f0aba0a5a0c5c07f0e3604d49338de3024e0de4a4983ea830704d403f88491c5637b41998def0e3634741f583f90305049e06a862d0b1a049c0ae418399764bf20b1d34705a104d617d82fd1bd238ac6f7409b9976058c6f981351bc604e409d809b09ce139426f84d91bfa37e46fa8df70ce21af438a85df05a1026e04d8de105aa0474013802d00fe060c6fc82a90b6637f43bf84fd01ee062c6fb927f022e3794689817b08f9062e0c583351bc9062e0b18df303da37a4a4e85b31bfa060c6fc86350712344c39f86270136378416a806b0552062c3bf918f03e2469c6f7463583da37a419a8de5071216d61518d12866b0aa42d98dfd0efe060c6fc818b02c637cc04d8de105aa047400f81e523fa423c19a8d128b67058c6f981ed1bd218ac0c18df90552062c04d8de105aa009c016948d026e07946f28389241e344ca448df6855307b46f481631be6026c6f082d504fe0aa46fe862b29aa37bc17a8deb291a1a6c7918df70f5e202c94c9471290e37d2154c1ed1bd2026c6f082d5023a0bf417b8def1bd607c419c914a83db07b409a8de3027604e484541ed83da09fc04d8de105f237bc0f882f31bd6028c15441ed826a378c09d8035003e009c016803319760a5414b90272389062e013802d00fe03e410e80f709de37da0c1c033030637a40f682f929ba060c6f481ed05f2026c6f081f302c637cc09a8de3027604e416a811d006632ec74787831016062c39e80a3014a00446f58df508ca189c14e867706b21af20c5c03303161166313829683db37bc0b18df3023a026c6f081ed1d1e1e0c40590af030637a40f9806b05aa09fc39e94b729c907b60c18de90666026c0b185a7026a378c09d8033104e0a620c1c09b1bc207cc16a811d003e09fc0c18d1303da37f43bf908f066b05d4320809683db09fc04d8de103e6058c6f982d5036318aca468136830709fc04d8de103e6058c6f982d5054604dc3158dfd1bf61dfc04d8de105aa07cc6f6811d211e1cf40ba817b06660ce46f28def07ee449209bd221273a119209ac27f013637840f582d5014201ac19a876b218e04dc6f481831bda0ce46f78333026a06a401a801f004e00b403f84591bd606c409b8de9047607b46fe82d500fe32ec38882ad06f20f841f9870088b3026c6f08cbb00fe06a49a981ed1bfa04d40c18333026e37a419c8def08b237e413f81eb05aa028403583350ee61fbc3b5878d023a16cc38185b50b2619322d9c07f07d619d41bc89ce88b300b40138035003e00cc38d94771b560faa19ac09b1bc204dc6f48183067237bc199813503da37f40d481631be600d400f8027005a01fc27284df1bf237d438d867503630fac78b8458830704d409b8de902c637cc04d8de1004e00b403f81b11bde0cd426a84d9030603dc259d27f1a2621246f2433584fe12ca0d8c13504fe04dc6f4809b1bc221540b18df301363784013802d00fe135426c80f71bee045c93f8d131c56379209ac27f03da37f409b8de9013637840f581631be60b5408e807f05fa0bdc6f78deb06720dec09a84b30362139426c858d1bf237dc34985df21cd07b613f81631be6139c09b8de90c56026c6f081eb014201ac16a87710ee64214405948d03d9062e0b18df30136378408e8027005a)) (q (ReplayFast.packedGroup 6 0x11e46fb83350a9e049c6fc4009813601fc004947b02e500260b38de906660cec170818f1a260a8c06684e5026a07a46f2927f293a18cc20a800923c21eba09ac0cd01f2063c6898069026e0cd46fb84790269059e04d807f28f6526c0b94135a31e000c319412789ca200406680f9031e344c034846308ca11e4008927f090a204a066c0cd1be6154c0668df302ce04d46f580ab024e37dc0668df300ee01fc10380f705ee51e2103c0cd1be6049c6fb84fb28f104d60938df7026a03346f982071bd20b840c78d13054609fc03480a31f0e430c3138759036237c420c824b264e51e2125c18f1a26081c6f482a3024e37dc3ac81b11be203342418df28363010c23d949e824f03346f984ed00ee063c68982071bd20a8c13f807f04ea0dec9368deb024e189c80f8df1008606c440b87590f52020c0ac90828363092c0668df309da049c3138471081a06c46fa8135095d06ae0f28de4824f06c46fa80cd1be613b403f807704ea0dec9368deb040e37a411d813505c2063c68982a301363c8c3d390c7102a0ab41bc84b10b1a06ac0934275836237d405280cd1be613b409a8077040e37a4170818f1a260a8c13f807f07123e1c13a84f88713081c6f482e104fe06c46fa80a5031e344c03481350ee6206c0668df309da092c3138471081a12ba13ac135040e37a4170818f1a260a8c13f8069013601fc13a9039000e0ccc19c90a1071237821bdcdef03e207d4a42424b819a0d6c6f941b1819a37cc1ce8627040e03346f981b11bde04d46f482e104fe53546a141b1819a37cc276813500ee081c6f4827f00fe49b46f58dfb0916239c31394d30347154c0b3c54b1bc207cc6fc413582ce378426a80cd1be601dc0c78d1300fe53d46fe81a31bf2136c2708df71bea12248598135216d068e066828082cf53bc066c37b013601fc0d880cd0666059c6f081730a9e06342428df882cf06c4066824b1bde063c68982071bd20a8c17081671bee0cd413f865700fe07cc0f28df91bca37b4a5d81a327410566199809b00fe05d40ac915e819b059c6fb818f1a2609fc1038de905c20a8c19a80cd1bfa195c23b8df1217e130c6fa43358c560cd21bdc4df1bea059c6fb818f1a260dec23b948686f7059c6fb82071bd20b840c78d13054609fc68a8335819a37f2144c2a306720a243d5909920761d5498980050a3506c61038de905c209fc19a8dfd09ce06c219ac167019a37da0b3c457040e37a4170818f1a260a8c13f807f29120cd423c84d91bfa195c31381671bd602ac17b80f700e637841bd8877077d0dee0f886351bdd059e1038de9031e344c15182e109b209fc23c86570c4e52246fe8457066a0dec6f782fd095618d46f091d10152059a31ac1f3234e37e2255c2071bd2028c26c818f1a2611e417082a304fe0efe034918e86f7081c6f4823b014613640c78d1308f20b84151827f00d2463c26c818f1a2611e41038de905c20a8c12582830f5e42643aa851b00124782125c1f10c69081e12582fb1bfa528c10384a11bf5081e6fd824b05e60bec1038df30c86477c47384250d010a3e3dc8e3a840f092c17982fb1bfa0a3c17c8def01ea09fc0c78d13077e0dec6f387b1040e0fbc31c8de4877f063c68982a51bce0dee120922e851f063c6898df108ee0a3c12582f31bd60dec3c394d11bcd0dee0c78d1304960bcc6f582f91bde0dec6f28ded0dee17a40d181ca851f092c17d8dfd09ce0bcc6f580a305f237bc16e827f031e344c3138637051e12ac6fa84c31be2010c2078477077e484a255c4ab0d010efe31384e704fe063c6898069013601fc65d82a51bce37b49178df108ee117c402818b218607c46f0424b80ea09fc0c78d1300d201fc1258df7216637d4052863f1be60efc26f8413054a03346f38ded1bfa4a7484f8879069a0b943138def1bc207c43a2463f849637dc03a807f09da03dc0188dfb0c86122c8ef43bf849637dc03a818f1a2601fc1df8df909de03dc0668dfd0c7e11cc1038de7264a4a7231fc4ef031e344c28a94bb116d0efe1258df7013601fc0668dfd0c7e0efc0f481f31bca37840c681728c7f104c26f82e504fe02940c78d1300d222143b9424b9bf6092c204c63d28f1092e1258df300fe1a6c14b8409260118e6239912e8c6b0ccca3f8de08c6711e4a4f45b3a95637922aed417010d099615082370082527c13287a30eb9127e0209088871305d40b9427ba0fa0a5a10ec057212d085e04a89d328c9063e6fd82171bfa063c6f98493085a008ca56418f842e37f49de91ef1bee08741c48de5031e37840f2806b09b2129c24f817527624d748248df11bce11d42ae90c3100a09ec1a5455d814622d46f5829f1bd218f4952449f871237940c78de123de37dc10e93bd094e13640f2855d093e51822aed3bd031e37848f78df709b20e246f281e5043a129c00880d1093f11d46f8948b26b9085e8f794a2831f063c6fb84a5022e51d20c7c3891bca063c0f48df90abe37cca4094831be9063e04d807f1976085c6f98ded0926063ca2a8173012e038c2ad8347004621a210bc2171be2015c24f8ded031e025a10bc4d90712379410e8475081e153c6fc85d91bda0e246f2809b031e438c6f7845d07de201c3cd82168697136423a9172866b37cc6f482e100de087426a869b1bfa13dc27e8df51bf20294209876d1032) (q (ReplayFast.packedGroup 6 0x33626d81f51025026e17e928c80ff0e9c203405380a64762017c2012659004e08591d2801f1a6427b867e801b029c1d180c31e65002625b9204800b00141718def05be37ac1728dfd05c2531c6f44005819a00340178df30012001404d927e8013063c68982a3001e37a2002c00d031e033408d80131bea37940178df300123784689807f1bd200143aa877921320d6c4738627297e0572009c0091bc2063c27184e1002500166f2807f1bd200246f0818f1a2605ec066811b01aa00340178df301f2020c0f680051be2407c3139229279101fe06a80cd01c252640048de1031e344c0bd80d5019a03e4070807f27721d543ae90dd0f9204dc6f586d7019e37ba09bc0d5001a00bc6f9864b1ff1003e006818f1a26003ca3e4127891e10b206ac00d066603546f4812700123784066818f0965035619980d50012378406680f9031e344c0078de7024e49fc6f2817b26664ee2093c02f1be6026e26d94f0805f00246f080cd031e136427384e51bee49fc009cdfd005e37e2007c241019a038414b8dfb264618f40b08df2801b004c0078de9001a524c0c78d1320fe51f2006c00f1bd2004c0048de1031e344c006817502f637b46f2834922e100360048de1001a06ac00682070eaa200486e80091bc207ac6f18013001e37a4093835106b2068c6f9809b1bce38ec6f582491376416416d409b819a49fc07080dd01b6026c65d8241026a37c422c834a824f033400682070eaa43740048de103d6378c009800f1bd203e4070818f1a2601fc0938deb019e5302093c22b1389033e11c9108801b004c0078de9001a00246f080cd01f2063c68980692142001402090a91bce0ccc13f400d8012378406680f901c2063c689807f1976028c05080cf000600346f58de3010609241c8875513761de40ad946f1db24682007c013001237840c78d1304961d6c3cd8ded001e0fb41fb8294801f063c689807f02ce379c11b80cd01f20384009812704961d5484c82830666003c86e91091bd60a140048de1026e27149c181eb1bc5003e0048de102ce379c11b812704961d5484c82831bda004c06680f9031e344c034817b02b2379440983f7001d092e0b38de7046e063c6898041024e004c0048de1019a03e4071808302f637b46f2927f036218cc6f88df31bf6068c8eb8627266249ec85d4167824e00246f080cd01ba063c689809b02ce05ec6f2927f04961d540d88df105021ebc842880b055a028c0528deb280e37d2156c18f1a2603340048de102f6379493f80f9262e37e42a58df308f246343194281824e03340048de1031e344c0b3817b1bca49fc1258755036237c40318281002637b41fb817505060ccc8928dfa8503063c68981b11be2033406e80db013608d400380390c6610646f9424b8026063c68980091bc2059c6f6817b1bca0fdc09380cd01f201a465d9099001e204c0ac81eb03e6420c6f18df91bd634641c8918324dd003e05180a1001e37ac6f18d870505059e00980091bc2063c689824b07da059c3ad82810f360a566f281e521a9059e09380cd01f2063c6898083040e000c0b3428187ee37b2125c127002600246f080cd01c2063c689807f026e059c0f581f303ca378c6fc8de524fe081c3aa9099049637cca448dfd1a3a1c6c19983e721061582125c0cd001237840f28de524fe07cc6fc80130d360b542b14207819a00246f081e51bca49fc0f98df901f2063c689808b293a0a020b3c0091bc2063c7e48d12826f00246f080cd01f2063c68980a30142033c6f58de31b0e4232093c18f0b69004e093818f1a26004c15282a3040e379c1208de88027033407c818f1a2601a40048de11bde07c40b390c30f5242bc09b8de90672092c0099312826f049c0c78d13026e01046f3827f8482033413ac0e1052904de09380091bc237bc0f8818f1a2601a406680f902ce204c3aa81ed1be2038404d807f214252ac6f28879026e379a0f6c18f1a26010c0f64167824e37bc0048de1019a038406e809b01460294001800f1bd637d40b38de704864e346f8820703da1d5484c824b10f237a2125c3390505081e06680e1031e344c15182951bd107b606680f9031e344c04d807f0362020c93f85b282cf049c0048de11bde063c68982a502ce37a419c88a882cf537c093cdef024e059c6f44137819a038c09b416782ce028c6f5800d066600246f080cd031e344c0f6927f1bca0fbc88141ed9bf610249524167801237840f880cd01f203840c78d1300d2204c86187550f2a20140f681671be206c41528dfb1bce4c8c94e8df30c4e0d2a0f6c0091bc207c4066818f1a2649fc6f283ef21a9059e0048de103e2063c6898069019a03e4409875501c6037406d809b197613fc08d8ded068a0d3c09a8de7026f529c22d8df2826b090420f4127801237846f781f1019a03e40c78d13024e0a8c9e24127831e344c06680091bc205ec6f2817504ee0d746f781f101f2026c03f86e310aa53541b38de30c4e1aec18e87db0456049c2a592f10aea0dda093c18f1a260334151927f001203e46f9926508f20efc2cb81ec801353bc0b38de905c2063c68982a300121d544009099024e04d419a8285002e118209ac0090eaa200409381671bd20b840c78d13019a0a8c84c809b1bee046c26c845d002e0a0c19991551bd9049e004875502ce37a4170818f1a26) (ReplayFast.packedGroup 6 0x425c070929d093a090473c863d0c8e4eba73cce83042e39e2741d3ab00aa425c070929d0482124c1384e7980aa425c070929d093a090432493ae954309042eb827094cb29941868aa09cdf0b0438c4e678bf6347668e873c9c83058427b92349c57016c13842ab84760b9c1554e0f9de64d340414e058c120acc33d4dfd9d0636b26fdc3a1056a0b5a249c65f0bad085e24994bd0c8600dc10b80e1052d37e690a91f2998702ac6614df7814244d239fc4790e7d37d606f80f30a2937ce96b86e69be30e7c1ca4def83d207cc766427584ea02526f6ca5f0b4a296a6f5ce7914f62b9e12d825d15cd37a60a381d69bcf3f8c9b88f98810700fc081817d0105379605182df2185378e693913f1df1378615a89cc9bb309742da4da58dba16ec2f34d87897a48124c7c1a9131d36063a384450cd935ce33691c687030a9c1c04d718d424d9a6acd27117f535160fd93e49a8704543b74d3fa3b600e43048d3c9a634fa454c498f931e0fc2697c44505510f9e17e83e68ff71fec1f84d23a12a2df268ec68f2409344e031861d22d132ee07d92c0994b045ca504c8587564c22637c2a70cf5310e55d85a5159530161d6837e9807399c44a8ecc92c73efc34d8fc28dd71b3c1d987dd0dd6169c42c92330fbe258a174c2ed05d23e2a5f6c25521ed2ec65d88bec97a31734940485d83c62172429c1f510a504ce19081328b7b078c2de4b238d863902521c3a71ded2046152881093a7028c9ef41ad83de06b24e7c3a726bd26e626c912c850b174c14249a9859a41aa029c19b00a505b60fc816c92f718149e148b781f64eca45ac03d27a9180e36f8602915b01d47f84025806200921a7c4a3069d22a604f8e0e838307fc0e042cb84860b2a091c475024522161d18f328b8b149c2e240478d92011a43dc1092405009600e802484631cbc11848798172360227dc6790cfe13ec652487780be41b242ec0fd042921561118400908b0b14422485385e2447a424c39101be03849548dff025a51ba423c20124d91cde3598736906f21ec7e7481b888a132a14dc2f90535202694887fba1f241ba3f7c22b08151b46368897a8f730bec43c47b190160d2a129c29104a51eae09f8fea8f4b17e493047a38be63f6a3c8d1cf013642f23c0cf491de205ec6dd477f897210fc268477189e214523b6c7a70ed31d8c3d6474b833e02623a2c4bd0cfe19f435b870f0b31172e2e586911ba117262e284bf01ee172494247418d16481239ec67f0cf21cd617b86988e671a140f6472d8a82158238bc0a321c11c16030943a8def0af412946f18a824592353ce6f12a909ee1b0836305f209ea34fcf311dae05ec6c946818ba62c8a16ac7970cf60eac16a46718b8e1936293924a8c971d9c059464584c220ec83894210c1d18e62f8869f25d219ea31ac1590d6e495a2cad3e915150e167c2829f1f5d0db61b7857906d9046e08d86fb0d86193417e82090e3618e432283a703be04b405484fd070a0b448dd84d121da45941b4840a870b1b0436190790ade15cc2b084d28237193431a82fd04121c6c31c811b07d60e3c8d386df0c95046e17e82090e3618e432283a703be04b41e092a90c9a18d408d91a723f24b241a8854b0e95046e17e82090e3618e432283a703be04b41e092a90b6e165c2ca864d0c6a06a405483ab0d06169c8d391f90c764af418a831f0ca219c42bc819b02b20a9c08d84ff0d4e12b4378868107091bc660285a518251a9e34083850d2b300c2d28c108d034aec3f14671a2ca388a328c1510a823c2a326c2fd04121c6c31c8645074e077c09683ab0d06006c968864d05a219c40a985690ca119c62bb9339099d193632283a703be193432286578e5e4052322c2fd04121c6c31c83e7074606f40dc81df0c5a191400d856702a60bf438d820907ce18e40de85730c59194600c898507ca2622326c5731e49191632291a68c9747e46ac464585fa082438d863907ce06f43168d1d0746077c1c881b9063a02a43008d3d0cfe41e42698061252e0a4486c82528c8313648fe463f83ca085231cc1db27824e4a31ac71b04120bf427e91bd24da02a49e091c08b7b05f494745b586323dba2d9c63d1051158e34a871c8ac3018470084548abb040401e86f1226513e605782c5131912ce0f28d30896345d439044ab875a0ecc612448b88ee1572242c4e124ed118631984d90df1116e0ed805903b1116602f805b03b9115e03482a305c2428220ac1311bb1102634184ac877f458c5f2439d8cfe131c16c43898b7a4a121bdc037057e0bdc167435b8c1205621acc359054a0a7c6b943599ae20a8c794434f8336514a1a2c055012d0cee15a83a105b104ce72b89a7078204cc95283668673113c2a142d5854e0df2142c2d5050a42f219ac3a903b10b5636382d4850b1b1c14282d5990a1b1c5c386c715861a84376885920e23bb459a856718de351409f814114860ab61148982852b0e8c1ca42858d921b2c34586930d2226a45e88c81134a16fc39391cf07be48da141c0ad09ea4a2a140c50f09a509fe7758e8b02f236d2125c31d188509268e6867a846f1cbc1d3924c840f1cb420141ed8be620da09ac075026906ae34189cc83470c44998418fa7ae21ac1558791035d059e0a3898282c30ad433f4159897a19fa09bc0391ffe414a06ac0c3089e1342067c3a327b1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ac03b807500e600a440d835904aa481c1388d4f059a410c4d387db0a4e49942d382d12376124c1c28367062a0ff49c0892f0dda1b2442c8df320e223bc19743fd922a246c6bc8910870b0eac37a88a71aa10d662c080eb00ee01d40398071004e0e1469a835900fe0eac1e683c10fb6149c93285a71aa205dc0be8c84870b160439480ef01d601dc03a807300e22a841fe835907f20d9c35d86b9063a497c932858d05a21cf4313929b19460e1476f8d9b0c830434320481b8b020e9c00d802702a63f2c362807700ea01cc038802904d6232c7b98d351036101c1b387290d764994168849b0995206e0d4858101d601dc039802707560f341e087db11de149c869926511c60b4440d4d3580ea01c469a82a5053e34da6a8c89b0fba227a6a7c581074a006c01492070e0134d603a80711cd60a8c69a48cb8616232a1fec07700ea01c41fe9389053e362a331c6c322b115d600c807700e6198c36285a70aea15944b985271a87168c4ba4c859aa20a7c6a747f984d63dca2c0c581061e1fe24b7c1a9180925ae1d18ea6918b42643aa851a9167136422e4581803222cc2c085751189160e1618ffa8b031604372858306ed257641d9071284220fa2c1c5770ff200642c1491f8752031c16d40c981920212377c7271f651606377895d0b02247c44845818aee16024b3c8bd270925762c089398ade2382377c1750b02009c00d891f02a615bc377491f8ad21602457c07700ea01cc39b92648b0324e44798027003616044b9891f02a516063fc88f90b02261400c85670ada4d944ae88af124524e62c089850ff2083400c895d1272248a4aec07500e632141ae493991f222be7238255115d247e2b988e091e701cc03881a71c8a223a2c0c5750b0215e444745818ff200642c08583861e22ca2c0c5810b061bba457c07500e24a0a3fcc95d0ff215d44b547f991e6350c4b387f900ea01cc03888af25f2362442c885704aa41c480190ef127235bc48f835d109e0eac6ba896e9adf39644794d439a861fe403a8071236a22ba6a1c01b0052197c45782710ff22a8603a80711b1125362f98f7890a34e9c35b924a8ff325742ba946a881301dc03a84091b9d1ec635d8e8f0e330af41cd464980c23e922ffc2b524a20e6435786b9063a0824380912724690e4e35e8393277d15f69b593f286a30d446ed894d1fe5137633c867f05ee4efa1a8c57d1b96374a13ac31b06322d2210bc5ff048218820adceb51d8d034e0548d6e81a34f8c585408f8586386a02ac07100aa090486f808f012a09d406d80e1253a034410b86491cf210649aa40d181a2023c0d2834481a309040478055012a038494e80d10c7a09d41a2816b01a6350c7a3805504d60b0419980511dde483471640d3811e015404a80e1253a034431e834503363a32068c08f068a066c0ad808f00a20d1406881a51c4d034638c815b01a2034c02a808f012a038494e8071068a036c1208275154218dc0ba833301f2350c86f809f0f6239847b0811f09ba42a40f883511e991ec638c815b01a201ac02a808f048209d404a80e1253a2a8491580d3066603e40f28d851d463a4c26e80491cde02d238cc15b01a201540478095068a090413a8333022e350c0288e371eba066c74e8e6f2419056e0478345034a0154047809501c24a7412082751542014408b922b02b638a402a808f012a038494e8071068a036c12082751542437c6a180f9022e0ccc31b80d3245603440ad819b02ea027c38c8e631ed2047c27390a906a23bda38cc09f011e0d146a181750482015413a8333012a045c07c80510e32139c7378e3c8e330794854811f1d15056e0688055011e0254070929d068a090413a86271a8601440ad87190696201c81d819b06660014428869b1c2d1c660ad808f00a20d140d28e2482b70904047805504ea0d146a1809501f2038494e862701a6034426c8aa10c6e1b840ba833321be027c0ad819b034a1c6472f811f215207c40f98f4b263a3d5a38cc4d903ca42a408f8e8482b70d2c3d888030c161d8c80e82c123e5034602a808f012a038494e824104ea2a840ad80d10c4e045c02882710c16187438c8f151c1a3c0c3d8c04908ea103c1a587f908651c6602a808f012a0d140d280d1022e1a6c775415b811e0d1406881a51dd1034e02a808f068a090413a83331a860144069871905821ec40c8815a8f630b9471c8f61241a066c751415b85ca3c32069c71901a60154047809501c24a741a2824104ea2a8431381750666045c6a1805105823bc41728e3d1bf2066c1388e690c3a047c7ac87b102b537e60478051068a350c02a8095022e090413a8333058238f4070929d0c4e066c19982710c3a37e490688511c6a1ec63d887829bf3001474c8df9069538f67b48e3d033648347574ef185ca3bc21a8c35102c93bc604783450322069477840d180aa023c120827502d60d12008d4610022034277bc1e503e23d3a708c09f014a3842766c0a11df5092e1258295852a1f6a741c4d70a1243f405846479ffe150a14bc40f1d9905965ba9354811f12741208647011e3a0c73c824100aa01c43c3829702ca09c4073923d275d3a0e04786471d061e1c1209293093a06949a793ae9d07023c7414ecd80de139c860408f8c8e023c8f84e8f8a5e14b401c4e83893a090473cc05504e217e49d7464780aa) (ReplayFast.packedGroup 6 0x11c36d86c30d7a25d437e84b10e4203cc102927c92eb011c4b986c30a861b6c8b3898b12fa26044c491e324460eac4ab897493171b6c36183a912fa26044c491e324461bd488383e093131b6c9ff8471244603d407983e0930b091c6d149818aca25f69568f1092f331542d08c5c92eb318c60f8c59261628da4b9c567008d259e5b78e7316d9255e36185430d7a10ac2f8860d108220b43ea885f0dda2fe45b790ef04c22c7a4a9c2c714b11bd61008f34808f011c37a87b1878e1ca498d86af0d5237c48408f050e3e290c4a3401980321ec2323c0190c8d251e00c8cc281a70064069457d803215f24a0c0191d1d059600c8164927b006469f4877803221da27dc01909f51e4600c87908b9300642e448478032211a328c0190ca10a0e00c8282882b006420a493980324c0a282c0190a0924d600c9066801b0064006492f803242ca20fc019083d24a600c938c8137006404d4137803204da492c0191d29248e00c91c49237006491e49158032515a488c0191b55241e00c93d091fb006487448f980323d4a479c01926d523be00c90b0910b006444245c580321712471c0191e75238600c929691b7006496748d780324312465c01920f122f600c91da9173006488e48af8032377a453c0191e2d227e00c8e70913700647ea4899803249b2449c0192439088600c8220911f006490c48898032483a07bc01901ed00e600c80388e4b00647ff46f59112011c37a86bf0e49222644788889123181c7d5488f8d7e011c392c725263522260238f5f1112168c2d28c4e911709fc91a48898032011c7af87270b7e473c72483ab07b20f6c2d18979183a31545dc90791d4a17ba023c671008d218600c80c713064e8c9c390b103b9213e15389ae906b3fec6028827854e206e0d486348ff3171c95f47ef833a077a353c3ad0d960c6487987531afa04fc0d4830d041a0cd458e4595817a4bfa2c3c59516a1155e2ab93be8a6718049ad4047808e14cc2b88fe7188d0b5634582d48a67011c38385a318a22d9c58c85a5189e09842c38a3302821a9c29947078d7e1c9480c4047808e1bd66248c4b16ca4fa45524575861e2aaa023c6c50aea168c62a80470a67314c34585a50de9011e29980468deb42f462745338a66019a023cb670632011a362c5a318a117fe00c87ef0af916065f885758b462fca249c3a10bfd112615a8eb902c11026229930d0a8510161d189ab214d0d761ae839124ad0ff627e90fe86bb12f40ac867d0c02469a1acc0191d1e4e5c01c433d8d7a09fe00c915083570c3452c40ef8d1626ca076c5bb2159037615381aa80ef1a2c97d4075a02e492a039c1b91bd101c699d81de803301c42b8801880e300642b585748053140c13f401b881e10c200cc01b003215a449c88b8804f169c6d3401ba3aa0066014898500e2112419e8029003201cc0ba8581004e006c1b98153045e23ca038c33d005200640ba91608033006401480731246400442c907100e2235c76588f880e300a42b380ef01ba01c428a844d274501c6014801912fa01cc491900110b220ec365866f00e2095480889550be224a44c0407180ea01c47b9407380520cf41ac80190b0201dc039851f24ca169c07683ab079a1f744c440ed867a006401486e301da24f4039835900ee159c224851f24ca01d41ae8367062a1ae447c83fd117a16844ba43fd8b4e147c00c80291312102489193f91dfe09544be813f0a861c1c3104359803205d44b986e301da24f42c58359239e262447c86c7070b05048394359803216041d583cd13121f742d383fd1a850cf6014888f0ae60cf401484490b4a25ca19ec0290ada223a076c58100ea01cc18e83c106cd00a62b4802881d70a7c65440298ade11241ac802901da03ac427937e81d7160422480ef01d60cf42e881bd1cae4dfa19ec449067a4dfa076c0ed0ade11242d28967133d03b62b78449125e15bc1ac900110c220d4076820d0892169c2ee869b095903b62b784490052168491c85a5131500a62c08359044e15bc2249343080a0e141ac858100ea01cc49c899f128241bc42c907101da1f744cb83ab124a0d741ff802911fa247c18c8eed11b503b649c8359070a267c24980ed12490cf62c0807700ea01cc19e44938b0201dc03a80730b4e0cf645786e324ca0fdc19e43fd80ee01cc72640ed8ade11242d3807700e616a407683b3128e149c362856481db15bc22485a90b4e03b4075838506660fac202835900ee01d403883e50d060ff44a392331d12070c6e7895304fa241c73b8d9487fb15bc22484050b52400442b87cf0b4e03b4075838506660fac365835900e20c6c1a084931bfa070c744923307f9124e1ac8333258e1602202c58106b2089c20283ff092508f613e823c8927266444d80270036054c0148915028234d2202c3850b020d6403a807300e2101449a835d07f600a46c4440592ae275407680eb00ea01c419983b307d63e341518dac870b15bc22488e112cd0d662c083a701d6009c00d83590aee3f2c0a98373114e226c4488889070a227c45e84050fb500a600d80291a9e09aa1fec07700ea4abc1d989a50dbe401a1c2c07700e6168c44993690a4e222c95789971132169c41343598aee009c00d815306b2128403a8071003600a44c187f886b316041d3801b004e054c0ef856f1f961b1422480ef01da)) (q (ReplayFast.packedGroup 6 0xf7407b43d387a60f5407b43558d760d542b2475387520b62375c2d31c560b5a344c5a30b4a301a343c4390995163e2dc84bf0b31161e1eb896a89730a449a2440589fa24921e5ce1506ff052c01c4257879603da0fdc3a1271d009e2948934803307ec00c8257031e009c1bf8ec90ace255c4be437f8ace12e42d089571631009e1bf84bd2472009c202437f89563b241bf44ab96ca168c5b3437f962e098e2d18b188033063c00c825704c60ad486d82552122259a1bec56d06e5098e4ce82b5136602fc1314257977607ec0c78019005e266442c907116d6095c7eb8b1c84af00bc4cc897f056a02fc12b8c611366098e346868f11ae03dc0da943684af215c801885f0e9a1b3477285a709fe33dc44086eb18a107ee017858f18c9068e28288a716450066255837f06fa00bc0c7801903462d6c7648b09056a424412a90da834741bc42b90031a3e375c274868307621f3c72a81fb1c8e098c92a8f4527d2095c4bb81f3034507ee2c3830d15b100660de83a320de00645ad8ec9161207ec1d582b5073107ee837885720060f946ba86831366308200cc857200606f401283a31a3e169c92486bb20ae244c0fd845b0031098e837885720060ec49b087cf10b241c4848878924aa1fec13183110b4605dc783458793662db2255c37f06fa063c60f83b1095631242c38c5110fa169c3ee4587831e12ac62485178b42159c62c44ab8b4a168c62c908718a10dfe1be802f18ca2dc48498e47067e2c821becbbb005e2efc1be8aeb1d922d1a1becb470683424419fc255123d0ab6260867885130ea48f3418f855a063c6318bbd005e31a45b78bf9067e315414487cb13010a261d9900321a21f5c2d3828906fd0cfe2d0856718b90a260d48516831f0ab4017828906fa12ac2c3858f07660c6c365899925b21f7442c88570d12169c3ef87cf27ae21ac1a0833f035207bc092823b031d163e5b893e9155d161e5508bbe89570e9c0178c6517762dac1d987531b861f740d4813f0b4e076428b822f18a2168462c437d8b0e2fda144c2ad005e12ac144899910b2215c3ef87cf0d0e24fc365831b06fe0df41a0833f03520b9c0f58125047626243ee85a7031f145c3ee837f0b1e2d9c764818e93131b2c5b88c2521e6424c6be813f1642083419a493f933221643ef8bbf168e26247648dc3208e0834575813f03520cd2343c99910ae1f3c80184ab127e2e745a88bfb17ce0f948488f450fba35d46be86871d591bae2d48c588b031cbc117807e855b0ab45fc8bbd005e31a41d986cf1896160462a89a50fca267a2c0c5a318950ab64d5802f055a31346248bb716ca0ecc837875321223b246e192d90fba21640f7858f04ae048434487df031d0ab64d589e10b021bac15648278fbe21ac41393d68c6b0a9c31a49e193c226ac1568aa1968e4fe453f49e193560ab45dd83b31aba318436283e513ab1a0c6c342ad805e31945df8b710d960c6c8799093027e05042d28b2114760ab462f49ab805e2fdc5f88b9d16a22fec36783171d9243cc57c85a5027e05045fa89830452287a4d2c8730e1235d43418d8718cd267e43581a90b4a4c6462e498b8c0205622c0c02f131616044d283b3133e31324d2c6cb0dce21643ef802f06fe26946268c45132f163c4cb49a586361b2c37388590fbe0df4153802f133e4b6434185a31aba4fec629499f8b46315a4ccc6e920de1b2c5df498b976e168c5dc4989977e2ef43fd8ba890d31a3434780f6895721a42558ba88967010425944ab90d212ac5f348699ab20eb49388bbe8847108c43449858d8640524c0d2e715591a9636c86a492f3147c49a497389fe4faa09ec13d067200e246cc6d9131522462e680f6808f0f34a1e88f2805f011c0178723874e1b0c97645638db617342b1407180e20772258c72314dd00be023856b112200bc60f8c231612424c5ad402f808e00bc448897312ae2364258897892af12f47ec48d9861a2c72448d0cb005d20e613085b48e47098452c402f805e15ac023402f808e25cc017898712fe4b4c47d83a921262362017c0470ada00ba353c4bd0e8100be023851f005d12e65b49093163500be4b98047005e1a9c25c814b027e15042e38957130112e636185430856171c4bc85c70db612c444883a90c021af489d82030b8e497a258c6ed10b225f43228b1b0b422c62017c4b1005e1b744b980470d86147c3538e15107204fc0a5854112ae45f44c080470296147c70a802f0dba1b0c8fd84b9117a00e449a907d06ee1c8a4c0c97912fa424c8948af892fb3cf45b449578752031c9d18df5219e076c33887da9073147c70a9053117a1b0c35e85f10a8610ac4ab860d0752031c41c882d03ba434442f81a90dda2fe45b789758632213c1c1489180ce316c2d08c528d4f2fdc6318c1f16d60c646db8255061a247c58e402f805e12c62b6804685132fdc6318c1f17761a9c5b5402f808e1b6c28f80470d8600bc0a58151051200e483e887706e204fc33784b08e4704fc33284b1a5e651745458a6f22522ab2144c6c328662242017c371008e1b0c2a186db22ce26144ba86b905121bf438e84b10e4208146a2802f0aca4ffc99581630c9e3dcc72289e0851325cc02386db0a8625f44c089890c4e266439181630c9e468c7778f991f820a246dc49998dea0f8417e82f927f9262e345872292eb) (q (ReplayFast.packedGroup 6 0x2af697190410d5e1aac55e4af7a1262bda224c6831365058625e816108921adc1ae4abd856a1b4c72080bf817e235a3d1cc810f462af274ec6ab1ab93a662908d5da74e492c341919498df41bc42c87df25b24f5c3418c6e96f32de46ae8b528e3b0c8c37b43d58e4e0f7c36e86910e3a4c842e083d49d2b180449143e181de0f82749c2a722f13a3e1868adc9d1b3b9423a862e9d17424c59e46f78c121bda430c3a910c11cfe151873e84a7181412944678c0e119a6a2c6071a8904f629e813c8bff0e942ff436b82960daa1acd2ef06b10d761ae92389d1307ac766473f89b21cfa733c0f51ccd3a0e3948d589ba31b6c6e84e798536199c9e94e778d863caa738c68b21792f2e3658bca9cdf1b0c8204b698ad22da26d9d2db1b652df68498b7c9cd7299c567909314f50936126867a9cd34b2c29089229cc70e8c7674e6182de09ea72fc1011d05393ea1882a912ce1102602c29106cd24fe35b8c050a8511062298441127d393600f815100e1069e1b48227034d15162a285ee84a70c7c129428d851a31aa0d3c16b034d39261e693f29c8b08bc3978e3f874e102a71ec3a70d824bb2559cab30b462af271cca6d1c6f0c345284e35a5b238a606e93d68b93273c1d485c905620b4a612c57306e50e864538c24873b0e8415a839c882f12f49d38159056600e44a0859f249604e420b4e17a85632ea3d0c5670e610b9e17387a09c23080c07b4e0d8a4e1372488c6df122137fe15487470dca126c3364b1385660e72532cb1314c937f645784d28a571b748c0852b06cd37e634589cc9be7420c6f4d0c905552c4e1878b129bbf12dc07b4ddb887e382246cd3f127762362348c6930d2203da580cae916061e8c58046978e520f3c34b4dd38d960c6c9584b1386162c4a6e5c4bd24ae167435b870f274d36b635b86789b0336041544217853231fc10b4d919e5e3b540bd8d9087c31c9c34593fb00ee1bbc15883e09b57232c2674da98a22228a6c7c4510c45326e6c78c9a87c3170c1f0452b8a56156487187208c670104319437b84fe0dec01c42ad98ca02ac13f82ad0071369e27e873c97b7128424d9054975f16946074ba397b62e8c5d74d9ba62212f439e4d95887e00e26c5c5a70d0621426a3c0df017a417c26784bd1bfd300e95681d88bbf177c2f4820b1195225660188951a8d2fa63048be89aef38fc2684be984fe2fa40558c649adf35dc6b78f3e98bf06f429684c10b3d0fa607a83e898771aec62f4c138c0e0dee1bd8d4497b7304c61d83ad17b5353e07080e30d312fa613f867301ce353a233c2bb1a89108621084670e792e7e5f483af07622e7a6c2c67f05ee19e26b7c4771e81244e238932711ce03d44894d618c7a19ea6acc6db0d223fba6a8c2bf18d5353e3038c65206e1a626a2c4bb0cfd350e6dc8f4702f63bba558cab30b522ac269fc99d1a6919767aa827e8acb061c2b245058dbe141432e4d37898e19dc16b4c03980605f40bd8e4e9a6b18040134d15a8da1962013cda9004e00e2661c60116450d4626588e706a1328e00c8aac990b13b428a4895912a358263fd3ad0b66273223cc4791b2531c6a6d913101f638a223ccf9108f23e52635c00f0cf50bde17b82be98cb19ec33e80ad04fd228e0308454906f20dc45193b51b6931866dc8fdf08f23f4a62fc6b90851228e45184751b5d316e07a90cc899b02b42664363a5260d8a49fc91b127d20ae41586e898af088422d4c5395da16945784b9d973a196a627c20f089a50bc1348646989b01446c94c4784aa391a5dbc65f176d2f9e5f38c6b18fd311656d85a515bd30de5a985a516a92a6e7658a9a984b17e45914a7194ea16945384a99953a169454c4c219d962a6260ec4a10cdd301e2b4866e980b05440a5891a91c34e8c470919091233a7ca28825b15ad173e2e7889097eb424c5764ac7a8962b1a1aac6b506a9011e1e38046908b03ec422494582162fd244fc5fd113d14fe32f8944826314fc0984449874211225e8c6db17a1267e0178c6487bf1c9c1ef45fd8bfa267a328c0a11c2114f6291905286d714f4328420786d6081a3a1c069214101b6036874288af041422b4bff85fa51622d8c1ef0b61172629385c888c311e4230448b8086122a5fec1092971004e0f480128f8f04143e342ef85de34525fac1e927c123e679688f897e711bc89c4065818601925f8cc790b4a324a5ebcbc50b4a2f5a59bd069166d2f365fe85a117fd2f065e68bc097cf31ac63848f38f2e17344794bbf845e4d1c09693c0866b053c19a4bb98b4a2b125dbc9451ee23d925d4cb8b0b4a2de20bfca5b061a2a620aac15502fd2e7609f896896eb45249db4b47a09e2cbe1009126964306e401c4b1da1de39645d241bf837e2c742ce86bb232d2c760df859e935726ac5e24b1b986e16946154ac78746229c82b49458dbe251200cc6e500312ade1b9823692f31b0c4bc4aab8d8e1c22550c6cb062e4b924f0c78924aa05dc70549ab8b462f3a0cbc19721e926961d492428d031a04597499f887e187a4ccd2a505a5262602d805f03bd260601c891b16e925f6226861e826304c48b2461b8c3605924bbcac70b4a2ada1f9c3f32325259e36085fb23510926952824887cf08041f3493f917a34f21efc6dd07be170c390426f806e008c13749139dba19f243ec3a703bd0f7675d8a7287ab) (ReplayFast.packedGroup 6 0x8bc1158047039e134426984b71df9082e2768dbc832f1b940cb80470afe0dcc7224197874e011c1f5944900fe1b94305856d0ad2147c00c820b046210f44538b4f1986065c1e183cf18d643b438281d8879f1ac413f83cf263d08c62b4856d02ae0d740a5827f0dce08c466188a709762fca118c3511a9e1dc2105c07f008e1b0c1d386ed10b220ec305851f0dca082c215860d0be217cc11886df1986137499784bd098e15040384231874e15a42b686651b3615040ef81d926564ab444a8a450b4228fa105c07f008e1b0c1d387010ad2182c00c851f0ada0faca2486e502ae04fc0a5827f06f60d74118907720aa134c26583d1039212dc1a886df12f64a8407b8c650d060f9425683ab0b4e082c2a98373106d0d463328350846337d421081c9046110861d381db20ba0ae21aec35d01251016234842087d705447f643d195ee320469d85a1170d0f3e361814b02a209fc63582bd071a0616392833c80ff1c8c0234073a5720e9c3948d9920861abc039905b2036031c4c193c1025a101c95493a70e36492a039c729074e0f1c8408f0f1e0a101438f404780e61ca41d386e50c16011c113822b259a0dcc3808cf10afa158c333404780e61ca41d387010dca102c1b9807f078e50f41e883cf030a0fac02385cd817a1fba1f5c5cd26222f440e08cb4830b0e9c394840b20ba223c0c285cf17a232d20cbd16f180501fe039872900fd01ce1f58073032e1b9430586f68f2f199c67846f7874e089c966821f0b16031c4d7891f05660ac413884471bf90ff63d5887687d701cc06393c107d643b44d743eb80e61b940cb860b018e260c16083ed07d60ff42e1c66f0b67126c25093a287fb05d40ce8f471f8238b40cd81e71aaa00f46dc43eb9306031c9e0812d05820e9c1f6933522ca054c95693a506e6162c86d89cf270e4e8c01d82b1125e07842508f471a86355471643b9990216945be8b2c86bb045c83b4073832e0e9c372860b06ba01cc11392cd0b16053435586070c123b64442844716050536372822706e608ac10f826d074e06fc1fe88d10a1a20a433393d319e23f847358ed9233605cc9fb407386ba182c13681970dca01cc35b86ab0c02003492c83f30cce0eac73c8f7f1cd6056c3ee85a907b901ce039899d25d501ce1ae83b900e60e9c0da8f9d07d501ce1d383b9029a065c1ae81bf0c1609b42e1850d017a41740ef80730dce1a0c0ce8401075621241c783e51a8a39ac01c8ae70dee16cc7bf46e7859e1b9c33d45c386ba0ee41d3814d0b86038405e8d4f18d601cc16786e7857a00e22e1c1970dda0e9c1dc814d06ba06fc4688683105215dc30586e50cce09b40cb80951ee6217c417860b1cd612b4558919b0b4616943d143b986ba1b940cb83a70c160dcc2c583eb0772199c28680bd20ba21e40ef81b902a5143643488d0877309b47bf83b902b50fae1e2840087733d1c1d381bf07fa3f842ec8fdf0a2222bc25188d107860bec0b9919886bb065c3f6835d125a2adc300850c86bb1fb40cb83a70772416c304860106ba05341bd814703b206ec286414d829a3fb21dcc7ed1826065c30585c30772170462d83eb0dcd0ee61dc87970fda304c3058197074e170c9d3868d0b8221a437382031f3a10022e0c4bd017a21f47118da9099d0ee60cb8be30dd2217c41788590fbe0fb430585c3097a4e9c0ac873d0d0613f415384f10b3a41540d4842b0b82424c9138b0107711e5e3f686e506e61e5c200400d874e1ae498786090c0e003444290091605129626884cb094a4caa581c6090c0e1ae46f8800d0cee1342468c67b0cf20aec6ef43fd8ba2439ca1441bf897a4e9c91c81bd037e0ff21dccaff11a22ba44698b0707722c0a55bc6b7097a492c92b81c51c46133c24a85e4925b08ac10f81970b86211e25e93a702b221a44a388fd0e7a16740e289c08f2f065c3cb835d20b51e5e1f585c3097a0564876859c8dcf12f49d386e710d21cf21aec1970c02143435b84bd24ae454c0dd835d018609fa2e1c5c3186e31d46378bc08dcf12f40db859c8a1b14342e1d0930d0117060338ba88a1b31d474b8b7917810ae6262867f1b0a19e415c84f110d21a621aed307278204b48b282319c461f6a0cbc1970c1624b439783a70e021aa411885c10b860d7407080bd0a2641dc9a38bbf1b5601848b284bb0b0a11521aec0470d221e5a118c92d110208c42868906832f1b940cb835c896708bc06393c1040624b42cb89af0b020bd46d54197818e1cbc82d822f27822efc4c1901b157a348c39783a724964aa40cb8ab686bb0d74372872f074e1c04305826d045e174c20583730b0a06940c9866f1996333465b8cd904ba12ca1aecd5b0dce217c3a6872f0dca211c80b85a71b3a30941d5835c984b309411b4d9d8e5e416c691c3eb0b010d763ee835d1a450fae10483eb05ea50b2423c72f20b608bc1d38881046213fc286869d0d06160433d8679108e13140ed47ab806e36722d5c69103f5141e87887ab208d0ee6837885720061b1c2d58d791efa36fc0fa850707721f0a640ce8b171d2d3e640888482e74ab40b9832513292bde57b8b4e91371a44a14409b98b6026c44d867a9d470f946e9cd8b0fb91ede215861085571b2c37488570f9e21643ef8d3b075a14e47fd8dd31afa0aac0bb81090f6e1e6c31f4e9f84aa09e2640c2bd11f1)))) (q (q (ReplayFast.packedGroup 6 0x39ec5bb425b84b612c20f6c51f037f1b0c70a8e948053497415c8bd90a22206c5f283bf176606fc57a8b4d0b4a2f241e88985088600a45cf41bf97b2320415c842b10362f9439981bf17ba12f48c884ff03da2f8490284f1018e14441df8bb30ad215b44c28dbd0e5a4c1a40dcbd9126e16945e48723055a108215cc67124ba12f49c385111c4602f40619055126e149c8a989570c020ae20dfc67110362ecc1df9087037d206e33884bd235a17ec3608657037e149c92b88750dbe06ec35e929f064d1c363518e930c710efe1f683bf17ca2e9c38685a70c991c363998b4d0632451c38682a710de1f7c40d92f4990316945e44bd3a35a399c944477f9f4239da1e5c0c70efe1484627942f07951f0639792428e671a0c3428d8717c1110e215844d1f022f721e8c0af0856110c22684c7177a2f7428187330f822f8415391b88053159c5ec83a715ea24dc115821f005202bc0e781570856110c2268bbd17ba1c8c2818be50e661f045f082a70c021e8a014c56717b21b0c113821f14362f4c0ee92ad267e150c221902d177a0f4438083ff00512f4e0e1856717b216845e9852124ad31be1d482da98cb19c44ab428d81fe3792124d2a5051a0922630d14524e9219626b886498bf0e3c92f4c5b8ef22004272945f0a0130e6021808526ea040c79b42d985620b6261bd1431b7930be7138d2108ee3892614c06900de36c2613ce871a7211dc7424c258dfa4c1c0ee81f7273d01960a88064980713c434c4625889a18925fad40513fd2fa67c884e51f2d227e187830d14c1059e2fe8167113d2f8e95292930729227e99e803904d2227a5e8c45105512efe37188bd1cc200e25d4c4f10e791b3625e92448bab3b942ea86cc974717ec6354b9f827e4c1a5bec5210d863aac76d4b7980c600e259ec5fb274d13ee27984fa8c2f185c49f4b0784820922581c61f0c42018c0b24b018c022bde68b8d6095cf10fc22888bc812b19ac04a945c956f09745684ab38856388a558cac90b4a2ae212dc25d04b62b62522c25d283528fe55985a1206927d675e8ae287bb0f7475d825b15b9211e42389f493f715248d749f593b209744f7420787820e7c10349cf82a219242a1497b8b46322a1dbcc970b4a31f21dac3b5076e4e42223c4470186388a2e1cc13074e12f401080c31b0a388c26786b70b8617949254405880a12ec214492d8c0211bc25d892c92af366c92b81bb17d124b621e84289207038405e84bd1b55236625d9386915f2e342d28b7a913730b42d28c3891230c74369488f863a0f5c3694065889e019243ad24b097a100a424c90b0b42240a423c2611fb920d64fc85a513f520a659e85a5165911a661784688fdf182c44847a390d219ea3b8c2b306b11d16028876f022e134a018c0c11c99007600e803108aa4d623a0c2cf00711c3e1e088748d0f12ec34345c388aa228c7f643b988aa4d5a1bdc0c31b050aae0618d7e81a3034448f83a9018e0aac3058741077217ac2f193d920361f1493a924b06f50ee606383a9266a1b0c2bd8ca10e1d034615585670dca011c3a083750556182c2e1866f24ba182c1368f7f0772168c7d880d08e8315cc155471f8566436a38ac86900111c3e26986f78e5a077a2e1c56f055515f662f8c128807369c33c4371897600e2155c0470dca182c201837105560ea4793891f0f8a1eac2be866f0b1633c49f7851f0e62385436d8247007115f6063857d097a388c24a91908afb247c3e280c70ad20ea493a837b9bf601c2156c4bd27de035491d87311b961d1438781bb05660ab2155c2ab0d8615f4965852112ae385492b924b03760dec1ad854d253d15f602386e50c1609b420183710b8619bc2be45c38ad20aaa2becf7f02b616841dc45638d1623642a585328a233d7c0df450d9c6605044fa44038ada100c372804706de182c2e18cf10a1a406425e937b0e6114362018bc116e6137619f8e46880715b415543b99d763f441878a728557100c25e82ab0e820ee2155c0470dca1bb442c87df0c1609b41b786671efe056c1dc85a51ebe0aac205c40b15b511a66148c268773011c0df83b91d462e7c2d28ba2837f0e8c92c86b7037d1086361852112ae12f470a9257249606ec13f93a70e2a1372205c30d16b90aae8498047161e182c20585a528b60aac57f440b95f620d45fa44038d02424c5b94359a2020d621e7c5271ab9026e288907680ff1ca403f93f5013508c6300850c8137087c1158231074e416c04d840284630e9c394905b113615f2100c1b9028e07620cbc2010412076c263859c829b12dc27884ca80ff0e9c394840a808f011c361807f2082011c03f80c70dda216441d814d043e08ac0cb842b08863d544d7891f0562095407b8611138212dc2f884f10cf1065e0a6804700fe4e1c9d184eb0ad236f20a6c04700fe0e9ca24898307d6052c0cb843d0299065e023807f1306052c1d383eb28924e1c25d814d80720acc4d7407f832e01fc02386c3074e182c1188ed92872053435b86071c2a2d3a0a6c6c3045e3b64a1c814c8463065c1158227045e087c03f80470d860e9c372860b0fda08c4221843d089e024c00c83cf0e020ffc28f83d10842180436f8cc3108e137492f84c703b91086332891318c10f462f284c9098636f4925807101ea13c401982bf0cf90f3e1188541008d08c60238157032e) (ReplayFast.packedGroup 6 0x1b0401185fb027245141dd814b088a1b548154139827217ec6bd943104461c7c01c4139887e2362011c3bb00460ea406381dd03ee50c41dd85fb1af61b0438090cb02ce04e4398841700e2497c09d8e1e877750c436083a9018e408c4d789c10562088209cc3a9018e0774a1886c10bf60eec09d81391acd008e0638037006a008c2fe843f11c23d0c2d98d76877b16cc61b43bb8446247a0b3c6c12086031c1d485fb28620ef44be862102ce0eec99a822b043e26bc15880f7096e2704601924e877b17ec6bd943107520ef44c191e7025a0f0c86d82a9056636521e1d4310c3a236411143bd8456087c48f89af0c3a0ac49c3892f27450eeea1885fb018e0ea44be862102ce4cd4115821f135e0bb438a88ad2171059e1138166866b09fc43a42ad892633da0aac2ad192a055460c85a10a22322a156c3bb02aa421c60c4155866a055462082ad17c20eb418d8b96865f0ea49af42ad855a0eac19a8b9702aa310418dc31b027e43c43e590d1109e469218dc0c70752260c0ee820d131d0ab618d8c9d065e31ec19a831b193a05541d48663192a0ab42424335968605541868c40865f16942d18c951b4a322a18dcb9702aa31041978dc9054e26bc18d432f82aa310419f831b861a2d0a157c3af018e0abc3f890710fbe43c46ea9046855f4a4410691e7123e06a45f6415582aa0cd41978581192a0c6c60c82af074a0ef41cc432f82aa0c6c60c83350786055418d8c19066a2744394832f036a0ad4a1b43c38da60ad435c8c6a865f249407185aa82ab0c6c60c833507860f1c0aa832f19310ef60de8484865f0ad45d14155863630641e383c3066a274430582b518d61adc35c86ab0d62182482281550d0619f432b82790372325449483fd0a8614ea0aac31b183217c41e38c9d02aa2f8436783ab172e1c24437883b107e2b4218dc335063627441978c7b078232541e58484865f0cd418d86c1074a4084213431b865e0c6c1de432f8636322c19a8e6f08210c6e19a831b18f60e949ec872908a90c6e5cb8335074a05544e8831b193a1ca46cc85cb0bfe0dcc19a822700e50c6e19a83a502aa2f8436783b3065e1f9418d886b027e500c0d490fa865f21cc3848d8b0e150c6e64c815517c20c6c3ea8ab7065d0ef64bd8c7a8777322c2b383ba866b2e5c19a872f074e2d0c4e883c1193216443e887bf077a4d1c82d80af017a24c42c082a70dea19fc33d8691231116461e08c9902aa396c5f04335992a27442d085a5191631ec2908e150842255a0aac5910e5e32540988c1902aa2e5c1138ad1272a0eac1858b43066a06a419f90d2866b0cd429d459182aa0da41138e3e8a77169463d4155972e14ec63d8155084f169464a4155884e04c460c90f10fa61d3c2c88c8b084e293437185b715a215bc63392f1010205522c8c3bb0a77159c4c28c950e52168464584558a4238544ab4427884e325422a84858b42322a22ac13f280631ec4b48521089e3192213d4030ace31ea208c5a119290f0639783a724850ef6117872f074e4f649218b9719320ef40638abd278230640d48ad104ba434c1d58580877b15bc1d3872f2486326484d83bd18264f6463d870118ce228c217826d19a50ef61d3872f27b231ec843897a8777168c63d42ed933a21a2141c1150e95022620884851fea02ca015c53b08a9005e364894d25f1001e273862b011200ac00b8007281e117a08dc5910235081e8db84631f9a18ac7c7418b8b2616c2099c22b01ed04c6213839f134e0af4098818b0d821c04371839f063a2f8ca2281330e1e0ffc40d89891bfd062e1cf89a7057a0c740988be3282a395c1e082070cce09b41418cd91efe1c041ff86e302660d9c0ff8cd9001a062a141c131073e269c15e831d17c60f0485586e31cae505413682070262199c141839f0e02269c15e831d17c60f041bc83ed06661c3c1b483ff05da3e7c79c92090fd61fa43ac87630f5a38848ad8f731b3e020c0e48e7e85db0ccc1768f51053e110c3b690991c621d548ad8dc50106072474842ed86660bb41de83bb03ea079c2a78f6a877b0ccc1de4283873e269c15e831d02622f8c1e0833319ea339c1768283077b1fac3d4844285070f0467a86ab134e0aec1bc83ed06660eec1de81f503ce1c0c6878ccd080608ac14144278262505410384270d82199c1368cd910f321e49e74427873e269c15e831d02622f8c77a870107fe0f04371836702e204cc0c583c1001904c618e83c11ece269c15d8e5707820e7c21381310df648146cb868d126e101a098c601084e269c15e839f240a1c0434686e1063a1af4a228e57134e0e7c013889f0e1e402c456822b0261227e1ff81319fda030c09884d0884f395c18e8601134e51142138675036a234243cc89f279a3b0c57244278dc20c74a2283c1073e081c4c086fb0e5e109c5a7887904560fac2c549818782290a49bc8fd1126133a44fcacd279a2cfa442c6e51bb51fbe1d183d71da23b3c0dc8bd1057a1fba40dc6c113011fbe48d8f5b11091cce12a8ee10cb50e762fd839d05511b461d986d0876b35e4342869d076a0f92396c89f0e591ace35d86b318091cb654f830b162109a65b890ef17f5088e1348267007105a611181688117040c04544b180de029426f90c288870b8414f8fe487a3077c0ed812d27490efe3f7945116c2096458842b9964e)) (q (ReplayFast.packedGroup 6 0x66c824411781f233740898119022e38747988d93013e00f40348207079607f40428cbb1eda11cc1db91b103ee3e444a5826f05961d8c7c584c305be3e4c26f876a83ef07dc7cd81171b26044c70e8207079632ec8d8803d01f2021408c8f31076e11cc0fe8f6d19ba152c31d842d1f2e154c2a888e70cda10342128ed71f2615ac2bc84e118c212bc73a8d33102d111e33a8f8a851b1d8c43f42519df219d47c94207822e364c03481131c3a00f404f81191e62037c06d8cdd02ea1a7c0be81b71cea04ac2a9854f0a9215547c88be91f2e07a422382070eaa1d644008bfd051a46dc22e8f8d1f163e3c20689fb04a2018401c4447822e364c08c8f310d3e05d40be8e750aa604ac20cc6f11295081e034811701f2036c0438d8910ee1034182881883ef045c6c981131c3a00f408c80f903ee081c7cb841912960f2c04284278a9e1a7a20cc207077b152c7cb420783ee0b9434181171b2601a40898e1d007a027c08c8f3101f213a40f48d4d0ed6204c40287590ec61e54103894b08321d0c1de8e751a560c2410943bd82323cc40f481131c3a027c08b8d9309d203e417281f71f1e01a46a687590d062014103894b08320ef406d8cdd00be154c76b85470aa211f4123811d0072480416090048833045c08c84118aa61a7a103cd93116e1a7c2a982071f210f2e3ab8763022e364c0898e1d007a03e405942af87223e2a137c03d23621874157826f058202c21dec09f1b2601a43b587630f5a3db20fbc1191e6207dc1dbc1e9057307947cb854f1dad07de0fb8f9109ce0b9434181171b2601a40898e1d007a027c08c8f3101f2037c6a6876b0eb21d8c15c8743010605d434f81b71cea05bc37842b9892a045c6c981131c3a046479880db2362362430e8063055e00d42828668855f1c1443f8e7483ef0b9408b8d930226387401e809f02323cc407c80e301b633742408419207e152c2a985471f2e3b5c34f84e903d21d0c23e8d89023a091c5bc41cd9b263e5423c847b23ae3e3a0dbcf311b261a7c0be916d1ce9059e6628700827712f41d981f70d06214433e85a7054e1f5c88293d680eb059c03a8411061a2a62057c7011c4602bc0e68635126101d609d83cb00ea06dc0b382c10a2210441578c4314e2424c8918bb905710eb61ff81d882770edc1d68dc10bf206dc3608075256e0e9c0b382c1027640141de84b511b635ac6de8988877b059c16090050bf21b0495b83bd11b50eee25e8bd2827706dc1d685f91b821b041db8075256e0f2c311888502750ede0db83ad02ce0b0428883b70df612f436f8426876f0f2c0238075075a06dc1d3924317ae2fc44ea83b680eb06dc0b382c100e90eb60db816705820eec03ac7291c7a15f425e83ad00ea416c80b86790cfe454c4a343bb8796111c0db92b70822059c1608511055e25dc36484bd03760eec13f81590dd2100c15388590b3a1f7c0d4922714e1111e0db8167058214441e586e5097a2f4c6c043b7836e14440fb83b688230c2c0b343cb82ce4b441858ab08777111c2e143ad84561702157ca910b4a2a320dbca3f036e4b4463941b796e6059c12c858717ce38f463a91231c8e0f2c0988bc082cf0eb41dd8c73055e06dc0b3858717cd0eee15781b7018e059c1d381bb1c460eec95b83c3090a10440ac8455123d12160638e2302ce1aac0ac85c908ab0acc6d1441f897a46441d3851107764adc1e184f1018e388c0dd841102b21cf415986df123e0c9c20f44118d721ac43048673083e436a1e1c0c71c4606ec9d38e050d721aac358841f05b50eee0399043257208ac10f86ab0d224e9a1dbcbaf180106de1d682af0d02115428883bb036e314c0238b371c7a20a4176cb3d0d0607da0dbc6810a220eec1d68455055e0e9c1db8369106a37b462286ed27d244a442f8857166e04fc0a0874d20061b0471e8b25165a1c042ea83ff078621f40ec8b3d017a06dc17643b7988a0abc1d684111052115483788590fbe41c4340851107760e9c1db82270a0e0eac20043b7855e0eb42088829076e115483788572006217c3a686fb0d8e1a0428883bb106a0e1459285d507861b8425e84278c023832208c3a71c910ede1d684550d020abc1d3939b0d061a146c383c2875b4b44157434183ba0a9c70142ad837a0ad415642af88220d0415784268683104421383ad018e0d0448f82550dda403c24242af98e60abc33883b6855f31cc288869511360ea415788ae8b0f2dcc9f48a3e8a774fa4548434186822dca242cab30c290e061d4906f10120ebc42c820d0fbe0e048f343ad80462c6c8178485075a14ec607849317110e060d48381135d14ee0118be7075206f42c3896b23ce2fc41d5820d0ff5124e18c833f1b6d0eb6242802316362f9c5eb8511181e0eb45c444858046169458d830f15690eb61d6831a88d325048e1803888ab2cac2d28b3a88231044213cb0f061e37b20ddc1bb0a5e495a208c4110e0e4adc063891f00461f143d5835b0072018c1d4898906f604646bb8459036e1624119435b923e090c1ad441787520b6c16980c10ee11046234830f147d0f2e3448bcc87872ce42d28b28877b030c22884d087772bec2d28afe83ef1b3c1d98709104e21ba0a3c85b200104ee22888da827322f41b240238752008c4c191e7025a04e2011c02302720eec0b3814702764e8c1de91c68277) (q (ReplayFast.packedGroup 6 0x37c0708175036e0c7405d82be8027000470e808b021e00ac7cb80611e6207a408b8f950bb2000c07c80df128a08541f781751f1a0d4c0db400180563e5c0308f31022e3e542ec84db039a03e404f8509103e207441187630f362514059800100260c0405b406180563e5c00180e301be03844498e1d00c239d403e878f025e0b0416281f71f163c6c0f7824f057e04848bf412f80fa1d9406f80e101c6224c70e81151b2600f407c80b080fb018473a80df01c2038c4498e1d022a364c0158f97039a20143ac88b702f23b5c2a98f9100fa3be4128406181be038407188931c3a04546c9803d00563e5c00186b50d76073408b8f9501b6337409781c31e3607bc03082d1048a21dc20682ff236a09c4135860b0c3a0b047c791f30ece10ca17fc00305a2091406f80e101c6224c70e809f022a364c01e81171f2a00ac7cb84db039a22d4638875705c60b7c3b18f8d1f160e3415f82c11a350b4606f80e101c6224c70e81151b2607346c48f6d057322d4163942a80c3037c07080e31126387408a8d93039a045c7ca805f00c236247b68f8f116a0b1c88691f284df154c76b425185723e4a088cff71a59022e08b8f9500563e5c0888f310bb2043c6c981cd01f2038c76b869f0c7e1e643ca875918b630e40458f910d363e3c8eb863b1f35081e24e819b25e507de00186b90d6a1aec0708cdd05820b14103402b822e3e540fb8f8f04a200ac6c993750eaa20044dc822484a30944015c22503ee3e3c087802b1c3909462a781f71f1e045c7ca8d930a963e444dc88030ec6010c207846101c6037c070869f1126111c70e41f7822e3e540fb84d9044b152c7c8420787263e2a045cd93039a46d404541f78006045c7ca80df04a2152c2a78f911dae09bc1038d9303ee354c798903b0bc645ac78d838f18be089411585c72629081e1378f9100061ad40e680f901c6038408a8f3103ca00441728f9b0e36081c8d5426f82ea468c0ba80031b2605e473a812f0de109467c6826f1e620b8c1288e1d022a364c01e8069013e000c0e680f90a96153c7c88ed703e200443b9913102f2202c6c48e751df2091409789291f2509be7c681cd01f2079c1378d9305c6152c2a78f911dae00440ba91a284df045c0fb8f9484a3045c7ca810f0222364c79881f78a960bfc7c8411b89ae3e4a015c1171f2a09bc03781171f2a136408d8f8d039a03e4015862d0ba604f6216850882370454798809f17fa1d840fb8f988057045c7ca84d900de07342c6802b1e36165c6f18f928057012408a8f3110da0b8c08d8f8c8007000c08b8f9504a23e4434d8f9b040e3e62001c3b71c3a045c7ca82511f22000c0e680e301be036c66e8d9308463cc42f18f99027a0b447c7849b005618747c9802f0ba216346f142d1822e3e540e680f905a222d42238425884a1d92223c30b1a3510b64108425900a26e2168c03d239104f67b68485221a1eb2015c41b0936178c031861d1d361c14017802b05a2153c929813c8847364c08b82ff1f290ede08b8f95000609447c8810f1b26044479882ff8a9e190476b42518a96000e0718cdd000601f47c88f99019b123c2a88547084501f67cb807d1f26037c07080e3022e3e542ec8f311126387406682c50859033606f80e101c6045c7ca85d91e62224c70e81151b26136c0e68d1b0eca20143ac8411090a26e42318f8f0c4e187424d866880fb045c7ca85d91e62037c07080e31126387408a8d9309b60734209807d2886346a03ec1cd095e205c3ac830b1169000e08b8f951f2e136c0e680031f2201f470e82511e6204546c9803d05723e4c0668e5f05fe355a15cc1151b260ae408b8f9509b6073407c8509103e1d8c68d82c5088d094604f806f022e3e5426d81cd01f20edc15c81171f2a136c0e682df1f161094410880504a10f2e3788f8e876f004c1db407d80063e447cb83cb1f26043c6c981171f2a3e5c240807d1f1d1206432881f102a536203ecf930826044479881e900de045c7ca84db039a03e42408f8b00fa3792240c05d1f26043c08b8f950902121416685190c3a4912242cd931b1218cc7b644818826045c7ca84db039a1be2216c69b0859115633a8f9a8797045c7ca84db039a03e428481111e6201bc08b8f9509b60734410881d100a11543ba801280073e5c00183cb1f26115617282df085b111c7cd43cb822e3e5426d8425103e205417283ca882346c445a43cb9f323e6c08b8f9502c653647c74003822e3e547cb84db079638740878111084a364c79881171f2a073407c8411000510960e681171f2a03e4284400380d2208440e87590026000c04243cb822e3e547cb84db039a03e404f85531dae01ac0f99024819b364c01e8069013e045c7ca84db039a03e40708e5f0a12355c16082c5103a36247c58df7019a4a2478d83911f190ede40e8508866f058c137c69b1f3507367cc826f08e6045c7ca80e30572058c31d8f8f039a239c08781151f26387479881f70ec20b2e3fb94d885733e6c08b869b1f2909be08b8f9501f211e47c8810f022a01bc26c8e1d1e623e6404f81f70ec21d8c1038f9b05ca1dac00982b8840f01bc08b8f9509b20454798810f1c3a07dc3b087f70ec6081c19b8f92840f0454798810f1c3a027c07c86751f160b7c103876b1eda079482481911dad081e86e8e3a83ef1eb443f8f6d1cea) (ReplayFast.packedGroup 6 0x7a43b58d6905ba3b5c0ff892e80c3002c73a84c510fe3872029d22d1dad012624881a10131006e9ba912b10c9002e00585d30006012470e8059039e07247988f1b03c6006c7c780531f2a042c10a87990eb24dd46c9819b00c1014e0248e1d03aa002c66e8ca08037012470e84c9009238740e78f3103923c6c0f1800b0ba6000c7ca810b042a1e74412801b040e11e4029401b8002006c2438d9280a7131c08d85088037012470e81cf1e62072478d81e30016174c0018f95021608543cd8f990a82344c00d4049801601247c780531e3604b42b986f080a701f479880531b2600f407d800b0ba6000c8d9885c80fb014c6c9803d0016000c0e18f1b00fa3b5c2f480b7025501f609281eb00061ed46c9803d01f61d8405940538092081c7c74049809203ec07e80df1b25012600585d3000201f476b8049069e014c04a8f951f2211cc26c8110809301242e980031b2634a47ca85e91e6246cc31f407d8016174c0018001030e153c7cb80911b2634a47ca85e91e6207a410a87990eb201f445b412b916e03ec8e4412390021de422e801521ad045e001803d2395043e905916a812b066c9b6400b801601d200dc75b000607f47b6400b8ad215b40058f950a823e3c04a85310006000451a936d1b26010c9ba87550eae1de43cf801b086210dc7c880150c1600bc2a58a3b0aa63e5c2d690d71dad0256000847508f63e440298d9280f73be47c8402b858e385a005c53100060d3c2a08d931f1e010c005802b1f22252c00d87ff0ebe22dc0e78e1c80571224105400b9f1e0d3c6c980011e62040c005802b190a252a015c1030086000c04287550eae1de43cf801b08623e4400a855302ba3b5a005c043000611cc24480851f221d5c3cf801a8007000c798807b1f2a17a40058e1d0056364c01e80fb0002025428a84d509da13ac7c88f930166104c11f40df832a3cc2005c07b1f2a000c79880c3001640c46c9400b80f63e542628f9300063cc40e28f1b039e39d40908cdd02f23b5c0b681230a9e3b647cb8f8d09c2164c17181050015025603d8f9509423e6203dc0951f221364037807b09fe000c7988175000233740e781c51cea3c6c09080df1b2611e40838179007e3b5c0fc810f0466048c08b8f8f081e153c7cb8ed91f1a11740508803100a1e348618619035e0b747cd8593112613dc7c9412383de153c7cb41179b26041c0508cdd1db23e3439c82e31f16536c8da8d890c3a26a2087c07b00063cc40e98cdd23d9037e852807a812b01ec0ba915b00f6000c7988095039e39d204acd9302f209ba045d2b507f901ee000817500f63e3c10e84ff01163b5c04a80b78aa611e204ace1d000205d403d8f8f043a364c01e80951eda36243d6910d293d025670e800102ea01ec7c7821d1b2600f40808063016e10443ab8763108a025405840b780c618741368d63135d022e000817500f63e3c10e8d9300063cc40bc8e7503a2022c7cc40959f160b04889408b866e126c6c98e1d09fe3e4423c808b0e0a19a420d86270aba3e4a045ce1d0c3a3db46c482db12a5022609586f080f705d4000807b08e611ec04c8d9280f700ac6c98e1d01121ff40158d931c3a022421584ff099a01ea044c765102e346c34d82c51f363e2c33a94d91f2501ee6c98049100a1d6445a84111b1201ec73a808913723e4466e869b1f36049c20685290aa210cc30583fc811300d434d8f9b024e26e47c8407b82f23b5c4dc85531f2100ae7cc817500024cda001c1750002000c6c9802b1dae05dc8518e7480c3000484b402b8006364c0ba8f9900563e54000807b1f1e154c25390491f224cac7b68e1d058e048a015cf990006364c0ba8ca48027456c70e4003841a01e434f8553000601e4106842702fa39d434f8175005608140728f9703d204ac08186f100f2252c7c78be91f2204ac66e85490aaa004c70e8059067900ae0308079041a109c5f48f91000605f473a869f0256040c0ba800119ba06dc3718549242200ac70e80a700b224d448d8fc70de215a42b58f8f1296010c8db880b0ebe021c1fe809480573c6c5f48f911f2e07a4081803d0256028403480010de201f47c791b70112200c402802b1f25018603c820d084e2fa47cb81e902fa39d434f810302ea072470e8f91007a01847c9807d2819018604f81ff025601a400086f100fa3e3c8db8803100a00ae3b190c31a5a0b744978f94800701e4106842702fa39d434f812b02ea000c70e806106a601f42a98f9117d23e5c0f48103005501f609586f100f2154c4a540618006387403c820d084e3e5c0f4817d1cea1a7c095810302ea45bc2a98f9117d21064015c3cb00273e3404f806900c246da001c079041a109c7cb81e902fa39d434f812b020601a4001820503fe3c6c2a98be91f2202847c68059014e00ac1278039081a004c22e8061900a0b8c861402b9f223e2c39c94b7002a201422e801388f213244a5400380b2029c35c84270d3e04ac0ba81b706a60c7c09c85531f1a07240a9840d1f222fa478d854106d602844a5845d100a52dc8618f8b05e21152000c0011c3a043c6c9802b1f2e018479881e9022e3e5426d81cd01f2004c3cc879b0eb2274c7c58f99000630e49e580851f1e3db401d861d059a1462001c003000238740878d93022e3e540158f9709b6018479881e900261e6c4e98f8b049e))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc40228e1d1f2a006c0308107009901860088f931f223be4405875f00263cc40228e1d0036002c73a8003237e01368758d92803700447c98f910826137c02680111f263e4476b80611df211cc20984df0036002c73a811f00de004c79880a50006000466e815f22d650241998f1b1f1a1dbc7b6804b095e205c39d823504723e2c4e289bb07ea0fec10d82da80c300447c9841309be350200dced71f2200447c9800b1cea000c6c9803f00c2006c77c4061801639d476b811f00223e4c7c8841309be000c2398479016e3e5c280804d90661dea00dc807101640ec3af80c91ad1004e02680451c3a006c00980691899004e009804d1f2a176408580111f2613840f480a50006462c0308ed700d6154c00d804d008a38747c8807908f20644995407980223e4c2098805009a22cc7ca406b809a004c7ca85d9021607a40018cec80c3002c73a811f002601347ca85d9021607a4001830704321e6485785008037004c0268f950bb200447c9800300c23e440358f8f003612446c9406b80c2120c7c8406188e600447c98413002601347ca85d9021613842848821100a22ca026c01303d200447c9800b1cea000c03d8f8f009a01e40308473094612246c98f91020602143ac84b080c3004c0058e7500c2387443f87650ec642bc04a80531f21018603c807b002607a40088f93001639d40358f9100c212c404c90af0122252a035c07900223e4c00984e103d202942a980531dae40ec035807d01b1026603c801303d200447c98061288212c204ac07900223e4c00984e103d2029403780610ed5024629a809080fb040c626407980f23b5c00082e305be0b947c68f8b1f3602ac8ab407980f63e3c0058e75002635b403c8d93012a3874028800b1cea047c0088f9309c2000c239848d01a63e4203cd03b0eb642bc3cc80cb001639d403d8f8f009a004c0f48003000201e40428083129611cc27685150ba60c0c10c407b802607a40058e75000601ec76b8d6d215e40ec3cc875b00fa032c10984991b260c0c041407d802601ec76b800b1cea047c0088f9309c20294001847c80f701ec23980111f26004c27081e919ba12646c9810300fa3c6c0ff8f990aa602647c8858d0826070406b84b1100a1194313866d0de64c6a06bc0a900020b7407b84f11f360bc417582af1f1902662a98f91093201f478d809900223e4c24c8d93020601a400984e103d202943b588151a4d02660ff80a900020b7407b84f105ca3e6a03ecd930206002c73a806900223e4c00984e103d2029400185931c1e3bcc84e878b01b21e54181821280f701f478d80a9013207fc03d94971b2501ee0088f930026002c73a8003000201a401f8103010a1d5440080d705ba03dc276807a8133026402b407d802600447c9800b1cea164c2de8ef31b261e3c3be90af0322024202bc4c91c39004e7cb854b00ae004c06f804500fa11e206fcf9700ae02de00084ef230d01f60288e1c8027004c7cb406181fa040c6268e1c8027152c7c880111f26002c0098e7480af152c7c880111f26002c73a84730027153c77c80df1dad00460088061077900460088e1d00263cc40058e75008a015c7c7804d000601f40878d9280c3004c79880111c3a0114029877b0ec60182008c0131e6200447cb81e9098a3e5405b80118022089205bc0131e62042c0018f97016e0402008c0131e62004478d81e30142045c08884c51f2a02b4001800102360b7407b82091f1a0bc422a82e882371364037810b0bb6462a008c117022213147ca80571f1e11d426c80131e62042c05680030002080c07b82dd0a9e3b5c0f28010822f13147ca80571f1e11d426c80131e62042c7cb85d9027904462628f9500263cc4085800309ea3e5c05b81e90203176410a40dfa07a35b205bc0df0f29004e05b8e1d098a3e5402b8f8f0006037c3aa93751b26068400940df80ae3e3c40087791372037c7c84013802602de05b8101008901260008048816f364c07d800b1cea015c7c7804d000602dc087c94b025502de0058e7500ae3e3c02680b6820306848f540d38a021e0c40591b680af131c02b8e1c808b3e54080800b1cea011400180d31b2649e4095876508f242bc06fc54b00a63e5a069c0d31f2a002c73a902d23463cc40c88ed70202011406f40d39f2a3e3c08780d31f21043e2128d2c81bf024c6b640d38202002c73a8045016f152c7cb80530127502c3bd4053801639d4001855300a5015e02b849b1f31015e0058e750006015c05b854b0aa63e5c76b81f31ad21dec81d87630eb622dc6c9902d021d015e02b84c31f29015e04980571b25024e08080d3022d015e2638e1d01a63e4426c800100ae024c0058e75000640b40c88f311dae21fc0f281230ec1034e27f800b1cea11e4263902d23463874798819110fe519c76b40b78a9611cc0008f97016e513406f40b788e613cc00084c3098e3e5470e810109b6034c76b944d016d034e04f800b1cea000c000811f03e6423c6b482dd0ef6034c3b1810f90fe3cc206fcd93001639d401f80031e36130c2638f95016e38740808ed7021e02ca04cced7012b002c73a8d6d051a1dea03ec00b1cea13140308e1d0eca1d8c04f80fd215e025478d807d0aa6024204ac00322d63b5c0c891ea80fb002c73a807d0a9e02466b68ed680fb3e44037800b1cea000c0008f9717d2) (ReplayFast.packedGroup 6 0x1aec29541c58e5217fa0e1c6c31cd107062b68074835f06bc04a8162835f15c40b1c1af02c607020d7c1af02c7008c52c8a6f155a424c0288163155201d42d0844d154e382412a8b9c82c7058c5378aad21260f04028416383862aa40b180230383070402841c38ba6070c0d7c051035e01d20e1c02302c50706305802f155e2ab40e0872f14de3b2452c83a5201a4f643808aa50d56168c6ae8aa683832ab4305802f155e159c55285a3154e07048438a8a83832a5c1c08162835f182c6518a6f0c1600bc5578aad1d92296483788590fbe41c40d381311516448c0d5d0f100f3095409f8078834f1cc49f7419580822314221415d80a229fc011830b15d501460ca80510006318a028c19518921b144cf86c702ba2eec0ca8c490aea307c5b581ab17ee370c1c2813f146e0e9c11381df00a2069a0d5c15d177615d4a0c8c1e832b267c2b58c63032a25fc06441958a2e31420aec19518b20ccc00c815c832b174c03a8333003215ac631415d8ae2318a077c031012206ac5c6815d1692011c5c486c1032a2e2c0d7812b14ea4abc07741afa19602420cacb8d02ba2d24048900110b21f7c8658031008e2e242fd812b04ea065416a8b8e832b04ac0188047171238d45a4415d971a00c404881951716008c0ae8b88832b0244313819500462e220d5c0911c2600c2077d043171d00c603a81c3038206bc5c5809112161a9c1d4868b035603bc0df8e0500621c920e1c1c3171202540688b8c838707040d78b8b012217e46bd86c10db2242c34581ab1c0a00e48a28c4f00e9070604880751da64fba0d7c627002206bc5c4809500ea06de2268d72835f06bc416885f012a4be45c641af92aa095448f8090833721dc934409183362b7a009c68b0db2004c04841ab8d160b3a0cdc30b14e906565c58e7304aa247c305815a82bb1b940ca86e5074e242c091815d00ea00c40cbc6c30a3e24b474a415d971a01d4160812302560fb448289090d86410c5c7819702ba2e2a0cbd06f10be1d342f98e73076a1a1414f806a832b2e340918197171617cc0ca92f910be01d4417874d0e462e3c7468b68832f242c03a8c1303d906560338b8c83231b04821418b8bf6056412186cd04e6445471141898616061e1868aa2830717a461b416383562a5a095c12b1522008c1858afe82bb180474c412b812a30445aa853b181d006e36d812b26c64b5400d85270712232a09eccb70273340423b8cfa825f0ddc1b1412ba3ea42f496a84f7044213dc96a80e10f21046e465893882171a4444540938ad6000a03ec093142201f408d8a0c812715ac0498074812b15ac03a407d812a284c08580d100fa174c03a86a70256283a085ca0901a2168403e409581a201f42e988870b4201d40648a0880fb282c443812f141201f450983df12060f5203eca0b025e2824372807d0272281404a810b140504e6372807d025e282439783a52082403474e412f8b46159c503412b81a2221c033842b019628242d08a0b024b02dc1ea40cb9c4614844b481c924ad01f65088125140a41bc42c883b13de032c03e8a0e8197180406586c31d3228242d086571415032e50380750b461cbc0658a08812b2844502809507ca41bc34188571366400c6ba8a0e824b0c344f741238262011a049ca0724ba024a08dc9db00460c2c4f74117868e0dca088d2b30c41043e30e8c3b0445042e1d78dd321c9041e37192e082070adc75841018d82390a07ecaf314d2294c1308a8681f737ac5678b4104b22e52044c18701110116423804481db21e47bf40df8e021abc1ca40d788a210fc36083a3263614440de88a7158e08a4393905f07360fa40cb889881a725f42269447127d024639486c10d161a5c03b86d90121032e80b8d5c819314840dd8e991c2a09fa05bc51320ed026613e8000812b0eac1d883af1402224450140938b462822048cdf90aae14ca042d25d00e901f63ec89da80f71f7c03cc3a9018e0d0486d406b8d9220ac3184061815602b433f405781820b5a029c6611b750136532872d009a424c186830b14d90136532872d00920134187909115ad01368488a5080931cb41df830d0092056c2b393e30b4649741ee40498ba60efc186872d002219bc12d85030b4a4f8c2b68377108e3f7c1088c371e8d01164fe8a0d04b227a200dc5bb01da0bf42f340138e5220f2008c56900e9002e4798dd0800715c403a4001800201146c9801b00223e4c001848909063e547c7937505961d52000c0491f2e002c7c780451b26006c0098f3100060004029903b0eb64dd47ca84ed225d01262a5801a8017002c73a80451b26006c0088f9300063e640b18f9b00923e542a585531f2e3b5c08f81f305ca3c4a024ccdd0002006c27680111f263e640b18f9b09c6004c798800b1cea012476b855f1f2e14542e99023009a071c78d404d8242062a024c4c91c3a012405b8f96809301146c980fb001639d401f800303e6024c6b440458036004c0248f308037004c798801b008a01340c491ea809b01140098f31003607e40058e75000233746c9803f009a252c7cc818d0bd2433c0c1937707da3e6c02b84c91c3a02cc2a781dd1db21d847cb92ad1f1a1f9c199885280af03ec02b404d801639d40088f931f22000c77c880b0ebe04148df4045809a004c79880451c3a074c0e2847308f21d2483d404d8026)) (q (ReplayFast.packedGroup 6 0xb640c88729074a243c6638951078e0ad406f42d990b20b240e180470fbe0b6449989cb05ba432c4a842dd8142028c91242d980460b22167c1cd12850b260e1804710b21f7c16488e5119e17ec167926105ab233446e8cc70b46234c0e888de859f216483882551cb22332164c2cf0386011c42c87df0f76027c0518cc705920c2c12a82d505b2074445542d9934625242fd9261073e1f0403a42d58b46168416c85fb05a90b664a88993136a0e7c39793d885ab1b0493082d18cae01d215fc8ff0b462402157c1c301ae0abc15f9093059f0c2c45242bf90b2035c15787df057e04c442c82cf025e1f7c663894300ea1f7c66385a31292070c820801b0d5a1aac6ae895a859f070c09788ff0b46240403a904100361ab43558d5d12390afe0e1812311a6331c46642af90b20abc15f88a500460c2c46642bf90b20abc09887df198e22ac011830b11a50abe3ef890f198e04c44a840d791ea035c46a809f014609ec42c87bb059e0b2206bc0d7038609ec42b9003055e25c415f889107560f946ba82d4857f09ec42c87df057d0abe13d88590fbe035c44782be84f71bb40e140d791ea24840e1809d013e028c15788d504f625942fd81470f7a1f8416482bf04aa0aa49308d3b12be05042d1888d01ae2582157c1c312421b2c37488590fbe0afc15689610b4604bc4af427b813e028c13d4257803601d20e1c09304ae0abc0e182ad01260b444d642d58892230a0e1c0930752070c157896d013a029404f895905a226b400d89d7075e031c25e83c31c5e0f9c32842d18386024c2d185671335053e0a78074859f096445842cba4a20ad4192839907b6042a15fc93b198e23d215bc25911750abe0e1857104ae070c82086ad1cde266c2d189ad0966492a05fc2b5017d09ee4988bc30f79070e0e1827b012a16844d6427b812a074413d89c7122e027c0518959198e1f8c3df893111d20a36097807484f7008c12bc8e90616231a0e5c63d2399070e04a89be82df3fec29c830f1085019e1d4841713120d62018c075006205bc16080d1039604c4849809100ce10ac2d080cb170d019e06890930582019c5cc85a1170e148470a86ed10b220ec30685f11826070a0e5c16f212600c41868b628063072c01880471d920b0403a8091026241bc42b900310be1d342d08849182617540f68b82839701d40b792b7019100c603a830d1d9200c447b85a101922d7a0d9c4cb09a6030c02e416f8c1605bc16081a78dca01320b7c6ed00ea011c407868302de217c3a6860b0d3a140c2b4802e82df424c07741498c16013209bc3c904ad02ae05580ad01ce03a4953412f8a3e385406380230752446c48f40af8ace069c04bc6c30db6147c48f80231c2a467a02cd11905b500b601686b9063e0c8402c805d0cfe02ac01c843d270d0176056837080b3017402f805918dd017628f8339005a0c8418f83a900ba4b0c09b405d805a1ae4030851f0a8600b418f8321088209c2016c05d0ada00b40a48d3d0c12147c2a180630a3e150c2b383a9018e44dc4c181370366433c69b84ce80bb15ac2b6802d19861b8c1d4851f0d864b0c02e812f067901762b585690ada05242b38d3d03960ea4961805d06760b643a9867707520cbc2e28e4c805b15b42b581491a7a181c2fd860919861b8c1d4851f0d8615a413d802d003e05bc3e289990cd6025c5df836707ee02ba13dc1491a7a17ec304851f04f609c4031854284f7052437183a90a3e1b0c96183390679052637181490752147c36192df02a20cf20a4c149198615ac361851f1a7a04bc0b785fb0dc60ea413d8367242e266213dc3f304f504be0b7832100661b8c097926283a71b04573861a804f112c21d88bd0d8211b432f85f903a6009a005ce830db6241c00586930b9d09d61208e2a84e7235c1cb426f9b66396a12dc3c100e9094621c8404847f1f1493a4235835e0c2c7d640af9ee6225405742339f12297a112d0ef0255086e0dc8d45263609fc47c8b2f0cf5085610582150ae204aa10ccb130071085610585d30129082e10a8a250bf6082c5148a27043204ac2d083cf1445086610d8a2124ba086210dc215144a289c1058a290ace147c095906f10ae400c92d85a114450856513821500f9082e513807d0416085451242198b46288a105ce3d0046287418689f2841301f41058a390412014410ad3e9015d08262fd820904aa498451880750b4649745194209815e1b041058a391c8e285c10a8701043228ec8918a1f0262082210cc729041108561d4830b13ed084e830885b042348fc195420ba5a202bc104c30f1455081e1d98c828403174c03a40af840a15c405789ed0402081444189e70b4227943838420815f02bc2b58204815f07ac10280750e56278c35f85a313ca406402289d900fa27a498d89dd06320cac3e887cb105a1efc80190d125a202bc4ef842b075e1c34309420193c6080403a420583d601f44f489eb21220cfc022407ba0de448c6e1885904aa04fc03d41eb83d6159c102420180360802102c1eb13c64974100c5a313c907ae03a856b00ea07dc12a89eb00ea01f4376885920e207aa0ffc255027e083a0fbc6250f4a07be2b4866c83d7225c2268569039507963658b7e80af0ea402b41e38a3e24b20eac3a30401074e30284b883a3421c28841cda88e313a004c68d001107262898d46838f) (q (ReplayFast.packedGroup 6 0x498403a41618ba61b7438185a100ea2df40b0425386162ae2002c005231509360028296846b001422b422f800a1d0a0c4c00529b501b6002806c83070014898416d800a0d0a0a2c0051a95036600280d8826b001481c40b3800a219a02ac0050f8500ee3708131063a0d7c1d58e6d1cca17e42ad900703122c541878a66802b19bc11a80150cde18f41268131004a19bc1298e0908a218dc442941d0522244200ac60b0c7a190c148941d0dc204c418e921b258a443c02a813504d6309c4a7803b00b630bc4e680ff002a36bc6d8840f0a6e192c21a401581fe20dc0b68fc50a6e02cc3b287770ffa10d400a814502ea05f40c18d6e82db0b9418e83790666139c23b816d06ae0e44773822f02f23a220b6c005106e30a419983611f7605b443d8d6e849b0c741268e6484a704c4532424d9b9a15647804235826208d210acad904d2448c57c409d985e413410a8fb708ee0272117cf211e3e11dc6b24215a5120b147da4211a7f60552101c26125ba39620e6c1610046035c0b0802f0ade07320fcc0e101c622e20c8c191005d073604b80748393376456041c5874645620b0c161029906861868c3282c3035c0b0809301ae38f40d041c3a1de391c5d041a1814206841ee909083432afc1858b3082c3024c0b08b66830b0614539416194e605840c2c30f16bd05865c2856f00ea1b0c8218add006238f45c0414d9f523e9c58640d79586024c64680d719124fa45c340d781ae2b0c0498c8d0dda21648388b871d96053206bcbd51586024c64686ed10b241c40b08b8700462cd409880d682c330d41878ac2829b008c59a40d79f46303206ac1f911f902961c583870bbd028e7f4927481432b041858b32813313bc7084077874a1cbc11780a080e701cc52480a3145e38f4052407381aa293c0518a2f00fa035c10a831900e64f9c0aa89bd040901ce03989ff06160812039c373014628bc06a8a4f0e522274039807725ee0712039c0a3145e03545278a1b113a0554039821f04561a4404c40d781aa293c0518a2f0e52182c03e889d078e04c450d831701ae2fd49be86a502a9035e1e383a70e5237ec15a8c9f03f602ec1cc82030d21035638180a5814628bc44e80a50d86195c52385a11482032e25e8569019606ec29080d5087a197443a897908d2093c0ac40a5814628bc1d3889d147a01d42d1872f1482405c82d9087097a492c2c7838902b2347425981c901ed0266102837301324a9412682988147028c52080a50b4628f2052c0a3148216842b38a4681470294290924b0146171c52740a58146095c52740a38146082c84380a30a22082a051c9eb075e01f4184831b13fd02869ec80c7266902761628da0800b001442c827a800b001412a80a2800b00140e1809d014a028483881c301ae05340b088ed039a42444994161800a40040e1414d91fe396449340d78142001483881c3111e41bc3748ffd1239029605085310146035c05285a30a62028483882af057e223c72c892a813b027437440a58146029429880a101af008c0b040a58b4600140e1906f1361028e48f80a181ae028405182eb11ba0adc47f40a3800a1f7c0e182e9119a331c97c88d30dd2230c36586011d6e233a050c30d000a41c40e18211119902763ef90710142028c3508383065623c2002c005025e0b52002c00501ae0c3446640058fbe035c6638005013a0c34469409d800a0b543ef80a504aa027403282c8813b0b5400280a50fbe331c04e40a58fbe331c0e1853120e20cc4195813f0d461a8416790110591027612e88aa80cb17ec930400585e20b540028065089a09b2032c2d520e2001412a8331027e0bc42a185250d6e14f436180d707da02741d1931b04da034c04f86470dce2d3c0328b46813f1b0c02d837b07d6046465084a11aed019600f83a301ae0fb40e186e5013a1b9c5a7871107a602dc3984033a35a0354889401f896e053433c400585aa035c36183ed000a008400f844f07464c6c0d9815101860fac0328ca103423092002c09d20e20b5417f86c3000a00dc01a85230976181c21e84290aa20612002c09d05aa035c178883b013e0cb43518033057a094c10786470856029400283290c220b72052c09d00660af432380a1014a0c0c2638e5306523c62129c09d00660af41bf4033862e1a8c04e825306720cdc454812d04fe00e49308033065d0ce604e80a1014a028c78e867f025a09fa19bc09d098e0aa4197803306fd0cbe19b81c284a70c5c35181c3013a083c129832f098e191c019833781a224ca197c0a501463ddc1948e8084a7027c0518e1906520012019c1c3013a00cc38e860904a61b9c13b88c30d0601aa196c2f101ae070c16a907107da1b94196813f041e0132181c09d06030af459042ff8d760c54196813f0a7a0ce445342f190c61fd4838827901ae0954198832b027e0c5436983ab07e208344c141cd873a0954198813f03990b5616a82f1123e058486582ae82c309540b082ff02c212f43ef907110760cac16486a30f6e4e1a17fc7df01ae028405188f124d6095c48e42f180460b52175c2e9119a168c46f87df198e074446942d58fbe0b54174c30d01ad0b7618688e485b300b403a40d78386035c37642c9921e331c4a842af8fbe0afc1648cc7055d0b263ef8943198e0afa157c5a31291035e42c87df01ae070c15780470592) (ReplayFast.packedGroup 6 0x57a003cd01026a001c3c38ce6800f05e408291bf0eaa316c6878779023e0a8c00391f71a22469c67a41358d561aa473e87b90cb103f6250805481b301542508cb680ab01dca0e813d02c6507436086ff09da32dc034810504da1eac16084710c4e152c2a98d0f199607cc06c864f19ce0a8c02a84e11a0e131433a82d680ab0b8409a805506660fb41b640d983e6041403486ab0d521bfc37d8d110caa0b9427480fd01b2059c81d81791ad1016603186c10dfe09b490384c900b1058e36086bf183a33c20a1c0430082334a087ccbf099204f207ec05f21bd03068ad83d081131bfc37d8cb7199a05f40bd81670112332a05dcd0b196e02ec03b40458d7e1b0413686c306e632ac668800110f203f402282a1008e2ad45508a76817f1b045c88b4b14ee2e543688b568177509c8bb847b19f5025615882d680ef006404a85710031014605d80c111220c741e992511c8206e413f402f9c8e07fc69d401980ee02fc01780510032043c03a88fb16e203bc2d080c916cd006603b80bf003201440178143035e4fa45b8806b16da18040b1830b15b1058e8208e6f0d5a3574255414380ee02fc017814302c62dc45ad8b51061a0e0456c416380ee02fc0878050828702fc03b856700a2050c5b2909321223a7c58b414380a2168c84384ab2126424474f8b18821f4fa40b140bf817e0c2c0d740bf80ee02fc2fd94310d82050c087825524c2363c4428b1711b6098a087c077028617ec05f810f02ca06bc376885920e208540988fac82cb01dc376885920e2046c3bf9260828702fc08780770bf635ec376885920e250c436083a912ce059412a8267028505962fd8d7b28620592087c077017e17eca188ad91af605745b8819116b60e940e28967021e059615488850431043e4b385fb1af650c436082670446059423781e50976043a0f2c46f0bae180c341919506a9071605f80770bf635eca188dff0cda099c0e9861e828b39540a24191861e058a0c7c5670235057604b811a817f02fc18781ae817f058c03b860b02ba400418580bf16b6137458440bf90ae400c42c87df00ee17eca18807f017e391c69d8255027e38249308023162e2a8410483a7044e077c2d180bd098e2c6473385c4817f2b645b890cb16a238a4103407796de02fc5fc8077031e0ab40c78c550b4604bc62540bf817e31a40178023031f07940d740bf80ee308c1d7831b038a2c7a03bc1af03ca064403b8c5d130e168403a80cb18a901de5b780bf078201440c781af0cde097403b81e586162c7a03bc72f203233c466c836900ed02fe0988bbd03ca0f1c63483ab130e07e458f81af047a055405f86011c8107e6185816283cb15cc11b813106e507161848162838703fc1638312807717ec3728dff0cda00ea0bbc3230e3102a606181b5037206f405483a300c60dec4c484d11e8623bc34882bb07b2234435c8294821702a40dc827f07461b04311821b087e0c02053cdfb0746029c05d80c1059606e40da810a82870cac18a8164823701d40a1807f02361c9c80c83e1134a1b940bb866528c505de393901900fe0f844d286e50b0a0dd43cb414382360ea40a192ab2599050e44783df003607e41ea411b803601fc08d81e5038605dc0e2814304560344598422b80fe006c849830d1861071600d827a8387006c5d6830d15dd050e00d81c500fe0a14374885920e2070c30588570f9e1f7c69d814304d22bf4586830f045509a642c907100360c3454d41e58b4605de8e783ab023639c403f8197178e08b4374885910ae102c186857320e21f3c57689f90f1205dc0f241c58d82071208dc26907be50c41ea80e10b7e1c9ca188d59023509ee7478b5e84d301fc0d3424b96ee168c5c0422b8a72160c1739062811f263427c808e81db09b4076407f84960e9c37287290e02509403f800b06e608ac2e6424b879a1604391807482b7056c112c22501dd07be0f780d2846737a431441459bae347c27483b1062e1fd43ea875107e23964828810903d205b2001c1c70006008c615400396ba000c6988c2c80d71a142f983330dda01ac6bc8e7307ca217c221882f0e9a1ea43178ee509b204340a2421387462d3a0e3cfb11615065e0018c2d1756065c26e8b5c832f2d745858003185a2eac36586e910b241c4610403b8222444a00ac6e5002a00ea0b0cca1106d04960a08004804f009c4c840138d821b9416085fb06160c340cb812502c2444c13481110cda004c3458a9d22b234643774197861a0b0412a830b0d82084c43881970466273434186571546071c555831d07463972119c2c104aa0c2c0cb86c12226445402f8657038e0e8c38085eb03bd065e802921b0bf6095403a819722260444031809f074e0e8c0e3419784aa084c42689cd0d061a748d684bd09fe01d4a18823306f6065a119c9cd235a13dca1882550d324624078824b1d42071c1e080751d8224f20e3caa322462a22092c255042621344e686830d3a13fc8d684f7061650c436082c10dba1a4c90d8161024a24a4123844d00ea1c9c1108544824b17ec6fc8b0728621b0480286dd09a6016c13588bd048e049439483cd1ec6071a092c125046509a61609113222a090c0318269101e04c417b426985820a041194161a862058428186ed10be1d3434e8683101e174c16085a100ea10840a641618bf6174c160816104af)))) (q (q (ReplayFast.packedGroup 6 0x32bc9db834b196100ae00e86bf002e00f401f8627000e1b0437f81050056339434d8ce719d219bc01b863b08e60b6c67091e50eaa2004899834b19c6131c66f402b803a1afc00b803d007e010431380070d82504c3d390990ec61d5428d8473009e19bc685802b036244f467d403f8c4e005c0038ca7199e335c39f869b19aa336431d8cda807b00f465382a3199d00f615280ea806f007431386c10d7e19bc2398037002e189c34d803d194e333c66d873f0c76335201ec10d0d821afc3618879023603ec1f284ad05c6136c0fa816d195201040c44037802e001c6598ce519ae0414151849f2825007600b80070d821afc3618667196e342c673810505c20a8c34d8d11017611cc00e803719b206548f283330eba518c3e483ed06260b0403a8585008900de360826d222a0b0465f942b1169007635f86c10cce342c151869b1a220b8408286ff0df61b0c67580370476007412a826d007a0554566895510821f54021833322f652d401f8175047e059a021c6bf14f2518c1f690ef0f6500f635f86c10cce33ac01b86ab0d5e1b0c08d800f0dda0bf43698857108637cc3e78e730666391c05f401d806e1b0437f86bf19b20b4c1328879032a01341998046802f001c36086ff0d7e09dc00e8667254a32dc6858037007a336416982a510f2298c530869b002d00f636086ff0482035201bc6c1058209b466c82c319d50076003803d0086013c00e8007006e0122027c0070d821afc239866f284d00de360826d0c4e00dc31e8d0b1a0233641529272806f1afc360804d07da09b431380370d36336c15280411a92340a01bcd0d19fe335c17282a5008200dc3aa875d10021f249db81c31a0a131c65e40498d7e1b04021801d04da189c003804f0c7a19bc024847300aa33fa027d427095201da024c04f0c4e1b0435586a90d7e194c33784730d36340c67e8cdb0696452401b4043800e190c3278d0b0d36344200ec007003a00f665b863d19721a6c659401d800e007467f8d010c7a1a6c681401d8c4e001c37f80430c7a342ca1380770952007416d8cd9098e010401b803d1a0d010e1608627000e1b0435586a90d7e194c33784730092015434d8cfd00860d2c401880b0ec61d7c8f98037198209d466d4055820a1afc6868cf905ca139c8ff824d02ea33bc1b98349069a33cc0f88cc880931bfc00e82db098e012466b8d0500822dd401b40498d36336c6848041006e00f68a49132803b018c86f4007800e00f400e847309121254250804f19f632dc66c8d01006e1d544008713236e189c27284e71a1e469c6884037854a270a015ccd90f5a32fa00ec077007a001c36086ff0df61afc361804900aa01a43378cd9199a0a940828041005604e401b801d00b207f4041817b02ce33c488b8cca80b3189c27687550eae42643b194130f5a339c65f82f90c9e044c2628d1101ee341c17281e1243d00de2768ccd0a9611c447385531a1e00dc6838ccb1bde4a4c270817b046a339a015c2a5099202240158cbe80ab1b0435f866f196d012635f86c30bd201640c6858a807b00f465b84a1283900f601e86270d561aa402a804908e6122424a84a10cb2340473e8cfb05f6103c152810523ca1d543ae88010f92117c9db84e51a0e343c056888901323332024c055283a33c467a82e30d821bfc37d86bf010e101c666804906ee0fbc16081750f8d021e35f86c30bd240ca02cc1190bca17a428a84ed1969015600386c10d7e307466c403d810e00f4a0f8cf51a1e143c65b800719b20a9417185e9199a015447385531a0e332c27080b280ab333465b800719b201046808059016100f637d86a9010e1c8400386ff007a0b6c2628054807b1bec35480870e42001c36086ff0d7e00f405180df0e6a03642398667196e336467a8d0f1a220414152804105c607d4274818281b3021c00386c10d7e145433280f9022632dc66c8cf51a1e32fc688806900820b8c0fa82c71abd028e01e86fb0d52021c39086c10d561afc39e8c130986028c03b8665122604f2051c6ab0df61aa40438721007a1cf4262800708e6507c65b8cd9197e0a9415c403d810e001c36086bf09aa13b428580770cca043c65b8cd919ea343c01e80ff058e01a417181f50169021e00380a3009e507c67d8cb719b2041415280d90bca11cc04387570ec61eb465f84c51a0e12242458d0081b3507c65b800719b233d4051804f199a152c058409999ea0fbc17186af0dfe1b5c8a681c319d60b0465f82f31a2e044c04c83968163079c17182a5020a340409c808703061d7427384df0f92344468386d70cea33aa027c143195a013c65340a38d821afc80f80a3092e1992051c007196e336467a8d01020a0a9402080590bca11cc04384c90eae1da465f4059996e010415282e3199a079c02c84df0986341a02cccb7020a0224117400780b2001a02ac6ab175219e2003c0550912015423981630dfe1bec06c80fd19f63404021840f0146059c0038ccb0326047467380b10eae146a08ec6c10dfe09041a693ad01ab1bac13640b1820a340435586a90dfe1b0c32c8ce705460bbc68880b119d645ec6928333023a45549568fca816313c435f86c30e6a035408d8ccd02fa01ca051c1050d821b0c90b819d0146339c93a82c10a3604743ab8d250ec633ac05882cd197d001e0828179237e1d543bc80070666) (ReplayFast.packedGroup 6 0xdcc2b4866f01d903fe0e88ec481fb159c63b40fb83324bca07cc3a9266903ae0d590ee81bf006c01b4007800e345206cc0070435033600380cc81af001c581408b800e022a06ac0071d290346003833c8183001c90840bf800e34d205dc00707e502ce00389228163001c8ac40a9800e4062051c0072351028600392c8813f001c8a2409d800e328204cc007048d021e00390228107001c3804081800e1af203ec57300fa00cc12d806680fb00cc08d808904aa019c04182c10dda01f442c885703d61f7c80187cf010229a453d8a6d0d96375c72a816f0d06378453540818dda216404081411ae238ca040ce47150101f603b80670112020c372803306ea0954376885920e2021c040807d21de432c1054087800e0d1403b8db90b16187433683a902c2328431d8db50d3636ea041c6e50066162c019811b00ce022412a80990006020c04e809f168a2d8c1858086813f38cc7238141142902762868ad6813300cc0448255061a02645768ad30cb605044f840999c8e0c3c5284091800e4b14135866d048a24d2019c067089a022437281b70e8a0df403380890ace1134a23893f003e034c01180772436062c0199005006e026441b8df51b7a1314048809f03464c12048c3a3012102660039447207e147c0cd40918112095403b88370a2a13142d080e1013a02447238af08113022401b80670bf6498401185a301322bb403a83c1032e0c2454040998142019c2fd9261011200dc2d1809910ae400c42c87df20e201d436385fb1b1e498415483c1032e375c1d88d1f0d0608b42d389cd249e083415384c3098e17bc9eb93070dfa04fc0ed878902162d4a050c0670bf6498404480370b46008c08d8b2d00ea0f0418681968133046c8378bcb0dd1022603385fb24c2046c3a38159097a008c0e88d85049e149c00393a7257a21d2043c5a3006e421c1768a8881071b1c3658bb480cf03440024059800e3aa48be4017800e1b6c28f899d03c6330c4538562800b001400b81a6800b04bc00b8059023600140018c3f01062ec43ee83e50b4e019a041c1d100f5019e34185a310a200da002c1750236019c4868b4b172a0ec48008d7d0fba0f9442c85a703d213a43ef810905ca00142d48037247248cc4b78b5680cf069c08d83a900ce2ec4043885910ae218c83887df20062c7412a82d3054e46945d28145182d019e08d808710ae218c8018067178a051463c4067855a01ea02cc11b002e01645ca801700b22d2c00b805900ce020c1868ae08107005c02c8b6080cf005c02c8b61002e016408d808710ae400c6eb8e0b1a3e1a0c10685a71c0a019c12540598236021c42b87cf10b241c402c86c70112020c5e289e100050226043886310ae400c50c81451459020e08d808710b241c41c28ddd174a07444d540598236016200bc017008101665ef8a4b154231e2020c00705a1005e2b3804701063afc0238083006e01fc0438859002e16843ef8c930256265c4354017808e01640208083006e022409f807f010e216483885a1136e324c0ab853d05fe113c6618213002e0eac6df40899a76011c75f4087a0de2faa041c56700fe4b2c06540798b4200da020c03f00f215b4020407b8b4600da03cc6e5025e162a02cc007008e29dc02180ef0b420c2c01b841f15c1010e0038656806f024c01b403d964601d201bc037007a010c618830f157d010e0118037029900f601b860b009a0cfc01b8185212200f201bc03d00b201fc06b8037008629747648a72808700f402c8123151e00f437688590fbe01fc06b8a7300f601e46e1403780ca001c01e80590c1601fc06b81230cae00c4021803680cb001c820828c80b3016403283c100210196003808300b217eca188023007a021c0328afd02622bbc72382550e8e363c6c0888518fe229c38e8d3e80cb016401183c1007a021c03a8065005e004c1858a82810701640118083010f29cc1858adc810701641e0803d00fe035c891825500ca01d203dc03d00fe035c5399123151d016602c8c0900f604c45e78b31157e00f403f80d70d8e1ba442c90711d962e0203dc059181204c45e78b81007a01fc06b86c70dd221648388e5104f101665c08abf007a01fc06b8059166209648914059807a01fc06b807b007901161d1831d07a60e544ca82bb036a03da01ec03d190e008c050403d807a001c425804500b202841d49387123e4e8c27f87010d3a1a0c0418e050562218402f805d025a052c14485ed00e901662158059181607245c240838d061a141084059a196028201ecb85007a2b02022c00701ae01645999043008a30ca02cc0d700b20c343918c3280b3001c06b808300ea1c9c80c8b33170a31b460581cd00b2321c71e81a08107035c034c0550e4e01d202cc42f10710156003931a809f182c0d34049a7da083a022c30f1581010e9fc8afc808301d401fc007208100f612e895c806f2b740188b80805750c44b385fb0a3e102449e401d87ae0c7473187ef132a02a48894017991e00c459c4007802e001c00e819f022a00ac8ad821d0946134a015c017000e0a0c00ec017000e069400386ff0d86030200bd423000e129c6784007800e005c37f86c1134209b2003c017222a001c1218d83240d005e35f8017007a007431380070d821bfc01f802b196632a434d9413196e32e43d7866f006e18ec405847305b6)) (q (ReplayFast.packedGroup 6 0x7541098061001a1b9c2338c0280d74eb414c829b27b5019e3728051a1960132018c031007b0e8ca1f805080570e8c0158067287e00f4028c0511bf500f60158067006304c40d3402b8746001437285fb219601f401d866d1746273408882fd11f1009e72c90ef15d1001e002801300621b942b480330cda04c4069803d172a0c6460b4005800e00c401380050ade00aa030c2ab0d0e084a02ec60100c2038407882bb0f4500ae003803100da009e02e8e7100ba00ac35d80070c02004c013803f010a357403540858056009c18e83210d761b8400380c70752247c0458070804f001c013805d80560c7c18e86ed10b241c4003860105b2056c6c284bd00f100f60188b411dda2e52015c02b00f60174300803c80f7180403080e101e20ac43d1405d805618043708081164602841d480090c02018405180c7123e088414481df01f2262420a816b0d6637ec954402b8c022c8c03a8007004f1b94021804c800f01ec04286ed10b241c430086e50056009c01084511af6363c02d825509a6001c18a925d006e004c195830b0b462b6a003c00700121b84a188601010201742b980cd011202740e587370166500204ec09d2862273405285328113180434782931b9d017628986e10c0205c42ad88cb0f4621a415d8532804f1b9403d8085000e50c401389670c02022402e82a9110a2b9c06a80b50071017600389672862180430e80bf063e22f402e8bf2817f50c4003896701121b843008081017e02d62b980c10e6e1acc059c0bb06ed001e37094310c021d1c8e3811103a62b9c1488006811318f41488740810b01ec015807480fb4014442402b83c600aa03dc07b006601d403e807b8bf236345db82410a7d01be2b4803280db0044002406b80620c3c61f4065805a0132027c11b0dca15a4a2380d303ee185c33690050a3e102405940498236223c0194013802601e402480130ba61442024c0130ba601d4027803100ca2b3c03f804915261b94249804c80cb00c402788c1002616840648036809f004c2e9807500921b942b4844d01a61ccc094404980261b94024804f004615a422680d30066382433686e10b422df401b404f806229da024c201002500be2d3801d8c9a00da009c0310dca004c53b801d009a1bb442c87df20e200c407580c71bf62a4a00ec0430039004e00e83c10046004a00ac3a308b24612009c01d0ade00bc00e818f00261b94024804f002a15cc1bb404f863a1b842fc818f004a3e0c06b8241000d012600e818f00260094372866d1b0200bc00e83a3031e17ec18e80d70486040c5d140139c7200bc0278013009e061c00e86c7061a2a2402481c7070a15cc4ef404f8dda215c80188590fbe41c452b8a6714aa032c877401d805e1bb442c907100621b940778ac5117e013c032801d0256089412a804900e9007600e8ee280cb00c40118ac4809f00c4562802f01de1bb442c9071026217ec09590ef04aa095a017c031009e01fc0178065158a2a140958acb0766051c3f0887127ae0374555402f809e00c4372802f00da00140358a7680db0e7c3e0402f806203bc0178ac480cb00c4372806507820014035ca870af6161455a8aa10409019601883c114ed013e027802300c900be542802f00e9013e032804f14da29f40358c47011101ae6238d2e809f0194027830d14a5013e71b802f023601ac0278aba80d7051c43887f3062e00bc1d88d1f1bae3bfc18683f1062205fc18384e903d22284092406580621b9453b8ac5150e01340188a9f01521c9c0328ace809f021403d404b86b6388c062827080631bb442c883b0062182c1d480c7123e095430a842b012a218402f911a808f0e9c04140318dda216441d80310c2a10ac30785f110be1d340238037274e25cc82a40478c16013c02381310dda216483885a10086056a018c60b009e011c03f80310dda215c801885f0e9a21648388deb00d604c44fa804b1a2e4fec4c58683006e168434e93a902b613fc2d38880809700c4027804700fe37ac03589f50c161b1c0258369108e1b94036825d053e2324037866f0ad229142d18bdb006d01be12f86ed10ae400c42f874d27321a0c34e83e527520b8c408810d03ea136c8ad80b51c4101b603f80ab02622b546098a51070a07b452d404b8c16013c02380310dda21643ef907110ae01fc0368deb0d8e01ac0988ad513ea01bc000829f14a2012c878406f809e011c03681311a2e01fc6f580310dda215c801885f0e9a4fec580898b0d06193c7dc80370d3a4ea47e982390b5e0b7c08684db00de1c5a036c60b009e011c13686ed10b220ec372860f1efe17c4333813100da2bdc000406d809e011c30586e504da3dfc33386ed10b220ec30785f70be218544aa803110be1d341998277046601b47ba87a7102a03fc34186750d3a53647bd40ff8dca4ff2036c6ed10b220ec4aa8333050e0c14145404b80960ccc0008df3244e46940d48121075601b48c085f524ae1f3428e803681fb166401b4031809e010c01840cb875e370c6e3904720ea04840d6828f0f250196837885720060514431401b803600dc76285a301f9006e0328c3d0196006c03a812f061a2cfa065cb9300ca30f407f8c1519360c6c06540ffa10e03fa065cb3f00ca30f41848acc80cb010c6488065019615b480940cb9922404c4e481050ff2032a082cc912026) (q (ReplayFast.packedGroup 6 0x38542b480070ace055c1ae8df522da00447a181cf1aed00862b58013025e013200ac56d0ad6001c1b980151fbd007e0778085009500562b58c07002749a42b5801300be15a428f812f0296024406940138a820aa2003c013000e1b8c016851f1c9e02641354013800e147c2299240800f15ac0328569000e052c2b6807302a21b8c016851f0026512400a80fb0022045c06840158ad21b8c016851f0029004e2b4851f005a1b8c009801580b201f43378f7e80270ffc023401180fa09b43378d90800f15ac2b3802d000a1b8c28f85690ada150c039842b000e0084024804b016e00540188013101a20c403b8e150a7a22f404085f10c1a21042d087d5002243c2009c83b278e01fc29e81be800f00b40098001000a001c03340138a3e150c21580050ace09843228f810b6a203441880010256168400285690a3e150c21585b50ace15b4039812b016e01dc008c17d005e1772003c14906f2010c003400f8b46037a006c00f0022168c006400f8002004c00780ab074600942fd844d03de498400f900500ba00fc1f583a0804b033c00787a08003014401281c1002604c4000866700570dcc0444001804a004c0988001036a015439480ab002a01740048231007e02f4136807d06e6100470d839109f100960218050802b004c0388043001a004c01e4011802a004c185804e801b02540084001801e395c02b83a302ee02ac00684b7004a076c0ec845b00120a7401583970176053c039916f00021ac400f85410b16126c24e8d42800301cc8b78415001201fc0798033010200d40a585fb17fe00dc0008de7094a1274995403788d60ee2019c27f0072034420e801e8057002400780ab0d761ad435c88a7018a007c201802b087e10f42b28560804b0e8c04184b701e6395c1fd8227072e05cc35d86b50d7203148a08678801b003c02b83a3015600fc0ed800d098a02f401240018f020004029862b26a23ba2012c3a302ee131c0368325036500361d1800f0156015c01f845b03b2004401280b5078a465c0068213064a1cf403181531f3a2152012c00f00ae0e8c055803f03b2116c0ed80bd001e02ac02b80f700da235c35c8325114e1cf4031816902a500460078011015a036c07280e701d200940598043122900461d180830022016c0bb8033006e1aec0458397073600e417a8c56806f178401b405b8136030a008c3a30106003c02b8011014202cc05284fd1b59015e1d182bb07360e6435c942c802300cc1d1817700ae076422d88a700720e6c008808b014a19dc2a6809e80af1cc401fc21f026500ce046809d0149003e03483a30162004c391800f006600f62d0804a80670e8c05887230066168400740338616016a007c3a325a6025400780a502ee273c04e88e28027029c146803f010e06d40dc8033002602a401e8025224e015a019c28d0ace1b4c1468087063a025401f80c710e207ec34185a30066000c6eb8060818f418401483151c9609e2043c28d0ace0a3401f80250746031c144808703ba08a470084d30c92229c928405780ae222a059c0950165031607980e301d213ea061c0a3016501de23f8076818311d403b40bf88f601da05bc50300ed02d62c685d0806f166c01b40b38b3a00da052c59f006d028e25e8036814312fc01b409d898200da04dc5b9006d02560de8036811b14b401b408b8a5e00da03cc527006d01b61cf827280330d4400c40638a464192015c60704a100a6014802b0d06008c00280c7097a388c8c8842b09fe1a74425883b067e1852015c3a9005201b41e1402980f203bc2b380370b46018a003c06701de01b403a85a10e4600dc0158007027600a2042c26f0089006e042804e800b001400d4089800a03b2042c00504a501ce002807280ff00140aa407d800a21e2014c005005101c60028a6480df001460d406d800a2462035c00517dd019e0028b5880c700145bd4061800a2f2202dc0051591013e0028b2a8097001459d4049800a23aa022c00517b100ee0028c968067001463e4031800a2c12015c0051735009e0028a94804300145724015800a2ae2009c3911c0d00468808036801f148401b40078a42304c0dd8e15037e0cd2002c0050046001a002c0150022001c00283a9018e247c00787c504e2018c02f804b00e1003e3048e050566025400740078dca001c009804d00de0102009c00700de096c3728007000a1bb442c90711bfe095410b801100260dbc000830b004e2b8c13e8ad2800f008400386e500820132010c007002a004400294310bf637fc1248bd318260eec25b921b00420e9c023802b24ea01c406180bd222a22f409b8c6b01e21f6c1d6836480570e9c2ca8137272900860028dff2436005400883bb0bf61b9401580210222018c02f805b1ad63544336809b00e203c428787db03ae15dc9bb402b802200146ff8015182617ec12494310dca22f488989cd18d60bf40834007800a1b940f786e5009a0054376885920e2004400380ab0086032403c815a802b057403f86e5009a00540ae804e802b01bc08d4011802a00442b4811a802b004408d807f000a1b940248033009a00ec7314011805600c46978011219600541e085fb28620e8c222801f016e143c14080451ad6445406c4011802200aa018c005006201ac3728667219600ac009806704da015405593d31ee60dcc1fc83ff011a) (ReplayFast.packedGroup 4 0x12600040208009000a002c00680030b46001a004c0050099000e002800f0005001600580ab002200a401180a906320014398891f04aa43bc9be87cb00fe4344004807b04420a240d4897480230034035830f004d003e186804e800f17ec051801d235a3614201824f000d002e03a87270152003c00d400780f20402000c12f002609b42b58013000a15a4003801109fe00540008567012e15b43d887ed003e10ac00584d301724cac00b8018800304bc2b6856b0ad200440038013004200ac01280050a3e007c2158543027e3acc2f9800100fd00ae05b804a80031b7c009856b00e615a40088007002a008401280050a3e19147598f810f0a21bc2f880bf03022c8c00083a7041a176c9978047064e0114095803b25420ecc31c4025816e03ba010c57f0cde00aa00ac56b015e15ac0098015002200142b480070ace007e05b801e802b00442b58013000a15a4003851f0ace38540978015004217cc00b807e804302dc02580ef0406011200ac0110ad215ac27f80130002001c2b68375018201bc1f18fc11f7a1994237812712c5004600a856b002615a428f812f0ada000401080110086132426180251b7a179407a84f101fa3b744c283ff0b42023c0254025874e1bda008c0130ad615b4039812f0a3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36054 : (runProg 6 (evenMask 217) (s36054,get4 s36054 0) p36054).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h24 h28 h30 h46 h52 h56 h64 h78 h84 h90 h102 h107 h108 h117 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u88 := (R u24 Z1182 24)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36054 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z745 71),(R Z4784 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1653 u88 88),Z5545,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6904,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z161,(R Z3978 u84 84),Z161,Z161⟩,⟨Z935,(R Z5092 u84 84),Z935,Z935⟩,⟨Z1845,Z5818,Z1845,Z1845⟩,⟨(R (R u117 Z2771 117) u125 125),Z7112,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4283 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u24 Z1184 24),Z5229,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u56 Z2036 56),(R Z6646 u52 52),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R Z7270 u52 52),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4494,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5391 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 Z2282 108),Z6788,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3428,Z7541,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3691,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u78 Z788 78),Z4816,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u65 Z1698 65),Z5593,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2608 u118 118),(R Z6969 u52 52),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4121 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z973,(R Z5125 u84 84),Z973,Z973⟩,⟨(R u108 Z1861 108),Z5958,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u57 Z2941 57),(R Z7156 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4319,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),Z5257,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2115 121),(R Z6721 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3260 u125 125),(R Z7355 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u108 Z590 108),Z4624,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u126 Z1535 126),Z5423,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6819 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3491,Z7605,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3783,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z840 65),Z4881,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,Z5645,Z1746,Z1746⟩,⟨Z2648,Z7039,Z2648,Z2648⟩⟩,⟨⟨(R u78 Z290 78),(R Z4168 u84 84),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1076,(R Z5170 u84 84),Z1076,Z1076⟩,⟨(R u117 Z1914 117),Z6098,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7192 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z456,Z4382,Z456,Z456⟩,⟨(R Z1364 u28 28),Z5302,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2177 108),Z6742,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3324,(R Z7446 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z651,Z4668,Z651,Z651⟩,⟨Z1580,Z5465,Z1580,Z1580⟩,⟨Z2435,Z6850,Z2435,Z2435⟩,⟨Z3534,(R (R Z7739 u28 28) u52 52),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z882,(R Z5067 u84 84),Z882,Z882⟩,⟨(R Z1789 u43 43),Z5693,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2700,Z7075,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z321 71),Z4226,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u24 (R u7 Z1135 7) 24),(R Z5202 u90 90),(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨(R u7 Z1992 7),Z6422,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),Z7222,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4439,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1390,(R Z5346 u90 90),Z1390,Z1390⟩,⟨(R u107 Z2234 107),(R Z6762 u52 52),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3372,Z7473,Z3372,Z3372⟩⟩,⟨⟨Z705,(R Z4756 u84 84),Z705,Z705⟩,⟨Z1600,Z5501,Z1600,Z1600⟩,⟨(R u108 Z2486 108),Z6884,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3593,(R (R Z7766 u28 28) u52 52),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3649,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z751 71),(R Z4791 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1657 u88 88),Z5560,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6912,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z165,Z3990,Z165,Z165⟩,⟨Z942,(R Z5102 u84 84),Z942,Z942⟩,⟨(R u108 Z1849 108),Z5827,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u56 Z2834 56),(R Z7131 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u24 (R u7 Z342 7) 24),(R Z4287 u90 90),(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,⟨(R u24 Z1193 24),Z5235,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R Z2052 u38 38),Z6670,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7275,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z577,Z4510,Z577,Z577⟩,⟨Z1476,(R Z5397 u90 90),Z1476,Z1476⟩,⟨(R u108 Z2288 108),(R Z6796 u28 28),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3437,(R Z7559 u52 52),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3752,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u78 Z797 78),Z4825,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1706,Z5610,Z1706,Z1706⟩,⟨Z2629,(R Z6996 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4131 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,(R Z5131 u84 84),Z1044,Z1044⟩,⟨Z1867,Z5978,Z1867,Z1867⟩,⟨(R u121 Z2949 121),(R Z7161 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4332,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1296,Z5272,Z1296,Z1296⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6726,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3294 126),Z7398,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z599,Z4632,Z599,Z599⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5431,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2404,Z6824,Z2404,Z2404⟩,⟨Z3501,Z7613,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z849 65),Z4892,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1752,Z5666,Z1752,Z1752⟩,⟨Z2655,Z7046,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z304 7),(R Z4189 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5176 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z1963 102),Z6214,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z3020 57),Z7197,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z470,Z4391,Z470,Z470⟩,⟨Z1372,(R Z5320 u90 90),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6747,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3328,(R Z7452 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z683 78),Z4688,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1584,Z5471,Z1584,Z1584⟩,⟨(R u107 Z2440 107),Z6860,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3550,(R Z7745 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,(R (R Z5073 u84 84) u90 90),Z909,Z909⟩,⟨Z1794,Z5707,Z1794,Z1794⟩,⟨(R (R Z2715 u84 84) u120 120),Z7081,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4247,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),Z5208,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),Z6446,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7250 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z526 107),Z4451,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1426,(R Z5356 u90 90),Z1426,Z1426⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6772,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3382,Z7482,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z714 7),(R Z4762 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1604,Z5511,Z1604,Z1604⟩,⟨(R u108 Z2498 108),Z6888,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3608,Z7798,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3658,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z777,(R Z4797 u90 90),Z777,Z777⟩,⟨(R u1 Z1666 1),Z5570,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6926,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R Z188 u84 84),Z4010,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z958,(R Z5108 u84 84),Z958,Z958⟩,⟨(R u108 Z1853 108),Z5841,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u117 Z2865 117),(R Z7143 u52 52),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4294 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u56 (R u24 Z1202 24) 56),Z5241,(R u56 (R u24 Z1202 24) 56),(R u56 (R u24 Z1202 24) 56)⟩,⟨(R u102 Z2069 102),(R Z6710 u52 52),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3246,Z7284,Z3246,Z3246⟩⟩,⟨⟨(R u108 Z581 108),Z4564,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1487,(R Z5403 u90 90),Z1487,Z1487⟩,⟨Z2306,(R Z6804 u52 52),Z2306,Z2306⟩,⟨Z3446,(R Z7590 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z804,Z4839,Z804,Z804⟩,⟨(R Z1734 u38 38),Z5626,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2635 u52 52),(R Z7007 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4139 u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u117 Z1053 117),(R Z5149 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1895 u38 38) u53 53),Z6006,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u121 Z2955 121),(R Z7170 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4344,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5286,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2136,Z6732,Z2136,Z2136⟩,⟨(R Z3315 u120 120),(R Z7413 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z625,Z4647,Z625,Z625⟩,⟨Z1560,Z5437,Z1560,Z1560⟩,⟨(R Z2423 u43 43),(R Z6841 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3517,Z7624,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z856 65),(R (R Z5057 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1757 102),Z5681,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2659,(R Z7058 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z309 7),Z4197,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1119,(R Z5185 u84 84),Z1119,Z1119⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z6362 u28 28),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u57 Z3033 57),Z7210,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z484 78),Z4399,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1378,(R Z5328 u90 90),Z1378,Z1378⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6751,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3339,(R Z7459 u52 52),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z690 78),Z4704,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1589,Z5483,Z1589,Z1589⟩,⟨Z2451,Z6866,Z2451,Z2451⟩,⟨Z3568,(R Z7751 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3883,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5078 u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1814,Z5768,Z1814,Z1814⟩,⟨(R u117 Z2757 117),Z7092,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4259 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),Z5215,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2013 71),(R (R Z6562 u28 28) u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u108 Z3107 108),(R Z7256 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u107 Z538 107),Z4467,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1443 u90 90),(R Z5362 u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6779,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3388,Z7496,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z722 7),Z4769,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5522,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z6893,Z2507,Z2507⟩,⟨Z3615,(R Z7810 u52 52),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3666,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z783,Z4807,Z783,Z783⟩,⟨(R u65 Z1689 65),Z5579,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2590,Z6947,Z2590,Z2590⟩⟩,⟨⟨(R Z192 u84 84),Z4030,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z967 u84 84),(R Z5117 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1857,Z5855,Z1857,Z1857⟩,⟨(R Z2876 u120 120),Z7151,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4308 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1242 57),Z5250,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),Z6716,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3256,Z7314,Z3256,Z3256⟩⟩,⟨⟨Z586,Z4582,Z586,Z586⟩,⟨(R Z1497 u125 125),(R Z5411 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6811,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3471,(R (R Z7595 u28 28) u52 52),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3775,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z817 1),Z4847,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1739 102),Z5636,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2644,Z7021,Z2644,Z2644⟩⟩,⟨⟨(R u102 Z286 102),(R Z4150 u84 84),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u117 Z1062 117),(R Z5155 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u102 Z1902 102),Z6026,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2962 121),Z7183,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4370,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,Z5293,Z1358,Z1358⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6738 u28 28),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3320,(R Z7421 u52 52),Z3320,Z3320⟩⟩,⟨⟨(R u78 Z631 78),Z4654,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1571,Z5446,Z1571,Z1571⟩,⟨Z2429,(R (R Z6846 u28 28) u52 52),Z2429,Z2429⟩,⟨Z3524,(R (R Z7650 u28 28) u52 52),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z875,(R Z5061 u84 84),Z875,Z875⟩,⟨Z1768,Z5687,Z1768,Z1768⟩,⟨Z2663,Z7068,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z317 7),Z4208,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1127 u118 118),(R Z5196 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1984 7),(R Z6394 u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3055 121),Z7218,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z499,Z4415,Z499,Z499⟩,⟨Z1385,(R Z5338 u90 90),Z1385,Z1385⟩,⟨(R u107 Z2228 107),Z6757,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3353,Z7467,Z3353,Z3353⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4751 u84 84),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1594,Z5492,Z1594,Z1594⟩,⟨Z2463,Z6875,Z2463,Z2463⟩,⟨Z3575,(R Z7756 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3907,Z141,Z141⟩,⟨Z922,(R (R Z5086 u84 84) u90 90),Z922,Z922⟩,⟨Z1825,Z5778,Z1825,Z1825⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7100,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z334,(R Z4266 u90 90),Z334,Z334⟩,⟨(R u71 Z1172 71),Z5223,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),Z6610,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3119,Z7264,Z3119,Z3119⟩⟩,⟨⟨Z548,Z4484,Z548,Z548⟩,⟨Z1447,(R Z5377 u90 90),Z1447,Z1447⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6784,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3422,(R Z7524 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z736 71),Z4774,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1639,Z5530,Z1639,Z1639⟩,⟨(R u121 Z2535 121),Z6898,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z746 71),(R Z4785 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1654 u88 88),Z5549,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u121 Z2547 121),Z6909,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z162,(R Z3980 u84 84),Z162,Z162⟩,⟨Z938,(R Z5094 u84 84),Z938,Z938⟩,⟨(R u108 Z1846 108),Z5821,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2825,(R Z7128 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z339 7),(R Z4284 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u24 Z1187 24),Z5230,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u56 Z2047 56),Z6650,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3211,Z7271,Z3211,Z3211⟩⟩,⟨⟨Z574,Z4495,Z574,Z574⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5392 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 Z2285 108),Z6790,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3430,Z7547,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3692,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z790,Z4818,Z790,Z790⟩,⟨(R u65 Z1700 65),Z5596,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2611 u118 118),(R Z6972 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4126 u84 84) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u24 Z976 24),(R Z5126 u84 84),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u108 Z1862 108),Z5962,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 Z2946 57),Z7157,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4322,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1279 121),Z5269,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2117 121),Z6723,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3263 u125 125),(R Z7357 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u108 Z591 108),Z4627,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5424,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6821,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3495,Z7607,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3784,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z843 65),Z4882,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1749 102),Z5652,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2649,Z7040,Z2649,Z2649⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R Z4171 u84 84),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u24 Z1077 24),(R Z5171 u84 84),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u102 Z1951 102),Z6138,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7193,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z460,Z4383,Z460,Z460⟩,⟨Z1368,Z5305,Z1368,Z1368⟩,⟨(R Z2187 u110 110),Z6743,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3325,(R Z7448 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z679 78),Z4670,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1581,Z5466,Z1581,Z1581⟩,⟨Z2437,Z6851,Z2437,Z2437⟩,⟨Z3545,(R Z7740 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z884,(R Z5068 u84 84),Z884,Z884⟩,⟨(R Z1790 u43 43),Z5696,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2706,Z7077,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z322 71),Z4230,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u24 (R u7 Z1137 7) 24),(R Z5203 u90 90),(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨(R u7 Z1993 7),Z6426,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7224,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4442,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1391,(R Z5351 u90 90),Z1391,Z1391⟩,⟨(R u107 Z2235 107),Z6764,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3373,Z7474,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z707 7),(R Z4758 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1601,Z5502,Z1601,Z1601⟩,⟨(R u108 Z2487 108),Z6885,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3594,(R (R Z7768 u28 28) u52 52),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3651,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z754,(R Z4792 u90 90),Z754,Z754⟩,⟨(R Z1658 u88 88),Z5564,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2560,Z6914,Z2560,Z2560⟩⟩,⟨⟨Z166,Z3994,Z166,Z166⟩,⟨Z943,(R Z5103 u84 84),Z943,Z943⟩,⟨Z1850,Z5830,Z1850,Z1850⟩,⟨(R u117 Z2862 117),(R Z7132 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4288 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u56 (R u24 Z1195 24) 56),Z5237,(R u56 (R u24 Z1195 24) 56),(R u56 (R u24 Z1195 24) 56)⟩,⟨(R u102 Z2057 102),(R Z6682 u52 52),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7276 u52 52),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z578,Z4558,Z578,Z578⟩,⟨Z1481,(R Z5398 u90 90),Z1481,Z1481⟩,⟨(R u108 Z2294 108),Z6799,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3441,(R Z7568 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3754,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u78 Z798 78),Z4826,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1712,Z5611,Z1712,Z1712⟩,⟨Z2632,(R Z6998 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4135 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1046 u53 53),(R Z5132 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1871,(R Z5990 u28 28),Z1871,Z1871⟩,⟨(R u121 Z2951 121),Z7164,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4339,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5275,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6728,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3302 126),Z7404,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z615,Z4642,Z615,Z615⟩,⟨Z1553,Z5433,Z1553,Z1553⟩,⟨Z2409,(R Z6827 u52 52),Z2409,Z2409⟩,⟨Z3503,Z7615,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3827,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z851 65),Z4893,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1754,Z5670,Z1754,Z1754⟩,⟨Z2656,Z7048,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z305 7),(R Z4190 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1107,(R Z5177 u84 84),Z1107,Z1107⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),(R Z6226 u52 52),(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R u57 Z3022 57),Z7199,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z473 78),Z4392,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1373,(R Z5321 u90 90),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6748,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3333,Z7453,Z3333,Z3333⟩⟩,⟨⟨(R u78 Z684 78),Z4691,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1585,Z5472,Z1585,Z1585⟩,⟨Z2441,(R Z6861 u52 52),Z2441,Z2441⟩,⟨Z3563,(R (R Z7746 u28 28) u52 52),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3880,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5074 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z1796 107),Z5762,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2716 u84 84),Z7082,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z327 71),Z4248,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),Z5210,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2007 71),(R Z6486 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7252 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z529 107),Z4462,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1427,(R Z5357 u90 90),Z1427,Z1427⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6773,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3384,(R Z7486 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z716 7),(R Z4766 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1605,Z5514,Z1605,Z1605⟩,⟨(R u108 Z2499 108),Z6889,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3609,Z7800,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z779 u14 14),(R Z4798 u90 90),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u1 Z1672 1),Z5571,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6939,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z189,Z4018,Z189,Z189⟩,⟨Z961,(R Z5109 u84 84),Z961,Z961⟩,⟨Z1854,Z5842,Z1854,Z1854⟩,⟨(R u117 Z2866 117),Z7145,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4295 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u24 Z1203 24),Z5245,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u102 Z2071 102),Z6713,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3247,(R Z7285 u52 52),Z3247,Z3247⟩⟩,⟨⟨(R u108 Z582 108),Z4567,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1490,(R Z5406 u90 90),Z1490,Z1490⟩,⟨Z2310,(R Z6808 u28 28),Z2310,Z2310⟩,⟨Z3447,(R Z7591 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z809,Z4841,Z809,Z809⟩,⟨(R Z1735 u38 38),Z5630,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2640,Z7011,Z2640,Z2640⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4142 u84 84),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u117 Z1056 117),(R Z5150 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1897 u53 53),Z6010,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2956 121),Z7173,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4347,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,Z5290,Z1341,Z1341⟩,⟨(R u46 Z2141 46),Z6733,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3317,Z7415,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z626 78),Z4650,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1566,Z5441,Z1566,Z1566⟩,⟨(R Z2426 u43 43),(R Z6842 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3519,(R Z7625 u52 52),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3833,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z859,(R Z5058 u84 84),Z859,Z859⟩,⟨Z1758,Z5682,Z1758,Z1758⟩,⟨Z2660,Z7062,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z314 7),Z4199,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5193 u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z6370,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R u121 Z3046 121),Z7212,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z490 u90 90),Z4402,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1379,(R Z5330 u90 90),Z1379,Z1379⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6752,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3341,Z7461,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z692 78),Z4707,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1590,Z5486,Z1590,Z1590⟩,⟨Z2454,(R Z6867 u52 52),Z2454,Z2454⟩,⟨Z3569,(R (R Z7752 u28 28) u52 52),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3886,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z915 u90 90),(R (R Z5080 u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1818,Z5772,Z1818,Z1818⟩,⟨(R u117 Z2758 117),(R Z7093 u52 52),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4262 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),Z5216,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),Z6582,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u108 Z3114 108),Z7258,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z540,Z4474,Z540,Z540⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5374 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6780,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3390,(R Z7499 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z723 7),Z4770,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1633,Z5524,Z1633,Z1633⟩,⟨(R u57 Z2509 57),Z6894,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,(R Z7825 u52 52),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z784 u14 14),Z4811,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R u65 Z1692 65),Z5586,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,(R Z6949 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R Z193 u84 84),Z4042,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z968 u84 84),(R Z5119 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u108 Z1858 108),Z5862,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u56 (R u24 Z2888 24) 56),Z7152,(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩⟩,⟨⟨(R Z386 u88 88),(R Z4310 u90 90),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u57 Z1248 57),Z5251,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2093 57),Z6717,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3257,(R Z7322 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u108 Z587 108),Z4583,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R Z1498 u125 125),(R Z5417 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6812,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3472,(R Z7596 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z35,Z3776,Z35,Z35⟩,⟨(R u1 Z823 1),Z4848,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1741,Z5637,Z1741,Z1741⟩,⟨Z2645,(R Z7029 u52 52),Z2645,Z2645⟩⟩,⟨⟨(R u78 Z287 78),(R Z4151 u84 84),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u117 Z1064 117),(R Z5156 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6030,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u121 Z2963 121),Z7185,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4371,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1359,Z5296,Z1359,Z1359⟩,⟨(R u108 Z2164 108),Z6739,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3321,Z7427,Z3321,Z3321⟩⟩,⟨⟨(R u78 Z632 78),Z4655,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1574,Z5448,Z1574,Z1574⟩,⟨Z2430,(R Z6847 u28 28),Z2430,Z2430⟩,⟨Z3528,(R Z7733 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z877,(R Z5063 u84 84),Z877,Z877⟩,⟨Z1771,Z5688,Z1771,Z1771⟩,⟨Z2664,Z7069,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z318 71),Z4214,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z5198 u90 90),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u7 Z1986 7),Z6398,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7219,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z514,Z4419,Z514,Z514⟩,⟨Z1386,(R Z5340 u90 90),Z1386,Z1386⟩,⟨(R u107 Z2230 107),Z6758,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3355,Z7468,Z3355,Z3355⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4752 u84 84) u90 90),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1595,Z5493,Z1595,Z1595⟩,⟨(R u46 Z2469 46),(R Z6876 u52 52),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3579,(R (R Z7757 u28 28) u52 52),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z156,Z3927,Z156,Z156⟩,⟨Z924,(R (R Z5087 u84 84) u90 90),Z924,Z924⟩,⟨Z1831,Z5781,Z1831,Z1831⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7102,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4268 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),Z5225,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),(R Z6622 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3200 126),Z7265,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z551,Z4486,Z551,Z551⟩,⟨Z1461,(R Z5380 u90 90),Z1461,Z1461⟩,⟨(R u108 Z2279 108),Z6785,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3424,(R Z7525 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z739 71),Z4777,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1642,Z5531,Z1642,Z1642⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6899 u52 52),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),(R Z4786 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1655,Z5550,Z1655,Z1655⟩,⟨(R u121 Z2548 121),Z6910,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z163,(R Z3986 u90 90),Z163,Z163⟩,⟨Z940,(R Z5095 u84 84),Z940,Z940⟩,⟨Z1847,Z5822,Z1847,Z1847⟩,⟨(R u56 Z2830 56),(R Z7129 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),(R Z4285 u90 90),(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,⟨(R u56 (R u24 Z1189 24) 56),Z5233,(R u56 (R u24 Z1189 24) 56),(R u56 (R u24 Z1189 24) 56)⟩,⟨(R u56 Z2049 56),Z6654,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3231,Z7272,Z3231,Z3231⟩⟩,⟨⟨Z575,Z4506,Z575,Z575⟩,⟨(R Z1473 u61 61),(R Z5395 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u108 Z2286 108),(R Z6791 u52 52),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3433,Z7552,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3696,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u78 Z795 78),Z4820,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u65 Z1701 65),Z5597,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2612 u118 118),(R Z6993 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4127 u84 84) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u24 Z982 24),(R Z5128 u84 84),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1863,Z5970,Z1863,Z1863⟩,⟨(R u57 Z2947 57),Z7158,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4330,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),Z5270,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2119 121),Z6724,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3291 126),(R Z7359 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u108 Z592 108),Z4630,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u126 Z1541 126),Z5425,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6822,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3498,Z7609,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3787,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z845 65),Z4884,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1750 102),Z5664,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2651,(R Z7043 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u102 Z292 102),(R Z4182 u84 84),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u24 Z1079 24),(R Z5172 u84 84),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u102 Z1954 102),(R Z6162 u52 52),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z3018,Z7194,Z3018,Z3018⟩⟩,⟨⟨(R Z462 u14 14),Z4384,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1369,(R Z5314 u90 90),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6745,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3326,(R Z7450 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z680 78),Z4675,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1582,Z5467,Z1582,Z1582⟩,⟨(R u107 Z2438 107),(R Z6854 u52 52),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3546,(R Z7741 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z87,Z3866,Z87,Z87⟩,⟨Z887,(R Z5071 u84 84),Z887,Z887⟩,⟨(R Z1791 u43 43),Z5697,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2713 u120 120),Z7079,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4231,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u24 (R u7 Z1139 7) 24),(R Z5206 u90 90),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨(R u7 Z1995 7),Z6430,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3071,Z7231,Z3071,Z3071⟩⟩,⟨⟨Z522,Z4447,Z522,Z522⟩,⟨Z1392,(R Z5353 u90 90),Z1392,Z1392⟩,⟨(R u107 Z2241 107),(R Z6769 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3375,(R Z7477 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z710 7),(R Z4760 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1602,Z5508,Z1602,Z1602⟩,⟨Z2489,Z6886,Z2489,Z2489⟩,⟨Z3596,Z7769,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3653,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,(R Z4793 u90 90),Z758,Z758⟩,⟨Z1659,Z5565,Z1659,Z1659⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6916,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z182,Z3999,Z182,Z182⟩,⟨Z954,(R Z5105 u84 84),Z954,Z954⟩,⟨Z1851,Z5837,Z1851,Z1851⟩,⟨(R u117 Z2863 117),(R (R Z7135 u28 28) u52 52),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u24 (R u7 Z344 7) 24),(R Z4289 u90 90),(R u24 (R u7 Z344 7) 24),(R u24 (R u7 Z344 7) 24)⟩,⟨(R u56 (R u24 Z1197 24) 56),Z5239,(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨(R u102 Z2058 102),Z6686,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7277,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z579 108),Z4560,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1484,(R Z5401 u90 90),Z1484,Z1484⟩,⟨Z2295,Z6800,Z2295,Z2295⟩,⟨Z3443,(R Z7588 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u78 Z799 78),Z4832,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1714,Z5615,Z1714,Z1714⟩,⟨Z2633,(R (R Z6999 u28 28) u52 52),Z2633,Z2633⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4136 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1049 u53 53),(R Z5136 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1893 u38 38),Z5998,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2952 121),(R Z7165 u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4340,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5276,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),(R Z6729 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3303 126),Z7406,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z620 u14 14),Z4643,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1554,Z5435,Z1554,Z1554⟩,⟨Z2411,(R Z6839 u28 28),Z2411,Z2411⟩,⟨Z3505,(R Z7616 u52 52),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3828,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z853 65),Z4896,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1755 102),Z5671,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2657,Z7050,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z306 7),(R Z4191 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1108,(R Z5181 u84 84),Z1108,Z1108⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6342 u52 52),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u57 Z3029 57),(R Z7200 u52 52),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z477 78),Z4394,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1375,(R Z5325 u90 90),Z1375,Z1375⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6749,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3335,Z7454,Z3335,Z3335⟩⟩,⟨⟨(R u78 Z686 78),Z4702,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1586,Z5481,Z1586,Z1586⟩,⟨(R u107 Z2444 107),Z6862,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3564,(R Z7747 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5075 u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u107 Z1799 107),Z5766,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7088,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4255 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),Z5212,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2010 71),(R Z6542 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7254 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z531,Z4463,Z531,Z531⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5358 u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6774,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3385,(R Z7491 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z719 7),(R Z4767 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1606,Z5515,Z1606,Z1606⟩,⟨Z2500,(R Z6891 u28 28),Z2500,Z2500⟩,⟨Z3611,(R Z7801 u52 52),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z780 u14 14),Z4800,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u1 Z1674 1),Z5575,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6941,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z190 u84 84),Z4022,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z964 u84 84),(R Z5113 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z1855 108),Z5845,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2868,Z7147,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z365 71),(R Z4306 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,Z5246,Z1235,Z1235⟩,⟨(R Z2081 u120 120),Z6714,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3254,Z7286,Z3254,Z3254⟩⟩,⟨⟨Z583,Z4570,Z583,Z583⟩,⟨(R Z1495 u125 125),(R Z5407 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2334,Z6809,Z2334,Z2334⟩,⟨Z3469,(R Z7592 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z811,Z4842,Z811,Z811⟩,⟨(R Z1737 u38 38),Z5631,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2642,Z7015,Z2642,Z2642⟩⟩,⟨⟨(R Z270 u38 38),(R Z4143 u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u117 Z1058 117),(R Z5151 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u102 Z1899 102),Z6018,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2957 121),Z7180,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4362,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1352,Z5291,Z1352,Z1352⟩,⟨Z2145,Z6734,Z2145,Z2145⟩,⟨Z3318,Z7416,Z3318,Z3318⟩⟩,⟨⟨(R u78 Z628 78),Z4651,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1568,Z5442,Z1568,Z1568⟩,⟨(R Z2427 u43 43),(R Z6843 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3521,(R Z7644 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z864,(R Z5059 u84 84),Z864,Z864⟩,⟨Z1762,Z5685,Z1762,Z1762⟩,⟨Z2661,Z7063,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z315 7),Z4203,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5194 u90 90),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z1977,Z6374,Z1977,Z1977⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7213 u52 52),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z493,Z4403,Z493,Z493⟩,⟨Z1381,(R Z5333 u90 90),Z1381,Z1381⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z6754 u28 28),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3351,Z7463,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z695 78),Z4730,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1591,Z5487,Z1591,Z1591⟩,⟨(R u46 Z2456 46),Z6868,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3570,(R Z7753 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3895,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5081 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1819,Z5773,Z1819,Z1819⟩,⟨(R u117 Z2761 117),(R Z7097 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4263 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),Z5220,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),(R Z6594 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u108 Z3116 108),Z7260,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z546,Z4482,Z546,Z546⟩,⟨(R Z1445 u84 84),(R Z5375 u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6781,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3413,(R Z7502 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z725 7),Z4771,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1635,Z5525,Z1635,Z1635⟩,⟨(R u57 Z2515 57),Z6895,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3619,(R Z7830 u52 52),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u78 Z785 78),Z4813,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u65 Z1694 65),Z5590,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,(R Z6961 u28 28),Z2602,Z2602⟩⟩,⟨⟨Z194,Z4044,Z194,Z194⟩,⟨Z969,(R Z5120 u84 84),Z969,Z969⟩,⟨(R u108 Z1859 108),Z5868,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7153,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z387,(R Z4311 u90 90),Z387,Z387⟩,⟨(R u121 Z1274 121),Z5252,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2100 57),Z6718,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3258 u125 125),Z7337,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u108 Z588 108),Z4584,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R Z1499 u125 125),Z5419,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6813,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3475,Z7598,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3778,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z825 1),Z4866,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1743 102),Z5641,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2646,Z7030,Z2646,Z2646⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),(R Z4162 u84 84),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u117 Z1067 117),(R Z5165 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6082,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7188,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z436,Z4374,Z436,Z436⟩,⟨Z1361,Z5297,Z1361,Z1361⟩,⟨(R u108 Z2166 108),Z6740,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3322,(R Z7444 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z635 78),Z4666,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1575,Z5452,Z1575,Z1575⟩,⟨Z2431,Z6848,Z2431,Z2431⟩,⟨Z3530,(R Z7734 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z879,(R Z5065 u84 84),Z879,Z879⟩,⟨(R Z1787 u43 43),Z5691,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2665,(R Z7072 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z319 71),Z4215,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1129,(R Z5200 u90 90),Z1129,Z1129⟩,⟨(R u7 Z1987 7),(R Z6410 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3057 121),Z7220,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4422,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1388,(R Z5342 u90 90),Z1388,Z1388⟩,⟨(R u107 Z2232 107),Z6759,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3357,Z7469,Z3357,Z3357⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4754 u84 84),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1597,Z5497,Z1597,Z1597⟩,⟨(R (R Z2479 u44 44) u64 64),Z6877,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3589,(R Z7760 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z159,Z3947,Z159,Z159⟩,⟨Z926,(R Z5089 u84 84),Z926,Z926⟩,⟨(R (R Z1839 u44 44) u52 52),Z5788,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7104,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4274 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),Z5227,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),Z6626,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3203 126),Z7267,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z557,Z4490,Z557,Z557⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5381 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2280 108),Z6786,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3425,(R Z7526 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z740 71),Z4778,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1644,Z5543,Z1644,Z1644⟩,⟨(R u121 Z2541 121),Z6900,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3647,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),(R Z4789 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1656 u88 88),Z5559,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6911,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z164,(R Z3988 u90 90),Z164,Z164⟩,⟨Z941,(R Z5096 u84 84),Z941,Z941⟩,⟨Z1848,Z5826,Z1848,Z1848⟩,⟨(R u56 Z2833 56),(R Z7130 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4286 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u56 (R u24 Z1191 24) 56),Z5234,(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨(R u56 Z2050 56),(R Z6666 u52 52),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7273,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z576 108),Z4508,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1475,(R Z5396 u90 90),Z1475,Z1475⟩,⟨(R u108 Z2287 108),Z6794,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3434,Z7558,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3708,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u78 Z796 78),Z4824,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u65 Z1704 65),Z5609,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,(R Z6994 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4130 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R Z5130 u84 84),Z1023,Z1023⟩,⟨(R u108 Z1864 108),Z5974,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7160,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z401 1),Z4331,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1282 u90 90),Z5271,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6725,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3293 126),Z7370,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z593,Z4631,Z593,Z593⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5429,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2401,Z6823,Z2401,Z2401⟩,⟨Z3500,Z7612,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3789,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z847 65),Z4887,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1751 102),Z5665,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2652,Z7045,Z2652,Z2652⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R Z4183 u84 84),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u24 Z1088 24),(R Z5173 u84 84),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u102 Z1957 102),Z6202,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z3019 57),Z7195,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z467 78),Z4390,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1370,(R Z5315 u90 90),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6746 u52 52),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3327,(R (R Z7451 u28 28) u52 52),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z681 78),Z4687,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1583,Z5468,Z1583,Z1583⟩,⟨(R u107 Z2439 107),Z6857,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3547,(R Z7743 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨Z897,(R Z5072 u84 84),Z897,Z897⟩,⟨Z1792,Z5700,Z1792,Z1792⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7080 u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4235,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R Z5207 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),(R Z6442 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7249 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z523 107),Z4450,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1393,(R Z5355 u90 90),Z1393,Z1393⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6771,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3380,(R Z7481 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z713 7),(R Z4761 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1603,Z5509,Z1603,Z1603⟩,⟨(R u108 Z2497 108),Z6887,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3606,(R Z7780 u52 52),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3656,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z776,(R Z4794 u90 90),Z776,Z776⟩,⟨(R u1 Z1663 1),Z5566,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6920,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z185,Z4002,Z185,Z185⟩,⟨Z956,(R Z5107 u84 84),Z956,Z956⟩,⟨(R u108 Z1852 108),Z5838,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u117 Z2864 117),Z7138,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4291 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u56 (R u24 Z1200 24) 56),Z5240,(R u56 (R u24 Z1200 24) 56),(R u56 (R u24 Z1200 24) 56)⟩,⟨(R u102 Z2067 102),(R Z6702 u52 52),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3245,Z7278,Z3245,Z3245⟩⟩,⟨⟨Z580,Z4562,Z580,Z580⟩,⟨Z1485,(R Z5402 u90 90),Z1485,Z1485⟩,⟨(R u46 Z2299 46),Z6801,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3445,(R Z7589 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3757,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u78 Z800 78),Z4836,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1726,Z5625,Z1726,Z1726⟩,⟨(R Z2634 u52 52),Z7003,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z247,(R Z4138 u84 84),Z247,Z247⟩,⟨Z1051,(R Z5137 u84 84),Z1051,Z1051⟩,⟨(R (R Z1894 u38 38) u53 53),Z6002,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z2953 121),Z7166,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4342,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5285,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2128 121),Z6731,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3306 126),(R Z7409 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z621 u14 14),Z4644,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1557,Z5436,Z1557,Z1557⟩,⟨Z2417,(R Z6840 u28 28),Z2417,Z2417⟩,⟨Z3506,Z7618,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z854 65),Z4903,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1756 102),Z5680,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2658,(R Z7051 u52 52),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z308 7),Z4195,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1110,(R Z5182 u84 84),Z1110,Z1110⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z6350,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R u57 Z3031 57),Z7208,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u78 Z479 78),Z4396,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1376,(R Z5326 u90 90),Z1376,Z1376⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6750,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3337,Z7456,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z689 78),Z4703,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1588,Z5482,Z1588,Z1588⟩,⟨(R u107 Z2446 107),Z6864,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3566,(R Z7749 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3882,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z913 u84 84),(R (R Z5076 u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u107 Z1805 107),Z5767,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7090,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4258 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),Z5214,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2012 71),(R Z6550 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u108 Z3105 108),(R (R Z7255 u28 28) u52 52),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u107 Z535 107),Z4466,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5361 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6776,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3386,Z7494,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z720 7),(R Z4768 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u24 Z1614 24),Z5519,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R Z2504 u110 110),Z6892,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3613,Z7809,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3665,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z782 u14 14),Z4801,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u1 Z1675 1),Z5576,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2589,Z6945,Z2589,Z2589⟩⟩,⟨⟨(R Z191 u84 84),Z4026,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z966 u84 84),(R Z5115 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1856,Z5852,Z1856,Z1856⟩,⟨Z2869,Z7149,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z367 71),(R Z4307 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1239 57),Z5248,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,Z6715,Z2083,Z2083⟩,⟨Z3255,(R Z7290 u52 52),Z3255,Z3255⟩⟩,⟨⟨(R u108 Z585 108),Z4571,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R Z1496 u125 125),(R Z5410 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2336,Z6810,Z2336,Z2336⟩,⟨Z3470,(R Z7594 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),Z4843,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1738 u38 38),Z5632,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2643,Z7017,Z2643,Z2643⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R Z4144 u84 84),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1060,(R Z5152 u84 84),Z1060,Z1060⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z6022 u52 52),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u121 Z2961 121),Z7181,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4364,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1355,Z5292,Z1355,Z1355⟩,⟨(R u46 Z2154 46),Z6735,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3319,Z7418,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z629 78),Z4652,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1569,Z5444,Z1569,Z1569⟩,⟨(R u107 Z2428 107),(R Z6845 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3522,(R Z7645 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z873,(R Z5060 u84 84),Z873,Z873⟩,⟨Z1765,Z5686,Z1765,Z1765⟩,⟨Z2662,Z7065,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z316 7),Z4206,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z5195 u90 90),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u7 Z1981 7),Z6382,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3048 121),(R Z7217 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z496,Z4414,Z496,Z496⟩,⟨Z1384,(R Z5334 u90 90),Z1384,Z1384⟩,⟨(R u107 Z2226 107),Z6756,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3352,Z7465,Z3352,Z3352⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4731,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1592,Z5488,Z1592,Z1592⟩,⟨(R u46 Z2458 46),Z6869,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3572,(R Z7754 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3903 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,(R (R Z5082 u84 84) u90 90),Z917,Z917⟩,⟨Z1822,Z5777,Z1822,Z1822⟩,⟨(R u117 Z2764 117),Z7098,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4264 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),Z5221,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),Z6602,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u108 Z3117 108),Z7262,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z547,Z4483,Z547,Z547⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5376 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z6783 u28 28),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3415,Z7506,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z733 71),Z4772,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1638,Z5526,Z1638,Z1638⟩,⟨(R u57 Z2516 57),Z6896,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3620,(R Z7846 u52 52),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u78 Z787 78),Z4814,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u65 Z1695 65),Z5592,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2607 u118 118),Z6964,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4046,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u24 Z971 24),(R Z5121 u84 84),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1860,Z5954,Z1860,Z1860⟩,⟨(R u57 Z2939 57),Z7155,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4318,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),Z5256,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6719,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3259 u125 125),(R Z7354 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z589,Z4586,Z589,Z589⟩,⟨(R u126 Z1530 126),Z5421,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6816 u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3489,(R Z7603 u52 52),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3780,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z827 1),Z4878,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1744 102),Z5642,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2647,Z7038,Z2647,Z2647⟩⟩,⟨⟨(R u102 Z289 102),(R Z4164 u84 84),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1070,(R Z5166 u84 84),Z1070,Z1070⟩,⟨(R u117 Z1911 117),(R Z6094 u52 52),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7189,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z440,Z4375,Z440,Z440⟩,⟨(R Z1363 u28 28),Z5301,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2171,Z6741,Z2171,Z2171⟩,⟨Z3323,(R Z7445 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z641,Z4667,Z641,Z641⟩,⟨Z1578,Z5453,Z1578,Z1578⟩,⟨(R u107 Z2433 107),Z6849,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3531,(R Z7736 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z880,(R Z5066 u84 84),Z880,Z880⟩,⟨Z1788,Z5692,Z1788,Z1788⟩,⟨Z2695,Z7074,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z320 71),Z4223,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u24 (R u7 Z1132 7) 24),(R Z5201 u90 90),(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨(R u7 Z1990 7),Z6418,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7221,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z517 u43 43),Z4431,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1389,(R Z5344 u90 90),Z1389,Z1389⟩,⟨(R u107 Z2233 107),Z6761,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3359,(R Z7472 u52 52),Z3359,Z3359⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4755 u84 84),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1598,Z5498,Z1598,Z1598⟩,⟨(R u108 Z2485 108),(R Z6881 u52 52),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3591,(R (R Z7761 u28 28) u52 52),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z160,Z3955,Z160,Z160⟩,⟨Z932,(R Z5090 u84 84),Z932,Z932⟩,⟨(R (R Z1844 u44 44) u52 52),Z5817,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7105 u52 52),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),(R Z4275 u90 90),(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,⟨(R u24 Z1183 24),Z5228,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2030,Z6634,Z2030,Z2030⟩,⟨(R u126 Z3206 126),Z7269,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4492,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5390 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2281 108),Z6787,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3427,(R (R Z7529 u28 28) u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z742 71),Z4782,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1651,Z5544,Z1651,Z1651⟩,⟨(R u121 Z2542 121),Z6902,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36054 ok36054)
