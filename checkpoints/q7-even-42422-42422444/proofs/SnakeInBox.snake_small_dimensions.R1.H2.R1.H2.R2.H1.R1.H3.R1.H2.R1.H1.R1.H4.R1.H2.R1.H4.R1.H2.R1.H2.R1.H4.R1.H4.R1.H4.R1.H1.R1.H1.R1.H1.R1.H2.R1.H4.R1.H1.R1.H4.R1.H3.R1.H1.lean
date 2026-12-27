import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s33337 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244351) (lf 90117) (lf 90117)) (node (lf 1297089471455674384) (lf 1144037459715145824) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 14161584323) (lf 954868679756578880) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 8191020976244990836744) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13490069641) (lf 3162487) (lf 13490069641) (lf 13490069641)) (node (lf 90067113590792198824411146) (lf 125357748158536) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175256455500754599946) (lf 1144039658134208588) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911023) (lf 7969903243938975268876) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422724115) (lf 954857684640038923) (lf 3422724115) (lf 3422724115)) (node (lf 12953460881) (lf 9371900847131911159852) (lf 12953460881) (lf 12953460881)) (node (lf 9003002018649834406036) (lf 1103478675661520916) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1693419988130267224) (lf 7969759139746015428640) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 972865490509791368) (lf 954865384912748602) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12685107373) (lf 8265042165009354391606) (lf 12685107373) (lf 12685107373)) (node (lf 6510321749) (lf 134701315325990) (lf 6510321749) (lf 6510321749)) (node (lf 3195149) (lf 891809490222497840) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597573) (lf 3342663) (lf 1597573) (lf 1597573)) (node (lf 2885984291) (lf 119858310889516) (lf 2885984291) (lf 2885984291)) (node (lf 97926681115941660810297348) (lf 9371927879724791709760) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273252903) (lf 101164197412872) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11610988677) (lf 3506557) (lf 11610988677) (lf 11610988677)) (node (lf 26941055082509) (lf 123159932829786) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 8486529214475047567450) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 1071938082557460500) (lf 974899) (lf 974899))) (node (node (lf 46732801122309) (lf 5100699659) (lf 46732801122309) (lf 46732801122309)) (node (lf 29140480991253) (lf 981886979388424244) (lf 29140480991253) (lf 29140480991253)) (node (lf 14966907031) (lf 134702523662358) (lf 14966907031) (lf 14966907031)) (node (lf 2007261) (lf 792723701350400036) (lf 2007261) (lf 2007261))) (node (node (lf 120409073868947) (lf 1008911878976176192) (lf 120409073868947) (lf 120409073868947)) (node (lf 96114251522628260181950494) (lf 9150539923744552026166) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12913288357932668928030) (lf 1103486374122078256) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3293463) (lf 972888582535184458) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630585349) (lf 3277145) (lf 4630585349) (lf 4630585349)) (node (lf 55528894275619) (lf 16643981364) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027736542807803314182) (lf 8265096218100487585864) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870067985174806694) (lf 6124985642184786214924) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433745) (lf 12482723851) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 1116987273641361452) (lf 3288719399) (lf 3288719399)) (node (lf 1843407) (lf 1103466580228128776) (lf 1843407) (lf 1843407)) (node (lf 1859763) (lf 7453277321781414592534) (lf 1859763) (lf 1859763))) (node (node (lf 1252030385236402182) (lf 139646432870411) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 135802102669479) (lf 136347495530548) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272277) (lf 1103500666297057306) (lf 15101272277) (lf 15101272277)) (node (lf 1153061708850118878) (lf 891813892429758502) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 14832279693) (lf 1144024265575612488) (lf 14832279693) (lf 14832279693)) (node (lf 140200551833759) (lf 9150449853951027707962) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332690051161) (lf 118759604838488) (lf 53332690051161) (lf 53332690051161)) (node (lf 3260711) (lf 972886378143219782) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1105927) (lf 3391845) (lf 1105927) (lf 1105927)) (node (lf 10846928735012479320070) (lf 125356808634426) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259986953) (lf 9371981927318366765128) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693645) (lf 7969714092754625363980) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731785) (lf 15436144742) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 8265006130714777223212) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 1103469879031496716) (lf 14698569923) (lf 14698569923)) (node (lf 8523800631) (lf 8781559988681230073878) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416458903) (lf 1008906381418037302) (lf 12416458903) (lf 12416458903)) (node (lf 34638576050203) (lf 7379535399074901999670) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357895706) (lf 1103486373316771876) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3252619) (lf 972878685991010346) (lf 3252619) (lf 3252619))) (node (node (lf 6375596055) (lf 1026937269984591879) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389089) (lf 9150539925943575281722) (lf 106115691389089) (lf 106115691389089)) (node (lf 9445746397716005191840) (lf 1103512763743715396) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3375413)))) (node (node (node (node (lf 155655) (lf 3408193) (lf 155655) (lf 155655)) (node (lf 15100813471) (lf 1117018061242564708) (lf 15100813471) (lf 15100813471)) (node (lf 15235375299) (lf 1035933474257207360) (lf 15235375299) (lf 15235375299)) (node (lf 107598678058756990325784612) (lf 693629116385280008) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 221195) (lf 3424633) (lf 221195) (lf 221195)) (node (lf 11745468587) (lf 14227767372) (lf 11745468587) (lf 11745468587)) (node (lf 981897982089117834) (lf 8412697198885266473044) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911055) (lf 828753600833699860) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 981879286095626284) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 9371954890327439704108) (lf 3959857203) (lf 3959857203)) (node (lf 14564352199) (lf 1103490770289606676) (lf 14564352199) (lf 14564352199)) (node (lf 1121531563521802424) (lf 101165808025632) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 972878685320413320) (lf 1026922976333217799) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1548461) (lf 9371846809433940754486) (lf 1548461) (lf 1548461)) (node (lf 14832853205) (lf 792727001160351786) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 891817192172601406) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597575) (lf 3391821) (lf 1597575) (lf 1597575)) (node (lf 3422904355) (lf 136350985551916) (lf 3422904355) (lf 3422904355)) (node (lf 125908377215173) (lf 9371954901322555981888) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214755541699262988326) (lf 882780300735184904) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 385041) (lf 3408255) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 125359358771296) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 9150612004428334268512) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 7453223278585886048278) (lf 811091) (lf 811091))) (node (node (lf 1243039680132456452) (lf 116553870114827) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 1387172460461588500) (lf 105558217064500) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 999917878626533526) (lf 1103500666028621846) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 2089087) (lf 7305766427282834440228) (lf 2089087) (lf 2089087))) (node (node (lf 12684894363) (lf 1144019867529101376) (lf 12684894363) (lf 12684894363)) (node (lf 140200686117051) (lf 8412724203990356328502) (lf 140200686117051) (lf 140200686117051)) (node (lf 123710025195679) (lf 909823890007081008) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244315) (lf 130854232637544) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483200005) (lf 3440987) (lf 2483200005) (lf 2483200005)) (node (lf 10773348927598900822020) (lf 12214435894) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893181639) (lf 9371900862525073948744) (lf 13893181639) (lf 13893181639)) (node (lf 66527500738633) (lf 7010429357724455305228) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695883) (lf 13422878792) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 7822239236948668891180) (lf 4228243499) (lf 4228243499)) (node (lf 123159128375440) (lf 1103475376321282056) (lf 123159128375440) (lf 123159128375440)) (node (lf 991349) (lf 101165136936982) (lf 991349) (lf 991349))) (node (node (lf 12282224791) (lf 864791193073483830) (lf 12282224791) (lf 12282224791)) (node (lf 105015642742935) (lf 1026937269984591924) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843417) (lf 1103475377931894816) (lf 1843417) (lf 1843417)) (node (lf 2105599) (lf 101166210678822) (lf 2105599) (lf 2105599))) (node (node (lf 990895282853200012) (lf 119852807847947) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 9371810785588751483038) (lf 8265042167208377647162) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1585320401457348696) (lf 130854232744046) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195179) (lf 8781623067663315697738) (lf 3195179) (lf 3195179)))) (node (node (node (lf 581639) (lf 3457383) (lf 581639) (lf 581639)) (node (lf 100617059360931) (lf 109964048269376) (lf 100617059360931) (lf 100617059360931)) (node (lf 57730333745161) (lf 1026937269984591948) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438291535) (lf 7969741114352389636108) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10805715085) (lf 16643981323) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 7822320301741961707564) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 1103486371706159116) (lf 46734814781461) (lf 46734814781461)) (node (lf 2040055) (lf 7969714100451206758426) (lf 2040055) (lf 2040055))) (node (node (lf 14564139159) (lf 1035927978913873974) (lf 14564139159) (lf 14564139159)) (node (lf 11585104749883086422042) (lf 8412553067204515938358) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 121510733373595) (lf 134701181108260) (lf 121510733373595) (lf 121510733373595)) (node (lf 3350935) (lf 7969885246033140170794) (lf 3350935) (lf 3350935))) (node (node (lf 12819112095) (lf 1144030862645379156) (lf 12819112095) (lf 12819112095)) (node (lf 106115557171377) (lf 8412724206189379584058) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023779) (lf 134704670769240) (lf 15504023779) (lf 15504023779)) (lf 3506485)))) (node (node (node (node (lf 286739) (lf 3178821) (lf 286739) (lf 286739)) (node (lf 1581217) (lf 1144050653854679160) (lf 1581217) (lf 1581217)) (node (lf 55531042021443) (lf 8265096213702441074752) (lf 55531042021443) (lf 55531042021443)) (node (lf 134155788370116) (lf 747672311913824264) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 1269899) (lf 3539321) (lf 1269899) (lf 1269899)) (node (lf 12550758563) (lf 15435874380) (lf 12550758563) (lf 12550758563)) (node (lf 59928551710733) (lf 9150593983432754987092) (lf 59928551710733) (lf 59928551710733)) (node (lf 2105583) (lf 882786897804951572) (lf 2105583) (lf 2105583))) (node (node (lf 10403111059) (lf 1035922481355735084) (lf 10403111059) (lf 10403111059)) (node (lf 3959840803) (lf 900819985864507444) (lf 3959840803) (lf 3959840803)) (node (lf 14967054487) (lf 1103469879702585366) (lf 14967054487) (lf 14967054487)) (node (lf 1007675) (lf 972865487422292000) (lf 1007675) (lf 1007675))) (node (node (lf 10404369013426299748362) (lf 1144016568994218042) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 69823350956091) (lf 1026920777310109750) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810645) (lf 1103489672254357546) (lf 1810645) (lf 1810645)) (node (lf 3326223) (lf 891820490707484740) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 12885426228) (lf 15235063971) (lf 15235063971)) (node (lf 954873085387358340) (lf 954873077803089992) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 127008828350631) (lf 8191327221019652587528) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647179) (lf 11543085067) (lf 647179) (lf 647179)) (node (lf 97318390243469) (lf 126459138850916) (lf 97318390243469) (lf 97318390243469)) (node (lf 1958095) (lf 9150621013826612281444) (lf 1958095) (lf 1958095)) (node (lf 2023669) (lf 6494019608349008805910) (lf 2023669) (lf 2023669))) (node (node (lf 1220741) (lf 123154631229492) (lf 1220741) (lf 1220741)) (node (lf 11437512784544503578662) (lf 954873077803057204) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108007568218308758) (lf 1103472078994309146) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 14093884496544902398014) (lf 8191327236412815376420) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12684845197) (lf 954873081494143048) (lf 12684845197) (lf 12684845197)) (node (lf 140200686117039) (lf 9150620988537844842550) (lf 140200686117039) (lf 140200686117039)) (node (lf 14967070927) (lf 134701986414640) (lf 14967070927) (lf 14967070927)) (node (lf 3211553) (lf 891817186803892286) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074084997) (lf 3277151) (lf 11074084997) (lf 11074084997)) (node (lf 125355869642914) (lf 125356540198966) (lf 125355869642914) (lf 125355869642914)) (node (lf 15503843527) (lf 9150566955237920948296) (lf 15503843527) (lf 15503843527)) (node (lf 16040878251) (lf 7969660049559096819724) (lf 16040878251) (lf 16040878251))) (node (node (lf 1433759) (lf 14227767307) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 7822257251347178405932) (lf 7449600047) (lf 7449600047)) (node (lf 5704933395) (lf 1103490769484300296) (lf 5704933395) (lf 5704933395)) (node (lf 2040053) (lf 7453376400973216923670) (lf 2040053) (lf 2040053))) (node (node (lf 10671546515) (lf 100060658843659) (lf 10671546515) (lf 10671546515)) (node (lf 9076626847213796245654) (lf 1026940568519524404) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368585) (lf 1103489671583268896) (lf 14564368585) (lf 14564368585)) (node (lf 17249018049) (lf 891803992664358950) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214846491) (lf 123154631229516) (lf 2214846491) (lf 2214846491)) (node (lf 35738356162593) (lf 954865381221695546) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321437) (lf 1103500668712976446) (lf 15101321437) (lf 15101321437)) (lf 3391789))) (node (node (node (lf 1630343) (lf 3244399) (lf 1630343) (lf 1630343)) (node (lf 1035923583015338118) (lf 123158187999296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512009) (lf 1008926169741606988) (lf 13490512009) (lf 13490512009)) (node (lf 1648386740299874350) (lf 792710507210866700) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 11879456905) (lf 94561490010123) (lf 11879456905) (lf 11879456905)) (node (lf 1369121227842879504) (lf 954857684640301100) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 102762974726248130400632900) (lf 134699570495500) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783927) (lf 7969786158045244817434) (lf 17114783927) (lf 17114783927))) (node (node (lf 12416360585) (lf 1144014369366392843) (lf 12416360585) (lf 12416360585)) (node (lf 105015911211163) (lf 7822284278442500816950) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253867210) (lf 792724802137096230) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3383707) (lf 891813893100847152) (lf 3383707) (lf 3383707))) (node (node (lf 14966579355) (lf 1026940568519524363) (lf 14966579355) (lf 14966579355)) (node (lf 9445602264933595480224) (lf 900825483691229248) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1892579) (lf 5460866824533992112136) (lf 1892579) (lf 1892579)) (lf 3424567)))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 1106053) (lf 1106053)) (node (lf 15101075617) (lf 105564659515436) (lf 15101075617) (lf 15101075617)) (node (lf 55531042086981) (lf 9371900858127027437632) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 792708308187611144) (lf 1892455) (lf 1892455))) (node (node (lf 9887652990688889487364) (lf 3391869) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055131661) (lf 125358553464916) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939107644646129676) (lf 9371972926716181774420) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17181819056) (lf 7969903248337021779988) (lf 17181819056) (lf 17181819056))) (node (node (lf 14161240211) (lf 102263909990452) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 1116992771199516724) (lf 12282388627) (lf 12282388627)) (node (lf 14967005383) (lf 765694408279801878) (lf 14967005383) (lf 14967005383)) (node (lf 1711434936395595868) (lf 8191102056431446442020) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14698143899) (lf 900825487919087680) (lf 14698143899) (lf 14698143899)) (node (lf 69823216705591) (lf 8043735279319965663286) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701903) (lf 1071950178057830442) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162391) (lf 972886383511928902) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1089541) (lf 3490133) (lf 1089541) (lf 1089541)) (node (lf 12013887651) (lf 14630469684) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276696404100) (lf 1035937872303718472) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1108016365720846534) (lf 5534689831825006821388) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81605370723245044590002182) (lf 1138740) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 846771849111306380) (lf 139653412798566) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966972615) (lf 134703328747588) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 8781415873493153955862) (lf 2023651) (lf 2023651))) (node (node (lf 1237015) (lf 126452897726516) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 1144024264971190324) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865737) (lf 134702523695130) (lf 66526426865737) (lf 66526426865737)) (node (lf 141304358887647) (lf 828759099599880230) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14832378005) (lf 1026930675263766600) (lf 14832378005) (lf 14832378005)) (node (lf 140200551866551) (lf 864793388137316410) (lf 140200551866551) (lf 140200551866551)) (node (lf 17114587343) (lf 134703463465030) (lf 17114587343) (lf 17114587343)) (node (lf 3227941) (lf 8191327254005001420868) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 13221601413) (lf 13221601413)) (node (lf 125355869642884) (lf 12482871354) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729259987013) (lf 9150593976835685220424) (lf 57729259987013) (lf 57729259987013)) (node (lf 15973761194) (lf 7305586270103599759372) (lf 15973761194) (lf 15973761194))) (node (node (lf 1187857) (lf 15033171979) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 7379562415175108132908) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 1103512759717183496) (lf 14295916691) (lf 14295916691)) (node (lf 8523817079) (lf 8781541974282720559126) (lf 8523817079) (lf 8523817079))) (node (node (lf 10134659209) (lf 954863185889493046) (lf 10134659209) (lf 10134659209)) (node (lf 16711622839) (lf 1117018059967332404) (lf 16711622839) (lf 16711622839)) (node (lf 51133398278171) (lf 1103473179177041956) (lf 51133398278171) (lf 51133398278171)) (node (lf 3162371) (lf 7969786166841337839658) (lf 3162371) (lf 3162371))) (node (node (lf 2080595991) (lf 126452897726540) (lf 2080595991) (lf 2080595991)) (node (lf 175926222913568) (lf 1144016568389828666) (lf 175926222913568) (lf 175926222913568)) (node (lf 141302345490593) (lf 1103490773510832196) (lf 141302345490593) (lf 141302345490593)) (lf 3211569))) (node (node (node (lf 9740205138888510980100) (lf 3482023) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400875) (lf 13422395464) (lf 1400875) (lf 1400875)) (node (lf 14564270217) (lf 1117015860944044108) (lf 14564270217) (lf 14564270217)) (node (lf 1958095) (lf 101164465848332) (lf 1958095) (lf 1958095))) (node (node (lf 1450129) (lf 837764092583575563) (lf 1450129) (lf 1450129)) (node (lf 12953460911) (lf 1144008871808434220) (lf 12953460911) (lf 12953460911)) (node (lf 121510599237829) (lf 1103469879568367636) (lf 121510599237829) (lf 121510599237829)) (node (lf 2039929) (lf 7969903251635556663322) (lf 2039929) (lf 2039929))) (node (node (lf 14563942537) (lf 102259682131975) (lf 14563942537) (lf 14563942537)) (node (lf 855787295844155546) (lf 9371810780636921724982) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1810525) (lf 1103486373450989606) (lf 1810525) (lf 1810525)) (node (lf 3260681) (lf 1071957878195994672) (lf 3260681) (lf 3260681))) (node (node (lf 8191210140627843104918) (lf 1026943869403299936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5033730115) (lf 8412616123096857378880) (lf 5033730115) (lf 5033730115)) (node (lf 1859747) (lf 630578721601978376) (lf 1859747) (lf 1859747)) (lf 3440955))))) (node (node (node (node (node (lf 155653) (lf 3309887) (lf 155653) (lf 155653)) (node (lf 10625756967207516225552) (lf 1144037459110920203) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235326147) (lf 981890277923455040) (lf 15235326147) (lf 15235326147)) (node (lf 59930162274341) (lf 666607518621007880) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 900799099506311300) (lf 3252619) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 10994466657705893576714) (lf 126457259802696) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893198019) (lf 1144040757645852748) (lf 13893198019) (lf 13893198019)) (node (lf 17114718415) (lf 972854492306014220) (lf 17114718415) (lf 17114718415))) (node (node (lf 5570207763) (lf 954857688331354156) (lf 5570207763) (lf 5570207763)) (node (lf 864788446912544912) (lf 8412697176895033917484) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9002984002601856041108) (lf 134702523645972) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153058410315284696) (lf 7969786161343779700768) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 972878685320429716) (lf 981886979388424203) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1548475) (lf 8412616117599299239990) (lf 1548475) (lf 1548475)) (node (lf 6510321741) (lf 1103512761730449446) (lf 6510321741) (lf 6510321741)) (node (lf 3244301) (lf 7969903263730184568880) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1138823) (lf 3162443) (lf 1138823) (lf 1138823)) (node (lf 2886000675) (lf 123156845821996) (lf 2886000675) (lf 2886000675)) (node (lf 117111478853827) (lf 8412724209487914467392) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029808136231) (lf 7969849198544423469064) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 774698310208405636) (lf 3539325) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926672416805) (lf 125358956118106) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731147) (lf 9371972930014716657754) (lf 7449731147) (lf 7449731147)) (node (lf 1007715) (lf 6493947550754970746902) (lf 1007715) (lf 1007715))) (node (node (lf 1243022085866012676) (lf 9328754740) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1387172460461703204) (lf 1026922976333217844) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16577716375) (lf 1103486372377247766) (lf 16577716375) (lf 16577716375)) (node (lf 2007229) (lf 855785095276511268) (lf 2007229) (lf 2007229))) (node (node (lf 8043618172539877081226) (lf 1026926274868150279) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405495) (lf 9371900852629469298742) (lf 106115691405495) (lf 106115691405495)) (node (lf 12913288357382577569822) (lf 1103489672657010736) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326231) (lf 111063023288394) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1409392645) (lf 3342681) (lf 1409392645) (lf 1409392645)) (node (lf 55528894341157) (lf 17046683700) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736546106405347334) (lf 8412670170690432434248) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500755045) (lf 6272559594774731063308) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695889) (lf 12483387450) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 1144008871808237612) (lf 4228259887) (lf 4228259887)) (node (lf 1843401) (lf 1103469878763061256) (lf 1843401) (lf 1843401)) (node (lf 1728691) (lf 7969786155846221561878) (lf 1728691) (lf 1728691))) (node (node (lf 10256632915856606773254) (lf 837769595309211702) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642841255) (lf 139646433067060) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368585) (lf 1071941381964808218) (lf 14564368585) (lf 14564368585)) (node (lf 1153061708850118846) (lf 909828290939273254) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 846764701211852940) (lf 1144024264971190283) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 7084410014100092207262) (lf 900822185156345914) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332690051105) (lf 134705074077790) (lf 53332690051105) (lf 53332690051105)) (node (lf 3309863) (lf 8781623065464292442182) (lf 3309863) (lf 3309863)))) (node (node (node (lf 73735) (lf 3424613) (lf 73735) (lf 73735)) (node (lf 10847144907794593103878) (lf 126456320278586) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745221) (lf 9372062992111659581512) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693613) (lf 7969732107153134878732) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473609) (lf 15435874315) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 8412580083304722071596) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 1103472078054785036) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 972859989864153110) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563942551) (lf 1026920779659116598) (lf 14563942551) (lf 14563942551)) (node (lf 11585104751532957909034) (lf 837769591349788726) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584816600607743361050) (lf 1103489671851704356) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260675) (lf 101166479114282) (lf 3260675) (lf 3260675))) (node (node (lf 6375858207) (lf 1026937269984591883) (lf 6375858207) (lf 6375858207)) (node (lf 141300197744825) (lf 9371900854828492554298) (lf 141300197744825) (lf 141300197744825)) (node (lf 1859683) (lf 1103500669249847366) (lf 1859683) (lf 1859683)) (lf 3391797)))) (node (node (node (node (lf 155659) (lf 3440961) (lf 155659) (lf 155659)) (node (lf 12953329823) (lf 1144039658738401380) (lf 12953329823) (lf 12953329823)) (node (lf 1613893) (lf 1116998268757835840) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 720650714149552136) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 352267) (lf 3449251) (lf 352267) (lf 352267)) (node (lf 11611234467) (lf 14630469708) (lf 11611234467) (lf 11611234467)) (node (lf 59928551710789) (lf 8486484175180238897236) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911023) (lf 7969759133148945661972) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 1008900883859898412) (lf 10403094675) (lf 10403094675)) (node (lf 3557187619) (lf 9150611975841031946284) (lf 3557187619) (lf 3557187619)) (node (lf 14564352151) (lf 1103500665894404116) (lf 14564352151) (lf 14564352151)) (node (lf 1153058410180837560) (lf 7969885240535582031904) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1269787) (lf 1026922976333217803) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 954863182198439990) (lf 1564735) (lf 1564735)) (node (lf 1810651) (lf 134702523826218) (lf 1810651) (lf 1810651)) (node (lf 3244303) (lf 909831590682116158) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204363) (lf 3440973) (lf 1204363) (lf 1204363)) (node (lf 11208532131) (lf 139649520484396) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853765) (lf 9371972915721065496640) (lf 117111478853765) (lf 117111478853765)) (node (lf 108203214782563847118569510) (lf 7969885227341442498568) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 647185) (lf 3441023) (lf 647185) (lf 647185)) (node (lf 97318390292621) (lf 126458870415456) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695947) (lf 9371972933313251541088) (lf 1695947) (lf 1695947)) (node (lf 811059) (lf 7969732112650693017622) (lf 811059) (lf 811059))) (node (node (lf 1220755) (lf 116557561364532) (lf 1220755) (lf 1220755)) (node (lf 1499191) (lf 981890277923356724) (lf 1499191) (lf 1499191)) (node (lf 1108007568621060246) (lf 1103503964563554326) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 69826438225983) (lf 7969849213937586257956) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10403094669) (lf 109960491532360) (lf 10403094669) (lf 10403094669)) (node (lf 106115691372719) (lf 8486511180285328752694) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321423) (lf 1103500667773452336) (lf 15101321423) (lf 15101321423)) (node (lf 3277083) (lf 7969876249829001691198) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565667) (lf 116560447045686) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007486189767) (lf 8265123239698251857992) (lf 127007486189767) (lf 127007486189767)) (node (lf 1621353597059760200) (lf 7231790286609372577804) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1302663) (lf 13422911560) (lf 1302663) (lf 1302663)) (node (lf 7449468971) (lf 8412535047308448284716) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 134702523547656) (lf 1728595) (lf 1728595)) (node (lf 958565) (lf 1071957876451164182) (lf 958565) (lf 958565))) (node (node (lf 1302679) (lf 900819990092513334) (lf 1302679) (lf 1302679)) (node (lf 135802505322663) (lf 1035944469373550644) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885001) (lf 1103478676466827296) (lf 16711885001) (lf 16711885001)) (node (lf 17249067233) (lf 1071957877524906022) (lf 17249067233) (lf 17249067233))) (node (node (lf 990895282450497676) (lf 119856096297036) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 9371810785588483047582) (lf 8412616119798322495546) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 12986944728738600517664) (lf 1103489673596534846) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244331) (lf 1071975465952804952) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122439) (lf 3309929) (lf 1122439) (lf 1122439)) (node (lf 127005875298467) (lf 12885524544) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490512069) (lf 1035944469373550668) (lf 13490512069) (lf 13490512069)) (node (lf 69826438291503) (lf 7969759128750899150860) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11879456909) (lf 16644137080) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622125) (lf 8265042159511796252716) (lf 35737416622125) (lf 35737416622125)) (node (lf 51133264076821) (lf 1103489670241091596) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130743) (lf 828753601236353050) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805747849) (lf 1116992772206690358) (lf 10805747849) (lf 10805747849)) (node (lf 105016045559979) (lf 9150422830154240180278) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245066955) (lf 1103512761596231716) (lf 122610245066955) (lf 122610245066955)) (node (lf 3449251) (lf 7969903260431649685546) (lf 3449251) (lf 3449251))) (node (node (lf 14966595743) (lf 1144030862041055243) (lf 14966595743) (lf 14966595743)) (node (lf 106115288670369) (lf 9150593969139103825978) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876195) (lf 1103512765085892696) (lf 1876195) (lf 1876195)) (lf 3522869)))) (node (node (node (node (lf 548883) (lf 3195205) (lf 548883) (lf 548883)) (node (lf 1843361) (lf 11543150636) (lf 1843361) (lf 1843361)) (node (lf 46734412161093) (lf 8412670166292385923136) (lf 46734412161093) (lf 46734412161093)) (node (lf 134155788370084) (lf 7969759126551875895304) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1400971) (lf 3187075) (lf 1400971) (lf 1400971)) (node (lf 6862972516324592599178) (lf 16643981388) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 59928551661581) (lf 9371954912317672259668) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248936113) (lf 7969885233938512265236) (lf 17248936113) (lf 17248936113))) (node (node (lf 12013723795) (lf 1116987274916986924) (lf 12013723795) (lf 12013723795)) (node (lf 3959840787) (lf 100060658843700) (lf 3959840787) (lf 3959840787)) (node (lf 16577667271) (lf 738672810515529750) (lf 16577667271) (lf 16577667271)) (node (lf 1007725) (lf 8781623044573571514400) (lf 1007725) (lf 1007725))) (node (node (lf 85232590957989897410068490) (lf 1144016568389681163) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356211759) (lf 1035927976699068470) (lf 35738356211759) (lf 35738356211759)) (node (lf 1826911) (lf 1103500667370799146) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 999906881764573252) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 13422362676) (lf 11476983971) (lf 11476983971)) (node (lf 1026930679425286276) (lf 981894675969966152) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805726941383) (lf 972852293282758664) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385055) (lf 11543863340) (lf 385055) (lf 385055)) (node (lf 846773498580123812) (lf 136354743648356) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 13893198023) (lf 9371981942711529554020) (lf 13893198023) (lf 13893198023)) (node (lf 2007267) (lf 7305676347593705472022) (lf 2007267) (lf 2007267))) (node (node (lf 1745045) (lf 125351036878855) (lf 1745045) (lf 1745045)) (node (lf 11437512784544503578646) (lf 1008916274136809524) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777753) (lf 1103473178505953306) (lf 1777753) (lf 1777753)) (node (lf 14093884496544365527102) (lf 972867686445547556) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14832328845) (lf 981894678989979720) (lf 14832328845) (lf 14832328845)) (node (lf 140200686117023) (lf 9371981917422762115126) (lf 140200686117023) (lf 140200686117023)) (node (lf 17114587355) (lf 1071953476592713776) (lf 17114587355) (lf 17114587355)) (node (lf 3244321) (lf 7969903271426765963326) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 1026915284114751620) (lf 126456051843126) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486430125394151096454) (lf 9371927884122838220872) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040681643) (lf 8191020978444014092300) (lf 16040681643) (lf 16040681643))) (node (node (lf 1695903) (lf 14228217940) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 8043618180232095678508) (lf 11879702699) (lf 11879702699)) (node (lf 1745107) (lf 1103492968507588616) (lf 1745107) (lf 1745107)) (node (lf 2007269) (lf 7969885235038023893014) (lf 2007269) (lf 2007269))) (node (node (lf 12282159251) (lf 100064886882358) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 1026943867054456884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885001) (lf 1103500666699710496) (lf 16711885001) (lf 16711885001)) (node (lf 2105569) (lf 972868785957175334) (lf 2105569) (lf 2105569))) (node (node (lf 2214846487) (lf 125353386082380) (lf 2214846487) (lf 2214846487)) (node (lf 175926223028272) (lf 981886979388571706) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321433) (lf 1103503967247908926) (lf 15101321433) (lf 15101321433)) (lf 3440941))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 1035927981061849222) (lf 125357211287616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564270277) (lf 1026940568519524428) (lf 14564270277) (lf 14564270277)) (node (lf 13503584176538181550126) (lf 855785093665898508) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1187977) (lf 94567328546860) (lf 1187977) (lf 1187977)) (node (lf 1369129474381430800) (lf 981879282807177260) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 102762974726248130400632852) (lf 1103512759985618956) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023655) (lf 891813891624452122) (lf 2023655) (lf 2023655))) (node (node (lf 14563844233) (lf 864793392096739386) (lf 14563844233) (lf 14563844233)) (node (lf 102816351084699) (lf 8043645207327418089526) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253867162) (lf 101166210785318) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178761) (lf 909828291610361904) (lf 3178761) (lf 3178761))) (node (node (lf 12819095703) (lf 1026940571136852058) (lf 12819095703) (lf 12819095703)) (node (lf 9445602263833815416992) (lf 7822320312737077985344) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15504007363) (lf 7231754255613330292744) (lf 15504007363) (lf 15504007363)) (lf 3522871)))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 1138821) (lf 1138821)) (node (lf 15101075617) (lf 109962706092076) (lf 15101075617) (lf 15101075617)) (node (lf 55531042021381) (lf 8265123235300205346880) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731273482279) (lf 882806691161735176) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 9887797105876965343236) (lf 3416479) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 59926672416811) (lf 126458065109076) (lf 59926672416811) (lf 59926672416811)) (node (lf 12249124504285601103884) (lf 9371981933915436531796) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1007735) (lf 972858890352525332) (lf 1007735) (lf 1007735))) (node (node (lf 7748434236364146507923) (lf 109960223064116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 900822184887795764) (lf 12550824099) (lf 12550824099)) (node (lf 14967005335) (lf 792716005641420822) (lf 14967005335) (lf 14967005335)) (node (lf 2105589) (lf 7969759141945038684196) (lf 2105589) (lf 2105589))) (node (node (lf 12550627475) (lf 105562445021248) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705567) (lf 8265096208204882935862) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825498701855) (lf 101166881873968) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211543) (lf 999907981276201030) (lf 3211543) (lf 3211543)))) (node (node (node (lf 872488965) (lf 3539285) (lf 872488965) (lf 872488965)) (node (lf 15235113123) (lf 15033172020) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 1117002666804346952) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846502) (lf 5682263784414951669772) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1187979) (lf 12214919222) (lf 1187979) (lf 1187979)) (node (lf 846773498580074636) (lf 139654620758136) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714439) (lf 1103458883646619656) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 828759098526138390) (lf 2023635) (lf 2023635))) (node (node (lf 10256632915856606773254) (lf 136348502523956) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015777091751) (lf 116553870311476) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769417) (lf 1103486372645683226) (lf 66526963769417) (lf 66526963769417)) (node (lf 141304358887615) (lf 7969786164642314584102) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12684894349) (lf 1035937874518523976) (lf 12684894349) (lf 12684894349)) (node (lf 140200551866543) (lf 7822284280641524072506) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114587295) (lf 111063023444042) (lf 17114587295) (lf 17114587295)) (node (lf 3162407) (lf 8781623064364780814404) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 116560715481146) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 9371954905720602493000) (lf 40136939708425) (lf 40136939708425)) (node (lf 15973564586) (lf 7453160222693544607756) (lf 15973564586) (lf 15973564586))) (node (node (lf 1140957193) (lf 15301927012) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 864785691555921964) (lf 11745452199) (lf 11745452199)) (node (lf 1794259) (lf 1103463281961631756) (lf 1794259) (lf 1794259)) (node (lf 8121147495) (lf 7969903249436533407766) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416376981) (lf 981884780365135883) (lf 12416376981) (lf 12416376981)) (node (lf 16711688377) (lf 1144039658134208564) (lf 16711688377) (lf 16711688377)) (node (lf 52232909840411) (lf 1103475378200330276) (lf 52232909840411) (lf 52232909840411)) (node (lf 3187075) (lf 792726999885283370) (lf 3187075) (lf 3187075))) (node (node (lf 4228112411) (lf 136348502523980) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421881) (lf 8043735281518988918842) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101305049) (lf 1103500669115629636) (lf 15101305049) (lf 15101305049)) (lf 3244337))) (node (node (node (lf 1188989884648439812) (lf 3359091) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 25841543503907) (lf 116561655005256) (lf 25841543503907) (lf 25841543503907)) (node (lf 972888033719779464) (lf 1144037459110920268) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1958063) (lf 7305766414088694906892) (lf 1958063) (lf 1958063))) (node (node (lf 1204243) (lf 837764098019508268) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 8412670155297269645356) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307415701) (lf 1103472078591655956) (lf 119311307415701) (lf 119311307415701)) (node (lf 13872496543863466164312) (lf 6125057710773940551712) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14564139169) (lf 102259682131979) (lf 14564139169) (lf 14564139169)) (node (lf 846779546229620890) (lf 900819986133090358) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6510321755) (lf 1103489671985922086) (lf 6510321755) (lf 6510321755)) (node (lf 3293449) (lf 7969849220534656024624) (lf 3293449) (lf 3293449))) (node (node (lf 1318945) (lf 1035951068658057312) (lf 1318945) (lf 1318945)) (node (lf 5033746499) (lf 8486403099391829803072) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 6124985639985762959368) (lf 1876069) (lf 1876069)) (lf 3473723))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 1319071) (lf 1035953267681312868) (lf 1319071) (lf 1319071)) (node (lf 13624729795) (lf 1008911876090331200) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280644) (lf 7305586267904576503816) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (node (lf 10994520702001000833034) (lf 136352864600136) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14698537163) (lf 1144050653250650188) (lf 14698537163) (lf 14698537163)) (node (lf 17114718383) (lf 8781623033578455236620) (lf 17114718383) (lf 17114718383))) (node (node (lf 1812127763) (lf 981879282806915079) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 8412724198492798189612) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 1103486372243030036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153058410315284664) (lf 891813892027105312) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 972878684649324680) (lf 981886982677020730) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953559213) (lf 8486403093894271664182) (lf 12953559213) (lf 12953559213)) (node (lf 6241820749) (lf 1071947979034574886) (lf 6241820749) (lf 6241820749)) (node (lf 3260685) (lf 972874283515314224) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204359) (lf 3195211) (lf 1204359) (lf 1204359)) (node (lf 3422871587) (lf 125355869110316) (lf 3422871587) (lf 3422871587)) (node (lf 125907571876035) (lf 8486511185782886891584) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118798886) (lf 7305793433487435923464) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 139275) (lf 3359103) (lf 139275) (lf 139275)) (node (lf 11068532859376786292772) (lf 136354072559706) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6375989319) (lf 9372063002007264231514) (lf 6375989319) (lf 6375989319)) (node (lf 1007699) (lf 8781370837496880168982) (lf 1007699) (lf 1007699))) (node (node (lf 1243039678052057092) (lf 116553870114823) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1387172460461703188) (lf 1116994970222805044) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16577519767) (lf 1103489670912180246) (lf 16577519767) (lf 16577519767)) (node (lf 1810621) (lf 891813892295540772) (lf 1810621) (lf 1810621))) (node (node (lf 10805797013) (lf 1116998269764829248) (lf 10805797013) (lf 10805797013)) (node (lf 106115691405487) (lf 8412697182392592056374) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321435) (lf 1103490772168654896) (lf 15101321435) (lf 15101321435)) (node (lf 3162395) (lf 118759604682840) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 2483134469) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 102266795671606) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12027736546106338197510) (lf 8486457146985404858440) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273498697) (lf 6493920523659648335884) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1302667) (lf 12886007872) (lf 1302667) (lf 1302667)) (node (lf 7449485359) (lf 7379517379178834346028) (lf 7449485359) (lf 7449485359)) (node (lf 1646737) (lf 1103472077786349576) (lf 1646737) (lf 1646737)) (node (lf 1108019663920054450) (lf 8781442895090918227990) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12282159251) (lf 837769590141796363) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841239) (lf 981901273039798324) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777877) (lf 1103472079396962336) (lf 1777877) (lf 1777877)) (node (lf 1153061708849987774) (lf 972878685722574886) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 990879889287708812) (lf 116557561364556) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 9371810785588751548590) (lf 7822320309438543102010) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 53332690018337) (lf 16443179112) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326247) (lf 999907975907491910) (lf 3326247) (lf 3326247)))) (node (node (node (lf 188423) (lf 3457381) (lf 188423) (lf 188423)) (node (lf 10847144912193109417990) (lf 136351925076026) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933166948361) (lf 981901273039798348) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315497005) (lf 738667311682322444) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288604689) (lf 15436177510) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 9150449846254446313516) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 1103478675124649996) (lf 1744981) (lf 1744981)) (node (lf 13798732086666477748278) (lf 8781623039076013375510) (lf 13798732086666477748278) (lf 13798732086666477748278))) (node (node (lf 12416376969) (lf 1026920777309929483) (lf 12416376969) (lf 12416376969)) (node (lf 11585104751532957909018) (lf 7822257256844736544822) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610379350219) (lf 1103500666968145956) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293443) (lf 7305766430581369323562) (lf 3293443) (lf 3293443))) (node (node (lf 10805829787) (lf 1035944471856726100) (lf 10805829787) (lf 10805829787)) (node (lf 106115691323553) (lf 8412697184591615311930) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913040483) (lf 134703462809670) (lf 6913040483) (lf 6913040483)) (lf 3424565)))) (node (node (node (node (lf 286731) (lf 3522881) (lf 286731) (lf 286731)) (node (lf 15100813471) (lf 1144039658134208523) (lf 15100813471) (lf 15100813471)) (node (lf 46734143692867) (lf 1144019866924712000) (lf 46734143692867) (lf 46734143692867)) (node (lf 107598678076773038304034852) (lf 828753600028393480) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 614411) (lf 3473785) (lf 614411) (lf 614411)) (node (lf 12550774955) (lf 15033172044) (lf 12550774955) (lf 12550774955)) (node (lf 42336231399437) (lf 9371927890719907987540) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718415) (lf 7969786154746709934100) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013707411) (lf 1026915282100977708) (lf 12013707411) (lf 12013707411)) (node (lf 3557187603) (lf 9371972904725949218860) (lf 3557187603) (lf 3557187603)) (node (lf 14967054535) (lf 134700107366420) (lf 14967054535) (lf 14967054535)) (node (lf 1040507) (lf 891800694129475616) (lf 1040507) (lf 1040507))) (node (node (lf 10404224882845061103626) (lf 1116994971229945914) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356244535) (lf 981884780365316150) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305045) (lf 101166479269930) (lf 15101305045) (lf 15101305045)) (node (lf 3260687) (lf 972881985465417790) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335435) (lf 3457357) (lf 1335435) (lf 1335435)) (node (lf 11476967587) (lf 12214255668) (lf 11476967587) (lf 11476967587)) (node (lf 125907571875973) (lf 9371981922920320254016) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526599) (lf 891787499989942280) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 253963) (lf 3506559) (lf 253963) (lf 253963)) (node (lf 95119232770189) (lf 136354475212896) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695943) (lf 9371981940512506298464) (lf 1695943) (lf 1695943)) (node (lf 679987) (lf 6494001593950499291158) (lf 679987) (lf 679987))) (node (node (lf 14295408787) (lf 119852807651339) (lf 14295408787) (lf 14295408787)) (node (lf 34638307581975) (lf 1026926274868150324) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004269683425430) (lf 134700241584150) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 14093884496544902529118) (lf 7969885242734605287460) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12684845205) (lf 954873077803057159) (lf 12684845205) (lf 12684845205)) (node (lf 106115691372703) (lf 9150593966940080570422) (lf 106115691372703) (lf 106115691372703)) (node (lf 17114603743) (lf 972874284790382640) (lf 17114603743) (lf 17114603743)) (node (lf 3293467) (lf 7453376422963449479230) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9463472261) (lf 3162463) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565637) (lf 119858981978166) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503794375) (lf 8412697192288196706376) (lf 15503794375) (lf 15503794375)) (node (lf 1621361843598295112) (lf 7305577262904345001996) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 1433735) (lf 622603) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 7379535393577343860780) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 1103486371437723656) (lf 6107603027) (lf 6107603027)) (node (lf 958549) (lf 7453367393773962166294) (lf 958549) (lf 958549))) (node (node (lf 1499287) (lf 900819990360948790) (lf 1499287) (lf 1499287)) (node (lf 7010591510958326464662) (lf 1117009263874179124) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777865) (lf 134702523744288) (lf 1777865) (lf 1777865)) (node (lf 17249067201) (lf 882796793409601574) (lf 17249067201) (lf 17249067201))) (node (node (lf 990895282853150860) (lf 123151745384455) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 9371806279240076607646) (lf 9150485882748046737466) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1585320401457348640) (lf 1103490773108179006) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3260715))) (node (node (node (lf 1237127) (lf 3342697) (lf 1237127) (lf 1237127)) (node (lf 127005875364007) (lf 116561118134336) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514274869385) (lf 1117009263874179148) (lf 110514274869385) (lf 110514274869385)) (node (lf 1648386740300070958) (lf 765688909446594572) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 1187981) (lf 17046757502) (lf 1187981) (lf 1187981)) (node (lf 35737416605713) (lf 8412616112101741101100) (lf 35737416605713) (lf 35737416605713)) (node (lf 48933972254741) (lf 1103490769752735756) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783975) (lf 7969759136447480545306) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416458901) (lf 1116992772475125814) (lf 12416458901) (lf 12416458901)) (node (lf 103916399583387) (lf 7379562420672666271798) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245001371) (lf 1071946879522947108) (lf 122610245001371) (lf 122610245001371)) (node (lf 3514795) (lf 972870984980430890) (lf 3514795) (lf 3514795))) (node (node (lf 10671579287) (lf 1008926172627337306) (lf 10671579287) (lf 10671579287)) (node (lf 9445602264933595545776) (lf 9371972912422530613306) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15369789635) (lf 1071975466825269336) (lf 15369789635) (lf 15369789635)) (lf 3359031)))) (node (node (node (node (lf 548899) (lf 3227973) (lf 548899) (lf 548899)) (node (lf 12953329809) (lf 100067101294636) (lf 12953329809) (lf 12953329809)) (node (lf 55530505183301) (lf 8486457142587358347328) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099004218327990436) (lf 7305703361494888349704) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1663115) (lf 3219847) (lf 1663115) (lf 1663115)) (node (lf 1417261) (lf 17046683724) (lf 1417261) (lf 1417261)) (node (lf 12249124504285601153092) (lf 8486529211176512684116) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1958065) (lf 8191246162823429537812) (lf 1958065) (lf 1958065))) (node (node (lf 14161207443) (lf 100059182432267) (lf 14161207443) (lf 14161207443)) (node (lf 12550856883) (lf 954863182198259764) (lf 12550856883) (lf 12550856883)) (node (lf 14564253847) (lf 1103473178237517846) (lf 14564253847) (lf 14564253847)) (node (lf 1007709) (lf 828753601907441700) (lf 1007709) (lf 1007709))) (node (node (lf 10671579283) (lf 1144016569262653498) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956087) (lf 1116992771199696950) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690034767) (lf 972870986255499306) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195157) (lf 107764488405060) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597603) (lf 3424597) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 622644) (lf 12013854883) (lf 12013854883)) (node (lf 8412670170696942895236) (lf 1008916274136842312) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143297191) (lf 8781623031379431981064) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647199) (lf 1105972) (lf 647199) (lf 647199)) (node (lf 792728653582860428) (lf 139653278580836) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 134700510175258) (lf 14966972619) (lf 14966972619)) (node (lf 2007251) (lf 7453250300183650320406) (lf 2007251) (lf 2007251))) (node (node (lf 14295408773) (lf 125353386082356) (lf 14295408773) (lf 14295408773)) (node (lf 11437512780695877238806) (lf 1026930672914726964) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287332425) (lf 1103475377529241626) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304358953199) (lf 8781623046772594769956) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10805747853) (lf 981894679258415176) (lf 10805747853) (lf 10805747853)) (node (lf 105015911309487) (lf 9372062982216054931510) (lf 105015911309487) (lf 105015911309487)) (node (lf 14967070879) (lf 134702926594110) (lf 14967070879) (lf 14967070879)) (node (lf 3277089) (lf 972881980096708670) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10000375941) (lf 3342687) (lf 10000375941) (lf 10000375941)) (node (lf 125355399856260) (lf 136351656640566) (lf 125355399856260) (lf 125355399856260)) (node (lf 1646665) (lf 8412724213885960978504) (lf 1646665) (lf 1646665)) (node (lf 15235375275) (lf 666609717644263436) (lf 15235375275) (lf 15235375275))) (node (node (lf 1695919) (lf 14630469643) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 9150422824656682041388) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 1103500665089097736) (lf 14698586323) (lf 14698586323)) (node (lf 2007253) (lf 8191246163922941165590) (lf 2007253) (lf 2007253))) (node (node (lf 12282224791) (lf 954863185621057590) (lf 12282224791) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 1035951066443415604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 1103503965234642976) (lf 1794139) (lf 1794139)) (node (lf 2105537) (lf 8781623047872106397734) (lf 2105537) (lf 2105537))) (node (node (lf 4228128799) (lf 125351037075467) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028256) (lf 1008908577555447866) (lf 175926223028256) (lf 175926223028256)) (node (lf 17248821471) (lf 134702925938750) (lf 17248821471) (lf 17248821471)) (lf 3457325))) (node (node (node (lf 1188959098322862084) (lf 3309935) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1035927981531652230) (lf 126456722931776) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490495625) (lf 1026943867054456908) (lf 13490495625) (lf 13490495625)) (node (lf 1958119) (lf 891813890684928012) (lf 1958119) (lf 1958119))) (node (node (lf 11879587985) (lf 819749693805658123) (lf 11879587985) (lf 11879587985)) (node (lf 106114751783085) (lf 1008900880974053420) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762974726246480931749908) (lf 1103464382010146836) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577781943) (lf 972878684917268506) (lf 16577781943) (lf 16577781943))) (node (node (lf 14564139157) (lf 864793392365174842) (lf 14564139157) (lf 14564139157)) (node (lf 855787295844221098) (lf 8412580088802280210486) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999920078253801626) (lf 134702523793446) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211529) (lf 972878686393663536) (lf 3211529) (lf 3211529))) (node (node (lf 14966579351) (lf 1117012563684425818) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 8043681241621995257920) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 7305541231908302716936) (lf 15504007331) (lf 15504007331)) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 11543347244) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 8412697187890150195264) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029942616135) (lf 891813890416492552) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 81000834017446539126980612) (lf 3441021) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 136353669906516) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 9372062998708729348180) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 8781623037976501747732) (lf 974947) (lf 974947))) (node (node (lf 1220629) (lf 5100699655) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 102259682132020) (lf 12550824083) (lf 12550824083)) (node (lf 14161600663) (lf 1103478675795738646) (lf 14161600663) (lf 14161600663)) (node (lf 2105565) (lf 765702103586127908) (lf 2105565) (lf 2105565))) (node (node (lf 14698111123) (lf 954868683179196480) (lf 14698111123) (lf 14698111123)) (node (lf 96111964126363120197550110) (lf 8412670160794827784246) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825364451359) (lf 134702523875376) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227927) (lf 108864000032838) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1409359877) (lf 3178841) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 15301640244) (lf 1351717) (lf 1351717)) (node (lf 12027628456416746422278) (lf 1144024264971223112) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1108012517094375590) (lf 5903624713299868942348) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1187975) (lf 12214255627) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 94563100688428) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 1103463281693196296) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 7231916392896497319958) (lf 2023603) (lf 2023603))) (node (node (lf 1252017190627065862) (lf 136348770959412) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 105015777091735) (lf 119852807847988) (lf 105015777091735) (lf 105015777091735)) (node (lf 1549291054346960968) (lf 1103492969715548186) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 141304358756543) (lf 855785095410728998) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14832377997) (lf 1117002667811340360) (lf 14832377997) (lf 14832377997)) (node (lf 140200551866527) (lf 8043645209526441345082) (lf 140200551866527) (lf 140200551866527)) (node (lf 9371954918371161129118) (lf 118759604789336) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211559) (lf 7969903275824812474438) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 56628540137507) (lf 119859250413626) (lf 56628540137507) (lf 56628540137507)) (node (lf 57730333745223) (lf 9150611991234194735176) (lf 57730333745223) (lf 57730333745223)) (node (lf 15168258218) (lf 7969669056758351577100) (lf 15168258218) (lf 15168258218))) (node (node (lf 2214731789) (lf 15301640203) (lf 2214731789) (lf 2214731789)) (node (lf 12819226795) (lf 7822284272944942678060) (lf 12819226795) (lf 12819226795)) (node (lf 1728707) (lf 1103464381473275916) (lf 1728707) (lf 1728707)) (node (lf 8121147447) (lf 8191264178321450680342) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563860629) (lf 981884783653765174) (lf 14563860629) (lf 14563860629)) (node (lf 136352328261814) (lf 1144040757645852724) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357961290) (lf 1103478676735262756) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195139) (lf 855785095679164458) (lf 3195139) (lf 3195139))) (node (node (lf 6375596059) (lf 136348770959436) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421857) (lf 8265096210403906191418) (lf 106115691421857) (lf 106115691421857)) (node (lf 17248821465) (lf 1103503967650562116) (lf 17248821465) (lf 17248821465)) (lf 3260721))) (node (node (node (lf 1188989885118226438) (lf 3391859) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 32438747504683) (lf 119860189937736) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663051) (lf 1035953265466703948) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 7969849200743446724620) (lf 17114718439) (lf 17114718439))) (node (node (lf 1543675923) (lf 94563100622859) (lf 1543675923) (lf 1543675923)) (node (lf 12953460909) (lf 8486457131592242069548) (lf 12953460909) (lf 12953460909)) (node (lf 121510330671253) (lf 1103473178103300116) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693419988264583272) (lf 7969732118148251156512) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14564139145) (lf 102263910137914) (lf 14564139145) (lf 14564139145)) (node (lf 855786745484361882) (lf 7822320307239519846454) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241869909) (lf 1103490771497566246) (lf 6241869909) (lf 6241869909)) (node (lf 3326217) (lf 7969876242132420296752) (lf 3326217) (lf 3326217))) (node (node (lf 53330676293649) (lf 1035951068926492768) (lf 53330676293649) (lf 53330676293649)) (node (lf 13356277955) (lf 9150485886046581620800) (lf 13356277955) (lf 13356277955)) (node (lf 57731139264549) (lf 7231790284410349322248) (lf 57731139264549) (lf 57731139264549)) (lf 3522875))))) (node (node (node (node (node (lf 548869) (lf 3375425) (lf 548869) (lf 548869)) (node (lf 12953329823) (lf 1117018060974129252) (lf 12953329823) (lf 12953329823)) (node (lf 14161633475) (lf 1026926274868248640) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280612) (lf 675614717875765256) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 106507) (lf 3408249) (lf 106507) (lf 106507)) (node (lf 10994520702000933650442) (lf 139651399532616) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698504387) (lf 8265123246295321624660) (lf 14698504387) (lf 14698504387)) (node (lf 17114718439) (lf 8781325800401094754324) (lf 17114718439) (lf 17114718439))) (node (node (lf 3422773267) (lf 981879282806915083) (lf 3422773267) (lf 3422773267)) (node (lf 3691421747) (lf 9150593961442522431532) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834291348) (lf 1103489670777962516) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9445854497302812229816) (lf 972878685319921696) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 972878685320429704) (lf 1008908580441292858) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1581245) (lf 9150485880549023481910) (lf 1581245) (lf 1581245)) (node (lf 15101305051) (lf 1103478677137915946) (lf 15101305051) (lf 15101305051)) (node (lf 3162383) (lf 8781623053369664536624) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335431) (lf 3244363) (lf 1335431) (lf 1335431)) (node (lf 6644097059) (lf 126455380754476) (lf 6644097059) (lf 6644097059)) (node (lf 125908377182403) (lf 9150593972437638709312) (lf 125908377182403) (lf 125908377182403)) (node (lf 108202919607636519910162470) (lf 7969876220142187741192) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 253969) (lf 3383707) (lf 253969) (lf 253969)) (node (lf 11068532857727317475340) (lf 139652607492186) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449731143) (lf 8486529217773582450784) (lf 7449731143) (lf 7449731143)) (node (lf 1007667) (lf 7305649325995941199894) (lf 1007667) (lf 1007667))) (node (node (lf 10182981059645083369476) (lf 116557292929076) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11363716796102272647188) (lf 1144016568389681204) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1108007568621060294) (lf 1103492969447112726) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 140753864720572) (lf 972878685588357156) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 10805797005) (lf 1116998270033264704) (lf 10805797005) (lf 10805797005)) (node (lf 106115691405471) (lf 9150566945342316298294) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025195727) (lf 891809491497566256) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195163) (lf 1071975470918910040) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 4630618117) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 109963377180726) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490512067) (lf 9150539933640156676168) (lf 13490512067) (lf 13490512067)) (node (lf 66527500755017) (lf 828743704692031500) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433739) (lf 12885426187) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 819749695282135084) (lf 3154468903) (lf 3154468903)) (node (lf 1843345) (lf 1103473177297993736) (lf 1843345) (lf 1843345)) (node (lf 2007157) (lf 855785094336987158) (lf 2007157) (lf 2007157))) (node (node (lf 1237139) (lf 837769595577647158) (lf 1237139) (lf 1237139)) (node (lf 100617327796375) (lf 1008922871206674484) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272265) (lf 1103473178908606496) (lf 15101272265) (lf 15101272265)) (node (lf 1153061708313116862) (lf 999900283486847014) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 990895282853200020) (lf 119852807847943) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 9371810785588751548574) (lf 8043681238323460374586) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 53332555800609) (lf 134706147819630) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162411) (lf 972888577166475338) (lf 3162411) (lf 3162411)))) (node (node (node (lf 319495) (lf 3506533) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 139650460008506) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 1008922871206674508) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 828753600296828940) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 16644104312) (lf 9731940489) (lf 9731940489)) (node (lf 8781505959783715651750) (lf 900814488574951468) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972369429) (lf 134702523580428) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114800375) (lf 1071939182069088278) (lf 17114800375) (lf 17114800375))) (node (node (lf 14563860617) (lf 1026920779927552054) (lf 14563860617) (lf 14563860617)) (node (lf 11585104751532957843482) (lf 8043618185729653817398) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122610379350171) (lf 972867687720615972) (lf 122610379350171) (lf 122610379350171)) (node (lf 3318163) (lf 7969849217236121141290) (lf 3318163) (lf 3318163))) (node (node (lf 10805829783) (lf 1117009265149542484) (lf 10805829783) (lf 10805829783)) (node (lf 141300197744801) (lf 9150566947541339553850) (lf 141300197744801) (lf 141300197744801)) (node (lf 13060754226330580041762) (lf 1103512763877933126) (lf 13060754226330580041762) (lf 13060754226330580041762)) (lf 3473717)))) (node (node (node (node (lf 548875) (lf 3547567) (lf 548875) (lf 548875)) (node (lf 1319057) (lf 1144040758250029158) (lf 1319057) (lf 1319057)) (node (lf 46734412128323) (lf 8043735284817523802176) (lf 46734412128323) (lf 46734412128323)) (node (lf 125909316706469) (lf 7969741112153366380552) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1155211) (lf 3506553) (lf 1155211) (lf 1155211)) (node (lf 12550791339) (lf 15301640268) (lf 12550791339) (lf 12550791339)) (node (lf 51132458688525) (lf 8412724220483030745172) (lf 51132458688525) (lf 51132458688525)) (node (lf 17114718383) (lf 7305793440084505690132) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161191059) (lf 1026915279751708683) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 9372062976718496792620) (lf 3959873587) (lf 3959873587)) (node (lf 16577716441) (lf 1103466581167652886) (lf 16577716441) (lf 16577716441)) (node (lf 1007707) (lf 7969903254934091546656) (lf 1007707) (lf 1007707))) (node (node (lf 10404368998033136959498) (lf 1116994971498381370) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 35738356244527) (lf 1008906378532192310) (lf 35738356244527) (lf 35738356244527)) (node (lf 1843421) (lf 1103486373719425066) (lf 1843421) (lf 1843421)) (node (lf 3293455) (lf 104465953521726) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597579) (lf 3490125) (lf 1597579) (lf 1597579)) (node (lf 12013838499) (lf 12482723892) (lf 12013838499) (lf 12013838499)) (node (lf 1026937276696404162) (lf 9372062987713613070400) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 131407143526567) (lf 909801898499457032) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385035) (lf 3539327) (lf 385035) (lf 385035)) (node (lf 103915728511141) (lf 139653010145376) (lf 103915728511141) (lf 103915728511141)) (node (lf 1827023) (lf 9372063005305799114848) (lf 1827023) (lf 1827023)) (node (lf 111830139851395718072385586) (lf 828753600967917590) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14295408787) (lf 119856096297012) (lf 14295408787) (lf 14295408787)) (node (lf 11437260579116744491030) (lf 1116998268757737524) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1108007568620961942) (lf 1103469879971020826) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 14093884496544902529086) (lf 7969903257133114802212) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14832328853) (lf 954873081225707592) (lf 14832328853) (lf 14832328853)) (node (lf 140200686117047) (lf 9371972910223507357750) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101321375) (lf 1103503966308384816) (lf 15101321375) (lf 15101321375)) (node (lf 3178785) (lf 7969885257028256448574) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10000343173) (lf 3211615) (lf 10000343173) (lf 10000343173)) (node (lf 94569074278532) (lf 123157516910646) (lf 94569074278532) (lf 94569074278532)) (node (lf 15503777987) (lf 8486484168583169130568) (lf 15503777987) (lf 15503777987)) (node (lf 16040878283) (lf 7453151215494289850380) (lf 16040878283) (lf 16040878283))) (node (node (lf 1695879) (lf 14228185172) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 837764093791649836) (lf 7449468967) (lf 7449468967)) (node (lf 5704933443) (lf 1103489669972656136) (lf 5704933443) (lf 5704933443)) (node (lf 958517) (lf 8781532967083465801750) (lf 958517) (lf 958517))) (node (node (lf 100615985488019) (lf 100064618446902) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925142) (lf 1144030862041055284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2040025) (lf 1103486373048336416) (lf 2040025) (lf 2040025)) (node (lf 2105593) (lf 7969885243834116915238) (lf 2105593) (lf 2105593))) (node (node (lf 1302559) (lf 123151745384459) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 9371846811632964010042) (lf 1581121) (lf 1581121)) (node (lf 1585320401323098144) (lf 909831586588475454) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3326251))) (node (node (node (lf 1368199) (lf 3162479) (lf 1368199) (lf 1368199)) (node (lf 819750800901554310) (lf 119859653066816) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564270279) (lf 1144030862041055308) (lf 14564270279) (lf 14564270279)) (node (lf 1648378493358686254) (lf 7969786150348663422988) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 10805715081) (lf 17046683659) (lf 10805715081) (lf 10805715081)) (node (lf 11215908654132681342992) (lf 9150485875051465343020) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 51132995510293) (lf 1103500665357533196) (lf 51132995510293) (lf 51132995510293)) (node (lf 2089207) (lf 7305703371390492999706) (lf 2089207) (lf 2089207))) (node (node (lf 14563942549) (lf 1144014369970962486) (lf 14563942549) (lf 14563942549)) (node (lf 105015911276715) (lf 864791189114060854) (lf 105015911276715) (lf 105015911276715)) (node (lf 120410684874907) (lf 1103478676869480486) (lf 120410684874907) (lf 120410684874907)) (node (lf 3547567) (lf 8781623050071129653290) (lf 3547567) (lf 3547567))) (node (node (lf 12819095707) (lf 1026940568519524359) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933595545760) (lf 9372062984415078187066) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15369789603) (lf 134705073422430) (lf 15369789603) (lf 15369789603)) (lf 3408183)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 102266124582956) (lf 15100813457) (lf 15100813457)) (node (lf 55531042054213) (lf 9150539929242110165056) (lf 55531042054213) (lf 55531042054213)) (node (lf 134155788124324) (lf 7969786148149640167432) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 123159530176596) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124504285601153036) (lf 9150611997831264501844) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2105521) (lf 891794097059708948) (lf 2105521) (lf 2105521))) (node (node (lf 12013756563) (lf 102258474123275) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 1026920777309929524) (lf 12282388643) (lf 12282388643)) (node (lf 16577667223) (lf 1103475377260806166) (lf 16577667223) (lf 16577667223)) (node (lf 958573) (lf 7969741127546529169444) (lf 958573) (lf 958573))) (node (node (lf 12550660251) (lf 900825487650652224) (lf 12550660251) (lf 12550660251)) (node (lf 69823350956063) (lf 1144014369366573110) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825498701915) (lf 1103512761998884906) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227925) (lf 909835988728627270) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7158066364012550996100) (lf 3473749) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 14227767348) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276495052932) (lf 1026930672914759752) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805189808295) (lf 1071931485487693832) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647215) (lf 425995) (lf 647215) (lf 647215)) (node (lf 846773498580123788) (lf 136354877866086) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040714443) (lf 16443179131) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 7969759134248457289750) (lf 2007219) (lf 2007219))) (node (node (lf 14295408773) (lf 125351036878859) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503480342) (lf 1117002666804314164) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526963769429) (lf 1103478676064174106) (lf 66526963769429) (lf 66526963769429)) (node (lf 141304358953183) (lf 828755801064947750) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12684894357) (lf 1008916277022687304) (lf 12684894357) (lf 12684894357)) (node (lf 105015911309471) (lf 7379562422871689527354) (lf 105015911309471) (lf 105015911309471)) (node (lf 140202699612319) (lf 134703329247300) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195173) (lf 8781623061066245931070) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 11074117765) (lf 11074117765)) (node (lf 1026915284114751620) (lf 109963645616186) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 8486511190180933402696) (lf 48933166964805) (lf 48933166964805)) (node (lf 15973761226) (lf 8781316788803793485836) (lf 15973761226) (lf 15973761226))) (node (node (lf 7600842271574581133446) (lf 15033491552) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 9371783753541599313964) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 134699302060040) (lf 14295916739) (lf 14295916739)) (node (lf 2023543) (lf 891795196571336726) (lf 2023543) (lf 2023543))) (node (node (lf 10805764245) (lf 954863182198259723) (lf 10805764245) (lf 10805764245)) (node (lf 12953526455) (lf 1117015860944044084) (lf 12953526455) (lf 12953526455)) (node (lf 52233044189211) (lf 134700912672800) (lf 52233044189211) (lf 52233044189211)) (node (lf 17248821441) (lf 828759099868315690) (lf 17248821441) (lf 17248821441))) (node (node (lf 6375612447) (lf 125353654517836) (lf 6375612447) (lf 6375612447)) (node (lf 1441187619047604256) (lf 1116994970222952506) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101321377) (lf 1071961173174108222) (lf 15101321377) (lf 15101321377)) (lf 3178801))) (node (node (node (lf 9740205138888510980100) (lf 3342703) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8486322024707295297670) (lf 136352327729216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502109321) (lf 1035951066443415628) (lf 119310502109321) (lf 119310502109321)) (node (lf 2089199) (lf 972878683977744396) (lf 2089199) (lf 2089199))) (node (node (lf 1319057) (lf 819749699509993516) (lf 1319057) (lf 1319057)) (node (lf 11879702701) (lf 1116987273641558060) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726248130400518164) (lf 1103466581033435156) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023607) (lf 101165405372442) (lf 2023607) (lf 2023607))) (node (node (lf 12416458889) (lf 900822189115768890) (lf 12416458889) (lf 12416458889)) (node (lf 855787295844221082) (lf 9150449851752004452406) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 990912328639266970) (lf 101166210834470) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227913) (lf 101166881767472) (lf 3227913) (lf 3227913))) (node (node (lf 14966841503) (lf 1144034160575987723) (lf 14966841503) (lf 14966841503)) (node (lf 4765294659) (lf 8265042170506912530496) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 7969624018563054534664) (lf 1859779) (lf 1859779)) (lf 3391803)))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 1335429) (lf 1335429)) (node (lf 2617548835) (lf 116559775957036) (lf 2617548835) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 9150566950839874437184) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616103) (lf 999900281473581064) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 11611021453) (lf 3473789) (lf 11611021453) (lf 11611021453)) (node (lf 59926403964941) (lf 139652204838996) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302214727) (lf 8412724223781565628506) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 999880488116797460) (lf 974931) (lf 974931))) (node (node (lf 46732801122323) (lf 9060319284) (lf 46732801122323) (lf 46732801122323)) (node (lf 837769598262853778) (lf 954865381221548084) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16577716423) (lf 792716006044074006) (lf 16577716423) (lf 16577716423)) (node (lf 2105533) (lf 7969786163542802956324) (lf 2105533) (lf 2105533))) (node (node (lf 14698373275) (lf 954868683447631936) (lf 14698373275) (lf 14698373275)) (node (lf 96114251527134608588390430) (lf 8486457137089800208438) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12913153249393756454942) (lf 101166881923120) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277079) (lf 1071965575314260038) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483101701) (lf 3227993) (lf 2483101701) (lf 2483101701)) (node (lf 29140078338083) (lf 15435874356) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217785703672605851654) (lf 8043735289215570313288) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720617126) (lf 6051198665889813790732) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1302673) (lf 12483354682) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 954857684640104492) (lf 3288719403) (lf 3288719403)) (node (lf 1695945) (lf 1103464381204840456) (lf 1695945) (lf 1695945)) (node (lf 1859795) (lf 7305703369191469744150) (lf 1859795) (lf 1859795))) (node (node (lf 1252030384766599174) (lf 139647037456436) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 101717107859607) (lf 123151745384500) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549304248486494280) (lf 909811795379175450) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 140203773386943) (lf 882806693175001126) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12684796045) (lf 1117002668079775816) (lf 12684796045) (lf 12684796045)) (node (lf 140200551833775) (lf 8412580091001303466042) (lf 140200551833775) (lf 140200551833775)) (node (lf 1843297) (lf 134704671424600) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 8191327255104513048646) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 3162467) (lf 13221798021) (lf 13221798021)) (node (lf 56628540203047) (lf 123157785346106) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964745) (lf 9371972920119112007752) (lf 48933166964745) (lf 48933166964745)) (node (lf 130857051963562) (lf 8781325796003048243212) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 3288473613) (lf 15301959780) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 8043645201829859950636) (lf 16040452267) (lf 16040452267)) (node (lf 1728659) (lf 1103466580496564236) (lf 1728659) (lf 1728659)) (node (lf 8523800679) (lf 909809595080851478) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805764233) (lf 1008906378532012043) (lf 10805764233) (lf 10805764233)) (node (lf 1531963) (lf 1144050653250650164) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 134702523777060) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227907) (lf 891813892698193962) (lf 3227907) (lf 3227907))) (node (node (lf 4228112407) (lf 139647305891916) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389105) (lf 8412670162993851039802) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101272225) (lf 134703328591940) (lf 15101272225) (lf 15101272225)) (lf 3309873))) (node (node (node (lf 13490004101) (lf 3424627) (lf 13490004101) (lf 13490004101)) (node (lf 32438613270563) (lf 123158724870216) (lf 32438613270563) (lf 32438613270563)) (node (lf 12175202411205714526218) (lf 1117018059967332428) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040911055) (lf 7969885229540465754124) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812111379) (lf 954857684640038919) (lf 1812111379) (lf 1812111379)) (node (lf 11879686289) (lf 9150539918246993887276) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406084) (lf 1103475377126588436) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1693419988264583256) (lf 828753601639006240) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 828750302433935496) (lf 954865381221548043) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953559227) (lf 8043681236124437119030) (lf 12953559227) (lf 12953559227)) (node (lf 6241869901) (lf 1103500667102363686) (lf 6241869901) (lf 6241869901)) (node (lf 3178765) (lf 7969885249331675054128) (lf 3178765) (lf 3178765))) (node (node (lf 1297071879269629968) (lf 1117015861950873696) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 13624713411) (lf 9371846814931498893376) (lf 13624713411) (lf 13624713411)) (node (lf 59930430971941) (lf 7305577260705321746440) (lf 59930430971941) (lf 59930430971941)) (lf 3162431))))))
set_option maxRecDepth 524288 in
private def p33337 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e43cec4af01ad1e2e03180b900c61e2c441879d222604ea89ac3d103fd44ce0458142a263205c3b9512f8f4e2062896c3fb0901425e84b80b8a0cf0b1c833512b81f21e1a894c819104b2254412478781260b4c06b407980c602e43c388930ee601e40028258a24f0bfc06b481b81721e1c3c5889311061dcc40d8077000e10f2892c06f05aa035a890c1db01124482891c32d20e94486082911f865a050a88ec03b01391e3e05c878f10a621d4339511b81c6127c3b05117a22e02e288cc0ed0575445e3c590b700f11e463c880b8a22b1cac1d0413d80c604f2889c32b04dd1d8623080630ec144463c380b884b30964131487d913621f4357510f80c600fc03a510da16e1f6a885c0e1058241d2884c0630082119c03b510787a20bca882c72b0ce541d6031909f10a61f0c1308011000a41d284fc0630ef61e8484f5097a12e0992881c0630281440608281d901160d84196818d21d243fe84d87a8902b220c40a50fd84a2095487dc22d056d20864028820a1f3015c15690f7845a093a3c4c789017143d60758302a1e742e40ff50f186760fc2877c2fd056d42461159090a1db018c06d809900ee43ae85b8782a1d3041409d428186c20a02830c06f20c1439e0458280a1a31b2486850e587220f4a871c1e103be41441b290e191521fde44d87f6a1bf426c3d947cd90e61f3286ec8891015436e02b81ca8ecb214c3b250d985aa09ba86bc6fd21ab1c64443889b1131434e10883ee8edb1db441c506185aa418242cc8590b95434636c86fc908f226c42350cf85d2410e33386988feb410c3fa488991162222866c78f017120ce44d8832a19715242f050158d9e0c2419247c78f8e4054177504987a641243fa50c986120c8a863c1ef079943163218fe4a1870c3c1cc8364914b229c45290508f2b1e5444a8774a18312c406b50bf897a16f2859c6cf061242ca841c0670f1a1f0405c866904cd1f2614180b921061f2285ec8930f8d42ee2e9852c8f7f220c3df50b98f6642de4418776a16b019409e414380ca050a859c32320660d92858c8a70fe942be06983cca0cb1b3c191904f0df91f663e487d905e11e0644a87809fd3419417847718d5e1c647f4887a8e631dc439850ad8d921dc482850a38116019c11190a305061ef484cc8950f91425e84c87be8f7708641f9476980ce428a3b3c82101721da43c8475b8f761f0c3ad87670ee6207c84b50ab8f1602e23b0c0b90f0e1e2c3ad87610ee6206c84bd09700f142a6441881aa14f1f0c429881ea14b1f7c17850a38446098a850c3fb0889427e03a800302751f6644a87d8a13b025425580d6a137220c3ce509991061e2a0a1c0b90f161d843ce81428fbf1d9c3ef5097800e10fa3ccc8930f3141e60329078a12b019401f80e1212701d4831c0b920c61dca848c2e100de0cec137508f90e61eaa846c46b0865422e40b87aea0e341c43dd508983b204ea843c2e106a1421644987ba8f4f22543d348179126205a841c8950f1142061f283c8a0ff1ebc100507d8f76224c3d7507b817e0c0a83cc10520ef02e43c587610f3a04f23cfc79f10e61f0283ac13b00ea41ce3cc907191261dca837c7b120db22543ca506b88e2149a834c7670f8509663e180b90ece1e3a128c251003e09620d1c0910345419e1118260834704440d1506581721f5c831c8930f0d4186115826ea0bf01bc170822b04e1417636c872f1fb21bea7fbc0531fed416e3978771914a1dc444bc8970e313f6e04881a2878f1b647ed43c5878e03441e250598e9219f43a147f38dee0d5c0a68317069d1dbe3b787f2a06740cc3fa5057846a08dc362476d8eda223a82ac14d06a1414e36d86470df5414636c9036a05f40bc3fa504f910e1f8e44d87e28ed722243b5880b07a540ee17483d28b9b1c642e6903b11311c0e368874f0e05413636883590e9e1c1a825d003006d41263b88806a08f015c12950458dc21cc2821c771100e0f52820c3d5066640fe40387ed914e1fb281ec5c9106640ee44d8856a0731b5426985450b2204cc28050378e1a1cc281ac8a52067229c3f050318b221c9a802c3250fcb1c6480287e48dff1b2437f487f90fe1aba41ac88b106921164538844a05f229c442502d81ea0c0a815c6d10e0540a63b587f10665409e44587e4a04b0c0417c80d6a0470e1c393502185ba0a4a80fc5c910b3222444588588c231b4c308501d8dc20e54198501b803a00cc2185019845e08b41bd50178a42146408d452f880a14ba80ac8930fad404e1c0837aa0231ba438447ff91261ffa807c3850e4d403603886f308a5402e40e900990e61e7a803c71910c64016445889ca00708bc11886c4a0031ba43814fff897a035a426c89310991c2e368870a9ffb01ac07880828a5f025425984888a5314bc35d85289ff717542e887269fe302541ff8ff09ff312b4038846b07fa114a7fbc06b01e611d40414ff583d6175c25785bc9fe701ac256847108a53fc625584889fdf1c641e98899113620227f6c3890e4d3fae2ae8719108a3fa645388969fcf08cc1494fe58d921bf43038fe3910e218644d88609fc30a9438c87d510f2227a7efc6351f993f762bd855e9fb71bf43978fd9910a3f5e45388a49fab1b2436e86fe9fa7135c26c80369fa31b2437f86a106453f3e388830f071a0d8a7e6c23305b609da37dc6c90df5) (ReplayFast.packedGroup 6 0x98a874c32d21d21e7c13051eb895a114a8f4c4d309fd479e1c48302a3cb0b5c07a83e50605478e10f910f20e209828f0c06d03e6035a8efc3df06054776377874b0b5a1d128edc07721d743ac04d46938d261c9a8ecc1bb037a1a5a346c68d0e81475e1ef83c2a3ab17ac30851d38cee196a8e3c3c907960e0c8e351d1a13605028a2c06d2289473e16590aaa39b035426451cb86c20b243d290bd2392004414351c986c2076c0c651c7862a0dea8e2c3a701ad1a5e34b8726a37b0b5c8de51c383ee3ffa3dcc22105061ee412351c18be219728dfc3f7087946f60fb9112a3770e2415c51b9900a1f128aac1f300da45528dbc7810f6146d689b8434a367161438c51b18582187c3374fff85ca3ffa8d7c5eb0cb946b63cb8782a35714547cb51a98f4a063a8d3c03b00e946961848362a3470cac1e151a182b6070a8cfc7730f3245f28ced0b52337402400b5199895a13228cbc32b2111458e03e91630ee5465601a8432a32701dc003843ca323220c091518f8b8a080486fd0df216946363e288210881462e2768124a0ff217483f5189a16a43fc0c751878446421485e8261050e0cac8c2c35f0785460e3ef82f2a30312ec1fe8452a2ff1bbc3a0517d83b2041485a517b901a1c628bcc2e522ef12ec06b5175808602628b9c24f046219728b8d009216945be39f82e507951f6615f87d8a2db401c305516b86be0f3c1e1516981321e0c85b8074a2cf07448b2c03d21e5458e3cc813ca2c303b4051515f87fa10d23e3c08b052e08843e3515da13642d28adc2bf04421f663ec8282a2971c6440683d4a26f100c20086c4a25b01d483990888e770b9439d83caa2431d2c37785ad0e8144763b987992169446e3f687e08f731ee43e551119102216c2e4510b81ee1322883c495105f20bc44051058f82402409d50ed8dee0d52871c2870f96430e84d813aa167419c1a9c7c1201242221a6c34d0d7a0d4a853d0a7087d42b601d80988f1701bc3c550a389524412850c1dd20f11f1e15f87c684b3019c12c509780ce425a398c70d0e61420e1679082a12b023488d505d83b2438a3adc0690eb541160e990948503022c14050118586441a7eec08d2259229e16691209147128485048a18e1a42b244fc08721d90f1e38683c6913b1b44808489b83a6452a44cc071226d04f60e9813c912b074c8854893810e4472445c2c72145220e38890b290ff1c44861487b80b6093a43cc70d20b921de386904480eb018c03a407b80c601ea03bc06300ed01f6031807c8ac31c3c2b0455d8e1e1572304c6cb0c11182e365860a831b02240c6426180ce098204ec08701390a0e0458282831f02240c741938112064a220c069088110fe034843e8133021c04c447f811a11fa21ec069087911160348444888701a4221426780ce099a131c06704c509960338264827f019409f414180ca050209dc0650275026e043809a864f1b3c19343258d9e0c92194c6cf065113de36684f689eb1b3427a44f38d9a13ca191c6cf06450a1e04582868903023424046fd8d921bf2396c70d0e590d8e38883628ac71c3c2b1455f8e1e157a43ac70f1fb90da6388836886cf1c441b343658e220d92380c6c90e0113c636684f08e5f1c3439747338e1a1cca142c08b0509064604481908c1b1b2c30646058d961812303c6cb0c0d152e368854a90e7222c43f47f191161fc2431c88b10c521be44d887a9053226c41447d191361f423afc8830ebd20fe441883e8f73220c3dc479791061e5a372c8930dc9179e44985e690bb224c888475991261d62411c89310dd203e4498822901b203c40647fd901e1ff23f5c80f0fd5216e42e885a90972174425483990ba20e2417c85d105d21a643c8868905b21e4416486590f22192357c8a70d5d2016402887690db20144364855900a2152421c8051085214e429887490d7214c435485190e62142420c87310811ed643987b48ebb22543ae4813912a204a3dbc8950f6d1c6645187189103228438c487b91321c6242fc89f0e311d8e44e87188dcb220437246af90f61aba2f3c85f0bcd005e3b180168ebf1d7c00b475d8eba005a3acc759002d43ce070806321e545661b081db05920e72833c06720cd422608280652111455e0e89138a1b301bc86c50c98d9e4322810c0932041122604a84888147023c05146138da6184a7efc06f1fbd09be037826e84ef01bc13b427380de09ca138c06f04e109d603782748527024c1494fe781263f9a280c6d50a01114e03884528c2f1b4c30b46158da61852283c6d50a0d140e36a850289ff1b5427f45058daa1412041c06b01051c1636887048e131b4438447078da21c1a7fec0511ff93f360378fcca2ab0b9486047c78f8e0a0a879d0f300e944e60449138a00317dc01b47778eee220c3ed82f28fab21e43ea41c5870a0aca0e1c1c50e4a070a2a5c54b2001454e16180e507a20bba8a8c0e5226943a60ed8067065a43a28a7c5bd09b615da3e6c6770e8f1d243a347ab8f9a1eaa8a6d09f1007214c40147a591261e923e1c08701be0a8402280988ecb005c3b287c2a29703f409d5149812207c4889514788e214b28a2c1e701ad450e01a8436a28308ac12a513f828a046a3c6c44d0a5902e605c878d10e621442cf513d80d60144041513b8f1a02e289cc0ff031944060339100a26f03e425680d6a227)) (q (ReplayFast.packedGroup 6 0x40a4455495392a60cca4b6c7eb23b9259e19986ff12a71dbc448494d9072223c7ea48f38b5a1782418c0950126198c4b3470b8b2e157a14fc29f0272023c04892e912da1c2c41888f30e3a1c7c4a648318e161b240629039053e1c4409c80c7012a023c049809107160f0c1c38211128e070c0e4811d0af2162c418895912c2254c4ae84cd0a6e13cc41c88810cc2259e8d7896690631b24388809501260c3c36e897d125624c449784cd0a6e13cc41886af0bc619724bec6dd061e0c9488d833292eb274429b89c491e723cc1c390d2929b07240ab81ca91e7025436490390e22023c049897511e60e2415b82b9128e0ba411e897d129a39cc7c58db50e4e0f4c2bc88091fde1f8c24890c9124526064ac853712c125364cf85371341251e04780910b1e084c0e448f392ea40e44a688f3133e14dc29c89a109862662479c6dd061e023c0498091071a251c7ae8e73066607ec3f787f103861f8c405811d07a60c9414c88f2929b40e44ac85370a722584261894c92fb25f429b899f071a25624bec9a1071a25824bac09301223bd47b083611f19251e36e830f071a4102385c0c512da4ba414f80c7128e1c7c1c4838707861c2a4b6c08f012205848d0470b812a023c00d80930e1625b44d38913071a3d74739829d22e63c8a4a3c0c525d240e414f8711018e02540478091128e07ec108815702c20f0c0e5871d0af21c2c4ee896d13ce269c366838d1ce63e2c1ea849122f5251e9749039011e02440e181c9023a056c38e85790b161c2c4ee89f513ce24f42668095012640543f48839123313d420c91af14110a7e047809125d20a7c0ad81571232263c385871d0e3e072248cc29f02ae047481c8981128e023c04886dd123207242bc858b0b1e26144c384cd0a6e492248cc0c5053e24644a386dd060e047481c89810272031c1c38325078625d43f087eb0fda22441998fd5072a14dc4ca429fa5d240e44c086cd128e023c04980910386058410989870b0225f438f838911f61c2c4c785371faa39dc7b08dc1110e0a7c437497d811e02440e5871d0b1625f44c2870f25d61c2c4c752eb8b021b3404a808f0a6e3f5473b8fa1110e124443752e9811e02440ae816303854b9e43988aaa5cb0e1417e83f2a48f14dc26692470ec54b8e93d84f0a5c31c941f947518d921bec443886110de1a8c30347078dd2153c3a88706a3bb224437e4995930e47744ca52df85b608cc13852dd88ce180454052dba2124b66839813aa5af0b5496752d580b2028a969ca991512105453d4239847208ec36252d181160afc86652cf845609c2966c38922c144a624f83fb088a44a424052cb81ea0fac18152c989460fec3118444a58f188c221436f811a128442e4345859a078c85541138472044c1b78345063d03ae07582ab01454b1636f872ea58703d4960c1e901ad4afe07a92bd83d6035a95dc2d305524ae61168292914b22944424fe39fc61bf2958c06d25614ade36e86faa56b1b2486a8fd4a56747f421e52b180e214a2957c4bb0e810cde8fe8442865f0cbc3508336a55b18d413b52ab85ae0c0a8c5c04b23154aa604982dd01ad4a9e23284ed0a7947ce0de91f28f2b1194276879500ed4a9607e81051c751e563ca8124a0ef019483b52a383b245743d4818ca543017c01b529f857e088414b8282a53b129c30e843ea53703540618271003e020a21cc4b308714a660f7837105ba0f0a94bc37120414a562a0854708614a4e07580a2a523409c405528f87460c541ba528d87323f547ec9036a517179430352898b1a13fa943c2dd07954a1626a84fea5071b449414439880a114a217c42f004210e2941c74f0e4d4a0602c927f87fe10c293ec3070fd60c8a93dc839110149e62cb857b0b9549de2c484d50a0149d6386886ea4e720cc43086050d5213c224cc58508321262938c4d30a821402937c39106cd49b620591d4a4d7053437b8530a4d31bdc1a75267885249962698502a4c70c1c1ca833288031afc309861100be1004218526189a6140292fc7f9204e405292ec6d524b71d4c39352598dee05341a75257851a404a92ac5930ae5492692484f2a4a717ac32b525187160dda926c58b2499493e37b814d0a8a14aa926c19f0ae5492e21486108ac3165c2b052499072223c37f5247906a13ca922c6d90dfd490e16e83c8a483221c37f523f8eaa1c9a91ec5ef0bda00da91dc19f2473136c2b9512785ee449a2b1c57d0ac5486e3428683243548de34280d6842f43741ea4209842e082406b523587160f52919c28d0cb148c60ba81c6a45f1c6434d86fea45b17ac309522ba1aa1bea914c28d06e9489e33b8742a44b0c241b45223a1aa1bfa910c849243f222437f521d895e486e26380d68ac713342b150c785ba0dc4863521980ce207c8549069215600341315217811a128c42e5215803a093a909c05b04a948461fd846123fd483e0f580f70f39483603288a3201604ea905c04300ca037404c889b0f321dfa1cec2c307a20e72904c6d304a9481e02080e308ce01da902c5f10cad480e06f848d008e0272900c58f039947fe21f91fda26201da8fdc5b109b615c28dbc099236e08028fcc3d103aa43ca8fbc1df065a04ea8fac5110311429685287a0a2b70a5c8ad51f383761c9a8f8c03f00ed40062fc9000a3df18b431986c4a3db1bc43a05071a0e2) (ReplayFast.packedGroup 6 0x1ac0308e071c16074c06e8e090d2a38dc16784a70c4637da704c06b1c3201ac2eb8e0b01ba06b470485a51fe13806038806b1c5a115c7144df7a0ee4e240098444922301c40358e2b1c0201ac2e885d508aa335474d8df7005200642198e330ba2175474f838900d617442ea8e9f19aa033405e89111c2e0c0c70a491180de01ac70780711c561884066802712220a6470983830525244699d89109d3f01ac66a87269d37006496687269d2b01c40358cd519a2115c6674e2f89a64a2270ac07100d63852373c6e720553826037806d00d611747038e111c1638bc70482c103a6023424f90789c2f01c40358ffb07d2385670c8e1508ba385a70fc02900321b5436984349bf74ddc4fc806b1bf6174c0ba8e1e9d27067c18a83769c4f1bc499f498f8afa263a6fdd37713f237ec22d80710ba6389a6fdd37713f2174c6fd490392064052713c1751f3537ee22a85411bf605d47c94e1b9c42116470d4e019c4e11647194dfb8052006421849ff910e1f8c8bd49fb910e20cc27b49f993f64e1c03580711bfe3a5474b84691d26174c9a889ff0c8e27e24fdc455019e02f44fd846108be3a6c74f85d3099127ee9a8806b00de37ec7009387271627fc701862113f319244fd933b13f14e2e036806b0bae15240c05389903a42a480490ab001642d29c3c5bf26ed4e162f48612a7071afc35c852ca7030e1491f537f859a448a9bec75525fd4dee3f18328a6f300ec8494fa59f4a11a422f8f9c9f4b3e642308fa49f2b3e54233845b1f393e567c884611f294dde22a9375819e02f426453739ebe0a647b853718f3204ea9b7c6d30e4d4cee379933aa6db1b64396536b8de617c4320463f8dda18fa9b4c39120a14d9e1c183c8a6cb076483c5361819a032c9b053638dde4d3a9b0c3db07954d7e443935d8fc60c8a9adc755204546b604d91ad024947fe00a800523fd4d161c19344883f107c4098774a6b315ec39853578ee6205c21e535580e201b429651a1a3420c8a9a9d10d05e14d3606780cb00e201b49a685bca6a3153c3748702a69f01c403684d30a594d3626d852ca20b4414133534b872a21dc9a4c3d3268f203445753458b16067c0e3463f80e201bc33e863ea68719dc34c53418b161c9a99fc06f00da0ee418a8354a67b0054222533b80e201bc99cc5e90c794cde037806d075e0d3299ac6530caa18e21cec1d507394cce16082588eb71d6c1315331862a4cbe1c08376a65b0fdc22b843ca657087c994c2cf04c54c9e25d8452a64b17c432f53238e921a32990c689263f17c431c531d87fe122298dc6f10e854c661d485b31fb54c5e82b826ea62b156c0c9511583c60b4488a531380ca078486653118ada14ba987c2c704cd4c360ef813aa31307640829188a617039c04153098c46088c983c263260e1f123e7c2830f9e4c1e402866e93eb27d4337530583160d92947c37f251d4c0e0378271005a035a980c88710c2181297fc37f0e4d4bf633e86ed0e814bee36d86faa5f3199424a52f789a64bd637b86c4a5e71984979500f8eae403a193c6ab064d43be34f86a121dd4bce20a86490c094bc60f492a8a5df1b6437d44e98d5213a430552ed80aa028a975c5e90c2149fe309861100be49fa974c5eb0512196293dc85f105a126a938c6f70a4d49262bd85970ab94706212842d006d41c61ca83d4a0b3025404991c08fcb1b3c3f249819c1a3cfc22d8f4092c317a4226863c92bb1d8c4acd027064524be43786a509e520c6838807686b70d6c46147078dda41621adc83111d60d6c38349138bca1b2c3b848f7805a09ba418c8f7106224c44b0890b1225248e41c84f0906323dc418890b8b220e1c4854831906216fc489c30f0d921c440478091070e08440e481c30af2162c08e8923064a1fac38c8665125d20c62df86c90e22023c0488831070e244c4c089590b02220441c82110392070c2c5811d12b9491e333872ea08319d434c492b8a9a14aa489c08f012216441c3904086b70d6c489892b133223da485c6d5247d242619289038fd6224437f48f791ee1b741c389312236242c48185810a6e1bfc44388330422023c04881c90386162c08e898f12114846047801b012600b412a82b8a3bb023c04982b6a34321943f34999870a26628bdc307064924ae49588c2a237023c0488591208304cc0e54931870e023c0488930a0531bcc3c64f8b8b1a49c23c7c4a30f1d27d642990cc92570d6c4958912933f1b241cc83c6932b237c32188e48fcb1f948644975910e1f8c86449318b1e08640e4492f812a024c331899492570e1c04780910422251c0e181c9023a04cc2bc858b124640543f487eb107224ac4ba89c5131e272a495c7110d92267a491c7110d9224c4491892b125e1994923499f8cca1c624c7c4cd09e5257627984cd12b9246604a80910b124102489c98f123240a44fa899f122527d604a801b012600b414a91af04a5246604780911f16244c81485790b22162c4f389dd13ea1b3488d8919023a08440e14919899a02540498918a2371994388927aa1df13cc19290d38fd620ea820c4d50aed40a61c3808f012208440e44f8b870e3d76047809305713bd62a7889c9ce7217c43286049413127c90849d78572268600d802d04a9267e3928999811e024c8774995a35e275a4c3c71110dd261604a809323a5259e36e896692fb))) (q (q (ReplayFast.packedGroup 6 0x4fd61ca93b6a7e71b24367893aa7e307bc1e453ef81e6020a9f6c14d27114fae0c58562a7d31b841ca872ea7cf081406b53e58316072a456c84b115a1cb29f1c6f30c8140ce81991a4a7c30e44868902f23494f7e3768640a7bb0ffc30853db847608b430952218db214dc91093d0a76b4ed445553d989be00da9ebd0350e5d13ce37f88870fc620cc27953af8e1a4eba9eac8870e014f4e9bd8886a7a3133492453cf806e0c749e6c4df0d894f2e0888528a79349cc44353c78d7e44fa9e2c4df02354f0e2cb85d4a78319242ea53bf8a6e13da9dec2fb05754896912903321914eee89382baa773229437f49ff93fe3f529dbc2171fa94ed644490d0a7671b243668b4ca763079406b53af90de221c86853ad910e4bba48dc06112354eae29a853718b94ea637486c4a74f221c37d53a5873221fc9d1d0e10e5d13ce27986ad06494e8638686d924454e7e86a8700a73b0d746df53198a6a14dc59b528d8dc24a328dbc0dd236d463e0eb918e9f37190c7cd4e2581ca3892906c1f126310d160338344a1d30784906505d859a43a27ffc70d20b937f60478ffe9bf303fc6fe4045808a37e298ac1dd26294bde36a92f6a58f129c96352c385ae4b0a479c74b11e54a8e08292a28ac315ec2b0428185920a02808c0e52021120625184809fbb127c7ee48a380d2228a44fc03b113d0f1e36483c6a0f307c483c4e1b9f16386a972c75525c94ab617192aca7370e5443b516f83ee45ba91dc58b2475226e032889a9127036c44943af8e9a0eba97ec74925f94c2e026930a9fcf0b6c7f353998c461d6a9cbc19f272b15cc361837aa3d3150c8f453938112022c9125391897a4e3e16f80d6a71b090c153538b845609ba1d7c3af26354e262a68528a70f0b5413a52b38062007412a481b9036000400792b2a6ef0e0c1ba5363845609ca9b0d07300ed4cfe01e91f8a3ff0fdc2205153852e454a3add1ff0eb54cee25e81f70e7e16f2987c223261d4ca62d99238a6131d2c3a252958dea17a431c52898832105c53c515d807645727ffc06b01ce3ffa8f6c79f0281094e1168252a3cf13542b951ad8bea00da8b4c3cd07960dfc1bd515d81b645a287fc1ef06e20b7419e81110786431c0b48fdb09b64c643778526a1bf0f248f683c2a0f312d42b685bca09f163c1c4925a9f8b1bcc31c4fbf851a0aca7d8c2d504e13ebe87f81929f4b19843024f9b8db6179498086fc9f330c1c3b84f958bca190c37e888710c221f438986049f27188c9944f918b2214127c0c57d099a13c274fc8870afa133474f4f6d8e5a3f6437f4f51843e4cca7a7c76b0e013cce35a86b10a613a6e0e98e9a9e1b093c30a4f0b8402074c07e90de9daf0cac94c406180c211542a493749da71dfc407847e9d3f20cc2784e1b80da01c429480cf019649dc9b185bc80c3018408e806d00d6386c0c04e9b81ca41da70dc455019e02f470d84c89d2f1d243934e958d761b0c1aa4e9183a63a3e07e90b49c6f075c1004e3383c242d2716cff11c5749dc2184e2989923e2c2184e258542026270fc1e10275386e2eb92b09c33077c9bf4e1788ce376270ac4e50249384e04b81c29c231c840e64e0f81fa45722eec5db0bb9382e07082009c13074c1004e078086037404d4dff8b2249826fec043024937de09287970f5137d6246809a9be7010c06e91ac80c337d46f9807100d6018470d8e1c80c337d4030807100d637dc0ba8dfe8bbb17743934df79be637d40308df700d611640ba8dfc9c070cac0a04df780d605d47014df59bee119c6fa8df300c201c47ca807102ea3a5a700c32d112937ee37985309bf30a8404e4df780e237cc6fa8f9100c205d47474df59be601c47ca80611be6116c23081751d2137ce03084550052006406780bd252a13224fcc8191223209423f476d8eda1c0243dc7eb0651018603087698b264ac227ec6fd07d3413c192436b81c60b04157c85d20ee1dcc001807480c311544fc93771bf601841f4845b08be13f41b5845508b6117c27e876908c21d4c39381b700de009c1578f331e223d4c01f80e100ea1dcc84286951f96188c99544fd89fa17447dc43db844609621b5c9f926ee37ec030875307d2117c43d81b70bc2118406680cb00e201bc0368fa51e223d4c7718f8501c2074c44a82c122460cac7da936107b60f0c39f836b1f963db4253930890f7115422d845f24b61da670f8dda87d327e49bb8dfb00c224443a980cb00e201bc03685d10bae0fa47cc8ed31e9e3c2c6f180e103a63f0439387691efe0b0444a912306563ebc1ed916f0d311da60388027055e3cb401f807100de3d3c03a8773210a1a547e1861f26551b9e1638768855f0abc43d43e9a6ee37ec03089110bae01b4035818700c211a49bb8dfb1222175c2e8875300e201b47868ed71bca03840e983e90e4e01b40388ed700de3d44373937f1f611b9e1ed93610dce0d721f4c06d00e23b5c0378f51065622547c080711bca033405e869707d2479a488c0711f7e11a47e245d5914a434227ec029003213f42184061a6ee37ec958806d00d6175c0c3937713f237ec958845500e201ac01480191222018422e84631c4a04cc2184061922211542ea85d100e201ac0308df71d2a3a6c6fa84571be537de0358e1f1d3637e2030c06f00d63844488807100d6380471684551c3e3fec04385d700da) (ReplayFast.packedGroup 6 0x2f825b3d3e916ce2dce36f8bb096d71fdc4198f8117ce3f3c5d34b67a7d22dac3974879a5de2d9c43c4849983e21224cfd4c9183e53cc977888710663e045b9899f177930866178c2d17fe30646108e9f20a553e67c68f079eea0f4478354f787220d8a40dc06910352eee5dd839916e153d61ca8b6b87222daaa79cb71133e2eea3f4c3250fc21fa4858883906c613dc5f04c1f983e165c61354c998ce4ed44248c26a7cf1fc44554b67a992221c1c8883316ca3e045b3410f821a043c3624857841e4f9a384c6cd10ad1c1637583590e120d34382815d02c61c740e354f18b1615c2819d0c9072240caa77c3890bd61b4c32e84b70c220ffc244858b29db1a4439354eb92ea4342a57d4af27d121266058c1f182e21245fe54e98b1e496a9eec4e30ae54e5629c8b4e80530e242f5828d0cb200a49ee819f0b164e541bc82e50e7e07dc8e353dd8bd60a3432c865d096e4f7424453b5a76a4db2a73d0bd0f5d539604f82b6a9930e5443c40298da6532414685eb0cba196425b94e3071202542448029238a0de40cb867b01ad47161d291c4a01f163c80754e38712027c17d82b6a07b13342be903ca9c31bcc31d546d848651b2a6fc0c1017e0f2aa6ec57d0b0a2e32a6dc58f0706496aa6cc2d70795535ea608706a9ab0ee438354d3872a0f4aa67c419299d23ce2a4821311e553462d2923aa07b40f444b54cf882e30ea1ddc3bb0d0a1d0a90dc74b24361d02a66c5910a01532e3aa83f0a98b0c1ca629404a993162c9be54c78eaa40941f954c58a66140408e9004a343468430351ad8de61b142f991ac8a0b198c28252238d96198c91154c3899a51764438885108e3f5ca2e855ea7731b649dc54b38706067ca61923a8a0b1b2c121876310c6409c1948323023a1aaca598504a98716d494352238486488aa60c7490cfa4bf48de8698a97f1d243a154bd8e924c6a555c6431555490636e9240a1a7434c27a54bb8832105c61a4aa1951a15fc55054b9848628aaa5bc18b038d41362f2887c8a9f153c82654b58d3e21d2a59c40b0c1552c69cd94afa06a506aa56c4171f0145de0ad8161038d1c0e03891768aa7154c38154ab8a5614b425c85bca9531844a53c05f049d529637f8fd90e5d4e8606984c88e9f1b249d0454b8e9e152aa51c4dd0d894fae23e93eaa94341b440c503d908a157a424c4130a6a40f47c04835909220d47c0549f80b2072aa4ed1c10c214a1e1bd928706ed48c60bd9230a9370bb4175913aa933160c2c08b3a925f21bc454872c90af16042e48857106624baa4bc86f11521ccaa4ac5932475189644688690c49524e2f4948ea9230b8c137548f889a3f12a1dc3070665319ea1d8c66906f14d420984f1092a20b441b548d88263e0280fd01f0dfd03a60e381cb01d2028a643c14d21d9319e63385830af63192633cc670afe321aa45c69f25c548be61885831881488e91787eb06461a9c35092228e17133438554899536191c53d53198b6648ea649cc930a7631225abcbad0a6a2e1a59bc3070dba0cc2599d48918212cc65988b3716ae14d45a64b3196664c6429d8b3096672ccc29c8b46a91314ec5f94b9b973614e45c040238122008ca4253bf8b024efaa43d48106e92ece36c86dd0db62eca9cfc6c9273d52161bb837901265202a41c09101260de2a40c31b063a00daa3fc091011e072aa3ec3d11e1d3bf677e83d11e3d40163679004a45f2244917506f824a41bc100547b8da63a5aa3cc59123d151de10a83f0a89b04cca265349a6921cbaa3ac3070e5e4d744545473862a0ee41bb54058dba5012a20c70f288151c62f48614a8df090c305546da1a251ae7f288870d564d728d0c6a1234151a64488fd4a8cf090c51154658d92488a915c6c92455518e360837490b3216437f52f7862a4bdaa30c0e51ea1517e1ca945f0b8e17041ea934710ed517e1ca8fd527ea22142e18fd710ed5176828925183164942a2dc6cf24f951661ca8feea8af1b3c437545584862a623b5c76b0df9514e80f92ee9247198c43748679246219a50cc243143151462be85851679513e429881ea89b08440e6544b84de1902a24c7eb2879511e330841925c5511629a841709e1510e36d9404a88313349715241860e21f4920543f883249caa1ec6a1064550ee2be85850b0231c25d4c537175150e635e86c10c712576367895ca86f21ac40f54358b0a217aa19c1fb246943162f286db21892d5629b8b54a8630e2c81d542f8e1a1b64a02542d8bc608f430952e38d9a4b8aa01d4031fa94d7e9af86fea82b0e0c0cf9414a8571bdc0a6852aa8531bdc0a6892aa84f14e47ea54258de61134293542389b6149aa10c6e30d96190c86b540b8db6502aa0fc53728095076121941b860e0c8a9cbc58b07064e5a43dc87b0e313c3601a80211e19506616a941781f20c0aa0ac5730d6a1c9a93ed27d0e31504e1bf831507460dda786c40907fe3c32a08c3952295503e17482b2a5f714dc27950ef8c864bea279d0ef09e54eb693993aca81b138c0d0857289d313a4278540b8c861bf2a04c6611f35501e1dc86f10e8950163679222a00f401c3035403860e4d7aa00d015064a0c1c5b453ff8c8e2ac29e9d3d30dfd4ff604a8fd309fe14041ff812f006d4fee06983caa7f31a7c81b521f8ff21b6490f4b598d921b2c5ac53f780c226f24cbc061132d)) (q (ReplayFast.packedGroup 6 0xb1c8c350a181124282853c623214e3e4a9b2c7c10ef201d40028262924702249b242fb8d96248a17ac2fb05ea035a91bc57f0ec51a0e07b90c0842f085c37e43b38d0648da1d8c3b30762035a452c8a525dd54ee2cb8876a77b027c9de55398cb23f9c3205537812202542bb553582a60d42a99cbeb192554c60a6942b0d8649a233fc67f1f8954be1718698aa3f1aec35e811a80470e0c0488093018a031c8e380228bdb039c05144278bda109c3084c0faa3e300c2c28c0ea45f162c91754418afa5102a96c6f70a5954ae3d38774aa530e1c10c9200aa4f164c2f054f183ee0f22917d4f10aee47ec0f880d6a0a748bc2c0858518693cc637a863c973752048294b5797362d5a795cf2b1e623cd20cad0390329414e2c88fd320a600daa92c5ef0496184a7e8c5e924fe3f42938c3191fb530be9388c2eaa1307a40e14195aa1206541c486d30bd61c9c93f869124a5548e01b819b2909528e18a899e832b06548ea513f8dee528a43cc12b227d065643c858b2a12548c1ff8194aa47548ca844195832a494aa91c431049a48b241ac83527a14f5e1c893d7219106a62d2952103521782a90c5a524715146a288b450afe2ceaa8fc57d0afe3002867d0cf07a55476184950caa370a5c1e955198a9216942f055178cea1962a8ac2972349542681c9508aa2709e48d253cd8de64f32a88c09101260dea7dcc71f039920be2c08837092a1a944174f619f723eaa73bcf611eea0a6473b54ed812a53b2a87c1f706ed3c6e38f86989cc7398c7ac8e6f053a3c7a731ce63052e0a847354e639cc60a6478d550d87220d92798c72b1e61542e0e4816d039554262f5927f1d3d541e2c085ceaa0b02ec06383029f733ee43958fbaaa072fac97a53dd833a4f7297ac4db25e953fe8a78574a9130354a4454fd85a60b6432c54f98bd64e1433a92bb0cb14e8605f93a09d3f17ac30994ef1d3d41ee068907a9e1b3c34a54d0f70bd653baa44c0c3060521e6369838729d21d541c386d320621d541c386d310f21c9a117c6c1045e52a243cc879042a1d54a4494f890f321e4a7e94ff070e0bf415b875507e20b749728357079a02fc60f550183de3f6aa7fd22d29fe04c412780350bde10c430854ff8b1653f491683870eaa21e40e192151fb607bc1f892bb1e1948560189214a9fb00a4a7c54fb8db249144428fd720861cbaa7cc5eb0b1653d69168f0d29e743dca77c05f0c2153b61ff8036a99312ac2444bdd9ef62f2429c8bdc9ef714dc7bd4f0d8bd6196432e86791e1a1222a52c2fd0575522617e8c1ea7a71d541c3936e880f101c2444c218bd630825cdcb9b0a762e1a5b9d03710ee2dca9d9c6cf27653bc69a692b09dd33bc41e88ee8a75312e422953a386aa0d72931c6e124c549c65f7838d176949ae1c883d4a48740d486450ed8bd6494c32e822d1e2121e62f588790c2141560cc8572a0a7140409783830336046c0b181c69fa319d49294b8796fa2e0429b8b86983f307c34c49538db2254c9224fc78dea2fac36249e9a9ea27a27e0c39116c13ed601e80769ef714ec5e24f6d9ef63cac14b8f66982f305c1c88be0822b0d4408a86c49ea707dc2944f279eea3c9c14b8f6099271bdc9e6487990f2324a788c65d1e1319ec1494c939926016474fc5eb0cba43dc3094beb862e2faa57fc05922c12bbe5778b070a6a2bfa741c4db29e1324e91682ad0c1e3086a778658983f12c42644beb863200da5d3c4af0991232603088c896ef0b8c1384a018db252924fdc6d91ed90dae033836a93d32f041cc8b7691db06742bb48c5872240dc870836690f340e49404705833208140e341958cf253bc1458289012609e401485eb0e0a184c1568613047a184443c8195116a231481988be90f323b40cad1c1032a212626280d6832b06540958205038520ee4f48a110a6e28023f4c6f709be0c6436247058da60e24a7486790cea53bc1458289005217ac3f492830b22184420082712036132405f92431fb61c1418f93a88fd31b4c1c487e90b2253b2280c5911fa600dc09785008fd31b4c1c494e90cf219d4a77865305160a2433380290bd60a54308861308020ab4138805f08620ff411e82790fd220ec5998b671662212443c903317d62f8429a8bcc90f3522481985390a6e2f22424cb3116ce2ccc13c84c9017e490c2de927106ba2e9ca7a8f8e9077319c02f843107fa4aec11e901b081621e441d84c9017e03dc92185bd1fb6070c08e89fb109253e460f835c9093319c42449fb8db227ea424c849184d20ee55d948910763e04553483b907620e43f5888f1fa2290a5b5c1cd039608147ed48799ea63a0c7c28fc11f8e019c160808701be127c26480bf01ee490c7888fe903aa3ed23f4c05f08620ff495d823d0a66319c80d840b04f2132405f80f7248616f47ed926b03860c7c08e86c50dae21e45b589fb148229943f48a7693f71bfc4fd948896d7290c9e98aba90f30d7443c8f771f1e3c241e88c2096cf2dac5b38c92983f0534a15852909ba114a5fed33b0b7a07d48764be7829206024cfc6f720a921e643c899e869b05341a647e987220c243f44bb187224e8c1b34b5796ae2e825d3d3e1078e0e545cd853716c92cce5998bfd182e14d46134b33966614e429b8bf696d7318c64e8535195d2d9e29c853718b521e643c8b6711521fdc5b58ba11f9e) (q (ReplayFast.packedGroup 6 0x104c2c286610c924eb2ab4c4bd096a4812a87c1f12a1d559e37686870c75559626d840698e3163c2c58c709c0b018c03280691c09558e115921285df0bbc887546d8db2198ca36556189a61bdc0a6852caabf1b542c48726a6db165c9b6555d8086037404c86651c0d41be07e81d320dd27662c889d88bdb01342f6555b80ae4582927c4d3249d16367c5858d0a82017427f555987320c3c1b155178be2545aaabc05522c1555633a9204aaa7024c16f8682aaa31c8c39081c69f133e243108f3ca96b0b341325399894e4e6220fc04107f2123420f80db00ed41267e7838d20911cb62cb8fd7108a52d4396554f882a3e929a3d34720e13a8631086231d41550e0108082a997392c7208e4d094e087c1fb8457214d53165598a41048628a247bc8f701ad1f763da87dca90b09d4138834120ad51ae082818ea89f0e1c0e453f784720a4a886c4b52639408611c902085df443417753818ef2210429e537587f6127c21f5361807601da982c01d26090d961878364a66f1f7c8084f8d8c1e3e32982c033086544067248e391c7639048808e42a5f70afc17952e780a2184412a4cb184660b6c1374ca7994e325429b8cb0a50b03e4926c4710105490630f932b0f8a21b432551e7a43210fc8edc00f002a09628cdd44f0cdd172625485c8866b01940338334941f0cd45078065233546861718274a2c70dfc2b98577096a0ffc8e29484a28705340c35117a22e1a748d05117a8d61bf2840c0e326a601da826c6cf248140d602f914304ad3e3602f82569c37164c9a54a118be6113c31e47518d961d4434e869b200d283e198833503be42d2505d2e7206d281e25a8488940b1b0c35e852a909f167c0c787a7109d276e2f8863a93b33f4c27f49d3895619e432b49c1890e15c24ddc4df0a5926e631a847a935f0e1417e94ca9353017ca76497d8dc225f443b49a5a41e12b4293499d83d242024cbc063222d22ce049808f056a22ca4c8c03d01fe03840c7952b00ed26360f08e8e92ef129499641278f3641b4093497381e601ac0fb879c92df024c16d80d692d7127c1fd843c92c703fc0e8818e92ab119424691da84770a4c11d8656929717140eb8e0a8f2b00f43ca494987ce0f74393493f88f203cc2e98ba6927717ac32c493986ae4cda493c6770cb1247e2c491e6923707544b1490d81c2226c01e936090771de403b46e98be248ca2e3c6c306ed0fa62c092fa87af26bc1aa40cd8dd2235c06683d70a6e0fa441d86ef0b8d20ee81c899c8b8f235c06683d70a6e14cc35c86f70de64ac42c9883b12760e549cd88af101a246c48685c707a9246e48d8939124e247ca3c493ba0722552486c39529621754450823d0bfe184c46d483ba07220ea1ebc0cd0a660fa435e88d7019e032c036806b121a24ec1eb81fb0b8a1bbc0c08a11127e04742de86f7296625ac4c6939b0a1f40d480a43d787d2243435e80cf01961bbc508893f0b2616f437b94b312d626349cd934724d503361f483d7121a4d4406680cb127e143c37b86ef12d628441e5839506ba3e3249fc9b92561243637489a487af0fa448683d70b2601c40369389132d24361eb88d700c224fc2c9807100da25249c4890c927f162c36b893f0dfe221c3fb806107ae164c35d807100da15cc0c5894b12e64e244b74973871a25a24a5c59300c21bdc038806d2712252a4b7d24d12ed2526038806d0dde4e244e0493f87ae24fc48d4943861e4c1249fc5932a8524262c1886e87af0fa435e80cf019601c403686f70dde0f5c4a4899713524e249dc85bd073252cc4b943d78dee033406583e90dde0f2c36b86ff110a3f5c03086bd019e01c403683d71212252c4b79389072216f4a5989429213033c065807100da4e6c1c689c113224e24a5985bc87af1bfc448880d110a1fb4030806b277227044b7893f0a9a0c1c1998e23121203f41ea83d722c526ce23e8656935f0e2c9dc496986120d924b1c0e103fe42e403b494f831621fa49ac59120450fa637489af07d224ec37486f712d60c1c46b86ef14221c3406780cb27ee150c9588e1b13b616f408e8583250a10a4503866120090fa64d786ef0de61bdc35d88d7019e032c49a806107d2283c4b489bb0e1a150c95889d90b7a160c94285890852281433094c487d326bc37986ef126a0fa49ba490d8b2e26ca1f4c8d70dde1bdc06780cb0a864ac470d85bd023a4a142058429129e0c1c48689d307d2502a486c5890d621aec2c1940914161c34a628665270224324a7c94f2812258a49ac0cf019624e42a292b10b7a4a1448fc40b123610a448f9409126921662c0853710b126be06786ef019626bc95895510b7926be37489af137315349fb49af935e153448d49af8dee01844d7854d129526be36b85330dfe221c03086e927e61bbc37983072a9e5544aa9870f0a9a26bc0ca84cd209a26e2aa9c0610a9a26caaa8c3870d62162c91f554f80c215344dd554d8d821ae41a843d781c603841eb554b861e0e3419855498cee5512aa3c67724a555163aa82fd0d31550e038806d271148a61c09228aa8348cc1469462aa7f18d45bb4e25808638921ddc749077537f60fb8dfc9f7f0e047df404581be01128bac0dd22e954862c39520a7bb162c9ee52858b124a125acc6cf16b13e663678f98a1470b44851553d86364dda7cac6cb1f291e3e046878ea30f) (ReplayFast.packedGroup 6 0x36c401e80fd01c64e8a1f5c7210e4603d4a3f83ea81df13ac17a8ba10a6623dc368896d0daa2cc465c86b10d6a14ac29684b9273203ba9d1c0770ee61e64ac4813f1baa0cac1f0835ca73334b435885330d6a1b54368852b0a5a12e465c86b70e3603dcabe958507d61a648e182e31baa0d546c0832d16ad0fae35886b70da24b0c1f5912527451a065d0896d05ea13ac29986b30d621c6c36886d50d6a11540308b31197214b429584b901de05dc66b84651bbe03dcabe8ff90d021a64892863aa41b03f409f4225843e089419140ef8a660474391818501de4c2cad280831abe006c0298db709da4eeca2a4ba185ea05842758dc492db084c17a491b8dba25b4a0d42f589d61b4c36a8ba109da0bd426185ab885e377a17acba105ea1b4451d853714810bd65d084ed0a660474acf8181031213ac39086d30e461b4436a81212b560d7441583cf039a55442d582f5241a027c050891b0a424e64a33c3fd086d4e666ee8d51199e075c879491b80da14cc36986b10e461c6c35a85271236358c6a88ccf1bb243e4158825501c236441f88da30456117c15f91c31af64e646f0491b879e1b4c39186d5086e10bc01a845504aa246c1ef90ff0565483636982511ad10bd629981812aa207b408887230e42073441586d103120d7403686b10e361ad490683f105ea560c2939025255f1accacd42f58e421ac435b87230d6a0bd415583751fb616c42b884b30a4d483611e81ed0da20d7403685330d621c8c38d86b507be483429395830566519c95790c6ab071b4c9c085372b16560aa33c723277a4aa41595381a8ce2aa2906c1110d66148490690ff20f219722d5c11110561b441ae806d0e421c6c2f0938101da16ac2d291c52a0156ae08e85332b3e56a60a68180a7031c6c39186d106ba0fc40a5882b00da1c842f085ab2049246e6628d45123635828bbc6ab06452e86299811d2b3e06045d0814d0daa292a5d0c53309d60474acf818903024e04ad4806d02721acc35886b70e461b4436a86b506560d744158ba1169a052c29386dd0b261bf44428fd70fda45dcad58b4f20a20e649da8b1f0cce56baad5c71b0e460fc435895ad0e8545de36a86d1169a1b741c585d506662d3c18783a9163d2e86299811d2b3e06040c493812b5256ac35a86b10a66149c2c986d10daa052c0a38307065620ac1ae806d02721c843918ba1071625f464e920d22ed2e8635a86b10a66149c2c986d10daa0cac35986b70e461c6c1f895ad0e8632744be8ba12b5f0ddc83c8656ab5b0b6488955ab860e14cc08e959f03020cac368818906ba13ac09c86dd0dfa221c44287e30fda0ccc1c5941b135e5156a2a86d5143d515636986d528a956a69c084eb0daa56a454b8d570b8a37baad4c533023a567c2908180a70314cc08e959f03021c6c39085e10b7e1484acf84eb1aae335c6f2803d01c2117c9c08076ab4f11b4296559f89d6567c0b28dc4ab3f14cc35886b50a5a11c4acf55a58da6014412a822d04a21c8c9858ffd056d568e40b883cab431ac435a852cab3f0474390872326160732acec19f2825566e25a84bd0cad466e8cd8442ab3344c44b550d5a1aa502aab7c6632add565e10c85e0ab2b0a3494755938d621ad42da81550a5556461608262ab1f1e04703558d8ee601d2ac5c46b1bbd56260ef8e8e8b5f1c8438d820d0b5e1782ac3c7210e3608340fb85e0a6471b7410b45b98b724c8aac2ccb911ee1ac435a89a501ad560e36886d516621b4c57782431953325c9d58ca8991f14e464755818da61b4436a957f98aa4eac621557d8d6651be04980950cb9323e29d8c8ea6ab1b4c36a915e97c307c4aa84ba18da21b545d08c9d07322f8265cc6b10d6a07ac0f3852a996f1ac435a814b0a5607ac0c0482b8d6e1c8c41548f78d621ad49aa482baa220a7a275c533093613b4abd449b8a6655ec24d85390a6e047435886b509d614b403688f714fe084c41548f7823a1c84391947f0da655f4261884995562aa2415c7210e4651fc3698a810c8623dc54144eb8e421b4c391871b09d6084c2f081cd0a420604363c471261513ae53f8aa9089a2aaa24dc5332af613ac08e87210da61c8c36886c714822accac08ab70c8a179454284c32afe2ab425f849b012e07345498661105611ac2388cb9199e217c8ae886528dd20ae0fd86b10d8e1ad4296852702c2164c65b85cc89371b4447386d3156623ac52087230e3621245498661093620ac431860b047a090c51491270d320b7c15955818da214ccabd88e711d60474abe8a850a6a2ab410988f6aafb047439086b30d621c8c35a844d0a5a149c31c863d029655f2abfc6b10d6a052c102957f0a591a06340868291ef1c8439186d1039a4c2c0c48181029a052c1ae871b01da23dc228902501ae1a0434c48f78d661ac435a85270c7218f4257868111ed55f625e82e32afa03b442b81ccaaff11c40c0557d80da0474390872328fe035aabdc6d30d661ac436886d50d6a233c54c88d3153a19243218a7b1536113429686390a4e07d425e8681109155e62288528aaef1bd41aa55758be21962a07c38d1f9e0f4c13c940eaae71b541c49030aae30b8498b556f8486445a939d273274d0d0e362864120ae0d0a8cac01f23290d0e170834304dd55b633e86ed089a18e2ab5c687075d54cea9980368e8b1bbc2dd8744a75b))))) (q (q (q (ReplayFast.packedGroup 6 0xaa4155835d19e633dc0c081ab065600fc6828d23225a34ea4cec99d21113416154822119ba01cc1928181035600fc14a8d411a1e0a043e590b71a0935060ea82a905fa1b44083835d065634e601f81411a6b40243bc8d05813a01da67bc32b02b60cfc67c8cff1a0a33f407082c923c533ce19282fd0da2041c1ae8073023a56a2192c1070da20bf40b0816d06ba0cac66e82ab064a33fc67a81a719ee422495187a106c241a4682833b20ce33f24cec79b21320a02192c1070da20bf40b0817b06ba0cac66e82ab055203bc6c98d29044203f46f3813b0f3642641558d930d661adc17b8295034e404c6a082811ba2249c4ce410799ba041c0da82ab011e0aa435b82ff05ee0bf414a8d8b0442340c0d38205202634e407780ff1b7e058c1928db505021eac8e443259a4234e46c586b10d6e0f0c8e3832b06a21ca4844806f224a1e841d9849d10a6567c6e341079a9a03841548cdd0556362c110803f05d20a5403a87730eea42f43d287b7048e0914679811d035634e414081d121e60f4c40487e3202a0c94083818c99e701cc0c48d3519e636da69ac6d30daa11cc2174cf38c023712676c09d00f533a669a8d171a9203848964ce183a6050266ec09d0e460aa411e82b905fe0bdc17e82952b62561401f87210e461b440e4889f19c21a5407080770ee61e646768ce903aa339c1ae815b0656050466e4ced99e633c404986b30d621c6c0f783711132437c31c8ced229218744705585812605bcac255b1813a1c8c154823d05721c8414a95b1039a024c17f82f702f65612ad8c89f19cd338e02f84368553338c15495b499c756dc14a95b119c556ce02c86d30daa56caadbc2ab2b6b1acc34a8658ab670ffc21b55b1813a227a4aac04112a94e7696f86589aaf355c5414079859e01e24ebc6d30e460bfc8938787011e275a9aaca7b225f14dc53f4de7865602cc05381df23c6374419d8d7e9bc31b449ce4d8381de340a6bec0ef19f9358e2a680829aaf355c30f86211bcd355e6c1861d1af932de0bd816d093733540778cbc841b1b441ae8cca813b0bf404e820d0936115435986b10d6e1c8c34a8639196e377c6ec845d08c2376c667817d2616059c2d58350996f1154449c6d30daa10ba2d5d2df25ae0ae224dc6d106ba36446dc8db708c23fdc665420d813a115435986b10da20bdc17e8695041a0d746db93551ff2007c897420d85ee08342a588990936027422a82ff0b56333c9aa805d197232da2d5c2f7041a152c44c820d08d2073c195809d08aa0bfc0aa8d6311260502106c09d08aa1b4c36a85aa813b1acc17e8295013a01cc23284671bd2364434a832b2b6205a40ba817b041a34346ab920b1bc233c2ad8c09d2b57119c6e255a58952411204ec4550d661ac435b872305fa027466b8d910d2a5694985849b0c720ae46f292df08ae37a40be816706a1027636882fd08b202741ae8db90936332a04ec46308b2115435986b10d6e1c8c04e8cd11bc61a540be95a52616059c31c835125be0ae204ec32b0a960bdc34a88992b56052404e55ab8d66378615586589b231b441ae8dc49ac732e46944893a0121de43d088530f361edc22a829508d256c444982ab056256ac6c88d631bb600fc11086950a1a01d41238de11bba038432290a31aa207a46e555b18f361e0406d90ac91270bfc65c8cee813b073c24d820d0282027467884671975083665f84671a590276023849b08aa1b4c36a82ff052a1e6c3c0809d08264b4a04ec09d11260374661820d233156be30c866e997315248cc449b88aa1acc358872305fe0bdc14a95a52616020c02782b90036008402995af197233ac6838695113247ac0a5863b093634946588ddb065605e49058d5099730a5417b845505fe020c02787232616569415c801b004256bc23180830042006c027930b0d661ac434a889923d6052c31d8cb1065656c46778d0b197234a49058d52ab63020c027930b0e421c8c0bc81ccab5f4c2c35986b119e2343434a889923d6052c31d8d2d196203bc1958de9241605e46ab55ab80b24d52acfc2cb0ce1566e33a89daab0732c4a8b422f845e0942aa8c0ed174d5446360865122d14dce2de937301ad53fe3008c429f830e547e0545597462f8c1c68c18943328c450c8a72854f199415353bba9fa4e8e33d8698a733198457351bba4fe10ba2a5c5b30a9540be23586108a97024ca8b854a93db17f43b849d19faa40bc7e7402f805e1b04a3749cb93da27442bd89ca93db15fc2c189ec932b023c04991ba8a9726542a55347a68e4e6a8f4c42923d14dce06480c5012a0244a7f5325811e02440b681c8805f0dfca884023805e006c011512f84de18ea375c09501264c922a7c6eb0a9d40ae854896a9ceb4dcc73a454b8b66152a7bdce3f0c02392a475c093012223961bf83789147228c89793148a9741642a548cb8dda19f498f454b91ca23ac46f86450a96232a384c7090a663dec29a902b17991a062f58033051a0c7491991af202612dc0d084888b67024c04a91ae89d716cc8bf43eb85ca196217ac2f516990d6e35b87230126023ca8882b706b50bd620c8b4081df0bd427580ef1b890bd629988f681df03bc5d082f50a66047435886b50d0232e4296844907d54d76430935d0d56182288bc4490a5925b633091168d030bd40bb8681174213ac3688cd71a5a) (ReplayFast.packedGroup 6 0x12944b98e529a4333dc6f84d179c9e34563298e429a1f0cfc7234d058c3a392c7bd8459253a50dc3254d03a71638fa3e7c2cb0f9d33fe19d8e4687b7022c1ed4cfd9c864a6471d4cf381e633cc22a913c99ef05dc7234cf3859e129c3118cf310e219ba679c623094e42a43df843f002a3e4a676c17d1c8d20c607281d71061222e14b888a99d301ac0798ce7a38627d62a58e5492e7127c727809512e520c630f82c11062003498348318582019c4fa40798c3e20c403c4cdd9c7214847294831800200344184cd9a24638e2669d1b904c533267238cc582ca05a46f8845f1ca1330e172873f2a21330666081d103ae075471d8e531c9205940b485211be23944726845f198642a485b91929987146c2918cdb0fb6330cab88e409987148487f8e431c9a05946f881691ca2117c6618e5722de0f3c1ef82f31c89330e66192c7000e47f2661c4a70446429a660c1611c7932f60b28e469977188c1fb84a7088909161108297048a439c92f896899730e2404f81cc996f198c3308af89827308c29b8c12985f0f447804ba198260e445ef4add975e30ac1c68bec93d327a45ba8399177d27a61ca839116d1144e28985090d89147e28c851f20ad275e4f48c2e933b3f545d7475d961e2c2429b8b00820f041c31a82e30c9e10e420280c500de54fc13a801f08de14bcac995028e1316d41a746c781c207fa33fcadd15c214dc57245ab97d649a21a7c58b20a90aae3a48744848f0d84143420d81ca456a083d53f046e197204ec107013a08346618cb7020e332c106c20d013a091c0bb817d19f203bc6a94247813a353412381791b7d091e6c1820d813a05c40b58d4c813b041c17f82fd013a0cac1068247009e056404181730d621ad48a342a987ee4a72123c2fd0da20274195835d1a060a541238ce7020e08341548d2102ce2e846f042a9a2ea1e0c84d8e90848f0bf4368809d06560d746818107041a0bfc02680ef1ac6378204ec09d048e041c35986b105ee1a5415485150c7209d40b3833f19950aa604e82ff055211bc65c42a98d2a0274123806f020e1acc35886b70e461ad417b863925ae16ac96f827104ea023c10e82a9069e46f429842a982fa05d465f8cd11c0a33146648cbd0092022c07e889b0f361d741fb83fb199e56cc669409d848e07ec35986b1013a0aa434a82ab0306013c942863927390aae34a806f0d661ac417b86c70cfe0aac25f847113ae18e40a482748cff1a5403786b305ee0bf46f08de90292152c4eb8899097e3f1494d45ff9b0636fa2d7c44b0cfd0aae36886d5029a2d5a154c1fb1976061a04ec24703f6041c39086d30e461b4417e835d067e0cec1548cbf030233349929563198a0aac2d5870701390aae14a82ab199206ac110899d198102760838cd7013a1a5466281fb0302047466a86b30d621c8c17b82fd0b5618e444c86b10d6e1c8c38d86d10daa1ad42d7852b2af61134599958116ce164ca8785ff07221c245e442a985fa1b441ae82470d661ac439182f702e20aa468586951fee02746868d070a9633642d5863904d611c444c92e70b5e33ec300958099b30bf4368835d067e1ac435a804d250a14b2154c1710da20bf4123835d06760cfc14a80ef1a520aa46e8889b05560ac43cd8d931aca426411082c905050a063699140848f041c1238cc7050235fc6ba81711af90a060be8d74848f091c1408cbb85fa041c0a6820c8503091c0ac81651a06091c0b3816505011b1e03687210e36178426081f513ad0a060778dbe848f0a5412386c7050232ec0be8d21241605cc0be8d02997705f4673428185025682363c281020e32fc66881d302821e8c4108695013a4b1c66c4281848e041c39086b10d6e1c8c36882fd052a0a041ae83550d8e32fc65d920b197a4c940ba80710d6a46f4a1546c78d621acc17f8695095a11c431d8083064b008422942a999de34a49058d0a8503041c35886b705fe0bf414a8351041a339c690920b1a06013c9264247820e1ac435b82fd048e0a041a886c704190a0635b82ab011e041c35886d105ee0bf41ae8355113207bc3638cbf199242cc66042478d2a027415882ab020e0bf4123930b08f25682123c2470d621acc31e86d1198a32fc6648cd919a2335c10f81d30116129c3118d57248229d455b8259098607f45554247858e0b3c6cb41078502038408382fd0da20d74123833d06760cac66e82ab055202748f887730f32421419291e30166419c0a08d16864b345444d908919fa06ac6994281820e0bf4368835d048e0cec192832b19ba0aac154803f1a92351c83390850ee633b2123c32505fa1b44083835d06560aa401f8ce902d205d41238d4f19f234440ef80fd027640243bc8cec848f33cc08386d105fa33a40b48cf71a460b240ea80e10552088404586b70d620d741aa806f19ba00fc14a809d1a5a47c43b98775132e42f43db849d0502091c4eb8d0f0c0207c46928d2b2b6612846934cf781c20aa417e86d1020e0d7419581d31a7133ce17e86d1020e0d74674816902ea0c941958cdd05560aa401f8d1719fe352444d80e11a6933a619282fd0da2041c1ae832b19ba0aac154803f00e633cc67b8181035633a466e80730da20bf4083832505520aac1ae8cf319ee06040d5832b052a088469780e11a0934be6a78d11133a34ba682ccdd00e61b4417e8107064a)) (q (ReplayFast.packedGroup 6 0x7dc7a9ccd91c91099605b80071c82188425282651ca607d40fb8e391a430cb47244d0f8ca6393a123c799217a02ac0038e41039e343c72482471ca607d49bf8e389a1f07a40f981ef1c7a38e4952813c848f02ac05b80071c82073c2508e4f19b207b471d86531c86088c123476181ca038c6908e3c8683073c0f981ef214638e211bc2c505e5053e03d846708c2392c7fc8e4c8293079c0f290451c71001e00381491be2343c7a941498292001c0f38e3d01c2018c0fa8e5303e639240e780d100ea1dec85b87df029e09bc658822b1c8638fc8a98d571c8a12a434a8e56829f343c0034149800e034406580c519b600fc0208e3f1c9608ac138826f0dea0d1c0a78d38800f38e40038e570682052411b8760942f33fc72441499c72073c6f8876101c20524728814106fb40243bc807d046b11a472a4007800e08d41a0cced068108d611a8e3903f605240c04235845608cc72182351c7a07940f48e3b06fa39241b086951c8638fc72282b5052e285a3b0ce3d01a6034406580c510ad05266f880e120ae395c003822b1c7e00fc03a87730f321d840e78148a1474a9485a50579be203840e7843b046e428c0008003007e050c71f82c505961d8472290571c85428e11b80e1039e428c03a800b25b1428e03181cf01c208dc89690931c760b440f78e48868338e47a9832b19ee38f40e78183067639241a08d2b000e395c86f82d11c8a03941e882f323a21f6a1a0ccf7030638e47a9832b1c7a33843cd87a70a523d4c1a0833b03e24a94851823325be001c98f50a383e238ec72491c91c853d4e67b8f5303e2070a7a9c0d104de02fc00f8d2b02964e240414149a16a07bc9524007aa7e39347a980d104de052471c8e55065609c430c81cf02821e8c80488210ef233b46f8846100f6001c2204f5381a209c472a953f1c9a09bc1958619039e394422e81491c7205043d1900910421de422091ff000e392c03d8ff71be121460f98f52889725dc2d08851103910ee25384a91c9a143472942378cce0cac05f80d104de32c413a822b1c8638fc04582cb046e112c21d8df0846f0cac068826f046e09d433387611a563f12504c00f1c86111430c92de8ec3395450487611cae37c40708e49039e034403190a30656418471f803f234209bc65880750c6a08747218773216e39341648d57217a129472981f1048e38ea851cdf101c2073c8518e059c7e00fc7028074a1471d8472b8df101c239248c98e4d08c245ac03e8e530ee607c484fc799208b422471d4a098ec2395c6f880e11c92073c0688e4505860f44177832b2306427a177cdf11c920f4416180e1271638fc01f82ef052e390c7ef8fcd1c9a18643298a091c9d1d866f880e11c92073c06891790ec238ec0f88e530e564114722839f20220cac3ed938b216e443c71f50459be203843b08e3b03e245e472984a921460cac8308e3f208a4536658808b1c85428e7248e530e5612a433380e1039e427c42990a30c321d1c96b88ef208a38fa1cfc0e107a245341cf519381a218d4967516b81c2073c23084a510360b441618e570f171a547224761a2f2073c6f880890f16393430e84a70ec11e2e0fd8139031607e466d851f020a45e40688df10f16128c727916b080a073c06880cb0a9637c466d938b06564b6c725805f1ff253b45f5863119251e2e0828089039e03443c5517981a237c405482cb05a20b147218e491c8a08cc0f981ef1c7238ec82b916b9c7e00fc8969141865609ba82bd061076e4aea697c063059e187c12c885d000a563230ac0710a96035c95482bd05c20b5c7218e411c8a088c82b82630f8a20148d8444b83d207dc71e95a51ca510ee119822b046a0b842fa802d003e336c67b808308763934289844b08da39548f086151ef6060c69791df1a5110ee2fa843b1f8944ae25f9124a2470afc882c0f91c8943fe16182d11c8a395c07c84b12249439e6588e42a1bf38e416a827121be03c4041845519ee38f472a832b1fee4a1434a8e4b1c9a395c1fb8ce120164a7286fc2d500de391c19d83391caa014c725817d1ca2118c724805128e23dec078854b06ae01fc1818bf90d2a535c72b8c5f0e560e447298bcb22924cba682ce4b07ee3412859c4712a863fca853c45508ce114c1fe8e4aa0af152c310861f1c9a45e472b426783be019419690552156050c3df801104cd4156005800d22090d4e15e82d505ae39047248223065a0d4c133501383a6075471c83491c9138a671480f31be138a631a8e4d1caa036401f846100ee1dec07c87df1c8a0afc14b82f09c0b41cc8814de7857e0a5c177916b21cd378623480e31b2f1dcc03e4d83a3ae391a3dec2cf01e6360c6cb8e4d095a09146f0861f1ca9091603587bd0f8242643db9009028242d41968003020a4a947248091227a07bc9548e3f01ae390c16b82451c893786995913d1c7d371e0098015216a1e7c1314d979b0603cc1678623094e207c9648cbb088a393c72583f50956014c714481f903a207c8049069216a362e00882629b07115423884751c9a392c1fb84a71976429c40e801122e135f603580f101ad358e0ea82c310b9355e04582c9215535260b08e469a830b041638e452256390a69cd137254134d66768e509a67188472a4d2f846608ac15a801f250934ae079801f249934a67218e3f1c8a0ad414b8a2492e7) (ReplayFast.packedGroup 6 0x4364658826f1c8a390c17087611c92077c00292d1071a1f7c97d4cbd86fa11340a38033003a050404180c3201a137c676852a907732f441d8e48997b0df409f832b028e38e419695831c8120ee41d8df1093a0df4012800701e6248e9549516907720ec05580b506fa18640a38e39142e03ec03e90b520124d9472086351cae395421d8d34907702d40a38e3901f644721cec1471c720094015800707390df60a38e3901f600cc256845308e237c41be80b5015642d48398cbc86fb00cc256845308e237c42358e4b0082051c22a8e3901f60df472981e1216a40243bc807a86fb12b409f81471c720094015800706fa39141ced1bd01f23924892832d1c810df601984ad08a611c46f88e55028e38e4012802b000e1d841be81d303be38f472480f72386185472b437d806612b42298455028e38e450b80fb216a41dc8048001107504fe256801d073a04fc9f78df0827f3e4c7228033073a137c22981471c7203ec09f850d1ca6078409d90090ec218640a38e39142e336c9b28e411a0a18d408b8e571c7612a4491413f9f2639143b08e5106fa04fa7c9c033073a114c012800701f21e1ca8b439d88aa04fc804877908e237c41ce8e450ec201f265ec46b1caa4424725413f828e38e407d813e873b051c71c80fb073a0b6416a82d705a6395c7208e491c86395430f930d10031e7c987439d8056001c44c40058116051c71c8a1701f600c400381df000a39141ce8e4105aa20040a18cbd1cae18d4138480185aa1f060189140873b051c71c832d0446077c50b80fb21c500160a38e3903be022c0328a1701f63e4c71d87c11c9e0014720832d2186200485583a1073a12843948e3d1ca606747fa40059f2638ec08c8117028e38e40ef80650062336c682800501aa127425c84bb04ee4b447298e570656200c88a400599b63e4c71d8117023234143e08e4f011600cc01884532146115425180051cae0cac95647c19f2638ec08c8117006600c466d84b30f823904682845308aa4174002c1471c72285c07d930d0f361e84804909910061de41ce8e3d19ee37c4143800500ed1f060a38e3901f60cb483387c120124c327c9c147071609e40c591010116285c0a38e3903be019413c818b202e44ec80492d110a600c47c98e572b5e428e0a38e3903be285c07d80310286417619582729f270b8c31a8f92a02f051c0189017255a415e18c93c4a02f395c2548e530cb21b0480b5045a40e39527c9d19704ed3d4e3d487bf04463a8619682609a834cf47c94d3588d23942697c0250056001c06c90c09a0b18c431b86c4992703cc6f8846100f9285e6828d2f142e0c6466d82d10592395c7218651192534be68282bd006209ba690d3151c9d345e8748e389a0b00947208ce9859e395c00384b11a8133863a086b90cad330605981e319820cf47244cbd894e128c7268e4f012a22621cfc7291c7a074c19580bb1c8a001c723833b1c9243fc1cf486d8976001c16c89f51af91ef616c90c08683038403b426585960a0a12ccd3501e612bc0a08e4d19ee38f403580071caa152c22e80d704b23914072826519d20b8c16f8e491c82390c1e886210dce1efc3ed92fa84cb39540798e4d1cae3fdc89e8d0484b301ac25780f3000e39542a580d71c9a449416c8e411d424dac5414141828203ccaa1414189724ea40a082591c81091e00382bd058a091a12cce550a9601ac00380f31fee44f44b7912528e23dec69442479afa39120a7c32d23da52d20a0ccf71c7a12e42908e3903a64ea430c806b000e03cc0a78e5719d23954724854b065a035c0a082df0f42390c122d069261d053e67b8e3d1c72074c3de40cb8116023468b4007819637c467b8e3d048a39440a787a3048e38e40038e4119c20d046904247819632f46f84245819633b46f8414f9042091c72a80cb1be2001c72080bf1fee020c0a780210489053e0658df1029e391441082471ffa21b472a8e4b1ef6118c32542479caa032c6f880071c82115423884751c9a392c31091fe829f39540658df119ee38f40038e41039e0b04072814f08aa11c423a8e4d1c9618841fb91e7231a0992122c6190c423fcc726414f800e39041608e55019637c40e780d3017e3fdc041913d1c963dec0108e3f043e185c540845908c6393472881671fe638e430c824504c50526804813c819739540038e410196038471e81e703ca07a471c8e3b1c920cb40a4905d0f42402400290690ef2053c30c94b48197091c0038e41039e032c726862108c2479c1668e49068241cc03e40cb9ea6393c04680071c82415c7298247039e032c0628cdb1a5e395c8228e512146442488780751c9638fc01c800507fa3fe437985090c3218b43628259266652041638e452576390a851c0071c82019c0e7877321be0dba822c0071c82415c729846900fa1dcc85b8799068a0d047244f53800e390412381cf208a11542358e4b0082428c72b8f5321bf0b043c54f53800e390403381cf2126022471d81ed03de3d4a851c2cf00f1411620280071c82034c21c900d0c324114725804108ce01dc3b990850dce390c2f886530c75411621c93a11f1617c48dd42478156411472b90571ca612942508e4d1c9e091c22a86750871091e8228e570156091c6cb5057800e39040e781f503ee38e49bf8e48a08b02ac05b80071c82073c2548e5303ea))) (q (q (ReplayFast.packedGroup 6 0x64e003873f004a4a9471d811906be33fc1e6413f800e4872065c025000e22547008e470656392439f916f079a0f8c1af80cb254a38ec90e8119816a4cec2aa8faf0279032e0038cdb243a4cec2b392fe814b54a483c402585c60b947208e011c91001601980051c9a04fc71d8025093a129424f8e531c9e15b42444025827e38ec0a38e39142e03ec012802b000e029472982450232395c06584bd01ae03dc8a48e3d1d36391208cc0051c9a0d2c7208623014a394c1228119028e38e450b80250056064c0e9920f1c7909161a58e41000a39340a38e39142e1a3c122879d1cae188c1338e4905ba390c37387c510424b2465d8e4f1fe2392a122c0d5069639040528e53000a39340a38e3901f6029c3b08e45073a0b64169813b1cae390c3d0862304891e761a58e41028e38e450b80fb05ca0b7c7248e4303be0cb4899468f869639040528e53027e38ec0a38e39142e03ec2b68e4f011a1a3c3ce8e5705ca39240ef911e8f3b04fc71d80a51ca615b47278555069639040028e4d0c4644a2347c0d5014a394c0a38e3901f6029c3b08e45073a04ec3cd88250d1d0d2e1a582db1c86022c50b82d51c8a1d840a38e3905c239240ef87c08d1f04fc71d80051c9a15542b68fdd1c9d0d2e0528e530232051c71c80250056001c90784af1c7a035c0e980f31be20294729813f1c76001472681471c72285c07d90771036023422d8e4f1c9615b47f84119804a00ac00380d90f39029601880a51c821a3c1709141014a390434782e1028e38e40f080051c9a04fc71d8119022e285c07d803119b6387c3d188211002050c045808d001e390c72784450c3209dc32a834b0d892006018883a8d1f029472080310d1e20043b08e4505aa20ee65e861904e120067248801000a393407d81471c721a3c70f87a31042426c0528e4103c204fc71d811700ca285c01881431aae003c721844505b6186493482769003001472680fb028e38e43478e1f0f46208484d80a51c8207840328a171002050c6ab8a08900304fc71d811919b61d8472282d5290a186465e468f814a39041958147000a164c09f8e3b023200c46fd8272814b1a3c72280051c9a228c72b86231002051c71c81e1027e38ec50b80071076022c05290551c86099c1958e491c8e0f7c1b883c290771a3c72280051c9a228c72b86231002051c71c8007114e20ec65e832b065a360c7244801828e38e407d82d305ae390c724832d1002387a453c13f033638ea451c0cb0d1e391416c8d2f1077051c71c81e1142e1f0607d90768d1f051c71c81e1142e03ec3b0868f1cae032c83b468f8ec2051c71c81e1000a393450b83538c46064e90c91db088904fe09f83531cae0094015800705b2064c07c80d683270d4c2588e56827f0d4c72b84b11c8a1d840a38e3903b2285c044806510761e4442a813f1c821a3c1968e490656064c1a98e570316547c019801d004a00ac0038cdb1146394c45387c1028e38e40ec80330e52168c2aa855b0912393a453c1471c72336c003818b2a3e0d4c72b8e4503261a3c195813f1c820cb472488a31ca61d840ec8a170112019441d879110aa1e243d380fb114e1ca42d1855b1a1d229e00383cd0ca60d7c69048a380560094019801d00621cfc66193cf079920ee0a38e39027e3904347832d1c920cac722819306a6395c0c580051c9a00cc00e80250056001c252849f1ca6393c39f86530f830f34a4091688d1f39140c9813f1c82001472681471c72009401580070d1e39243e0849d12e6035c07b8df1112a38f23e0ce450ec21f02347c1930ec204fc72081471c72229c0a38e39004a00ac003849d01ae03cc07b8df11c0238f20c9c76106a6395c09f8e41028e062ca8f8e3903b200147268a1701f6001c17282df1c92390c19683611ea61f040c984a50aaa394c34790bf09be42ea1a9c13f1c82051c71c81d9000a393450b8623094e228c1a98e450ec220ec1968f931c910d4e45180051c9a04fc7208623028e38e416983531c85228e0028e4d027e390431181471c7203ec012802b000e34d46a080d90ec232f406b8e45065a12bc2558e491c8e394c72783df230a228a6a0c0051c9a129c09f8e410c46051c71c81d90112019450b90cd0f2241a44108d409077001441d8e4c9a6b001472684a7027e390431181471c7207640448a1701f60cac0a18cbd800a39340a38e3901f60094015800701b2035c25784ab1ca643a4727413f806204fc65e87611f62391265ec18b027e32f4018905d0f8132f60028e4d028e00c42538e5705c6415c13b413f806204fc649c2e119fe09ba09fc13f1ca920ee25387c1828e38e404481d901f6285c0a1437d87f6111209fc18b000a39340a38e39004a00ac003813f05c634bc1be849d01ae03dc64980f901e638f43b98e450f32422419582ee86fb051c002818b027e0b8c6978e3903b202240328a17227640243e09088827f547ca1c86390d7e046a002ccbd1be20df430c813f0656051c71c8a17000a39041968e491c8e20ec05381e103a607647298e3d1c760f8494c8e430446098c842877300fa143469a8e5490770014720802b028e38e409f832d1c92285c1be861910763e4c00390171132391280bc1471c7232f46f8837d0c32285c07d876122e24d927c9c2d705ba3914721876107b5001641d813f0656051c71c80650062) (ReplayFast.packedGroup 6 0x45541cf8e490f66391c0b081191c790ad616d80b505690b6e0a08df1029e1d840c98e41058234cc1b78e54856b053c0c98e4105821d8415a8e57094e0d4a15ac14f0326390416081411be21d8472a862108c2425472786531c861b9c8428d9683270ad40a78193057a0b8c72b82db1c860b84724845501aa1d840a08df105de365c0458761028237c40318007217a203c411885d1ac619c40f181db1c7a1ca41cd8e531c76175c2de828720f2155400a84811c9d0bbe1718e5705b6390c1708e49028237c425384a3095239347278e5308d6395472592070ee6472c9888e3a83270ad416d8e43029e1d840c9915b1c7d064e15a82e31cae39540a08df105b601bc002822b032626a472584672a2e10e4541861d1c99064e115814f028237c415a82db05c60af406a80c700de00147278193240e392c02f80370806197a15ac06f000e427472782ef056a3932177c06f000e12b417742b580de001c15a8e53095e0bbe4fa80d6856b01bc72a849f029e1d840a08df1000e152c06b84b11cae18741629095056a391a0a7ce45029e395215accc103c238e212cd59900ed053e0a08df10a96053c30c82591c82159c96b834b1c7e00fc2568e4d0c3a118472b8077096e1dcc1778e4e84b3053c2a580070c3e188472b8e4d05b21c0a0a7c14f11c2053c038806f0d2a4daa0a7c2b51cae152c0a08df1000e0cdc12c8e4126d61a0c3c380d71c86053c16b808b0dce39243df90850ee601f40a08df108d23944286843b068a394a12cc337056a395c2a581411be2001c89284511c9a118425584af1c9e394c1fd824510421df412c90611c7e00fc03d4259828237c41fd824510421df4230854b0dea096403d43378a96001c3478e410ace0b5496b8e3f069610fc0a08df108c200fc24e83368d1f0ad472b854b028237c400382cf0d061e1c06b8e43029e1b9c84287730d1e3934253836e8d1f05046f890a7028201f46f84683859e152c0a08df1000e035424e834b06de10fe44c8e4c86df11843ad434b828237c41b7834a856b152c00380a484b305046f8800519b6000c020803f1c9638fc830822b1a720cac1a38d16828303cc72a843f0282395c2a5806b000e09640528e4484b339040a08e571caa152c03580072182395415a8e4d0c42050472b8cf71c7a0b7c1728e431c920964373443f8282395c72a854b00d6001c17180f321810ad607981411cae21b472284bb1caa152c67b8e3d00d6001c06b82bd05c60b7c1728e411c86392411182470c32098c12cc7bf0fb640420a0ce550282186430e8e4d048f03cc859414182823fdc6768e51048e0964a658e3e84b30504726824719e63902123c25911c6091c0a08e4d094e39547fb8e4b08b20fdc21f882101e601a42a58cf71c7a001c96f8e4305960ad480987910ec244ac72242b5a5be390c9c393631c8a0ad471f8297144d09660a08e550cce152c035800526d60964028822b006e17cc7e242598cce05049b582471fee03cc035800728e2096425f896e8ce70b1485542599caa3fdc7bd824701e6152c003912b1a51091e0a08ced04b2391c0b28528828312b472a854b000e1a0c72081411c8a03c489241418d06390469582470282394a123ce550a96091c67b8e3d0ce6324c724467389521cac808867310461f5a341ce550a96091c67b8e3d0282394c0eb868f1c921e2c72287610d0640423c5c1411ca61a3c724872b095239542a5824700d6001c07887871c861b9c3e288050ce51a3e2548e550a9633dc71e80071062391416b8d7c828311c40a0468380ce39542a5806b000a1f6c3eb87bf242e098c9958e4f043a38fc2028051006d188e0eb8e3c8acf001c28fc0f922490f8e06092cf1c7e1dec3ef8773217a0f8c72485671c720cfc28f45678ee642f41f18e4901824b3c71f877b0fbe1e640ef8e030a3f3f3472180f722a638f21f1c0c1259e38fc06c8007067609dc7e6821d1bce390a1cfc761073b42dc03e43979c72077c66c436f81c2352471e434b9c72152c3b08e45000e01cc0a788991c9a118405580a701520d2c729911300de39043108dc7103e10fa1a5ce390a961d84722800700e6053c44c8e4d08c202ac1b7834b088601bc3108e4086df118440e882120121df4719800300f5053e6f880e11c7a352471c87611c8a0b5472082d71c920b6472b861f014e053a1a5c00701b2152c3b08e450f7a395c44c80d71c9a12ac12283fb1c9d0bbe40b896a848b118494e4193800e01bc4b78e430ef61f7c3b9882300c6152c06b912505c60b847228e571c921d842519217046e0e5cacf413f83ae0dba08cc5c507a2080a065c0071caa152c03884a91cae029472284a11c9e02ac2358e4b0082115403b87790f6a1dcc05a846f1ca21a0c71e85c50ca6080c72183cf07a2461c72440a581f21ef2012ce3d1be20294012878a814b27d400395ad0195009601280ab016a001c03780711c82393444a8e01093e01841958e491c9e01f48b7873f0ef20f3c05283cd0f6a4a9471d835f040616fc08c40cb9c7a37c47228025093a001c06b80cb1c8204fc7248245073e48741958e3d07a237c401280b5093a001c66d85bd032638ec88187a110064564721865125ea0ce472342459be200941778e548327336c122413f9c7a37c40658e41004a336c39f813f0326091683c8e4f093e393431a851f04e1)) (q (ReplayFast.packedGroup 6 0x129c3b3436f851a0e0415c432790c21f8c193860686d71b3c7f74353aaaa545c2979334869719d437443378cf64302177c4191f490b6e3518fe4856b0e240e342af8be6113c31c426f812a12d495e4015802a39c473282971cd9099e18a9270846f0bf41f642359c6238d43958e2283bf151493041938cce24ea0a7c0e51fd10526aac887f05061eac0c741438d721af4146813d27d60dea0a0c87f0732062c92a93b8827b0a3432e413b8706046636a903081eb1c3c366903c8197033477840bd85ca4b0203cc0e50ce500961c383f0802b00547ad829d1e41005615082991e39003e38e8fb8800f07bca84400584564b5c12894a725d5000e02c94ec8003000c19580251c82000403c912321cd000e0128e41001e38e40a08df10196000403c80d9000a001c00a8e45057e0b0c0018e431c92393472a823308c201f401f909f0ee500fe1b892971fb6162c65c4025800201e405e8ce8800700041618e49057e390c1628e570582390467f8fde800301e407b8001028201e40128e4f1c7a03d4726800f1c7237c401f8e4100061dcc3cc9085098a10e430c8d8b027900960078e390282128c2508024800738f401f8e41001e38e40a08df100f2000407a8e4d01b201d40a780031c963fe430c814926c900fe08c80790182340c0a08df1002a391408c807901b20304003910f0ee61dec85e87df0276390c8a9803f1c9104ee3bd87df0ee6208c00a8e450232000407a8e4d00f203647e68fdf0c32395c11b9011079e3924a6f87290cd9046600080b5001e38e403c80d9028237c4195811920ea390208cc32b016a003c71c807901b205046f88e0500f2030407a8e4d0456003c0a082710c6a395c21d80f7030103d60078e3900f2050425384a501ee009672b80251ca5032e07b80788003099c000403f8442379a000c0cb01ea3904000800f1c7201e406c81411be2018c8498003007e050c71f832b046900060078e3900f2036406081411be200140038cdb0116023404480ad0002002c7218e4f1c7601d411983710ee64a5c7ed87990ad204ec65c8949234503d603c80d901ea391408c83cf0eee01e406c81411be201d4133800103250466065800f1c7201e408c81df0325099e03c800f1c72077e0e980f71c79064e07a8e45001e38e40a0836b1be104660078e3900f203640a08df1011602240568e431c763b5c83a40f58196003c71c807901b205046f880f51c7a074c83a8e4706560f7c08c808b011233f208cc00f1c7201e407a8e3d03a603640a08df100c60aba065c07901b205046f88063001e38e472481df023242ac3df909b019639041968ea100224c32065c0cb028237c40c9803f1c7e08d61158079040703041374193801e38e472481df028237c4031807901b20464849414f828237c4020807901b2050403a8df08233032c0078e391c920464720832d117904668a680cb801e38e472481df00f2036405e81411be2001419580cb1c820464045808d0016390c7278233029e392c4d48e3f027641cc887414f80f2441408c800b001e38e40ef832b001e38e49b881411be21dcc8224119801e38e40ef807901b205046f8806310ba1ebc0078e3903be01e40a08df101ee03e471e8e4507a21b1a065c00f1c7239240ef807901b205049bf8df0802b03e403c400f80f203e40a08df11c8a003c72685151ca200546f08e54802b003c72685151ca205046f88235028237c4722839f0f6621340078e4d0a42394c28a8e511c8a046472082c1028237c403c80d90182018c07b8e3d03ae171409f82031c9e391c1e783d11c920cf4a6f87290b4212a40658e570d0e10e2007ce4502323904160814f0ee6205c842800f1a66098c00a8440801f053c3b98e450232390416081411be2117c7288d330a22003c729414f828237c403c80d9199201f208cc0790182336c0a681191c9a147429293168233053403c80d9018205046f881190ee6443c6814119829a391403c80d9018205046f888171c8e33149c5896b1c7e393c88783e30c32110c2538e571c523452007c4a5102e01e406c81411be2018c222800f01ee188c42e407982320ad47268071029e064c72082c1028237c43b08063000e12b403c8e550a96035c16f8e430116099c85583db216e18649038ff91c95099e03c82b51c9a01c425680071caa152c06b82e504cd01e672a80791c9e023472b82b51c9a12b408c814f0326390416081411be21d8403180070c3e185472482670f1e485c84b83950fae08da133ce4903be078c66e40799cae046415a8e4d029e064c72082c1028237c43b082db1c92099c21c84551caa0e5c03c852103c6394a133c61903260ad4726814f1cae0b6c72481191c820b040a08df10ec2099c71c85150a42394472981e31caa11a403c42db856a39342568119000e185472a4119856a3934038814f0326390416081411be21d84003849d02320e5c72492a91c860b6c1778e571ff2392c02080750ee63954842861f0dcd0bbe00382b51c9a01c424e814f032639041608761028237c408c83971246392216dc2db1ca6053c0c98e4105821d840a08df102320e5c72482b51c9a01c467342db829e064c72082c10ec205046f88119072e392415a8e4d00e2001c25484a11cae393c172909c823302d415a8e4d028237c40a787610a2a14847288e530952395c72a89f508d2) (q (ReplayFast.packedGroup 6 0x136c1a94aef9de22bba7ecc4b32ac93ee67dc8fd919620ce46824fd98c6218d432c4fb9a61605dc0b88e118e46384276ad3850869080e035805104560a0476a8083040602ec06092cf1f7218c47ec83fd2a653ee60288ed501060304967867500a23b5404180c1259e08ac7dc820284cf042c2b68266a07b15ac25a840684cf099c9bb8fdaa0630e041ba50238dee14b49c186c31dbb44fca994ed59fee08ac8118fd904560144035936304e2051412a80c7247a4b9a768cedd1da2128476a4edd894a127c76e502388f23fdc115847127064b9a281c12d0a052f061b08bc0a02f13b402584209d8f3b1c1e88ebaa0271b147eec4e31fb910ee21d84dd27b13f96109858f05693f7627080369fb3014412a85e925cd16f629484db0b793ee6115929504a93b8e0a68ee29f5f04f425b92329f2b015c12a4f938e1a1c445f74f8d92c654ac7294f7b8bf20a2c32c4f5b87020a3415b411b89c6046a7a9c093272131f661c8c6b082e31f2790c0e326a6481a78ecfd51fb24fa2778c5390a6e2baa76bc70d28b5080e10180829d4352e45214e8b80a610da738c4db0a5539b60008e8b05323a32732c5730d7e196232fc0c9090a15d42bb91c30d7e197a72bc6bf0cad39560e181cd0b165402729c03d01c201d2728c08b057e42aa727ca4f14aa14dc5254e4d8e924d0a714ce292a4a4702725c28d127518ee35e86c10c752c2e7258c7f0cca2c2a725c6630cc22bda724c6631c8f198450e4e458c8a1794aa74e438dbe165c81b47bd8f7a0f523fac47d2aa913fe1c687f51bcd13f636e84fc83bf134c0ef85451a1e04b41fe84fe9c833f045e7455d8c9219842ae4d2b872238d23b6c6490eda34aa71fc59715b938f61ae81829b2f0e3418786dd0fde2024198833307aa0f4c74880e51b2d38ee3cc8e909c7312dc2444dfb8e4a1c7c40488a907aa37ec9b44e3587aa43748684e299c521842718c6c1278d38a691e824d0c2d388ea92949c9c0b1be41ae4e038a5e101c29645ab818e2fac37b90870b55380606d91a69bf707eca934df1a6d24384a8e4de7871a0d925eacbd10a6e2f526f0d21f2a39371e5d08c98907f20fc922478b871a0c3c3c5939a9b2f0b048524d8b859a0b2479b4d83819a4d3a6a4c6bd0a59143e28793689a831b7c9eb4add87224ee24f4c9e915b934e6066934c89d719dc275479f86ca0d8c8be879f0dcd34d61cc8876825b04b409a8036997b074465e49238cc2248a436c0f710d910ee379843a932307444c845678082159a699c2cd1d4134be0e991029a571604a224d29870e51da674c387277906a62c781a8999333a4383455188de3322215c551085522963ab88a4887f1d5421f4d218e92489a157c6f3055d17462e895509a2f17c4ab3423184623e3268ac0db26c1071617e81c49a1f1514ab04a118de628424b7c06f12dd340e2a192668b731bbc2dc458d89a616320d1c1ed034533fe3869410905f1b344174cfd8706548a5b9d05116e5045618c811497fb12f45fe4cf78db63e520d4c71f035133ce98c94b299db198c9c64ce98c7e530241bc581106d339e2c893fc99bb0e14a5247058b161c12385c57d0e15336e2c5941499b319249ff4cc9895a2002662c6570cba12ec9c74cc388d64662660c05b209532f606e820099770a648564c9383de4aa25ffc46f0a5e54848cc42a988b20aa2513c2e104e9285e1fe908c90c7160c20c853724e5122e36485370915157636487632456218c34e92f28917133444094411096122c2ae4a09a7921c024fac2fd21fa5292351d22b0df61a8c980497587124a0a215c1350856140a4b9d2df06e9252608e94b692471614a1f48a78d924eba452c58f2b2d228e10d90ca912b14e4a46486d896202f241fd0dd24d520f629c93ac846f0e143aa82369077021c03180db26f120c6379852c904b075c0ea88a4903f48bc242870901ad1a1e3439204901f0e0c2c5819f01d1200e36586cd18851f2604587c89003177c88547c59e6e0d8479e47c185c209da3ded03f06611eae1d1831524b11e8636e879d8d92435a3cac34d0fe62dda3c7c6cf0e1a21bc450942f101217141ea46078cc6090c43087e322ee181a3c6c5e30d3a491c32c45c387221d3c92293b91122170c406926a8f1725f445487f7231254323bbc97524891d9e2c0941e872f01a41cb475ba04a1d540124703a0021972374c477085d1b1e17281f70e7e1b1c37480910eb6487425e82e50e7e1b1c0fb86e90e060e1c3ad8091298e42fc0cf835707991d6e17281f70e7e1b1c37487030eb642fc0cf83cd26b601bc35b8357133d1d6e3ad86c70e061d863ab90228e071b1c172873f03ee0f241c186e9033e4cec38194e90eb7152447b470385ca07dc39f86c70dd20f240cf933b01224872374c1c9289e4d9a363c58b0b1e4cea347c6c106320c5ca4e46838a761664a29467387620aac1d946718c861b6c83246238c462a3c969862308262a02336c05d2369188e94492d28c2b17ac2f9d4f30c250ebe33b83ae8b5314f441e883f102e1ecc21e80b5015608022d0c4a50b8a10f4ad1853c8ad30e341cc8bfe8917122c888456788ca252c85c8340890303fc3ca444f839201540e3444580b6436a220c7630d46181221fc3852abd10ee2a6878c880719dc1f1c6ef297d0f6e332866116050e7e25b931c873716a41a743978552) (ReplayFast.packedGroup 6 0x2e227e3c2b720063e521a1c7490cee0d0c69049358daa24d25eec6ef17b934a63a4957297bb1d245ee434386860bfa1d8c3b1146523ae7ed944e8763090c50d4143a072050a1d4c1f30a610c061d488eb09160c041d8448b875223ac3a68d29076316e41d8414394f64d441b1848b02862cc200cc01920ad3d4e00c8f529f7300647dc4fa58032408a76ec01920253a4e00c8fdc9c53006476e45038032140a21dc0190875077e00c81de99830064660412d803204b2713c0191c51197e00c865e8b5700642d54cc580323312711c0191c45207e00c881e90db00644364c938032324a381c0190e051a3e00c868e84df00641374d83803246b23adc0190eb50cde00c8336876300641d84d4980324272001c019000526a600c89a8814b006405240bd803202f267ec0191f8d339e00c923c99c300649b94c5d80324f3a4ecc01913b1316600c955298ab0064a434c518032458a4d2c01913490ece00c83b2989f006467e48578032215a5cdc0191735313600c94ec98970064a814c4780324712280c0190a012fae00c8bea987f0064a404c3b8032339a61cc019238130ce00c92f08f0f00643c34c3180324afa5f9c01925512f1e00c92c2970b0064893420980320822577c019241d26d600c91c2900700648de46af80324522203c0192049035e00c80d6806f006401b428180323f4a0a1c6af080e0a04401855318b2160461d86611102212c3b190270dde0e0c98c8c511a42050c1dc8aef283a2d5a357c407050214dc4db9053186a52ec33094090d5e2fca245c48b18ba0a0461d88e70cc2510498c8c5089170d8c140880320a630c4377874907064c642458bdd1369122e2a98bc70ec622247ea90ef170a164c24583b928e61c1c0c580f5189d122e5888b7b09162dfa5e3d4bb178d30c6377874918aa30dc59a9319189a122c3328aed17bb19dc1468bdc8917154ca0294430916164c5c246af8aa650843574bf39702535462b4b858e924bf4a038b8482871d2433b828d02862f7617f8740979b062c2af4bc7a882312a4e0c5931ce126f62be8585186526d633193988f9b19dc3a487cd0e821aec35c86f10ae64a6449349ab80321bc498483c124350a06275828090cf4b8c34f946490c7161420c88630d3a1a7c4338fa48ed3248c9d346ed97ba2f32357ccc918ad101e9d58c5486c719dc890434385ba08ec203902085034d4414042ffa3a61da4493428190060d8c6188c3317861abc00c92fd0e0e07dc33e86ed0e9217c4aaa95172ad214bc203848925524f7ca9c834300420bfc140872322311abe2a98c3b186e133461c86af16f626ac3a488cb8cee232c72646af8db6179418786ae8d1b00644c285b907620c0472646878c862a0a1b1c8030aa60d8c6268c3f18a219842c28763111219dc8908c4b0a6e43bc3438c4e86c72a04330857f0d1a200c2a989b5188e1c643fe89bd188a4bf4aaa87072a2e164c23e838b04f202cc3568362937b154c86a49b595021064330857f1006154c49c847d220d24e600c86770e9239344c28ce10cae46f435c8d2091970064378931b237a1d02346cbcb179a2f1420c8661178e2f1433b944122422f72343c8cb0a5e1a1a203c6bb080e40f434646af8d5e2214a0548f78702412a2a9c70d0aa62a1a479c28d28c604f2275c74909d5239e62394cf18b9238600c8fdd138200da339c0192001154e33993190aa5235e2a29276919f04e473848bb88322fca339c0190e1e19dc4da86730aa51da62fb8a06832709e40c945538e22295a065c58711e502ce3878fea80db036c8f1910f01664b62030c33b196100669a888e700c201b400c88d7019624e42a988bb119e1b7429b85810ed2407a46dc6611c09232611e8776917f1b0c6a448b58eae0e1c3dd463f8eaa55ca2a9c5451b050d662cb8858849f161c92d41b78316379a067c3831d2503362aa848880e315540c7406f871a546c7e7406b838e4b340e140618a9a232200cc0190c7e2324035806106b24fcc47388b511b62384a0586db0bca221403680cd1c4e22fc38883090d5e132c0db406d8986232200cc0610dee0062013c23d24590066916806111920064013824f00da1afc0db406d80de01b4030855306aa232436980cf00e21b149c484db071255947fd933b0cad154e0308553119118fe464863f098603322a9c6c3036d0186030855311ee4d444de4e058e1e48da27ec30709f90336066807100da15349a693889a73029c03b494d8a6e25349df48638cc2218a2a9c06b06ba154c26180cc91ef381403541b780e201b42a6952c80d723242a6806d00d623dc9588187030a06e40db82131d2e34e2312c5e50c494176148837aa0ab0174a4f504b851a495c1bc86b70d820c540fb87270e7648ca822c6c506e64fda322ca851566191455b4ef18cce52ba2f7c5ef0456184a43ec3c1055519ce37783bb0e920f8c34c8741077a444a1d8c67307620f8a31bc3090fc64324a16887c89bf03cc26f804f809e020a26fc0f308a218dc31a90451de200b400d80c709bd3bc6778904508a205e482580f300d6415482bc26d258254c282ac6350c6232c432c504b81e611440f5904aa08b03cc22890450296412e4b79516a08b3bc4079845103061524264503fa70228ea375c3890565137e035815f02f21bac01b80d709be07ac2954fb981224ec2778cfb90c6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe240aa85930d0f1a1c55581f9203d1a1e554901f0c7714dc54c41f98c862aac29b8a9a82ab15340a684bf0a5228142388c8725be07e411a851f04d205520fcc0d1040a07e45f392cf03560ae226fc6390cfa18ec4e084de8cfb1504336c97d1551137e36c870d0d921d8c3a78731204e137c29b866c8c77319c36c870d0d921d8c3a7902709be14dc31d90010cdb2e843218a9a8c772a8c3218c8a8c5f4b7c96782b28747190c3308a90862f00641eb83170746504c947854b097e131414781971f721d6a219c433156917f64d78207066d0f061c3944c862f152c2fe83170782006431746399c9218c65478665144918be1ab87948bfb00641eb458d8c8e32ca2a0c6431556160c54844338c862ae21e0c7550032152c1eb84bf08660f0226fd03f15562d4c8648be888670f5c26284bf2a8a03442a084330d7e1acc26f4541840e0e1c2c581990a33113c051944e8a07136c38444df8d7217dc9fb84890cb510ce32b865909120fa601a829287af33643438cd9150108ee11d865a876f060c02781868033006437a83b72826065c3aa854b1f8219d41e0c4070d310ede00c86f52a2e19d4acd95451fcd0eb62c0858515190d4e1c289f4862f0eb41d58234855f0f041df8235897e131406b41df876a0edc06b4155871204b200cc019026319d42268352825b0acc7ca82b6803300640988667025a19f40aa89fb0b26493a098c019055e04c4927854503bd04c62c68541086638ba00cc0190b2604b409886670cfa27ec0aa4131829a08d413682af0a960c5ca1c8beb0672114426f8130862f006437a8347029a08d418b850d06a717c47e243478d7e146431c43179062114431883170d8908d600c812d0dea152c9b5863b07ae33240aac155150d006633a86f50a960abc00c814d170609b411a86390a12114426f831719fa341419c813190ae04c40bf43178a961c6c34c851f04d7027483d41558c922ad200ccb8300320d1c502401997060abc2a5814d2af214a426f81550676450c07b801882ab50ac35a854b17060534157852909be55e413692fd04d604b437a83170cda055218bc8570301055608e956302aa2dec5be83e916d909ae2a48134846b1afc318853082ab3d8411a92dd1e5504d637a8352825b14cc2a585fd170e1b542698bc303be19f40aa8a111a1e18b409a90bf17fa07ac18b8beb0a0604b40298be6826b1b5446b81351895055631a862f106205541a392f5217d077e2a582af029a343c2288b8904da09ac26f81df025a06046188b7e9713053426986f50a962e24a7081f70bea077c2c48cc929552f0e2fe924f170f2e1c9aa4353829a0d4a5c4c63b190d2e1e3248539153117f65c1826d0a661bd42a584c70982035c0aa83538bfa0d4a5c1c6f52b352e0636c857b0b2e407a5bfc71d0d310f5e2c9852107ad2df659c864916b52dee655864918b52db6624864919312d860fb80d6966b50cc9a24b1b82a63e92576d0c925224392562c5a7090a15c253dc26b1e61046e0ce811a93db04bc01b49bd8b062a3a4bec5830b0231a24a1c70d20b5240e1d680d691430e04aa044dd89ba360a3d0c14115091bb62be84cd21a640522fec5a51ce1143e2548fe88283143c485814082331d5408c41418dda4d5437687a10bfa49144428fd714ae0e6453f953b14fa162c92288851fae0e6453f953b14fa221c3fb84db02811e86376850f0286154c5c48b8316c22df45c38b81248a160444387a107160bec5628211135d1e860a18b89170e491444387f717024ee42c9859716fe162c91c818b12d22c42376c50f070e163c92e850f148e17f452b839915021bb429988a50b2629ec53c86610b0a22823cfc6f306a51bb694685930a9222922fec143150d15a624386568a1f40e44f686dd028615a42fe86ed0a1e1e7c5998bf7251a1bfc2c98597110e2fd43fb858b128648e23cfca7b225e1e82287c6ed028615a44f685fd0dba1b243a9858f0a1e1e7c10989030a6617842d28593181e2fc4330873092071d4c946859321951e7e2c78753061e1b7410987a10a6617842c985d5206e25f432188a911561fdc3f8879f2a951e861878fd5251a3c7441f8967110e224425487f7101a5564a8690e5057e3faa287c58f0ea6310c5fc8b3504261e8448185330bc2164c2878df129624d2c08e818b05463f9457649038dba3f546f094031206221c448818b023a1fdc4068fe500de2bb23d0c7530aa61e844de85330bc2164c3c549bd8dba154ca328585186d1e8618786c90afa1c643f2886f200a20343fe806f1b2d1bb60a1856913da17f45e58bc50f421bb45e48581163626f4a1747a18f4226f63308bc28f43163c3a987a10a66084c2f085930b4a26f445047a18dba154ca328585178517f636e81430aa62f3c62f8c490bfa2d9c62d85810f4251922fec753167217f43d0c661187917f6109858f0aa617f4a8c8c528bfb1b74266857d0f421f942fe8f9893db050c5c48b8316c240e45b690130b1e2c441098b7b0ea654641848b7d0db21b242a98b7f1c82133445389ed0fc9404e5c38b810b862dee3308b7aa003165c9ac4feb81ca42827eeccb129c13f4e3ab821900491eee3ab87ba9c832df42be8b7e8d131a2434580d68ad339042b48b6c976f163c1099201038e4c2c0d181808ad339042b48bb69f831a2499084b324093906720838d1f82) (ReplayFast.packedGroup 6 0x4d0248cc38917f119f648c84d519f9104e2c28539082619f2436cc4d10d93d3e1c582e91e9d26ce33389b29ecf17ac32e839f127519f6364867d110e1bec34d948a8cfb20cc33e4b6b870e0d5c10883f291d7164400e813716d50f062c883c08a3308642c783870a311eae1ab87aa821708642c7810b11d51eee1ab87ba9ec308441ab91429e63162c9e94f2b861e0da20c0c12b03013c4633b893a94cf1c4453347b987164692163c2c70f713a7e0f880d69ce3287c3328a888cfb19f44374e478a723e02459c6610cc62b1a318c6d90e1a43443ce88870c620bec72340158126152c0478015116514c60b485309cab35f40c04e498cee15a26b1c7390ad10ac602b82b0949329245284aa19c922a82535ca73149729ac538864514d929265258a4f1492358c5294e498af6160c5454e4181f21322648cc91083231e26cbc2e51bc131a635c86bb1b2e3782473cc6911cd1f06365916c85c30b841de47438e1e1c445de427784ee1f043a14e2f8cb2196c2fb84889c53281c32b4df1866e1962659ccb7196537869f894f10ae515a661780930ce615a401b4d9785ca0b7432c4d838d3a114a1a1c7490cee1bbc27583429ac7190c32247418e9219dc1a1c3430e81343e330871899b304144174cbb8cc2198c57a4cb3990219945864ca58e1a1c3c6524c7387b631ca645c585288d0e6e1cd80d687970dd41e5837503de0dea633c4392302195a11dc439047600d46334a2598d2322c3238a248d471a6c3514ca999520e641ca8bb899532d8c1c88b6e992f067c2c584e1090e15da647c0d527f5319e2fb8c6698c755fc6478ca8970f31846318643170d24be386892e9917191c3248c9498ff0e545994bbb977619843318af098d3322c63f8c9697772bec3328c6896cb51545dd8391072a2d9263fc413082e31fa645c415082e31b263ec337185d114e36590068477114c993843901aa08ea633cf110cad317e7aa90671edd316e35e86c303ee0ea262ad46f1c51314e24291fa98a31c445f644dda0b21372624d517087113762f893cd09ba00da093c0fd024e3a3a621c1eb217d003e0078e5507e130de2c8842e986319d47ee9516846f08dc972461d8c3a187c3108f9e8c3b3d0430e8f4a985f196432d80950ce508de4cc823698233c54733829d1e6d000601e803b000126ae06a90ae8b5b16b44d54bf98b164dba44dc3d111363ab2104c209089d2fd6602841918211a96a6e86a497d71d4c2f0474385c61d0a5d4c40b24f518165d48b9c88831bf4443888910c2110227ac8611066181435484f497d314e43b44bcfa61638325e5c4c3032922ee20a88ba979326545c2911901ad2f1611e940e939724644e54bc3904a51825d0c05b04a52e6613c9558825f04dc0978ce692e719942c2841312e525560a18c48909f0354427486381b625521a3c6f3068d050637c81408c8b14dc43143d787ae19125c4c0db19750b6e34d82da91e70e044794b878286317a220c6cb08812e0e0319092941754dc62849a58e1a282a01fc1ef007d213e06489a4905f0774427481f882620ba389c4db103d0b6e38982da96ff03946b1444b894a112a3f2c7110fc92df6a418c5496f744dc02e8436821708642c795290216513a5b6c1330b220ad24c7c98f24f2455c38543ad875a2a5c2c18a8896ab2584a489492968f1c7c15942b185624a4a59fca3b0a6e28da59ad1550a512c46401874095630b04840473b83de1cea555c5bb22fd0f8e864941b16d10ef63a4874507660f8a155c3bd0555212664d8537195918ee5aa8b4a83f307e431d88488eb752645a38585167d085606080bf018608541e6875a953714dc3a749618de6258253ac6652809298e62383f0944b104c63e4a11a8f60652502d4e5183d27d6269850493831b6439749bd872a2a1a4bed2b5162125ce33e886692131f843f6901c8d4b2e642bf8b8a8cfb1a9427843ef8ea61a620a7cfd51122203478e84a927ea534c0eb814e87db19f4565420b8eaa0fb41f7820b080d137e26f933891af015c02d81cc9197215c0e646859ece30bc7ac44238b2247a21dfcc3925d500662118018828b0efc34294bc82370514095811a8ec3163c3b0486d9d2615c2418c6d30bd61fa2343cc3919ce184200cc83100321a1c2a5868f0dee1b4c2a585eb23aa1fa471186c5085a3a7c87b9565096e1962418d22d00311e562a691168ecf09c45bb92e887bf1d541c583df29f51c26972854b046f551443682368d0f065400c467da48a224440688870fee0e443bb951521c9140608e83a289bf080c23d44238e92152c46543a3966a033a18bc4230a0105563308908803300641eb84c302a90abe18a831682ab055415783b90de2348218bc973190d0abe00c82af15520f5c4de84330db2137a157c01908661b64386864315560e8c51f876720722a6a0aac1550032130c1eb415582aa0064157867708650abe00c82af15520c5c0aa866714c229cc5588391258a22ac44492450a8314dc81c8a98855f1b64386831702aa199c00c864314c629d41c8872f1fae1b242a083a3112d055600c83d7098600642a583d702aa0abc21986d907160c5c33e8aa9151e160c26fc6f7207205342a684df0d0d19f63218aab0a820e8c51f878f14e9137e2c985971ce22a8a0aac019297a10cc36c801907ae0c5c2a586f7207205342a6867d09be)) (q (ReplayFast.packedGroup 6 0x40ca1cdd54509620e6c62349b38b2e4f444d9892e9fa71c34a2c49878d9e261a4dec9bd148d12463718490940f4b7c08344918dbe2ed2247c56d140d09ee3c2848f0922128404680dd22ea44ec0ff823f04f6526c7f04b61895e2d82312c6db0c4a502a7e2c08b239d3f066fe86c69f4b47541294f95a51e565430a4f918df240e4598479d8e3251243ce48778dc20cc49f388768ed708f4085450f8722190c69593e12ade0f1c2ea876b01ca075c165850e9ce70064a364e51871624c40964e1f95aa19945eb4d21849a092c01b49a981fa387a0a8d1d51ca211cc23584ab263a34840a894228d774aec34c41519ca213142f591d5245a12ac98e8d21012a1aec0a8822d069e37c20a8c46b0d7611cc255931d012a26a49e585730e3a4eec11a81510a51000600080749ca3100c0ca4e478d8a400c08b89a89a43100c0ca8d21245a17ac04a84c5046a0cdc6f892e90ea1348625591d50b6a4c72588ca7714ca0e4455d492780d2023424f90aa8ea352a412845b799761d4209dc13b0e3e1c745088250827708b42db813b124e47541284927a03610bc4d48939032916de116829325764e8a155c6770e92261449c8e4d01f212ac15585b7124e1ae43e6cb111a4116de3c385b70b161f32155c9390956393407c8677299238bc01a82d30f0e0aac14947d98d561f643c6487b8d9a50d21e1c6cf10f502fe06080bf07852c164438885108e3f5c5824e1d81be39426fdcc8117220e546034d03818247322d5c06300d238722a1c71d25c110b67a084a51e8d070e00c83c682a710b42128153187100fe01f81c282a7054c2a185ab04e1150e37b8542825f492c0978d029b0712cc6624ca38e1a1c3c65141558d96055237ac6f52a2e3f9cacd4cfd8e1a1c4456b4a678e1a299a2a1c3192a690c5e2a1842b062d33662c8813720aa3e42229c66308a5314618a922888a7090c2294c4f990a106464e4c3d862a0ee491446a38cc61a8a618c66724092db614581c496a705348a1804f030523ae05088ea93b3105c20a8c00862f0c5c4ec49d3803a067409580e8935714641eb49698fc61fdc3ad46898be21a24a47466d84ae08b48b944e983360dea10ac41909d24efa0e2c58b27ba161a007c00f0df217ec10a81c5176d0856007854b0bf62edc34687552ae6551410a86670cea0cdc10389af071607e4500866c9293066c09581c68eb740544a4896880074654982800287832d4c627400f8bf6003c10cd549170d003e3aa85fb001e1b542c8810b170e4acc4d082fd087e4df410d83c113565404aa280bd16d9003e2fd8387176e484417e87550216086c1c58219042a307c0078667078e1d6a007d2b3070e484417e8f7b097e09540968c470142016c619800e842b08541cdc28d29c5086695983872422163c10c904f11ae1ad4359920906a6274c01a8f7b0516027c33d87030736122257ecafd19052ede2fd8b8695a355bc5684b8784a2042a5bec6cb0cc6090c7f04b5385222df2582d36d1366492257eccad0c8a326a562c4171c8d298e44288911fae2034867872e94931c346284a2b862a28aa522c13103f128fe0a18c3c945748a4a188fbe943f0e2c498c2e90ed52386330841908811f6613c94f688831b24220869d0d3639ca12ec25d0fb1157629d855c9197034416e8df08ea331d43328b048abb19842ae46a384861d422aec55d082a1a8a45acb4f0c8a2d0a452c74f16b91eee33186611579163637c8b870c9216323b6c57d29851c261c88dfa8cbf51fc465439788b20e5a2c3c5a511c1099e0f88266898314dc3b643df8186197a1e0c09f0781042e346810a82330c1c1848a44821748b408581190b0e19b4384875505fa551449a821b0cea07e41ef41c58986551433a83d6823313040858385038a161c08c875b952a2a7c3228aae86ff198454a41c589820dfc085922d0b0e32ac3aa82fd038a3efc13c8bed126a326429b87010436221c1c587f723490e6e498858f158a0e6a37dc5850df51d5e09e8faf09111bee33094568cdb10cc318c6752a890dfe1bf8a428b0f042c17e83850f76161a1bfc37f0216130432195450cea28fa2c3d00f0b1e0e1445a8fd31f7e0acc16e90c7079a48c4ac344c182160bf43aa821b0716410c1e3437fa45a28f2085c10b06fe13042c380192ade28aa2c3c4c11485131e16d8d830f391306485810b00324344443870d06fe48b4263946d0c721302263ca13098e006486888870eb61c3417d44c78032131a1bfd22d156a042c4858019245a0dfa085c10b0a3317c461844f589523362263c6390eae1c348688887070e163c1bf84c128da28dc51a89230b0a106427a80ef0e4d130650e8a13143e1614a2b437f951e2a642c28630864f1064306410b921648b4364810b064e10cc0fc870d248a221c1d6863910dd0c9e0858bb3245a0dfc5a98fe30cda0c9c81f8537167e2a7ca368a1e864f1834945863b10924344443946d064e13b457e437f82162ecc91686fb110e1f8c52483ad0c6228ac55a941d1485086e108802482170e1c4a3821b0b0e1d5c2618a630a66229426384c10a3207c41bf810b25da2eda531c6f9245a130c1eb8549070e22946f48ffa91470b941f845a5812202542ba437f86fe101c53145878b0e16943ab88a28cdb19b44538ab496a72eec37e8537110e40fc65d87e30c0a506c5a94bf9870e) (ReplayFast.packedGroup 6 0x11bc238852f1e8a38342aa8d150ace1dcc7a387a526223bac0e8946b01b106ae0998f3f009e35d40e09557036a06fc0d582951dfe1c9c34b8eeb03a23d243488f3901123d2c07282c51e420e5c7004509894e4cb21e4c3c90a1221460ae8f448a130f240ac81330a66013c23d85091cce383479f81b51dfe159c2908f468a130f240ac81331c1a3cfc4318f4287933abc7a1850907923d12284c04f08aa05cc2378e0d10a23d021e4ceaf1e8604cc79f804f08aa0f242388f4112d6206440e8781201245f477581a503563bfc733804701ba37d21e4ceaf1e8638340998f3f0082013c22a88631cce06d40d58eff1dd6467c1a04133809e1154099805d08e611d42358e0d1e820f2475785091e86214632a896b1cce207480481ab13b514267a483ff095610dc0a8885117410f267a4854b00ba04cc01d810907920ffc2558673086e054446591e08793013c2358f4108ea383422a8f43079206ac32a8e66879300ec0278f490a96055c77f8eeb03a211ac7a08f43093e11d470680e108e63d1422a83c91e8e12bc0fa80d7057a206a1e4ced512950d3640b8799087a004c85a404f9dea013a0d7d0b7027744247a4404f809e408c79f8d7502de05cc0ae8eff1c1a3abc0708041204a0d3403b87730f3234bc8be832b1dd61e841c181af03561a5c7338f390276227a1a6c04f02e638348118508809f04cc7a2889d20463cfc0278e0d08ca0d344d889bf0a6e26da1a6cf45026622748118f3f009e3834232902502862d9c08e8c6316660d345ab8b31060e24248bd434d9e8a318c8118f3f009e38342329025028600ec5a9814d29460d340f4954d11960f22631d0231e7e3d140279025026622746318f61001e239a812d1d5204704cc01d842f099216e40ca50219e86128c32a4ed5a11625aa027c03b009d38960ab8efe9c3b45f47574e0b92d63d02700cf4108e238325d0c54b1e8200ec06b8337057a3d2c30e84a72335276e8be8eea8f8711747a4465587f6127c9ab8d1482770a5414c82a11e6e04ec78a463385320a8479b87511e2918b60b58efe8a3714547a044fb834a3bfa086c3410ef21ed470540d98a423aba060c555263901160868f4a807703b40798e671c1a380401d8f4b01e6383407b8eff01da399c07c8f3901b202ec6ba804508aa03040ff8f450a363a2429184fb0a133cfc2338f4889f713ec7fc83fd00ba18cc3168ed50a12276a291ce0d1e82128e2308f4883ff11a47a440c183ae074c8098f471d5e3d1422f80c0808b00ec7a580ed01ee3bfc02281d703aa3d1c3638f3c818314847a040458ef21ed43ba87810ee61e940798e0d01ee3bfc0768e6701f23ce406c80c1008a3a24712917503fe2e2478a829507a23cdc95c822d1e7a0d7c94b91571dd501163ba878100763d2c0798e0d01da399c07c8f39008a2e24086441f853204363298f36808b1dd43c080f31c1a03b473380f91e723d0cacc8f41021a11ac79f848d2406107c0228295053217ec78a8ba11e6d04367a195991e8204343bc87b501e6383407b8eff094616fc70544a381e603dc7a28eff030e29fc29085c51e8d043607b8eff2026128c0868f430a46407a086c0d901f23ce40768e6701ee3bfc0798e0d00763d2c29990130a363a24251846f0eea1e0406180bb1aea101421c900d0a1247bc0868cc10f85148e07b8eff202603640798e0d0ef21ed43b98063027e07fc07c8f3901e638340768e6705d6457228dc7790f6a1dd43c0877300c635cc6bb91751c0e557410081ff1712160c1758f370ca6444409f8f4289473d043bc87b50ee61e6401d8f4b01e6383403180f71dfe03b473380f91e720364251849f085a3d0c2e985111d5e45f477590790e7e44d479e44a38ee6205c85b8e1d1e6e25ac3298f42807703cc70680ed1cce00ec06c851b0a46260403b85231e82129c32a8f4701f23ce416280f31c1a018c0768e67010e03dc77f80d90ee6128c42e81d11dd5148e2918f450caa407e2868f468cab03e479c82c501e638340768e670076021c07b8eff01b212a40eb8b828a47146c79f80f91e720b140798e0d00c603b4733803b010e03dc77f80d908ca0d043b985231e8e12a40eb885c8a47036407c80f301da399c07b8eff0a363cfc706803b08ca0d0429187750f023ce42518eeb10c62e2404c84811e863cdc14a8e8900b61954308825289471dd43c087730a363cfc07c8f39058a03cc706806301da399c01d808701ee3bfc06c84a316fe217479e81d31d5e026c2468f430ada068c5c4900786e23cda251c4a709463d049888f4293b7043c6604523a03e1dd228dc0f91e720b140798e0d00c603b4733803b010e03dc77f80d91aea276c7a084a7200e3d1422f83410ee61dd440b885d0f02075c0e881d31e8e3bac75787c301e603dc8fa81110176148c28d843d07ea330280fc7811e721f0e3e18f14a00f03dc77f90072027075c0e98f470a223aba803c9db1e82129c07c8f39058a03cc70680ed1cce00ec04380d91705276e23580c307fa40347fc866713b517be2f79490817f02fc5f950059a1a1c9a7f5c4db0a9a50927f1c19f051a3f8a476ce9311da00da5b6c38905760acc0508b6c9e370ba478d4fe583164cc27f1c8f7272d3d9e7b391d48dd71b3c38887190ffa1f9411e836b234a0ba413c86ea84cf099c0e447cf8b321f3a7eec279047a))) (q (q (ReplayFast.packedGroup 6 0x206c79e86531b150296255803b099211547a280451d123cfc8ea84ed12ee3d04297927703123d2404a803b228a0af433d8f4b095219bc30c81f90a7d01d62df8f45008a3a24706803d00ea1de442080a5254e3cfa052c0451fe249dc26191bb0bd610ba027c105008a3a24021804f1a2a227c33287730eea0a543ff88170f321e9483681c11e7202947758df909ca08c481a8695008a3a2407f803b12764aec169835f0cae35240e7818c814b3ce402f854b008a3a2405286951e9624ec50b8f41048a0fd40098e1519c5029679c829500be08f40228e8904f2094c95d822d252e0b4c307835f1e7a1abc7a380fb02460a943e99027283626a488a8eaf014a3d2a07dc0451d1203ec07e8c4d1d5e195c052c1ed0149070614a805f053243dc79b41bf87fe38ac297415d808a3a2428a815c8007000c0228dff007601641ff8437012a4b540df81c1073e24ec87c922c83834f746908ce70c2506fe01d92d500b20ffc21b8095221a1c4c1448c20800700ec96a838908e64a0400184f91421014e23983ff008a3a240e081bf0a1a14547a38eaf03c23a3c80487791a2a3834029854508610706255804710023bfa0dfc1bf08aa0ffc259900d0872011401d8d751fb217c472384c9270a3e2c21741bf837e115421c85f10a5e247c8dd41bf88aa00ec7f8856d2a422e9a0b7c0451d1203fc3b987750f4a1e040b7818e82e701147448eeb1c1a036c01e806301fe022401d8f3f09023d145ff8f4113020fdc44f8d151e921dcc3ba88170f4a1d643c08245043a05bc7a5818d0c9e1a441af827f27760a4c79b416f807607740ed8f471e7a12d46198bc702dd04ce75780b983a6011474480fd00ca0374021808d007635cc6bb8e911e161e6c84d90090b7e1e0483687b31c0e0494091848d09ca3cfc029847508622e9c1fa8f4704f6005a035ce911d5d011e7a084ab007635d403580471c1a11e449f84c91e8e02e4733804d0265011e0358f4101c205cc3b98779102e1ed401d81bf1e7e3d241548f4b0d2a404c0d68f391a92454402341bf895600ec1ff8473091e13247a385bf1c6d05ce07080451d1200f47a084a300ed01ae7a081fb008a3a2477580ff03a201ac706803d01c205cc3d987b1216e1e9c03b818f01be26020b9c1fb1e8201ac70680e1008a3a2401e8eeb03a212ac01d82010b7e132422a847300ee3cfc3b990b7102e1e640d7917d237e3abc0fa842c80d73bac2558045007611e449f84c91e8e176c0b98e67009a01aa0d2c0451d1203fc7a281a5231638340dcc1ab1e7d06be01d8d490956011474487a922ae06bc79c878705ae1f120d7c0451d1203fc0e887a9031e155401d8d49035a3d2c072915104023cf416e81af1e8a06e47a0840508de19642f891ea837307440448069094e01e20d7cff11e7e011474480ff017a462c2e287931e8e205c29085091e8106b616c82e51e72454479e41ab87fe014c23a8e2c834b011474480bd01c2252c2408f471e7e14847f88f410aaa117c4c840df8aaa3fc205ec1fb008a14cc0c140b9895616fc04a80451d1200ec02181a51dfe177c0f28fb9057a02e405381e31e7a0b7405e8bc71e6e3ce414c80991e6e3d1402287830efe42a485e89771e7e0ffc7f8927712764a7c6718f1481733d1404384ab012a011401d80b901b6037c7068f39014a1e1c5e38f4b1e7a1cac2258f3f07fe3fc493b893b1d1502e62528069215602e4854855512ee3fc479f41a5810e129403480451d1200ec0eb80dd20fe080415e87b31a92426c0f68e8f1d5d05ce0228e890086021c25280690b7e03fc0ee81731e8a177c77f80dd197a46dc83f87b1052a0af43d3818f22ae15541af827d29920fa479b4173808a3a2407f84a5105e15547f88f3f02d725dca50918a82bb2634757405580820d02023c1ef1e7901166ba8045008e399c01d80550267413c05141059fee3832023c1051dd606b40b58eff026638340238f3f00ba01146ba815d0bba3d120aec09101b616fc01d815d1e82117c68a87750ef21e043da8201129607547a38f3d095e324c401816f9e6e2e2479c415d8b1e11ac5088a16820b05ac77f81331c1a01142df8cbd0f6642dc84d8d15020a07fc7a24105808a174c7a3815d1d5e0414719416b84260112099c0471e7e00ec0b9847502b205ac1db4047808e036c06e862d1c19011e02280471e8a04cc75781730b7e38342ef8eff1c1206bc3d9413390a2011e0238eaf02de04cc77580450b7e119468a87790f6a32f4712416f808e3abc0228d75034a06b477f81591c1a159c7fd8f46826705647064047808a011c0b7881d0f0a04cc04d8f41091a3d0c29785550356462477541ab8a5e01146ba81ad049d05be02285bf20121ed48be8e0909f63baa099c3f708ae011c2df8977087a25ac7a380b5094e3d0c2eb8f4b1dfe46dc34a841f1e71013e68a80db21d501161e481ab1cce04cc02780451dfe06940dc816f02d63bac22a8e0d08f634542978773247214843cc8e1c808b3d241e481ab1cce04cc79f804f08aa06fc7a083f7008a3d140b98e0d1a2a227c3b98295102e4a747a586950c663ce2022c1331e7e013c1e484ab035606fc7a083f700d2399c06e8f49008e021c22a853308f6056475781d32aca14a429686ef20f23bac082917d254646743cd87a30f02208404c929d04fe01120dfce6708aa) (ReplayFast.packedGroup 6 0x260278f3d05a2075401c8f4500063d0c04680451d12102c27680711c1a013400480691e82028c733809924ca11c44d640a3891a37ca026c0031e86023401c8f45009e3cf40ea82d100e238340228e89009a026473380dd091a563c3c4409988aa4c2a026c0031e86023401c8f45009e3cf40ea82d100e238340228e8909da102c7a3804d01ba03947338f391e920264408881705523d042388ffd0ba23c5430b850729fd02660018f4307f2011474490170c020ac478a404d80063d0c04681d505a201c470683f9008a3a24276804b21561e2490b8797102a42643d7841d091a399c02685ed052a45448c58f39002203ac1328f3680e3018c23280e120c60152027c03903f601140c480451d1200e47a2804f1e7e13b47a380031e8600ec0388f4b1bfa26d47338091091a37cc03ac0ff1dd501c67a381f7007612bc5f980030cce196a027c10500723d140ff80e1008a3a2401e8f4703ee00ec2578bf306821dd43c080711cce0264608804f1e9101c63ba906d0ee642f485b80e1008a3a2401e806303ee00ec2578bf31e6e0e2c0478aff136a2d8440182951e960af479c82651f8a0a1494f801103a2464202cd01116fe1f5a01ccf47095e00e42e9803b0991011e06e80e1179e399a01cc50d1e82000c7a180451d121154288896b00e23aba001c0390006016480f400380063bfc023803880b3000c77f81d700b2399c0228e890956037401c803b08de14547578f0b0b7e1322038d00b1d2101660018eff007200ec6ba804708de2ffc29791990362093a001c0451d12000c79f804b007235d402c8e67095615444008f4108aa11e47a480751e9601c415440758d2247ca038ce0d10421df403d4059807205e47068003012a12ac02c8981113e0a540b98f4903ca2e8202cc5510071014e71987a3104246fa001c0390006014c7334039808a01c47338059009a01d401c8f3f08da06fa01cc075080a12cc07d8eeb00723d1c0ee80451d1203fc7a2918b0f261e94066818e80eb00e47a38f451e82011474480fb1dd603fc0388e6702d6000c79f405980723d1c0388e6708fa35d4706807501c6038479c91d91dfd00e625a80451d1203ec77580ff00e2399c7a2803b00b23cfc01c80a30bda0084706918b090212243c980a70aaa46a201cc0451d12016479f804b096a03ec77580ff011201c47338f4500760a5401c8021009a015c2448e0d1e2a1554031846513223bfc13782bd05123cdc11082830f9642dc3af807707ee02947a0403980b23cfc01c80451d1203ec77580ff00e2399c7a2918b0f2602f477f81bd024d02f60228e891e8a03ec77580ff23161e5c0b781f50179049e1c48eeb012a011401d8d75056a1c9c13782891e6e472c79e89b50e7a0f9c32c8c2f1c620f1202cc0710006399a01cc0fb00e2399c7a280451d1200ec093856b0aca00e40c684ed1e7e4b5402c81908073049c2b2856b01f601c473380451d1200ec01c804b1e7e4b540c8ca0b11ed06360228e8901f63bac07f8df7024e15541af80451d1203ec77580ff0321049e1af84b501f63bac7a280451d1200ec98e8f3f009613b40c68eff024e09ba0c6c0ff1bee455a093c0451d123d140388e67096a4c7479f84ed00960d7c07d8eeb01fe025401d82bd051e3cdc0928793217a472c09382851e7a08741108295136a3c5449d9046824f0af41af828f050e3cda07dc1270ade35d401d80711cce03ec1a7803b1a92049c6ba803b00e2399c07d8f471e8a025423e81a727ba3bfc0eb818d034a38340708074834b0af402685ed006e0a54144821d1ef63cdc14194e7035906362e280451d120fd41ff84051e7e3d0427684570b51049e6ba803b00e2399c07d8f4709563d140228e89263a14bc24481a71e7e3d041fa8eff09da115c2d040fb812a15b40f8848f006600842fb81b11fb6028c9198ffb076642fa038cf45008a3a2401d80970086049c77f80dd01f63d1c25580711dd615b40f88ff11a923cfc276818d1d5e41bc2df90790dde380a0c6c56d03460e0c147920105fe41e2038c1271dfe03ec7a380451d123d1407f81d1017a07d40b787972316069479f87b11fe21e9c038416f8f6606ba093cf45012a011474481271c1a036c0d48f4108be34540c68eeb090205bc06f8f3e831b049c7068f4503523d0422f8d150ef221043ba88130ee6205c23e818d1e8e0114744856d1fe23cfc27683f7265a47fc29f9017094e190c31241a988fa049c0c68f47008a14840c24127824e11c40d44127808a06e47a08f4502be3abc22b8f491e820fdc0228e8909da01a40fd8043010e00ec6b98d7701fa06ac7a381eb03824cb48ff80b50c3a3a3c093919d1ea61e6c3d1830b1e6e204c4218221202e19c429f41c189da010c40c881d1026210420e853d0b06124c2e641ab931a402c4bb40fb88fa06340228f45007635d406e81d70b8a08040d587b31e7e42a44bb8f4108e203ea0d4cd75007603ea0c6ce0d01b601d207dc4b30a5e13240d4824e814b3d140528eff008a3a2401d8d750a5e49dc07d846b08e23cfc7a491d51c1a13b40718f3905623c543008a9881f712cc264875323e5029620284b301c238342388ff3201a566a03acf430b2601147448e0d007a00ec25580750992115403b87730ef2205c3cc88231082263475780a519863d042168f491742110c0e781f30c3a)) (q (ReplayFast.packedGroup 6 0x48b20d2cbab195a0e54612418185fa1d542628180832355144cc8191098a17f43188191098a26648ea84731ff255144da8b348323551425889991a064e8488589af0cee0e6c1e641818436551411b82fd0eaa26648aa83e123aa3fdc60f8e2708e606020c6c2fd0eaa2daa029d517051219d47bd95550be20d2c66492eb017249fc61c871d00a61e7a0c1c83f14bd05e618286c482e71854788412f825e06520b7c3ad114d05ae269831682bf3c4413c87b90805057636985eb0be62fe47b34153849a17ac62a413b870a0bf450241339bca116c6ef412782aa221a086c7ab001d04161d7800e81ff135420040fba9de184a075c6650ec503661b18bca817b1aec49d40b9a9f24102054cb5718fe2d9a053ca2d142a090c52840a59d422ad204cd4c51abd01d62d8923a80e307f4a83406b8bd604f4125824d0d02121c01b4065899a2c12029c15109c63782027d48920f61e1a026c3910385012e2c58fe2808f0e549a44045829a01142d986f70d1e0d42022d22d0012115411580450c3211345aa832b0b56011c0488093011e02542a58e791c423d8c7d18f9d1dee036c9ba849f103a42a480490891d920d247c781db1aad011e36980450bd248b41158b550fd20efa022d22d26c64b3c063822b02a61844916936320be1b0492c4009a45a16cc004805119ce11d4308403d8db6124201dc02b00622c6a004d1d508ee11b4019802b028e02049c489bb001204aca8f40399f123e3a004c1f1091e0cdc929400380063cfc01c846b0075000e01d8455008a3a240238e0d007a000c3ba807a80070114744804b1e8a13b40238e0d00063d0c1fc803b007a11540048eff102641b420e848d1cce069c03a918a809700ec2378038807700ec01c4047807211c401dc0091dfe00ec10991988073002477f803902be3d0470684a3008a3a240018f431e82002477f8d750caa25ac73388210efa3ed407191d91e7100e601c80031e863d041fd849f008e24443cd404780063d0c7a08eaf0072012c4b5845507f6127c02380451d1203f403480091dfe023401d8d75241a45f4ac4832b1dd63cf489e8f15009211fc413875f043a088479b9299252e0f941ee83e723e60aea025c0031e860fec24f89f8808f3abc7a080031e8601147448e0d007a148c026896a807301147448eaf00063d0c7a0849f00723cfc2468e67008e38344c0804b237e013640e882120121df469c8e8e808f011474480fd00063d0c24f80091dfe069c0bc8eeb1e8a076422b918b069a1e4a01ccf4100123bfc01d80391cce011c706817908ea14a42eb8ba6808f000c81040399d5e000c7a18f41093e002477f80451d1235d457f81a7037a06ec77581d923b23ce47fb8e0d007a038c01c8f4508e62004258897526d63d2450883d68073117c03b834d0ee5002600481d700063d0c0228e8900723cfc0258053009a011c22a847908de38347a080e100ee42dc4934047809a00e479f800900063d0c0228e89008e399c2468e070f061e0484d807102ba3d02023c04d00a600e400481d700063d0c0228e8900ca3d0402389270132426c027898080cb013402980031e86002425081d7011a14540ae8eaf20120194035913a8133014c00481d700063d0c023902b124d01c602980031e86002425081d7011a01a4023878880d703845e7404d80723cfc0228e891e8a13b40359265009a00247a285c50b2607ec620858f17d501ae0018f43011a00e479f80090942075c02980711c1a011474484ed07f2115423885a11e81014e05480451d1200e479f804b00063d0c0298eaf00d6383404c85151e82260412c409983f601140c4406b80a63abc004859300060114744806b01fe3bac0f680991d06068a035c0531d5e01ac79c80a51e6e0b2c34a8f4a814b014c757806b1e720af401c8f3f0012011474480930d2a3d2c1688f3d03e622647a0816b02ce3d12035c03b05860afc1628f3d1e6e3d2c049915480a7000c7a180391e7e011474480091d2201ac70680b91cce4c2c0228e8901fa000c7a184a108aa11c40298f4080d740243bc80a9007204ec79f403983f6011401c8ff702fd00e601c8ff71c1a01ac7a44099812200ec15e80d709623d2c16882cb200e3cf2035c46908c2146c7a2403980723d140358eeb012202640f680a502ce3832052c0031e8600240228e890076018c01e80e100ee1dcc40b813f057a035c2568e0a813301147448eaf0132383401e80e100ee028e71d8772813301ac77580391e8a11cc0018f430266399c0d981b10a8a2844374406b80723d1400480031e860114744855b1322258c70687a92136013e0b3806a807300240eb80451d121714082803d021900267a3803900063d0c004849f1e82148402281fb030501362318f48801300247a5804f1e7a00e47a381fb008a00ec02680a30132362c7a981f50305028e7a380691e82019406c404d81ca013204cc0091e96013c79e81d500063d0c046885d0f5e4544026c6951e7100260278f3d03aa000c7a1808d008a3a2416880091e7e0134733804301ba026408280630145026602280391e8a3d1c0fd81830a421f0c7a0404d80123cfc7a3803b1aea026422a84af009a2bfa04cc04f1e7a0b440ea80031e8602340228e8901323834031803d01c2028e83183408133002479f8f47007635d42578aff08ea01361c48ffb0991) (q (ReplayFast.packedGroup 6 0x223c42d88850fda1fdc3f184cf09a21334356869f001e097419a821504820e7c4bd8a0f0756097c0c3814f03510e7e0258a8a842b2c7455e804b167905be544816f0c9208520b7c1a502d602a42fd814302822ba40b7834b188908561d6855c834b0eb40b5800f01521be459981a5042a30045b8866111761b747cd86ff182a221c41487f509290856007821515b6266c5b78bf107121b7432484c113b21bfc35484cd110e300c1d588610fee162c2818c53009630343048b85177208f45cc82b2842b003c2fd8661117619147cd864902822b641a58bfa834b05ac00786f916660eb46028bf5152e2fdc33086491411061e5cb8b4317b22f14a0d416b873e05ac1d9903902de04c40c3416f8cc2003c05486c92816502486288871122222420c823d0fee20340b78b0117460e24a078be300963814646416f8c8605ba0c3d039075a0ecc0b58661073e061c20c8a9719362e7c1ca878f1695061e2fd818708662bf20c3c8e3075a198400782151756069451d870d0d920dac38c889703821dbc7eb8186842b294c4718bb30cc20e543c78b4b0cc214dc4a692451e3a221c442886110661fb410a84f100921ab426884cf203a0cd4995821f0ec90ece81c816b073e003c1d98c2918321914321813118590ece00783b302623054321800f14950ece1d6816b0cc2003c20c8f9b153604c4612416b801e0e7c05485fb076630346028adb16de05ac6008537248a22147eb83dd177232a469a953b0b26300c7f58c090c8629aa1eec3890096300c2cb80650d821db21d9d03907660e7c05483ad02620f7454a425d8fee0e34aa58fcf00e209741e943dd801e28741df8c6b1716190ca058395110e17543fb85930b2e31942c5804b2472253c5e843bf801e14dc1df8b930c860f345c08b8c879b4914448880d009632a45b183c7277249ac87283c98cce164c0fd82e91ef60eda1dfc5371e3a199c7bd9245110a3f5c9cd859b0b26223c42d85c9072a54ec448880d276e01c4a6981fb05d20b141db89c9138e3fa21dbc3890b162db446b81c487670e7c63d813107632e3c1ca89cd139e31dc321940b0baa0f1c44884a90cd620341e98e3501ca075c83f439f801e02fc1cf43ab801e02fe3a486770b7213ac2018aab1c5e2f7405f439f801e0aaa1cbcc3f06f5096e2e185c126d102a681c80a8820b192401c40a9815200641d681050cc655bc1cb40a987560e7c379839f020a003c1d6866307621924acd855304b60bec3f780a9244625f2054c6f901523e4459b8b568763041437c83b11f2251b45b343b1820a0eb433186a3072f0e5c51d43ab82620e7e08283ad0cc617ec1cf90c5098e0eb455c81f90e9d0e7e12183ad020a198c51d83970c8618ec4524397914e22d2082c105072d0e6e0a6844d270655b21cbc29505550d467f38106869b0eac4814317862e28ea12ac33904a90aee7e382b2851743ec15d416ba8f210a41c492110daa16440b5828b1ef619ec19c869329ca1c4a19cc0350bf20a2c32c8e390cb9081e8ea85b909d64c74aa341938dee1b4c226819312c217a4a49801d03b2011461c833906760cfc06292f50a521c1c85f4025840e00921a4d0f107e506f60de85428683311c1bb4319936a0fc218bd01514bd0bfe2c885cd222207ec29981cd24ca025c5d442cb9b363fba15ac7190f820ac63f591768553432452f407983ae12a403c415d8eaa0572149c5e508a50a1605e92530eaa0f140a842838d4209fe00c86fc804f409c013941a84fb165c3b6427b8d9e0dac3f2871905d208f43fe9513056509962bd8597292d094e1c887d90c15091611e81ae846f14e45044231884600e201dc6dd2875007600e803a83ff0e2447541e5870625220eec31910f1076ea378df080ab119402a41d98bea29ea0eac1d928d5073e4e583ac83871c4431b41c18d92452a0dfc53912e506ee22a8a248373169443641b18daa19f20d7c389179106a61ca93c08327137ca38418781ca06a201cd351007208f49168a81076229e45428039047a48b4540866102862a1c0c98a690d92061c0d68885112222247eb880d035e295c9b490e51c0a164c1748b6d14f906be5428039047a48b40a18a870326061c0d68891101a28ac5344187950a00e411e922d02862a1c36c819314d226f43d0834b1f7e0f5c498415f87221f6201cca33150a29e42a9803912da2a040c381b30cca286c0148a57219253ac3f08a872162057a0c3ca8514f200e44b68a810b06036453f4039950a0064523941b28061f843f187ed101226ac5428019032629a49168039071626f40a88938807314cc5428a470dba064c1ae8a6928762cdc1e983d50272096c17481fb0072061c89e8e4d29bd064e5428a33021608f40d88a81035e295c86487e11fae42c40dc8019148e1b740af8a87073255640c9872e837328cc86487eb112253ac48d86fd150e291c36d956b150506ce364879c835f06bc543874d03622a043698a851466042c11e8a790d92154c7ca8029148e4bfc50d85790cca49f20d7c729035e06c65428a33021608f42fd800f0286006454394eb0f56295a0d7c195150100e67c7801923aa48b4307823d0072345c5438a470dba53843339475146500e65418c67007106b600c90d083570bf41c0828d03560c6c09641ab873648a20d4c30727d24e6c76b901d0952075c7a840bd817a) (ReplayFast.packedGroup 6 0x214471940b11ba01ac014810d079e0aac4774085810a3324477406b80d62304086808b010e41241748e4d11dd021e4b8891527261fec3ea808b0112489411e87fd0e2208dc043922d12ca2544038825d19da1d2c06586a52ae623d2035c8c100d60224045810d046e1b645d88667008e22a49b4888710124914872926b05d217141f7895e80d70224045810d046e1b645d88047110e1fbc00680b1015e552c82481a521a1011e1418179046e01ac11e82a7011a011c61e81ad207227aa023c06b047a0a0c046836f1f7e0a9c0bc8237021a0f3c02580a103961bfc2998bdd021a0f3c025833905d20e0414682310cce0b641e586c1027a30ec4ab804713d502363fb810d01120234082816f122d0416046806b047a0a9c14181790fee1f8c11b8085272625fc4a28fd522f614cc08e810529990236035823d054e0a0c0bc87f7046e06b40469393132634a44bf408da07224a2035c179046e02343f1806b021e40e4494941b12ad072e11b86dd2072255a087c28302f21f8c11b8c3d035a09fca1e8940811b0c043fb87e3021a02241d78de727262452035c06b05a6023404488470ac6139414187e307560e7c61e941b12b501ae16982a7050601ac36985eb049a092c1c489190b16071439c87371276494c2b482ad0ada043c0e5406b80d60b4c06581790fc608dc1d3830186d209fa035c2d301960a9c14187e3010a30f403583a685a70a0c08683cf05a6012c41487f706020f841d9430189ca0a0c0bc8237021a0f3c042805301b2238c36d86ff0a6e2362169c08d0112211c2b184e502f21f8c11b839f13ee506c0d6895a854f023404488470ac60a0c41487f7021a0f3c1a083c706010a0e3e882d305060a9c46642d3a0720ec411e922d011a02244238563076e20a43fb82370d920b4c1e38585121e0ecc4f886650706162c0cf886f196a3a5a1dbc23d207220a411b86c9076248b416983c70b0a243c506866524e90ec611e89011252090c91689e2850705e43f1823711e2506c191828311e90ebe48b941b12890da63fb87e30112022c35083690646245a1d3c23700e20eda0cdc19b0ce505e681c817911990c064e4804b07990b4e4ea87d1010e022c1df88fc82f322444068829011a021c16983010b0a05e41d3922d121e199424b43a7811a022442385630fee1f8c3e8810d047a0a9c48388f128364e4c19488f50a0223e20bcc08d0112211c18085630fee0d0411e8178868304341e7922d074d05e63fb87e302f20d04a0d939312ca00a44a24341908e1fdc0868085011624dc48a839f1f9e01ac48b41798682211c3fb810d010a02240458937073e1b4c2f5824d049600a4749891724de25041b486f102f10d06180808d0112211c2b187f70fc604341e78323060a0d041d3c9f100960eca1a0c085049a092c01483ab02361a1c724819486031fdc3e889e3245a08f4153890112524e4c014897e854f021c04582a685a720a41e388d0846304341e7828d1142012c1694141810a3322086c301118e050411b8089011608c4007810d035a0ebc1a0423184622372180c8c70ed608da118d22d047a03641d38141118e08dc04688d511b20c044779245244214ec11888d08603022404588b70602489446043a78282231c11b83b1035a0f9c1f283a687cf032c47743e5846e006405488cd11b222c4322843f11a10ec64638237001e0e9e79888dc8683250491289928283231c44383a707621fdc0a086d5087e16241a0937d07650d063fb87d1010e022c1a083bf99da22da0a0c7f702820efc1f2897f272624a21f2c7f710520f861e383cd92424e4c4bd43c7811a021c3308498877f08dcace800e828305041d943b18762221a1dbc965283624da1d8c8470762242c1d543b3926e4e4c4c543ab908e1fdc044808d073e0ecc9c983aa8767211c3fb897f27260e7a1d8c237021a1d54044808d13e2158c49a89e2874f0ec40ae875505fa0214245821b032a0e941d3823487631b4c4438847011202341d883b70eaa036452f83af0766264a1dbc88707621b4c06c83af110e1fdc9c98a3b0eaa211c044808d128215845fc892c876715845fc898287631fdc044808b11824e4c79589148757158c4c1439f81120234494856312590d0611b810d11f24e4c47842d3991e38ba12ec6cb1a1d08de9a888e883ff0b4ca0b41a5a362187c669418783ee33820b7cde7122905060cf858b070e0214044808d010e1d549be8cdb0d6e34f466f84b501da0d02038d03900e1041635f84d909aa135c19c875703fe00da038c16b001e02a41d681a500e22a5ca5d8105171e2bd44e78c35284e192429c8887110a224443088330fda203405f84f118f61aa435683b103523c749fa94d30c12407430c84a9178504160388a9702d652ec1d680a90bf61984a048141020a2baa0a0c649046d041662b834b028101c60b5816f00e20414322407182de06941d6816b015217ec0388a3f02822b9c1a583be80e305bc20b84c10d52192429b8701110e2184304823d034a2244406888f10b60eb403888850fda1fdc26686ad001e02a450e838904ba503c0c383b307560e7a1d9c649072a0f1c34181a927ea166ca69901d0cce164c0fd82e91ea23dec1db89c8873f320c1a58bd884bb2e3405f83cd172d061e1c4841709821aa432485370e02221c4308609106613dc0248891101a))))) (q (q (q (ReplayFast.packedGroup 6 0x804703858322ba010c8798013015a01e42df894b20da1dcc3cc8063093a1284748881f02520414046806322ba075c02190f31ca61dcc3ba906d0f02381caae80dd0ef21ed41008583000a004c250881f0252041424e8455015a01e42df8e411ef1023622a8e410221004e005800500f2075c06e8e530ef21ed410087750f02381c2c1894b2aba1dec43587b720da1dcc842915d008643cc85b808d024604a4009801101fa040c08086cd008e21ec645876f10d2092407580b105d62e0c2528599021e0ccc19786e304c5043e8428261021d03ae0eb90f3210a42f403191f91fc2355c252859901d60e34833810f821e04fca32864d0c5504fe34e86db0c9a189a087c64b0bce4e7c372877081d70b24143408d83ae037472987790f6a080404680ad000a01e43ba87811c0e160c4a5955d20da204c3b987ff22ba010c87983cf216e018c36780eb10be409c41681050162028c09f810f053a0b246ab87e5283616641d0410f8d9e2df47f0823f021d04fe2c1829525f204fc15e8125a82e04467c381691d89043e0878013023e1082087c00b021e0492082c00b0d9e217c41680eb204e037402182a105d60414191813f023e0c2c24a810f881e1d62056c00b000a075c06e8e530ef21ed410087750f02381c2c1894b2aba41b43b9915d008643cc031859303f602b417482a105324cfc1758b83027e16547c68105103e0234087803902221a143298fb282230b940a08f6b1dda0254088414185ca05043298ef88283024c088c1ef0469043e01c846f02d24e22082c12502520404367895901d502b600281d701ba394c3bc87b504021dd43c08e070b06252caae906d008643cc0fd80b10716028c056808d0d2a3c1c7638f7708c202be28a8f70815b010c0eb90f31ca61dd483687811c0e557406e87790f6a08042c1800501621a5405640a38146394a056c0af03ae037472987790f6a252c3b98799217a010c87990b722ba025c0fd80ad020a02dc25284a11d220444751810f1dd104460a08f591cc63dfc7618f830222193c297856f1b5614940a686c520064ab418f8f3b06be088c143414182d204f67608ebf08de3122082c38b0f32018c41d8d5707261a144d481691d6102be00581d701ba394c3bc87b504021dcc3d2804321e6455c4b1838f0b2a2e0a056ce530ef21ed44a580dd0ee6018c05682cd1c3204fc05781690209043e28a8eee820b194c7c140af8ca63b02056c1d71ca61de43da894b0ee61e648ae8295008643cc08284a51d2202b408780af06563f7c28a8eac820b075c06e8e530ef21ed410087750f02381c2c1894b2aba1dcc3cc881722ba0a5402190f303f6047441d8393135202bc0568e13020a3cec761833f0ca63f347c1861906f9041608282950ca209e47f3865306da05a468d8d1d1d823f84246823d1d7a11cc34887270c2630da057c10f015e1454751410f9e763b0c119810d867e4ab2057c0af020b05a444d40af8ca208cc7f392ad06e60cfc68e8512815b3dfc0b48ebe800b01e40eb80dd1ca61dcc42687ff217a010c87983cf216e4574031870d0e1e02bc8fc8005015a1a543298da90942168a06fc2330cea2dda056c6950e221c346c482c91aae0e8414384a5065608741118da7255a02b2002c711217a0a546d981ff1b320a741648d6d050e00141118d84815f1c3c7c680791ca61de43da894b03ae03743b9879922ba0a5402190f300c602bc150829905d604fc74880df021a043c082822d1a864a5c6eb410f9b2a05a468c410d9ace05a46894105845a194c6e792971a7d037e6e48d8d0ca636ea057c07903ae037472987790f6a08043ba87811c0e160caae804321e6037c05786951b91037e0eb80dd1ca61de43da915d008643cc1e9880b0fe220243e880790eea1e044a5955d0ee621348428799079e037c71d86a70d361c3c386833320ce0a948f180b70b45037e353869b066226a405680df1b5a05a468f40df852a5062056cd710d2a361203cc00b03ae037472987790f6a08043ba87811c0e160caae906d0ee6213402190f3216e018c254807910760b44058870d0e1e168a046c1d701ba394c3bc87b504021dd43c08e070b0655748ae804321e60f3c14a808d057a0bac05682d1282e02ba058c3d3101a0dac0238128815f367c16540ad9ca61dd43c0955d0ef21ed44a58e070b060bac05680dd008602bc6cf8d9b1ef23fbc1c982c9121a3d5c75d86530a2a3dcc12c8f70815f0af41e78295282d02b66de8dc11eea3fbc34a82d11f4d023600581d701ba394c3bc87b50402252c3b9804322ba018c04b81fb023a2e0c09f84a9094a16547c6808d1f423e9c34a86531ced0236039817f0a2a3e5c14a80970a2e14542858db91f3e3bcc34a864f1cea0b7c822408b895e3a7a044c45508ce11a47678ee50a8a10ba043c6e1274902161d687e480d70e0c0cf8c970bd603ec2f98396808f1b348d9400da72a2ce2005c00d046e011c443800b04fe1b6c0a088e2801b08dc02388870016006438081ad207227ac29b85391406130c4e1400b917a011c454888710121fbc11b810d001602c405686dd1faa1bf4035839527d24e6c333800d0c3e021419791d524a642d43d1885520e2171406f859e801b011c3f7800d001602c405680af0cde21c484d87bf04c642d41974085846e011c443940b11b901ae11b8047110e) (ReplayFast.packedGroup 6 0x1b6403f88851fae221c3f1801921924da49f0804d020a09043e7421987221d6a0e2c593038907fe928900083e741eca4492cb2a0a39520f7c31b20b907b651d91a514bd06063778677130a0602089c5390225079e607874310dd0766aa5806f058e27420b9c17302de08620b9c1730431072e81f817e83730b6445141b3878a054487641ad8cce3502057c1e1015d069652a8a4114ee52bc55d4193a81a06e20c0c7490f9a1a620bfc2a9147505be0b78179840e06520b7c0d90301053e6948172828b17ac340828d235e388c93f40dda7d24e6c2548395060e20343f5876f07a60f54a0d901d01ca075c06e4059803201620a1c383078105065b6858b0a06314c5c2413f8b760ea43a2413da82e1a6209ac383033e203c2c58444824b01fc44380190d9221bc453870f154d044e29d8a9680ff044c03f81350986049209ac07f00321c04299813482530c541da826d190d049613f86db00321c048688c610a7240e464d411386c601fe089903900fd048e65580a9161101fe00c87010a6609fc36d86d721a21be45b38849029a064c226902903b24fb445f86b509b60d1c85f8c43018a10ec03f8be716f611ea089c0190e0214cc13f86db028a081c43e903902262a5c29c8143073627f411a411390fa081c0a280190e0214cc13f86db21a214dc29d89550736279411a4111821a2f7a087c54f15aa00640878a5f0c8a2b3a087cacd11f616b456b883d159d04365688b1e80b306cc34d86a720c9002e00580588213002c8ce41058016143a080c00b029d03e6005907e81d7002c4cb40dd80163d4205bc00b1d3502d600593128163002c1a240af801641da00bc00b002d02b600587908157002c89d409780161e22047c00b2155023600590cc8113002c841407980163fa2021c4db089216c42934013898605aa000c001002601e434a8043094a1284044851502d2194c7b882951ebe39d414b955b1e4902260b491aa80871284252804301123e847c1849d011a023c74080a3012e3c3a051c1e718b1023e16f8651012603b4662914503da3c3c77c9167011d023614a91af1ed60a6414b8e811e5e015c336408981560a540448dab0ca6364c3e382991aca556c6774089894a1284021851d01121a2c25284a10086194c2c991ef011a03b46a4834f0a5d023614a822f1cc5022625284a1008619ec0a58439012a08d203cc013000202242548fa7016a05840ad8f1322ca3a72027c40508121902009c4a9002602b477240138942004c76d8295093a164c76884a10d2a02347604013894a004c03c86951d7d004e14a8675087211bc34a80a31d85000600083cf0942129425480b7093a0a5400980891f923e9c7e18405009e403428e80dd1d3a02c41e784050872403428e80dd1d3a545c28e900d1bd608e4057833f1a0a058486c81131e263e1c1e88fb6815f3cd430c8f55043e098c84287731ca602ba06ec0951bd60a54084955719820374742404f895202247d3815b009d037679a82a1053a3e1c0ff8f6e809f02242548fa7052a3a7402780b1aab63a1400280af82c23c4a027c4a901123a740558455094a3f0c2358fbb008201dc3bd886b1f9637b414a8f350c02013c7c382a10546192c3268e850db648b4a3291610a3a13bc2158a98809f12a42528fc308d63eec7e58f350c0202ac22a804100ee1dcc84284a11f9202541e7849d0b2603e483d804f2556185c3a3851f18be3edc1ca8ab4811312a4252851502d23e7a009c001094a12a47728ed908de004c04440ad894a12a476c846f1d9612740bd81750a923a9474380051cbe03b426440899dce00e49168088802712942548ed909423b842378439079e0a540098ec501f2013ca8b4013852a556c72f82990ea23ae2000c4a1094a0a542c986950002004c7618edb0147194c75b8299052e3974aad8eaa8027004c76086530279004e24e829500263b44046c08d1cb62bfc766846f1dbe119c01c408d88de349c14a82a105323aa475a822d0126194478480a300be0232051cfa50cea0c92046c3fd201a3172009c01300f301e43298eb280f30a5414c82971cb2556c753401388de10148f5900d0c6a566a000c695094212940008079235602bc32980130a2a39d2009c09502c603b48aa851500263c1203cc2951f42194c73b955b1e4d000634a84a1093a05a40008f8300f23dac04982df011a03dc0768f0f1d02025e002808f82b63a62046d155228a51f47d9407985323a0404780ed22aa3ecc1e881611e1d000625284a1008602ac05b8295012a00047c2808d01da2bfc8b0955b22aa3df400f86531e3e3db42338f5923e208843b98079021a3cea046c0011cde056c746800502c23c0a03cd0bd210a0a1c1c69066800301e432980ab011a0a5c04b8e63079e05840ad80011cc21dcc1e88e7d05ca07cc84891871cd1025e04a829501da556c8aa8f6d02c23bf2046c0951cd603b48aa81610d0901e63298097053201e40ad8e6c80f305840028f0080873ef47bf80431cfe0a643298f6880870a548b080570ca63cb414b8f6880270f447d683d1052a004c73d916100ae194c79482971ec9004e14c86531ec90016002801308aa02b403c81d701ba394c3bc87b5040216fc4a5915d008643cc1e7829510760af417580a3024a3de472084ad1f5211847cf4005800a394c3ba87812aba075c06e87790f6a)) (q (ReplayFast.packedGroup 6 0x1a6426184c508de002c0368cd5197e33340318cc706aa0cb472740638082335c2a58005003e1c6c34c846f00c626e41718a070469018e23580048083000425c800508aa007c390871b00161314261846b0d3201b40208dcb1b463494ac580e30a96386403e8d7b0ef60b8c3ef8aef20223542020c00b000a007c0318d1d0e42000425c84c509861c6c34c806d1b42010422a807b0ee61e6484280731ade47dc0088d3280e7001400f8db10a96002c68e871b0d32131400082e3046a022c0838d37232e3f7a031c0410e42000425c8005098a130c00f871b0d3201b422a80e300c601da036c73f05ca061a031c77b0fbe1dcc3cc80e30016018c039806d05e101ce00f871b000a1a6417184c50016000416182bf1baa348c6c7854b1fbe022c19590891a7501b600f871b000a1a64171846b08de26e4262800109720a5498180010d6e1c8ca87835080c71f7c00f871b0d320014262800100c636046bc854b202201b46a340638082001422a801f0da62ac414a8063005a006c12b801480c71f7c07182c105e60f3c35b86b106aa007c38d8699000a1314000806320223864688806d83d60cda031c6d100bb0d746da4055a76a0292005c5210001001635880050a661ad400080390296117c005852d08d20172005c0ef0a4234240ad8db8800b001466a80550072224c04c40058da61b54002800b00aa10bc6ed40558a1a0002005c03908ce0004002850d1bd1001601c86d30daa10bc0394001827a000401c80050016029c04e400b8002224a002c0010da61b54217800b0002015409e80050daa1b4c311400582f6354435886b50a9214c48cc817501da341c0028cea80ab000409e8def00721b4c36a8467085e3772000c00b027a007c38d84c500aa11bc2398699000236bc6ee8def240e1dec3ef8f33003e36bc0418dd32022058c6aa4001803e1c6c34c847308de14cc26284551e6604e404180011b4636946d083f7094a078c21e881921521e9c03180e101b6352c05181b5034e361c6808d3706c244e2031c1e300c6007c6ab80b11b0e0cfc658400180c6038c00084a501d6377c6ea91bf03c60b0c03640eb894a03ac6e591bf2262481a075c4a501c6078c161881a8003038c0318dd91bca373490381e3058642dc7908001011d015635886b50a4e1ac435a852b003e1c6c34c846b098a002c09e808300aa36bc6ee8def1ba6481c3bd87df202205846aa4083867a20ac8aa4055827a002c262801f0e361a6402a808302c2353a041c13d0016131400f871b0d32015409c845503c6020c02080f11b56038c1619081000203aa078c00b027203bc078408388d605846a8405588d6115400f80e100aa562c6d1854b22aa01f46e593370ef5015600f85671b5637a42a5920722aa1dec99b8dd0801704f400f871b02d236746e181571a9a020c262800b1b7e059c2358db70d32371402a854b0ef645543ef90111b69059e35886b50a4d002e262801f1b3a018c38d846f0d3237146dc854b094a45540058db4810705a409e808300721b4c36a85151b72116c0b340838072055c09e86d30daa36fc232845f1b6e36e4041818882af05a40b181570bfd05a635886b50a563ccc2378039027a56ac35886b50a563ccc23786d30daa059e2178db6827b1ac435a813d0a5604f4799846f0297007c38d86990cea335c36986d107ad026604c8cd6827b332c0b4815b093502c600f81e30162023c1618d6e81e303c40b6815b1a2103c667c816119e9034600f86d30e4608ac078405d8e421c8c38d8039014e034402e80ef2009036e00f80e301b63392099c723128d03f63108ab681e304b412840d18da61b54a33407380e6026409940a788d211946ef409d9bb6119c6f440998132385c668409988b21184667406d904202b200fc01f00da0d5c00f8dc50032027436986d104a2026200fc519003d01b6036809d04d61b441ae86d304a2357c50c80a70302536405283951b6901b635b806d05ae0b54643406d813a505a00fc6b328de01b435980d1003e03c4a7e8d7c81e3035495788991e65007e036815902ce0344036801f0d621adc36886b5048e149c9578803080e321c1ae85fe81a301b4078809d20f6052c06880d30d621c8c35a820b188e07dc799892b0475034603680f1013a052c06887210d621c8c35a8171259605f4295808b038d01b6036801f0da6027412886d10d2a2e1c55b94c51ab235a430f8d6a80db1acc34a957d00da53f42a686b30d621ad411a814b125614b42da84471c5101b603686d30da20f5c6c8408380ba457a036c09d0d6e007c64391e505ae267c1ab90f50da609440a6832b0e361ad409e806d0d8e50aa036c6d30da215340ba83d71b02335c6868d6919e234b407e806c803f027404181f305aa09c400f80350a9a1b4c36886d500720f5c21a8ddf19ae47ac22d8de481070b5435886b51f6203c400f802d010609d4181814d0fe61e541a641f385aa027413a92df04421acc1ab81f30cb9088635b914323ca49620f9c2d5205a43d439087230d6a0534a15914303e60cec133421f8722165c0598265043b11f461841038d9a165c081419b90de1c6445480dc820713344d240b78d961c643f5886f11521fbc36f85e51f324fa48bd839524c6452c7e981030cd619a405b409f813e0284628831503be495c0cd8fae843334ac0fd8218820b) (ReplayFast.packedGroup 6 0x64a03dd1d500e6109438e85eb01f648b42d98151235e08b4476407381fe01cc0ca80778e3a17ac07d80771ac6161a03bc001245a4f6c8018735127501ce91692150e9217ac07d91d5203601cc01887670e3a000401485eb087e05446348115078901ce01980310e3a16cc4764005801600142f580fb1fa2109c0d88518800b01144b085ef0009002e9a8800a80db0a3481883cb191e01a61728e2e805b1c34367802c80c7027c1b74027872209ea005c00b03022a9a005c06900160a540288aa2803f0c1c1ca945f0a6e13cc4a993f51e3a4ee408f81fd095202ba005c00100d22a94031801f00da413c013807300ee30744f78ba5193e2f941ca800b0696328481c825f191214dc08093b880ef009c036802914b901ce013806d00d22d440148b20804f01b40398027147101ce0318a6e80db01a40288b02804f007c526806915460c24610802704f21fe4a7b406980022a9400f8071209e288451c801f154a01c4ab7864900cf130c01c401f954a01fc448880d110a3f5c4468869110e1fdc00c832b0db2018c033801f00da2b7c4828ad31a564394026936903ae0b1407284a900d2025c3e487a7002208a40c7950c80db2a9403f8067003e01440369039110e1c34739945105f5007e000903900ce2a9403f88870e1a1b24a6d83ad00a2007c437406d910e1f8c0318c1d17ca2d4486483090081019e81c800100ce2a9400c807f00c601b48278073183a2ef45368c1b0c8a0f72039c06d00ce2a9403f88870e1a01cc03b8b2117a61bec5ed407786720e2455280190db20a347288c5080e700041c4904f154a00646448c9f17ca0ce429b828d18a23d3c096406d80ce01cc0364069872253dc1b386ab06260c440c787ad211e214c04480ab0cde01a4314407386be0e24552807f110e1fdc3f180190e52018c3648073024a079c2bc821880e7018c5528073183a1984601407380fe221c3fb87e300321b641c882190e3a298a036c067154a01fc4428fd7110e1fdc430801900c62d445958b4507221f641778b3c80cf000439481950b6648b4a92868f02a5018e0338aa500c606340074067954a2edc031c063245a05bc786406380021d845528b8700c62f944f981aa80c72d445528b87193e2a940b98aa70c7e3224085853711910186330870d0f820ac412e405d8002536a02ac6e1073234d443f872f09ea0cca028c5eb29e90106448880d110e1fdc93590e5041a53da016c0b70335007e63983db0cc62bca00ac0e50cde201442980ad016a019c197400b860e0e5436e87bd10ee2cdc2e2876f28d1001665895748003018c0008005002a1ad40b286b112560004002872300161b4c1288051241205c400f828b02ca039c4d081770406005435886b7136a0d5402a400b802a000423c800b000a000400f86d30e461b44020802d1aca0174a6282b3196201840bb835700da29da016c0ef0059010600a8471000100b6002802d008101766bf8de90d661ac43688de30c7a03f2020c00102fa0172016c533002a002c00280010e421b4c35887230e361b4435a816502e233ec8028ab30c02569c683401580024c2c000800502e2384400281770001002e002800102ee002c25e8181002a04cc02040158016005408e802d00aa0014000808102ca12f435886b7136a0d541718be101ad01b600f8dd11b560f446a9405580020204002816502fa007c391871b0da238f41ad8318805b005400585930302199c36980ef005a27ec33a858c805b00540778005000205f46f44015800a000439087230e36005401c817d02e2342c29c90050da61b5432486470cea325200ac015001612f40028001003e1c8435886b70e461c6c3688fc107e205940b880811c7a071ca3f835503e20b8c06b401588f20002005c0050016015401680010daa00e400a811300bb05c4685405580021c84391811d039a4c2c002802d800205f400086b10d6a41aa00ac17d0001002e00280010e421c6c0be85e0800b0004002847900021ac435a85ff02b2451a002cdc50072000436986d5000a36e422e84591b7e1ba46db4005800a000425d80f30991001636986d10daa130c01c8dc5085e36dc33a81ba8003002c0028001003e1c8438d8699255e130c262806c8017002c01686b70da20054643805c802b007c0058da1005a35e41608ccd01c6001422a83cf05e60e743ed400b800a000400f87210e361ad434c84c5001654dc2da83368017007c00284c30e361a6435b800b0e460ddc0168001002a3fd45fe83f100a90056002801f098a1b4c1de89a10029002e0008073000a002c261907880170004039856d0d62002c35a80770a5a068c0f88091000a0eec11a4077800a151c0398001030241e2039c07301220014000801f0e361a6426282df011501ce359865c80c7007c38d869880831c840488095018a453a016c06300820014262800b0d661ac438d86b5027e55b413b802d05c208d2031c0050986131400084af0016007c39086b10e361ad4031852d03ea54bc67040638a9a001202ac6d30da2275c0b589e88083007c38d869901be1c8400084af000a130c262806d05c6199c2c9801f0da61adc391871b0da203441ba82b30082152c00c8aef011653141a48d451a6235746ad8d6107a22f02020cd690da61b44a62818100a9002e00f8041000212e400287210d621adc38d86d10daa))) (q (q (ReplayFast.packedGroup 6 0x404abc9029019e0ddc2c984cb179a002a03ac07f110e20cc81c8213152e03fc07980750222002c22480390a7203ba079c0f3042640e454b8a3b010201fc44387e3042207ec07e40f381fe084c0a6903908a20444079853302264e0c2d78038822303fc1099039152e020403f8887106605340c083ad042207ec03a800b099a04442c9852901ce14cc01c80efa95a03ba088c31500fe22444068887108e157ca2e818b1852048c083d235266103fe0a6903903020844109820501fe040407980230252215a080c1810a66044c01c9029089a16f207fc21320722a5c51d808100fe221c3f182110302083c0fd806f01fb297c18b8711061203cc07584ed09ce1bec67b8a9081e7084c51d8a5f20722a5c040807f110e20cc3fb87e3003208440c083ad01de248c0798f8118e2301410c8c7a81e728ec3f18a5f02fe180c4c3406f804601ba077c21301f228ec0fd8205041e40e4108808101e601fc448880d029a06041d680ef184632ac18a84f307aa04741c583a3055e0dd492c9577001605ec4b7876d0b2655e207cc1fb042640e403f888f10b60eb42e740f3875a03cc54b40818422084c81c8181075a07ec1c18389010202a407880f31612060c57040f380fe223c42d85ce81e302a403f88870fc600640c086f90eba19fc69581cb0a6e0432040c07f1122203444387e303020eb4078808100fe223c42d85cf01dd03c65368dc707a903be6118183195503ae37c8ca70db6304c00c8181042e0e2c1578dc70a6e32ac6958a5e81cf11249c440d18eaa0342071cb47051206ba070c31501ba495c04f800b03163d6c81d8809100e211c7eb93f910e9037e367889681bb067c2c5828d00962394a7183df188d036e1c3807c81a30e2405340b78196002a000c001057502d60008fec803b000400e40b18002093a057c0010e8102b600083428157000426e40a780024d02052c0010ec1028e000904e813b000492d409980021a4a04bc0010fd1023e0008c4a81170004a7440898002400a041c0010e4d020629b81ca80df077c157404982f2003e81c8049007200ec324800f00de04740478081012e022a040c0710b7e1924868888511223f5c40680830102534c27e81a9072a4fa41628abf124a0f5425482ed03ae03e2041c0710b7e192429c883d01123c740d484a90105023e000808f0075025e0c080390c921b7437e88870fc645ec5a18b4f001a1da2037c06f01230004047d04f00e101be324806f01170204044c5390c9222cc209808927a902060c08b15174651b4564406f80e2084c0c086490dba1bf44438885112221843fb87ed101a022c03784152812553c30686ab011e0204005934516ca04441e9833111163f3a047c64917d101be32486dd0dfa224440688851fae221c41987f710c206040478417158a3e6c306800b268a024455e806f1639024630380dd15f1023e59d860715e1020e1ca86dd0dfa224440688850fda020c55e891d20e20f4c41280e505d603e2045c6490dba1bf444287ed1122060465b8bbb0f7614e404140899626181c56340818c9210542bf8440809340e401c803b001e29b420b853900e2012406580790c9210bc3b48c0d01961524a6883c519523eaa03cc6d90dba2de2024c03900761924007800b207206045368539158a20e444792ef256e2de201dd039001e00e40c0803b14da268c5ba8b2d185614e4183807713fe221c442811f02421f8c3fb88330fda01244f48bbf166e4ee45008953059e08940f08078809314e403b88851fae221c419808100922b8a03cc0791f0210340844079829201260df8c068077060401d8933162e2d6c5a483950a72509c9db93b91402221c448859303ae12a43fb880d29a6039416280f90b2e002c91d858b247206dc591403b830201e401d8383009201dc4438885112220cc3f68089173a2b2c0df8b90811320cc0c0808319322c340df8c80810727fc18386dd066a20349fa8f1d072a4ee44a994d309520b140eb80e51c1e023a024c00129d2044a01dc00100f206044f4803b0a6614e40898b9d19322bec5ef858f04260124384925a8093163c3f187f712d20f8c7e7871f052e386c2f0403b830227a403b8887110a22443f187f70fda20341f1940100920c8401d8baf07da2da201dc3d507a603940c086dd00762cdc19a81d3058207645ef8bed003e3c749dc84a901f101e60c08295071201e44f4808300ee221c44288910fc61fdc7eb87ed101a0f8c1e9823d05d20acc13c91a516d226245f680dd166e4ee412f8100810700040414079800201e4041d04f022501e614a818100ee221c44288911fae1fb44068081173a278464c830724c60374a6993e927ea4e6c80e81e104be19a40728078810320cc0258ca300160a34266889519022e446fd878d209901f6000923e80ef49144ce400f970e003c03b8173156901de01c80732072044c000803900e649144438833001e1d540228bf918ea2a5c44a800a80e70004807404580020e1c3aa8b812682002a002c00b000a011403984db00ed01ce00080450dde1c742f580fb0b6600c476e8117265101162f580450cae05442d9807323aa48b42f580450cb208b461c842505ba01ee2d985eb01f63a4c38f871d23aa1d546f08193034230fca878831250d011603d80730e3e1c742f580fb23aa48b426d80450eaa365c39d916f2032) (ReplayFast.packedGroup 6 0x30345948c0521920142009c00f047a006403f888710c2004402181810fc6000400989df168643241918bd90d42027c6288a1f1eb5004e006800f00220eb42fd89a1003201fc4438861047a010c447885b108e20cc3f180010712004c0bf8537009a4324191935d26f625e4182830d0616106c208811d002e423c2e7898f03f6002c2c5811b0e0a073446b8cb9055a31f2026c07f1122203458e8e3f15ba4394026926b0792002a009c0010712006403f888710c2010c14a835f062a004c51d827d0429004e18a80010712006403f888710c2010c448880d0fc60c8c9ae937b0d5a0c3418584170836104408e84ed00720e8c005945d0b3a165c4e681090a9a3b8a008c01900fe221c007823d05b6000454b815500fe221c3f180190302271459d8c6f21922f44628838b27860374005400f8002028c0c083ad0032003c4538a9f11c22a52007c00f0002265400681810cc20dfc0098011167628ec594853715ba164c0a04013800226540078661002501461ee8bb88027037452c400f830200044ca807f11121b2400588db001e2a54364807f1112236c0098a5f17aa2e02009c00d00222cec51d8b290a6e38fa008c00d00fe221c3f180190bf64324184804114d5003e0318000801b0634000c5fb170e0002001c57100150006028800d0152004c0008cfd0006297c0aa8ace80070034054800119fa0044007807f110a3f5c009800301521b2456187bb1476096c4374051800202b2006c4c3001e01fc00c80130002019c006860719fa0144001810f20720432001c7e30bf61b2418490c9008240e4001406781961bc405740039966000c43740518026014456d400f8bf6003a009c5fb110e01fc007c013001d01460c0800d0bf6015400080192ade33f437d903914d90046000807101522b8403f8cfd024e2b6a006d0390f7628d4000800d002229b441e806680231c3400086c900a22024405880d10de2224023807f163e004458a400d964e2d3c38884190b0a50244338b5d02620032028c069003201444538585157d01a62fd80558986003a028c001003201fc4538887110a16144308fd7021a24949b490e5009a34ac25482ed05d6075c261808d0072214c722866e800340e40008383011606042fd807101520eb400c8b011776229a000c3830002163c2c58051001500060008383013900060c08023070617ec028800b033e274c64b81ef006e0004227405180e20c5403f84e5075a06042aa8125196e09f465d40438cc20c9a010c555000a246200fd22d0b6606cc00ac06b00a100461ca86dd061e008400f87f12a960ccc7ff8011010e21fc27f82cf0ffa1fdc457880920a24394254801480231b7400f87f12a96222418792450042517c3648011072a1fc419987150aae15649a5934710e603941138e0920fa564200fc3950ff222ac00f836520a2155c0054021872a008400580430ff222ac1b2855720a1010e010800b061e1b7438a86c911121fc437e954b0c36187c4398559010d008618783950dba155400f88890fe21bf4aa583330c3e4624043401f872a15e43fc88ab06ca556482889c1031609e42c986671cc9004618783952a960ccc00f90e507aa03941608e090f661ec43df87a704c61b9c0ea8011231e231200fc30f1012201c3fb8fd700a9000e57c8585160100061088001001e084c0b5903903020eb40fd800307060e244f48a49003e0f540e0880b00de222403b401f875a2cb45ba8c13180e29d4571400380060844000800f042605ac2a690390302083c10281fb003e1b0435c85f1176600844f480690b1654dc0218a6d18462cb45ba8c1310b20c1c4b38593119d01be2db8537177501a6000800f042605ac81c8181042227a42a6820f040a07ec00594ab00de0a7c021402184220004007854d0302008c679884f10ae0a3c0348374803f007c10886f90002003c109816b20720604107820503f600841e289e928de076c42b82890ea20d740218a191e45008600f82110302083c102802310ae0a3c0ed401f84220004007821302d640e40c0820f040a07ec06480d5191e1c4c005806f003e010c4f4814309060cdc32b401f800200840fd821320720844064820f01aa1c4c102800f02d6002c03780c903020eb4364804313d21d5c5288ab50c7233fa001c2110df20004007821302d640e40c081fb0d86136c005806f00ea0e2c4f4837506ba32c40018aa9059a294454c8a3d003e2ad203ad0390302003c0b583d51016222403b8605148a4c8a037c18114da01e461183591855010e007816b03020f54405888900ee1814991868903f10006108821320720604107820503f601fc0a68891101a020403a80f90a66044c29b803914da010c1ea83d90716371c17480a901d6000426d8e9500de035407395690c5d00060a686f7295614ac3ca858b00023382075ca6d0032060455f88ff1602041408640018dee0a24000406f840a084c81c814d00ea03e408082110a6e29b40fd818100fe2244406820f0102010c1ec82e907aa371c1c585330dee52ac74a92df260603c4134812c808740e45368113007214cc0a68181075a03ac0548043020201ba021c31500fe22444068887108e053437b81810f2a039c02184cb0b26002c2af945d0316041c58040eb862a40e45368113007214cc03f8887108e053400c8181075a326471a80eb0716)) (q (ReplayFast.packedGroup 6 0x1c344508c510032199c016872d01bd01be03780d380c60e0c068c03f051a0de2037c06f005200041c1870f0af60a3403a8661007e48a44508379060a19e433d8197048a010203bc063009a0342016c06f01aa00b403b40c381a6030c0648d8281c31b2c15a40dd8af615fc05340b78e1a1c3c05b8058807314d401c400b8ae6002a068c575001502fe2bb800a8163121400540a18332002a047c4870015022e2d3800a80e716c4005406d8b6a002a031c19f0015017e270800a80b7138c005404d8b16002a019c4db001500660c080098066199c004803f114100260518a3b0012160c056400980b200245ac8007013e02440518a3b009a002c000870d002603bc4378897115242c40af9039020a00643e0404d87221c34009857b20021a7c02640338066028c51d40338066002c2bd8007013e00245ac80590e1a004c132889707160e541c8872d011a3f940484033814628ec056858300b6001c04f800916b2000402c870d00260554019405b80b2004c34f86df021a04c4aaa8389207200e423e80b1015a022c41b8a3a8067016c4a14009805200242aa80ef0712162c48c8007142248b471385eb000a475402f8033011e0d72004c009015a002c2bf809100b21c3400993b30116133400380d9013e28ec1c89001009b087c010c6df0219004e03180130002198405640138302016404f80ef032a004c06c922d147602b4332804d0712308401480531c4e09e487c8091021a0e44036800b0b1600840ce950a80db390c45487f72ab220c40464063800e013433280ac80b722a41c5839127d20244628808c80af042c3e0404b9476297c81f87e4807f40e4003805700960e047ae80dd051a012c1c082b305ee0ae47ae8007007e018c0508703079653642978c5a8097001c0258057877202fa025c28d01460e2c02585b30289012e003804b2a2e04341c080012422179402b86610152029c03a80cf0dbe037400581030b2e0c14070806c8097012c07e4057aa2e043400085e5047a0eb402b81070f81015ea8b810d000208f402b85e5075a04143e04057aa2e04342f2823d075a001c06f87c11fae0404721804b001501064ae8058807f0c7427440258cc20002003c073000e0e1417e816f0eaa084410d813b183e03b4674828b2566484c01f400780a20bf41c2807d000e33740de80730082021a003c0570512045c17e8755055a034402d80070049045e4cc823481a3015c156816f06a5015e1c282fd02de0adc159805701a20952020c16f000219841ab86cb05fa1d54318810d00821a3410d80d10dc602041c59001001504560ce800a80130e2400441138dbe390c0e188a880030004559411180020692087c0011c3d04360008ab682170004a62410980022c42083c001189d041600082f48203000464840ff8002239a07ec001194903ee0008f9281f3000458540f38002305a078c00113b903be000893c81d700044f340e78002269a06ac001184d033e0008c6c819700045ca40af80022bda056c001168102a60008c0a814f000463c409f80022cba048c001164902360008b18811700045a6408780022ab2040c001157501fe0008b0680f70004572407980022c3a03bc001175901d60008c8480e300045f7406f800232ba035c001176901a60008c9c80cf00045eb406580022b5202cc00116bd01560008a6480a30004549404d80022b02024c001145101160008a408087000453b40418002295201dc0011539007e26a800a803308f41c480a70b16314c2818017970a038a008c0290b660052007ccb104e6289ca9e400d8be203ec2d992eb2aaa0ffc9c29517045a00dc33a82071c960a2405c8ff100f60542004d11b0025000600680010b660054004400d801200a4000c001001e00440048383001a00045478583248a223c42d80170016162c0cf94952772172c00c838b03f629cc1bc81c921f2042a00cc0170016004492288851fae002400093b927360e2c0678a50802f00445c0800c802300340008540801f060455a40098012000481c8181156a003c530800d153214dc3bb823d248a0c24085804114e500260c08195245a08f400685bf00220eb40c0800f0df2005c299853714b62a7c3f294eb1ce200640b7800906ba007c4698e26803f04ac0a38184802f48b411e8011001a16fc1d6800f002e1c0444387e31066432452d83230d5a49b42784017a45a08f40c0800f00320464142867517664d7a008c423245a08f4007804900fe221c3f190c91186004a007c00f002222e4009c14f025d00460008a3c801f000451e8181148600342df8b3f248a222451b8a2f14ce0eb43648763146a48b492288851fae00343328a13008a092c12685eb00ca28c400581c526d100360068001001e004451e801314e6000446f807f110e1f8c02e8a6121920c2402085ad1569004e008800f00e62e1a008c0d9001f003c51180011552003451d807f110e1f8c9168a8d047a19940bf832900b2047409a8aa0801f0004554800d00fe221c3f1922d047a00a40bf400d801e0034000801103222aa2008c0d900a9003e006815d170d0036006800f01b229c2007c00f001a081c06c922d00522abc51d8a4f047a3bc4142400f801a081c00f400d800200ec2618aa8800340e40008091001a028c000400d803201fc4438861001e08f400687e30302000400880430026) (q (ReplayFast.packedGroup 6 0x3c02a400b801e01c2002c00514da00340544005807601140c08011000600141c480a3075a002c006c40b08324754000400b81f601d40138066800b00442058003000a475400092890986000c1d6804a800b00442c0840b000a1f9402a4005847a185c085400380060014332818101f2004c03c85eb002205742f9861300ca01eca8b893b047a06b40864005800603e42f5818100ea02bc009801102ba184c08780a9047a007a001c019001a002c001800500cd002e07885b30049000e003800d0016000c00280a880170e24049801b00564774617804d0131000e006800b009a000c05a400b802a0e24006800a800b013405a80070cc200042f58179003a0014711835d022a0772005c04d016a001c0058661000217ac0bc80051c46025c1ae400b806608f40c0807501961bdc044801320662bb413c82e9184204b2001c033000601cc036801680070134001800b0162028400b4015871a0e240c0800d0026005400092110cc201d402680b500661e2c2c98003001602c40c580a111062e1411e80e2802b0cac0c08007003248b4142823d0cce0442006c007003201540c0800d00ea01a43308001002647549168389081608f400a8c210dda09e4156811d27ca4892006c00d0032033c07580f30cc2000400980d900a648b454b810d047a490c721400d801a0084330800101b2008a010c0a3014d00360098309001a000433080a9072200a40869555026211f49448039106900361c4800d07160e440a880e7002a05e4713922d24a646bc09582ad0cf219ec32f400d899a1c5c00681130219007e819829b15d9007635f805b1c461002004c0590b0a004c00e805d0012250c333858f002602dc04e80db013e3c6c7f740098012016436f86e1021a1bd4046401d803a029404f401d8722017404840158302007c00a8661000217ac2d98011009a1c740bc86130c2212fc05e823d0182199c8768e27205e11cc00e8110802b007c05480750026008400a40298dbe179408140218022019c1c8804d0b22033c266858f014e1c5c38e81130172043200fc04d0b224ecc01481810022042404085790e6200843878579112e3f5c398869f003d00a62c7804d0e1e16440c080810b2e2a5c3668579014e004452f8023112e42c406a83910e4a28ec0f6836b04f61f9414b807e804703543308665000201fc9168c211fba28ea00fc579016608743994015800200543308050802b003c02280550af2003c0c087e5021604243758042802300640c0805f002a003e01f83830002017400f8023030200a4387800f0b2200444fa8a3a8023198c09b870f0b2227d4365870f00b202b42cb82fe801f0064014870f0302017400f803f0002198c01d8011001e015c38786630d961aac018802e801f00ec0078001020a106401680a880631c3c440884b00ed00be331805904860102011c023030200a402f8031005e1af418a8c3f0be2545caaa8675051e1014a25402f804600a40c0805f006202aa011c10d00ba007c007803f0002198c36583830302008c014870f1102212c018802f0076133404086df12260044385830503fd004602e800f000200fc06a8011147500c601880350bf200da017c05d003e000401f800f00521c3c0118b9b0bee00f40178a3a807b0a042c88504805f017400f8001007e003c014870f05f622a402c8e4325ee012200fc3ad003203740e7801e801f1eac00786f30be2545caaa8675005232c402780cd01864f8a007c05d20720eb410887ab007e000433186cb07060434007818100fa00bc01e80290e1e021c0358061008a02042cb892f0c3e0a4a030c00100ba043481c8019007600a426680870e1e060401e800f075a042c1288efb00c2018a035c75507060a3c0dc83a505f20b9a031cc37135603fc7a64061807e198c1c1854d1e2e0184182891280c3171478c950f046901260468395013d00de01b8291185e197425b80cc807f0064024401f8706018c00f8cd90b220e0c031803f03de27b4074402d803217ec07c80290e1e15f400880af0832042c0704011805215f4016806107160042030c06f019601bc12184190302018403540778bc61a744d9406f8486198ca2d870f005100b61218663079e1b340c080290e1e15f417d889728b622a4422807700d60174037802c80ef198c36680290e1e15f442f87d5112e21141218383062a00448a580e1078607ec944811d00ee0dec0c580f50ac6164c23e865d0d7e50a203bc27906e2384c6764011862a00a42be86cd0e1e0e0c1bb8375031609e400880010cc6090c0708b7d112e217c07a84190836104417688450faa158c67684a11da6026a037c70f0b2e4f44132821d16e500a6031802880bf00bc01140298302013401480950176031406380c9004601dc0528ce080530e0c026808300be00a40f7803f00de1b0c02d837706f600dc16e820880df0e0c026803f03de002c2ec806e80530134045802880bf01340c0808f00be02c403b80bf097a395a047c383051e0dec1bc86c107d5017e026803f070607bc02f806f889e079401b405f809a017c03b81eb229d017e026838301ee035c13781e90b8e002a01fc05f011e02fa00cc18101460062014c03300150066069838301a2062c0378019014e165c01f834b11e62284628810d08fa199c01e88ad0ac1006601480010cc20374003803f00de) (ReplayFast.packedGroup 3 0x4d4481c8001000e000c0ae8250800748b40008007002201540228003021602140528001808a00040048005075a000c3f2823d245a042a004c01100a90016002801900a90016001804300020eb40c0801901f60e24084827a800300ec9d98001015a0604004400181b2010c0028181000600343f387e10fd621947eb90b10002002c3868047001e019a000c0d900021c4402380a3002602bc12182528027060403a400d83020204021800d0006036400087110b7e432412180150146004a00ac309101a1ff493590e52a3a53dc07281d1057e0bc43ee82008027011c057400d81b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33337 : (runProg 6 (evenMask 217) (s33337,get4 s33337 0) p33337).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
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
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h64 h76 h78 h84 h90 h102 h104 h107 h116 h117 h118 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33337 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3609,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z780 u12 12) u14 14),Z4670,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R u65 Z1694 65),(R Z5598 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,Z6745,Z2576,Z2576⟩⟩,⟨⟨(R u76 Z185 76),Z3850,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1044,(R (R Z5132 u20 20) u84 84),Z1044,Z1044⟩,⟨(R Z1897 u53 53),(R Z5742 u102 102),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 Z2858 120),Z7023,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u1 Z395 1),Z4215,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u120 Z1228 120),Z5276,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2185,Z6126,Z2185,Z2185⟩,⟨(R (R Z3097 u28 28) u64 64),Z7430,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),Z4384,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u126 Z1535 126),Z5447,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2360 62),(R Z6442 u116 116),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3373,(R Z7716 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3651,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),(R (R Z5065 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1736,Z5631,Z1736,Z1736⟩,⟨Z2623,(R (R Z6846 u28 28) u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u78 Z290 78),Z3878,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1088,(R (R Z5165 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z5823,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),(R Z7172 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z460,(R (R Z4271 u90 90) u102 102),Z460,Z460⟩,⟨Z1296,(R Z5332 u90 90),Z1296,Z1296⟩,⟨(R u107 Z2233 107),(R Z6194 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3205 126),(R Z7520 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z644,Z4444,Z644,Z644⟩,⟨Z1579,Z5471,Z1579,Z1579⟩,⟨(R Z2426 u43 43),Z6498,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3428,(R Z7755 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3729,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z873,(R (R (R Z5086 u20 20) u84 84) u90 90),Z873,Z873⟩,⟨(R Z1789 u43 43),Z5665,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2665,Z6888,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4135 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R Z5206 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5966,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u121 Z2962 121),Z7242,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4311 u90 90),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1376,(R (R Z5371 u90 90) u102 102),Z1376,Z1376⟩,⟨(R u107 Z2269 107),Z6278,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3258 u125 125),(R Z7590 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u78 Z696 78),Z4510,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1598,Z5519,Z1598,Z1598⟩,⟨Z2455,(R Z6555 u28 28),Z2455,Z2455⟩,⟨Z3503,(R Z7828 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z88,Z3776,Z88,Z88⟩,⟨(R Z938 u20 20),(R (R Z5109 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1828,Z5701,Z1828,Z1828⟩,⟨(R u62 Z2789 62),Z6942,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4170 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),Z5240,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),Z6042,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3031 57),Z7282,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z578 76),Z4344,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1461,Z5419,Z1461,Z1461⟩,⟨Z2319,Z6366,Z2319,Z2319⟩,⟨Z3322,(R Z7648 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z723 7),Z4565,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1638,Z5549,Z1638,Z1638⟩,⟨Z2503,Z6626,Z2503,Z2503⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3615,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u78 Z788 78),Z4688,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u65 Z1704 65),(R Z5603 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2584,(R Z6777 u116 116),Z2584,Z2584⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3860,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1053 117),(R (R (R Z5138 u20 20) u84 84) u102 102),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1919 u102 102),Z5762,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u117 Z2863 117),(R Z7097 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4224,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),Z5297,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2217 107),Z6142,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R Z3121 u116 116),(R (R Z7451 u28 28) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u76 Z598 76),Z4397,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5453,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u126 Z2380 126),Z6451,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3384,(R Z7734 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3672,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z828 1),(R (R Z5071 u20 20) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1752,Z5637,Z1752,Z1752⟩,⟨Z2637,(R Z6861 u116 116),Z2637,Z2637⟩⟩,⟨⟨(R u7 Z305 7),Z3882,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1103,(R (R Z5172 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z5841,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),Z7209,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z466 u12 12) u14 14),(R Z4275 u90 90),(R (R Z466 u12 12) u14 14),(R (R Z466 u12 12) u14 14)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5341 u90 90) u102 102),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2237 107),Z6218,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3211,Z7532,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z681 78),Z4466,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1583,Z5488,Z1583,Z1583⟩,⟨Z2431,Z6511,Z2431,Z2431⟩,⟨Z3445,(R (R Z7768 u28 28) u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z888 u20 20),(R (R (R Z5091 u20 20) u84 84) u102 102),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u107 Z1796 107),Z5671,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2680,Z6892,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4142 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),Z5212,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5982,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7255 u28 28) u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z525 76),Z4318,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1384,(R Z5376 u90 90),Z1384,Z1384⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6302,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R (R Z7595 u28 28) u116 116),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4523 u102 102),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1603,Z5525,Z1603,Z1603⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6567 u28 28),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3519,Z7839,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3789,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z954,(R (R Z5115 u20 20) u84 84),Z954,Z954⟩,⟨Z1838,(R Z5711 u102 102),Z1838,Z1838⟩,⟨Z2842,Z6967,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4183 u20 20) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,Z5248,Z1182,Z1182⟩,⟨Z2145,Z6066,Z2145,Z2145⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7303,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u76 Z582 76),Z4350,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1472 u30 30),Z5425,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2330,(R Z6394 u116 116),Z2330,Z2330⟩,⟨Z3328,Z7669,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z739 71),Z4586,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1643,Z5566,Z1643,Z1643⟩,⟨(R u121 Z2535 121),(R Z6694 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3632,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u78 (R u76 Z796 76) 78),Z4730,(R u78 (R u76 Z796 76) 78),(R u78 (R u76 Z796 76) 78)⟩,⟨Z1720,Z5610,Z1720,Z1720⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6816 u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3864,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1067 117),(R (R (R Z5143 u20 20) u84 84) u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1934,Z5772,Z1934,Z1934⟩,⟨(R u120 (R u104 Z2912 104) 120),(R Z7150 u116 116),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4234,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1253 57),(R Z5315 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u107 Z2222 107),Z6174,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7484 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z624 u14 14),Z4418,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1557,(R Z5458 u102 102),Z1557,Z1557⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6462,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3390,(R Z7741 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1760 u102 102),(R Z5653 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2655,Z6878,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4123 u20 20) u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1114,(R (R Z5178 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5855,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2949 121),Z7227,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u78 (R u76 Z477 76) 78),(R Z4288 u90 90),(R u78 (R u76 Z477 76) 78),(R u78 (R u76 Z477 76) 78)⟩,⟨(R Z1363 u28 28),(R Z5353 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2241 107),Z6238,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3234 u64 64),Z7561,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z686 78),Z4476,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1588,Z5501,Z1588,Z1588⟩,⟨(R u107 Z2438 107),(R Z6526 u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3470,(R Z7780 u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3754,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5096 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u107 Z1808 107),Z5685,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u117 Z2758 117),Z6897,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4151 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),Z5225,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2093 57),Z6002,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7272,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4327 u102 102),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1391,(R Z5391 u90 90),Z1391,Z1391⟩,⟨(R u76 Z2283 76),Z6318,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 Z3303 126),(R Z7616 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4528 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1614,(R Z5532 u102 102),Z1614,Z1614⟩,⟨(R u104 Z2482 104),Z6586,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3528⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3821,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z966 u84 84),(R (R Z5120 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1851 104),(R Z5725 u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z6990 u116 116),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4191 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5258 u102 102),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2157,(R Z6094 u116 116),Z2157,Z2157⟩,⟨(R u121 Z3057 121),Z7349,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z586 76),Z4367,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1487,Z5433,Z1487,Z1487⟩,⟨(R Z2342 u125 125),Z6407,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3341,(R Z7690 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z746 71),Z4627,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1656,(R Z5587 u102 102),Z1656,Z1656⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6713,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u78 Z800 78),(R (R Z5060 u20 20) u84 84),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1729,Z5616,Z1729,Z1729⟩,⟨Z2613,(R Z6837 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R Z268 u14 14),Z3874,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1079,(R (R Z5151 u20 20) u84 84),Z1079,Z1079⟩,⟨Z1949,Z5778,Z1949,Z1949⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z7159,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4260 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),(R Z5325 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2226 107),Z6187,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7498,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u78 Z629 78),Z4424,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1566,Z5465,Z1566,Z1566⟩,⟨Z2409,Z6491,Z2409,Z2409⟩,⟨Z3422,(R Z7750 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z35,Z3713,Z35,Z35⟩,⟨(R u65 Z854 65),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1764 u102 102),(R Z5658 u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2660 u116 116),Z6884,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4128 u20 20) u84 84) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1127 u118 118),(R (R Z5186 u20 20) u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2021 71),Z5923,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2955 121),Z7237,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z493,(R Z4294 u90 90),Z493,Z493⟩,⟨Z1369,(R Z5362 u90 90),Z1369,Z1369⟩,⟨Z2256,(R Z6254 u28 28),Z2256,Z2256⟩,⟨Z3245,(R Z7578 u28 28),Z3245,Z3245⟩⟩,⟨⟨(R u78 Z691 78),Z4490,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1592,(R Z5510 u102 102),Z1592,Z1592⟩,⟨(R u107 Z2444 107),(R Z6542 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3491,Z7812,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5104 u20 20) u84 84) u102 102),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1821,Z5691,Z1821,Z1821⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6910,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z334,(R (R Z4163 u20 20) u84 84),Z334,Z334⟩,⟨(R u71 Z1165 71),Z5235,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),Z6026,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3019 57),Z7277,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z574 76),Z4332,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u76 Z1430 76),(R Z5406 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2302,Z6350,Z2302,Z2302⟩,⟨Z3317,Z7639,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z716 7),(R Z4534 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5541 u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2490,Z6602,Z2490,Z2490⟩,Z3546⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3830,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1023,(R (R (R Z5127 u20 20) u84 84) u102 102),Z1023,Z1023⟩,⟨(R u104 Z1862 104),(R Z5736 u102 102),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R (R Z6999 u28 28) u116 116),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4199,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u120 Z1217 120),(R Z5267 u102 102),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2173,Z6110,Z2173,Z2173⟩,⟨Z3071,Z7384,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z590 76),(R Z4377 u102 102),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1497 u125 125),Z5442,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2348,Z6414,Z2348,Z2348⟩,⟨Z3355,(R Z7696 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z754,Z4650,Z754,Z754⟩,⟨(R u1 Z1666 1),Z5592,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6729 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3611,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z783 u12 12),Z4671,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1695 65),(R Z5600 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2579,(R Z6746 u116 116),Z2579,Z2579⟩⟩,⟨⟨(R Z190 u84 84),Z3854,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1046 u53 53),(R (R Z5133 u20 20) u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1909 117),(R Z5746 u102 102),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2859 120),(R Z7032 u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u1 Z396 1),Z4216,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1229 u84 84),Z5286,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2186,(R Z6130 u28 28),Z2186,Z2186⟩,⟨(R Z3118 u116 116),Z7440,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u76 Z595 76),Z4391,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5448,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u62 Z2362 62),Z6446,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3375,Z7719,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3661,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z823 1),(R (R Z5066 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1740,Z5632,Z1740,Z1740⟩,⟨Z2632,Z6852,Z2632,Z2632⟩⟩,⟨⟨(R Z296 u102 102),Z3879,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1089,(R (R Z5166 u20 20) u84 84),Z1089,Z1089⟩,⟨(R u7 Z1993 7),Z5827,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2942 57),Z7177,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R (R Z4272 u90 90) u102 102),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5334 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2234 107),Z6198,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3206 126),(R Z7522 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z651,Z4445,Z651,Z651⟩,⟨Z1580,Z5472,Z1580,Z1580⟩,⟨(R Z2427 u43 43),Z6502,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3430,(R (R Z7757 u28 28) u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3732,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z882,(R (R (R Z5087 u20 20) u84 84) u90 90),Z882,Z882⟩,⟨(R Z1790 u43 43),Z5666,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2668,Z6889,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4136 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),(R Z5207 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5970,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u121 Z2963 121),Z7244,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4314,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1378,(R (R Z5372 u90 90) u102 102),Z1378,Z1378⟩,⟨(R u107 Z2270 107),Z6291,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3259 u125 125),(R Z7591 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u78 Z699 78),Z4511,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1600,(R Z5521 u102 102),Z1600,Z1600⟩,⟨Z2458,(R Z6558 u28 28),Z2458,Z2458⟩,⟨Z3505,Z7829,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3778,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z940 u20 20),(R (R Z5110 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1832,Z5707,Z1832,Z1832⟩,⟨(R u62 Z2790 62),Z6955,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4171 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),Z5241,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z6046,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3033 57),(R Z7288 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z579 76),Z4346,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1469 u30 30),(R Z5420 u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2320,Z6370,Z2320,Z2320⟩,⟨Z3323,(R (R Z7650 u28 28) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z725 7),Z4567,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1639,Z5550,Z1639,Z1639⟩,⟨Z2507,Z6638,Z2507,Z2507⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3616,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z790 76),Z4690,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1712,(R Z5606 u102 102),Z1712,Z1712⟩,⟨Z2585,(R Z6791 u116 116),Z2585,Z2585⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3861,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1056 117),(R (R (R Z5140 u20 20) u84 84) u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1930,Z5763,Z1930,Z1930⟩,⟨(R u117 Z2864 117),Z7114,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4228,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),Z5301,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2219 107),Z6154,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R Z3123 u116 116),Z7470,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z599,Z4399,Z599,Z599⟩,⟨Z1553,(R Z5454 u102 102),Z1553,Z1553⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6454 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3385,(R Z7735 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3674,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),(R (R Z5072 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1753,Z5642,Z1753,Z1753⟩,⟨Z2638,Z6865,Z2638,Z2638⟩⟩,⟨⟨(R u7 Z306 7),Z3883,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1105,(R (R Z5173 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5842,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2946 57),Z7211,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u78 (R u76 Z467 76) 78),(R Z4276 u90 90),(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,⟨Z1341,(R Z5344 u90 90),Z1341,Z1341⟩,⟨(R u107 Z2238 107),Z6222,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3231,Z7535,Z3231,Z3231⟩⟩,⟨⟨(R u78 Z683 78),(R Z4472 u102 102),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1584,Z5489,Z1584,Z1584⟩,⟨(R u107 Z2432 107),Z6518,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3446,Z7772,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z897,(R (R Z5092 u20 20) u84 84),Z897,Z897⟩,⟨Z1797,Z5680,Z1797,Z1797⟩,⟨(R (R Z2689 u20 20) u56 56),Z6893,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4144 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),Z5216,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,(R Z5990 u28 28),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7256 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z4322,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨Z1385,(R Z5377 u90 90),Z1385,Z1385⟩,⟨(R u107 Z2276 107),Z6306,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 Z3293 126),(R Z7596 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4524 u102 102),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1604,Z5526,Z1604,Z1604⟩,⟨(R Z2477 u64 64),Z6570,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3521,(R Z7851 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3799,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,(R (R (R Z5116 u20 20) u84 84) u102 102),Z958,Z958⟩,⟨(R u104 Z1845 104),(R Z5712 u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2843,Z6978,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4184 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1184,Z5251,Z1184,Z1184⟩,⟨Z2149,Z6070,Z2149,Z2149⟩,⟨(R u121 Z3048 121),(R Z7322 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z583 76),Z4362,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1475,Z5429,Z1475,Z1475⟩,⟨Z2332,Z6398,Z2332,Z2332⟩,⟨Z3333,Z7674,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z740 71),Z4587,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1649,Z5570,Z1649,Z1649⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6698,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3633,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u78 (R u76 Z797 76) 78),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u78 (R u76 Z797 76) 78),(R u78 (R u76 Z797 76) 78)⟩,⟨Z1723,Z5611,Z1723,Z1723⟩,⟨(R (R Z2608 u116 116) u118 118),Z6825,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3866,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1070,(R (R (R Z5146 u20 20) u84 84) u102 102),Z1070,Z1070⟩,⟨Z1943,Z5773,Z1943,Z1943⟩,⟨(R u120 Z2913 120),Z7154,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4248,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1254 57),(R (R Z5316 u90 90) u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u107 Z2223 107),Z6179,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u62 Z3181 62),Z7485,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z625,Z4419,Z625,Z625⟩,⟨Z1558,(R Z5459 u102 102),Z1558,Z1558⟩,⟨Z2401,Z6478,Z2401,Z2401⟩,⟨Z3412,(R Z7745 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1761 u102 102),(R Z5655 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2656,(R Z6879 u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4124 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1124 u118 118),(R (R Z5181 u20 20) u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2016 71),Z5856,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2951 121),Z7231,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u78 (R u76 Z479 76) 78),(R Z4289 u90 90),(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,⟨(R Z1364 u28 28),(R Z5356 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2242,Z6242,Z2242,Z2242⟩,⟨(R Z3235 u64 64),(R Z7562 u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z687 78),Z4482,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1589,Z5502,Z1589,Z1589⟩,⟨(R u107 Z2439 107),Z6531,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3471,Z7783,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z913 u84 84),(R (R Z5097 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1814,Z5686,Z1814,Z1814⟩,⟨(R u117 Z2761 117),Z6898,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4152 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),Z5227,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6006,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7274,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4328 u102 102),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1392,(R Z5397 u90 90),Z1392,Z1392⟩,⟨(R u76 Z2288 76),Z6334,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7628 u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4530 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5534 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u104 Z2485 104),Z6590,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3530⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨(R Z967 u84 84),(R (R Z5121 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1855 104),(R Z5726 u102 102),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2850 u56 56),(R Z6992 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4192 u90 90),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5260 u102 102),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2159,Z6098,Z2159,Z2159⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7355 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u76 Z587 76),Z4370,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1490,Z5435,Z1490,Z1490⟩,⟨(R Z2344 u125 125),(R Z6409 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3351,(R Z7691 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z748 71),Z4628,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1658,Z5588,Z1658,Z1658⟩,⟨(R u121 Z2547 121),Z6723,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z803 76),(R (R Z5061 u20 20) u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1732,Z5625,Z1732,Z1732⟩,⟨Z2617,(R Z6840 u28 28),Z2617,Z2617⟩⟩,⟨⟨(R Z269 u14 14),Z3875,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1080,(R (R Z5152 u20 20) u84 84),Z1080,Z1080⟩,⟨(R Z1950 u40 40),Z5782,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u57 Z2938 57),(R Z7168 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z436,(R Z4266 u90 90),Z436,Z436⟩,⟨(R u121 Z1279 121),(R Z5328 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2228 107),Z6189,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3200 126),Z7508,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4428 u102 102),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1569,Z5466,Z1569,Z1569⟩,⟨Z2411,(R Z6493 u28 28),Z2411,Z2411⟩,⟨Z3424,(R Z7751 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,(R Z5661 u102 102),Z1765,Z1765⟩,⟨(R Z2661 u116 116),Z6885,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4130 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1128 u118 118),(R (R Z5192 u20 20) u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2022 71),Z5954,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2956 121),(R Z7238 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4306 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1372,(R (R Z5363 u90 90) u102 102),Z1372,Z1372⟩,⟨Z2259,Z6258,Z2259,Z2259⟩,⟨Z3246,Z7584,Z3246,Z3246⟩⟩,⟨⟨(R u78 Z692 78),Z4494,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1594,Z5511,Z1594,Z1594⟩,⟨(R u107 Z2446 107),(R Z6547 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3498,Z7814,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,(R (R Z5105 u20 20) u84 84),Z917,Z917⟩,⟨Z1822,Z5692,Z1822,Z1822⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6911,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4166 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),(R Z5236 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6030,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3020 57),Z7279,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z575 76),Z4339,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u76 Z1439 76),(R Z5407 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2310,Z6354,Z2310,Z2310⟩,⟨Z3318,(R Z7641 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z719 7),(R Z4546 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1633,Z5543,Z1633,Z1633⟩,⟨(R u104 Z2491 104),Z6614,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3547⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3833,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1024,(R (R Z5128 u20 20) u84 84),Z1024,Z1024⟩,⟨(R Z1868 u116 116),(R Z5737 u102 102),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7002,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨Z387,Z4200,Z387,Z387⟩,⟨Z1222,Z5271,Z1222,Z1222⟩,⟨Z2177,Z6114,Z2177,Z2177⟩,⟨(R Z3092 u64 64),Z7398,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4379 u102 102),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1498 u125 125),(R Z5443 u102 102),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 Z2351 62),Z6418,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3357,Z7701,Z3357,Z3357⟩⟩,⟨⟨Z758,Z4654,Z758,Z758⟩,⟨(R u1 Z1672 1),Z5593,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,Z6735,Z2560,Z2560⟩,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u78 (R u76 Z785 76) 78),Z4674,(R u78 (R u76 Z785 76) 78),(R u78 (R u76 Z785 76) 78)⟩,⟨(R u65 Z1698 65),(R Z5601 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2581,Z6757,Z2581,Z2581⟩⟩,⟨⟨Z194,Z3858,Z194,Z194⟩,⟨(R Z1047 u53 53),(R (R Z5136 u20 20) u84 84),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u117 Z1911 117),(R Z5752 u102 102),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 Z2860 120),Z7033,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4221,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,Z5292,Z1235,Z1235⟩,⟨Z2187,Z6134,Z2187,Z2187⟩,⟨(R Z3119 u116 116),(R Z7446 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u76 Z596 76),Z4392,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u126 Z1541 126),Z5449,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2365 62),Z6447,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3376,(R Z7728 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3663,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z825 1),(R (R Z5067 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1741,Z5633,Z1741,Z1741⟩,⟨Z2635,Z6856,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z302 7),Z3880,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1098 u30 30),(R (R Z5170 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1995 7),Z5837,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2943 57),Z7201,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z4273 u90 90),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5338 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2235 107),Z6202,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3209 126),(R Z7524 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u78 Z679 78),Z4462,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1581,Z5482,Z1581,Z1581⟩,⟨(R u107 Z2428 107),Z6506,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3441,(R (R Z7764 u28 28) u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z885 u20 20),(R (R Z5088 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1791 u43 43),Z5667,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2669,Z6890,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4138 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),Z5210,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5974,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7247,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z522 76),Z4315,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1379,(R Z5374 u90 90),Z1379,Z1379⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6294,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R Z3260 u125 125),(R Z7593 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4516 u102 102),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1601,Z5522,Z1601,Z1601⟩,⟨Z2461,(R (R Z6562 u28 28) u116 116),Z2461,Z2461⟩,⟨Z3506,(R Z7830 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3780,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z942 u20 20),(R (R Z5113 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1833,(R Z5709 u102 102),Z1833,Z1833⟩,⟨(R u62 Z2792 62),(R Z6957 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4172 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),Z5245,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z6058,Z2136,Z2136⟩,⟨(R Z3043 u43 43),Z7289,(R Z3043 u43 43),(R Z3043 u43 43)⟩⟩,⟨⟨(R u76 Z580 76),Z4347,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1470 u30 30),Z5421,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2323,Z6386,Z2323,Z2323⟩,⟨Z3325,Z7653,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z733 71),Z4572,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1640,Z5560,Z1640,Z1640⟩,⟨(R u57 Z2509 57),(R Z6646 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3619,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z791 76),Z4691,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1714,(R Z5607 u102 102),Z1714,Z1714⟩,⟨Z2586,(R Z6808 u28 28),Z2586,Z2586⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3862,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1058 117),(R (R (R Z5141 u20 20) u84 84) u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1931,Z5767,Z1931,Z1931⟩,⟨(R u117 Z2865 117),Z7124,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4230,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1245 57),Z5302,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2220 107),(R Z6162 u116 116),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7472 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z620 u14 14),Z4414,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1554,(R Z5456 u102 102),Z1554,Z1554⟩,⟨(R u126 Z2386 126),(R Z6455 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3386,(R Z7737 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3675,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z843 65),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1754,Z5646,Z1754,Z1754⟩,⟨Z2651,(R Z6867 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z308 7),Z3885,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1108,(R (R Z5176 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5846,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z2947 57),Z7216,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4283 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1358,(R Z5346 u90 90),Z1358,Z1358⟩,⟨(R u107 Z2239 107),(R Z6226 u116 116),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3232 u64 64),Z7548,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z684 78),Z4473,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1585,Z5492,Z1585,Z1585⟩,⟨(R u107 Z2433 107),Z6519,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3447,Z7776,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3750,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z909,(R (R Z5094 u20 20) u84 84),Z909,Z909⟩,⟨(R u107 Z1799 107),Z5681,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2692 u20 20) u56 56),Z6894,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4147 u20 20) u84 84) u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),Z5223,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),Z5994,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7266,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z4324,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1388,(R Z5380 u90 90),Z1388,Z1388⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z6310 u28 28),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u126 Z3294 126),(R Z7610 u116 116),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4525 u102 102),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1605,Z5530,Z1605,Z1605⟩,⟨(R (R Z2478 u40 40) u64 64),Z6574,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3522⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3800,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z961,(R (R Z5117 u20 20) u84 84),Z961,Z961⟩,⟨Z1848,(R Z5715 u102 102),Z1848,Z1848⟩,⟨(R (R Z2847 u53 53) u56 56),(R Z6980 u116 116),(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4186 u20 20) u84 84),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1196,Z5252,Z1196,Z1196⟩,⟨Z2151,Z6074,Z2151,Z2151⟩,⟨(R u121 Z3055 121),Z7339,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z584 76),Z4364,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1481,Z5431,Z1481,Z1481⟩,⟨Z2336,Z6399,Z2336,Z2336⟩,⟨Z3337,(R Z7683 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z742 71),Z4624,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1654,Z5576,Z1654,Z1654⟩,⟨(R u121 Z2541 121),Z6699,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3635,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u78 Z798 78),(R (R Z5058 u20 20) u84 84),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1724,Z5612,Z1724,Z1724⟩,⟨(R Z2611 u118 118),Z6832,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3868,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,(R (R (R Z5147 u20 20) u84 84) u102 102),Z1076,Z1076⟩,⟨(R Z1945 u40 40),Z5774,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z7155,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4255 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1274 121),(R Z5317 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2224 107),Z6182,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u62 Z3182 62),(R Z7491 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u78 Z626 78),Z4420,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1560,(R Z5462 u102 102),Z1560,Z1560⟩,⟨Z2403,Z6479,Z2403,Z2403⟩,⟨Z3413,(R (R Z7746 u28 28) u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3710,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),(R (R (R (R Z5077 u20 20) u84 84) u90 90) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1762,(R Z5656 u102 102),Z1762,Z1762⟩,⟨Z2658,Z6880,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4126 u20 20) u84 84) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1125 u118 118),(R (R Z5182 u20 20) u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2018 71),Z5891,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2952 121),Z7232,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4290 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1365 u28 28),(R Z5357 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2253,Z6246,Z2253,Z2253⟩,⟨Z3242,Z7563,Z3242,Z3242⟩⟩,⟨⟨(R u78 Z689 78),Z4484,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1590,Z5508,Z1590,Z1590⟩,⟨(R u107 Z2440 107),(R Z6534 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3472,(R Z7792 u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3757,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5100 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1818,Z5687,Z1818,Z1818⟩,⟨(R u117 Z2764 117),(R Z6899 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4159 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),Z5233,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z6014,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7275,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4330,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1393,(R Z5398 u90 90),Z1393,Z1393⟩,⟨Z2295,Z6338,Z2295,Z2295⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7629,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4531 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5535 u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u104 Z2488 104),(R Z6594 u116 116),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3531⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3824,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z968 u84 84),(R (R Z5122 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 Z1857 104),(R Z5732 u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z6994 u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4195,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1210,(R Z5261 u102 102),Z1210,Z1210⟩,⟨Z2161,Z6102,Z2161,Z2161⟩,⟨(R u121 Z3059 121),(R Z7358 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z588 76),Z4372,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1495 u125 125),Z5437,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2345 u125 125),(R Z6410 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3352,(R Z7693 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z749 71),Z4644,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1659,Z5590,Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z6724,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,(R (R (R Z5062 u20 20) u84 84) u102 102),Z811,Z811⟩,⟨Z1734,Z5626,Z1734,Z1734⟩,⟨Z2619,(R Z6841 u28 28),Z2619,Z2619⟩⟩,⟨⟨Z270,Z3876,Z270,Z270⟩,⟨Z1082,(R (R Z5155 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1977,Z5788,Z1977,Z1977⟩,⟨(R u57 Z2939 57),Z7169,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z440,(R (R Z4269 u90 90) u102 102),Z440,Z440⟩,⟨(R u121 Z1280 121),(R (R Z5329 u90 90) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2230 107),Z6190,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3202 126),(R Z7510 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u78 Z632 78),Z4430,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1574,Z5467,Z1574,Z1574⟩,⟨Z2417,(R Z6494 u28 28),Z2417,Z2417⟩,⟨Z3425,(R (R Z7752 u28 28) u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3725,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,(R (R (R Z5082 u20 20) u84 84) u90 90),Z864,Z864⟩,⟨(R Z1787 u43 43),(R Z5662 u102 102),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2663 u116 116),Z6886,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4131 u20 20) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1129,(R (R Z5197 u90 90) u102 102),Z1129,Z1129⟩,⟨(R u71 Z2023 71),Z5958,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),Z7240,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4308 u90 90),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1373,(R (R Z5365 u90 90) u102 102),Z1373,Z1373⟩,⟨(R (R Z2264 u12 12) u43 43),Z6270,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3247,(R Z7588 u28 28),Z3247,Z3247⟩⟩,⟨⟨(R u78 Z693 78),Z4506,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1595,Z5513,Z1595,Z1595⟩,⟨Z2451,(R Z6553 u28 28),Z2451,Z2451⟩,⟨Z3500,Z7819,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z932,(R (R Z5107 u20 20) u84 84),Z932,Z932⟩,⟨Z1826,Z5696,Z1826,Z1826⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6913,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4167 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),Z5237,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6034,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3022 57),Z7280,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z576 76),Z4340,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5411 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2316,Z6358,Z2316,Z2316⟩,⟨Z3319,(R Z7643 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z720 7),(R Z4548 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1635,Z5544,Z1635,Z1635⟩,⟨(R u104 Z2497 104),Z6618,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3548⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3835,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1025,(R (R Z5130 u20 20) u84 84),Z1025,Z1025⟩,⟨Z1871,(R Z5738 u102 102),Z1871,Z1871⟩,⟨(R u120 Z2856 120),Z7005,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4211 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1223 120),Z5272,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2180,Z6118,Z2180,Z2180⟩,⟨(R (R Z3093 u28 28) u64 64),Z7407,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4380 u102 102),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1499 u125 125),Z5444,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2354 62),Z6422,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3359,Z7708,Z3359,Z3359⟩⟩,⟨⟨Z778,Z4656,Z778,Z778⟩,⟨(R u65 Z1689 65),Z5596,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2564,Z6740,Z2564,Z2564⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3614,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u78 Z787 78),Z4686,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u65 Z1703 65),(R Z5602 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2582,(R Z6762 u116 116),Z2582,Z2582⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3859,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1049 u53 53),(R (R Z5137 u20 20) u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1914 117),Z5761,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2862 117),Z7052,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u1 Z404 1),Z4223,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1239 57),Z5296,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2188,Z6138,Z2188,Z2188⟩,⟨Z3120,(R Z7449 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u76 Z597 76),Z4396,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5452,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u126 Z2377 126),Z6450,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3382,Z7729,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3665,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z827 1),(R (R Z5068 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1746,Z5636,Z1746,Z1746⟩,⟨Z2636,Z6859,Z2636,Z2636⟩⟩,⟨⟨(R u7 Z304 7),Z3881,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1101 u30 30),(R (R Z5171 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1996 7),Z5838,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2944 57),Z7208,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4274 u90 90),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1312 u28 28),(R Z5339 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2236 107),Z6210,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7527 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u78 Z680 78),Z4464,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1582,Z5486,Z1582,Z1582⟩,⟨Z2429,Z6507,Z2429,Z2429⟩,⟨Z3443,(R Z7765 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z887 u20 20),(R (R Z5090 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u107 Z1793 107),Z5670,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2674,(R Z6891 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4139 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R Z5211 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5978,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z2965,(R Z7248 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z4316,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1381,(R Z5375 u90 90),Z1381,Z1381⟩,⟨(R u107 Z2273 107),Z6298,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3261 u125 125),(R Z7594 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u78 Z701 78),(R Z4521 u102 102),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1602,Z5524,Z1602,Z1602⟩,⟨Z2467,(R Z6566 u28 28),Z2467,Z2467⟩,⟨Z3517,(R Z7838 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3782,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,(R (R Z5114 u20 20) u84 84),Z943,Z943⟩,⟨Z1834,(R Z5710 u102 102),Z1834,Z1834⟩,⟨Z2825,(R Z6961 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4182 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1177,(R Z5247 u102 102),Z1177,Z1177⟩,⟨Z2140,(R Z6062 u28 28),Z2140,Z2140⟩,⟨(R u121 Z3045 121),(R Z7292 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z581 76),Z4348,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1471 u30 30),Z5423,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2325,Z6387,Z2325,Z2325⟩,⟨Z3326,Z7656,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z736 71),Z4584,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1642,Z5564,Z1642,Z1642⟩,⟨(R Z2530 u53 53),Z6650,(R Z2530 u53 53),(R Z2530 u53 53)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3620,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u78 (R u76 Z795 76) 78),Z4706,(R u78 (R u76 Z795 76) 78),(R u78 (R u76 Z795 76) 78)⟩,⟨Z1717,Z5609,Z1717,Z1717⟩,⟨Z2596,Z6814,Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3863,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1064 117),(R (R (R Z5142 u20 20) u84 84) u102 102),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1933,Z5768,Z1933,Z1933⟩,⟨(R u117 Z2866 117),Z7145,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4231,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),Z5312,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2221 107),Z6170,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7475,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z621 u14 14),Z4416,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1555,(R Z5457 u102 102),Z1555,Z1555⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6458,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3388,(R (R Z7739 u28 28) u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3677,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1759 u102 102),Z5652,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2652,(R Z6872 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z309 7),Z3886,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1113,(R (R Z5177 u20 20) u84 84),Z1113,Z1113⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5852,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z2948 57),(R Z7217 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4284 u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1362 u28 28),(R Z5350 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2240 107),Z6234,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3233 u64 64),Z7553,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z685 78),Z4474,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1586,Z5498,Z1586,Z1586⟩,⟨(R u107 Z2434 107),Z6522,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3469,Z7778,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3752,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5095 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z1805 107),Z5682,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u117 Z2757 117),Z6895,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4150 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),(R Z5224 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2091 57),Z5998,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7271,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z531,(R Z4326 u102 102),Z531,Z531⟩,⟨Z1390,(R Z5381 u90 90),Z1390,Z1390⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6314,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7614,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z705,(R Z4527 u102 102),Z705,Z705⟩,⟨Z1606,Z5531,Z1606,Z1606⟩,⟨(R (R Z2480 u40 40) u64 64),Z6579,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3525⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3818,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z964 u84 84),(R (R Z5119 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z1849 104),(R Z5716 u102 102),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R Z2848 u53 53) u56 56),Z6988,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4187 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1203 u20 20),Z5256,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2154,Z6086,Z2154,Z2154⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7346,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u76 Z585 76),Z4366,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1484,(R Z5432 u102 102),Z1484,Z1484⟩,⟨Z2339,Z6406,Z2339,Z2339⟩,⟨Z3339,Z7684,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z745 71),Z4625,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1655,Z5586,Z1655,Z1655⟩,⟨(R u121 Z2542 121),(R Z6702 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u78 Z799 78),(R (R Z5059 u20 20) u84 84),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1726,Z5615,Z1726,Z1726⟩,⟨(R (R Z2612 u116 116) u118 118),Z6835,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z247,Z3873,Z247,Z247⟩,⟨Z1077,(R (R Z5150 u20 20) u84 84),Z1077,Z1077⟩,⟨(R Z1948 u40 40),Z5777,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u120 (R u104 Z2924 104) 120),(R Z7156 u116 116),(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4259 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),(R Z5321 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2225 107),Z6186,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u62 Z3188 62),Z7497,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u78 Z628 78),Z4422,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1563,(R Z5463 u102 102),Z1563,Z1563⟩,⟨Z2404,Z6490,Z2404,Z2404⟩,⟨Z3415,(R Z7748 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3712,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1763 u102 102),(R Z5657 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2659,(R Z6883 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4127 u20 20) u84 84) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1126 u118 118),(R (R Z5185 u20 20) u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2019 71),(R Z5915 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),Z7234,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4291 u90 90),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1366 u28 28),(R Z5361 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2254,Z6250,Z2254,Z2254⟩,⟨Z3243,(R Z7568 u28 28),Z3243,Z3243⟩⟩,⟨⟨(R u78 Z690 78),Z4488,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1591,Z5509,Z1591,Z1591⟩,⟨Z2443,(R Z6538 u28 28),Z2443,Z2443⟩,⟨Z3489,Z7793,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z915 u90 90),(R (R Z5103 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1820,Z5688,Z1820,Z1820⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6900,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4162 u20 20) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),Z5234,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),(R Z6022 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3018,(R Z7276 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z573 76),Z4331,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u76 Z1426 76),(R Z5401 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2299,(R Z6342 u116 116),Z2299,Z2299⟩,⟨(R u126 Z3306 126),(R Z7633 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4532 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5540 u102 102),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u104 Z2489 104),Z6599,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3545⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3825,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z969,(R (R Z5125 u20 20) u84 84),Z969,Z969⟩,⟨Z1859,(R Z5733 u102 102),Z1859,Z1859⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z6997 u28 28),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4196,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u120 Z1212 120),(R Z5266 u102 102),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2162,Z6106,Z2162,Z2162⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7360 u28 28) u116 116),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u76 Z589 76),Z4374,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1496 u125 125),Z5441,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2346 u125 125),(R Z6411 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3353,(R (R Z7695 u28 28) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z751 71),Z4647,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1663 1),Z5591,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6727,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),(R (R Z5063 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1735,Z5630,Z1735,Z1735⟩,⟨Z2620,(R Z6845 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u78 Z287 78),Z3877,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1086,(R (R Z5156 u20 20) u84 84),Z1086,Z1086⟩,⟨(R u7 Z1990 7),Z5817,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),(R Z7170 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z450,(R (R Z4270 u90 90) u102 102),Z450,Z450⟩,⟨(R Z1282 u90 90),(R Z5330 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u107 Z2232 107),Z6191,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3203 126),Z7518,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u78 Z635 78),Z4432,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1578,Z5468,Z1578,Z1578⟩,⟨(R Z2423 u43 43),(R Z6495 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3427,(R Z7753 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3727,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z869,(R (R (R Z5083 u20 20) u84 84) u90 90),Z869,Z869⟩,⟨Z1788,Z5664,Z1788,Z1788⟩,⟨(R Z2664 u116 116),Z6887,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4134 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R Z5198 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5962,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u121 Z2961 121),Z7241,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4310 u90 90),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1375,(R (R Z5366 u90 90) u102 102),Z1375,Z1375⟩,⟨(R (R Z2266 u12 12) u43 43),Z6271,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3257,(R Z7589 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u78 Z695 78),Z4508,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1597,Z5515,Z1597,Z1597⟩,⟨Z2454,(R Z6554 u28 28),Z2454,Z2454⟩,⟨Z3501,Z7827,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z935,(R (R Z5108 u20 20) u84 84),Z935,Z935⟩,⟨Z1827,Z5697,Z1827,Z1827⟩,⟨(R (R u117 Z2771 117) u125 125),Z6916,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4168 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),Z5239,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6038,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3029 57),(R Z7281 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z577 76),Z4343,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1447,(R Z5417 u90 90),Z1447,Z1447⟩,⟨Z2318,(R Z6362 u28 28),Z2318,Z2318⟩,⟨Z3321,(R Z7645 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z722 7),(R Z4552 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1637,Z5545,Z1637,Z1637⟩,⟨(R u104 Z2498 104),(R Z6622 u116 116),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3550⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3837,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1028,(R (R Z5131 u20 20) u84 84),Z1028,Z1028⟩,⟨(R Z1894 u53 53),(R Z5741 u102 102),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u120 Z2857 120),Z7018,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4213,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1224 120),Z5275,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2183,Z6122,Z2183,Z2183⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7413 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z593 76),Z4383,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u126 Z1530 126),Z5446,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2356 62),Z6434,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3372,Z7714,Z3372,Z3372⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z4666,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R u65 Z1692 65),Z5597,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2573,Z6741,Z2573,Z2573⟩,Z3606⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33337 ok33337)
