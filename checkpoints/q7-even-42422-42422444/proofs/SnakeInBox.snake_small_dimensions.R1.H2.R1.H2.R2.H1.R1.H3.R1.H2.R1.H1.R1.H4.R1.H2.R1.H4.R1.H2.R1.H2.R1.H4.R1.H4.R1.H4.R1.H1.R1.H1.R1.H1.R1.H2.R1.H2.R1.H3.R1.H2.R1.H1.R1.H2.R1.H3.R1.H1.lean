import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s38711 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11543085063) (lf 855785095679164458) (lf 57349)) (node (lf 1351717) (lf 15033172058) (lf 1351717) (lf 1351717)) (node (lf 48933703852041) (lf 1103473177297993736) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407076245678) (lf 666607517547266056) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 9740205143287027277830) (lf 918834388870463542) (lf 1071984268219891786) (lf 9740205143287027277830)) (node (lf 385063) (lf 900822184887795764) (lf 385063) (lf 385063)) (node (lf 14027448519) (lf 137998775877654) (lf 14027448519) (lf 14027448519)) (node (lf 210014640652382) (lf 6051198665889813790732) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 139273) (lf 1026943869671735392) (lf 139273) (lf 139273)) (node (lf 105565532897432) (lf 1026920777310224438) (lf 105565532897432) (lf 105565532897432)) (node (lf 66526426865737) (lf 1130512369127571492) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309863) (lf 1044939577087213588) (lf 3309863) (lf 3309863))) (node (node (lf 101715094446217) (lf 112161729380396) (lf 101715094446217) (lf 101715094446217)) (node (lf 4765294659) (lf 109958277054536) (lf 4765294659) (lf 4765294659)) (node (lf 130307497435301) (lf 1130512371275055172) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211615) (lf 127554354970656) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1204357) (lf 14227767307) (lf 104465953390654) (lf 1204357)) (node (lf 10847144907794593103878) (lf 1116987273641361452) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1044949476249747592) (lf 137997836812296) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2056439) (lf 855758700152094728) (lf 2056439) (lf 2056439))) (node (node (lf 1269899) (lf 1116994971498381370) (lf 1269899) (lf 1269899)) (node (lf 4362461229) (lf 112156226453556) (lf 4362461229) (lf 4362461229)) (node (lf 123709085573325) (lf 134705744887830) (lf 123709085573325) (lf 123709085573325)) (node (lf 3416479) (lf 7305604284502109274124) (lf 3416479) (lf 3416479))) (node (node (lf 14161191059) (lf 774702702281457688) (lf 14161191059) (lf 14161191059)) (node (lf 105015911211163) (lf 7527172404258653405242) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765570287405265141786) (lf 1103490771497566246) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3391797) (lf 101165136347158) (lf 3391797) (lf 3391797))) (node (node (lf 837756402512576650) (lf 15435874356) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 55531042054213) (lf 1026932871938129996) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608413863) (lf 1130525565549002822) (lf 128108608413863) (lf 128108608413863)) (node (lf 3441009) (lf 108857557303328) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1409359877) (lf 819749699509993516) (lf 127557308973136) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 9150449846254446313516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 1130512367516958732) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147447) (lf 747672310840082440) (lf 8121147447) (lf 8121147447))) (node (node (lf 139275) (lf 105562176831552) (lf 139275) (lf 139275)) (node (lf 169328347856932) (lf 1117015860944044084) (lf 169328347856932) (lf 169328347856932)) (node (lf 14295916691) (lf 138004279803930) (lf 14295916691) (lf 14295916691)) (node (lf 3326221) (lf 1044928581433901068) (lf 3326221) (lf 3326221))) (node (node (lf 14295408773) (lf 7379562404179991855128) (lf 14295408773) (lf 14295408773)) (node (lf 35738356244511) (lf 8412616123096857378880) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510338129) (lf 1103490771766001706) (lf 6510338129) (lf 6510338129)) (node (lf 3440961) (lf 7231979443291280621590) (lf 3440961) (lf 3440961))) (node (node (lf 6375596059) (lf 12482986042) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289221) (lf 8412724220483030745172) (lf 117111747289221) (lf 117111747289221)) (node (lf 136904835899593) (lf 134705745363024) (lf 136904835899593) (lf 136904835899593)) (node (lf 3416479) (lf 7231979450987862016036) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074183301) (lf 94567328989228) (lf 1071984267414585406) (lf 11074183301)) (node (lf 3020201997) (lf 8486457131592242069548) (lf 3020201997) (lf 3020201997)) (node (lf 936861435992506508) (lf 138001058529300) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1153058410315284712) (lf 882780299661443080) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1302667) (lf 1008918475777507404) (lf 1302667) (lf 1302667)) (node (lf 135802102669479) (lf 7527172402059630149686) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967005383) (lf 138002668584992) (lf 14967005383) (lf 14967005383)) (node (lf 3326231) (lf 7010438369321756573716) (lf 3326231) (lf 3326231))) (node (node (lf 12282224791) (lf 8265096191712208519192) (lf 12282224791) (lf 12282224791)) (node (lf 864796144299327646) (lf 9150593972437638709312) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15369789635) (lf 138003608961118) (lf 15369789635) (lf 15369789635)) (node (lf 3244363) (lf 999881586957287446) (lf 3244363) (lf 3244363))) (node (node (lf 10625756967207516176400) (lf 123158724870216) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 13490512067) (lf 1026943867457142880) (lf 13490512067) (lf 13490512067)) (node (lf 1957999) (lf 630578716770140168) (lf 1957999) (lf 1957999)) (node (lf 774702708119928856) (lf 936849888703545382) (lf 774702708119928856) (lf 774702708119928856))))) (node (node (node (node (lf 548869) (lf 1105972) (lf 7453367404769078444074) (lf 548869)) (node (lf 10773132750418740527108) (lf 16643981402) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 110514274869385) (lf 138001058430984) (lf 110514274869385) (lf 110514274869385)) (node (lf 974947) (lf 6051207670890045292552) (lf 974947) (lf 974947))) (node (node (lf 110511187435657) (lf 100064886997046) (lf 1044957173300052048) (lf 110511187435657)) (node (lf 4228243499) (lf 105559156588596) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 1130494776001740822) (lf 14966972619) (lf 14966972619)) (node (lf 17249018081) (lf 7010429357724455305228) (lf 17249018081) (lf 17249018081))) (node (node (lf 663569) (lf 10200973336) (lf 663569) (lf 663569)) (node (lf 1116998273120780440) (lf 9150593966940080570422) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 53332287234073) (lf 1130525563267301412) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244331) (lf 7674737328758622568468) (lf 3244331) (lf 3244331))) (node (node (lf 101165338640520) (lf 125355869110316) (lf 101165338640520) (lf 101165338640520)) (node (lf 13624713411) (lf 9150593976835685220424) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 134703328460868) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391845) (lf 882798990016725024) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1204359) (lf 15301927012) (lf 107764488273988) (lf 1204359)) (node (lf 127005875298467) (lf 8264961094718503436332) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979607107) (lf 1103512759717183496) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056419) (lf 74772696530952) (lf 2056419) (lf 2056419))) (node (node (lf 9887652990688889487364) (lf 918839882200645643) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 532497) (lf 1117004865827602484) (lf 532497) (lf 532497)) (node (lf 123709085556881) (lf 1130493676758532122) (lf 123709085556881) (lf 123709085556881)) (node (lf 3383707) (lf 882782497342226444) (lf 3383707) (lf 3383707))) (node (node (lf 12013756563) (lf 774702704831594520) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150619963546) (lf 8412616119798322495546) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794709) (lf 1103496269055787046) (lf 794709) (lf 794709)) (node (lf 3359031) (lf 82469277925398) (lf 3359031) (lf 3359031))) (node (node (lf 10335977612) (lf 105565330604086) (lf 10335977612) (lf 10335977612)) (node (lf 97926681115941660810297348) (lf 8412724216084984234060) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805726941351) (lf 1130534361642156102) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391859) (lf 122052099637280) (lf 3391859) (lf 3391859)))) (node (node (node (lf 2483134469) (lf 864785690750451723) (lf 130857454469230) (lf 2483134469)) (node (lf 96218878664867) (lf 8265042159511796252716) (lf 96218878664867) (lf 96218878664867)) (node (lf 42336231399437) (lf 134705744805900) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040055) (lf 855785093397463048) (lf 2040055) (lf 2040055))) (node (node (lf 253963) (lf 954873077803057159) (lf 253963) (lf 253963)) (node (lf 169328347742228) (lf 837769592289312822) (lf 169328347742228) (lf 169328347742228)) (node (lf 5973385299) (lf 134701314785312) (lf 5973385299) (lf 5973385299)) (node (lf 3260687) (lf 7453340366678639755276) (lf 3260687) (lf 3260687))) (node (node (lf 84022336846697872777953286) (lf 8412580072309605793816) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228309039) (lf 8265060184905422045248) (lf 4228309039) (lf 4228309039)) (node (lf 6510288929) (lf 138000118513706) (lf 6510288929) (lf 6510288929)) (node (lf 3227973) (lf 1044939577221431318) (lf 3227973) (lf 3227973))) (node (node (lf 10671579287) (lf 136351925076026) (lf 10671579287) (lf 10671579287)) (node (lf 7822338331541218279556) (lf 9150611997831264501844) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1117020816129425608) (lf 134705073340504) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3441023) (lf 1044939578160955428) (lf 3441023) (lf 3441023)))) (node (node (node (lf 73735) (lf 105557411659787) (lf 909834882774548548) (lf 73735)) (node (lf 103915460059277) (lf 1026915279752085548) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 1130512368053829652) (lf 1695823) (lf 1695823)) (node (lf 2056379) (lf 7674737322161552801800) (lf 2056379) (lf 2056379))) (node (node (lf 1433735) (lf 112157300195339) (lf 1433735) (lf 1433735)) (node (lf 105015642742935) (lf 8412616117599299239990) (lf 105015642742935) (lf 105015642742935)) (node (lf 14966907031) (lf 138003608223776) (lf 14966907031) (lf 14966907031)) (node (lf 3277083) (lf 891794094777696276) (lf 3277083) (lf 3277083))) (node (node (lf 13745439023113) (lf 1008889885857890328) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581121) (lf 1116998268758081600) (lf 1581121) (lf 1581121)) (node (lf 1035953273856082082) (lf 1130511271360757822) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211601) (lf 909811792090497050) (lf 3211601) (lf 3211601))) (node (node (lf 2886000675) (lf 136352864600136) (lf 2886000675) (lf 2886000675)) (node (lf 15503843527) (lf 1103458883646619656) (lf 15503843527) (lf 15503843527)) (node (lf 7449960495) (lf 7305541231908302716936) (lf 7449960495) (lf 7449960495)) (node (lf 864774695634010123) (lf 1071957877524906022) (lf 864774695634010123) (lf 864774695634010123))))) (node (node (node (node (lf 286731) (lf 12885426187) (lf 1044946175633473578) (lf 286731)) (node (lf 125355869642914) (lf 15301689444) (lf 125355869642914) (lf 125355869642914)) (node (lf 128107132035269) (lf 1130511267736879112) (lf 128107132035269) (lf 128107132035269)) (node (lf 811059) (lf 7305586267904576503816) (lf 811059) (lf 811059))) (node (node (lf 900803497552822404) (lf 864793392096739386) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7449600047) (lf 918844280247222324) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 1130507970141470742) (lf 16040845519) (lf 16040845519)) (node (lf 3162371) (lf 7674512144379207122956) (lf 3162371) (lf 3162371))) (node (node (lf 114358941221000) (lf 112160387203096) (lf 114358941221000) (lf 114358941221000)) (node (lf 34638576050203) (lf 7379562422871689527354) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691792317210304249880) (lf 1103475378334548006) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3457325) (lf 936830092259754004) (lf 3457325) (lf 3457325))) (node (node (lf 50031738740763) (lf 12214255668) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161600707) (lf 9150620998433449492552) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219110) (lf 138004280148036) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457383) (lf 114361557975072) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335435) (lf 1106026) (lf 999907981276201030) (lf 1335435)) (node (lf 1035927981061849222) (lf 7379535393577343860780) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 1130485979237498892) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859763) (lf 7305649318299359805448) (lf 1859763) (lf 1859763))) (node (node (lf 11611021453) (lf 105559156588555) (lf 11611021453) (lf 11611021453)) (node (lf 3959857203) (lf 1035944469373550644) (lf 3959857203) (lf 3959857203)) (node (lf 941365585509941392) (lf 1130507970409906202) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3260681) (lf 738667310608580620) (lf 3260681) (lf 3260681))) (node (node (lf 46732801155093) (lf 864774695634239512) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107373) (lf 8265060181606887161914) (lf 12685107373) (lf 12685107373)) (node (lf 6510338139) (lf 1130525563401519142) (lf 6510338139) (lf 6510338139)) (node (lf 3359035) (lf 828753600967917590) (lf 3359035) (lf 3359035))) (node (node (lf 12617678988) (lf 12214550582) (lf 12617678988) (lf 12617678988)) (node (lf 125907840311491) (lf 1026932872340865100) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394278) (lf 1130525565817438282) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375481) (lf 828753601907441700) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630814725) (lf 954857684640038919) (lf 7674737351848366751806) (lf 4630814725)) (node (lf 783720904639398026) (lf 7822338316140471222316) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724082885) (lf 1130485979774369812) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023607) (lf 101164197281800) (lf 2023607) (lf 2023607))) (node (node (lf 647199) (lf 1026930672914726923) (lf 647199) (lf 647199)) (node (lf 11437512784544503578646) (lf 9150422830154240180278) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48933972254741) (lf 16845832224) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195157) (lf 882782498684698636) (lf 3195157) (lf 3195157))) (node (node (lf 10256632915856606773254) (lf 7822320290746845429784) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691405487) (lf 8486457142587358347328) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101313232) (lf 1130534359763107882) (lf 15101313232) (lf 15101313232)) (node (lf 3211591) (lf 1044942875756363798) (lf 3211591) (lf 3211591))) (node (node (lf 14966579351) (lf 12885639232) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172896167501956) (lf 1035951066443415642) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1630363545429098570) (lf 138004682096728) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 94567060045835) (lf 999889283538681892) (lf 94567060045835) (lf 94567060045835)))) (node (node (node (lf 1122439) (lf 112159514787892) (lf 1044946177512521798) (lf 1122439)) (node (lf 846771849111306380) (lf 1008900881645305900) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449747535) (lf 137998642118676) (lf 7449747535) (lf 7449747535)) (node (lf 2105589) (lf 1044946173351772168) (lf 2105589) (lf 2105589))) (node (node (lf 1695919) (lf 1026937269984591883) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925142) (lf 8412634131997808754742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122059885166742) (lf 1103473179177041956) (lf 122059885166742) (lf 122059885166742)) (node (lf 3244321) (lf 828753600833699860) (lf 3244321) (lf 3244321))) (node (node (lf 48929945346057) (lf 9150593950447406153752) (lf 48929945346057) (lf 48929945346057)) (node (lf 141300197744825) (lf 9150503904843137646664) (lf 141300197744825) (lf 141300197744825)) (node (lf 1603336999258325028) (lf 1103496270666399806) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473749) (lf 1044928582373425178) (lf 3473749) (lf 3473749))) (node (node (lf 12013838499) (lf 125358016593996) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964805) (lf 1103464381204840456) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449960551) (lf 5682263782215928414216) (lf 7449960551) (lf 7449960551)) (node (lf 954846692946640920) (lf 882796792335859750) (lf 954846692946640920) (lf 954846692946640920))))) (node (node (node (node (lf 548899) (lf 13691314252) (lf 1071950177185234986) (lf 548899)) (node (lf 125355869642884) (lf 16643981418) (lf 125355869642884) (lf 125355869642884)) (node (lf 1044949476249747652) (lf 1130514566271811592) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 2056437) (lf 7305604282303086018568) (lf 2056437) (lf 2056437))) (node (node (lf 221195) (lf 102263641817146) (lf 221195) (lf 221195)) (node (lf 12819226791) (lf 1026930672914726964) (lf 12819226791) (lf 12819226791)) (node (lf 5436448841) (lf 1103496267982045206) (lf 5436448841) (lf 5436448841)) (node (lf 3227907) (lf 8781316788803793485836) (lf 3227907) (lf 3227907))) (node (node (lf 1812127763) (lf 125354526933016) (lf 1812127763) (lf 1812127763)) (node (lf 1414162721943142426) (lf 8265006138411358617658) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6107586635) (lf 1103486373450989606) (lf 6107586635) (lf 6107586635)) (node (lf 3244337) (lf 1071938082557329428) (lf 3244337) (lf 3244337))) (node (node (lf 10404369013426501148682) (lf 13690830900) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8338874188302428700867) (lf 8486457149184428113996) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726957799) (lf 1103496271203270726) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457387) (lf 127556100014112) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597603) (lf 16643981323) (lf 127556906319946) (lf 1597603)) (node (lf 58827831877675) (lf 837764095804915756) (lf 58827831877675) (lf 58827831877675)) (node (lf 113263389532298) (lf 1130494775330652172) (lf 113263389532298) (lf 113263389532298)) (node (lf 2007269) (lf 828753600028393480) (lf 2007269) (lf 2007269))) (node (node (lf 13758472325) (lf 1008911878976176192) (lf 13758472325) (lf 13758472325)) (node (lf 12282388627) (lf 7114276916) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 1130517866014703642) (lf 1728595) (lf 1728595)) (node (lf 3195149) (lf 828755799320117260) (lf 3195149) (lf 3195149))) (node (node (lf 14295408787) (lf 7822239225953552613400) (lf 14295408787) (lf 14295408787)) (node (lf 1548461) (lf 102261695660090) (lf 1548461) (lf 1548461)) (node (lf 15101321423) (lf 138001058709546) (lf 15101321423) (lf 15101321423)) (node (lf 3522875) (lf 891813891356016662) (lf 3522875) (lf 3522875))) (node (node (lf 4228128799) (lf 136351656640566) (lf 4228128799) (lf 4228128799)) (node (lf 125908377215173) (lf 1026937269984641108) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870067985174806694) (lf 1130534361910591562) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473785) (lf 1044928583044513828) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221568645) (lf 1008900880973791243) (lf 936853182003937342) (lf 13221568645)) (node (lf 1417261) (lf 9150503889449974857772) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 1103473178103300116) (lf 130306155323589) (lf 130306155323589)) (node (lf 206716307161176) (lf 1044939576281907208) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1187975) (lf 954875276826345483) (lf 1187975) (lf 1187975)) (node (lf 105015777091751) (lf 8265006136212335362102) (lf 105015777091751) (lf 105015777091751)) (node (lf 134154714497220) (lf 134703462531104) (lf 134154714497220) (lf 134154714497220)) (node (lf 3211543) (lf 999876089399148556) (lf 3211543) (lf 3211543))) (node (node (lf 12282175639) (lf 9150485864056349065240) (lf 12282175639) (lf 12282175639)) (node (lf 105015911309487) (lf 1026926274868363328) (lf 105015911309487) (lf 105015911309487)) (node (lf 6913040483) (lf 138001998348358) (lf 6913040483) (lf 6913040483)) (node (lf 3342663) (lf 1044943975268007958) (lf 3342663) (lf 3342663))) (node (node (lf 10625756950164884619280) (lf 136352327729216) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 98531217785703672605851654) (lf 1117018059967332442) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676941) (lf 134706148212846) (lf 15906676941) (lf 15906676941)) (node (lf 10200743947) (lf 855785095410728998) (lf 10200743947) (lf 10200743947)))) (node (node (node (lf 1122313) (lf 123154631229492) (lf 1071984267951456326) (lf 1122313)) (node (lf 8707709974640019669132) (lf 954863182198259764) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989319) (lf 1103512760522489876) (lf 6375989319) (lf 6375989319)) (node (lf 2007229) (lf 1071984263790706696) (lf 2007229) (lf 2007229))) (node (node (lf 2214731789) (lf 9060565082) (lf 2214731789) (lf 2214731789)) (node (lf 106115288719513) (lf 8486457137089800208438) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108007568218308758) (lf 138001058660388) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3162407) (lf 855785094202769428) (lf 3162407) (lf 3162407))) (node (node (lf 48930482233353) (lf 100067101294636) (lf 48930482233353) (lf 48930482233353)) (node (lf 140750441922748) (lf 954873079279550536) (lf 140750441922748) (lf 140750441922748)) (node (lf 130307497681093) (lf 134705745215550) (lf 130307497681093) (lf 130307497681093)) (node (lf 3277145) (lf 909811793030365210) (lf 3277145) (lf 3277145))) (node (node (lf 15235080355) (lf 123159530176596) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964745) (lf 134699301470216) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040902862) (lf 7231790284410349322248) (lf 16040902862) (lf 16040902862)) (node (lf 1035911486239457304) (lf 1044946175365038118) (lf 1035911486239457304) (lf 1035911486239457304)))))) (node (node (node (node (node (lf 90117) (lf 11543830572) (lf 101166478983210) (lf 90117)) (node (lf 55528894275619) (lf 15301640282) (lf 55528894275619) (lf 55528894275619)) (node (lf 12101460473106039095364) (lf 1130494775062216712) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 131407076245678) (lf 8191020976244990836744) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 84122371432581) (lf 954863185621057590) (lf 999913472794493008) (lf 84122371432581)) (node (lf 516143) (lf 954865381221548084) (lf 516143) (lf 516143)) (node (lf 14966989007) (lf 1103472078725873686) (lf 14966989007) (lf 14966989007)) (node (lf 210014640652350) (lf 6124985642184786214924) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 5435957257) (lf 1117015861950873696) (lf 5435957257) (lf 5435957257)) (node (lf 136352328261814) (lf 100062672404534) (lf 136352328261814) (lf 136352328261814)) (node (lf 48933972287513) (lf 1130514568150859812) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326247) (lf 7305793440084505690132) (lf 3326247) (lf 3326247))) (node (node (lf 84122707067016) (lf 116559775957036) (lf 84122707067016) (lf 84122707067016)) (node (lf 5033730115) (lf 1117002666804461640) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041039229124) (lf 1130514570298343492) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277151) (lf 101166210138144) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1335429) (lf 1106010) (lf 127556101013566) (lf 1335429)) (node (lf 10847144912193109417990) (lf 7379517379178834346028) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1663051) (lf 1130525561388253192) (lf 1663051) (lf 1663051)) (node (lf 2023651) (lf 882780298318970888) (lf 2023651) (lf 2023651))) (node (node (lf 1400971) (lf 900825483422728199) (lf 1400971) (lf 1400971)) (node (lf 532527) (lf 1008918473160097844) (lf 532527) (lf 532527)) (node (lf 123709085573321) (lf 138004279771158) (lf 123709085573321) (lf 123709085573321)) (node (lf 3449251) (lf 7453178237092054122508) (lf 3449251) (lf 3449251))) (node (node (lf 10403111059) (lf 7379472332187444281368) (lf 10403111059) (lf 10403111059)) (node (lf 102816351084699) (lf 7822320309438543102010) (lf 102816351084699) (lf 102816351084699)) (node (lf 794715) (lf 1130512369261789222) (lf 794715) (lf 794715)) (node (lf 3424565) (lf 855766396733489174) (lf 3424565) (lf 3424565))) (node (node (lf 10403094669) (lf 868404) (lf 10403094669) (lf 10403094669)) (node (lf 55531042086981) (lf 1035940071327088716) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526599) (lf 134705745281094) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457393) (lf 127556636950560) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2483101701) (lf 837764097751072812) (lf 15570763864) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 7527172396562072010796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436448843) (lf 1130514566540247052) (lf 5436448843) (lf 5436448843)) (node (lf 974951) (lf 1044926382142177288) (lf 974951) (lf 974951))) (node (node (lf 253969) (lf 1116998270033264704) (lf 253969) (lf 253969)) (node (lf 169328347856916) (lf 1035953265466703924) (lf 169328347856916) (lf 169328347856916)) (node (lf 1728707) (lf 1130534358689366042) (lf 1728707) (lf 1728707)) (node (lf 3162383) (lf 855785093665898508) (lf 3162383) (lf 3162383))) (node (node (lf 954846693886673028) (lf 7527136356769936703512) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362592315) (lf 900825485704495168) (lf 4362592315) (lf 4362592315)) (node (lf 53332690018385) (lf 1130512369530224682) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522881) (lf 7305766419586253045782) (lf 3522881) (lf 3522881))) (node (node (lf 4228112407) (lf 123157785346106) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311429) (lf 1008922871877861460) (lf 125907840311429) (lf 125907840311429)) (node (lf 1117020816129425608) (lf 138004280246352) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359103) (lf 7305766427282834440228) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221666949) (lf 1116987274648551468) (lf 7453376426261984362564) (lf 13221666949)) (node (lf 1351104630041640972) (lf 954857686116761644) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1062963875027697804) (lf 1130507970007253012) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1153058410315284664) (lf 1044942874816839688) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1433739) (lf 1008918476045942860) (lf 1433739) (lf 1433739)) (node (lf 105015642841255) (lf 7822320307239519846454) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967005335) (lf 16442392608) (lf 14967005335) (lf 14967005335)) (node (lf 3162395) (lf 675621313871790100) (lf 3162395) (lf 3162395))) (node (node (lf 6715326495144419672198) (lf 8412670144302153367576) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 864796144299262110) (lf 8486529200181396406336) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15369789603) (lf 16443572408) (lf 15369789603) (lf 15369789603)) (node (lf 3260747) (lf 127553415872534) (lf 3260747) (lf 3260747))) (node (node (lf 1335331) (lf 125357748158536) (lf 1335331) (lf 1335331)) (node (lf 13893181639) (lf 9150612004428334268512) (lf 13893181639) (lf 13893181639)) (node (lf 7449960551) (lf 6051162634893771505672) (lf 7449960551) (lf 7449960551)) (node (lf 83572212269080) (lf 101166210547750) (lf 83572212269080) (lf 83572212269080))))) (node (node (node (node (lf 155655) (lf 12214919222) (lf 882798991359115306) (lf 155655)) (node (lf 125905692565667) (lf 125359358771296) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107132035271) (lf 1103486371437723656) (lf 128107132035271) (lf 128107132035271)) (node (lf 974931) (lf 828744803935240200) (lf 974931) (lf 974931))) (node (node (lf 684626317392527492) (lf 1008906381418037302) (lf 1071984268622544976) (lf 684626317392527492)) (node (lf 7449468971) (lf 1026926274868150324) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 1130496975025029142) (lf 16040714443) (lf 16040714443)) (node (lf 17249018049) (lf 7231790286609372577804) (lf 17249018049) (lf 17249018049))) (node (node (lf 9731940489) (lf 100065759117336) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261784) (lf 8486529194683838267446) (lf 136352328261784) (lf 136352328261784)) (node (lf 66526963769369) (lf 134705745002532) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260715) (lf 891794095985967124) (lf 3260715) (lf 3260715))) (node (node (lf 101165338624136) (lf 126455380754476) (lf 101165338624136) (lf 101165338624136)) (node (lf 14161584323) (lf 1026930673317609544) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041038983332) (lf 138001863344196) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424613) (lf 909820588183601184) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335431) (lf 15436144742) (lf 127556503666756) (lf 1335431)) (node (lf 127005875364007) (lf 819749697295401004) (lf 127005875364007) (lf 127005875364007)) (node (lf 99739700883462732043010058) (lf 1130534357481406472) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056403) (lf 127552475889672) (lf 2056403) (lf 2056403))) (node (node (lf 9887797105876965343236) (lf 918839886428602432) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1369129474180087824) (lf 116554273030196) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 123709085524113) (lf 1130494776270176282) (lf 123709085524113) (lf 123709085524113)) (node (lf 3178761) (lf 909804095509102604) (lf 3178761) (lf 3178761))) (node (node (lf 14161240211) (lf 774702705905336344) (lf 14161240211) (lf 14161240211)) (node (lf 9224218816401005428890) (lf 9150485882748046737466) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 794701) (lf 1130517866820010022) (lf 794701) (lf 794701)) (node (lf 3408183) (lf 127553415413782) (lf 3408183) (lf 3408183))) (node (node (lf 12617728148) (lf 109963377180726) (lf 12617728148) (lf 12617728148)) (node (lf 117111478853827) (lf 8486511192379956658252) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143297191) (lf 1103496271471706186) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424627) (lf 15569977376) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4630618117) (lf 900814492534374444) (lf 7305793463174249873470) (lf 4630618117)) (node (lf 102816082665643) (lf 8412616112101741101100) (lf 102816082665643) (lf 102816082665643)) (node (lf 5167996941) (lf 1103512759985618956) (lf 5167996941) (lf 5167996941)) (node (lf 16712130743) (lf 882806691161735176) (lf 16712130743) (lf 16712130743))) (node (node (lf 385035) (lf 954873077803057163) (lf 385035) (lf 385035)) (node (lf 1499191) (lf 8264979114614571089974) (lf 1499191) (lf 1499191)) (node (lf 5704933445) (lf 137999849668640) (lf 5704933445) (lf 5704933445)) (node (lf 3293455) (lf 855760900920426508) (lf 3293455) (lf 3293455))) (node (node (lf 10256524826167014998022) (lf 8486367048604578218008) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4228309023) (lf 918839884214009920) (lf 4228309023) (lf 4228309023)) (node (lf 53332287299617) (lf 1130525563669954602) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260741) (lf 8781505945485701529622) (lf 3260741) (lf 3260741))) (node (node (lf 12819095707) (lf 109964048269376) (lf 12819095707) (lf 12819095707)) (node (lf 8412634141899923931268) (lf 1035944469642133588) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136355080093896) (lf 16443572312) (lf 136355080093896) (lf 136355080093896)) (node (lf 3539327) (lf 882795692824231972) (lf 3539327) (lf 3539327)))) (node (node (node (lf 188423) (lf 105562444922932) (lf 936856480538820676) (lf 188423)) (node (lf 130303739125901) (lf 94565114265644) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465227) (lf 1130514567077117972) (lf 5436465227) (lf 5436465227)) (node (lf 2105595) (lf 891787498916200456) (lf 2105595) (lf 2105595))) (node (node (lf 1695879) (lf 112159515033676) (lf 1695879) (lf 1695879)) (node (lf 135801968320663) (lf 900819988146356278) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577716375) (lf 16443572256) (lf 16577716375) (lf 16577716375)) (node (lf 3293467) (lf 81369766297620) (lf 3293467) (lf 3293467))) (node (node (lf 48929945346069) (lf 1026904284635807768) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362592289) (lf 7822338331533634011208) (lf 4362592289) (lf 4362592289)) (node (lf 1876069) (lf 1103490773108179006) (lf 1876069) (lf 1876069)) (node (lf 3244369) (lf 127553683849242) (lf 3244369) (lf 3244369))) (node (node (lf 3422904355) (lf 116561923440716) (lf 3422904355) (lf 3422904355)) (node (lf 8486430125394151096454) (lf 1130480481410842632) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909415) (lf 7453115184498247565320) (lf 909415) (lf 909415)) (node (lf 900803497418096664) (lf 855775194571587622) (lf 900803497418096664) (lf 900803497418096664))))) (node (node (node (node (lf 548875) (lf 13422878792) (lf 936842186887659562) (lf 548875)) (node (lf 1026915284114751620) (lf 136354743648356) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455598217) (lf 1103490769484300296) (lf 114912455598217) (lf 114912455598217)) (node (lf 679987) (lf 7674521149379438624776) (lf 679987) (lf 679987))) (node (node (lf 900803498022609030) (lf 864793392365174842) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11745452199) (lf 954873077803057204) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 1103490770423824406) (lf 1712209) (lf 1712209)) (node (lf 3187075) (lf 666609716570521612) (lf 3187075) (lf 3187075))) (node (node (lf 1204243) (lf 116558433779736) (lf 1204243) (lf 1204243)) (node (lf 1414164371814629418) (lf 7527136375461634375738) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6376087635) (lf 1130496976098770982) (lf 6376087635) (lf 6376087635)) (node (lf 3522861) (lf 1044949472692011028) (lf 3522861) (lf 3522861))) (node (node (lf 50031738707987) (lf 12482723892) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235342531) (lf 954875277229064268) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777123) (lf 1103512763743715396) (lf 131407277777123) (lf 131407277777123)) (node (lf 3359083) (lf 12348751904) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597579) (lf 868363) (lf 127556637884486) (lf 1597579)) (node (lf 1035927981531652230) (lf 7527109346167288709164) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113813212455107) (lf 137998104789004) (lf 113813212455107) (lf 113813212455107)) (node (lf 1728691) (lf 7453223270889304653832) (lf 1728691) (lf 1728691))) (node (node (lf 13758505101) (lf 105562445135936) (lf 13758505101) (lf 13758505101)) (node (lf 3959873587) (lf 116555346772020) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322190992) (lf 1130511268944838682) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293449) (lf 1044925282898968588) (lf 3293449) (lf 3293449))) (node (node (lf 10182836929063844724740) (lf 1008889885857579032) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1548475) (lf 8265096210403906191418) (lf 1548475) (lf 1548475)) (node (lf 6376087631) (lf 134705745018918) (lf 6376087631) (lf 6376087631)) (node (lf 3391803) (lf 7305658333195195957270) (lf 3391803) (lf 3391803))) (node (node (lf 1302559) (lf 123157516910646) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 9150611993433217990732) (lf 125908377182403) (lf 125908377182403)) (node (lf 8781695141208057757862) (lf 134705745313866) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408249) (lf 828755800930730020) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9463472261) (lf 954857684640038923) (lf 891817185730150462) (lf 9463472261)) (node (lf 837765199746654346) (lf 918828888023990316) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 130306155323595) (lf 1130488178797658132) (lf 130306155323595) (lf 130306155323595)) (node (lf 2039929) (lf 127555697967112) (lf 2039929) (lf 2039929))) (node (node (lf 647215) (lf 109960223342664) (lf 647215) (lf 647215)) (node (lf 105015777091763) (lf 7379562420672666271798) (lf 105015777091763) (lf 105015777091763)) (node (lf 5704818709) (lf 138001460477984) (lf 5704818709) (lf 5704818709)) (node (lf 3227925) (lf 1044942875085275148) (lf 3227925) (lf 3227925))) (node (node (lf 100615582834835) (lf 8265042148516679974936) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115691405471) (lf 954868681233039424) (lf 106115691405471) (lf 106115691405471)) (node (lf 17181712606) (lf 138001461477438) (lf 17181712606) (lf 17181712606)) (node (lf 3227975) (lf 7674737329858134196246) (lf 3227975) (lf 3227975))) (node (node (lf 14966841503) (lf 123158187999296) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 123152416637018) (lf 1630279) (lf 1630279)) (node (lf 1630363545429098538) (lf 134705745477726) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 105562176487435) (lf 127554355396644) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 1237127) (lf 9060433972) (lf 1044949476047454278) (lf 1237127)) (node (lf 1062952877763674276) (lf 9150593961442522431532) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5302214727) (lf 1130525562193559572) (lf 5302214727) (lf 5302214727)) (node (lf 2105581) (lf 936823495189987336) (lf 2105581) (lf 2105581))) (node (node (lf 7600842271574581133446) (lf 116557561544788) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076626847213796245654) (lf 954863182601158710) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135254830104726) (lf 1130494776941264932) (lf 135254830104726) (lf 135254830104726)) (node (lf 3277089) (lf 7010510426915794632724) (lf 3277089) (lf 3277089))) (node (node (lf 18143619751945) (lf 9150611964845915668504) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115624304824) (lf 954873078205808712) (lf 106115624304824) (lf 106115624304824)) (node (lf 195719848296484) (lf 1130517868430622782) (lf 195719848296484) (lf 195719848296484)) (node (lf 3539285) (lf 936849887898239002) (lf 3539285) (lf 3539285))) (node (node (lf 15235063971) (lf 13691076684) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 1130485978969063432) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076833871) (lf 666607513789169672) (lf 61030076833871) (lf 61030076833871)) (node (lf 1008889888475185176) (lf 7674737338654227218470) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13690830859) (lf 882809992917844030) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 954857684640104492) (lf 1368103) (lf 1368103)) (node (lf 936859236700815496) (lf 1103496267042521096) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2007267) (lf 7453178234893030866952) (lf 2007267) (lf 2007267))) (node (node (lf 352267) (lf 102260621656075) (lf 352267) (lf 352267)) (node (lf 16040452263) (lf 109958276907060) (lf 16040452263) (lf 16040452263)) (node (lf 6510223437) (lf 1130517865746268182) (lf 6510223437) (lf 6510223437)) (node (lf 3252619) (lf 1044917586317459468) (lf 3252619) (lf 3252619))) (node (node (lf 10134659219) (lf 126454038577176) (lf 10134659219) (lf 10134659219)) (node (lf 105016045559979) (lf 8412580091001303466042) (lf 105016045559979) (lf 105016045559979)) (node (lf 6107521051) (lf 1130507971215212582) (lf 6107521051) (lf 6107521051)) (node (lf 3260721) (lf 1044957169273520148) (lf 3260721) (lf 3260721))) (node (node (lf 85232590957989897410068490) (lf 14227767348) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1613893) (lf 954875278302806092) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 1130517868967493702) (lf 131407277777095) (lf 131407277777095)) (node (lf 3285391) (lf 891820483057057824) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 94561490010123) (lf 1071967774337515594) (lf 7158066364012550996100)) (node (lf 32438747488291) (lf 7822284272944942678060) (lf 32438747488291) (lf 32438747488291)) (node (lf 112163810721930) (lf 1130496974353940492) (lf 112163810721930) (lf 112163810721930)) (node (lf 2007253) (lf 7231871349203642138632) (lf 2007253) (lf 2007253))) (node (node (lf 112711552835717) (lf 1026926274868150283) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550824099) (lf 136347495645236) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 137999044771866) (lf 6107603027) (lf 6107603027)) (node (lf 3244301) (lf 7010528436916257636364) (lf 3244301) (lf 3244301))) (node (node (lf 10268876933) (lf 819738701105381400) (lf 10268876933) (lf 10268876933)) (node (lf 1564735) (lf 1035930175990972474) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 1130507971483648042) (lf 15101321375) (lf 15101321375)) (node (lf 3244351) (lf 936849887629803542) (lf 3244351) (lf 3244351))) (node (node (lf 6375612447) (lf 105565599039546) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853765) (lf 1035944469373599828) (lf 117111478853765) (lf 117111478853765)) (node (lf 136904835916005) (lf 134704133767248) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539321) (lf 855785095276511268) (lf 3539321) (lf 3539321)))) (node (node (node (lf 10000375941) (lf 1026915279751708683) (lf 1044949475510583358) (lf 10000375941)) (node (lf 3020251173) (lf 954857685043019820) (lf 3020251173) (lf 3020251173)) (node (lf 114912724033677) (lf 1130494775867523092) (lf 114912724033677) (lf 114912724033677)) (node (lf 25233924184) (lf 8781505937789120135176) (lf 25233924184) (lf 25233924184))) (node (node (lf 1302673) (lf 112156226453511) (lf 1302673) (lf 1302673)) (node (lf 105015777091735) (lf 8412580088802280210486) (lf 105015777091735) (lf 105015777091735)) (node (lf 134154714497172) (lf 138001997414432) (lf 134154714497172) (lf 134154714497172)) (node (lf 3227927) (lf 127552744783884) (lf 3227927) (lf 3227927))) (node (node (lf 100615985488019) (lf 918817892907712536) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015911309471) (lf 105560230543424) (lf 105015911309471) (lf 105015911309471)) (node (lf 7181475939) (lf 138002266783818) (lf 7181475939) (lf 7181475939)) (node (lf 3457353) (lf 1044946174291296278) (lf 3457353) (lf 3457353))) (node (node (lf 10625756967207516225560) (lf 112163608428616) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12027736542807803314182) (lf 126450951569498) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676909) (lf 138004683096174) (lf 15906676909) (lf 15906676909)) (node (lf 10201686040) (lf 882806693175001126) (lf 10201686040) (lf 10201686040)))) (node (node (node (lf 9739988966106397196292) (lf 9329000500) (lf 936859779073704010) (lf 9739988966106397196292)) (node (lf 1062952877763625100) (lf 100061598367796) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449731143) (lf 1130534358286712852) (lf 7449731143) (lf 7449731143)) (node (lf 1941693) (lf 5534689831825006821388) (lf 1941693) (lf 1941693))) (node (node (lf 139277) (lf 9329000538) (lf 139277) (lf 139277)) (node (lf 136902151184567) (lf 954863183674900534) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287332425) (lf 1130507971080994852) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211559) (lf 891813891221798932) (lf 3211559) (lf 3211559))) (node (node (lf 84122774184073) (lf 102266124582956) (lf 84122774184073) (lf 84122774184073)) (node (lf 140750441922744) (lf 9150539933640156676168) (lf 140750441922744) (lf 140750441922744)) (node (lf 125909316706469) (lf 138004280098878) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342681) (lf 127553684307994) (lf 3342681) (lf 3342681))) (node (node (lf 12013887651) (lf 125358553464916) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852101) (lf 137997836353544) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040902830) (lf 7305577260705321746440) (lf 16040902830) (lf 16040902830)) (node (lf 83569997447175) (lf 936839987864404006) (lf 83569997447175) (lf 83569997447175)))))) (node (node (node (node (node (lf 155653) (lf 11543085067) (lf 127555698245674) (lf 155653)) (node (lf 55528894341157) (lf 15435874394) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912455614661) (lf 1130496974085505032) (lf 114912455614661) (lf 114912455614661)) (node (lf 909393) (lf 1044916486537379848) (lf 909393) (lf 909393))) (node (node (lf 110510650499205) (lf 954863185889493046) (lf 127557308186704) (lf 110510650499205)) (node (lf 909359) (lf 900825483422728244) (lf 909359) (lf 909359)) (node (lf 16040730831) (lf 1130493676490096662) (lf 16040730831) (lf 16040730831)) (node (lf 210014640521278) (lf 6272559594774731063308) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 270353) (lf 136348770959466) (lf 270353) (lf 270353)) (node (lf 1116998273120780440) (lf 8412724203990356328502) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 66526426865689) (lf 1103496268921569316) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162411) (lf 882786896731209748) (lf 3162411) (lf 3162411))) (node (node (lf 101165338640532) (lf 11543461932) (lf 101165338640532) (lf 101165338640532)) (node (lf 5033746499) (lf 8412724213885960978504) (lf 5033746499) (lf 5033746499)) (node (lf 9003074085041039229092) (lf 1103496271069052996) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3318163) (lf 936839987327189024) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597573) (lf 15033171975) (lf 1071961177267748926) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 7822239236948668891180) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 134705744773128) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023635) (lf 891787497707929608) (lf 2023635) (lf 2023635))) (node (node (lf 1663115) (lf 900825483422728203) (lf 1663115) (lf 1663115)) (node (lf 4362444817) (lf 1026932871938015284) (lf 4362444817) (lf 4362444817)) (node (lf 123709085556937) (lf 1130534358420930582) (lf 123709085556937) (lf 123709085556937)) (node (lf 3482023) (lf 1044919785340747788) (lf 3482023) (lf 3482023))) (node (node (lf 12013723795) (lf 7527046284777389129752) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029098) (lf 900822186095870010) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 745557) (lf 1103492970520854566) (lf 745557) (lf 745557)) (node (lf 3473717) (lf 891795194289324054) (lf 3473717) (lf 3473717))) (node (node (lf 12684845205) (lf 16643981364) (lf 12684845205) (lf 12684845205)) (node (lf 97926090784102505085681668) (lf 112157300310092) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143526567) (lf 138004280164422) (lf 131407143526567) (lf 131407143526567)) (node (lf 3482023) (lf 114355115524128) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 837764092583575563) (lf 130854232637528) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 7822320301741961707564) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921869) (lf 1103496267310956556) (lf 44535388921869) (lf 44535388921869)) (node (lf 974903) (lf 7453250292487068925960) (lf 974903) (lf 974903))) (node (node (lf 385041) (lf 918844280247222279) (lf 385041) (lf 385041)) (node (lf 1387137825643986964) (lf 136347495776308) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1728659) (lf 134701180551200) (lf 1728659) (lf 1728659)) (node (lf 3211535) (lf 101164465717260) (lf 3211535) (lf 3211535))) (node (node (lf 1237015) (lf 7822284261949826400280) (lf 1237015) (lf 1237015)) (node (lf 4362592311) (lf 7822338327135587500096) (lf 4362592311) (lf 4362592311)) (node (lf 53332690018337) (lf 1130514568553513002) (lf 53332690018337) (lf 53332690018337)) (node (lf 3547567) (lf 7674701301061115166742) (lf 3547567) (lf 3547567))) (node (node (lf 6375596055) (lf 126456320278586) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182341) (lf 9150593983432754987092) (lf 125908377182341) (lf 125908377182341)) (node (lf 136355080093924) (lf 1103512764549021776) (lf 136355080093924) (lf 136355080093924)) (node (lf 3383707) (lf 7674701308757696561188) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221798021) (lf 1116987274916986924) (lf 891820484265033796) (lf 13221798021)) (node (lf 95119232770189) (lf 9150539918246993887276) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062962225558880396) (lf 1103489670777962516) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1121531563521933496) (lf 8781532959386884407304) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1695883) (lf 1026932871938015243) (lf 1695883) (lf 1695883)) (node (lf 105015642841239) (lf 900819987072614454) (lf 105015642841239) (lf 105015642841239)) (node (lf 14161600663) (lf 16845045792) (lf 14161600663) (lf 14161600663)) (node (lf 3195163) (lf 1044917586854330388) (lf 3195163) (lf 3195163))) (node (node (lf 1253401) (lf 954846691000483864) (lf 1253401) (lf 1253401)) (node (lf 864796144030826654) (lf 1026926275271098432) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007363) (lf 16846225592) (lf 15504007363) (lf 15504007363)) (node (lf 3342667) (lf 1044957169407737878) (lf 3342667) (lf 3342667))) (node (node (lf 2617548835) (lf 126457259802696) (lf 2617548835) (lf 2617548835)) (node (lf 15503794375) (lf 1117015860944126048) (lf 15503794375) (lf 15503794375)) (node (lf 909419) (lf 6272523563778688778248) (lf 909419) (lf 909419)) (node (lf 819738704125280280) (lf 999900283486847014) (lf 819738704125280280) (lf 819738704125280280))))) (node (node (node (node (lf 548871) (lf 12214255627) (lf 1044943976610185258) (lf 548871)) (node (lf 125905692565637) (lf 15033253984) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455614601) (lf 1130507969201946632) (lf 114912455614601) (lf 114912455614601)) (node (lf 974899) (lf 7010438362724686807048) (lf 974899) (lf 974899))) (node (node (lf 7379382255801213173892) (lf 1116992772475125814) (lf 127558247759960) (lf 7379382255801213173892)) (node (lf 4228243495) (lf 105560230330420) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 138001058545686) (lf 14966972615) (lf 14966972615)) (node (lf 17248821441) (lf 7305577262904345001996) (lf 17248821441) (lf 17248821441))) (node (node (lf 14026940557) (lf 102264782405656) (lf 14026940557) (lf 14026940557)) (node (lf 1531963) (lf 1026920777712959542) (lf 1531963) (lf 1531963)) (node (lf 66526426767385) (lf 1103512761596231716) (lf 66526426767385) (lf 66526426767385)) (node (lf 3309867) (lf 1044943975133790228) (lf 3309867) (lf 3309867))) (node (node (lf 1269787) (lf 11543593004) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 9150611991234194735176) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 1130525565414785092) (lf 1892455) (lf 1892455)) (node (lf 3457381) (lf 127554757672992) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597575) (lf 15435874315) (lf 936857586492899398) (lf 1597575)) (node (lf 819750800901554310) (lf 9150404810258172526636) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291179273090748661770) (lf 1103463281961631756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056371) (lf 6272631650169745866760) (lf 2056371) (lf 2056371))) (node (node (lf 81000834017446539126980612) (lf 954868679756480523) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 1008922871206674484) (lf 1466419) (lf 1466419)) (node (lf 1008921229322191048) (lf 1130496975293464602) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3211529) (lf 127552744325132) (lf 3211529) (lf 3211529))) (node (node (lf 7748434236364146507923) (lf 9150359763266782461976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227823600260169882) (lf 7822338323837052616762) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 696397) (lf 134701315194918) (lf 696397) (lf 696397)) (node (lf 3424567) (lf 1071939182068498454) (lf 3424567) (lf 3424567))) (node (node (lf 12617728140) (lf 112162400469046) (lf 12617728140) (lf 12617728140)) (node (lf 125907571876035) (lf 1008918473831350348) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805189808295) (lf 1130517869235929162) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539315) (lf 127558247759904) (lf 3539315) (lf 3539315)))) (node (node (node (lf 2483200005) (lf 900814492802809900) (lf 7674728344649111994430) (lf 2483200005)) (node (lf 102815948431523) (lf 900814490588217388) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436448837) (lf 1130534357749841932) (lf 5436448837) (lf 5436448837)) (node (lf 2023655) (lf 891813890416492552) (lf 2023655) (lf 2023655))) (node (node (lf 253959) (lf 109957203165195) (lf 253959) (lf 253959)) (node (lf 34638307581975) (lf 8412553067204515938358) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973385285) (lf 138000118136864) (lf 5973385285) (lf 5973385285)) (node (lf 3326223) (lf 1044939576550342668) (lf 3326223) (lf 3326223))) (node (node (lf 10256632912558071889926) (lf 864774698452910104) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 96111964126363120197550110) (lf 9150503900445091135552) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 141302345490641) (lf 134705745051690) (lf 141302345490641) (lf 141302345490641)) (node (lf 3342661) (lf 7305793441184017317910) (lf 3342661) (lf 3342661))) (node (node (lf 14966579355) (lf 112163071557696) (lf 14966579355) (lf 14966579355)) (node (lf 8412670170696942895236) (lf 1117009263874359380) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136355080077512) (lf 16846225496) (lf 136355080077512) (lf 136355080077512)) (node (lf 83571943604235) (lf 1044942876695887908) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 319495) (lf 109960223064116) (lf 999906875724726340) (lf 319495)) (node (lf 103915460010125) (lf 1116987273641672748) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465223) (lf 1103496267847827476) (lf 5436465223) (lf 5436465223)) (node (lf 2056429) (lf 1044943974328483848) (lf 2056429) (lf 2056429))) (node (node (lf 1433759) (lf 1117004867103031372) (lf 1433759) (lf 1433759)) (node (lf 7010591510958326464662) (lf 9150485880549023481910) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577519767) (lf 16846225440) (lf 16577519767) (lf 16577519767)) (node (lf 3178785) (lf 127553281196052) (lf 3178785) (lf 3178785))) (node (node (lf 18143619768329) (lf 83569997987864) (lf 18143619768329) (lf 18143619768329)) (node (lf 175926223028256) (lf 918844281186779208) (lf 175926223028256) (lf 175926223028256)) (node (lf 195719848542276) (lf 1130512370872401982) (lf 195719848542276) (lf 195719848542276)) (node (lf 3260753) (lf 828753601236353050) (lf 3260753) (lf 3260753))) (node (node (lf 11208532131) (lf 13690945612) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 1103463281693196296) (lf 1646665) (lf 1646665)) (node (lf 909391) (lf 630578720528236552) (lf 909391) (lf 909391)) (node (lf 900803497686532120) (lf 1044939578295173158) (lf 900803497686532120) (lf 900803497686532120))))) (node (node (node (node (lf 286739) (lf 13422911560) (lf 1044949474168406058) (lf 286739)) (node (lf 125355399856260) (lf 15435907174) (lf 125355399856260) (lf 125355399856260)) (node (lf 128106595131529) (lf 1130512367248523272) (lf 128106595131529) (lf 128106595131529)) (node (lf 1666396739890462770) (lf 675614716802023432) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1138699) (lf 900822184887795723) (lf 1138699) (lf 1138699)) (node (lf 12819226795) (lf 109957203165236) (lf 12819226795) (lf 12819226795)) (node (lf 5436465225) (lf 1130512368188047382) (lf 5436465225) (lf 5436465225)) (node (lf 3195139) (lf 8191020978444014092300) (lf 3195139) (lf 3195139))) (node (node (lf 1543675923) (lf 10201284632) (lf 1543675923) (lf 1543675923)) (node (lf 1414164371814629402) (lf 7822284280641524072506) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6376087627) (lf 134702523793446) (lf 6376087627) (lf 6376087627)) (node (lf 3178801) (lf 999880487445659668) (lf 3178801) (lf 3178801))) (node (node (lf 10404224882845061103626) (lf 12885426228) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 14161633475) (lf 8265096220299510841420) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643271) (lf 1130534361507938372) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391851) (lf 15570763808) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335443) (lf 1138794) (lf 1071965575314260038) (lf 1335443)) (node (lf 8486322024707295297670) (lf 7822257251347178405932) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 927853687049044106) (lf 1103472078054785036) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9224480056518695862450) (lf 738665111585325064) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112711552868493) (lf 1008911876090232839) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550856883) (lf 1117009263874179124) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229322158224) (lf 1130512368456482842) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3326217) (lf 6272640659568023879692) (lf 3326217) (lf 3326217))) (node (node (lf 10182981044251920580612) (lf 83569997676568) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953559213) (lf 1008908577555562554) (lf 12953559213) (lf 12953559213)) (node (lf 6376087583) (lf 1103512761730449446) (lf 6376087583) (lf 6376087583)) (node (lf 3440955) (lf 1044928582104989718) (lf 3440955) (lf 3440955))) (node (node (lf 2214846491) (lf 125356540198966) (lf 2214846491) (lf 2214846491)) (node (lf 117111747322053) (lf 1117004865827848268) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076843046387410583718) (lf 138004280197194) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424633) (lf 7010528450110397169700) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10000343173) (lf 94564040146951) (lf 1044943977952362558) (lf 10000343173)) (node (lf 837764100167843978) (lf 8265060173910305767468) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724082829) (lf 137998641659924) (lf 114912724082829) (lf 114912724082829)) (node (lf 206716307161176) (lf 7305766411889671651336) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 81605370723245044590002182) (lf 1117002667811340360) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107957927) (lf 7822284278442500816950) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544182333624451366932) (lf 134703328296992) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3277077) (lf 1044943974596919308) (lf 3277077) (lf 3277077))) (node (node (lf 10268893331) (lf 8412616101106624823320) (lf 10268893331) (lf 10268893331)) (node (lf 106115691372719) (lf 9150539929242110165056) (lf 106115691372719) (lf 106115691372719)) (node (lf 140752589668560) (lf 134703329247300) (lf 140752589668560) (lf 140752589668560)) (node (lf 3260743) (lf 891795195497594902) (lf 3260743) (lf 3260743))) (node (node (lf 53330676293657) (lf 125357211287616) (lf 53330676293657) (lf 53330676293657)) (node (lf 56630151028807) (lf 1117015860944044122) (lf 56630151028807) (lf 56630151028807)) (node (lf 1630363545428901930) (lf 138004280361054) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 136348502523915) (lf 1071946878650351652) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 1368199) (lf 9328869428) (lf 127556637098054) (lf 1368199)) (node (lf 1062944631225090188) (lf 1116987273641803820) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989323) (lf 134705744871444) (lf 6375989323) (lf 6375989323)) (node (lf 2105533) (lf 1044949471886704648) (lf 2105533) (lf 2105533))) (node (node (lf 1187857) (lf 123154362794074) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 8265096208204882935862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135254024700054) (lf 1130496975964553252) (lf 135254024700054) (lf 135254024700054)) (node (lf 3326241) (lf 7453250299084138692628) (lf 3326241) (lf 3326241))) (node (node (lf 48930482233365) (lf 9150620972045170425880) (lf 48930482233365) (lf 48930482233365)) (node (lf 1153027620231151800) (lf 8265096218100487585864) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108474425541) (lf 138001460691006) (lf 128108474425541) (lf 128108474425541)) (node (lf 3178841) (lf 101165405241370) (lf 3178841) (lf 3178841))) (node (node (lf 11476983971) (lf 136353133035596) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852103) (lf 1103466580228128776) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449960527) (lf 6051198663690790535176) (lf 7449960527) (lf 7449960527)) (node (lf 1008889888743620632) (lf 891803991590617126) (lf 1008889888743620632) (lf 1008889888743620632))))) (node (node (node (node (lf 1106053) (lf 14227767303) (lf 891817192172601406) (lf 1106053)) (node (lf 56628540203047) (lf 94564040212524) (lf 56628540203047) (lf 56628540203047)) (node (lf 8560226109437932765320) (lf 1130517864806744072) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2007251) (lf 738665108095631368) (lf 2007251) (lf 2007251))) (node (node (lf 614411) (lf 102263910252602) (lf 614411) (lf 614411)) (node (lf 16040583343) (lf 1117002666804314164) (lf 16040583343) (lf 16040583343)) (node (lf 6510223433) (lf 137998776336406) (lf 6510223433) (lf 6510223433)) (node (lf 3285391) (lf 6125012663782550487052) (lf 3285391) (lf 3285391))) (node (node (lf 10403094675) (lf 10201415704) (lf 10403094675) (lf 10403094675)) (node (lf 105016045559963) (lf 864793390150582330) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909905995) (lf 1103489671985922086) (lf 52232909905995) (lf 52232909905995)) (node (lf 3309873) (lf 1071984264596013076) (lf 3309873) (lf 3309873))) (node (node (lf 12550660251) (lf 737332) (lf 12550660251) (lf 12550660251)) (node (lf 46734412161093) (lf 9150539935839179931724) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777063) (lf 134703462678598) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375473) (lf 107758045659168) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1089541) (lf 94567328546860) (lf 114361558040656) (lf 1089541)) (node (lf 58827831894059) (lf 864785692495446060) (lf 58827831894059) (lf 58827831894059)) (node (lf 113263322349706) (lf 1130507969470382092) (lf 113263322349706) (lf 113263322349706)) (node (lf 991351) (lf 7305658325498614562824) (lf 991351) (lf 991351))) (node (node (lf 13758734477) (lf 1026926277485690944) (lf 13758734477) (lf 13758734477)) (node (lf 12550824083) (lf 1026943867054456884) (lf 12550824083) (lf 12550824083)) (node (lf 1745107) (lf 1130525562596212762) (lf 1745107) (lf 1745107)) (node (lf 3260685) (lf 7453250294686092181516) (lf 3260685) (lf 3260685))) (node (node (lf 14295441557) (lf 8412535036313332006936) (lf 14295441557) (lf 14295441557)) (node (lf 35738356244535) (lf 7822320312737077985344) (lf 35738356244535) (lf 35738356244535)) (node (lf 123160269275294) (lf 1103489672254357546) (lf 123160269275294) (lf 123160269275294)) (node (lf 3277119) (lf 101165136805910) (lf 3277119) (lf 3277119))) (node (node (lf 2080595991) (lf 109963645616186) (lf 2080595991) (lf 2080595991)) (node (lf 125907571875973) (lf 116555346821204) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108608659657) (lf 1103503968455868496) (lf 128108608659657) (lf 128108608659657)) (node (lf 3187075) (lf 101166076330020) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 94567060553772) (lf 127556100227134) (lf 11074117765)) (node (lf 3020251149) (lf 8265096202707324796972) (lf 3020251149) (lf 3020251149)) (node (lf 130306155323533) (lf 1130496974890811412) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303956300009) (lf 7305793433487435923464) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1433745) (lf 112159246467148) (lf 1433745) (lf 1433745)) (node (lf 135802505339063) (lf 864791191127326774) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098995421161226388) (lf 138002265882656) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3277079) (lf 1044957168736649228) (lf 3277079) (lf 3277079))) (node (node (lf 10671546515) (lf 8265060162915189489688) (lf 10671546515) (lf 10671546515)) (node (lf 7084410014100092207262) (lf 1116998268757950528) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7181492323) (lf 134704134553680) (lf 7181492323) (lf 7181492323)) (node (lf 3162443) (lf 936831191771381782) (lf 3162443) (lf 3162443))) (node (node (lf 10625756967207516225552) (lf 116561655005256) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12027736546106405347334) (lf 136347495776346) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15906480301) (lf 5460866824533992112136) (lf 15906480301) (lf 15906480301)) (node (lf 774702707851493400) (lf 891813892429758502) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 79791760533807327459983364) (lf 837769595577647158) (lf 1044949476315889738) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 1008906378532012084) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 1130488178931875862) (lf 7449862223) (lf 7449862223)) (node (lf 1153058959936815292) (lf 5682263784414951669772) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 5435957261) (lf 136348770959450) (lf 5435957261) (lf 5435957261)) (node (lf 136901614297241) (lf 9150539923744552026166) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526963769429) (lf 1103489671851704356) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227943) (lf 127555698065428) (lf 3227943) (lf 3227943))) (node (node (lf 101715094462613) (lf 105564659515436) (lf 101715094462613) (lf 101715094462613)) (node (lf 140750441906360) (lf 1008916274136957000) (lf 140750441906360) (lf 140750441906360)) (node (lf 130307766132933) (lf 1130534361105285182) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391835) (lf 882795691481792544) (lf 3391835) (lf 3391835))) (node (node (lf 15235113123) (lf 14227947604) (lf 15235113123) (lf 15235113123)) (node (lf 44535120437257) (lf 1103472077786349576) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407076245678) (lf 7453151213295266594824) (lf 131407076245678) (lf 131407076245678)) (node (lf 83569997447179) (lf 1044949473899970598) (lf 83569997447179) (lf 83569997447179)))))) (node (node (node (node (node (lf 286725) (lf 11543863340) (lf 7305793452179133595690) (lf 286725)) (node (lf 55528894275589) (lf 868442) (lf 55528894275589) (lf 55528894275589)) (node (lf 128106595147973) (lf 134702523547656) (lf 128106595147973) (lf 128106595147973)) (node (lf 24696963152) (lf 675614713043927048) (lf 24696963152) (lf 24696963152))) (node (node (lf 110511187370117) (lf 100064618561590) (lf 1071971067906162768) (lf 110511187370117)) (node (lf 3154468903) (lf 954868679756480564) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 1103473178237517846) (lf 13893198023) (lf 13893198023)) (node (lf 210014103650366) (lf 828743704692031500) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 5436088337) (lf 94568200896536) (lf 5436088337) (lf 5436088337)) (node (lf 136351858475160) (lf 8486511180285328752694) (lf 136351858475160) (lf 136351858475160)) (node (lf 66526963769417) (lf 134701180977188) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195179) (lf 1044942875622146068) (lf 3195179) (lf 3195179))) (node (node (lf 828746454143238280) (lf 123156845821996) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 13356277955) (lf 1008916274808094792) (lf 13356277955) (lf 13356277955)) (node (lf 9003056068993060733092) (lf 1130517868833275972) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375461) (lf 127554489204768) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1138823) (lf 15033491552) (lf 891820490707484740) (lf 1138823)) (node (lf 127005338427555) (lf 819749696221659180) (lf 127005338427555) (lf 127005338427555)) (node (lf 58829979639883) (lf 138004279656456) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023603) (lf 936823494652723208) (lf 2023603) (lf 2023603))) (node (node (lf 1155085) (lf 900825487919087680) (lf 1155085) (lf 1155085)) (node (lf 532525) (lf 112157300195380) (lf 532525) (lf 532525)) (node (lf 114912724066449) (lf 137999044313114) (lf 114912724066449) (lf 114912724066449)) (node (lf 3547567) (lf 8781343810401557757964) (lf 3547567) (lf 3547567))) (node (node (lf 14161207443) (lf 7822194189957278826520) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150620029082) (lf 8265042167208377647162) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 745549) (lf 1130514568285077542) (lf 745549) (lf 745549)) (node (lf 3522869) (lf 936831191234117654) (lf 3522869) (lf 3522869))) (node (node (lf 12684796045) (lf 102266795671606) (lf 12684796045) (lf 12684796045)) (node (lf 97926681079912863791333380) (lf 1117004865827717196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 127008828350631) (lf 1103512763877933126) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359091) (lf 127557308121120) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1409392645) (lf 864785695515344940) (lf 127558248497246) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 900814489514475564) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5167996997) (lf 1130525561656688652) (lf 5167996997) (lf 5167996997)) (node (lf 16712130791) (lf 8781415865796572561416) (lf 16712130791) (lf 16712130791))) (node (node (lf 647185) (lf 918844280247222283) (lf 647185) (lf 647185)) (node (lf 1387137825643986964) (lf 7379535399074901999670) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1744981) (lf 137999715434528) (lf 1744981) (lf 1744981)) (node (lf 3244303) (lf 127555697999884) (lf 3244303) (lf 3244303))) (node (node (lf 30238650343447) (lf 864774697379168280) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341815) (lf 918839883140268096) (lf 4228341815) (lf 4228341815)) (node (lf 53332689952801) (lf 1130517867088445482) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195205) (lf 855766398478565398) (lf 3195205) (lf 3195205))) (node (node (lf 6375858207) (lf 12483117114) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172896167502018) (lf 1026937270387376212) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108541542600) (lf 1130534362313244752) (lf 128108541542600) (lf 128108541542600)) (node (lf 3408255) (lf 855774095059959844) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1105927) (lf 102263909990452) (lf 8781541999571487998020) (lf 1105927)) (node (lf 130303739125925) (lf 1008900880974168108) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062963875027648652) (lf 1103490770289606676) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1153058410180968632) (lf 7453376393276635529224) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1302663) (lf 112157300195335) (lf 1302663) (lf 1302663)) (node (lf 100617327796375) (lf 8265042165009354391606) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577716423) (lf 134705073340448) (lf 16577716423) (lf 16577716423)) (node (lf 3244315) (lf 7453178241490100633620) (lf 3244315) (lf 3244315))) (node (node (lf 18143619768341) (lf 9150539907251877609496) (lf 18143619768341) (lf 18143619768341)) (node (lf 860289795624386718) (lf 9150611986836148224064) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504007331) (lf 138004682702958) (lf 15504007331) (lf 15504007331)) (node (lf 3178833) (lf 1071984264730230806) (lf 3178833) (lf 3178833))) (node (node (lf 2885984291) (lf 13422641224) (lf 2885984291) (lf 2885984291)) (node (lf 15503777987) (lf 1117019159479009382) (lf 15503777987) (lf 15503777987)) (node (lf 7449960527) (lf 7231754255613330292744) (lf 7449960527) (lf 7449960527)) (node (lf 864774695634010119) (lf 127555698212902) (lf 864774695634010119) (lf 864774695634010119))))) (node (node (node (node (lf 155659) (lf 12886007872) (lf 909820589123387434) (lf 155659)) (node (lf 94569074278532) (lf 136354475212896) (lf 94569074278532) (lf 94569074278532)) (node (lf 128106595147913) (lf 1103489669972656136) (lf 128106595147913) (lf 128106595147913)) (node (lf 811091) (lf 7231799291609604079624) (lf 811091) (lf 811091))) (node (node (lf 900799099506311300) (lf 864793387331960839) (lf 130857453863000) (lf 900799099506311300)) (node (lf 7449468967) (lf 1116998268757737524) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 1103486372377247766) (lf 16040714439) (lf 16040714439)) (node (lf 141303889002688) (lf 7453151215494289850380) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14026940553) (lf 109961363914776) (lf 14026940553) (lf 14026940553)) (node (lf 34638576115755) (lf 1035927976967716918) (lf 34638576115755) (lf 34638576115755)) (node (lf 12691900407449987481672) (lf 1130534359360454692) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3326251) (lf 7674755343157132083220) (lf 3326251) (lf 3326251))) (node (node (lf 50029859659795) (lf 136350985551916) (lf 50029859659795) (lf 50029859659795)) (node (lf 13624729795) (lf 1035937872572366920) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 134705745264708) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539301) (lf 104465953177632) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1204363) (lf 868359) (lf 108863999901766) (lf 1204363)) (node (lf 1035923583015338118) (lf 7084387488397454164012) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385855918090) (lf 1130484879725854732) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859795) (lf 7231862342004387381256) (lf 1859795) (lf 1859795))) (node (node (lf 9887797121270329483274) (lf 954868683447631936) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3691421747) (lf 1026937269984591924) (lf 3691421747) (lf 3691421747)) (node (lf 8265082710607389065360) (lf 138001058578458) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3227913) (lf 7010501415318493364236) (lf 3227913) (lf 3227913))) (node (node (lf 1220629) (lf 819738698689445912) (lf 1220629) (lf 1220629)) (node (lf 12953559227) (lf 918836584605384762) (lf 12953559227) (lf 12953559227)) (node (lf 1826911) (lf 137999850078246) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 738672808166719510) (lf 3522871) (lf 3522871))) (node (node (lf 103364428988556) (lf 116560447045686) (lf 103364428988556) (lf 103364428988556)) (node (lf 117111747289283) (lf 9150593979034708475980) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870068535266394310) (lf 138002265997386) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3252619) (lf 130857453862944) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 918828887084204043) (lf 882809986475393086) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 9150485875051465343020) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 1103464382010146836) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781943) (lf 936849886690279432) (lf 16577781943) (lf 16577781943))) (node (node (lf 385055) (lf 1008916277022687304) (lf 385055) (lf 385055)) (node (lf 11437512784544503578662) (lf 837769593363054646) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5973385237) (lf 16443179040) (lf 5973385237) (lf 5973385237)) (node (lf 3178773) (lf 7305793435686459179020) (lf 3178773) (lf 3178773))) (node (node (lf 10256632915856673923078) (lf 7527172385566955733016) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 106115691405495) (lf 954868680159297600) (lf 106115691405495) (lf 106115691405495)) (node (lf 140752589668560) (lf 138004279935018) (lf 140752589668560) (lf 140752589668560)) (node (lf 3162439) (lf 882787996242837526) (lf 3162439) (lf 3162439))) (node (node (lf 12819095703) (lf 116561118134336) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172895966150788) (lf 1026943867054456922) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076604459) (lf 134706147213400) (lf 61030076604459) (lf 61030076604459)) (node (lf 1105931) (lf 909817290588504100) (lf 1105931) (lf 1105931)))) (node (node (node (lf 581639) (lf 109960491499572) (lf 127556502880324) (lf 581639)) (node (lf 130303739076749) (lf 8412724198492798189612) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 1130517865612050452) (lf 6376005711) (lf 6376005711)) (node (lf 2056381) (lf 909801897425715208) (lf 2056381) (lf 2056381))) (node (node (lf 1695903) (lf 116554273030155) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925158) (lf 8265060179407863906358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135254830104774) (lf 138004682096672) (lf 135254830104774) (lf 135254830104774)) (node (lf 3211553) (lf 7010501419716539875348) (lf 3211553) (lf 3211553))) (node (node (lf 48930482233367) (lf 8412724187497681911832) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691421881) (lf 8265060189303468556360) (lf 106115691421881) (lf 106115691421881)) (node (lf 195719848542244) (lf 1130514569895690302) (lf 195719848542244) (lf 195719848542244)) (node (lf 3342673) (lf 7453250302382673575962) (lf 3342673) (lf 3342673))) (node (node (lf 11476967587) (lf 123158993305676) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 1130484879457419272) (lf 44535120453701) (lf 44535120453701)) (node (lf 909359) (lf 5534689829625983565832) (lf 909359) (lf 909359)) (node (lf 918817895927611416) (lf 7305793449980110340134) (lf 918817895927611416) (lf 918817895927611416))))) (node (node (node (node (lf 548883) (lf 13690830855) (lf 127554758049834) (lf 548883)) (node (lf 1026915284114751620) (lf 136354877866086) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035209) (lf 1103492968507588616) (lf 128107132035209) (lf 128107132035209)) (node (lf 2023669) (lf 1044917586049024008) (lf 2023669) (lf 2023669))) (node (node (lf 106507) (lf 918836587893719098) (lf 106507) (lf 106507)) (node (lf 16040452267) (lf 1008916274136809524) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395977) (lf 1130514567211335702) (lf 53331750395977) (lf 53331750395977)) (node (lf 3219847) (lf 1044916486805815308) (lf 3219847) (lf 3219847))) (node (node (lf 1812111379) (lf 123155503644696) (lf 1812111379) (lf 1812111379)) (node (lf 1414164371814563866) (lf 864793389076840506) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6376087579) (lf 138001058676774) (lf 6376087579) (lf 6376087579)) (node (lf 3211569) (lf 127553281654804) (lf 3211569) (lf 3211569))) (node (node (lf 10404368998033136959498) (lf 13422362676) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15235375299) (lf 8412670172889455689804) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643239) (lf 1130514570432561222) (lf 128108608643239) (lf 128108608643239)) (node (lf 3441003) (lf 104459510726688) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597587) (lf 16644104312) (lf 936859785516154954) (lf 1597587)) (node (lf 1400875) (lf 837764094731173932) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 1130493675819008012) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2040053) (lf 6272640657369000624136) (lf 2040053) (lf 2040053))) (node (node (lf 11610988677) (lf 1008911876090232843) (lf 11610988677) (lf 11610988677)) (node (lf 12282388643) (lf 123151745499188) (lf 12282388643) (lf 12282388643)) (node (lf 1008921229187940496) (lf 1130514567479771162) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3178765) (lf 828753600296828940) (lf 3178765) (lf 3178765))) (node (node (lf 117108257235091) (lf 7527091320773662916632) (lf 117108257235091) (lf 117108257235091)) (node (lf 1581245) (lf 1035930175722438714) (lf 1581245) (lf 1581245)) (node (lf 12913153249393756454942) (lf 1130534359494672422) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3473723) (lf 855785094336987158) (lf 3473723) (lf 3473723))) (node (node (lf 2214846487) (lf 12214681654) (lf 2214846487) (lf 2214846487)) (node (lf 125907840344261) (lf 1008922871206723668) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266164902) (lf 1103512764146368586) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3449251) (lf 765702102512386084) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 94564040146955) (lf 1044946176975650878) (lf 11074084997)) (node (lf 837765199679471754) (lf 918828889097732140) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 112713566560397) (lf 1130493676355878932) (lf 112713566560397) (lf 112713566560397)) (node (lf 25233924214) (lf 855758701897170952) (lf 25233924214) (lf 25233924214))) (node (node (lf 1187979) (lf 1117002668079775816) (lf 1187979) (lf 1187979)) (node (lf 101717107957911) (lf 864791190053584950) (lf 101717107957911) (lf 101717107957911)) (node (lf 117112149942421) (lf 138001863180320) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162391) (lf 909804096448970764) (lf 3162391) (lf 3162391))) (node (node (lf 10671562903) (lf 900803495471939608) (lf 10671562903) (lf 10671562903)) (node (lf 106115691372703) (lf 1008911876090445888) (lf 106115691372703) (lf 106115691372703)) (node (lf 17181712592) (lf 134703463465030) (lf 17181712592) (lf 17181712592)) (node (lf 3293511) (lf 8191246163922941165590) (lf 3293511) (lf 3293511))) (node (node (lf 10625612834976808763408) (lf 12885770304) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12027628456416746422278) (lf 125351439925338) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1630361895557480490) (lf 1130534363252768862) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 10201653272) (lf 828755801064947750) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 1630343) (lf 123154362794036) (lf 1071965570348023878) (lf 1630343)) (node (lf 1062952877763674252) (lf 900819985864507444) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7449731147) (lf 138004279754772) (lf 7449731147) (lf 7449731147)) (node (lf 2007277) (lf 127552476348424) (lf 2007277) (lf 2007277))) (node (node (lf 1140957193) (lf 123154631229530) (lf 1140957193) (lf 1140957193)) (node (lf 9076653868811560468630) (lf 8412670160794827784246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135254830006422) (lf 134702523777060) (lf 135254830006422) (lf 135254830006422)) (node (lf 3195173) (lf 1044928581970771988) (lf 3195173) (lf 3195173))) (node (node (lf 48929945329673) (lf 11543150636) (lf 48929945329673) (lf 48929945329673)) (node (lf 1153027620231151800) (lf 8412670170690432434248) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108474425509) (lf 1130525565012131902) (lf 128108474425509) (lf 128108474425509)) (node (lf 3227993) (lf 1044943975536443418) (lf 3227993) (lf 3227993))) (node (node (lf 12013854883) (lf 14227816532) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 1130488177992351752) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927759) (lf 6124985639985762959368) (lf 7449927759) (lf 7449927759)) (node (lf 1026904286984699928) (lf 8191246172719034187814) (lf 1026904286984699928) (lf 1026904286984699928))))) (node (node (node (node (lf 1138821) (lf 14228185172) (lf 936853188446388286) (lf 1138821)) (node (lf 10846928735012479320070) (lf 94565113954348) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1044945627757707400) (lf 134699301928968) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2007219) (lf 101164196823048) (lf 2007219) (lf 2007219))) (node (node (lf 1155211) (lf 1008908577555300359) (lf 1155211) (lf 1155211)) (node (lf 1071961176664260774) (lf 954875276826345524) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 101553310987325458780586000) (lf 1130525562327777302) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3318163) (lf 6272586616372495335436) (lf 3318163) (lf 3318163))) (node (node (lf 12013707411) (lf 136349643374616) (lf 12013707411) (lf 12013707411)) (node (lf 105015911276699) (lf 9150449853951027707962) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 1130511269750145062) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375413) (lf 7305604289999667413014) (lf 3375413) (lf 3375413))) (node (node (lf 12550627475) (lf 15033172020) (lf 12550627475) (lf 12550627475)) (node (lf 55530505183301) (lf 1008918473160212556) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805324288199) (lf 138001997561926) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408241) (lf 127556502716448) (lf 3408241) (lf 3408241)))) (node (node (node (lf 872488965) (lf 819749693805658123) (lf 999913478834339920) (lf 872488965)) (node (lf 58827831861283) (lf 864785693569187884) (lf 58827831861283) (lf 58827831861283)) (node (lf 1679437) (lf 1103490769752735756) (lf 1679437) (lf 1679437)) (node (lf 8121147495) (lf 7674593206973476683784) (lf 8121147495) (lf 8121147495))) (node (node (lf 7527046280383705464964) (lf 105560230330375) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 837769598262853778) (lf 123152416636980) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14295916739) (lf 134705744920602) (lf 14295916739) (lf 14295916739)) (node (lf 3293453) (lf 765688908372852748) (lf 3293453) (lf 3293453))) (node (node (lf 117108257235077) (lf 819738702179123224) (lf 117108257235077) (lf 117108257235077)) (node (lf 35738356244527) (lf 900825484630753344) (lf 35738356244527) (lf 35738356244527)) (node (lf 1843297) (lf 1130511270018580522) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 127555698081814) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 116560715481146) (lf 4228112411) (lf 4228112411)) (node (lf 125908377247941) (lf 1117009263874228308) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835915977) (lf 1130525566220091472) (lf 136904835915977) (lf 136904835915977)) (node (lf 3219847) (lf 127555698196516) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 94565113888779) (lf 1071961172301512766) (lf 13221601413)) (node (lf 24741897609229) (lf 8412670155297269645356) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062963875027697860) (lf 134702523645972) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 141303956185273) (lf 7453367386077380771848) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1695889) (lf 112159514902604) (lf 1695889) (lf 1695889)) (node (lf 101717107859607) (lf 9150449851752004452406) (lf 101717107859607) (lf 101717107859607)) (node (lf 134154714382484) (lf 134704133701664) (lf 134154714382484) (lf 134154714382484)) (node (lf 3293463) (lf 675621310113693716) (lf 3293463) (lf 3293463))) (node (node (lf 12282159251) (lf 954846689926742040) (lf 12282159251) (lf 12282159251)) (node (lf 864796144299327662) (lf 8412724209487914467392) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15504023779) (lf 138002669437008) (lf 15504023779) (lf 15504023779)) (node (lf 3195211) (lf 1044949472826228758) (lf 3195211) (lf 3195211))) (node (node (lf 87046201075363972919787536) (lf 13422510152) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12027736546106338197510) (lf 8486529217773582450784) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130307430383788) (lf 5534653800828964536328) (lf 130307430383788) (lf 130307430383788)) (node (lf 774702701744422923) (lf 909828290939273254) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 9740205138888510980100) (lf 900819990360948790) (lf 127556905533514) (lf 9740205138888510980100)) (node (lf 385067) (lf 864793387331960884) (lf 385067) (lf 385067)) (node (lf 14027448523) (lf 134700240994326) (lf 14027448523) (lf 14027448523)) (node (lf 7449862207) (lf 666609712812425228) (lf 7449862207) (lf 7449862207))) (node (node (lf 2214731785) (lf 1026943869403299936) (lf 2214731785) (lf 2214731785)) (node (lf 136902151184537) (lf 1008906378532306998) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332287332377) (lf 1103490771363348516) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260711) (lf 855765298966937620) (lf 3260711) (lf 3260711))) (node (node (lf 101715094462601) (lf 109962706092076) (lf 101715094462601) (lf 101715094462601)) (node (lf 1597507) (lf 1026930672914874440) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 1103490773510832196) (lf 128108474179749) (lf 128108474179749)) (node (lf 3539291) (lf 90165859352608) (lf 3539291) (lf 3539291))) (node (node (lf 8338730055520019054755) (lf 136353669906516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166948361) (lf 1130493675550572552) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040706222) (lf 7674512142180183867400) (lf 16040706222) (lf 16040706222)) (node (lf 1116976279532273688) (lf 999890383050309670) (lf 1116976279532273688) (lf 1116976279532273688)))))))
set_option maxRecDepth 524288 in
private def p38711 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45228cec6f90f7a1bb28cdc1d7233303548cbd15f0dd94636337866b0cd246061be835e847b456c6a8823d00e203a4615918719dd08f68ad8d51047a096c687825d189a4604677918d1856461e034810522da09fc04d918703a6073c0e58dd7194a330c8aa816d232b04648c9c0d523231b1c8c7c69b0db6052a8c3c27f013619a41b3836305b60b641b48ca51a6e05b40f49186a31b0174337810b041e022c01a81810356462e0e5913aa30308f48ad8d51013619bc33480dd01da09f414c8d3703d2096c12e8d0f189a01748c0835f06d233bc8c48c2b0116083c0c08035227606aa8c4d18702ca05cc0b68c7b194a046c0b15187820a45b403681d70dda1bc4349869b0d861be435780d50442020403d858d07aa12540228da91b8e43046ca518181ba456c6a8823d04b6343c12e8c4d053234dc0f4827d01da0b2c16d918119494616036821f0df21a4c355810122da46140b6800500f5460602e820f006a44ec66181bd02324604677918518560604045518580da05b40a4821f23071b743cd86fea30319bc0d5517f829201ec8bec6d722f71ef435551778dde45c63df86d0a2df10fc215515b8cd2450e051916ea25b115421c50d7822604648a14801814a435a354c69f0e0108f63158621130a44b411e81d30396375c661851f1b7208fe87884f8847b2634334897b100e45c46a8823d047e1aa44c4855b100220144c282190676456c1af836305960a6469b821f0dfa1a6c363917701aa45e60828ceea2ef455421386870ba245d63e387958f821e528adc369131a19a44bd880722e2354411e8801100a0864677810522c211a48ad512d900e200c337866b039e458c0d5811b225a0df416d817d02c545ce38080d50d3e1b2a896c669225a0d7a8b1c66922c545c6334916f852a094a10cd16d19dd08461088023043145b60d98669036a06dc6618ca522d702848b140cd819e03348b4c1e9043d459e29e8dd6a2cb44b46525163824606828b0c2ab01aa1c548afc7bd0d85457608482ab0e2a1a4c36180d508d611b48a9515b820a0aac38a871b0d261a7436186f301aa45546eb91598a7a455e29f81dca2ab11e423a91539b5243c46dc46a98d520cec850898e89ef18ac27b51518cd2453e06d80dd06cd452e03a829903da08b2354c6690d520d7c8a5913d1856359c17f8dd119de05e4483514b9bb61704354866906be359c17f8dd1229633ba8a6c0710121452e4018907012205e461547a380ea0a640f6822e8d4b1a943d1514981ba451e1be8362a27b19b4314861900ae01642c448638c7a445434146a99bb644dc43186a914e9218e89b913d1ba219ac31086190cc60bf42dd82db194a218c491816f19dd218e6e888631b8e0fd41fd8da91b2a01dc1c3913490c7374433686290c32218c6d48077218244d42c49145804a00e4107486387f20fc46158d950f87016485f46a9a26e29b419d913d0c56188443186070f3a1aa43c987c30d0e1a0c29786090ba213cc28f81cf02be450e89d8cc290c7218c5278dd10cda124c1fa83fb080212646d48d9518562964878805908c644fe085808ea27b44f489f85c114ca45062928a6ca27f19b433586290c4218642c18661076e0eb453a8a6d10ca296421d84251b7144f631586190772136289dc669227302840d051378676428289ac62b0c420fac24684f2a2670e1c33590c107d612342a750a18c7a4282898c7c30d521ec4895512f85b2359a896c2db1acd44ae31e865686c318ac31084f486bf0d84076835e8e5f18ec1da84d88d4f1a9c3975129862a449e39886a90f62195a881d1030e61449631d8662a24707dc0fc8634a24318dc2df8660a23f442c88ad1150f8502ce0598466a23b1ec435487c3223718f434251198f66445e3e08720a22b1aa43d88658a22704bc16151118c9618dc34582fb0cc5443e31e8658a21b436401d510b8c8a1a12884c1d506d91ca63e28728a20f18ec25e813d09b544163e191038f8a1c7a880c2af05851eae3d586148d471a8c39682d0a1ff19a4193832905760942391c7b70e4543f605981aca1f70a4c12850f98bb20efc22f44b78d02181c3e187c50f3912b625680df096d43de0108037079143d61308ed0a1e713a4270812c886b0e3c21a50f1814a121c1c7843ca1df1a242e650ed8df21ef438a432b8cd20cc419550eb8cd20caa874c6490cc9439e19a867ca1cb0fd473650e38eaa43863cd86dca1bf0fac86ec5950b3e18d286dc0e501d600ea86cc1f103e618d286bc489087943563248660a1a7124407950d18c4618bc27950cf80e2105c04746678c6e199a866c071082a023a865c3d7093e1d3c3de8766886b0294243843489ef188427944f189ee189427850c98cd6155a863c54d0cf9431624184b501b614f2861cc190a3e308a85cc0a5071242e2860c48100ee10141c383eaa17f01c40878413011d42f60388481081a0faa85dc071021e104c04650b988a211fc21a50b7867219f285ac3370cf942ce14b8252a16307d412750af8cae15bc856c7b30f131f043c450ab8bba19f2854c5330a4211dc34050a7824204ac0d550a5894612ac07950a38c7a16e42f090a18cae1a0c84fc7b1213b1f143e1509b8c5e18942da85af053608b284cc6410cb1425e25f84c1007517a62f385e901a94256159833d0625424e0fa82930469424624c849d175d) (ReplayFast.packedGroup 6 0x349a91ac16d03ad48ce23b847b2463349c8788d22a38b01ac8e2522782260464913522f82120352916c2c122060c52915c7c50e6148a63028dc28d43040407d86a1225a2faa913d18b195548960778366988302948788439188211546cd5223820a04045fd52218582487e88c8656a43b06dc0de8ca6986f096c61b521b808201ea390c72105814866693858f1b2d1c5e38b80aca42f1efc35c5215859645a2909ccab196e163c8788cb4a42342743c3520f9b3613a46df520d813601b40f491e904861bec905c7bf0e0d473e8e786fca41301b48f45207836a481606a80ab24071b0c3de86b6a40319a42f28b3aa3ff01cc33791fd011a05ec0d551fd8cde014c02a81aea25b11fc8964ca988ee11ec6cb469f8df21c04349869f0d561d5c65451fb8d3647e636380d4a3ef18146a351f581aa1b0c36386930d361aac3a98ca9995201fa8f9c0d507b21b1c8f8c7af0ea547be38087850ead47b6036806f1a4547ae0f18256a3d307a411051e78b1e4792896c09f22594606337866b0cd218b431082f3230147961c283dea3c744ec14a91cb806a095a8c6c29504ad458e050916298c343c46d0400d801a46ac8ad918d18c234e28ddc6db0291318611e800d231a0a6403a866f0cd619a404d837d06be0d8c16582e901b606cc0e981cb191a33448dd91cb02ca059c045805518c1478665a90f1196d477e08c91c8a3bb01ec0028148a3b7015c86751d98152473615587178d721efc38b51c780aa022a8d9c0a508fe03ca8c6c2990cde19a416c91b306cd003614c8075001a07b48c6800d053208f4337866b0cd246148e381b303a6073c0e5837d06be0b2c8e651d7a3a203528e4d1c901a9474e3d786daa39b027c86b8c5723a647328eac5e513ad474e02e8075011605948ddc285191a3344657806b023204140a491bb23a31b6c8e7c7af0d8d473662b8c8d2397302403582850202334465791bb02da04648e4c6c921c205228e3c2990cde19ac3349146a38b0354363869b0db6054238ec69f0e39470e3028cb8a31306f40e08c9e995300241ec4c578132026c65646a18212040460e400d853219bc3358669001a1a8234bc7bd0dad00360068299013e435c11e80db0366074c0e781cb2312026c145869700ea32146548cc71a12041423e919502ca059c0b68c5717fe016c04551c18b9e147c503519580d646528dfc06b008603fc0b691bd80f6457e06a915f0d551a5e11e8299013e435c006918903ce072c0e781d3036603bc337866d04e601d412d918d0d2d46ee6468d6100d611f406a4697813e18146468d5f00d61a5c8968d5aa3630a6403a918d85b208b28c4c29900ea08b416c8d38a30f1e6c37446978516026c23b85cf14d6090c38386970d8a03540828ca70a3e33a28bdc66f053219ac33486a186c60d9c16c837c801b19bc3368299013e435c139823d001a0b6411486a122f6215469c51858cde19ac33480db228d45ee2f58a1490ab19a411c85f113891a864c685f11315003601a918b0072008c337866d0532027c86b8273043619a419d835f22a20d9c1b480bf01de06cc0e981cf087e10f40068c8b1902327c6428c7d192e0a1404d810508fa147c12d885522c10036337866d04e601ac006917b0b9e1a844db517b8516026c6818cdd1b62096c082847d22c11a8633485cf131a271c50382b30c8a0b3c39586a10e660c5428f825b1a1100366668cad1a96351408282850132046423e851f0019435e334917a847b19bc3368669047a46c404f90d7016a0a64139917b83ea095a10cc17f09e902d610c80b4a2f30b2c1b491b8a1db43b415540b5a1ae343c69b81e52362027c11e82590cde19b43348273052a095c01a918b1986026405a9179225d02d633482952362027c12b802b016a11a48aa80f303a6375a897c28100da19a406a91610d8e0da434d835f0dfa0b2c10f50d7a36208f412c866904ca354404d827f21ae06cc0e981cf1bae3294677915500d6041406a86c70d361bf48978d3722c245a41b482cb06bd45b68bd86f8a25f01d414c81ed225e08b28b3c1bd0291435e86b8ceea2cb16f410a50d7a2da04148c380e901e20a6469b806d22ca30ac8dd8165230a0b2c6b382db194a374486b81490dae1a4c37681d90a7e15148b35185a30e03a414c8d3722ca30ac8dd816500da04148b6866906be46341b4817f03ae329437690d70d261b5c0a55165a36208f41328d51230e0a6469b81e901d209fc04d866922ca0d7c1b49188a2cb46c411e82651aa207a413f82cb230a45928ddd1b100ba02d404551b9855643b410f51b78f7a1be28c3d1b1047a09946a8805d016a19bc335866906ce0d8c1be82f9230e30ac8dac071011546ce0e581aca36346ac11e51af8f7e1b928d6c16503ad46ae337866d0cd209dc13d80a3052a46aa05ac23d0cde19b433480d701ba02d413b827b235707bc12b40b5847a19a406d80dd06c60da48a880df01ae0964337866b016a043408584391b8e33bc1be8c2b1b7245b416c8069013a34dc140915ca19710fc878845708aa36a46ca8dc700de11b41c083ef234e375c244853d0a7e432a8d4c7bd0e9d469e236806f0382469606a91a38d8e1a6c3a983d68ec70354372869d8f7e1b12006c1970dca1ba434b869d0d8a1d8c06a800d085508f611e8d66a3431a4c8cfc6ed03b14526337866b0cd2)) (q (ReplayFast.packedGroup 6 0x458c930918b1902315401081b118a61cc43bf4c539062247434d816917f51cc6290924b143218f489390d68c171484335860b123a4a8c9258a190c7a435c39887390f8a1d143d887cb0cb2446c2a2852f253d1dfe940929c8c1705943058521106219bc3bf8c53025e05cc64682db18fa2fcc8c58021195f1a6c0d84c8d8cd2271c4db82b30c8a0b4439587c10e660c52629cc8d039e458c16d81630236314a646cc7d24c231423bfcc8d22c632ba305c5210c1624740b781670efd4a063e387c10e664a023bfccbb24c231c2305c5210cd2182c1b4835f0596271c0db8145140e20cc316862125420d8c13e829905e60bf486b8a1913461cc439c863d05621f143a2871f0f960b0c3428115020a1dfa950ca070cd6072c0e992a11979182e29089d70c164a8e94e87c70f821ccc86b529d940e19ac94e8a19223614bc950c531253f154c506529d8c32188433586628c1719a44e390d70e62182c3e28a190e3e492c48e89a302ce4a6e15882c28c17182c4d1512985620c52305c669138e1cc43e287b10c1626dc417c6452251182e17d82f91432247431e816f0cb11486669866f0cd60de44eb82a7020a32c48b18c91036e281c419866f0cda26343058d3b04ee09fc0d18c63022a435c39c85210e8a1f2c41750d78cd24a044e3482f8d061a1c322877f8a664712305ccb122c619a44e388350c5a188411b83170e721d143e585211afa1a0c14b864521ae0bdc4db45218e721d143e5877f140e20bc23e84770d0a182c290482f850a26345038833105e035436187bd0d6e149c4f980af017a30f294cc2571a752b3e1b4866915ba2b3a94bc669163a2b761a3834315b92b3e1a28acea52b091c38487af0dfa4a4e8f492918b1a17e2947c2b105814a366b784771af94a26050866925114a2e0e58366a5130954129803501da44ea8b1c1c922c54a1e01f8041187a068c631528585660d1c18a528382da05a462a5281862a0ac44d1527d853a33d624285fe8da31b443df86ac900b201467a5129856244a28a4ccad0b9e32da8a3c0db22912016402866f0cd619a414e927d228d430e8618bf6a4ff12442ff527d853a2014310862b01de073c0e9860324de460293dc48501e549e613f82811a2549de248853ca4eb0e1400d5273a1da0d9a938c47908ea48c2937c5ab09f149b633481cf05b60d9a402c80523c649b44c2829d0cd619a4077848509220d9c2aa82d9130e14c4698526d900a478c935c29d0bfd498608e918aa48307b410748058cde33d414e88052482060492481cb035549263349248a49719a417f82fd06bd49064028cf5053a4904038808b01be17fa924c36705f20d8a90ec073039e4872402ccf5053a2014876c0ef0bfd201667a829d244643b4140806d0cd20d8c1b4880522c248b623485fea1db33d414e828122b619a40d980c3225e0d9c1b182cb06d243b4066522999ba06dc64b521d85b6058a89fc2b1245944f690e8c7d036a3202897c1b3199a06d40db8cad22c6322a67ad24b04791a7612180d50d3a1c1a382c7bd0e0930de67a8c371875024631085f7047a478c91f80910fb318ac27a409180e208f43ec808b0122043c20792288fb308f43ec840f081a48a23ecd13d004a01c400686690c52188404980db01ba037c8a8836307d60bec2e685b08d37042c045469388f611dc238846900e231046548c431b5a1034029913e8bef492411e91e3247e17dc349847708f6489a349c23d23c648fc92485f7020a1a4c602809b24bd1a4e33480a3052a094c12b8259006a078c8c5912f01322fda2fbc1050cd217dc051829504a6095c8d5802b006a00e48c5869324c602643ec816d18f91a4e234847108ee11f421e8dad1b6204340e980f28bef041403692610d3611a4238847708f6499c2fb86930d5649a464b816d0bea2472934d0f11882325401f816d00f5499e6a290f11a85498604d87d902da322a34dc10500da0a1406a86c30d8e1a4c34d86ab0dfa497c645816d00f6247400385f10441497e036828501aa1b1c34d86fd24bd49268f1823d001a18a431092492446498466e90f10b72336c932c58f142b179450a526180da0a1404e847701aa1b1c34d86fd24c23334931c0a3052a19a4129825704b2078c897526180da0a1492fc5eb23d1497621c8c41087e00fc055525b83d2163c112525980da45a4111858f1a85495e06a9255a39e45a2929c7af0df9494608c91c4a49f322c62e8c05249b05a40a4524b8bca263267ac26104ba33d2924c0712482022c08792478c0a3382920c66f0042014c8c581aca47f19a403981cf05b60d7c8a8836706d20a5491f810501f6488c619805302fe022a91fd16318ae01cc3379241199a48fc0b2817f02fa301462e81d72436491637892438f5e1aba920d16300e619bc920923fa47e058a920c16502fe05f42fb86930d561bb40eb8bfb243631522fbc06d050a1b0c37c80d50bee47a2913cc1921e2305290dc06d2435478e11e8285001a19a4919923b23c6489c03981cf22c60b6c655835f19960da40da924102c605940bf8c0300d2466a920d1630cde48fe08d81aaa44f00348f1923b1912489c0db8ccaa47b181469551e38cd2025404c809b1956344c0e591e2a47704146655227801a3224035823d24660a1406a86c70d361b6c665922702de34ba913d227247301ac0a552378b9e) (q (ReplayFast.packedGroup 6 0x6cc03481510dba1e6c37f91dca5d3051427b52e1867e332a95bc34525e12b5e3348ad7068e2c5a357c16d256d0cfe19f816d01fe01a497086f10f5e1abc36d807b02da06cc03492e7800a052a970c16d01fe06cc0eb52d180d2010c03d52cf86220d3295ec0ef254303b42ff526fa4861c626eac25905550cfe1b4833f24de375294cc0ed01c219a40f181e925314a1e1ff8d74a4df1afc33482cb06be0b34658811902da03fc0d9806924de4a840ec526f8cde1afc0d6866905960d7c1668cb1023205b40d9806902961b5c3de86ab24de35d41f6853f01de036c2a58d7307fe12bc22d8d68a4df05b48c7c0ff223301a40404dd586d219a419f82cb06be05b435f81b300d232ac68d809902320cf4663c195231e1b9a619c16d01fe30ca61cc58d0c050cfe19f816d01fe06cc619c28122fd0cfe33786bf035a05b407f8145036603bc07080691956026408c92c50dae1b7436d87bd0f361ebc35586c90dce06540cb833f1a4e43c421c912d08ae348c6958d1f07ee011403e433f813206cc31686210a3e34c40e982f71a362b3c19f842701a91afe0d980ef01da038433481cb039a1afc9438dd51866346c6988ccb25e6344c944825704b200e421e8d27013a0dac0b692f525a2075c95b86f3259e1e6c62d86bd034602a461c4c33839a458c07780ed259a4b9c11f92e1186508fe310862b0136027411f8d4498674b340e681cb22c606cc0348c331a76333407f9119198e035288cd2cd01de03b4310862b052249bc6a84cc7a50e4b34666816d25f130ce94381cb22c606cc03492e925f644640b68cd318660a2401f80d50d861ef435b80a904b2097c95e8cc6a5d303dc97452fb80f2488c13f81b300d2035497ccdd5250e06cc03492f90d8d30ce61981a318a94ba60c6852101de03b407f810319c230cc89692e919b94af60f692bd041d4be63d786db029d4b9e9669287039a072c0d980691aee33a46a580ff01360a2497c80d50d861ef4376836b25cd4be60e680ef01da4a7c6d890f11b4211ec2ff8dd6a53f03bc076847308ee36846eb92718b56180a6ead271039a0b2c35f8d31259a352c0c6852101de03b407380e1045a375401c91eb087a375c2e78db0a4e31afc0e581b301de03b407080690cd24a7c9688d1b199649c49798d132512095c12c8039087a349c04e836b05064582979c6bf24e2072c68d92d1031a14840d980ef01da01a404d828901aa1b1c3d7875325e6349c2e785ff1a6d4bd601f80411872068c62d52f38d7e49c407780e100d243c421e8d2306fe0e241eb83f31a3d4a7e07780ed253e4b8623e85ff22a94a7e966928703964bcc3a787530eaa1ef43d7879b0d6e1b1c36e929f1a764b841458d7d23d635ea94fd2f30ea61ebc36392cd036601a497a8ccd01fe4a7c6a7809d23d6035497bc2911aa14bd697987530f5e1b1c0c68521036603bc076806901360a2406a80ff253e4ba62e792e8a5e74bcc94fc2cb039a458c07780ed01ce0384310862b045a08cc01c843d253e36d2979d2cd0596063429080ed01ce01a497985cf0466353c2c685a123ca350a979c2cb01da039c03482330b1a47949798da90b42376a979c5ab23d63692972c3f307b14a1e8b181cd193e072c64886bf1912328c33f8ca523d703bc07691278b3a180a35fd12700f2488c97281cd22c606cc07780e100d24a1c146917f223205b462a8ce9034630cc04b91dd0d7e1c028eec0ed01c219a48b4821f23d633328bfc06923ba1e14380821f002a001c8bf51dd80d21acc36f91dca56711f48aa51cfa39e088a943d2e5039606cc034928719a603fc0b692b300f54bc6334834315914bbe66e90f119b54bb6034816d029d4bae3cd873ca5d317fc67752e7836648d2972d2e5224d465e06a919703bd449e8b181cb192203b489352e5839601a4166928719a603fc0b6807b0d561ab43de87bf0d861b5c35c828125c3072c669816d036601a49708c63022a052a971c47501a94b860e58cd301fe07346bb81b301de038403481a3187a025c06a847508de11e492e8d6ea5bf2b3c58e470d8f0a1c3296eccc3062235423a4c7af0e914b6e0f78276a5b3046c90e47598e7e1d62901d20301a94b5e02e826525ab07bc10752d38d8a0352968c0ff19954b3e08b81151956458c64452cd81464ab288cc16922314b2e0f691b0a59301a407b80a900fa4b1e92186baa58b04640a452c386220902960c09b04811c863e08720a57f44ec08e81b0a57b19bc95dc06100ba06c2956c66925591afe3c286cb0d7e0354237847508f2497466e526fa4de180a95cc7c70e671f0439952b780d203fc0db81d702924ad68e986f0a5071e6c3854c51a27604748b1928318a244660b98c80858f446416352b38d561ef436b814ea5631ed43a052af868644fa956c1f50526095a955c3f319654aa619d8378a54f14f424684f4a24f458c89352a5839a458c27b52a383ae4a868c786f0a53f168427c529d80a606c264ecc9d25034a04640817917e54a060b8816f17f5327664e8ce502da3082925c2b10586487e39387450f7644aa8e3c0db01ce471a893c0ef039a327c33f90d78bfe3292646c5570a79314e0c081aa8efb1f043be47b58f6e1ed23bfc6cb01a91cc665891631921148633489c70cde19ac290833b06860de44eb460ba43e0b0a290c669138e19bc290860b194e) (ReplayFast.packedGroup 6 0x64c11d91a724ae0a7434c8d76a4af327c19f86690d3235dc1b3836305960da43578ce8a34f064404c80692602469c249927504fa0a7414b92e51a7613dc07b803f04ba480c05451a7a60202643369257014a122c21c843d06fe0e2423380a724ea09f414e92e5234e4c0a93ad31f24ad49b612d8804a4af4c0428f823b03260cfc33493091ade0a741b3836305960da43578cdc8477064c0c8823b0d3235dc14e9185a4da358235ccdbf013211ac35c8d4b050e495a35ccdbf08d602649314699813219a41888d4b01464ab414b932504ae34c46d881e303de0a3468480430d3233d46df469980d2040c23590d701aa163436286030f7e123c34a92751b4108ee980823b26060a74994423ba602147c0c98191013201a423c91852656124c242927d25ca35bc07b803f014a10e421e843f06fe02ac35d86b90f5e1efc34c86c5003608ec06a532b8a3e4c043368d5b014a122c21c843d06fe0e2423380a7265209f414e931525c94ca628f8d5b263f122c2ff4d5b9ade0a746ad518580e60cfc98f80a509164c9469d829d24da4614079531f9a8a35bc14a8d5ba4da356a980c51f032202643348311263e4c0405192ad052e095c0f193251b2e4c8c24085fea64f043413d53258cd2028c14b82570072122c21e532380d2365c6d68d27091e040c237828d0c064c862c690d6a63f0c440c8931788f2147c04c8069262e124c242931b1a8a333498680a5087203fc01f843f240e4c7613e85fea637121498cc2970bfd4c5e23c851f013219b43348d03014a122c21c843d00720dfc1c48467014e0a0c98a930d052e095a98ac099234f040c1fb91a69a0701a43348cdd1a8a36b407f80a3255a0a5c12b83f71a4e07bc1468d032627035402193118d8e490c03f530f988e44b46df4c4d989a44b46e352e59aee35cc61e851f25c94c366a58c3b1a8e147c8968d44867f040419f530b994a35f408c831103351b3636680d4a4a34944984cc9f0a3e325a983cca508ee325a982d26708ee354297fd2f725fd4c0e6b68d7721e2147c6b75301a4ce147c6a552ff9a760a2c6be52fd887e10e297dc16902954be6034816d029545262909149198510c62e78430a5ef0a2497b51f58cde06b28eac2cb045946ee921876a88530a2418880170032066c2148246867f03bc07685ff067d1afe03491f4867f46ec67780690d7e0cfc8dd800d259a4a646698c570366475466685cf25d2035436387af0ea64be2955c37f07124aac1eb52f9a5d203bc07080690be23374878843d19b60dfc1c483d907e6335a928c1190329475629091d51999477e9288c8aa3ab0c4433489c6a3770cfc96680ef01da0384337866b0cda17fc0068379253247548dd836b1afa34ec6a98d7b23be00e40f6843d04e635bc2e7898ca3bf0cfc35f8cb1259a315c0d980ed01ce01a4117822d0b420b2c16f8d6d192211ec0b691dea3770cfc07780ed0bfe0034335866f06f2475496692990d7e19b433492fb25f2330c6a88a2f04e607b419f92cd0d7e4b7466181b301da039c034822d1ace0b2c16f834d194a1cec0b681190f5e46ea97cc6bf067e4b3462b81b300d24be297dc6bf067e4b3462b81b300d235f497cc5ed22c1475607780ed0bfe0a9c97c91d51af94be6153866913760a9c07780ed0bfe1afc19f92cd23aa4b72979c16d258932a66548da908e636e2977c6c301a94b968968d6e945f0dac1888a2ea53309fc1418d3a867f03bc07685ff067d478662b8cad23bb07a486b515588ea11e48f044f788ea11e46b790f11ad90cfe27b81cf067e1f063e0828f0522346a3e0cd37051a35f219fc10109ee073c19f86bf036603b407080690cd21f046618cef1afa375c8aa809901aa1b0c3de86ab23ba354412b81ef1a1e4b440bc8dd0a3bb1afc6618099036601a48aa80d50d8a1efc37280ef01c20c440ca8199002e001428f8db921e210e421e8da9087e0e249038d95189a0fcc89691a71b8d1f0608084f7039e0cfc35f91dd1a6235dc65e87c11a960c4494c847708f631866308db0a5331f046a581e90d7e32f404c81b301de038403480d50d8a1b1c3df87af0e0e1d4c12385cf1b6243c421e8da106fe0e242c792e51b191f0635f8cbd013206cc07780ed01ce0384034866904ae00e40f181ef087a34246d8804308ee435c06a858d0b1e1b0c6d087bd0f81477608084f7039e4bbc8ee867f1a3547768ee81cf0cfe4a628eec47d036601a404c91dca5df13dc0e786bf0cfe32c23e0c6ab0f814b8633f8d3a8bd3173c2f452698b9e2ce227bc33f09ed435e8b982208bd310c400b8196867f0cfc0e88c8903a63244640862d0c420bdc07780ed0bd22b3c95b90d725de1afc63e8099051a03fc0d980ef00d24b8438087850d961acc06a842708e211ec9348c96a5c30a342f9c345043d17a619f81d119124bbc0e98c91051a18b431082f700d217a411092ef0d7e31f404c8c91036619bc3358379252e4af465285f325c14bbe07680e10cd2078c0f48257191517a6034833f03a2074c64886bf18fa320407f80990c5a188417b81b301de03b4337866b0e021e143658379252e17a486b52e988ee11ec97752e1851e01a408091dd81aa1b1c3d786fd0bd6088219fc33f23ba4ba40e98cd28f830fac1f6807e8f531f043d48614a3bb4b8419f86bf23ba329a978c343134d4776166828d0232)))) (q (q (ReplayFast.packedGroup 6 0x36ba99ac6e50132005c0ca532fa4324802680c4912655313624184911b8d1c5e0df818f013219a49978423014a43c42448439087a10fc01c83891a024cc4992825504b231348a98d8108e20114620871726693136878847b08da36546269185008a4b1c056533188460634337926708da351c68fd12d0359340624480a5087a0e241bf802d21e20cec0349331255a4c943e080d50d861b1c3de87af0d561d4c8c28d1f1a02348a68fc06907ae0f7c1f9858f1a3d4cc624480a5087a0dfc211806924ce4ce43a987af0d8e035413e931f25ed4cbe0df818f25fa4cbc998847b195211dc98284e901464ab49839233059a30cc66e5331a65e0a440df818f013201a406a86c70f5e1d4c36d9331259a351499d8d4309d2322c08c814b02e2352299dd2cd070a4ce603483d707f23522998d32f052202640df806901aa1b1c3d786db031e4cc499b851b1b2e13a46c68c96a66f01a469184e9191204640a581711a5d340605186c70f5e1bf436187bd0e2a1aac148833f00d219a499a825904aa00d40f181ef043e340416582cd25a232540b28162a66b0a44155836b19b54cc61488099037e01a406a86c70f5e1bf43a983d32662349c90c822100320f7a998c09900d2035436387af0ea60e14979933107ad4cce05186c30f7a1aac034866904ae07bc679804300fe4cc61fc8d2ea5e70e1403480d50d8e1ebc3a992f2a61f0a4404c81bf00d2035436387af0ea6351468993311a8613a4987533180d2479a997c18f25fa0cec31686211aa236e405192ad1a6e4cbc654842709d20bdc6528acf02320b343578ceea65f354405192ad1a6e0cec3e081bf013201a406a86c70f5e1d4c9968da909d23634652532d870a4cb41fc8dd0a65b01a41eb52fd89224bf4995c29b0bfd4bf624881bf05064bf499184e92632344c6a48c8b265305c4993c2cd22fd4c8e98b8d971a8611ac98d8d9aa62f11cc2368d45263636b297ec491037e026403480d50d8e1ebc3a986fd25fa4c446a19303262b0a5c61c5311892206fc04c84e92632344c987cd8d19154c0e03486691a46350c051829704ae078c11052fd892201a4681838507be0f5c2c683f90c060a5c6a44d039a8a4c6c6814d8d82320b348e2418f831e145c98890f11b42363498793011aee4bf46eb9303051611ec04c806903d2163c86b5301a61e02640df9300a61f03dc081930ea603375c14590f11b4211ec052806901aa1b0c3de86b70c0a36fc896847f25ca311a6c6c18f0a2e375c98890f11b4211ec05280991a964ab4698828f0b1e04049808d77037e363487886bf1b4136368788da107e60fdc6c690b91b7d2cee2dc858f16754c4628b851b1b614c0e0068d30a603026419f80690cd2028c95682951a62095c1b3828f03c60b2c10f87010f0a1b2c06a92fd836a33a2979c58f07bd4b9612e92fd04754a568f18d16a4af0d9c17484f89afb08f46be518580d236a46ca804507e601fa11dc03f0159064e0349168831f026403481930476063c05290f109164c9421e8da11a960e246c6804507e646146df912d188e03dc98f827d053634c412e81e9048201fc8fdd2430e11461604c8069020611b42ff827d053a35dc0df9274831f08ec0c9809900d236c40c78485230a09f414d829d052e34c46bb8d4b020207a40df91fb084e4a528fdc4851ab701a46ad518599ea063e11d8db1013201a46df810308d6063c078827d05360a7414b8d311aee352c0f481bf1ab5063e0c785fe8d3311ac03483850d311ae6034869987ee0f620c7c23b1b6236fc072848f1b420e141fb86991aee063c6a586b9230a4622684d16923ba1a7a35cc669067e0d9c1fb823b1b620e14235806923f60b2c6d8846b0206026403487530eaa1ebc3cd86c70dba03541438d3105d233a49799308831f0cfc3348367059636fc081809900d24ab412b8d3103c607bc684804300fe1aac3de86910036063c35c46998476123c6d083f7070a03942358103013201a40df86991a960a2406a86c70f5e1d4c8fdc3d923bb16342fd469980d219a495682571a6207bc14693131a1108ee34c849304760a5c14d827d01e2038c28f81c10132495c878843908a210f41bf92e5020201a42fc858d23f6477469151fb80d211e48fd80690ea61bf41ec83f323d2347a972c51f03820264034930d24ce34fc07b803f08f24b9292bc297053609f407880691a8a349c08091dd83d217e42c6853321ad1a6611d829d04fa03c4071851f0d324c0c6b78d73087a0dfc98a469984760a6c13e80f101c6147c0e080990d32495c878843d06fe0e2494891dca5cb0fcc93ad31101a947760e0809923ba366c6c3810108f20fcc35f51dd83820264034810308de4c548ee8d22a4af01a46d68d27020611bc0f48d5ba522435a34cc23b052e147c0e08698847717fc11d851f0c4218ac247848b1ab613e26dac6690146095c0158db4847733d411d51a7988609dc12e8a2e9b6b19bc33686690146094c12b80f303de4c9a11dc19304760a2498f851f038202640348dad020611bc06a86c70f5e1d4c8d386030b1a495c6cb859b1b69495e237806907ee0f728d3c0990a3e36b408181c100d211bc06a86c70f5e1d4c36287bf0dca123c6cb83f7032a005c1eb423b8a3e070404c823b264a1a6698b9266847719a46d68d4508de028c95682571a06078c99141938322) (q (ReplayFast.packedGroup 6 0xd9c05a82cb24b64a528c0c1931a1233cc11b809900d203541e986210c5216e41fb918123ee34c468d8d3709120c4499a932ea30308dc68491f72302346a8fbc09900d2035436287bf0dca1b0c3de86ab031e063490c807f0b1e00146be92dd033534263e08285016933ce336866f01e20394334849303262714129825703de09ec01c809900d2035436186c70f7a1ebc355875319e618149968db899e70f4c21d84570c0a46124e2d1f71aa1064e07883f7067e01a433484910326033c0e093571a620d8c1b3836905961d3c6848d4a8e9f03c4072866904ae094c0f182592371064e3a7823724f21d3c19f80f10cd24c4c1b382cb0916026403480d50d8e1ebc37e89c50326349a4e2c09900d2432a3a7c66901e24c4c24580e507ee0264034936104ae07bc9b382811a4e33cc021807f0d561ef43a789c4a6d301fc35587bd0e9e0f5a9b3c0f101ca19a41fb833f06c60da49b0825304b201a48b053619a260a048ee9218a6ab0c444e05313891603c407283f7013201a4334935526ce095c0f793611a3633ec1409312a6c30fdc04c806926c14d5624580f1013201a413f935501a94d9e2459365813201a469d936185061c5c06a4cc7998e4d7c9b0936324d319fc93453639ae612046b65361a6be371c2408da8a6bf12142478d9aa6bb12442428dbea4d319a46d08d4b1bae43c418892691b614c060c780991bae352c98093591b6135662478d58a6b74ad40ef5359870a10c29abc1bf038235da9aad1dd26a71b1c3d787530d8a1efc37286990d7217dc6b751cfa39e03529a4c28722d14b9e5ed8d7c9a3f06343378ca91a3e366a940c17903b12f6e2c785e517b549263df875e8873029421c4d8780d20fdc6c3523f88de11ac630521980d2035436187bd0d5601fc00390d6a3c734c48c0c67f1a6d44f618881989b0f0f4c1eb83dd06fe0e1493292191b7127168ee86988e2f01a436286c70f7e1ebc372875307ae17de0df818f0132005c1c2819b0622340a0c7c101031e17dc940829924fe00322fbc9c5031e0cfc6c3853d0a7e063403c866926a6178438b8285247e43c4274913d230232748f185f725d24c1c08c8c3325f20b2c36b835f0f7a0da437681de8bef178404c806901aa1b0c36387bd0f5e1aac36d85f7052a497c03d92e7191517de19f8079249217da91fc6210c56348c66d84f5036a48fc6ac4717a6a617844e287171ada4d24878928ca6a7361c38b8d7d24d64a029a8d26b1af94a060c787171b0e0cfc29e89c50a7e01e46b68d7519a613a494081b51922046497c91a10dad4d263e09348a697432429e5349938a063c38b809900d235b42748c911aea04640de8171232527166c38717013201a44e2932b1afa003423d8d7519a60a141fc81b502f2035436186c70f7a1ebc355875300fa00241eb49c587a6361c38b809900d218a43108669269235f42dc847b1a5e0a143a987af0d8e03540da81911996163c4e253499b0e4d2498e934b08e61c5c0c6866f0bfe0a746b9934f9a3e35ba9a5cd870e2e4d2c1fc926b1ae94d2e6c3809900d24d2c9a6c0d50d861b1c3de87af0d561d4c1eb800900fd4d2e38b81b50bfe0a7466953499b0e1c5c9a4932b1abd4d266c387171abe4d1e1fb846d00d217fc13e829d052e34ec68d81e9267e0f5c1bf838524ca35ba99fc7570f0a1c049488220a6730ba41b34d2f88f60f4c0348d2f06fe0e14932921926720f72932c0a5087934be23d806907ae0f7c1fc858f1a5d361e38b818f092235f46c38605198d361e38b818f092235f424684830c5218846c38d73001a34ac2dc9264a40317ac90053358d8e1ebc3a983f700d2367a865c0d50d8e1ebc3a983f71b3f0e141eb4d87831e124438b8d5f8c0a35f238bc1010e2d331e241848d1b352cee6d68dc70b9e0f4c31486210cd22cec6954717998e1c5c6af4d8188e24cac8a94d5f814a063c244843d071243c46c0837f087210fc0c6866f1abe011403483fd00fe1ab43df87470a4a0e926afcc41014e06b238bcd9f031e331c2448717051211ec23690cb26561a460528489087a0e241bf8037005a1a44896866f031a06b2348c28901320cfc0348d2b1b0e07a402283f300fe1aac3de86910df2006c8b4811702320b2c6378c9b02c605f46af50cb814a063c244833f087202640c6866f219606b292ec3fd093d367e66380a5031e122421e838921e20cfc29e8439087e0dfc38b8289013206fc03480d50d861ef43b386c70f5e1d4c99a86b70a7e49746cf8401093d4cd603483d71b170fe41f98d8a998f1c5c18881bf031e0264034933526864cfc6cb84e9192e36bc08c8171198d49c614d9270a67f063c38b933526860cfc234853d0a7e0c4414481bf013201e423b8427268e4cac654933f09d21b5c36e87bd0f3633bc64e86ed0e16077c1538244a68f0cec337862d0c4219ac334934709d20bdc567837916394d1e19d866f0cd619a466d8379268b0dac58e5343867e11a429e853f037e01a4239933919ba36bc0bc836b010302049a0d24503bd4cd638b8289037e063c04c806901aa1b1c3d786db266a146c6cb84e9192e04640a581711b5d4cfe034933b0232052c0b88dd0a67b483c64d532180d24c8299dcda909d232926c6c1bf0132363299ac717051202640df806901aa1b1c3d787530d8a1efc188851b26724cd41eb533987f2) (ReplayFast.packedGroup 6 0x17fa2d8c0b508620a7493e833f0cd20d9c165836306d201a46a380a3255a456c12b8d2b04b2078c14091b88863063c04c80691a0610c4966929901aa1b143df86e50ebe16c438a8b370bee35f46b690f10bd235ba2fbcd030bed2cde38a85b1016a340c04c806908624b3494c80d50d8a1efc3af86c30f7a1adc0c78b371ae635f49ac8d6f014a44b423f92e518792cde38a8d03013201a421892cd2532356238ac431259a34e421892cd1a76340c94c818f0cde19ac38a8717a56e0de456b4715a59a026416582df23bd16c605a8d03013201a421892cd2532035436287bf0dca0a6c2d887151ae61214301859d1af51c560c785f7813244f22d8c29b259a351c24286030b3a353a218c0b51a06063c04c80690bee1f0406a86c30d8a1b1c3de87bf0f5e1aac37287070ebe1bf438b85b10e2a35cc6b68d1b1afa43c46b791e9086216341c18899a18235a238ac18f016a08dc66387c11a06026433483111672066c00a824104ba310438a92371a6d1c566818099031e0c440cd8005022619a444c833f00d245a48f4807b059617ac0b28163261516c638b80b51a06026403485f70f82035436187bd0d56063c19f87151ae635b49b18d1b1a7643c46da8d6f01ba16c48608d69008a4a1c03f45b181aa1b143df875f0c5218842c685b121ae102c6c347158e2e340c04c80690bee1f0406a86c70f5e1b6c38a8d37266e2f6a38ac717016a340c04c80690bee1f040c78b3718721c542c685eb013201a406a86c30f7a1aac6d49189218201fc6ca83ff1ba130e638b85f7031e35449338423261e49a259bcd471b8e17ac38ac0a301aa1b0c3de87150cd2473c86b82cb03c64adc6ea82548e2f340c04c80690bee1f0406a86c70f5e1bf436287bf0dca1c5c59b83111a3635f42c791e8966f063c04c81988e2f18842fb862907a616e40c7871725ce346a38bc5f71a06026403487c101aa1b1c3d787530e2e34dc6898b371a5d2f6e33f8d30966f03c49994717831e02d42fb87170c4218a41e985b91a06026403487c101aa1b1c3d786fd067e30e459b8db501ba188431483d30b72063c5ed818f016a1c5c1e9809900d2035436287bf0ebe1b0c3de86ab230a42e46dc8ddb070a10446c04b3787a619a46a892590b1e0d1c59b4c39831e02d42fb87171a06026403487c101aa1b143df875f0cd2039407884831872095c67982529873354497093008e2f188431483d30b7234ac5ed8dc68bef02d468180990bee4d7c38b827f1b2e30e468d4d97813201a46acc0d50d8a1efc372818f22791c5e05a8d030bee4d7c38b93191a751c5e6ac80b51a0617dc9af82832632499c689871707da026403480d50d8a1efc3af80b526be063c2ff85f901ba4c846c3c4b1003245ba681c1bf036a334a2fbc5f71a0609fc0c7809900d2035436287bf0dca361c89e8d1a9b0f1b1c3d786fd090a01a49494d03816a063c33493551ae517de0c7809900d23564242931b263a34ec0df80d50e2e1b141f683f30f7e34fc372875f217217dc2ff8d0301ba36062158d5f887e12c26acc0b50cd234ac6a38d73051a028c14b825704a606fc679c1e304b246020c9d21f058102d60c7862d0c4219a405a846908da11c4235923f22a636049358cf321e213a46b78d2703264bf2679c47108da11ac8a9818f0cd235b46cb932526aa4cc20c9c2f7192e0c441668ac8816b33cc05a860519e6356496692ff013201a40c781931abe06fc06a86c50f7e1d7c38386e50d861ef4355818d1b3d356667981931ab247dc0df81bd1b0e4d5a8fbc60519e61f0404c806901aa1b0c3de86ab231201fc2008dd0a313026403480d50d8a1efc372818f000a065a8c0c09900d2035436387af0dfa063c8b0821f05964ada6cfd1531aa24b742148d9f093210aa6acc6051b5133ce0c9833f0cd233cc14e836723024cac16c8d58a30349ac19f8669053a0d9c165809900d212442478d231b420a040e0926301aa49546a14cf38326063c04c806919e64b3499592990922122c24793571b2e35b46a180d50d8a1efc37287070ebe10a4221842a99e7064c67981bf037a4d5c6b68d8789d23242679c19319e602646c38d1b26320a0461c8d3a9b0f026403481930506035436287bf0ebe1b9436187bd0d5633cc0c785f91b0e0c446cf819b002e005424c9321085648c26c3c19319e617e42c685ff052e026403480d50d8e1ebc37e93030b36353a679c09900d203c4248848f26ae348c6b6828d01aa1b1c3d786fd23ba348c03491e9260530e60f48d5a832730e40c980b5801a181405a41939872460461c8193259a33ca0c9cc390326026403487c11b0e460406a4d878d8e1ebc3a98d869873064c9358193265630e40df934698730fdc04c8069187209fc9a64c3998720a0c1408d1a9873064c1fb809900d2035438b9325052e30e49a947178132344c948921883271c5c8c08193259a1c5c0068cf3a5fe0fdc04c806901aa1b0c36287bd0f7e1aac3728cf31b3e0c446af4d9f831e0264034819b000a01fa679c6051aa11c5e0c980f1067e19a4248871726ae4ce48c447178922064c07883d3067e1884334862b24ae122c04c806919e609fc06a86c70f5e1d4c1fb80690e2e367c6b74cf38916064c96683f726c9064e0c98cf3230306fc6af4cf3832634240788099067e01a433480d519e61b1c3d786fd2302))) (q (ReplayFast.packedGroup 6 0x19a431587c10df21c5a365c0690d8e1ebc36d86050d96326a38bc0b500d21c5a3e0c0b500d2458c38bcc571986040423d80d50d8e1ebc3a987172556499238bc0b5198611fc8e145f589164caa0c7c07921e202d403485f5018603440c7848924ca0d841bf838922c632cc65a8d8b008a4da22fac28300f243c405280b5067e19a42fa8cb51a4604048b181a1023a31a22fac07921e2029419f86210cd218ac2fa8715a2c61be60d08037087a122427c45f5850613dc21180b500d2330c655921308f6040459b9265071232cc1f992190d3e004411044f7a1e202d419f806909164c949328037071244ec6598cb5195632b402283f3020201fc35587bd0df24a4a03cc0b50a421c5c27b92cd198e458c620871709ee4b34663866901420cfc0d0811d022604048b180b50a424bdc3ec806900f2454c64b8c6b1a8a05a404d87150bea035238ac069232101e638b84f7259a331c33480a1067e068408e81130202458c05a852125ee01a403c866f0cd6027461c871501aa11dc2138c7b02d20de4677818306d6251a38ac0b50a424b3461c80690d8e1ebc36d87150b9e317238ac6c70f5e1b6c0348cba89ef1f6438b87c11132458c6ad87170fb21f0444c866901420cfc0d0811d0202458c6ac87170f821f6444c80a122c60404334833f034200d4089811d09ee18b431082f7016a148456b8c3108ee109c38a4c31a512027433480a1067e068408e81130202458c03480d50d861b1c3de87af0d561b6c6238c3125ea322462d816900f530c604e806901aa1b1c3d786fd0d861ef435b8259016a14848b085e3256e435c1118425000e079416680ad190a09946184ad78cd2028419f81a1023a044c01b802922c633cc6814899816a330c65b8cb51956027423b88990386063c2748c7c9133040405a852100d2226463e82cd0bc6473a44cc0b509d22b5a3ecc717016a14843ec92cd198e458c0808c4125ee2262652c36b03ad2266663866901420cfc0d0811d0226458c1e98ca9016a14840348899013a035436387af0db630e465285cf19774bec63d4ca580d2317697d8c5c987330e4652489980d2351464b8c6b013605a48c947d98e2e1f0444c862122c60f4c3ec44f78cd203c412b84f691330f4c65480b5198632dc65588990372329a44cc09d02024bca38bc899265634e444c8cbb22c61c5c6adc1c30372320238bc8991a7232ec0509163067e040433481a1023a17fc14b8113050601a46ad8d131912316c693809b02d2052c36e879b0d921c5c06a4d5b913217e444c833f1a7232ec0509163020219a40d0811d0bfe0a5c089828300d216346ad91e9013607a438093210f0a1b7c38b8c971a9f0b340a847178c5a188417b80b50a4219bc33584270e2d31a664a8d4f18d1356e62e8d4f191532ee14180b5196e32d465581011ab613a463e8cbb03864ca26adc0b5263232b40f4809d0202063c65e91551ab534e61e98d3922c60d826accd27192e31ac6a7c2cd02d245fa697c66901420cfc0d0811d22c631746458d2f1a2534e644c80b5196e4cac1c28473016a0a0c65585ff052e32b40f48cbb00d20fe499f83d69a5f05a490d4899892222648b186210c56123c27c4899816a12440c784851132123c2348069196e32e465a8283013a432a68fc3852349340e0348ca518f6354469b8da903860b34020816903d2311c6e886d70dba1ef43cd86cf0dfe04d411284d10b1a36541f584071bb533ce33480a1067e068408e811322c602d42908069013a11dc2e78d1318ba322c0b482cd02921b743cd86c901aa03fc6664cc7816a4522630c09b23892f6e64586af199913de23480b50a4201a427b809b01aa1b1c3d786db188e173c6938c9717b631aa623c069194a31ec5ed8d3689ef11a407880e500d201e427b8d131916027416680d523a2493a620c1c3194a325c61cc5cf19152f6e166924c966f122405a8cc315af19fc65e489981fe040c67046cba5f631ba2fbd1a90d5510c605a833f0cd232c469d80a1086113de05a833f0cd232dc6a28431a39606820c7c1c3038e327c8b18cbc816b04040c780b50bee02d4218846924d502d6218818f0cde19ac33486cb09ee02d41888b390bea0de4677869186d62c5a05ac43109ee02d49468d7d21e211ec68f44f7886213dc14d922c89ef2b5c365843101a2034c03480790d222cdc27b8d1b1aee35b466984e91922327408c92f90dae1b743de879b0d561bfc03d91e9008a163444c4b378d960c44334818f13811a4656b86cb086206343378473269e10c423c8473016a063c1888b370d224d0a59bc2370cde19b43348db1225a09dc623825d146d2b5e365843108d202d40c7862d0c4219a46b9932b062234ac56b8d9b21e236b423a933d241e0b3417b8ac895af10c4234932b016a11cc23c8dad0d2236fa3afd2b715ad1b2e21880b5031e19bc31686210cd61b2c959871508f611dc98280a3255a318468f837925d243c427482f71ade1d3e1b58ad68e2b19bc3358d7d06f233bc1b589d08d9710c42d88d3b0d96499c211847525fa352a365d331262d16c623493188863063c21885b10bef08f42f28a068bd301a43a745b188620a7405a833f0cd20d9c2d8827f0bd233d416580991a560ba464d8119037a47122f4c5b104fe0cfc2188669053a0d9c16580b5013201a48b487010f0a1b2c06a81c126ba) (q (ReplayFast.packedGroup 6 0x34c2152c2a50cd20a5c051825304b20a0c0df8099111e349c66e806d06d604142d89160911f0a9414b90ed0cda19bc05182970cd2094c12b81ef04f6078c0158259050606fc04c85b1159e1244079810b111d2b3e335866f06f20a0c0df8099111e042c0798485091e15548f68acf1a56332c56b8d30959f02640df828318821b1c3d786fd23ba0882447c07918062fec911806d06d64582152d2bd05491c5e206808e887b10f4698851f18d110c6335866f06f2344c21e8b36854b0a946a2831100f23064038866f0cd60de466e836b0862042c02985f3092214f42ab808f0e1318a4310840d082e311a2f9c669162e19ac6d885310aa62c62218cd450cde19b433491a6854b1c5c2428283037e0264337866b0cd20de41528d1319960c441b58105111e2c7458b84270a3e035469886c30a7a1ef429f86ed03b90a96335866f06f21c5c2428283013201b421e853d23ea043456e831103d231ec0298bdb18fa3394567843116260a9412087090f5e1bf42f94b13890a19a458e84251626116c2528cd70bf22c441f88ced0b36336a567c62d0c4219a42398427159e336a218c06d037e026406a8d8d0d8a1b1c64087bf0f5e13a437287070ea610c466d4c7d80e219a41b58b1d084a2c4c252808e98f701e43348bfb1842488c1b58b1d162e10942138b131b1a116c2528bf318222c4427483f118292b3e58e84e905ee2b3a218c42908620f5a56ec4850a7a14fc335866f06f20a0c03c8669180a33346a4836b020a2f6c56e8b1d084a109c589931108b612946a18d3f07e22c425edc05300e22f6a56ec1bf013218b431081dd0de61e6c36480d5084e4c8c56e8c5d89d20bda39ec6c901a910f6036866b0cde0de414181bf013219a4348807123ea014c62e831118d2147c674836b020a2c7421380d50d921e6c39e92cf087a1f646b04c6980a601c4335866f06f22f6e316862117b5314628f8bdb97b631443af4c5d80a6029c038866b0cde0de4249862d0c4233349868c5b8e9e2f6c628c2f70fb305fc34d469180f219a46028bfb21860c4434847178e2e344c188866f0cd619a41bc8ccb06d62c5c28f87d91a61311e2da85f897b719bc31686210cd60bbc1ba875e8e2f1c5c141866f0cd60de48fa87d9033301b40df8099166e0c440f48c410d8a1efc3728707048209645ed9251033131066188ce11b7e04149714c3188d648ba5edc0530216027c310866d0c5602fc8ff845f081213ba59bc66b0aaa33346a58d4715af0dac44cc51f0a8e2d5a38bc0790e2e301242ac11703291c5e188866b0e2e1f662488c8c8f83173c96f433f8a3e19fc19f47178cd6155403c86692186308c60e8bfb0a8e2cd237cc079185619fc61146cba40602b22f4c40d09ef47f4047443d8a3e4c241668d30867f375c3358555067e371a218c3ed23fd0cfe33483110cfe2cd42a38cee831f05ec04540cf80a61a6a066c51f016b151c29b407980f21b2c03c833f0cd2033405280b5034200dc21e80f109120d8c1b38369059610c205ac0cd014a063c06180cf00f202d419f8669195613dc656829506c60d9c12b8369059600e42f4843c89ef02d465580cd21e232d4211818f01a2030c06780790a4201a4314862109ee08f42dc921310aa262c8f491ab0d3e44b41fb8cb889ef01e414e931e819b01e419f8669019a02840d08035231a03348b1807909ee1be411e46d58f361b5237cc18f016a148489785cf245113de03c833f0cd20a741b1836706d20b2c93f84318cd2028419f81a10226458c0c784310d5e07146744431990206ec64f40cd831e030c0678079016a0cfc034866919560334051915b052a095c12c836306ce078c8bc40cd816a32dc0c78079067e19a46638cad053a0d9c16580cd0e0217fc2fd8785090a123c2c6875719721a6465a418f80f2063c08084310bea0032218c18f014a0cfc33484f7034200dc21e80f108d2122c684843089ef063c8788079016a01a43148621195632d414084f7047a16e423d858f23c220b4931418f80f2063c365c33f22f5063e080833f0cd2063c13e86cb0142068401a825724f11b2e05a82811955063e0c78079016a148436585e704791b2e0c7846924d601e20c7c18f00f210c414a86cb013602746a246cb816a148403c818f08620a5414e823d00d2035436187bd0d5634bc2e7925f1a4d10c633480a1067e0684089803522c601e4034836306ce095c1b482cb18a22f6c04d80d50d861b1c3de87af0dda1b6c0eb81491901063e03c833b016a32dc655818f08d211dc9a8418f816a32dc04e8079067e01a433480d524c61b1c6638cad0f5e0a7437e921506cd01e605a833f00d219a403c8cb10e6202848b181a1020200d401b8113023a063c6b7843d01e211a4245847f091210c412b92ff1afa35dc04d81c50d9603520c7c0b500f21cc4658866901420cfc0d0811d18c605a40898029006a0404290809d031e346c9668d3b2532173c6be829b0e2a1be40e28d011aed1be603486f901a91c56234847324e235b237cc0690d8e1ebc36d91d50291063e05a80790e62063c0db8cd2831f01e405a8731196219a4050833f0342047463181690202486c35587bd0dae044c034814a80f302d403c90f1031e4b3494c85f50df206e41b09163194d1be687880a5016a0cfc31086690c561be438a8cb48df343c4052833f0c42) (ReplayFast.packedGroup 6 0x127c0828c548d8f458c05a80a10cd20684089869a8d8b027461880d5020a338234dc1c30d861b1c3de87af0dda1b6c0a482cd199648ec6524691a2c632040dc85f3820a0dac8cd44f784a601c43378cae887b04740c091c7227510c63af818d0a42109c04e828322c602d403c922317e62fec0e1836b01aa1b0c3de86ed235a0c02214c11502ce0522152c0791811094e02a866f2539033620684f4816b01ac0368c88811702d4966808b22920a6c2fd859d1981022e05a807500f2022c60680cd021e13dc03c8c0d082e35ea066c08b1ade02d49668c57054a0a6c67a871519a606d408292cd2532033c6b6806f01aa1b243cd87831ae64cac24880cd1aed022e335866f06f202d49668669011633746a2836b06222c742f98d010bca36e2045c66b0cde0de405a80750862022c08791fd0e2e02d4335866f06f210c4214808b04a647f421e843123fa01d433786210c561a6c0d5817b09e917a60f68214887b19bc966866d04ee0c4408780750c3218a431090bf011e105c2d78583067e4804337866d04ee19a46778c37145d0cfe0f6821284a7043c966929900ea35442f492cd199a0dac33f8d4b0906041423b81bf18ae18843158d4300de035436187bd0dda455c380853c848311ac23b8dc6811702d4335866f06f210c4966842923fa094c03a862d0c420cfc047808b048212342ab853d09d20f94076823318a60bc219fc66b01b6037c6464241a59a19ac3378379138a01d4310862b011613d40bf81590482359a129cb37067e0c44674836b04a510a605a829b19ea02d4067829b0cd619bc1bc8431037e4b3494c8c572656037c24891f5166e10f40298c410d8a1b1c3df87af0dca1c1c3a984290bf64b34067843d00ea16342ce869107da023a348c6f907b23692218d2cd0d223404218470183a213d237ec3e509e91be6239846b1b351a4e03c8c26887b19ac2aa866900de350c6d08d9b19b60c442a3889e819f123c93840b5816a32ac0368cb7013a32c414185210cde19ac3348379194e06e41b58105019e10f48a48cc3014611dc8b082590bc609540f190d6887b32c465585210c5a188421e8473084e32d462e874e887b04140dc806d013a035436387af0ea610f22d8c0a3216510f624885f9198216342cd91e51969033e05a8cb10cd619bc1bc8cab0506329c0828cb7013a06e40368cbd22aa035436187bd0dda0dac03c8bf7019e16c48a480a3087a33022d8c06d090a17fc2fc82970b1a4782067ccbd194e041403c8bf700e232dc290866b0cda32e42aa854716ae077c21281651692033c231419980b242ea05ac1991ade026466981b5016a4a346bd8d5319a6041468d806d0502035436287bf0e0e35f403c8c0d00e20a9408784170b62023c69d801f087916c61408079181a01c433781e90b9e090c12d825d19f630f402b8c530d3510f608780710cde19b4334841723b6023c011805304f60952152cd7d0c0a35ca05accd31a360a0403c8c0d016a10f408785b10a3633ec0f282a508e61a4c6b642a580f23034087851b19f607942488105036a0a04036809921ae4c541524603852e180a28dc0710a351a4e24881b500da17e42c68d7509d208846488701023205bc3c286df02950a9669d8105036a0a040368099054a03522d8c4910e11146e02b808e854b1b1c3d786fd09220a9221ec49125424d2a05accd3036a02646bb8475016a4c6c242810500da0a0406a86c70f5e1bf469d82a5850201b494940b599a606d404c810500da0a046bb847501aa1b243cd87830a3e02d46b942418cd20c443e04199854a0a0c337862d0c4219ac1bc81990482349c6dc8cdd00da0dac08285b11b62074417b85e5252d09060cc866b0cde0de431686210482074417b851b0ebd094e3348b17163a147c2e78dd683330a9414181bf013201e40cc8c191a4e36e466e806d06d6041421e85b11b6247d405382530a7a455c379879b0d921a4c06a425388d2094a2d8ccdd037e026495980d50d861ef437681dd0a8a36ba21eccdd06d636e4335866f06f219a46a283110bca2c720ccc66b054a01e40cc824123ea10f45fd8cef00e2014c0858cd10b6214f42ab871700f22fec02980710c4218ac3ec84f48b63120c923443d850606fc04c836b020a10f469b92330b6214f48ab86f30f361b2406a806b23da13a464445b19a6e120c91e443d820a0dac0df809900da10f423b80d50d861ef4376915904a701b4051866901e2094c12c9160887b01b4082836b037e026421e853d22ae1bc437987af0f361b6c36480d508e64cec08c8d4e887b01b4051866901e23134129825922b9090615291f50df210f412091e2887b014c038866b0cde0de4316862118a233a2120c10b00a619ac3378379087a06fc04c810500da0a0c23b80d50d8e1ebc3a9867f00e216c438b82408b6311dc03691e71b4110f602980710c5a18846eb851f18b50906335866f06f21554120924719dd09061b582410cfe18146df42419b8e22646eb41998cd619bc1bc82a5050606fc04c829f033210c403891f5013e042c0798483091a47b44e28311087a30c436287bf0dca1c1c12080150a36066a120c10b00a6027c3368241048e09642e780bf08be43346ed443d9676366a218c0790cd230ac6028bfb0b9e0c449a24199854a19ac337837908621a448fa843d23ea1a441418199067e))))) (q (q (q (ReplayFast.packedGroup 6 0x134409a4c3d8a9630e63ae919e986f06048da4add8202097456e4bf397e64462619c48f070e0faa618c6950e3d30ae1c083d8984f073c611c11b02c530860de8119247109d602380a884e309d433d8270983b0e1c20383cc9833438491c41d78afe0f320cac4fb03b102d608c81b50d761adc35e91d3016a1bcc0a4819503ae0b2c60ac30d06d20d72608c6970f5d3036086845b017d30261c383cc980b474c91c4c03a3f601fa5ffc74306d92fee1c6838b0c692fde14e836497e71aac34b923897df01548da4ad781f601241308ad697d7103c28d4bdb84c202a259dd21701512cde37f90e102a12c760b687c09633096421e42f58ca20bda176c2ed0c4e0bd2589d1ef07b12b7601f80a88e171c2c975834c810301a40404ad7812e4762365c0970d952b3e03690d6945f01b48e749c581f2481a45fc07721bd1a7e037869e913f06dc8df489981364b0a447c10324b908fe297823e90ab11d48f247c5812e4b223dfc07722691ef603b91328f6f18dc8744429836e10a23d7c1b725f11eb60db8c328d7311b435c423b812e08ea3d5c28724191e9e030820e8f4b1004872407f80d201fa03dc06900f501f6034807c832b02640ca421f80da087a056c0970159090e04d8242832f02640cb419b8132066a1edc06f07b50f6603783d88153025c054442d813a10b21ebc06f07ad0f7e03783de87bb01bc1ee422580da0892110c06d0441088e036822282a301ac0a8414d80d605320a7c06b029d0526035814888570274215442f813a10ba055c097015502be04b80ae848f026c1234245813609123cdc63721a9035603980d48f331edc3d5472d8f6e1cb23c5c7b70f151dde3d787768da71ebc369475d8f7a4bba3a2c7bd0eb91d0e3a287428e731d1439c47278e8a1c9a389c7450e251e4e3d287988f231e943c8475b8f4a1d6a3c6c7a50f191a563e286948ef71f143c9473f8e7e1dea3b7c73f0edd1d3639f874c8ef31e6c3bc46f38f361bca00dc7bf00351d1e3df87468def1efc37b46158f5a185234ac7a70c29006e34a801a8fb301b49a447c1823201ac8b34619836a18623c2c10b00a646d23c1c64722411d9632491248ebf028c87d475380ca433205fc09f017d161631c8584845b01d41164437814a10da21dc0a5087508d603a8234846301d4118422f80ea08ba119c0750465095e0518256849f028c1274251814609423a7c0a3216109560518254864f19a419346618c6e198226dc63b09b50fae03b83ea82c701cc0b1408d80e20232049c0710125160e31c85828b1718e42c545878c72161a2c4c6390b11137e31d84de89b318ec26c44dd8c761372047c071011d199631b86648cc718dc331432d8cd20cb2194c66906510c9633483248e7701e4913473182fa4b6238bc10f23b51c5603a90928e2301e4615470980f23082383c07918391c0603c8c188df301e460a46e980f23042372c07918091b8e03c8c028dbb01e45ff46db80f22fea36bc07917e51b2603c8bee8d8f01e45f546c580f22fda361c07918191a6e14e927a8d23176433e461981322152040c54b080202022f9c45b096114863d2871089ef040490d443d850604141b582aa884f1a3419a90aa86f703743004373820a3292129c1bf00da0b349624241a3a61cea0d0d2830dd1063e1bd867506e5052e39f876481ab01540c740b58f7a1b8a045c08b016a0a9406a92a5227503568b1811d030a13da066c09701f6098402480a8816b022c0c68079016a4b3494c80cd0e6230346b78cd300d606dc21e809d020a318c08a81671aea03540e681a123250356045818d0e62334c6318167020a35bc04e8079181a094c0db806b259a4a6403a80a10cde06c4218810b1ae6023c85f840d07da09046b48d6d01aa0e0c8d140cd811601e40668c1919ba10f4082836b22c6325c635811500f2306427b816500d6337491492a2819b02d4966866b0cde0de404580cd087a4a940a541a188ea4a7a0a5c08b0cd619bc1bc92cd2532033427b8165084e070c035825300ea028433481a10362044c085808f07da0904290814b0dba1e6c36487550d8a42fc2068cd719b60e0c1eb424180ea11a4079829b048210346544521811619ac3378379259a4a6406684f702ca109c0e1806b013a17ca213c09d259a4a64335866f06f2022c8b18c8106d6109c3488473260e033c64a4427a59a01bc45f8c95019e30e2066d16300f2488c5f98bfb03860dac0668bef022a059c03c916317e601ac95140cd80f23014337866d034604745f582772276097451e81cd0a2a308a05ac08b22c6063403c84270e6230346b78253087a18ac6ba8cd318c6059c68d828100f2303403881b7016a19bc31081b10216023c21880cd1ae510c6082809d1862152c8d086c2884f022c8b180b50c5a188417b866b0cde0de403c86190c56109c60c8d272452337464b8253087a0b34082836b09ee31ac21481650dae136c6d787bd15aa1bb426881df1b06152c85f8dac884f022c8b1862d0c420bdc335866f06f21d7c141818d0a4202d404e8427086210f427b81650d22070c34d80db01ea1b1c06a469b8116458c316862105ee19ac33783790ebe06342908427086210f427b816504a601c42128619011e0fb434d84170cc20c0a34dd163016a0a0c04e869103861b1436187bd0ece1b1c0e6869b022a31bc6388c730a86) (ReplayFast.packedGroup 6 0x47489c521589160e5c21b4dd1865e3742909c07300e2060a907c075045e00c4079520d8f661e242b650e78cd20cbc33e4773897a194431a47718d1a439a307c0552299135632585c70cc10f461d083d109aa183c309857123720b0a1e8c7710ee61e3439383d0a40f0e84901c55b0ad9480632884f2858f48043c6856f0c1218441638656a4031c943dc82c50c1a195a8ffc67306f145d62e891750d0147f611e829d0bf547ee33d91f7835a06ac02d80bea3b7157c8ed51f58ca213ba6c6c7230f16363416151ef8bca366e2ad8d9b0ba147b62f1855d0ba147a619c85dd017a09da8f3c3ad077a00ea8f2c34506d9478e7eb8fdf0b9e3fa28f0c78b0f41477e2af83e50b694776802825d1d8d476e2de85829d73098475c51d98932181a8ebd09d0d0547563d991172535474616191cf8e4e1eec32c51cb8c72176c33e51c3813e028c13b82710bb622228dfc56f23731e3439246fd8c9a1bf2800c2af24413dd61a390a09afb1ecc88b928e920b097475748c38f6a195a45cc0e301c202941b3808a9167156c2b748af813e00bc00f80a1028606ba455c3371141229e00f8031041d224e01f807a8b27164c31a488d8d4a181a39bc7930e6d222e2af86349113007c01882148d4f1a9c32b46a38d461f2243ec2d10d4f1a9c3dd4865896a118a1bbc87d005e03840b18145013e028444688651112224c1bb488981c2038c04f80a106ba1cae19b81ac86ef1cac19b8376910b027c05088818cf606b2395c72b10ff0ce4450472b9186441c43f872b115e13f428088b9114e155c25288b30a4e22aa395c6410566027c05180a1067a400476182d10e5606a488b812f0586097441e487fa20e221427e8501111621fc2ab84a51112149c44048c3814602847ba900306224082432c02f01c2058c446887d01c6228433a8339066e0d74432488d813e02840be81a890cb028c8d3888d1186219419e900104722412450c09f014206b243ec02f01c2058c04f80a1235a05f443e88a1234e224e33a81ac90fb027c05081ad235a219c43e8641055e04bc0a283370586224c38f87291af946b604f80a10351469e3248662a34719243458662a3430a4c0fa822ea33f017c05f519b93f627ac1cf89dca327056425e84d909e613d42468cb883fb07ec0fe8634a32318d40fe90eaa31b026c13f877ea31307b411751858672365a8c0c38b097a0f3c2de83c899730e1c65c517b88ee0e142c783dea2f3163c1ee516f81f604146f0516982e2053a8b3c6430d05457681483fd2079456624084b0a2af015c04651558ae6454e8568656a1f701cc87d51498ab615c289fc44508823a2a89ecd3f0ba544d635287b8a2670e1423983f9225f34041eb51259d2605c473d511f8d1219241808662a1f701dc2784d1b88da0fdc68d83dca1db00fc22280aa9d6b09fc1408eb4a1d301840a150e58b9e10b2620c04f1881437e051829501e5435e14c822ca1ab0ffc26885108da30ffc26886d100f9434e18f835ea19f045408c8e7c8da31b4409a50cd825244e2865cb3b0d59430e0359192a17f01942bf8214a177019401d50b38aca193c31a50b184fe079c12d8242a15703c406f822f0046023a6cfc4871b3d424e0db91d7029d376e0e58321052a0d726ebc5d31bab0cec11b83248e831c8c3a04dd1869e0ad41924dc7868e447a6dfc0bd036136e62ac856e9b6b1a2c33e4db18bca1a0a6d7c6890f3536b62e0879a9b53136431785829b4b0a541b24da1894a155a6cfc38f07d5366e2b6878b0f2d0f4616286110ae10f1e1e3802507a1365e08680be9b2b017c22b838907913636308856c9b1719441784d878772137a6c1c68d0a9d36061578d7d868a0b426bbc4bd09b535d61df85889ae71cd4391929a8bab17942ea4d6f8ca205642794d6d8ac600ea6b4c29506c5359e3d986588d2318e43484d61828213726adc5630ac200ea6acc3310cf93546958836c9a9f04f426d4d49877213626a3c2b10631350e0f782509a7f1ed43cb4d3b852a0c849454d3980da1d5c8f886a923f200441104d37813a11dc3ae4d318042083a697c43924ca0e242334d2b80c20852693d2170ea1348e1ec8d1b8bee01fa42ac06b10aa438c0a84d13808e01ac07c80a908521a5c35b434d85060dac1a64d098c720852681c04507e60f64680c5f700f933ee2ee846499eb037c06e85fe991302a464481d899e701648664cef82fa058a674c63521b200ec2b0821699cb070c166814899c3136c1e74cdd8316058a66dc0fd0096113c0564cd781e212c2669c0bd03593346021807e999b15a431a439187260e4431a4ccb8eb20f5a663cbfb0791330624083ea997b12f426c4cbb84b2084265cc40707d532ce237875c996301cc0e780f2995f4b1c0554ca983a2058a61bc055186d32961b1836506663292653c28b23f1329615a90ea993f0d4c0794c9b83a6320264bc4bd0e5d32562a5849e99230e041eb469b839e01cc34d4c8d83b202ac644d2170ddd32162488c4699030a748694c7d8da61aea63dc5770c6931ce158831298e3113c0554c6f821e433a635c697184131a62a581d898c71204257426d84de09b433e437186e219f2608cc110d553176165830298b700e41e54c578d621bcc0ec4c5588024462629c00907ad04ce89f813298a315140ec8c4da56a48e261ec1071879311e14e86009883)) (q (ReplayFast.packedGroup 6 0xa9c40747d187da03ac06c807500e6019c01581010fa20fdc1f983f90fa61f5483690831ec2423497084b11fa23ea421f845b008606dc6f08ed88fab1a3407480e700e615347d28f5d0f5a0b2c166836520b11f4e7ff854d1ff51f4603b80750fa61f447fb854d0fe51f4e81790310802153481647d185021f4408086890d1a01dc3e98fa118ba1eb23e9c1710fa6070c99347d38d12210c41b47d180ee01cc7aa8f57080215347a94495a51a075c03b807300e200ac3e887d51cd61fcc7348e111cda0fec72e92e11c6207942ab868d0d1238940838891092a1f4a448c8370c0a42823eac071005622447398e7707de11b473092e11c6a155c03a80711c8207940398e1501d2039c033868d0d1238a40db810705021f4c72b83650596087c92991f90faa181443147d3850206dc03382cd06d6087c3e99172912301c403a807307ea38fc70985570d1a1a24713816f106e0414033863d22561ec484e86810d0a11ec1b587d3259d210e88e912a8fa34a3487d807700ea01cc038854d0fa2393471c8e5103124a2c8d387ff0c7a44ac28087b10fe2427496f86810b1e1fe23e8c3ed01d60364258928d03ae43ec97787d11122210a6f0c28103ca098436580ad07aa1aec9298220912301dc0388c1f18260fc46074843908610fc2a6836107da03a403b807300e2019c0158de11cd638547148e351cc206dc0288dfd0cfa114c2ee845d1cde09446f684731bc603e444886ca9bfb0cdc40782a70672200a6f0c8430a9a0d841f6807700e601c46f08e111c4a05bc7368dfd25ce431c03b807101d2039c3eb82ff05fa203c153836b10064a8c72a4dfd80e201dc074802b0bba11741288de91122200a6f0c3ed00ea01cc03883f11c76383c7118e2f1cc607940b781b71bc219f422985d908ba397c2e38de7013a11cc2c680f924bd378603880731c1e06dc71780e900560ce40d38333049e379c07c889100923222421c361003a00ac93d87a71a120ce486347d1a51a43ec22c83ed1bf60d84863833325de075c94690fb087e114422d845907da37ec3e8836110851f462a6836121ce37843e8436180ee01cc1b04de180561dc43d347d186d21f44460c33504f51f46460807122de03a403b807300ce00ac12787d11bc2378c6fe8e311c1238d470e8e33036e379423991989bfb01248e680ac9bcb05bc0db81de9bc701d4038828104fe38da6f0c07122de01dc03a807300ce37a46f08deb1bbe3ad40db847322c1230607480710056096412788911bc6096c6f248439086431a448c25d04c238b242ec3bf108f4b7c94b85c2908703ac074802b0672093c2ff889101d2039c1b180711086217442383430bca396a448c071054e224446082390bca391a6fdc02d003a18ec31c83cc9bf311642584df7809637d612e86ca9be349b4372445381d6036422984b0938b473c94d4903805a00741e685d90791209e3d9911722011fce03b80751fea4a847f946c9a0e6100483a41d783ae01dc0388dfb0d923c242008f0a8d9301c403b81d71bf60fb478583ff1e0600b400e8d7707921fcc22d81a883af075c1fc8f1725de209c1f681d707e60fe41fb86c88fe703ac07380d9005244e419985f303611b2678a8d771e224b7403886c9005a00742a68f05254a0f2422d92c30351075e0388e030fe64a3432486891c0219841fa83f11bee37fc0eb8df88fe74bbc0388e03242601c497b83f507e237fc7028df91bee075c3f9850d1205075e0388bed0d920fb4033802d003a35dc2a690b903ae4a941e48df31bfa37d421f845b258602742398ddd138a37c297bc0711c0137de0388075050237da97ac6950f614bce3aa91f121c247e40079238a5df14fc94652eb8abe16124e2c04913894ba6317862309e94b9e2e685cb0abe1622972c5590ad94b8e1469326a5c315fc69552df8c9a4a522dbd117059116ce2db86230b654b76016801d0c7618e41e68c64a4e3410c1fc9032a4d30fb493441d7805a00740eb4f258afe49c2774c07700e63c940b48ee8a5b318f434052cf859a0a3484952c98bba02f423352c58686446a8cac1bd23294b0e0738029245e44e295ec0e901ce0dbc1b252b78e421eca8ead1d50cb54ace102857298fb02ac63e8134a55b00640038d22a5571aac8d483d69a4f349c05552a5805a00742be83cca5470cc41ae4d038702340a950c07700ea01c41fa84011c794a7e03b807309e930c661882c0a53b36e47bfd1b905813cbe7978e3502da3dfa94bc649252b01dc0399293897a13d2948c5ff0b6d4a3687d80eb01ce14f2945d28b00e601c4705ce5102de382a945c0711c3d2cde59b8224a50f00a400e81429ab319a46ac52838bd61a0293ec7430f9549ee00e802b0bb2177410b4dbf867236fa93cc01907bd49c600e802b042949a607580d90969499e358875507ee0f5c004807c869b06e41a65263a2fa053a92fc281159d1a7e34f8220a4bb18bc31981fea4b70cc4193525987020fc41eb525783ca49561478220a4a313640a1524f87b2034c110524d80a6042c046442b88d6110421583a50e921d82923d0db07d548fe24783eaa47b16848c4523b81be0dea91bc45724670e2421b5231a24608b2917c3330cf948b628f819a872f130c1cb8634a453070c0a852278216023a910c3c500c2162290ad2150c69487e2a790fb2149486e19c81ad0362) (q (ReplayFast.packedGroup 6 0x1862656c34522152fde0e98bf6885301ac214423b81ee08ea655c099013a32dc8788cb5013632b49668cab264a330c31486211d9d38be0e68e2e9e2b1a248d34f1180a6489a785c2ff23451d3e149874e917319a445c4f0981e210da782c58f0d3d3c0e04c809b1a8d3ba6339854e9db3037406f8251007210da768c491052e03ca767c58f0b7220b275ac20504c539ce2dd86609cdf07b41164e6b856a0bba734c5e50c0d399e01a80210429399616a82309cc307b41184e5b80260f5a72ac6310b69392e080869e9c8f18cc1794e41a2fa01f271fc057248138f61c083da9c77096c21e4e378916180a34fd2ad0d3d38d62488e3383a614f25c7d0392092173c80247a58bd617945c746c98c9e157c2d741d783ae39d43d28e7683af075c3644e3187460e844ed4e03807e380a717c12b22713206038810b190138b68c1814e9c4f014c20b92269c4b0794146821e9c3307bc1094e138c6a2fec708c567007537a631e8de89c1f166c91f4e09821e105c046475f83ea1d7a701c0f7219601ea6fdc2db1a7537b6244853c9bc3048c90e4cef82360b5c67745fb8c9a16ba2fcc5f901e217ea6efc3fb089e012c07e846d070249643a891f10e8e1dac1d284ff093d1f768f883d68faf016420a808c8be718fc2ac920d0cad065697a865680cf163c92a402b80e60654033802b0be60fe4038812f03063ca40b987d68be701cc03883ed1c2a0fd41f88e131c1e385c6f085f31bbe4a3487d807300e238545f886d7025e431c0c18e071e4a05d4704826106721f726f4d1150d01379e0f2925e908f04bc6bb47cda5821c348c646e78596376a2a6d0e307bd0656015819502d204bc4234195a51a1f340ca802b02d6153437387ef8d12155a373c071025e01cc0c187fe8a9b1f34038802b02d604bc03985010dcd065601587cd00ce05ac1f88115025e0fb403b807300e2060c2788361251a15346f38e23036e48e436c86e123a6485c3ac86f1032a1fba6f3cdfb0be63784961812f03511fbe1f883ed01d603a403a80711c761fbc3fc858f0c0239923f7c0eb01b201c42c683df096200241c2843f0c32397c22a8de6832b031c1ea87f925be06543f847cd80560454033812f00e601c46f48e29030606dc3e6846d07aa11cc73987f9247239bc96f86d921721fc490b8e61073a013c3f7861908aa37b23e6cde900e200ac097807303061f3471481b700ea01c47208115050204148614de980e200ac0b38e288be703ac06c85f29b2b06dc672c1152471324e0e29238982335dc1e4431d83864b8a033c02b00ce0c740978ee9108f01c427bc07303061f5a18ec06700ee01cc18e84f7036e3d4c2008f5489ef019c015817300ee01d403988471fe63d4c08a84f6908f019c015817301fe010424e884689ef304427b431d81d2039c03b807319ca06dc0da81b91e723c7c7a18c9306de0c741b14c9399ca06dc039807703763d5c649802b00e21be409783ed24d2431c70181b099cb0fb407580d9096a019c0158ce50de2490c0b9807700ea01cc6ca8f33022a30126cac17309ed339629f8067005605cc07f81d880cf01dc038802b1c9a019c735461981f202aa033cce5098e01dc03884d11cba13ec0398e1102d6045430c807100ee37a40978e25036203e4033461987da00b400e83c900ea01dc0388e3d00e638446ca845b1cce39a404e846b0502042430c90c299cb01c403b80731c2205ac09786e7830635dc3f84619836e38921aec6d30dcd019e038807700e638440db811500ea38f407480e700ce076437886ef23a646bc2148ce5059639541b7835d061a0c7430c8e189c3b011c07c8c7c9c0b18bc26e4e0381d6036422e84b09bff44d43034dfd8596053a6fcc2cd0f5937d632684f8815b09840564de38f72196a6ddc1e5043d315e2f5834522cd240e4818e4d07fe409a481c3f907e2392a015c02b0a5e43ea3f9c10105021d7486186ab000a01ea3e8c68d0aa512561fb903c8637100481641d787f20fdc842402b892a075c94687d10aae075c9468495063600ac1fc83f300ea01cc3f98f9d20523d3c7f880ff02da06dc3d68281264e0b2c95e904e912307a4567484798ae01ea229c205059246e42b9402b87da0fcc1fc84530fa200ac42344539bf63622015c3f907e601e41f680eb01d2036403a807300ce00ac33e8de11e9e3fc4229810105023e742589069036e10fc2ee845d08e6094476888912015211e1fc83f307ee01e41f690851b7641ac33e857d108e240a18dc1d7251a12543e8831b0aad2176143920886371254039807706363d547d0816d01fe4bbc3f99065008a01ec03980771eaa3e840db816d01fe01d47fa80e901ce1ac437981df06d21eb41b582cb06ca414a18dc1d7092a0fb403b807300e20ffc18d9271204e0624943885d01d603642584de181d603646fc4c5d8ca2464a18dc49507fe4a340eb87d125de0fb403b87f31f3601dc0398f4d036e05b407f8d7f00ea3fbc06c80eb096201e43d682cb059a412c18d836906de077c33e86f108ba490c4498ece863701dc03a8fef050235fc06c80eb096210fc03c80e901ce019c015835d17ee419c18d867d08a6177422e906304a23b3c23b9007112300fc6fa431b80ee0cc418d81a71006401c12e8ece8fe703641f680eb09624a340eb84950fa201e46fd84591bfa19f23eac8030fa7) (ReplayFast.packedGroup 6 0x384071836506511f8e050803126111a0e65e83bf0772223425683b308760f1434184bd220e4a5c32490c517aa21dc43d88710fc621bc43a8a910a12109483d487790f221dc5ea488d8d0632f41df83b9200e441c4468abf0a0e41a2446c93311192a4624d849d152124ce499850d152d43e66f48ab6a1b715742f185d29583179432284b6911b223456050698a462a5255fcde911192a8e24d8606911b2a8c55f8a970bca22348874de98a56148c5504329864e0ca405182bc97ab0ccc15e803b17a7067c98442bd85760af401d4b7d8ac607fa577d1cd08c9295699b8a6692d304d48bb81d891bb179496c4683a0d2237452a8cbd21b61a0c98e930f07722bba341c8dd197a436c1dc91070a5e2f4c3418bd512d22df42f2850d1bd11a0e5e9906911ba295465e90db0d064c3a86dc3c5076612f4324928d09b604e4862803b21b6038429e50c58c7219a415d85630c69295687c8c972189238664b84b491bb32f447091130a4614ac1df8ba711ba237c52a5113997a0ee41df88e1263a2bbe291852b15de2db42f2849d1bff37fc8874b9f8aba17c46eb916695df142c883895a91eb04f40d846138972184c88948e197a6238447b88f50bca32f41df83b9173e2df424c91cf14aa2f52446c7b909322232470ccbd17a61a0c1df8527261e23844718a55878a0ee41d986390cd212f47f88d7702722954324803b057618d252ac5630abe491a341c683077e0ccc29385e514aa44ac85087b3267a0cec12d9117046e4a2c1604683a0d24c6499d863d0666149c99f8aef055e195c2f2863d0f661ec499e9117213a08dc1618683025e0cec26e863306494cfe31e8dd1046e195c99ec5e50f661ec43ca909d0baa145496c533b8c7a43e424986570f721a9473453198ca61a3c5db9337054e2d225e9cbd3197a0efc98c52a1a2561ec484e851525414ce62af8570a1ff03b40e990fea05b176481651cf9bfe44aa5dbc6390bb23c7a5cacbb70a4e2e52834d069263e473a889d11309b94cde2938a54a66b17942e893338c121a0a8e7c43b007200948e75155840a455426982c6a66314a42918bbca65f19a401d82bb1c2549b66e8834f24d94cb65388be126570814994c63d0e414c961df84d8a6470e2421d4ff1897a3fc2990cb5b054e29aa98fc3bf19791c8689590af0f6618443905155840a4554959860d1efd064e1008192a6374c6c98ec52b0a462e9298dcbd32633149c5d65317827a137a2b8c6690ae14c56295852317414c4e1028986a623081493d530fa61e149c2918baea61f2f542958ba6a61b193c2b3863497b32f642918be2956f2a8c2938ab6a6171d7c19247238c5e18943915309a1d60c9c14a825096af2c142918b0096934c245a4852716ad4c26291852b168d4c1e5d48527179d1e2e10289848e4708a42dc4571856a1dca162c7230f160b1497c8570a60b1364981c39b22a54c0603183caa017402c8f652ff825e440297ec39b025e49ee93d9148a5f7193470952f9873604bc26e51bfa37e0b2297bc2b525eb0d6419252ef820a379a970c06500c213725cccbbb0a4e2e6296ec6370cd20ad43258634a5871c8c9204353865e03cc128835306494af6579852315e94ade52d852314b9454e8a99202a55b081451552a5840a25f2951c5250a5a2e82950c5f10c861a026b3c2af0f52359a945c2ad06494a1e292852d0a522e7a941c2b51ba20d3c32582fb0ebe0bba940c5590c7e42ba6b6c58b0b0a0f0c6b6527ba3720b22938c64f05e5222e328888aa45b08149169098a4db1d7c73552699baa1a0a933c63f0cad49561029241855e0b02917c48b0b71416623f8436a0a719a415a90b2a09f416482983ef209d2ffe5ff87caa45b0abc95b52278abe484e3268634a41b0e5409590db24c94826228847f09b212fc932506581ba037c83251cf814a425c26c84db071204e401d51cda4ca11fc233495592aa25be5c2850d12dd2556283850b12a9464e1e08d60a31b0cd46da48d580562352469c02b11a545e6973858aa2e700d401b825701e249928b7c0ed01de41928aec10f011d351e0c68d46a26b00d489c511d855e0b1288ac3b72591440e09882c2a0d300b483450938c6e1a2433e508382b213c2803d007158141b632283450d0541a60759264a0cf19342dc41958aba18fc0ca506584ae00e49325063a2623fca818c4fd0a022e1a816c3b723b5409e2f58862a01718f44618796a00f148c55d4fff872e49927fdc7951fef1e7c3034ff5893a181a7f9c64325053fc632484ee979717ac5e54fef80760af47e8c4c50c693ea62f888629f4b45747284fa1804a08527cec6170cf936d631b8db49f37351c881928e9ec317946f44f5d894a153a7abc5e510c53d5639382c2904f209c84c4f5387863d3e10685889e9b17ac8b34f398786119a799c06b212521b6015886c9e4b18f48574d3f9a7e17526e4c1f50526095a673c40b0b721712671cce30a86152c6734ce399c6151c6e44f1f8cd248ba6e3c6451b8d322607c8c8899bb074466e4c5183763142040c10301012f6e0828bda9d9f040c933442b870610aa482c25b1209399607f92809a37040c68d4855838a2152640c09f190102b602480ac9bdb070491647738c761dca661c47b22f131c607e8c7091330a2444c423f828a08fa3e2c03f0f8932de0fb8e64996b07346f64619808e)))) (q (q (ReplayFast.packedGroup 6 0xf4634183330cd2424c2ef868307a2268c5608f0b120227f4292934a9583175434343d18d060ad434483330cd2424c15689010aae154c249845d0a5e06c40978ac120164d541e8500ba6aa473a560cac10a4a2672560cac114f12f7e5138bdf148e1794903921120d928762928a89054e28727ffc72726a608144c14727950e0a9c50d45d58a4a4c821a9c35311fe1a0c19986690bbe424a1a9c3530baa29545e645d58e4e1a0c2ea8ff78a4a3fda2eac333177e3ffc24985e50ba93ffe7bf86829fef17947bf8493094a2e0c9038fcb8f123fda7bfc68d0aad1c9e4ff914113fe0a9c3934bdd8aa2155c29c86730ce23ffc2314ba78a5e1542393c52516b91856102864524aa441415787270a2618521a9c8f906661f8c341866921261a245d38f0b0aa6155c29c84a908ba06c40a18023003a0d4c5e0c35106f12e9e5d38683042219a4199868921262f04252845d08b206c40978bdd07a3149450e8a470f160f425efc52514792f762928bdd0742277a5eed0f51f952f062ab8682974f260c15393508bab17543034a558a4a2f724f7cd970aad21de3e486848c130ccc0ce88768bab179430485150ba925be3238689224124063448da091ff23fc2928527173923fe5df852d174d1dee1d08b70894312a425080f28d071a0c3bd89ef1efe2f8c47f8a55260e441c64b896e91ff27bc3418f7f11fe24043bd8be314aa2f0431982ad056a2af4582864123a204bc26e9307179f18cc9ae4bc194aa18ec4f786831efe2f843bd8be311fe240433488f9179e149c5d484bd2326402c7fa8bde94ab27bc3418f7f14aa2f027bfc9ef0d06148c5014f258a562eca5f2c3af09b12eee581922d14d527be3bd868317763dfc4f7932d17c927be5dd8f7f262627bc2ad8f2493df2eec3bd8a0e858b27bc162851322cd27be2ad89eea207081485750ad8a1a454c97c91d09feb193431a8e118aca38427bfc99f1777148c5dd492ba20e24aa735c2370f2a46425ddcbbb1862441c25e899d1cd6142c6bb84d9125225b4097839b262139ae4ce8bbb1cd64cac5354e6b933a2eec2ad878b1bc729bc2b74d67850604248b04c318a5227da5ead0b3261a2f52390c2050e412f4e7bf91489777148c3bd8a08858b1f1c3e482c50f511e6615786450f312da61f2841896bf130c2b2921295e718c42fd4ab7854e2da2537c78d1bc51f3613f87cc90e719046b347a1899a133c93d479d8caa42b4459477b8ef61e84341879d14de21cc5e04a6f8ef61e843418a558a4a2f3a3cec7a10d061dec5af82a714dd1e1e8eb879c8ef71e84506877b0f422e4c52a9357156d1dee19986490ab61e8431b868315e6441c25e8cbd252e325c450919309b60e6c1d7813926b2068c997819d0bca4a9c0b184d50ce6480c3c387890ef61e7c2e886070846124c2314af3940214944fc4a53856a4c2c73549ef855e30c247cc333006a2f4a442c9ef0a4e280205cc0b903611e863d0868314a64d84439c68b0c6e1a0c94b90e7110a177a3d0ca5325061a2c34188730f42148c998931d11f222123d0c5230f421e2c97e47a18a4614a434592bd256e2bcc15782050f42179494e8ff517761e0c9af4de9855e440a579ca5b25862bca439c68314a61a2c2918de9250e21cc44242c589720b12961c20525853c7e0c681aa910b18dc78f8649192e12f465e91930cc235dc1d785c7027222149974a698bd63f52529c68314d24c542918a690a564c746f48b9314a64d5e10292fc94d34d8c34193570a460a9c53452fd997a4bf46bb53638a464d8c50e8a6b0bca4d942948a5aa6cb325c65e8d77148e0e6c0978ff51b1a1e829b1c2a70a462d6c2f293630a522d3a9b1cc97197a2cfc1cd8ff523c2480a9acc6490c6e0ccc25e8cbd252e05049ac8712a20b32b48829240a323156c2e947138cd24644984466385fa198a131c2052566098c389878ea6c314a42918bb8a6bf14a42918b72a6bb464c9acc3af05794d5e2918b58a6ab08149a9cf7f11654d4699d8a3aa21344243a0c74105854c5e1da9316a69f0e6c65e4935a20e24d29a5cb8112da29ac098820507a14a9e95384f2a69306ac0d6805b02854d1e2c18065041d4d162f29044a68714245bd533f83aa24a299dc2a7139d0e6626183e107314cde15389d0a66b122421c5319898618d2950c47f0871402e950900aa517108c1cd845ea50f14a42918aaaa39f2b0451251cd854e296a6ebc05f035d37562f2906c9b4b43ac6d283268d0f2d4c1538a628d0306ec97746098f3e1e743ca909d0d021a1c3048dd68bab1e7c3ce8795213a17546ea9334a2ef19cc1be51678bca1914340513d8bca44c689892d88f23122421b45918f721e442c851138bf60a6c11650ff8ce6162a851c55f0b0d0bd60ac82f4972b008c01c83c897274a1c5ca852b0a462e4a445c63911152dae5b5852b16e92afe55f8878a11b13f4280850512a541ee89e865695ff14942948afea0d343c42774f398bb202e479c50078bb2009405c83c315dd2afe27f850317111a0e341888d911a2a5e294852514012a4627290a292e32c2427d8aec92cf17948504959855e190416749338d1e2eda446c9f70a4627e243dcaf50a022b9a43cc97112b213ec4b3487781c243fa432c09f014a035c07288648fd700ac3f540278142009c1944875a10a3eac2a3908c90e30af4192486f8142) (q (ReplayFast.packedGroup 6 0x6dc8614927924e4bc44d44a278a0e2c8a50fc1d309e10d8e06e80db06c5287616b84f4943719447e84971949213f45224935856e24d2393c07501d21c9a4abc05f181913ee5278a7309f629924a8d107061524d615c803a9257120c2574927868a0d1c4dd49238056204a47fc29b045d234e46989510a162dd2469c50509fa254a3f9c06d0fe521e658f834715bd1a1655f887926862f1218bc3430d0a4ae418b4873a3ce21b632884c5057218d2431d097007604e426d485182b235bc27884c307d5213605e8462909725c457e4841857e2fea3f1c06302851f861a2834315a11cb639687c8823f047c09086348f8f35f4895477b86863d32393c07301ce0d8c1764615816206b2304c0f30162486a299c34321410d462979130858b0d4464f402d803a00b40388077079e107a15dc2c510e60b1415d85138d061a342a9852f06660b1c1bc43538bca12da163c33b10850aee16282bb0d061a342a986090aae1294455833311a60b1a15dc683058a0aec1a98ff70a250d4e341868d0aa618242ab82bb11560ccc33490931e1611740d681b1033e050c00e82c797821282162c2c5058e18ec19982b50fc61a0c3348d77097a19443b9814109b21c4c94a8a27075e2a9a163c2c70baa0b1c1a982a70a4a2d6a1a9c2a716a50b1e10b82c706a618542ad830d14b628ec428863d227a286c29a8533225642bc101933d05521f321a9c6830ef60a9c2928353094a2e9c393477b854e4cac54342c7858e260c2928984858f0b1c2929336858f156c34183330cd227fc84986890aae11740d882c7025e1c8610291be8867118c697843310010b1610b8683058a1dec53487210f8e2934286892a8e43085c162877b0d0629a43e3863d0e422a6c28689348f8f18f425e93048ef70b1410b87c70baa18542f28a3b0ef628923e3c2c5042e1f1c99588628f8f18542ad863d22062a1c53c87a18bca1dee1a290a08e4f237426687c70d0f1e2490146158c7a13348a945198a32140428289228a332914286892689931324280850512ad13265bc850d12c90ed6292894686a72d3c2808b3e858b085c1a988ff0ab60b145208a21145a0d1415786451b621f1c88b87a9058612e4264812f09b62992162c8ff0ab6185450f820515820ed4157864505890ed61538ade86a70d4c1da868286a70d4c28c85d594aa298a28cc683120214642928bde8a33286c51282af1ffd0d4e3418353076b441c88f4353842e0d4c2ea8a1d040a1e821a9c6870e4e3ffc15782a715a90b1e1538a86842f1a0c199866906a618ec10b868d0cfa177c1a98217057719a4341863b06661a34546867c855b116465e421786a614643bd863309b2136c09e886d0ca60ad418282bb0282085c7de8205058e0ad41568633076a1f844258bce8fc321043f0884d10c2190485648f989ea32a4277486d86a614643bd863309b2194c15a84db027a0c1415d8141042e3ef447c886d0736196c3d98789240629ba436c3b510da2f3a47cc0a3013e20f4801825f1d891dee28c83530ef623e416384df0cb60e6c3d9878924064acc990852714ad0b1e0978a6d058e0814535ca570a4e29aa47cc51906a61dec47c84df0736196c3d9878924064acc4c648f986a61464536835302821a0c53488f906661f8c31d866911a612f4328877309b2289c389838d154f15a40ce81a303fa4bd455d48f986a614643bd865b14da1ecc88b884711f129d69a7920294df2ae42938aa694db156c25e84d9073629bc2b6477b90c61dec28c4a69876a129439784bf0aae19cc22f88010aa1212e015884a91f30b0c16482af2559235611b8b5490df0984701451986a618ec34183330cd22eec43782b50fc623e46bb84bd0ca21dcc0a084d90e264a545fd932f0ad206740d18ce90bf207f41928359157610ec28c8a75158a2f9c1028a688a33146446a89f5040a149c5364abb89422f72437cbbb06a621bc560852713e9235655d8527155121be47f863b066619a443787e311f235dc25e9107192e050426c830511aa4bec2fc934490df0ccc31984d90e5e464c1d788d510de0af25ddc683066619a484985df0d120d4c546ccbd08b2155a431c86315192d5621185d6956f037406d8364944f0ccc3f1866917a9287e54782a7144123fe55b8a748f3b0c2c17945199f6e3f3c2e78fd48997156c2e84353899621cc28c879d06a5146626586830d1a0d4c199851890e71a0c3468333069e0de228cd2a91ead132e1a98519056a132c3cec8ff10e614943ce48738a4a2aca431c2a7143d132e4318519056a0ab41a984cb0a4a2d52265d3550a4a156c513864110e6132c8a94b558ab629ec320909922a61ecc26587a890c70d4c28c82b510c62d525aec5250a5a2e925aaca87147648b456a48ff97762ae23ceca63245a2bea28cc353066614643ce877b11fd29562928a6a8ef70ccc3bd479d90c62acc9958a628a331e742928b530a3228ea47fc525157245545354863a21e1ecc3ca855b1ec217942e8851523991e765ad877b8bca218c887833b0f6639ac1924519969e18f4887879d04b64cf21e8c3a30ef50d4e1a983d111fe0ad45aa851314aa3fdc3414513979a2ad457e8bbf0ab619142f28b5d0a32144c8ba4b5d8bca1e643cb87c90ba214548b34b55856a185630a852515832d741538a6c8c2b29945e68ab515fa2d545df855b0c29) (ReplayFast.packedGroup 6 0x3316207840d1b81320e31c86370b9930d68d48774809b19c429f8557009a30d46758717198930d6087936f02ca4dcc28d8f11011e33dc61a803d02fe03e405f8c82809b19c42ab853f26de18e431b804d26e24dcc78885cd02ca358c624817f01f202fc6505373a6de05941f684170a22358c3ba817f0d2e365465053718c7218dc67584170b994dbe9b8936e93f318ec4fc537182ee05d4097863726e20c2c667537196de1e145fc536f8c76133c489536d8bee45229b5c455021a11fc258521f8ce2326c14e921ea6d3363c032935e9b7b0794671c2810441337e6718cdf0a8a152c6de536788ae0f3a9b2c4050816363a693c0fd229211146934ce5838633929b1c1031fa14d8629d855294d31904534535f8c7218ec604535d8a72487a94fd29f0ce2154c2ab853b21494d6e30f867926b54a7e30b861d253d4d6e64f8376a6b319c49abc4ab0aad41ee32782f686330ac411c83188abb15742f1907aa6a718ec85b534f853248c21cac39524c94d2e08f803a85c718d42dc912305c50cae126832a98b7008c62d42e385320b8c11653478bb6161275dcebb00754d16337866d04e62f529a1c54703b94cf6034810104fe1cf256bc36b05062b5a998c1ed1a5549be93792d094af12f4328815909e925a629892d8817f04540db896880a7014c05f425f8892097c52b532f80ba365a996caa70712022a6b7c4bd1add4c866bb806309b14c761a382b306254c66248926aa62317642c5530b88aa016c6cb5305851a088a7b8c09b01323dc297dc1ed05d2435a782c47b1e094be607b807e8d9b06e408386cca4fb0a5c12b5081a4fa47927fccff920e2163c8404a1394262694102898ea5eb010c03e4f3d83ba1c6e379871a9c17382c0bc816d1e794bce86c8d2aa5e30fe478b52cf83ea1674117526fa4de0aaa961c6f303bd4afe35887790a214ae61c2847307b14ade01f807ca55b036c07784b0862b0acc18a4841807200dc420529d836e4d6c0a452978f86155a3a6c74d0d814a5602b8215041e176c2c14c69820e31a2943c1f5052608b2941c11b238e058a93dce6f00ae03748da527580aa050a916cd3907b248460098019159d32561fa8c94a35f0e243c8478182b206220aac15509e914de29b8197235e1e02903c5e51f9622ca8f0c499073e475e30391e10ad9474684b84d89acf11bc0e38d66a39f0d5c0c74db9898a13d2385cf4d242236e2187c2f9031d07ae18781eb0e164b028b0c10908de4582856c55b0f1a1e4c856856ea26f179489b83789ff73fec2e85069900241a28e6c065163d47263448660a37f163c8194e4b8502392a351c6450d46442a8cac06924e9201e051809f04e2201a8c9c5a1197145d623c9258a2b711b492c515581460a4c079514988e60e141eb5141822e06d40cb51358a8a06ec73246d180821b42897c1c502a1448626883a4a23f040403f51058d6201f2881c333064d1fde2f987f6a1eb01d403986310c460bca309d1170562184c34a50ada322080411b8272a063176c7028588a01716ac47f4bdb808e2f6a767c46d1d9d36560b38d9499f702f467d4f538bba3d4a6bac5d91ae932060e98c80815b03ec05650038d12154a13ac0f904e9380e2ed8e02957319a455c46638c961a243314c0582d630127ffc06d259d3fde03591c89fab01ac9794c7d808e31f2739c6471ce50ea626883a89627163c58980669fa30ff4022807c9f9f1bfc3588fbd80f6001c1104fb782da3b3c1fb90e10f5e005c002912e9f6b02648ca4b038a4a2c0a7d9d0f70fc53d8602a808c9aa3018c1e44a699aa2195a3a0c74114d13ca68188b790a0e2f0a785c53122153bae058827a9dc701648a64465813e02942324ec582be4ba275fc15f09ea29bc2794ebb926a286a5a7c6331b1504b631286270259009e19980a1014603840718ca5004d02fe08580be968b15841d98582919f2d145a3852d169d1fd62c585850ac20f223f6c7f50a0e142c3f647f58fea14344674eb98ca213d2758c6310c460bc2735d1af0d5938a62d4863496df0cdc0d84ab18be22ac25b5cb6b0a5214b45b7487b8c9e16d2425c87b1095130626091389c2b10ec0454e038ac6082c2c24e01836206b408e90e89be30ae489c43298076067c1944d818ca24c626bec13d0aa606a471784da9a6314bc2a94b458a4a149c5a24805900a1b1a59ac3b3097e1372598cd31166a149c5984d318a4614ac5974d2f897a464a674c64d1fa1327e05080a321d531c633a81b0981b3ae47d94bdfa26a093a482c9051d7609847da4b1f814a2c7a5eecbdd04b6098475f4bdd9d6209747db4bd581162b0436e4bcf85de0bd41854bc18cfa4afc0d64bbf84720c4a402d15b100a09743724bbb809631c25d3c63103e24d1a5bac1c90246058a5aac1cb22712cfe01a8d30964f0d840d681b101422ae408e926100c6022c58fc3890075289e5138b270a022cca513c4fd144d2bf621d856107121622573cae71dd638040b68ee295cf2b7c70a81731e512b7e0b381691c512b1614a82569583450c6f84abf8b9e090a55dc7bf09e92ae601c80352272462c0778aa7a4ca022a52ac395086d21ee43d850714a92a6e14c822e951b367c3c884ee94df12341f54a6d8c8a3602534c34306d929565718ae709fa2bb2526c0431a3521e632789350c691f863f0887894830d0c5634a2d822a))) (q (ReplayFast.packedGroup 6 0x377444f8e9708f6168474653d983660a4423d93d79faa3ccc04d93d580263a141ef858d23412c7658e8e7ca7a74a1c04d8e84a7a30b2c1164103820646529e7c1c327754f361c1842c8a9b11b43b591f124b1053e14c810f1cfe06dc3e1808f1d16008c1c0822f0b1a15340a753cb870a0f6259bc7030eb238f2112c1c300d60b3400891f9238a494c00a82248023003c0088b36a7933a649e3c47b08ee3a348788e8ea78b09c412d897ea78739ec1748e88a2db45b403f53c182ca05b492bc1631cf5305613f825b24de305496050bd837639fa846c59d1d2d2c4e748875788163a5a37bc077064212340e990df0dee419474746f79d2601ac0b7843084130a3c0878b130eae3a34240820924ae163485e908d1d2d082603886fb0dfe482c37b90e1029e48e416680050232433c744851b0396437c74082091d09495e92b851b1d011d5e589828f0b1e11ec3ab917b1e7a0f7c7478e8b06fe1144608c05918211d5e3aa875721c21aa491c8c19802a0882589c3ed081a104c7468e8b070211ec79e8b130eaa005460c53bf881e168485583eaa77b06e4141875ca777026c14491f8a77345b411150bb97f642ea9dbc1c31d0e0b7c73d52cf84fa09fc14082851d0a3a0c9678e98a76b096c74253b1a762008c9d9808ea763037c9d893b3881e3a5a9d8c03907d64ebe2d08e96a75b037c04753ab8c0a3a429d4c41701254e9e081807ea74b0fd474953a385be3a1a9d0c47b07b94e7e7378e80872b12241ca539d85b23a1a9cdc4091209224604d8890a733026c04e8e851d1e11fc86f53978e2e3a5a9cac58f08f647c492983d927270064033539182120a3c1fb8f04a71706dc9c5538f9cf613a474a538d9cfe04440dc8c9b1d114e2e2748e7aa64f39ec8929326a71306cc0db81b51cf639f40919139270f0ccc0d853859a023a1a9c1c36b1d114e068f883dca6ff073c9be816300423a4c1fa83f91d2237747048e96a6fb3a1c9bdc17f26f337749a7c3f91d2534066808e7e9bf7181474c4d01836a06ec0dc8e7d1d2a3a2427184eb185e30b4680934f1d0534062748dfb1d0a3a345ba817f1bba3a4c1fc8165014201cc6808e9919ea326a680d37919860024680537988f607a458953779cfa4dd60da8e7e9f273e4c049508d804a31ba7c9c17f1d0d3cf62c7838108f60f7a104c1e704b608249608b1b9ae644a22ccc43d06d606e479e45938b32164a4b0c4071c1d234e19c80b103611a1634288d3211a1434283896095b73e4c56d834716353e4e1a2834315993c8627084e72245387e7c98e1f02e23c8276fc17102ee05e476f523581fe48d29b9c9351b154dc60b092009e1f4dc478784491d214dc622784411d1d4dbe60792bf182d4da631c85e8a6cf00941f54f4f81363d3a9adc1b7029d4d6603283cea57f017c31c863b257d4c4e3b4924908594b1e0b2830aa57f0e249b34c5f8c6e0c2c62f52a9809a372a952cc1f253f01345f6524588aa10d290fc6370606358a909c05f26bd48268618fd5002e0f5a8f7ca7d145208145824a41868a290288dc995254a2752482c059011d23de25e921291d710142c148e386862412232c5d908c9225e44b823911d511961df846491bf23dc471852311bd23de293852b11ed42068408caca16f0ee465e50018cea22827aac09f014619cc33a82789e9f0a247fb48fd8a4e23f272ac5dd216d1d0615887409c0b18e42ed8770913b227411c88fa920b027c05189049ba7189c72a4d6d8b1a0f7a366c7590d9933de2ec8d6c99cf17642c1478f877e38146ba460da406454c3c7860d1ea9118e23384630736108c8f74cdf827a36fa66ac6691671333e2ed83c51e9d33162b1820b1ae931f61df92c9241233ea5e2cc25178a370211dd2c7047530761fb83fd26d2368a5e2c3f71b452bd620784f4956b04540a64ab38c7218dc2e68d62956311b41ee4aad8c824002495d31314150136267804c85831844160421980fa49140f0404da6de04bc02681830432056431d89ae8433086430d86170c3e19e431b863b0c3a0b2c4958ab509de190429786570f624274556911b068e44c454185e1064a4a1c8338ab115652ab631d8637058e2ad2495d36f025e01340c1818b0432187430b84ef0a5e18dc15782cb06060514495833b0d4524ae338867906f11a9e31c86370b89086610c936f025e01340c18145031619e433886370c7624ac0ac8303183a2f145568af50c820abc35392a905a1307631c863719be30744fc8cea983b337c31c86370a8a374c4fcc40b0b9924ae9b7812f009a13a40c14219a6de04bc02681830ce2154c29f86390c6e13a410c85cd009a4dbc0b28ceb184a368c02080ff07f24afc03e4219a6de04bc026818302b24d6c31b818b060619c42a9855703a214fc039816507da4d6494f85110ef21ac410c8ceb184a010407f807c843319e433883790c72186c30b8637243e0a64673404da6de059402684d1125608646b18d8f02fe1f0c6508dc11b2a06dc8e986f118d108669b7804d09a2185c30e8c83081e105410c8d54925718e430b863b0c3a333c6758cd502fe016460e84f4809b4dbc31c86170c6e18740268ccf19d605fc27a840f0b99013602689f926de152c495817f1ac6357420b8c82925727e42a5936f02ca185c30e84f509e633147888c831892370465080f9021e24ac08a843f18f9) (q (ReplayFast.packedGroup 6 0x223a787cc2f185a3c8474a8e930a863a640fa8e850072008c8be83eb23260fb474590f108e2124c7478f0f1c5a173c1c19312a2fb3a6406f83e322fa023c6ee517d88021e92391c2b70e464c328adc471052247e27dac7591d163ed48ad8e8c9f6b0fb42a5815b1f6a3a54237849f219f10fc21a4fb59d2e37ec1f6854b02b6124c2478077081e166c65c8ddd02223a2c0bc8fd10d621ad4379876f1c5a02949c68c9b2706077a716c15b09263a3c787846b093d10c673f816f00da06ec140843098a33a0c0f28e8d00ce1c0c929875908f60a3c2c7816500da3cf41ef83dd1d16004c02c8c511d2a08249d28e9098a339fc0dd91f901ea023a5b6c38108f60fc42c683d90eb21ad40228b1d9cfe2afe07f817900f9231685c8e8e8def16341ee428d85162afa129d1a11d0508267498e970f861c5c087848302ae3a3403880cb1d160e041f882091d1e02940798e87259e39fc0828e8127f239ec0db821d08f63a6414b93c51d0908767ea83d68413055c7468e8b07e24b3c73f8105021e02742398e8727f239ec0db920882af055c0128e9718de073e9678e7f020a0e3c747809d070e3a2c74884611e1e11ac749854b07f6127c462876727161d720abca6f02ae06ce9d78e8282af29bc73f81b31d22055c74b859b1d320a3c537858d09d239ec0db81cf1d12056c4488fb51d0a1bdc73e415783663a442388156839f0b347169304836713a40a781579d32383c74b414f9cfe39ec0db82088197053c6ee80cb07da094c74880db1d2624141fd8e8a829f032c1298e9108023a4a065ce93029e3a0c1298e91019611bc74a81d31d12074473d82cd1cfe0734867815b0a9605bc1b5929c8197094c748815b1cfe032c74481cf0396074c73d90cf1d2a4f646288e928197094c748815b02ae032c73f814f1d0601b40d9828d0e7a1bcc10e8e7b03a23a542a3836b27ba077a10ec14f1d06094c748815b051a0892065c2531d22056c0a78e830132032c73e81c9039639ec1128e8882b7041c73f41578b1a2c74746815b1bba4ecc73f8b1d1d1a094c748814f1d0603bc06d83eb1b3e00941c38e8f08c2023404e913f02ca055c73d8fff1d12072c0e98e7d1d2a147c5b6415ba306053c741828d043a3a249f8917d02b5460e2c68b1d1d1a03bc8c191eb9d1632e474b5183808a4ec2661c0451d152c766618b1c9c830fbc6484b1d84a63a4458e8e7b1cfe074474a85471d2615449ee83f502ae254a661c2531d2211b458e8e7b039239f404c81b3029e3a0c0368e7f020e073c744828d23f247c407780ed07da0f74661858d0c023a6258ece931cfe094c74883f508da041c2a5816f163a1cfe370876f0e7e127c296851084a7094c74b4b1d82de053c741935b163a4e72129ce7f029e3a0c14081051c82377420b80db04a638960b2809284a739046ee8417029e3a0c1298e9525c64fdc04c800f1cfa07240e58e7b1d1247ac1668e2484a7094c0e88e7a84a7073473e81d31d12053c74182cd04a638968c18e24a5c711e49718e8c9c4b3a240a78e831c82377438b8e251d014fde7208ddd082e053c741806d03661cf487093fb27ee39ea9fdc0db1f254fe60bf8092a7ef39fc0a78e8323d6433c0e58fff1d1147ae0d992389c8347ac74481cf039639fc73d90cf1c824fce87087ae9c833a5c8f58e8903a63a549f881cf1cf6072c8678e7f01fe39049f98e8d25c639f404c814f1d0601b40d993f70e794b8e23e84751d324b8c74753f7829e4fd61408e82a7e747ac74481cb1cfa02640e98e95039e39ec9f8814f1d0606cc23c87f29c830fb42088e8b008a390464952e3871e383a8f5d3db25c639ec73f80ff03a23a540d9836b23d6077c2a28e92a3d74b8c73d8e7f01fe072473e809903a23a540a78e83051a01b40d986ed0eba11e48f58e8ca5c74f6c0a78e8303660404971517da2fa44629f8c1cf22494ec69ed814f1d0601b40d991bd013239f40e481cb27614f9e0fe8256a7cb114425853b1a64e3a229cec2cd1d1147ae07784751d1e0e3c9325169820a39fa58ec1b3039e072c9f38e7a913f0404968415b839e072c73f8b1d1cf5053e0a7815b1bba4e8c9f2415ba7b6056c0a78e7f01fe073c74480ed00f61acc38e889f045a4a1c0f68e851c763a0244fd3a3029d056e0a780ed01ce03846178c2d008601147408e8b03da08bc116864f05ce056c85d414f9cf647ac74c814f1bba45a49ed889f1cfd053e9f6814f1d2d438e9ce8e88829f4f9416591eb1d3239ec06d80ed27623a340a7858d045e008c01c90e3011d4ec607693b127df168411751699cf606cc0768ddd27b639fc07f8e9322d24384358911900f60fe40218e971d1a48f474053ed9cf64fae9ec8e7ea7d33a14740827104b625ea9f3d0cf24714f969f281cd03514f96076822d01b6008c8da93b102ae13c29ecc16f1d25053e23d80db19e63a2c1658e7f27ca3a4420b814f1d1204149ec53e588f60e0408383ef27b20f6474487550396074c87090cf225e3a529f1c47b1d31438e73f8cf3277e105c7498e8b1d1a3a449ad90e322b54f86846822e943f073c50f51eba3d63a5a9efc6e10eb20f729eece931cfe05bc73d81c903514f6e74981791cfd227e16592871d0a0a2c04d80ed045a07b474081f9004608cc2f081b301b6227c04793b107da3a3423d9209020e3a4420b85fa913f) (ReplayFast.packedGroup 6 0x39ec00882cd1d121aa474b81510b3e165400882cb006e0084014802f006a032c6178c2d1fde0d9a354c2951d0a45a444841b3a75e05420abc0671cf606cc74493eb02ad06ce0a8801100ce39ec1668e830b564f220abc1b31bba11a4014802f0196055c079829d2791055e9d9810f02ae3a442378e948367019c89280c701a205442c680671cf6438c08981b32471094674490df1d09054601b815107d62c4c0338e7b062209421eac605190a3a62128c03700ce0f546ee912502b639ec089923904a2438423886b11d323f4474589611d2d0f5601b815121e5094601b815107d60fb40338e7b21c6044c128923921864384001910484a3019c892415180ce39ec871811308d2123424384811d2a3a3c74881c5013a056c9f690c28023019c73d90e302260044234848d090e120474a8e8f1d22071404e815b23890046010815100223a44128915d1bb909468b4803702a20fac2c6806721c6449412881b3a1c23f3c0d9401182a2019c73d80111d2a3a4c35483d51bb91aa60ab816f1cfd0f56749806721c6094436f90e1224a1aa420086b10dfe0cb4741401182b600dc0a883eb0b1a13140338e7b21c6044c6178c2d038a11bc8e28099002239f4741812927150546033815121c21ac41ea8ddd0dd63a0c3ab8e91224a1bfe8b48fd11d16464c74b46eb87aa37740a890e10d621b7c35483ed21c60cb21eac1510dc21dbc1f6840d081239fc7488e8b1d26152c7da8e2c865b447c003821e82a3019c73d8151062306dc73f425180ce39ec0899125029905460338e7b02260542109d0e3022600d48e2819b859608c2033d0e3022600dc0918e7d0132094437f80671d320a7414b829b1d123a147419169062201b40cd8e8d09d23a548be8e8f1bda11d43b1419b84a2019c74c829b1d060a5c74281e921c6008474b806d024639f414e8e89062245a4092832d0dfe02640938113006a30bc61693e907aa066c37591870e1a1cf444c847904b23a5410984eb18f50f56010825101ba019c74c829b1d060a5c742877f1d0e07a4871822118a2377403691690dfe048c73e80991c121ab4969847308da0f547478e91223e42e46614e0984a2019c74c829d024a048c14b832d1cfa3a2474283110042037414d8e8327d23a1c0f490e31d2e31446ee80f1006e00d490587471132091c12c821324ca15ac2bf8e8f1d160e1421283f3008a0e9a628c17f23691dfe12880671d320a6c741806d024639f48b486ff01e20264871803724a647e423992651d1d019e0338e831d0e0494093803505be4c4c1184067a2d21bfc12880f1024639f404c803718a23a5423e80671bba1dfc7468e090b1a43ce9d983ea9c131dfc746916901ba379c74093b30a351dfe8b4858f1bce3a0430293971d21019e37f806d024639f404c90e323f247c43bf86a91c123a342c7927900cd382637f81231cfa0264871825101e2049c0928037185e30b468f83ed117e3a5a68fd219232a163402291ea98a34e3410d916904a203c40938125006e00846178c2d1a3e37743028e971d221c5c20b8e091d0222fc6284d1f8dfe01b40918e7d0132438c8fc84e91d1a4d3c9ca46ff82464dda128c2511d1e1bfc680c03724c909466808e9908ee00bc01480cb0dfe03cc07a82511d12460c741806d024639f404c812521c6044c68f8e8d02be43cc1b38e95061a07043b18dec9a3f340474c91831d06163c017802901961bfc07980f504a23a248c18e83024639f4871847326ea0264517922d05964dfa680c6ff1d2e049c0928c2f185a164c30046ffa2d21bfc74281231cfa3404746848d090e123c74a8e8f23823a62680cd011d22460c74191690dfe3a14234806d024639f404c90e324b63a64248848b1d2a3a3c0e093a51a3d496e0f48469024639f487180670b1e1c0c448875903824e0c74a838509123a3a680d1690dfe3a1423480df04a23a248c18e83024639f4871802f09021a6c2418e8d1d323a542c781c111211bfe1288e890dfe3a1c16d8d008dff11a48c18e8300da048c73e809921c61cf43bf91f9230e1aa48f886ff1d32496c243847f1d1a3a442c79393270711a49d283d8a4b7048c73e809921c611a48c18e8300da1cf48c386ff1d3247e48f880df04a23a240898021006a3a3c12b830d1bda3a5424684831d1a3a442c783850d320f646ee83ed26fe054c04646ff822600d4248848b1d2a3a3c9c18dec84a3048c73e8125022600d419d925b0dfe461c9ce849109163a547478ded062209429ced25b024e04946178c2d273a164c74b539d8c02496a37fc12524b6048c73e81bf0132438c8c18e8300da4e7439e84690dfe0cec01a86010b1a2174128539d805200bc06580f502b603cc2428e90a4b700a401780cb1d32496c07a815b01e63a44241939c84a3094474253b189d24e7292dce99024639f40df833b23063a0c036812521c600dc01a82511d0a07a4188925b048e173c7478801273b19fc74a538d824a048c23e847b1d2a43cc746525b8132438c90593c725a5094612b925b04a1460e9d19182a717169c2d68634a7070c3412b5313985a30bc3268635260b165c74b5183806a08b2871d3f504fa00d411693f523063a6414890e2a3074fd413e803527c138a62d28e28a2fb122c93250cf838e340416d8e889e43367c6ee854308de056c74b84071d163f4435a876f219e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16842058cc082a3167c74880750196054474a848322aa03cc74281290e7905460a78ddd269e11cc04e859f1d2245a40a78ddd1d2e04a474c828502a21afc8ca858d008646247404151829e377400880cb0b52071c0e28e891cf605440b186ab02ca4462375c7631d0d167e74b859f0b3a37ea2cfc59f1d1a032c302822f0dd6483a2cfc5a10b3e1684065848f241d1dfe9d88e7a8ec7433c0e28e7a8e7b3a642e78834884f12c421384b48e1b10449f246ff829e4de2218c3f7274d0f7e9e08e7e843b4db403f4209808645b20eec16502c5073e891822e829f053c74b419b811e42ac9b3415b850a47e20a7c14f1d22077473d82091d32056c746840f0b36383c6cf8039039e3a3c8058e951d0610c4749415ba59e053c748815b1cfe077473d8e93002711b40db816f07ea066c00992088413053c9d5419b82de0fd410e414f833604a474c81dd082e043c712808f004a4efc0a7419ba59e45a40948e99082e077473d8e7f021e38941048e9508fa06dc7468c6f004601647ea8e8b1e7a0e0474183df0b1a066c9eb41dd83ba3a4420b810f1f25077673f93890022032c6178c2d03ba3a34743840f02fe4fe40b1914d01be139416b8025117d07760ee8e8b00b21054743817f229907761c083ef1cfe11b40ad8e930a963a1c73f801102fe487474483d706d61d5437981dc843b06dc10e46df88da0fbc61544919d1a3a0c140806f02b611a43028e99091612447478e95013a0e149d286de8dd73a642458e8f09223a549d28385013a01bc0ad846903ea3a1413f86dfa17a46922d4c1c5038e4f0a2cfcf0f27dd16561ff8e928a9303748c48e810d661c7435587050a923a242cf8e7b05be16522cfc6ab0e0a152474480dd23123a04359871d0d2e070c6fe85958e2a3a1471d8e7e8a9303748c48e8101ea032c16c82350e2a078c60a8e8489ef010c58e432d850245a400880cb2486494c88c832d02ca4494165816286f70e1c74b860512c23a621a6ce7b03864c9a096c47b1d260a148b483f9025a3a1404d834d1e0a3a0a1a6ce9307f24b2c7308e8905be39ec89281c3241104b614291690259094e1fc83ff1d1a3a2c2408cb8829f053c741422380860a148b48f0500fe3a0c35580750e0a032c14290b11e0a3a148aa8e82825b0fe4782825282530dec7498e970b363a342c6812d021e377424284f71d060a0473f916902f20d3488c8fcf1c961aac37980d1025246dc2a48e9504460da41b582cb17ee3a221bdc12d090a0dea27bc0dd224d04b62428e97019616547498e971d0e167c6ee828100da39fc8b48485019605e41a691190d621bcc09684111d16011436f85a91d1213dc07986eb014206d473e46eb890a032c0799399025646f22d4c1790b511b7e8b4829d1d1216a60dc836b0a9315240ef412da2d2121406584b5102a248c29f80f3053a3a240dc812c8b3f31bc20b8093004a4fe40b28e0f041213c22cace8305361674907434d87fe0fe47458e8d0b3632e2120cc471d11084e1c3896082a31c1414c81511d0a173c1098e8d247a42c4740415188ee46848d4858d0b420544746421385320e148d4870508ee173c8588e811ada46220abd1391cf904b61b581de825311e4746840b25c5019e73f8ddd0252019c095c0110062007c01980a51d1e3a5c2398e8d0b36102c923412980ea04a474140679cfe3774033816d018e034423481291d0604ac744836b025a0b2c0ab853f253a077c7498601000a1bc42d5859d24863a349788abe82af11a4065853c825b3a241b58ddd00ce05b406380d31cde3a5c740859d24de1c549da412b9cfe37740948e8300ce38d40a284690196128464285ab0b523a342398e8f14aa13d2094c7ad1bf20b2c7448b6f17ed019e14d829d1d0637e47444011819600bc014803700ce39ec0088e8d025a39f4094846908f611e4239846d1d323a547478e91086e32d473f84a1094a3a4c14d829d02de3a0c74482091bf23772094ce7f025604a474c834d02ae3a5412080671cf6438c08981b70b2904a60088e8d02523a0c2c781571d2a04ac12080671cf6438c18881b2825704a474180111d1a019c73d90e322d204ac74c858f044a3a2414a8e850c0a217474887030eb245ec79e8e8f21723a2a095c1291d06019c73d90e302260a7414b8e891d0a070c1668c608253084c0968e7d025604a498942138b3e45a40338e7b05323a240e182931d0a026c109459f825a39f40958037004200a40178035185e30b4116822f260a21e2120c029005e032c07a815b01e6120c7484157806a0904741859f05324f441208e830b3e0a640338e7b038a04b473e90e30226055c8e2809b1d0a1aa61908dc882af00d40ab858d045d167e74480111d1a044c0338e7b0b3e44bc370875923a6090474181c500d6438c8b491c527764f522cfc2411d060b2c03380110a5e04b473e812b006a37d4118434d806e02748be8e8e8483019c73d81c521c6044c8b48e7f069a3a641208595a7b2430a120c03501363a14120927c869b45a40338e7b038a004474690e30b1e06ca120c12d1cfa019c73d8113061a0c8474482cd225e09041a641b39a7248441ef412d80ce063409680111b71055e0088e8d00ce39ec0898029005e032c07a815b01e63a44241847f1d2a21547474151870a0f7a008c0671cf60c440d98e8321c6055c0a8858d00ce) (ReplayFast.packedGroup 6 0x39fc0db9234825b001c07a814f1bba01ec0ab8003025904ae00880091cf604ac188812c82af00241888e7a825b002473d814f0fe63772095c0091cf6001c07a814f1bba026c04c80c91d0a39f4373917e8023001c07a814f1bba01a40048e7b1d12070c09691f924a6474c0088e83059a055c00a9228802304ac0a78ddd0022010c74081b383da001c0c8c0dd0459004609580091cf63a240e1814f1bba01a400380f5025a004406583df2379051e0a78ddd008a051a0abc2cd043d051e00380f5029e377400880cb07be01ea096c12b001239ec744812d1d060b34406412da7a604ae744812b001e0b2c0048e7b029e377473f836b0d5d04ae0048e7b0386001c07a814f1bba01a43ae86ed001239ec0e1814f1bba39fc1b59234803307b485d40099d2600247418281029e377400380f5025610047488e97003239fc12986f302f216347e7412b829e37740048e83065a1bc400cc0191d1a13a474a8e93029e377400380f51cfe05e40dd854503be3a1c1b4836b1d120b6c55b401980123a0c140812b0d5646a48db86ff025a088c110801907b504b60a78111000d04ae0a78ddd000e03d400880cb0256058c0b2937d223104ae0a78ddd00123a0c00380f501b2035c0088c2f185a19440958e9509c63a4c1fc84f700fe44647408045069a436485d8e8a82570a0423c90bd000e03d40a78ddd00d206cc1118e9107ee04aa004c011019600249d1816282574d3400184308013001c06e8c2f185a05640048e8d09ca13b4918400982b2059400380f501ba053c6ee80090d564b449cf400982b2059400380f501ba053c6ee91a91d0e4dec7378e8125a215242c683dd08f6423474c4007a2d200247468147000e12343758e94800f001c74880091d1a01dc0a78ddd025a3a0c8b480cb02ae3a2486f8e850256163442e91b70d563a4c9ed8c548257055c7448147000e3a440958e7b038a0f5474a412b800e3a4409580091d1a04b47419169029e37742748e931d2a4f6c20085431e420cb4747876b093e0dec89f4157828e00241a08e8c828f051c74280a3000e3a440048e8d00ee032c0ab80f3052e37ea0abc0091d1a001c748848f1bf5051e0038e9102560024746812d1d060a040a78ddd22d201a404d889123f2163492181291d160e1c0a3923f1bf5051e0a78ddd025a3a0c1f6832c825301141fe93a6800f04a40048e8d090201dc0a78ddd025a3a0c8b480cb000e0e4c86f8e8502ae16348608e8b008a06443b0924324a601ec0a387d8832309040048e8d0902055c2c683eb06fe08947478e99019601dc003839321be3a142e7812b1abe10b20abc2251d1e3a640048e8d0902032c03b8241000e0e4c86f8e850b9e04b474181e902560a04008885d0df6482c9248247061a12c421f842f0322055a003c2251d1e02740048e8d090204ac03b812d1d060a048b480cb03ba2244003825083bb04b4741828122d20894747809d029e377409580091d1a120468f8e970b1a094c7494007825604b47418281029e37748b480690022032c5678a2f000e0b2c16691bd03ba39ea1c9ce890683070c0e3938e848300243ab8e8c844b002474683410b1a3a641208e8900123a340959169025a3a0c14082250efd0d3600880cb02ca058c16b8e8684830024746848100ee053c6ee812d1d06032c86f8e851d2e102c6cf858d0e1a217474591b7008a1aac2ca911e825709040958e9086831d5c6cf424186823a540968e83050245a40a78ddd04820d3474480091d1a01dc238846b1d323a3c0528c9a82574f241a08e95025a3a0c1409169029e3774120834d1d12002474680770256326a1a0c12d1d060a048b4814f1bba09041a68e8900123a3403b80cb08de11f423a8e911d323a3c14e91b28483002474684e91d2a11bc23e81511d21051e1658011019605940a39256844f11fc38642238b1e0542004c14f1bba4d3c0048e91025a3a0c140814f1bba45a4782815182523a62004c3d3025a3a0c140814f1bba45a4065939109220fdc2368e990d3e16340048e8501460a5c07980731cf6088c3e781508447070c1118e88801304b4741814f1bba0a04236916907ee1a7c2c693911d320f4c24880090481088e0e28c851d290546034934c801304b474181e9013611b40a78ddd07ee0a048b48069269a11b40a78ddd07ee04b4741828102a2087c38191b70d56447c0048cca82a3070c73d916905964e12096c15105363a649d5815105323a241498e8505363a6413e9169029e377411183ed044e3a0474b8e87081610447468e931d162db40964227813601a4021825b03ce01fc35586b30e0a1c7485892c105560d042f3875c84473a5c0a882931d0a0a6c74c8c2f185a088c74685a11982367c1c98e8f0b9e089c7308d81196e3a1a113c59f1d09088e11388c502a20a4c742829b1d32173c11380f1029e37742d48e810dfe088a2d4c1ed217d089e0a78ddd1d160fcc113815105263a142d48e61278a3a022d4c14f1bba3a2c1f9804502a20a6c74c847b05263a1404d82991d1209f48b4814f1bba4edc8ca422782a20a6c74c847b052603c48b4814f1bba163411385a91d1e1c34745804507020fcc69145a99d323a140a78ddd0b9e279c1f98e8b217e167e740827104b626320a8c0750196167c74891b31d1e16a40a88e8c8b53167c74880750196120407980331d2e)) (q (ReplayFast.packedGroup 6 0x37c9968018852733b41b582830372041471484090f86015c9b481ed00e2328c7af8f5908da01bc79f82931a5630dc8c482e105aa157c06b811f00310a4e02b80dd052646d406a8f3502ca382c04d91969c5310240f680711cc230ac84d86fc99db33b40c08f9499db10247d187c31f4e11b4676805726d207b4038927b236a1e1416580d701ba03d47569189012e39fc08982b9023604740908f2b1ed638a40de8faf050a471273fd1e7042939ee73d85e89cfb3c0478b8f131e1a0a0c00945e980ae17a273dc6c90812476a735c17f05be49ea661d2eb0abe330a725cfaf1f46163c7c34e478f121e54901844723d9157631f855c9c83017410a4e3ba28239ac6fa471b86d61c6a5f9c17117e5306603f8c190082001a245c48b246538d62de86c89c63122c21b419b881e4efc2d08039033603741174e2d81463b42712c3f71c9512d606d80ef0969174622085d09c3f426484f906c84bf40e4763900520563efc5c7825e9c173d8c2a58f5e9997332c8684a498a0213f45244dfd9bfa3e9c2a18874832306440474e0980e201549a54dfd8a8a21d26fdd049237e3f9a6fcc9870a5626026fac04101fe05cc03d4df1813609fc8fc4def936626e427e89ae97ff2ffc7a64d01839a1224680913a9bdb02f42ee8aee9bbb124c3734db9a64a18bc6ba4d6f897a35ba6cfc6410c1535be26c8a571ade0e1c5374d6d83fa09c26a4c5bd25d534e629c85529a4714ec9b84d1f82de37ba677c36d256244aa2c5c58b0b052d3e3288b4e999729bc9744cc3823e2b3a2c5cd5b041a162a475c40b11d52d3e27a8b4f0532231238dc1b9020a0aac38d81de912703dc4494cc1821e4ea20e7c631039d32e60988efe996f08049574cb3a1824ba209fc137027e00ea55bc1b5156d2136673884c8027041c0094c7b82de4d6a631c1b725d923de31d88f698c319a49a24c5581364cf2628c3371dd52c9e3348b26857715ac15d42178ad6085a61ac4ab0aa130be2368e40900b46ac4024c2d81ee4ada615c17b2505306601f92f8982b0be48e740278066009a602c6891eb92fde25e932097cf07248b54bdf8c4218a42fc85b5091e43c4935808a97ab0454602432986660ca2593c66f164d02060bc808095bf05ac56f4b6d8cd22f52013c01f004d2b063348ac0963b0adc9864b13880a318a567c06122192ade07c81d8846308c411782cb04fa3fda52ac5570ce6117a517c47f27c9286e19080db01ba2d545ef811d11a525860e590de852f0a5c6a148c58c4a391a44cc6890a9d22460a081391c2121762ec84a5076e117a42ac299046521362c3858304de4cba41ac38d0ec9203639e86828fe715ac2e247d98bd61b9a2f0c5e122611f3e1dd84dc8f0f4684192422b845649fa3bfc22903fd1d8e346833706f91d860978f1e8eaf124c2a8474d87ca193425e84ee8e7b17746ac47378962153a38ac5f30736499c3d986130f611c362f285eb17cd1bfe37d921701991bae2f28fcb24051b9e3c386068d3b026c34e46d189ea046c47c41cf85e20bcc14c81ce8d7f3e0c798816d1c710e3625e8d7709b2018c1e58037071a0e241c384ef09ea07440be921d02c633bc04587728adf012c1d2874d01550b061028789222e0b042b746afa53646e49014319831a0c62354c46d1f6d1a7e0db81d88c0705d463445e782ea31022cfc68d0d120c12129c48904a5002623b80088b2b16542cf89f08b5300d401c8b9519ee0f322cfd19b0b2a0e744f145959c62466a2b6c68d21cd15262f29190818f14443ba877723521bc41eb80d1018e076227bc4790a8a0f5c61a851089db10d482c841a8923045c368442f835a016c0d543fd8472436a1efc5390aa20f5624084f08727174c39b831286f7180c6238324869b0c84717434180ae4532196cd5b0b0d0c461d1856c861b0ce40d542cd85aa08a4965932d143642ea129c38924c909461998324848f14b45d140cb81963acc12d8ec0848712942334241856a37c2112c5dd0961088e2ac91d6844301d400c421f9c16387a0f3c5db0b1107763128d4883430aa492f4197a63a4a1412181a1032d06ce1cd842319f5056e11c931c82af0ccc33481518c7619f20a7c5dd1099051e318862305dd04b6082815a82570cdc1bc40cb84c209747dc4067820e32ca004c38321c9001e0a78009000e044414281508023060c18040098022053c003811100ce3a3c73f81571d1a002473d8ddd01963a0c09586ab0d2e46dc3ab8d9f0b1a30643d74067801239ec0a7847708ea019a095ce7f01963a0c0048e7b029e37740b68007022204b400881571d1a03d403d8147000a3a2c860858d27e63f3a065c12d000e03749cf80091cf6053c6ee816d025a001c07a80dd01964b4435586b30e0a1c740d98e851c7604ac74441b3825a00440ab8e8d275e1c52096c011059604b474180091cf6053c6ee87ad1cfd04b616580d1001239ec00380f5029e37740968e811cfe05b493192d082af002473d814f08da11ec23c8e9100cf3a640338e94825b07b400380dd045e3a5c91e859d27c63a32008c0091cf6053c6ee801102da39fa008c0091cf60c44008412b83ce3052008c01102563a0c09680091cf6001c07a814f1bba01a48de800500863fdc74082cb036504b604d80991d0a1aa473e412b8012053c6ee9125001239ec0a78ddd02560da409686b10de6) (q (ReplayFast.packedGroup 6 0x2540098e6101c206040cd8b4f045d004e0708095030202d40a2801303da034c7308a9b05c10526198832481c303840f6829311fe46847308057045e03748da821502ca09f407182cb153602d40a2801326d201c410782590bb605345f5840d0b16044c878814921163ebc830854b0e3505263028fa720fa416c80a810508ee05220a6c651029903860f68293045e038c73080b5028a015c9b480710ca203840a6c4f525d218ac31982ea81c308c41498e6100ae07b411780dd236a085410785db2342059407182cb153602d4009807117d610342c58113029a474c842847101c108c614981ed045e037447f823117d6423a118c1ed0526468402b822f01ba46d410a820f0bb60ce413b8165016a0514009823125d21c5c426423191fe2a6c8d0908720be3c6480c907708da04240e18115013608c219fc09b012e027475e41278702049a175cd811d750a4e0f6805722ca034a05ac01303da025405a8293018a07b402b80711cc208bc0a9821501c6356c94a4293816a025400981ed0526398454d82eb03020b82175c0b5012a0a4c73081ed11fe2a6c00982e105f24a5431784dd1ece0bac795836b1e910bae7a88ee505d62d442688f6285d7178c4eb42e19d624a52149c0b501a5049e037847b23e502d6093853f03da02d411780f101da14f4149819b09e10a4e05a8e6102b20252093c0b51cc202540ac8095016a015c0f68127042a15ac117827d11fe2a6c0cd841702ca004c1f682e1041e0964175871b1e8a0a4c082874b0de6077c30281b91e950bae1b58f450c0a3d2a170c0b503da23fc20b8f270c0a3cb2149cee11e863d1c7a0804f07020ea2093c1ed016a08bc7308095033605ec0c08b4e816b015c05a41218ce6155a069c01303da031602b82150abe4a5205ac1ed22c9025602b91b501ba462400981ed012a16742d29294812b02d40cd8094816b49ec02b91b501ba46240f68e350429025602b91b501ba462400981ed0b4e4a52009c415002500664c782a713b1004e3e1801300323d7c3e18e6b2081006602b81ed042a031414d8e6f03da23fc2d2805726d201c400c80a3259a21ca00cc1ed018a23fc2c680b507da102400c8013012a11b4069809f02423b947ad8f351d364f2c084804704ba2cec3a8412180ae035c8da829b02b239ba069c3ad018a0a6c73781ed11fe169405a801300ae4da403891e701a64bec093808b10f1034e8f388ff0b4a328c43640c580ae4da40f68071018a034c1178a9b01c603c499682150af621ca062c1ed1cc2102402b82150af617ea05ac1ed00ae17d4062822d01e208541c480b4818b0e240f6805701a608bc0788215016b0edc21b40959eb239ac8194013803210243e183ed03da004c04a9287045a49ec8a58e61053605947d1858d00d6048423680c507ba47c41498ef7016a3c02149cce51f310486789905b2116339423d93de812b006420487c307da015c0f682cb012a3c4c842907302d62ad410a86e1075a0edc3ac914920fa122c3648f09045d0256165840907da07b402b8071012a46841178a9b11fe038c06e80f1236a059410a83ad076e479c21b8113024241e4806905508e204240a4c1c31e9d04860a6846d00d61b848e987592292404405a905681c301ac80b905d016b04249e7409587da163404a80b5018b1b843ac8ab0816b0b2c00980191dda3eac08a816b0299025600984091f45004e00c840907da06dc05a80c50596004c8d0858d012a10a437091d30eb21bc4070860320e903862c68ab0812b3c5c786846d27be31ea009ce3f07da1f0c20480b5018a004c8c4864f0b1a0b2c08381b7028a006402b85e90b0203848da8165030a4b2c73e811508521b843ac80951562403482a907108d63d3a070c2590216022413b8675066a19841858ec71a263bf2069c64f0032102402b86c91cf616bc19f85dd0c5e1594670401387da1f0c20480b5018a0b2c08381b70032015c06e827d05360a648da8e7d02ca0254009811520fe41d480b905d08e63d3a062c107036e01ac0f69287045a452c730827d053616340099075202e4174847846d01364e048ad4013820e06dc035854b0026403482a907901360dac23891991bc902d63e183ed081241cc00c8f131b2a1b843ac914920fa015c04ac1ed042a0edc99140198f8633b47148019012a00bc01b8121018a02d406981812081034e6e18121057207b402b91b501ba0a4c8c440c580ae4da40f6807102ca05bc8da90431b9a037469587a723120b842ed8cc2816b02540898ced003206dc71482cb08120fb40a491d30de202d46349074816b044c0db82cb02921b843ac8107023a07b423686f723423dc4118409580e207b48e680191c520b2c67684090f860fb402b82eb236a059473f80a101c646242c6809520e641f423980c4812b02d404a80a100ae46d40b28c37003238a41658ced0812041c6bd9032816b038c8c4858d01c2027c05180a100ae46d40b280191c520b2c67684090f860fb406980c520e602d412c8e3e818b0f743aa90e118f61f047bd40b5818a403476a90711eee0a242229055016a02ba6bdc1b708da004c7fb81191ef50bae02b81ed00e2035c73f42939116085200cce29052600647a492cb1e7d006602b936900e20ba406a811b05ce0bac6bd80d700310a4e714805726d201c419d829301aa046c17382eb01ae) (ReplayFast.packedGroup 6 0xa66be8d4f027a137c2ab855300be116c7178028823f17346e540118022047a3ccc0111c590bae00882ea829b00440a6472780222b3a09fc011027d1c6e00888908def00444b0432d80220cb22d4c0110b511b260088e108c1300447fa4601802246ca2ffc011217517ee00891cc8beb004443c45e98022356a2f0c0111fdd174600891d08b670044438432980220ca22d6c011163d0b1600882c48b4f004443144a1802212822d2c011126916460088608857b004415e458b802233da2b2c0111c25122e00891e688c3004486f44438022326a079c01101e510a600890a48077004401d44218022425a1eec8b307a3080401643cd8e7a0aea1d4d2ad0aa90d8611b91e886230cf432082b10c1620bc097818d054e0c3452542f18a4a277a176c5dd017a09e211ac4251b3503665918525164901de08684b080eb172c2c2407396f60f445c6402b854e25fa008d28d002201d4345807700e63c546d7864905f643ec27a802b0a5e12e440980d91012202c4158dad10523fcc2ac87990f91039e157812f0c1501d641b807501cd07868b0860683b714bc3e840eba2724d22061c1e10186076a074d1b700e31aac88f401d88da0f5a008c071005600744158011106e03662df881280eb01dc03990fb25d214bc11a407180e203a403b80750b6603ac2ff407190560076038801d01d21634075860100ee01d47254071803a203c03b80711246108432185eb06d6377200ec011106e00741b086370cbe1f4c4018e551246206406c8829106201dc03885e31c8e1e7c303849308360e6c170c4431b350366008802b01b2204c2e0883681b3004441b892300ee01c420f83b7084203640758daf09650a4e12d9094802300743298011061500a60d5918503510046014801d00220bf441b80e7905601dc03984f10a5e418a014c01d00220bf441b8029214217944184029802201d4039833b20f618cc014401192460044073881e830f0abc6cf40e7a62e20642938822805b0ce4149401181ce0074407807300e200b40c386370b7e170432f8011025e0d8415388091056200c41491011caa156439288190f1a0c42149c0bd0bba09ea016c4c706c201dc0388421030e4a34252802d0faa097e19c85db2125061e181801c81cf01cc0388183027a220c2928886805301dc0398eb8803b097c0738293003a00a43ff87f1197a4b7c85b839b0fee1fe200ec29301ce203c00e812f030d0b360dd81d8830f01d403981870ffe43ec297884306760d1417687e4805301cc0388188803b039c149807300e200740c487fe803b43ec297807700e64ba42638071031201dc03a8029003a050c77d8ef1046a1fe42c79130852701cc038821e84bf01cc0388189043e1faa073c07500e6039c46290f525ba1c9a073c9231016203c3db85bf01d2039c1b280eb0c020fb41a2807700ea01c4812901d1c923f6415182a91e0909062ac8590846b01dc03a85e120cd08be0318dd6830f01c4039818683ef17041dc86610ce636a20cdc5c121fe170433086230b0d06462e88606829b18e433490c51fdd047e31d811f09ae2b3a069c1b10cf6119a062c92b133d00362d5814d001a031411480d30b4e16b40cd81f71ac606420fbc0c5029a0ba40698184829b16ac2d685a701a6031411483e902b2362c0a6861f030a064602a8e0901ae023a062cf110336004c94380c501a6032c13881f70322015477e902b09be0a4c82141f78336004c06280d30b563c4494382710046023c08790f108c2097a0a6c00d154d034e0c08f1101a6008c01091b103ee18cc0a69287045a03b41289139035105360fb80d3004646c40bf818102ca0b2c1178f110b56004c062819b04e2032c0a684df09c208d4120829389a2260a117c22f06721d7a11ac007012e08d47808f1d1dca3bb423e829101f23cca120ced31f3e344c7a842359eca3eb476e8d131e3508c67d6854b211107de06980210046066c0fb822f0b5a19ec33a866f0cc24e2c16a82bf21ce0c0a117cf11030206c20fbcf1102a706040a940d38302066c038808f01ae037c0698035098a06448d88935154e4e2c09bd2a918e9034e0c0808f021e036c06b8f11002601c401d81f701a616ac87881372716054e33c81b0826f003404540d383ea09c4270855103521a0c89c40c58336004c02c8409070e0314047914d01be060407083ea818b0e1c204805900e2031409b80d30452023c8a680d702a600ea069c409018a04dc1c380590336004c03883e901a6038404680db184504de2048059070e066c009807107d6039407880df011a05ec0ac82351aee16a2062c40900b20e1c0cd801300e20314117813707d603940788235220e16a209bc22f081201640cd801300e24eb4069c38701a616b42d5935f097a038409b8231224600ec58f80a3013e09c40658b8f10c108c6006932c845f102477140e19aee034e1e683c90bb24baa062c0590812023c1c384090ca201649af807101ae037c49a83eb05e208a42d380e0802701c402b81ed26d2004c04781910682035c06e80df2312193c069819b0b4e03141c389350076054c16682eb228e4dca0a6cf631f563b6c6898f1681a707b402b80130322023c06b936900e2034c0a640e1a28e0baa069c057002607b40c88159068102d604b809d1d45025612082512271004e009805703da45940f680b5028a)))) (q (q (ReplayFast.packedGroup 6 0x145e52785170c8219543d991171511274e4e98529139d24ae2de892a8a2f293c32086550f66445c28b45ed8bda1eca28bc51713292c7e2e590429623493430781b096171e3c6ba8b07828204e42f44a899512273a45ed2c90b5a053a1ddc8bd0f6242743d9879512b20eac1dd8b63057a2e7a581c52923dd28ee6b3860687fb28ec5a883fd16292bfe2fc9044951314945448de9128d29fe1598a7e95ef2e6c2938bbc94f329e457b932b14492be61008aef8736235225cc4b909b12bb6126925c86c30d842ae48718abe21c2415c62710552b8e19a8614892300c42484adb87da30724b8c10712e10a2608382888d5303fc354458b8b1623162b088c4816b026405a48358cde19b413d45e180d246f22d4c6690bc114de32488348383070429b4491804616a20bbc17709212b4e08293bc80cf06ec0334599820a166252ec4c11a9d2926080926e92e311b464a428983764d0a0f5c28903d513ee4b884fa91ab0bb446a8cfa92e325c4524850714b92b3e56785050a022502567c9450a1a2cf205dc0250176018c5774ac7a636480c55ad315260d202689588090f712ac631a8bfb09ae35420b4c1691ec513e61f385b884a7022c878825309f12a8e57b85291609130e01b83e709852a765818afa952b0d0c7ab4a9395fe4af2215cadb08552a165b7811d0e552a063b19107060d29de4d7852d1359293e2f28e1e94972664293899c948f09340ff4a458d1a3682521ca7d09fa29e2520c5f7257124ae1f28e030abe444c4954a319e6e05c47244a23833e00ea4ecc6410c7e2c2a4e2d2a3172e149c5dc487b8c5e21ec2f44963886a42e420f4961960e13f457c4959a20e24d632683e5097a1b446bb44c3898623e2103c32f040d24ae32691de9247149c2958bd091ff0ce42ed802d04f602dc3fa41a18ca60682423c12f09b5209e5218527148d05462ee81508cb3211c4134319938a196409787b303561ccc18c47578a5e1d5a47ac45b164e0dc246bc50d0a02258a468c3b30b4d2336296852714b523161d88ce6914b468413948958272050419644c5898a21da418c3b3106122461df8ce6910f14a44f043718d1a42d21b7c36f06e120c62af83c51061220e25e8d2290f704e426e487982be0bda43bc6511d7d21ce2d287728c6318c45d3858490e3158466547878756169a17ac2b50f0e0bd2431c33711e906260c281890276023a430c5250a5a27b23c5c78b1339213602f81b0906f4c8401d48318c7610842fa482f86b20d6c079482b8c660b9c27c48298f0a0f0619c8278827f12fc210813f0782137a411c62f0e36136a40fc2731c8209da3f5cbf7079632f23d3c1d301e51a0621485568b670be43b14513845221ea215cdb116c90f761ab80f283c3130c30441a183c2068428980d883b707140ed41e1a2561ee435287b30f2a1e240f080d9034216cc1ee84c708562e1c2918b80885718f42f2913d22a622cc30384cb00a210aa1eecb6b07ba2e1c2948b788b670cbc346913713cd0c561839042862317945514207858a16ca0f0c1a122562ba43d8909d0f721a9431e8b8b0bca36c48b386070676150440c8b84838b0cec40c41a1862a0c4432081a1114a228c542868106960d245a1932b22561ee435285e503c244f20d0d12b0f624274656906d08fa0d14394864118ae36c44d18aad040e29b44ac8203119a07140d04681a2561ec484e8db1168517be09791011345081e89587b1213a0d1478587290f66445c994910114da33bc10382a90a4a02fe0b380be862b2dfc18a83108bdb445c28bd2ff1aed0c565a08a99068a23443f5912b2142210c67787b10bda17ac29a92ef0e522562188cae915ca29dc994932b0a4e0804511802d15c10c168808a84850f0c1c3b141978672334a06cc0d9032e2e345768287153a2e0c59583470c8a148c5c48d77197a04bc3e8839b1b1a14bc43b428781b2441c0cb835f16562bb41a383052046354c2e180d9097a19340cb8a9d171a235c31d8d7717ee32f409781390f4e15941cd8453057e07c428a8a4e832f0a1c4de831113560d1c159864122563dd442187b30f6217bc399909d0e524c7494282d1059e07040cb4311866e2ba454c8347105e1d84925428790060c4489587b30f621ccc84e87290d02207c32082b3062a0c4c16882cf050e06f40cbc11903d2210c18a86411b62145c54a932b032d207e89587b30e6629dc995924b2252288c097818d06191a0689587b10e5242744018895158e2a0458890a1265225644218f4d14d217b434048198d1a04aa06cc0d9170614945bd480f8d1a0df206cc80f01b22ddc5718a93068e44ac41793292656492c7ba88430f66070428b8203022e17bc2f28733032d1eae3d5895881b3203c4d582b30c7a036429284cf0c162a52407cb2916462b1c5408645055e4cac3058a310a5a04bc6df8b209013179485640d9901203641a386410caa1ecc3998315101e2dcc409c5171b8d203e32086550f6242742928db11701076e0ed884290172cf41538a4490132b8c2928ae4900729045698a41068e2c423ffcf471cae05b47cb47f983fa09523fbc63b21691c562ac863f0e291fc606e8cd68fd72e3454c8aad15d11f9615893548fab44e439547d3a20204bc6df47a78c76136c26c814110820f2a28ac1fd05db0ce4176431196522e345a08ae906222a62215c5150855) (q (ReplayFast.packedGroup 6 0x5e47ca47d98c861f62492c70d23f9248e9f38270924332f41c387ea8e8719b4045932d0e85240e2e6869291d31c3482448e793be148c4f0487d8bf221f2077ca6f07d603bc279487d8f4a412243dc64d0d9216e2439c1b5036e1b148b186d69097120c25841699e2e05a473b4823a1e223e401b9068884b109450c41e199d2078401d480b8a322994281892c81df03bc61148059f3e398c0b68f508ffb0614926449b96e2126c5c4479983fe1e642dc47fb929e126c4a94495863612523e9c49d093225721fbc3f71c711eee7f181711e610fce48183f28f534104815844f1d8d125681784951ca10fde7ee83f71fc11e867d58e7702da3d8a3bed0d706f11d5e07c91968e87119c21c46e782020a0415587192486494c7de4655853a49ca1bac80506e9183638386e907de1be22fdc5e50dcd0c6e18d8e4f07ea393218dc3f9063517d61df84ac8be3394c82083f7206510964fa842514110fce1f990288bdf03c491245ed8e1a2bfa1f9ce5107e640ba2eacdaf0a6b12f46bb8649197a101c3684517854e2602285c5e910e50ed623283bf10f50d864918ba30a462eaa19ec9290a4e2492182c7890f2a480c94584ca82d742cc36485f4829f208c2b8413f805a47a4964814f03de028c03283890bf60ca48b940e7827e05ac88380e7153904fe09f912b0f721ec4352909d0bca0cf446e4293894a445209fc3b5060a039c0b58653027e441c4258293205a25841b082a7144a14a4514413f81ce0c141da8a9301ce196c3d9911702d604fc09e86830f1e0804285852314fa4a3c565450b94f64a3c56443b581ce05ac1da850b220e2a8c5218a7916064ca2285c3b501ce05ac8838aa314f2156c5818de2876b0c14073816b0ca60ed48838dee876b441c32d87b30f2a1e24551855b1bc62be4901429395b213f456a40e78526039c1da89a30a16145c15786410c1604bc32b87b3222e4904100878f054e175228bc3b513ad142e1da89a3055e1904305812f1aee12ee5ae8af6852712ec07383b513460a4c508932b057629aa149c6410cae1ecc88b8733052512ee1da8b65076a039c51f932b13450db6051809f04ed039e1da86410cae1ecc88b80e70fa6268a073c16b076a039c32086570f66445c2f787bb0e861ec484e877d02ca142c186853f031a145c47488e7174a441c5cd84bb068a41b465690a90a6a0db408282851871145e0b583b5220e149c2968bbc8a170ed428b816b220e142c5cd451782d6441c1da852b0a5a2f0a285c5291759039e1da864101ce0ed40b5910716a614b45a540e781ce36fa1dac7a107691416051809f04f112e67888e38876b0ed40b5910713a510ae2ad915315f222ca1dac6410cae1ec484e87b90d4a17948b3833d8eae181a182c16b220e2e4a168cf1104f5090e2e58e02827f1194662813f264906562ec92e7262105ae28b816b032a24fc286850515d62bec65e8935216e0e6c58785f3161906560b582430a2e06544b284fd0c82253432b87b1213a1fec3fe834520da32b423e8a69020a0a14159c1bb1871090e28b850b0a0a14340b5819516a62de45e18345177a210c2978551094a149c5cd419582d6190425e84db01cf039c4d1416b82d6090c0ca89390a4a24ea0cac16b0486065498f89370a4e24ea0cac16b048624f425e8d7709b2065449742438a2e1414121816b135d090e28b816b0a1a090c85b931f15c2149c57242438a2e05ac2868cbd0736090c5748c9715e2149c58042438c7a454a0cac12f073618320b5c641085605ac18283b5128905ae28b85050a1a0c140ca880b067a145c0ca83050a0a142c15985ed05a2190432b87b10e521ecc88b85170a0a05ac2ec83b7094a217412190f10f0a106a0b5c16b0be10b4628b8195060a141419e82b30972195428b85050566190432b87bb0e861ec439487b3222e0b4415d8aaf23ca05d488042d18a0a0b4232ac9c5265617c654f8527155517b63418b328973297c51a82bb119a294219ec5170a0a273c182c305032a190419e86570f66445c6bb812f22020a9c490433d8c820cf449843058c8210ac25c85170a1a19046bb90b7025e195c3d99117060912e632084b90cae1ec484e87b3222e1e2428b850d197a35dc1cd812f2406440454c893520da17c456144b98c82195c3d991170f1232f46bb839b025e480c8808a8a867b17b432b42d182d62a0a159c6410cae1ec439482b3067a0b440b78a6882d744040b58a6c832b19040ca842b8cae1ec484e8dd487770ee46c384d9028218bc2e8820b03cd06561dd8931055e190428b842b128a2b3c4a384bb225606543d9894b0f52156c495894888570eec32086570f721a942158c7d128617948ec90b7128110ae65e930312910eee32085170a0a0eec32a842b150e2c543058657068e05ac43e442b8776145c28686410856195c32087b1213a42dc4018db088570eec32a86410cae12e43d8909d085519561578a7e8777145c28289cf0a2e143419c86411396265415790b70cae12e41dd8cbc8973195c3d9855b22a61ea41cd84b88a2f145c4db85170caa2472149d241131a0a4c4e346558a2e268c32086550f66445c28b8de90cb227f228bc9ad0a2e26a41538978935b145c4d689af0a4a26c24d6cb210a2e26b428b8a88935b31f44d64b218a2e26d42ad8de3040200b44d68a898a4e26c2527c55f11ed) (ReplayFast.packedGroup 6 0x1944090862f0e26067c2f4862f1a461944199830b039e294c1ac842905d214e42748cb1010a106a174cd2308521542090c65106661624339830b14a60d6c1ac868081d70d441de8095004e0ccc51282b50c721944075862f0bd2067c38940eb8666122c3348639144a21b43f181ab033a0d441d683bd0ca2025401385a9056a194c1858a5306760d64190842916fa0ba40908585080e03ac278448b86a2025451282f5804e0ccc0ac83df05ea0cec41780eb18690f2618583c887fb176c185856104e50e2e2ed82b5077a122c2f488a5148d0d8609d884c86a302543298a2506c20d442ed833909f61324139855d048d0d461c5851902b20f7c1a8885086c30d8451280950ca60ff42ed91790bb60ce487b84fb0fc6298c0d843fd87fa14b429288cf16ba2a54597436186c2176c51286510ca645e43348333144a0ad431c8bfb198e354405b81b086c302541998a25056a194c2c384bb06c2146225dc65b0f6242743d98795048e2e7c25d45878666289415a86690ca218e45fd8cc71aa2213228ccacf054e1462280c5cb0616410a0e7c30b039d13ee2ed8a5100e90f2619c88a5028e2b14139438b926e14043d2436194a2161a186c22905ed025604a90b706190d3e3178b0709b90c36512830d06ae0d5404a8b93061f22ac2148f7e861b20645c941cf8c5e18a40e742e3897a0ecc43b82dd878a0ecc2854095944a194c1878337012a176c139827b146a028c6e480b713a60ecc2d385a50ac60b74926830d095a2bf41718360861b176c19b82730146274c628863913890b7660a813d14ba0c3204ac095144a194c1c582dd0fda32f46bb83c5076604e4285866d15fa3b8c5b642dd869e0b721c5c2f9027a218c029818a863315e426c430f812a2894329830f0bb60cd413d81db18a202dc0478a42861f0254512865303b63ca434284fb0d06289c52182f9061e08e40299143181903ae2978842812b289431c80950abe0cdc07585db04e6314413d81e7238602dc7888255146a0ecc6e485a52646271425682e38b1a1dcc36e87010db61b8c383809d10e611ac97742558c9e2e541e4838b070e414c6e4927d0b7103ae19b865304aa03ac8bb917881d7289404a80eb069e1a0c17188df0af10b8e1a78683066e04f48d681b100a60c6212aca25012a03ac1a786830ca618e417c88df0af245e4336867304aa0cdc327855f0c720de4169835705b20b8a2bccee30633157c31c932316da20c412a8318869f0cdc327855f0c721d8c455881905a60d3c1ab82d92286297c02985790cda0b8e4a5888b098210ba075c653144a02541719179172619b419b87631032203c169834f06ae222c85380ea85c70254512864f0abe18e42d886830e460cdc32791cf031e0df4335875f233e017c67a83c907160e1c171475fa1ee1f52391c639144a025487b83370abe0be477187e30e1206c4327919f00be33d41e48cc7070e0b542dc45b1a1ee0cdc3b18819101e4d2416987e3231606c402f8cc68af31a3431c867d15fa2db218cc2b70efd095632791430ebe09542d887f903f61c8c272907a812b28943298095066e0c642ed827304f602dc1b045619b924d1c7018ac5028d0d8605189d30766169451a8dc90b964d1c701862311822b1443c432da6363ea41b043198ca6289404a82dd0d060cdc98d90f9166237e431e831885bb0cdc346876311562064169834f05ba0b648a185cb065a15842c3862f112a13722b0c66d0c720f142bc894a865b18e42c286290cf905a657e808a812b194c04a85cb11fd02563298b1f14c21a0c19b8a250ca60be425685cb210a1f4c2e58fd30ca222bc1968255202e096c04a858720de18bc2b08a8d20fe11044c04095a1ee3ecc771816903560b6c0b08094865b008c01a8b950659298e2e5917900be1fd2530c8190676409c1234a5f950a1f52528c15910e1203e17c880e94871a1417c8780946b176c19b86691469157611b855c947f0ef41d68328946b4d4c7aa89d307660f142d3824d04e52896512888491a3333c4684a2581ce1d8c073868d0ca60c1c8838a2494630a9c4c14a29932a0a9c4bb4a25866e44dc25d49d7a26e268a4e9c1e7160e40c24e2c68d06e21f447bf9297090612c420886929183176c2f480b7118126b6531852914e116f61dc85bc93531a3489b45bd8b7a428a4bac5db04f515062a08606847708ec4494973839a03ca4b2c64d0b512586328863509ea0b6c045477b8b96183c3498ab087fb196c3d8909d0f661e543bd83fc82b726bc4c189bf02b627f22c3c5cb0b0d032e1e283b30ee6142c2ba80a3013e032a4a5c94b0c692576051809f04e1250e4a1860e8197032c403494f806200cc2b4494d8942155a4a5c1ff084125261d88194928f43646664885910a148c4a2c52b13d9250e9ab91b48ff70a9c4bd439d8026250c0464073873a01ca3e9c7d30ff510c6021843092870d8c17742479732149412343fd87fa2d4a3bdc2a7146a1dec53043058c0e124c1824941928205e40b78e0c928338840b88f2283970c940e590ea927f10442ab484b9096154a49dd04f127641341fa904a92770fc41fd90509273410c7ca816f1e7d24de2f28bca873b24dc1ce8bc8925b24b45e6439d873a0e845d94937873e0e845ce449ba122126a385c9750e1625ca498ca31204124be5ba8c27064d24b61d18bb49257))) (q (ReplayFast.packedGroup 6 0x1e0b28785000e103c087902102ea3be430780d30f6d103e0038165236a015477c81752041034e207841520423b0c80f901b1bbe4072003c16501a6001c02b8013068246d406e80df083216fc3238409252110660b28057236a043c1a085bf16d1001e069858d02ca1e1420c85bf0e52183c39182df09ae001c0ba8ecb065a3f1a003c007065a3bba26bcfeb02ea3bca20cc0d30b1a05943c28ecd1f920cb47f6905d0e2a05bc16f8f48865b079437f8ce281a705943c2875f0c9644440698093236a30dc02c805718e2066c3308cc1081e155c3bd877f067206c2069c75f2222192c31b81650f0a035c06f810f0e861d8406986610ce619d43448c710f0e183c02a85b1065a106426b90d904f61a040ea911b1f8a152c7e34681818a3f22069c1650ebe035c06f8785021e1d8406d80dd2222197c20a80d30b821a0465e87868eff1dfc0ea80c48f0f06c40d6811d24e91dfe108911b0ef51a0619c868104221dec06281d522351dee7e28fc31d5e3f046ef8fc681a7043c0b284151276155c08787850c1e034c26f8b6a8ec3192c3b08661081e4d9c8a647618f0a19d463881ad0c1e04742048cbd24e91d7e0b283010d1604aa20ac4151dc51ca60b28093229a183c06d802102c61c8e391816702de3bfa391cee102ea3d1a38ad05d02f205d40b78e591e0230ac7a447138b764d1a383c669163a08a457646eb82de05c471546dd89c222fa137c4e309d6436202ec05d230a4cbc13790c68d9b11ac220888e8d0b011403e936301fe3e1232dcae71dbe196c56f81751c0d196e76f8d1f1be5195e4a087fe8c2b33043f745d193962ffc4f244799fba11e47f245bda36a004c8a382ee8b6f0a9c4c445b187720d3c2c145a98672177405e8bc08b0f380c01d820d0b1515e61e291788ac7176c2b1820b0b1115c629784b68ac34d74079455d997a12f48fa87bd05c50bae2c1858500ca0baa2a0cab9269114662ec8bc08a2f2b0436e45018a4630c20d9c6eb03663fea27ec9a3040a263227dc9110746244a214c429120d1326256906a898b0e5c21d44bb8ce619ec1be44a789160cb2117c141045e1372245c1410f9d117e0fb8d2f0b4d10a6102890886a317944d143058bca0c12196c7870ba1056e01480e68173129c0594029865a056c014912b0f661e2419b88ab1b7e02e4097813906a20e6c1d792030076445c4d185b725360804176824d138d09e622c88f48053194c13c868d02b618ec19683cd00520a1a13cc15b0d060d44895839b0f661e2490189a3058228e413c8a2a86a332f40ad40b9828202e20adc32d02b615ac0edcdbf23d200b40f78d2a82b7076c1a8815b0676259a0adc1db06a20cb419b842902b61ecc895415b8d0615ac3c487331166031427e815a8853196c2f287b30f12480c1cd87b90d4a1e5426586070846124c8ff845e883718847ce413b827602e2196c41b065a048220dc121040218f4857855b13450ff601c8fa087934a6c3b0912884f344ac3d887290f661ccc31e834704f21c543d58c72877b09b470043ad8e6237840d5438b839a0ea21a8c9a3265626b219ec21102410cb6100932884f3195c8a9855b04f10c6e01b84c483ef12fc5f241dd83ba07da18cc46d1c490bd62978dfc85d306c408e8b5485a30abc15889a684f31ecc3d8839b0c25091e2f2854111b904860ed812104b20da40428279048e44ac3dc86a50f661e5431e81910a56283213cd12b0f62427413c8ba9176217944b48ba084f344ac3dc86a504f20c4450542798a562f8212ac52713ed091e89587b1213a1ee4352863d13e6206c40b8db1227a179451d41918ab606448a941cf9a7622020cfca75134506462f28190828f44dc5e341218242051c995898103b64cac2958986828f076c87c4121810a076c55a4111954a14ac55e40eb8bd64762065d1b92565025636683d6811312ac0448110810b194c5128095010a032c075855f199e079c1d985db12ba16946a48a4f06720b444a882a481d702142af80cb03ce176c6a48a250c720ce413d805f04aa09ca065c085019616f404a8a25010a032c07586530616048499c84bd0632028c04f8147181a22742938896828f209c286833c8243021451280cb01d6157c2b88cbd0af2028c04f8bdd100d03ae88380cb812a233c15388cd0a2d021604290b7019502160908653144a0214065863901d632f43f68d770ca20f141d98139028d03ae3298095010a032c0758b31065a0d0c5a44121a20e032a075c0eb0d05032e5c98085810a42dc06540eb804e274c1e283b30486169a065c653144a021488380950ca232f44418d7717ee0ecc991813901d644e4090819f0062028c06b80e301ca491c652808d09624a4c04580cb05ae0c6c40a419f8766194431c81478b4a17a43bd41218ca61402075c669004e142a042c095144a194c1a88085067203ac45781210bb6051c0f385630791051e1d683bd0b4a0ff432885db080e229418582ef143e35a41394121810a03ac1a880950ca628942ed8639067222bc328812103ce229418581cf028e057c2f480b704f20c849a441218c7219a419c838b006a067c4368ec5147e0f8c30a882e810b025404288cf048e17ac85082a70686233451940eb86a228940ac80eb0a5e1544841855321a219cc47540eba0c6091a042c351012a2894329802701d60bd419982b50c72) (q (ReplayFast.packedGroup 6 0x11c4236846b1fd23f747ef84e109ce115c90a43b188623adc1498fdb00be3f8c1e88e391f06092c7f0854b04d20dd407a8d151a2e034c55f86b50c0a1dbc7f48fe7093e321421f91810b25034e1498fdb1f060f4471c826904963f8406b8d151a2e001402080431de23ec41d88fdd0d523cc427584e301a50ec67c183d11c723f8c134837501ea13a479881b717e50a4e7f183d11c7210c475b8f8302f20ec414944319f060f4471c803f1fc609a41ba824b1fc22afc35692170a823f6c23e84308a830f4471c8fe3007e0dd455f86ad242e118e1258bbb1fc10f460858eb704963f842318fdb089e0f447ee8fe31f06152c134837501ea2eec35e86c10de61dbc24f80d118d205bc28cc4e91e61118e1e88fdd04d2037c68a8d17070e102436e8fe687a3042c75b8fe304d2092c7f083d11fb6118c23ec43f088a0dea231c24b1fc211b47c18fe306ea25c43b5876923e2485c629843782163adc218c0f501550f467c1810b1d6e092c7f0844f0a9a25c21bdd1af1fbd0a4e0858e391fba0dd407a804500fa1aac1258fe1235230ba134c24b1fc23f9413485431fc509a67f283b11fba09a475b8f83012e01bc1258fe108de0dd407a80df0526019c3b3837a85270a4c1258fe108de0dd413f8fd707a21dac3b491f1242e10c48a48fde8863092c7f080f501ba10c40568fb11a8609640574431887e113c71883891fb50f461ba824b1fc203d406f837b893e10fc22284391fbd0a4e1498fe884d30ec47ee8fe504d23f947ef83851f0606ec037824b1fc211bc1ba80f506f63f5c3ee8df086f73f7c085824b1fc203741bd83d104ca350a1e8ce3908623ec21bdc38504963f842378375255509a61258fe108de0dd407a82690d561ad48d4876f06f6127c302837f087e38c47f4426984963f84237837501ea037c134849f087e10e21bdc37504963f8423783d684d33e0c037824b1fc211bc1ba876b0ece47c41348e5b00cd09a60858e3904963f8406f828504fe3fa47eb83d1086e3b6401c837f04d249f435c858d06f50f460858e3904963f8422b81291fb50ec61258fe10c0a3fa47f3859b24750dd61258fe11fc60fec1fa8fdb1fba3f9c10983238c0a3fa2149c24b0c0a3f82125c10d021e3adc71c82930496224a159c3ff07f23f6c14bcfe704263f72125c6ad242e092c7f4810f1c72043475b803f01ea02a40668add04b23ec414b8fd68527043c71c8f8304df05e47f1424b9fc603d4087810d1d6e3e0c1258fdb1c7200fc1ff8abf04de1ab490b80dd15ba02a47eb82591a8509be35692170525092e142810f1c7201a40868eb7007e025c7c180f51a2a345c1258fdd08f63f8c1fc8abf0d561ab48d48ad30eba485c7ec81bb036a06dc7f28f6d1e6209bc149c0cd1f6109be091810f01ae0a4c66e865105ca09bc2ff42938246035c27584e307ae0dfc393424b850a043c71c810d1d6e00fc04b8f831fc605e412584e91e620a4c23b90b91fbd0a4e0db80f50bc1092e0878e391f063f8c0bc828500d2043475b809701ea3f942a2847d056505ce7c18e390d7e05cc6118ef0846f31dc63a867c8367156c05e8463092606ca0f4c343056217940f441af835e08dc6a341e787a24ca20f0c3390a8103b62b18e030b822e5205cc639067202f466980b90e7a395428c8ab901da095c8f440b9a3d202e43358dbf0672334c08e80a10c7200b420c83b119f60e5c191916f219902e63358dbf0672334c08e80a10c72189431386231ea602e42c581e70cba0edc30485ca817347a46df833919a604740508419076233ec05c916f227102e66df833919a604740508419118a19748f480b9033a092c34740b98c1a161c2bf8cfb0416083419c8dbf19a6047490692510c1a0ce42c3857f25921c5c05e85db01720bfc8c6868b06e902e630688ab1b7e0ce4669811d0832083410585870afe33ec964847f0aee18e42ed81e1052602e465a838f1b7e0ce466991e90dee063c0be84f083c333ec19c8cd31b7e0474964847f0b9647a432a842720ca0c8c0f046558cd245bc89d460d867202f44ba45879156231419c85871b7e0474669454199a600b40c68cb689f31714824442581fe30e210cc0ff0431108631c85890cda18d21dece6725760ef42a08214877b0ef41084393868a26aa189c4830f4d090631f824124cd0a6e04d8ca6851f050421041e986261ce43e59333072501b60908424806f13e401286810cd200dc01c829b00da17e45ef86550b36022c37c85ad0c1901b6012868105361b8c388828f00da13e433480390d42022c3808ac508ee1b9463086db244607a42e7914510e6096434e46a1804a00dc01c84230b5a1cec306c6e907e21c2214dc4f9004a1a0401b8039259a435c11686e525321b0c04580ed01e20a6c350842321e216b489d84390e221cec30686e90d8a10fc037847b26d606fc6fb86c689f30094340866f0cd619a401c84f921ae1b0c3be880289f319bc335866909f219543618379100513e631486210e2213e43d246818cd23c4404780df021e453c3a1424d8ca62524042424b8496093480384a111790b3e32282cf0e5a442a323c4bd0c9203be65e84db076603bc36845b78bd62e422d8c2010241135e2db89d4861b18cc312830c88330834105803a881f0a046dd43a787de1aec3a491f107021b7c1d3858d0fe5034e08d8bfb0e4d) (ReplayFast.packedGroup 6 0x117404690c702f613c204ac05d1fb63f8c0258eb71f06068c7b681b5015e14fc0338001020a076437891f122ea3f942418095096101760258eb71f06068c7b681b5015e0004055845b02e60174068c7c31c7101767ee853f00ce03fc0ec86f10de6490c02e8fb125ea0fe47f1405d92ae116c68a8d1704ca01747eb847918a902ae0258eb71f06068c7b681b5015e14fc0338fe1020e076437892430156034471c83f7231d03467f080ab1fba11b47c180af0a7e019c08380011fc60fd409240ab800202ac9cd8e388157012c75b8f8303463db40da80af0a7e019c7f0810703b21bc4921918f01a63f82025c0af0a7e012c7ed80d11c723e0c0558fe101a604f607b8067185a059c3588fe50de60b32055c13d1eda06947c180d11c72012c7ed80af1fc603dc29f8067000202ac0b98fdd07f230b435686b1242e1bcc0ec913503723f947ec84830dee2b747eb4173880a4562055c03f01ee345468b843f08b202ac86386bd1fca1bcc89a413d9f06034471c803f01ee029c057853f00ce00040c68ab7035a1bc437786752486485c61680ab07da10fc425855681af3f8471c80d388023f8a068cf8301a63f84057804b1fb603440008fe3014e14fc03385510aae19d40d680d71fba0fd42368125824a03547984125836e1a7c0b986ec81af018c20484e901ae04f404640d3815e012c7ed80d1000214fc0338413024a0664798813d1f061a7c37891d301ae034a025c04b01a303e47c1404b9fc6000412e8f31009607ec7b680af0a7e019c1ff8c2d0d621bcc55b8f828097097479880d11fba0fc4025843f089e11247f092a11fbd012e02580670002093c0fdc0d51c7103467c1825d1e62012c057853f00ce034421f80ab0d7a1bcc0ec81bb03f503467c180a1009602bc29f806700020a2405586b70d7a1d1437981d901a206ec0dc8fe51fb2123421a86f708863f7c8f193cc84bb02bc02582690eaa1af412e80ab1fba10fc144c44904df10d47ef4269815e14fc03386f30d3e3e0a12ec38107e2012c29f806707b60f5c8a4858d01a211ec7ef8fe91f06322412e8e371fad093e61680f7195d092e23d925883f713a47f2418984fa03ca0b9d1a90d2e0f5c00b923882cf041c033803f185a1ab490b80ab21da10fc1bd40af815e223206bc063023a06240a140af80ce02bc7f08fe301ae05cc0b3813d12a5059e0578fe102ce3f8a0b9c00107f610047ed8e3900c6023a06bcfe707da3f8c0578fe1098e019c00084bd01ae3f746a78cbd0fae38e476787790a22059e2a58f8281af101c65e40af997a02bc00080d708fe12ca06bc0d707da02bc0008b131fba3f8c2638fdf02ce3f9424184b282cf0e1403384f71f05035e25680af800202bc7ee848111c102be65e8fe300ce116c2288eb71fbe035c057812582f6066206bc4511fbe3e0c7f184c700023cc406b8fe7027a0fe43eb8e3881af0e1403384f722923f943aa84830a7a43840e680d398423db2057ce3907f20e1423992ab1859019e0338f82812b105c7f34089985e3f72033c165000209bc71c80671e62059c5f78ef08103113c2b7406780ce3bc40ba8fe280cf09bc71c80d50003000475b810b1c7202047f28f830376092c7f0846f06ea03d403386f10de6490c62a8fd71fce022434292f500fa3f6c7d8803d0afe099470c408981a6000475b810b1c72092c7f080811fca11bc7c181bb00ce1bcc62a8fd703f6036c06e816502e60ad4058824e80cf000475b8089021602047f28f830376092c7f0854701a603d406d828903b20dac0b28fd905ca05ca000c0811fca3e0c1258fe10a8e11bc1ba80f5012e025424f87690ece1db490b86f3051202ac0008067054202ba04ac24b1fc2113c7ed824b1fc2037c21f844524663f7a044c24b1fc202047f28f830a8e042c07a8f310d7e1a7c378924301ad02061258fe101123f6c04081251c724d8c35586b123521a5c3798c2f1fba13a47f18f31012a3f640e18f830a963992092c08101123f6c1258fe101ea042c0928eb71f063f742748fe31e62152c23186bd0de61a7a040c0811f0604947ee84e91fc605bc798412581123f6c0858eb70096092c7f0844f185e1d4490b8436810305940448fdb01a6092c7f08e3904d23f7435f812519523f8c1728ddf1fb2020475b426989d21eea044c24b1fc20224238846d052e3fa206bce3906ea463a044cfe30112035c71c826902f23e0a06bc0d30c4e18cc06b8059076213d41c382bd0b4a453a1d8c10b1d6e016406986270c660dd41258fe101ae0b9409284e911f23f740bd8ef1008e349c7ef8389057a453a134c08901a6092c7f08e391f0609a479882e509d23f7476786f318d206d47b6831f229d09a61258fe11f06152c1ba80f50e7e02567c181b701a60dd41258fe101ea318c3d78c21059600147b690d306d209a2044cf831fb20ec471c8059031e3f8c1b582830372020475b809701a60dd41258fe101b6035c2a5808902ca05d40b78ef11e6213a46118fdd0b4a01bc1bf80948113025c3ab88b5114602243f343b18372020475b837504963f8401f8fe30a960a4e55f86b10de63992040c24b1fc2042c71c8f8306d606e40408fe284d3152c0bc9341157d034e1ba824b1fc203d41348fe307a238e42188eb71f06152c0bc82931fb6115c06983b1157e3f64358836b03724b0a22bcd151a2e))))) (q (q (q (ReplayFast.packedGroup 6 0x38e47f38e0f09d200940c2808c8017092c0cc40099fc63f940058fe900120acc71c80471fc2020404a8eb6808f002c7f48fe300120acc71c80470f863f6a023c00b1fd23f8c00482b31c723f9403d8fdf07e23f740578eb709d20492004c0091fb206e47f1807b1fbe02740258ef1008e38e402080ff0506031a023c0091fb202ac02c8283008d01667f2806f1fba01ac28c404780123f640dc807b1fbe02743ae86ed0372019c1b9400b80123f640dc8fe300f63f7c04e804b1de20a440058fdb014e3adc02380f90102016406880c780d2031a02cc04b1de2029c75b80f900123f6414881b91fc63f9403d8fdf013a016471c806907f247e47ee8bd50a3101661f680a71d6e02040258ef101f2002c7ed80091fb20a440dc8fe500f63f7c04e800100b202340c284e91fba01bc9698fe7242e1c5c06b8274814f002c7ed8fe31fca000468a8d17014e0fb40998e39012a3f84241895708b6048a099c00108020fe47f08fdd08b605ca053c0091fb20a440dc8fe300f63f7c04e804b1de2029c71c8069008203fc063d15f157d029e0058fdb00123f641488fe31fca012c0008d151a2e029c7ee806f018e3f84241895708b6104c091c339044a431c25740c7837201ec7ef809d00ce30f2053c40909d21ff2005c0091fb20a440dc8fe300f63f7c04e804b1de2019c1cd84d1002a38e4053800b00de3f7405f8eb7015e031c2208fe109be103446440c780f63f7c1c1804b1de2013c03383a50e961b5409a40bf88923872057c3ed1e21029e03d8fdf013a3f8c0048fd903720a4400a8e39014e02ae08380f91fc23adc7138fe6814f01ec7ef81b90522019c69b86ed06e5005603483ff01fe457c02e40099fc63f9403d8fdf00963bc400081d3014e120c2308fd7002a3f6c02784d10706002471c818b00d20ffc07f805d0d5a490c3a383a508923adc04f84431fd20a6c0da81b71eda3cc45f38123105e32a2004c04b1de23f8c00a8fdb09a23f9403d8fdf00ce00040048fe91902110c75b80a10892387408b8f6c801300547f281d30002029c241846100f63f7c7eb85cf1fb600047f384170e2e3ec4858870f0296357c0044015814e03447f281d30002029c24184611fae3f8c03d8fdf013a012c778806701fe00541fc82b31fba3fa4274828b145a3cc200ac04b1de201047f281d30002029c24184611fae3f8c55f86ad242e005456e8eb6802b1ab48b886ab0e0a490c07f804b1de2010403481d30002120c2308fd7067601ec7ef8067013e255c221831304b23fa48f1827d051a0a6c12290b1002a06d409940a781023adc7f08fe50002027c2218322812b3f8c02583ed07ea49341258fdc80fb324c3708759192101ee03d8eb7012a3f947c18489246e3f6c03e8fe11fc6029c21f880107f6012c77884d1009e0dfc1c783a51fba1d243b58970814f01ec75b8fe300fa3f8404a8fe51f06152c24492371fb60fec0258ef109a2019c3c8843506fe031c7ee409580fa3f847f180670a863e0c0dd810703b21bc43bb80951fb605dc09e4095820e150c03381bb03b21bc43bb83fb027901f603d912d1d6d01ee7f1804b1de2029c0238f8301f201ec0408fe500fa3db485c8fdb09a2059c79880bf0a7e32d203ecf8300f63f940408fe3012a074403e86d3015501f637880ae80f7108c03d804b1de2011c7f18067000203e40dd8545191a02040ec843f21721bc47ed91f122ea3f74206807c80f738e407b807a80fb121c258407b9fc63f7c0258ef11c720104033807b1fc2100403e86b10ef204f62a1804b1de2019c267851080f73f8c71c800108fe01ec259804b1de20104033843f08aa114475b8fdb07fe093a03dc53f1fc6012c7788e390082019c03d86b10ef204f486a8fda827b00041138fe681fb012c778804100ce11fc2408fdf22663f7206bc2611f61020607e80d701fa38e4040804b1de23f840238067049e10fc2228fdf07121e447f2813d1f0503f604080fd00021d4c7f340fd9fce07ec040800119e502067f08fdb01020fec7f140819fc23f6c033804b1de23f8c00bcbbb0d761b4c07e84d11882005c040424b89d206120fdce391f62019c437413d8a8e04f20e0c3f51fc505de1f68389000205dc0e08a2f1fc1070624983ed0096304406b417787da0004228890501ad059e9c38be6824b3cc408cc04b1de2365436c921708961862069cd951e6102ae0258ef1022e019c7f18c41015502be0da80010c0202bc7f48067020a07647f190b91fb6012c778811700ce025462085450d9e3f948d484e904963f72057c067053a0dcc7ec409580963bc404a8e3901fe05dc055d0b91fb5025602581851e623bc408b806703323f6c6208c6b0d9d02269b191bb0d9901760228abe80973f8c057804b1d6e02ac033805d1fb602547f08f8303463db40da853f020e076437886f50ede47c41fd808901a610d424f84411fbd034e235826e8157019c02e80951fc2012c75b8f8303463db40da80af0a7e041c0ec86f50ede10fc7f18a5512e243c47ee409580ba3f6c0258eb71f06068c7b681b5015e14fc03380951c72011407f81d90de2490c03e83ff1fc502560258eb703463db40d3805b015e000404a8481081a02340bd8f310962046429f8d151a2e115422e8fdf218e3f9428f8475038102560258eb7034e016c05780011a2a345c7ee8095094a) (ReplayFast.packedGroup 6 0x24240758919123a056c2ad93290402034c31e912b22a61ecc3d8839b0f2a053446a84fa829b24243ed863b0c26136426f890d0e0e0a3a075c19f0fb606cc85b84bd263e32f45fb800712220ecc24c80eb123e19246d785bb0aea246c0a685eb0c861f6448684b7068e14bc2ae890a81d732f41d9931f12222fdc85b914d000e35dc3ed80850afe15ec89586930f720044352864d01d6246a0d9c9130a4a24520cfc19f111906be0ee8cbd02ae191a0cfc917263e14ac488418d840204bc3c78084831736e40424189923a178c65e839b046a245202ec3ff00b905de2b3851282e7157c389416780ae0e720aec5670f31055e1dc82e2829f06041be407d87da202a023c2ff0ec500ae19b868d02ca18ec5fb8cbd26c2155c3b18943184609e41838c9d0c9236bc2ea9093252615f44904007808e272c0158007067605743248637102a0d0c4de866906660ad44ef832502ee32f425e84db02822fec0fe85a6808f00ac888815c805726ac003802b0726272a015c8e71efe1f4424986450a5e0d4c4f340078056001c033890e800f00ac4f0815d132e2054003804713ba12f426d9111025e272c88481d5056226f40a785d0800f001c0b9802b13c2265c4d582af02ba192425e84f3028a059c35140478056221a003c047000e00ac7194047800e074c015815d0c6e03c41b2836713be1a2c406852513ba32f40ab879b0afa14da003c165005605740238ee30c1e001c26f807d1f2d011e32b816500560574324899709c613a436884db13ba01f465c402b82ba3c5401589cb05f626ac3228f7f092617ec4f3402b8056243c883817280570da402383390055011e0ae81651b5e185402386c32126195c0c489df17ce149c0d687ef08ba276a0c4c36902ba3c540b283011b5e1854023865705ae1b0c12889df02ba205434486490c6e154c271852503fa149c4ee845f13b5011e1b4815d1e2a05941808daf0c2a265c16d89df031204bc0c5819f137a2c6c0c68c9d0fde011c849419f82ba20541ad83590fde128429389da831714e41ea88988313277c6bb8176830b00dc70a41678a62277a0aec15d13b6149c4ef415d82ba02e40b3897e82ef14944ee416791ce059c4cb89e92656278c31c85d90ada26f44cb924b0f8e04bc100878f02e70bc44ee4167805602e40aec9e313d244ac3d987b90d4a265c995897f0bba0c144f3414b8666327c511930881d3010c074840e827b44ac3d98789033e223209ac4bd094d013e102855b056208e49478f9b17a61c9438f804f0a421e4c9158eb50ba6175c63980fb08920a4423b81bf240904ce8248dfb142900ae01589ca81ef03dc8658c18824b35d40424123955a242208cc8412601045e7bf87d1092615c208ac335040220242ee8120820f4a1c8a5827281fb0b5c18340e18c72489a06bc99112f208144da40d388522462068ca131f7d031e0fb8836817f17942ee81b2816734ec13b40af91220efc232834e808f06b4217810d008d02ae9268786814f12a405940958bca37fa044c339017a06bc1764081820242c40218c0280fb278427f89dc80f7006426b807b26560a9c4ca407b8032135c035932912ed01ae00c84d722561ecc3c4807b073601aa03dd11b054e006426b912b0f661e2403d8cbd130501ee035897709a613348ea821712f501ae90184fc80cf441c446405f85a20b0a02cc33912e9012e17a823110e900763f08f8e802b17ac50a400180023e0a004c3211589000600a80811d6e016400080690971000600480151fc2151c083807b1fbe11d40dd809d00ce30e400a80811d6e01ac7ed805f00b2027c004852f0096000468a8d1704fa01f47988089003a02541428fe8803b00547f08fdd038201ec7ef838523e2005400e8fe0812b0e1c6198213091e19342d180f309ca18d49b8815d01c20af40f882be811300540048fe10a8e041c0dd80670de2076203ec04b1de2045400480151fc2151c08381bb00ce0a8c0ef86f123a6324a035c059002a020475b80091fc2151c03d8fdf00ce022425c4059801200547f08547020e01ec7ef847500963bc41f680591fb6013c1c18441093e1dac3a491211fc5016602c8fdd07da00540048fe10a8e06ec0258ef108123f8c0058e3880b30fb400a80091fc206ec03d8fdf00ce0e147f1801d0eaa1bcc634404788ba08946cb40159fc6011c7ed807b1fbe012c778800900fa3db404a809d08ea06ec03580151c7201645f38fe70666389c0d8409580f63f7c04e80471fb6002423a81bb00d6005471c804b1de213441c1806707da103427b8fdc80fb045c28f85e706ba4502035c06b1e620004141827f050a3f647eb8fe901461a6a035c07b1fbe011c7ed804b1de200246ca806b1c72046475b8f1100963bc408a807b1fbe11d403383ed081a01f47ee406ba1c21ac40258df51de1011e0258ef1008e3cc46ca90e10d621f0c6fa8e38808f1f0c71c80471eda02840e48fe301fe01a403d8fdf001211d40dd809d00ce00042a280fd03121092023ce3900963bc403d8fdf0012147c71d400b80820a4a004c07b1fbe012c7788fe51fc6002423984771fba3fa4023800b1c72010455f86ab0d2e13a4069400b9fca01ec7ef800908e63f742358fe1009610340058fdb09d201660258ef11fc6134403d8fdf00ce3cc40c28115249a02fc75b40479fc6012c00083ed0566)) (q (ReplayFast.packedGroup 6 0xc2c2e2813281ab19a4113808b06c60352079c217197a0eac25e848b1aee04e407f86fd0e9a05844ae803b04520572036c4bd0ca208940b580e101fe1dcc4a78217026a07e465e806d05ee13d49008cb306ae0f8c7bf853c80db18ec1128651042e325c07f84c5097a05ac0708773129e04d40fe8dd103f205240b08be715c6171403683e301e60d5408b406d992e04840364225842e325c3288339097a19b4335850509b61364991808b027231441ab83550ac24a9c06a822682d7085c64b80ff097a18ec37e83e50e9a057c0b5862909b64cd44b0808b044a451c06a416b842e12f437e815f01fe18ec115932102d508ae10b84bd0dfa05843a680e301ca0c3c29e42179aee038407f8651097a18ec10b866d0ee608ac89182310ad22fec65e422b845608c610b85dd01c212f407f866d0c7642cc3f5422b81c2085c32881490bba08ac2e1838d026717e4099406d8bf2285c6fd8ff900da0c2a115c63b097a194407f80e1042e19b42ee83912602136210bcbf7042e32f419c850501c203fc32884bd09ea48041c3848d14de0f2c115866b154e09cc14a8e3303a62532115c71b0ee5085e19c850501c203fc32884bd0c76057c65e8063042e089c5fd83cb0a2a00ea113c225071241a2112c2a5243a022a0b6c1fd0781038607090b70c52333c05c86690bb603fc19c84bd0c7613641d99323011605b40f9896105b60b641f4920103a60db42c888d10492082c5be41f3854a451c047416d811612f431d8d6f02da0a948a3808c82db022c31481f2829303fc25e863b197a05241df83b3077205b433586290eca39cc991808b03e7258416d87be82db0524070c5db197a03fc19c84bd0ee603842bd850502ad052665e80ff0ca2052433586290eca19840b680bd164d05b632884bd0c760e34991840712c105266bb8cbd097a4c8407f86510c762fec979895d0b4e07f4176930102da19cc33084110fde03fc25e863b0ca232f49908d7717f607cc979895d0b4e07f4176930102da19cc330840709ea1cc40a4812f07362cc487c929b0e4a1e34563416d867218ec25e86511aee4bcc65e932101fe2fec4ae816d0b4d07ce07f86510c7632f45fd87731aee12f4990833902721d94109867303e605b60fe827281ff32f415c82b70c5a2fdc2d6822b013e00ec16e83af070e0eac52b924d0462089c88883fd024212b42e6822509360b5c16a82d31cea41f482d90731f4e3d7c7fe80ff013a11cc0b68ffe844f08c45fb82b7057208ac04f803b070e0eac31682dd0ca212f41138ff109ea058417382d724ee21ec2e387b6844f2fdc15b82b90456027c01d862d05ba08c41d5838714ae49341d7830b044b12b42e685f1044e089211acf2517c508c65fb82b7057208ac04f803b07560e1c52b924d075e18b416e8651097a13bc1c6853901623c542588557092a0894877822684570ad425e822b1a46486a115c651097a2fdc15b82b910fe00ec1c384f505ae08ac1d584ad14ae453424a800684570ce425e85dd018e1194444827a844f374c579822b105508962e1887c842f493413d4213914200ea02fc7a10dd6017a0aec64d07ca008c0ae8cf510f5077e32684c283ab0b1419341178bf20a7a065c60f01ae032c39740d78f0a1e1a065c785238e13040d6405f9c2e05e4795404f8196495201bd1b925c900ae015886122221a2c8d182ff006e09544f540378c92198429a85370b76191a015c04f022e1a2c8d182ff01a6444431b803700be035c65e8d77073604bc0158a0b101a283435789c281af1a2c8888637111a26bc4fd89fd0fa20abc9aa853b0b52260a02fc03723460cdc34586490cc20bfc06991110c6e131c54b87d11efe24040ea83bd015614bc29d8493000e308c2d485031e5e035c292864506a61e2c5eb404f8d16192433091a305fe444429f82130d16192433091a305fe4444294804f00be16ec323850080bf468c17f80d3000e142429f868b0a6e0f1c2ca89eb092e1322027c52923460bfc19b80d3000e14240fd853f022e1a2c8888637101a1a4472a849d00be04bc6bb881d13fa27ec41089bf009e260a02fc64900be1c94446875b197a12f46bb839b0da20f4c2014117822e26640ef91a322221a2c324866105fe034c0ea802b03832674292899a822f44444c889a3006e07043228116806f1a2c32486610b8216ec01b41c1a34618dc345880d1326267c4d183370c920bfc0699111042e26843c180071622127428487091caa36d44bb82390a52266c65e84bd03821fe480942178c9219842c685c7042714d4446419f9dc6067a01bc68b0c92198419b85c7006e18ac3484037866e1a2c01b86908257215409541cf84f6073c1384037a346444401b8621066e0bfc411808b075a2aea0fdcb110e11077e295899e83ab0cdc8d182ff22223dfc0d58cc116ea196a0e8ce6721d1070622c84ac822f179408b41bf93020a9c4e641b5897a1b420d9c415033f183c26f4189a51e270a0a6c8b3134503ae32088c281a706cc06980eb123224742ad85e5029a2444295818923c2245c48d896f000d0536069814d0d12247431b890901d624641e6890d0fca02fc483414d922e148c48a40d3923e03ac48c814d12364a042f980d30736067c26c8915097e149c6f68910833f247c075891924ce1ecc3ca87892502034c2f9863f09f610ac48e414d923e) (q (ReplayFast.packedGroup 6 0x2e45b852311610026059888c800718dc08580c1001e032404c809d013614fc34480030672002472a909300ee09ac0708f6f03463bd47c58053201e155c1f681750016076472286f108261b4c2f3900880ef18dc34480091caa025c19f868900ed025e3448553012e027407080b506720024849826704b20444764853f013a025c2cc8eaa822318dc1a682951bb60c84325892281c3002431b86891caa01de99a92a10a9d002604e8097013619a4655800918760444621400999562ae433480bd00ee002412b808b01e210e203bccab22c6027404d8c8b1a8a08fc6808d4a80071a2404e80970136000c6559289187635148968d010aa9000e085800280a71a243f78d3900ed000e3f780530232038425586890a7e154c8fd8117023a068c0018055082e104c333866103021894928400387da4cd400180c9013a025c76b8eab052637aa08bc67b0362255c997819b0bbd014e08c80e121261fbc02981a50262045c20b8dae82630ccc5f34053866625bc1f6853f0262069c02989571b2e009427680c9013202747bc8ee71ed2002c70d41178306196c08b4131905a026404b809b1d3e02d43a78e371d3a3a9c2c78ea108163a9208cc6891b4203860708869054e20ea070c68901c2424c6d781190d2215f465e81310a5a149c47741198d12025c04d8119087e14b429b88f110a6232c1cf826282331a2408c8537026504663448637013604d41e68119109221140f4885e826b216c15388ba8267025c04d88e511b2213c46383a104c504c642782a71151038619980e1200614bc3318099013604644248845107e191418b40e18666045c099813101c2149444d4133826622b4153885282671a246bb8cbd034e06942ab90b9016904661538810822f1fa415387de822345cc32a410b805620e2070cd731e05036600e888c811b4cac09e40598ca601ea025cc6d0c0a31e2019c35507b900b61c39300803b12f426d8033067201b48838059097a08bc04680b3007200b418480e701a60d7c3f090211c9205e400e402d806612f426c833900da441c02c822f011a038409c80b3007218ec571802d03ee21041d983870c9a03642e181d7255a109c256816307bd00b601c8033115612f426c80e1027202cc036863b00961c9c01681191c0a0214987404b8c9a12f419c8059045e04e4455803b09b201b405981970486316a019c4bd09b204e4059833900b208bc883806d0072042c57180331156012a019c4bd09b20e6c883822f011a04e401981f707660e1c47c86270c9a24bc0ea85c309e214e4241811082170ce4013804b070e23e43139103143e3692046c08d021606b2070c059220e01b401c84bd11721884334882301164544613835f0bde3d8427986d70d8a110c71981bd01221d8a059d107007212f43248d7700561b44059866906be43c404540b3997a441c6bb8039097a1924368838702720ce402c822f00da18ec07090010426012c39381fd05da04640b981ae80b3441c01c84bd0c7602845ba8d77028204e40d180590c9232f427a8b27070e038401d87270ce605b202cc339007235dc0d181170142050409c80590d9202cc0738133026a19a43f08d52826b02846bb814102721b2432681a3007212f431d88f7026a0afc0f88d6c826b02840a0864d220e130c15e4133a4c20d7c18f88f68167063c25d80b280b332f46bb81170346441c01c8b75014201b419c813310e2016410588d0826717e45ba85c3127204cc0c780e711d104ce19d8d3b039e09dc10084bb01ce1c2a08bd10700720c1a088c1d713c606842db849b0446285a070c33902a201b48e5853681ab3cec72781712079027e183904080db00e4883893500da00e406a809f005232f41dc91070e1a17e418384f8813f038404f40ffa5b609ea070c0d500da00e454040d581aa01b48838039061232f464b84c70a7e0fb407385ed0e1a17e4287877523524c8c81d9149206a101c824401d86be007206ac03901ce01b464b930e813f01b465e83b9192e00e425e82350222027c29589d9160a0abc423860a813f2bc4423818680db32f48838039097a00ac3248d770da2101c1808664805f00c40178212809700ec15e832a807312f407f81490096441c01c8c97197a0eac036843b0116035432887a3013e13cc17984f5091a074c860853d1efe0c2a04fc0650ca2027a06ac0650ca21bf404fc15f044e0b6c2de4039a20e18ec25e865101fe038402580390292035404f40f38cd2059c15240d58b92032e1a08692813f0ff44a34039807201b631d8651009612f486c80e125c2085201cc04b220e01b407f814901c2027c01c8d2b1aed027e25e92e10c5218ec65e809f154e49944b081f2813f18a432880df22ae0a9404f82d905be094a04fc5cd0b6901b625e83e707d21364336833906da12f402592e101c20f2c553806d1c6612f433491070ca20ce426d84f302be032c113406d897a19ac691894d052a47a2025d10701c203fc32884bd0c7603cc025809f129e20d431a404b81e6085c65e83ab097a122c6bb813900da0524328863b0076012c8d09123061619b441482a4809712f410b848b197a0eac6bb8139007603cc0368c97029203fc32883390c76045c27991f5080e0f8c202843501aa07f41858bcf188e09cc774804b171e283208bc06d029203fc328879d01e601b4070814909d2) (ReplayFast.packedGroup 6 0x1bc30e92a50dfa1cc4603406f81fe18e431b85cd184a342c6e5811100f901766de8d20809301742c680ff022e01241f6806f17fa342c67f841100a2049c67e406f813601246128411181e017408b8c1307da16340378c01166e36f2037cc130822303c1c0806f18160fb42c6859d185211ec1ec91f1024602cc5fc409b80920fb408b86390cf219c431b8043013635ac080807f0d661c741bc8cd9163201aa04dc049023a104404d8d78823b010c02e811700920fb42c6841f023a040403f86ab235246dc6de8d1d0b3a4e846c9411d8702010c1f6858d020201fc35591a907b503ee1f6858d1b96307c6ce8411008604046c4807f07021aac8d491b707b211ec6e7859d1a5a07949274049822e03fc31c8637000e047408f800701fe18e431d807d1816304c141806f07e2303c1e3845108b610fc60b8be908e6012407d82610d96048e0dc8bf880fb001c31c86790c6e18ec33b83ff07f235fc1e3845b087e09ec61f82610476059403e411d97fa33fc1fc8d06822f017408b86390c6e27e208bcc251b960f94088c6790ce219dc00381170266018c026823680bb1a9c6128d79023a363c31c86790ce218dc675837900ba1acc38e843d04b201ea02ec05d1b9501460888c0f00a22ff208ec6390c6e430408e84110b85047607f8d0b1af2368c04dcc2500860a0c67581b9013611cc6d992bf15ae312204dcc250202047404d40ff826203fa08ec3f91b9503fe09e83ed025a080433c86710c6e18ec33b80ff08164d946128dcb008a049411b911f0d561ab43598697242e1c740a290e9023604746508cbf02e21f04091891e828b18e49988d33050204040a2836919760aaa0a2c69702fa328431c93311a6633ac3d682cb0202059418e8d79184232fc0d18ddb18922b746a64125827a03fc20592a881ff04f40a480ff083d041e40f821081ff04f431c86370c3a171407f81450df903fe31b8639025a17142c6821104b2222430d86170cf219c431d8677020e07449988d2b02a205942dc8c8701fe07bc8f48c7f090a1b9c08684b30aa60dac2218c8e820f18dc31c812d0b8a16341088259027a0fb433c86710cee05746328c4f008a0494181830706d205941bc86e7020e3162092c2cb05be049462c415d8c6e18e409685c51cce04f433c867102ba0c2c0af921d06f1057e30e86fc82bb18dc31c812d0b8a163409e83ed0c3a1bf40b280410c7208440af82cb05be05740928d1c82bf096433c86710c6e19dc181836906f2041c02686e71a59057602082cb05be05740928d2c82bb0104268863b05960be416f82db024a273c68c836b1991052609e83ed025a18e431b8c13181e30941c085c5183e16340a48bf1253e054631c863b02fa07420a4c639042219e431d8677009a0f6c5f6875503a234ac870816501fe30840d18bf4827b320c0038c25022e372a09ac6390c760e2422883ce825b04b40988d54826718e431d8405181104c603286390cf218ec33b821107fa34241e7845b01fd04b631c8637180e01146b185cd0b8a102c1f6858d1aae049e88f86ab235238f2092c2812772447a08cc9ff074627d208bc3ff1b1d0446022804319f9039631d888c814b18ec05180a501c603946a68db30bfa37642e788f30a4a23ea087caad031a061a085c5e501e9040e1a183c881eb1e5c3e492690a9103ce07d82610555034610880d081e30cdc174872a81c335dc46b40df8ca60c52012c025228a2d1446287f481bb06244cf4019966a169a009c65300260062064c4b121910306522833c816b18b40798cf88007000c09340b3800604b204ec0030205026e00191948133000c8b040978006379a00dc0030035006632782b505de0cec93886691116157c5484013800e004c327926d004e173400c8085032a0f0c2cb824d190608a44b240138b42320c32782b50cd22cfc453801304420fca00cc64f24da0062045c629265a48bc045409380561712047c5db017205a2041ca3d267e299a02ac76500560c0200bc9451401003e99b8984801b401c1da8124800b3c44763800d01ea043c820808f02ca020c00b817b001e3e5479f90430a963b1c0db8c890d3e00146264017801a023c04180551f2a043c7888ec71dfa005c13a86bb23a6024c6ca8f3e81273b1c77e82750d7a1bcc82090430c0606ec2749046811f01540068f9501be03747888ec71aca358c8a683410c1e008c0128fbf1dfa0fac5ed858d0d760cb48e980011b2a08b479f82e709ca4e2a02ad033001a043c8209043003f0fd400340179d8e003e12c826123ba4b547df400d8126023c482805520563bf400b9047001a40cc821838102ca13441f884f71f290036047851b004a024c788800f07d600347df8ec70b1a0cb40004017811e01540498017049640ca00bc9052056410c1f88006801f023c02a8f11035203c404780551dfa2414815801f00463c4476380972066005c820800f08fe411c81c844901321aec30c8f94813347c48ba9042802f2414815808f00aa3bf404981651e223b1c1f780172085025e23480f120563b1c243848f091a120481c9049208e41043d4838317761adc3a2842d171e095c190867f204501de7218e6d0b1e39e2029c2671c31003e241897280171a34395838b14bd002605e8b6e800720cc001809d013634fc89540039072042c001800900160a9c42c852310ad)))) (q (q (ReplayFast.packedGroup 6 0x1ecc3c481151165005e501801714120cdc0288a0900921f1c02cc20103162232024c9a3141244ac3d8909d0f721a941238a00802f280c504912b0f6242743dc86a5002e0cdc02480518d1a44dc50340498d06012200bca090172176c042820100b21f1c028801680b3282489587b1213a1ee4352863d13462a841888db1038a267a028c001066e1a341b8913719a9013619d8493027d012e89587b1213a1ee4352863d1b6239a48b3834b06920262024c9c3048e2ce2022c337134626a434140418932001a01ec71f213a34c465640358c5e41a2011c56b00b1006e000873c800702fc15d4001800219e431d80d70046006c00086170c3a2bd40008003030204da011c01b000219c401184170aae0392011c0010cf218ec06b800102fe358a00dc0011e2200040018153000219e431d80aa8007039400186710aad000e0008ab3082e358a000c637007a00d42c68003003618e433c8677008a08447338259103e008c0f1804d02020004694828119c6494c8db87190d560aac1b4805107da17346e04001820219dc33c86390422207c0f1802304b2399c2c686710c76016c0008369009201fc88c804102ca050c62c823700960c642cd8c6680931aac35991b70e3a338c155827f1a21000602d80070c6e19dc33c86390422207c0f1802304ee0ff4733858d00a21aac8db8ce300024b1c024405b8c7218dc1f685cd15b5014631d807f223201040b2814318bd013601e86770cf218e40228211103e078c13b8637006a1634001801b183630043028ce3184a30a438185cd0b361d641f68050809316340248d1d26c61aac8d486df07ca3482024c6390c7602f49ac403d808a4b5c00d81ef1a120194030803d0c72084412c8035000618dc0248c1b17d2303c3028cdb089e309461483a70b36304a024c67708ce18e431d8049188a36142ca83ed01ed01262c686050092363c68e8d930632166c6bf40498b1a04a435586ad2352485c36f8cdb1892312c2cd8c3e808b18dc00180350b1a006c31c86790cee01240268c1b180218146de8c2518521c0c2e680450b361d641f6827b00a3304c95c86df26dd013601a8637000601242c6801b0c7219e433b8101009a34a43028d331a6a1734022859b07da09ec6908cd10d5646a434c86df1a4a4afc68e404d806a18dc02480430b1a006c31c8dbd0df646dc90b86ab223e0fb402885cd1b82045c09492131b1d01262c6800300362ff46788d050632181467f8d0b0b363432022c0350b1a18e431b85cd07da0114001858d0c0a01245fe8cf11a1a0c642cd8cfe8093042431c863714264284898828308de071c04b8c0100860272022c0030036306c6948d05020208246de4035803618dc31c85c51b8218142fc8dd88007006c31c86790c6e19dc10d80030b8a46846e08035008a342c1398a13131626243028240808b18e433c867703da041a01ac63904b20844685825b1a99000e00d80450092014401a801b009a000a028c01b0c7218dc1f685cd1789013631c82110b1a01342ce8dc11b462934685404d8c6e18e403d83690422163402686051a1a010c68d8da6809b37146cc8d05050a010c88f86ab0d6646a438e92b901e636ac95f8c44800718dc31c8049006a08442c6801b00a216742e6804d07da000c6cc4051978a1074003404d80a2163431c861b0c2e18dc2d785cd07da18146d3805b1b25012600d85a10b5637043028dd8806b006c01a8045984a16746148605183500d600d80351b32368c2ce86051b4d00d62c6801b0cf219dc022859d1b822f14003841d006a09ec68592bf0086447c0248db2808b163400d86390c36185c31b85af0b9a0fb402680030c0a364c022805b8dbe1d6435a911e8007040431b8dc51b0a0a1423d8d03000605946ae830705b20b7c6b881c31931013633c8677006a09ec95f804d1a0a36ac0218a41223d01363028d0d1b6e010c88f80498bee1a6201ac06526d1006e30b861d0036120404d401b80de03fc31c86370036372c683840b01f6171200dc07d00de03fc00d8035009a1044028804907da447c35591a9236e017c1f68dbd00ba38f468e404981fe01bc024807d003600d4026841100a20fb402d81f52362447c35591a91aae38f46aa405b87da01c433c867704e610441f691a900be016c69e8e3d1a81017e1f68cff1c7a33f202dc3ed0c7218dc080827f04b601fc359871d05560da4035404d87da342c20f8da30202010c03f86ab23524ae485c8db2806b006c03e806f07da012407f840b080a342c028810100fe1aac3568697236e485c6de8d33009a353404080cf006a37642e78db2809b0a64685804d021a0334624404d814632c437b8ca100be308465f40358816258c922843f015a312200dc06f07da03fc059840500a201f42058d0b020201fc359871d0d5a485c9b2858d00d2012430d861f0cf219c433b80a507c2013411b8117021a016c08880351b6634cc1c1828101d2079400d82cb0226487c01d8369058a07fc15582592285045e68586390cf218dc33b827b189201ec509833d087e02b2088c101006a34cc14080e90596487c1b482ab01e609649858c48806b187414c8a9b046600d416c878124a102ce03e806f07da03fc33c86710cee02cc685841f1b460404021804d043a08dc6d98063026902ce2c686a68137120c277407d809218dc31c8c250b8a) (q (ReplayFast.packedGroup 6 0xda400088251366012c50640239366043c446400b80460074005402382b600f4011800b007e010c5968b9b0bca14cc02489ce808718f489587b500160cc415a810b173500fe293800e8047002c0f3802280530ad46e892f7039612843474023a2561ecc3c4814d04021e544d1800b0ab62bbc901400b804600a489587b1213a1ecc3ca82cb06d2002c01f855b0c7a179489e85491b62132c0e381eb0d2a1474007403f931a002e005912b0f660b041a8400ba2561ec484e87b90d4a4b6429786070926008c6c1808c8013040c96286751a61000601f80010bb6381405c807f0086002c40c924d0db621cc00487628087000405c8e050bb600ac0218d49010a24940474043800222ac1dd8e05007e02743c28042800320640298001005600fc3b188ab1efe120c255804680a70004015803f10321d8c4558d830956128c023c033060d010e3b18819007e1b6c439800981224c643e84001803a00ac004803f066e1a340008121078e2c4406985cd00e6201481583ad103100fe19b8047220e010c0298009007e01cc4078004807f014c021910700120f1c346804702ca14fc12c833706d217347cf80c30de21bbc921921700c22dbc76980f9015200fc0a78e6280c3364478880611cc6227c7e640538086176c70280b900fe002c40c80b1016e014c2f780c880a70be40f940439efe2914455868d066e010c1cd80530bb6381420d862b0c5218b4950842111d60e640aa841880a7010c3e8852f1efe124c52284a30956441c023807900ee04841fe8053058e2a9a029c337257622ac346806500c2014c10380f1103101e610081210232029203bc0a5240e24b2021c3ed02ca14fc1b4807901861bc4921918f02ca14fc1b4807901861bc48f887d10ec616cc7bf84ab148a0fb434680770156021c0218e050126102c2c68e5d25724cd472f407787da1a343e190b9127e10147368e712572163409585f900ed01e63b18f7f09561a3429f836900f202b43e1893f1c5502b60438e2280f31a3452283ed220e059412c833706d201e43e280651c0a02cc754806104d63df40568f88816709641f681650f8a0d8449f83cf1d5a0ff41358f811f1a02b613f8a48808709647cf8e630f8a0864769804300c23f32043c165186e021c0bf8c6f1e0e3d447cf8d95256a030a055c6e91b22021c63740a5801e02945b38bd90d1a14945e48cbd0aae025c05540a5801e02941b4807a814b007405240ab8a4e2eca052c5251791027619c8e00800300041de409b80020baa04bc00104f1025600083968113000486e408380020dba040c001079901fe000856c80fb00049794071800221b2037c0011b0101ae0008bc080d300046ac406780021592032c0010ee10186000826c80bf00043288a1d0c6901760008370802f0004453820f0b9607c4304400d800a02140068005111a000407380850bb20dc431586210c5218b421082791efd00160738005002d00f6292800e802f003c292888d00520cdc3468146800b001400b8029000e00f428680e1127a04bc0c3403d807a005c32c868d00520cdc89b8b0c807b00a45ab8029000a003c4aa910f0f6600f429187331386204c942403d807a1a0a002d10700ba005c32985cd000a240c01489b500020cdc0c3812f036222341b8845d1efd017601e833c80a3148c007403d807a00a432980510242017418389550682007400383c7095a3e9202ed107007a2232028c03d00a2337c4464051807a00a432989550b9a037a01ec0090d1a0cd400b912b0f66445c028805d226e04bc014803d16190176000866900121a3419a81b104da0482028c0090d1a014409788d310320cec2f788430a5e1cda028d12b0f66445c00480170052492c566803d8b624472004c0010d1a0cd42ee80091caa02f40cb80bb1572085413d4017a2561ec484e8017133e1f4429788dd1345005e0038507093a02544d140059e22194c0738005060e06045b7400f801e005c01589d0802f267402e800f00a20d1400b805f0fde00f424987d880bf019c00b405d801e005c3448066807b0d1415781650a7e400c01e852f2482420435182cf020a1a7c8ce8dbc80a3003c00b89b10cc6019a00bc2a7002e0364028405b8a12001a028c01706d2020c533852914b635dc09787410d0628da00bc985002e016c00080070672003c344801d13ee140c0fd8e5500a1016e007805b003a014202dc0bd0bba30142528432802f005c1538928802f25b412c801712b602e405f896a802f24a421f801d12b614b44af400f940e0004007805d141202e4042820d0416005c19c85db06da039c89587b1213a1ecc3ca863d1b620cec02d8669056a2e7c1948b5f140901765018a090c7a017489587b90d4a1ecc3ca805f00c20644550406180ba268a02fca090c7a0174007912b0f661e543c4842b1345017650380171412039c89587b5001e0ce431e805d00be0aa4501800f141218f489587b1213a36c419d87b90d4a39a424988dd027e071c23782590f661e5499482030322152446d87cc80bf2d645ad8b170bca0ad407a405d941218f400b800f067244ac3dc86a50f661e543999117251e4a6c0818201025e2d645ad808903222d1a007c017001d016e504912b0f66445c05c80850402267494789c080a327b429689f6802f282400b8051130a4cac4ce40519412005c5038049a256) (ReplayFast.packedGroup 6 0xc00488ab161601bc256910700320082011cf3b207a05bc7c8402181a6067c18380d48007441c0088009050e004400b8019220e000c069800906be0c24032860f1261000e00e86830022000c65e857d002e441c0048307003d0066008800900324c7c00e910700060134611401980120ddc58580210cde00440168023149e00640be80fc80330084004811b005a008c3268675002e004488381a5184632a40da83a9001e10d400c402d804219ec00b80110af1008e0088009004219ec1bb811b002e17a403a4021997a0efc0048021220e308a010c0db039200748fb401780122564008806d216e17140088009220e0082008cd77002219240048017220e06d465e802d0012192488381b5002e004401584bd03ee4c84011830100aa453415287b70ce601f42e3886501120af400e835f01a6249c8108fbb00b60312011c009220e1a2402a4017a20e19240158009036a32f420383010f6d0046008910703ba192400484bd01dd00468838649001239cc2dd855f03be19cc33586751aee48842c18585005e0042004c009002e008c2dd8c5d197a005c011800903ba06cc2dd831b00724c7c32884bd078a0ecc2ba857f151a2db42858031248e017c8d38675005d008e00480170ca200e425e86610ce619ac33a8631168a32f4990802f1116055a00bc009197a00cc0048cbd077e008c00b80391aee1a344f7813911562c9c16e4033877e00ca011c009097a0f146b04017802e05040048017078a137a00bcd770272441c0118009007212f401d8465161602bc100830b00fe005a01dc039001200ec65e88830766011401f850a808b19b4335866f13de01aa01fc06100b100ee01c803b0a56014c1538034804742dc004c0390012008c01584d68047008c2ad89a3004618446bb812f00720b0c392878d0ab632f41cd84fd0ae5008e01c8009005628a46bb8023025e003c65e839b0072114c29189868047002465e86510d12472478a8023127e0e32011c03900121a241088d770cc604e465e8651239210544418063005604bc25e8c970102135401180a10146038c652803f107a21ac4718866807f1c844034023875e031c2d2806704522db428b90f1009d002601180088077011c0254033808a003a011cd770272002c0118051007d008e19b8039197a220c7bf8957227206b2001c003007a00ea001c0030cd200cc00780230092149c023c2a7008d012698f800a80430c1c03b400b80061a0c010800b0091013606d819d23f50086334805d0041012600785270092008c0028527001a081429292fd0099002e33980030015008e00180228077000c01d8669111a017499d403380ba1a0a010c07b0007007400785270a4a0034010800500060132010c00f0172149c292801d00990066256806f011640da000c001004200140388559000a008c3908018804f009c16140218fa204bc19b868d06f22dbc7bf810d0d1a34e419b81ab039a00044558033058a02342528d97004244e2046cb6f1efe04343468d390ec600ac19b81ab1e220c1c258818308ba458c02e408ba07e147c7b940878fee0c22042c3b90be9007e069801f0332394c4959042803f410406990430aa224e400f84e92065011629185270089001e24e800680ff188405a404f8c42022a014c04f0051009e15882af004d001600280a480f300144e44077800a0342039c005137101c60028a1680df001424d4065800a1f82030c00511f9016600288ec80a700145b0404d800a2e72025c00514b101260028aa8808f00145a64045800a2eba021c005151d00fe0028a0e807700145324035800a29ca014c0051611009e0028ad0804b00145104023800a263a00cc0051349004e00289fe801b001450c400b800a0aec5db80a4801300e403d400580a2002c3298005001201ec006803f13e1003689587b1213a1ee4352800b0c7a28446d8804d1cd100260058005001a0cdc3469137142100160068005001e1a3419b85270a4a44dc4f9931f13f90016007800501720ce42ed8085041a082c100836d22561ecc88b85270a4a292c4f582c9025e0062002c005001e149c0df4005801a00140048013094a3ce4252885d076e0ad43348651012a008c10790c5072a1542011c5d9006a1622009c005001a002415a8333004e19a42ec86530046157c445807100de0094009830b02b204ec1ef803b04520c3441790fd014e286c2bf81fe804b0ad4334888b0abe2edc19980270bb2194c975809b03de05dc01484e10aa1008e002931f00120ad401385d90ca6172c0128023200e0654248814a8047001498f800f0666176459f8023200e17a2011c2b50cd2026c0f783250a4a0cec49b90a0801328a489587b3222e0024100928f0ff626ea004c00d00120a9c0c5803d26a1002689587b1213a1ecc399911712fa00244bd400da2561ecc88b800b0ca6282c00688851266016406e400d904a44ac3d8909d0f721a941b4863d141a003412c88dd1b6239a40e38283013100360058a0b133e44ac3d991170d06270c02c928e800b039c0028023001a267c4c389b313860b441a380eb0e6a2efc506400d866e194c346837d060e441c4eb82d1001a36840908201155a29da006c19300190016002802384b2010a002c0e7001600144cf802314150016022804701820012023c68d065e2edc0908201155a44dc4db404381ce))) (q (ReplayFast.packedGroup 4 0x44f589fb00820042001c01f000500965188008803f007c8a6401d803a000a003c0ed000d008e12f800680432404003401f85fa001a00ec65f000d002600489ce803316ec00340178b7e001a009c5c1000d0036000800d1119002e005888c802300443cf82c1130627f42f280bf000a27aa008ce6913f900366d7800680171fbc0034003800e3c5400140098056001e000803d002500162ad80050c0e3fec3cf84470d0d001622682e080072234000c01d0022005c00080090006124c0118f7f000e006400284bd00160e6c26e812f0e42156c0064007800e00d200cc007133d002e003801e8003000400c80110006005c004910700460ab465e809708b6066425a833701a6002c0d88b271846087c04180210cad008e0088003003a01ea000c011000200740118043054e0092011c011000632f41cd8d77025e005c3f580050012441c00581df004e00dc03840018032441c00180170022002425687eb03be000200cd107002200241838018804301cc1a3807880330064820401f933e00a401a40198022000c00b85cc800735dc98f8cbd0022441c0018017001215fc2c08019013e021400f859f0196021a00cc011002e0024249806f1efe0c2400f40039b72004488380d3002e0064004800300420c242568db900de008a010c011002e) (q (ReplayFast.packedGroup 2 0x4010888c800b00f400089eb13f600144fe4003807a00040128001001a0074001800f0012006400d801f007a27aa00fc0010a5a27ec4fe85e500090066000803d137d003e00081c08013000400785250a4e00240f089ea80070004446800d0032004c05c80230bf2005411e87111a1e061402b80028023) (ReplayFast.packedGroup 1 0x3c0008003007a0092001c00100060804006801d000a002401e833900161fc400885db000e01a412b8272801302e40ed4005801a005c0098015000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38711 : (runProg 6 (evenMask 217) (s38711,get4 s38711 0) p38711).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h46 h52 h56 h63 h64 h78 h80 h84 h90 h107 h108 h109 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u88 := (R u24 Z1182 24)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s38711 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4121 u20 20) u84 84),(R Z7643 u28 28),(R u1 Z3 1)⟩,⟨Z864,(R (R (R Z5165 u20 20) u84 84) u109 109),Z864,Z864⟩,⟨Z1836,Z5978,Z1836,Z1836⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6744 u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R Z166 u20 20),Z4328,(R Z7842 u52 52),(R Z166 u20 20)⟩,⟨(R u24 (R u7 Z1135 7) 24),(R Z5328 u90 90),(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨(R u71 Z2010 71),(R Z6176 u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6887,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),Z4652,(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5482 u109 109),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2256,Z6376,Z2256,Z2256⟩,⟨Z3505,(R Z7143 u52 52),Z3505,Z3505⟩⟩,⟨⟨Z586,(R (R Z5062 u20 20) u84 84),Z586,Z586⟩,⟨(R u1 Z1663 1),(R (R Z5683 u109 109) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2605,Z6604,Z2605,Z2605⟩,⟨Z3752,(R (R Z7409 u52 52) u80 80),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z4151 u20 20) u84 84),(R (R Z7737 u28 28) u108 108),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),(R Z5206 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1869 u108 108),(R Z6016 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u121 Z2954 121),(R Z6784 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4416,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u24 Z1184 24),(R (R Z5365 u90 90) u109 109),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2058,(R Z6226 u52 52),Z2058,Z2058⟩,⟨Z3331,Z6925,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z422 65),(R Z4768 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1487,Z5521,Z1487,Z1487⟩,⟨(R Z2321 u61 61),Z6422,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3564,(R (R Z7192 u28 28) u80 80),Z3564,Z3564⟩⟩,⟨⟨(R Z651 u109 109),(R (R (R Z5083 u20 20) u84 84) u90 90),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1726,(R Z5726 u109 109),Z1726,Z1726⟩,⟨Z2649,Z6644,Z2649,Z2649⟩,⟨Z3828,(R (R Z7470 u80 80) u108 108),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4196,(R (R Z7761 u28 28) u52 52),(R u1 Z37 1)⟩,⟨Z1044,Z5245,Z1044,Z1044⟩,⟨Z1925,Z6076,Z1925,Z1925⟩,⟨(R u57 Z3022 57),(R Z6814 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4454 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5401 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2119 121),(R Z6288 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3380,(R Z6980 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z484 78),Z4826,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1556,Z5592,Z1556,Z1556⟩,⟨(R u46 Z2456 46),Z6466,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3616,Z7257,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5107 u20 20) u84 84) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1756,Z5768,Z1756,Z1756⟩,⟨Z2706,(R Z6682 u52 52),Z2706,Z2706⟩,⟨Z3875,Z7531,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4240 u117 117),(R Z7796 u52 52),(R u65 Z69 65)⟩,⟨(R u24 Z1088 24),Z5272,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R Z1972 u110 110),(R Z6132 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z3118 u108 108),(R Z6859 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u71 Z324 71),Z4526,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1376,Z5443,Z1376,Z1376⟩,⟨(R u107 Z2226 107),(R Z6332 u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3430,Z7044,Z3430,Z3430⟩⟩,⟨⟨(R u107 Z538 107),Z4861,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1602 u127 127),Z5636,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 Z2541 121),(R Z6560 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3665,(R Z7287 u108 108),Z3665,Z3665⟩⟩,⟨⟨(R Z784 u14 14),(R (R Z5131 u20 20) u84 84),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R u107 Z1793 107),(R Z5839 u117 117),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2825,(R Z6716 u80 80),Z2825,Z2825⟩,⟨Z3984,(R Z7592 u28 28),Z3984,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4126 u20 20) u84 84) u90 90),Z7661,(R u1 Z7 1)⟩,⟨(R Z885 u20 20),(R (R (R Z5170 u20 20) u84 84) u109 109),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1848,(R Z5992 u28 28),Z1848,Z1848⟩,⟨(R u57 Z2939 57),Z6750,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z185,(R Z4340 u109 109),(R Z7846 u52 52),Z185⟩,⟨(R u7 Z1143 7),(R (R Z5344 u90 90) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),Z6184,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3302 126),Z6892,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u24 (R u7 Z344 7) 24),(R (R (R Z4752 u20 20) u84 84) u90 90),(R u24 (R u7 Z344 7) 24),(R u24 (R u7 Z344 7) 24)⟩,⟨(R Z1445 u84 84),Z5492,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2260,Z6392,Z2260,Z2260⟩,⟨Z3521,Z7153,Z3521,Z3521⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z5067 u20 20) u84 84),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u65 Z1692 65),Z5691,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,(R Z6614 u108 108),Z2611,Z2611⟩,⟨Z3776,(R Z7426 u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4166 u20 20) u84 84),(R (R Z7744 u28 28) u108 108),(R u65 Z25 65)⟩,⟨Z958,Z5215,Z958,Z958⟩,⟨Z1888,Z6026,Z1888,Z1888⟩,⟨(R u121 Z2958 121),(R (R Z6789 u80 80) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z268 u14 14),Z4427,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u56 (R u24 Z1202 24) 56),(R Z5371 u90 90),(R u56 (R u24 Z1202 24) 56),(R u56 (R u24 Z1202 24) 56)⟩,⟨Z2071,Z6240,Z2071,Z2071⟩,⟨Z3341,(R Z6938 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z430 65),(R Z4776 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1497,Z5526,Z1497,Z1497⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6430,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3572,(R (R Z7198 u80 80) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R (R Z5089 u20 20) u84 84),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1736,Z5732,Z1736,Z1736⟩,⟨Z2657,Z6652,Z2657,Z2657⟩,⟨Z3835,(R (R Z7483 u80 80) u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4203,(R (R Z7768 u28 28) u52 52),(R u1 Z41 1)⟩,⟨Z1050,Z5251,Z1050,Z1050⟩,⟨Z1931,(R Z6094 u52 52),Z1931,Z1931⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6839 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4473,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5423 u109 109),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2137 46),(R Z6298 u80 80),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨Z3386,Z7003,Z3386,Z3386⟩⟩,⟨⟨Z514,Z4832,Z514,Z514⟩,⟨(R u63 Z1571 63),Z5601,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u46 Z2467 46),(R Z6480 u108 108),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3635,(R Z7263 u52 52),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5113 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1760,Z5777,Z1760,Z1760⟩,⟨(R Z2716 u84 84),(R Z6690 u108 108),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3883,(R Z7537 u52 52),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4263 u90 90),(R Z7804 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1110,(R Z5286 u109 109),Z1110,Z1110⟩,⟨Z1977,Z6144,Z1977,Z1977⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6864,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4539 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1384,Z5448,Z1384,Z1384⟩,⟨(R u107 Z2233 107),(R Z6340 u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3446,(R Z7075 u80 80),Z3446,Z3446⟩⟩,⟨⟨Z548,(R Z4876 u109 109),Z548,Z548⟩,⟨Z1606,(R Z5648 u117 117),Z1606,Z1606⟩,⟨(R Z2556 u117 117),Z6572,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3690,(R Z7301 u80 80),Z3690,Z3690⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5136 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1808 107),Z5954,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u56 Z2829 56),Z6724,(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3999,(R Z7596 u28 28),Z3999,Z3999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4139 u20 20) u84 84),(R Z7676 u52 52),(R u1 Z13 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5179 u20 20) u84 84) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1856,Z6000,Z1856,Z1856⟩,⟨(R u57 Z2946 57),Z6757,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z191 u84 84),Z4370,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u7 Z1149 7),(R Z5352 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),Z6200,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3317,Z6896,Z3317,Z3317⟩⟩,⟨⟨(R (R Z386 u80 80) u88 88),(R (R Z4757 u20 20) u84 84),(R (R Z386 u80 80) u88 88),(R (R Z386 u80 80) u88 88)⟩,⟨Z1461,Z5509,Z1461,Z1461⟩,⟨(R Z2264 u43 43),Z6402,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3531,(R Z7163 u108 108),Z3531,Z3531⟩⟩,⟨⟨Z615,(R (R (R Z5073 u20 20) u84 84) u90 90),Z615,Z615⟩,⟨(R u65 Z1700 65),Z5700,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2635 u52 52),(R Z6624 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3789,(R (R Z7448 u28 28) u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4174 u20 20) u84 84) u117 117),(R Z7751 u28 28),(R u65 Z29 65)⟩,⟨(R Z967 u84 84),Z5223,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1897,Z6036,Z1897,Z1897⟩,⟨(R u121 Z2962 121),Z6799,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4439 u109 109),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u57 Z1242 57),(R Z5377 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2079 u120 120),Z6260,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3355,(R Z6955 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z456,(R Z4786 u90 90),Z456,Z456⟩,⟨(R u126 Z1535 126),Z5535,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u63 Z2404 63),Z6440,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3589,(R Z7217 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R Z5094 u20 20) u84 84) u109 109),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1744,(R Z5739 u117 117),Z1744,Z1744⟩,⟨Z2661,Z6664,Z2661,Z2661⟩,⟨Z3858,(R Z7491 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4213,Z7777,(R u1 Z45 1)⟩,⟨(R Z1072 u117 117),Z5258,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1951,Z6104,Z1951,Z1951⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z6844 u28 28) u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4491,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1364 u28 28),Z5429,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2151,(R (R Z6312 u28 28) u80 80),Z2151,Z2151⟩,⟨Z3413,(R Z7012 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R Z519 u43 43),Z4839,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1581,Z5612,Z1581,Z1581⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),Z6492,(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3644,(R Z7270 u52 52),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1764,(R Z5818 u109 109),Z1764,Z1764⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6700 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3907,(R Z7561 u108 108),Z3907,Z3907⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4272 u90 90),(R Z7821 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1123 u88 88),(R Z5294 u117 117),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u7 Z1987 7),(R Z6156 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3200 126),(R Z6872 u52 52),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4567,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1390,Z5458,Z1390,Z1390⟩,⟨(R (R u107 Z2237 107) u108 108),Z6350,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3471,(R Z7097 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z555,Z4887,Z555,Z555⟩,⟨Z1639,Z5661,Z1639,Z1639⟩,⟨(R (R Z2585 u54 54) u58 58),Z6582,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3712,(R Z7341 u52 52),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5142 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1820,Z5962,Z1820,Z1820⟩,⟨(R u63 Z2836 63),Z6732,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z4010,(R Z7608 u108 108),Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4146 u20 20) u84 84),(R Z7684 u108 108),(R u1 Z17 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5188 u20 20) u84 84) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1865 u108 108),Z6008,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u121 Z2950 121),Z6772,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4390 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5357 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2042 56),Z6214,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3321,Z6900,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4762 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5514,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 Z2300 46),Z6414,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3547,(R Z7169 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R Z623 u14 14),(R (R (R Z5077 u20 20) u84 84) u90 90),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1706,Z5712,Z1706,Z1706⟩,⟨Z2644,Z6634,Z2644,Z2644⟩,⟨Z3806,(R (R Z7459 u52 52) u80 80),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4183 u20 20) u84 84),(R (R Z7757 u28 28) u52 52),(R u65 Z33 65)⟩,⟨Z1032,(R Z5231 u117 117),Z1032,Z1032⟩,⟨(R (R Z1921 u109 109) u117 117),Z6052,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6808 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z291 78),Z4444,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u121 Z1277 121),(R (R (R Z5393 u90 90) u109 109) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,Z6276,Z2083,Z2083⟩,⟨Z3373,(R Z6972 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z473 78),Z4803,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5562 u109 109) u117 117),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u107 Z2432 107),(R Z6456 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3596,(R Z7250 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5100 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1752,(R Z5762 u109 109),Z1752,Z1752⟩,⟨Z2665,Z6672,Z2665,Z2665⟩,⟨Z3862,(R Z7510 u52 52),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4227,(R Z7787 u108 108),(R u65 Z65 65)⟩,⟨Z1076,Z5266,Z1076,Z1076⟩,⟨Z1962,Z6118,Z1962,Z1962⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6854 u52 52),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4515,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1372,Z5436,Z1372,Z1372⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6322 u80 80),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3424,(R Z7031 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u107 Z529 107),Z4847,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1590,(R Z5626 u109 109),Z1590,Z1590⟩,⟨(R u57 Z2509 57),(R Z6544 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3651,(R Z7276 u52 52),Z3651,Z3651⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z5125 u20 20) u84 84),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1788,(R Z5826 u109 109),Z1788,Z1788⟩,⟨(R u126 Z2815 126),(R Z6710 u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R Z3979 u20 20) u84 84),(R Z7588 u28 28),(R (R Z3979 u20 20) u84 84),(R (R Z3979 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z141,(R Z4288 u90 90),(R Z7832 u52 52),Z141⟩,⟨Z1127,(R Z5317 u90 90),Z1127,Z1127⟩,⟨(R u7 Z1995 7),Z6166,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3206 126),(R Z6883 u52 52),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4634 u109 109) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1426,Z5468,Z1426,Z1426⟩,⟨(R u107 Z2241 107),(R Z6364 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3498,(R Z7128 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z564,(R (R Z5058 u20 20) u84 84),Z564,Z564⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5668 u117 117),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2592,(R Z6594 u52 52),Z2592,Z2592⟩,⟨Z3729,(R Z7384 u108 108),Z3729,Z3729⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5150 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1827,(R Z5970 u80 80),Z1827,Z1827⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6740,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z4030,(R Z7621 u52 52),Z4030,Z4030⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4122 u20 20) u84 84),(R (R Z7648 u28 28) u108 108),(R u1 Z4 1)⟩,⟨Z873,(R (R (R Z5166 u20 20) u84 84) u109 109),Z873,Z873⟩,⟨(R Z1839 u52 52),Z5980,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6745,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z178,Z4330,(R Z7843 u108 108),Z178⟩,⟨(R u24 (R u7 Z1137 7) 24),(R Z5330 u90 90),(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨(R u71 Z2012 71),Z6178,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6888,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4666,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5484 u109 109) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2257,Z6380,Z2257,Z2257⟩,⟨Z3506,Z7145,Z3506,Z3506⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R Z5063 u20 20) u84 84),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u1 Z1666 1),(R Z5685 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2607,Z6608,Z2607,Z2607⟩,⟨Z3754,(R (R Z7413 u28 28) u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z4158 u20 20) u84 84) u109 109),(R (R Z7739 u28 28) u52 52),(R u65 Z22 65)⟩,⟨(R Z942 u20 20),Z5210,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1871,Z6020,Z1871,Z1871⟩,⟨(R u121 Z2955 121),(R Z6785 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4421,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u56 (R u24 Z1191 24) 56),(R Z5366 u90 90),(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨Z2061,(R Z6228 u52 52),Z2061,Z2061⟩,⟨Z3333,Z6926,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z424 65),Z4772,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1490,Z5522,Z1490,Z1490⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6424,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3566,(R Z7193 u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u78 Z683 78),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1729,(R Z5727 u109 109),Z1729,Z1729⟩,⟨Z2651,(R Z6646 u52 52),Z2651,Z2651⟩,⟨Z3829,(R (R Z7472 u52 52) u80 80),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4198,(R (R (R Z7764 u28 28) u52 52) u108 108),(R u1 Z38 1)⟩,⟨Z1046,Z5247,Z1046,Z1046⟩,⟨(R u46 Z1926 46),Z6080,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6816 u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z304 7),Z4464,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5403 u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6292,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3382,(R Z6992 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z490 u90 90),Z4827,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u63 Z1557 63),(R Z5594 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2459,Z6468,Z2459,Z2459⟩,⟨Z3619,Z7258,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5108 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1757,(R Z5770 u117 117),Z1757,Z1757⟩,⟨(R Z2713 u120 120),(R Z6684 u52 52),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3880,Z7532,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4246,Z7797,(R u65 Z70 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5273 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1974 u110 110),Z6136,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z3120 u108 108),(R Z6861 u52 52),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z325 71),Z4528,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1378,Z5444,Z1378,Z1378⟩,⟨(R u107 Z2228 107),(R (R Z6334 u80 80) u108 108),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3441,(R Z7049 u108 108),Z3441,Z3441⟩⟩,⟨⟨Z540,Z4862,Z540,Z540⟩,⟨(R Z1603 u127 127),Z5638,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2542 121),(R (R Z6562 u28 28) u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3666,(R (R Z7288 u52 52) u108 108),Z3666,Z3666⟩⟩,⟨⟨Z811,(R (R Z5132 u20 20) u84 84),Z811,Z811⟩,⟨(R u107 Z1796 107),Z5841,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u56 Z2826 56),Z6717,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨(R Z3988 u90 90),(R (R Z7593 u28 28) u108 108),(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4130 u20 20) u84 84),(R Z7663 u108 108),(R u1 Z9 1)⟩,⟨Z897,(R (R Z5172 u20 20) u84 84),Z897,Z897⟩,⟨Z1850,Z5994,Z1850,Z1850⟩,⟨(R u57 Z2940 57),(R Z6754 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z188 u84 84),Z4344,(R Z7848 u52 52),(R Z188 u84 84)⟩,⟨(R u7 Z1145 7),(R Z5346 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z6188,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3303 126),Z6893,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4753 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5494,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2261,(R Z6394 u52 52),Z2261,Z2261⟩,⟨Z3522,(R Z7154 u108 108),Z3522,Z3522⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z5068 u20 20) u84 84),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u65 Z1694 65),(R Z5694 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2612,(R Z6616 u108 108),Z2612,Z2612⟩,⟨Z3778,(R Z7428 u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4170 u20 20) u84 84),(R (R Z7746 u28 28) u52 52),(R u65 Z26 65)⟩,⟨Z961,(R Z5218 u117 117),Z961,Z961⟩,⟨Z1893,Z6028,Z1893,Z1893⟩,⟨(R u121 Z2959 121),(R (R Z6791 u52 52) u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z269 u14 14),Z4428,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u24 (R Z1203 u20 20) 24),(R (R Z5374 u90 90) u109 109),(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,⟨Z2074,Z6244,Z2074,Z2074⟩,⟨Z3351,(R Z6940 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z431 65),(R Z4780 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1498,Z5530,Z1498,Z1498⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6432,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3574,(R (R Z7200 u52 52) u80 80),Z3574,Z3574⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R (R Z5090 u20 20) u84 84),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1740,Z5733,Z1740,Z1740⟩,⟨Z2658,Z6654,Z2658,Z2658⟩,⟨Z3837,(R (R (R Z7484 u52 52) u80 80) u108 108),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4206,Z7769,(R u1 Z42 1)⟩,⟨Z1051,Z5252,Z1051,Z1051⟩,⟨(R u46 Z1933 46),Z6098,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u121 Z3048 121),(R Z6840 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4475,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1341,Z5424,Z1341,Z1341⟩,⟨(R u46 Z2141 46),(R Z6300 u80 80),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3388,(R Z7005 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R Z515 u43 43),Z4833,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u63 Z1572 63),(R Z5604 u117 117),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2472,Z6484,Z2472,Z2472⟩,⟨Z3637,Z7264,Z3637,Z3637⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5115 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1761,(R Z5779 u117 117),Z1761,Z1761⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6694 u52 52) u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3886,(R Z7542 u108 108),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4264 u90 90),(R Z7808 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1112,(R (R Z5288 u109 109) u117 117),Z1112,Z1112⟩,⟨(R u7 Z1981 7),Z6148,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3195 126),(R Z6865 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4540 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1387,(R Z5450 u117 117),Z1387,Z1387⟩,⟨(R u107 Z2234 107),(R (R Z6342 u52 52) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3447,(R (R Z7078 u80 80) u108 108),Z3447,Z3447⟩⟩,⟨⟨Z550,(R Z4877 u109 109),Z550,Z550⟩,⟨(R u24 Z1614 24),Z5653,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2560,Z6574,Z2560,Z2560⟩,⟨Z3691,(R (R Z7305 u52 52) u80 80),Z3691,Z3691⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5138 u20 20) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1814,Z5956,Z1814,Z1814⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6725,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z4002,(R Z7601 u108 108),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4142 u20 20) u84 84),(R Z7678 u108 108),(R u1 Z14 1)⟩,⟨(R Z913 u84 84),(R (R Z5181 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1857,Z6002,Z1857,Z1857⟩,⟨(R u57 Z2947 57),Z6759,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z192 u84 84),Z4372,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1167 71),(R Z5353 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,Z6206,Z2030,Z2030⟩,⟨Z3318,(R Z6897 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z387,(R (R Z4758 u20 20) u84 84),Z387,Z387⟩,⟨(R (R Z1469 u30 30) u61 61),Z5510,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2296 46),Z6404,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3534,(R Z7165 u52 52),Z3534,Z3534⟩⟩,⟨⟨Z618,(R (R (R Z5074 u20 20) u84 84) u90 90),Z618,Z618⟩,⟨(R u65 Z1701 65),(R Z5709 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2640,Z6626,Z2640,Z2640⟩,⟨Z3801,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4175 u20 20) u84 84) u117 117),(R (R Z7752 u28 28) u52 52),(R u65 Z30 65)⟩,⟨(R Z968 u84 84),Z5224,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1898,(R Z6044 u80 80),Z1898,Z1898⟩,⟨(R u121 Z2963 121),Z6800,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4440 u109 109),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u57 Z1248 57),(R (R Z5378 u90 90) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2080 u120 120),Z6264,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3357,(R Z6957 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R Z461 u14 14),(R Z4792 u90 90),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5544,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u63 Z2415 63),(R Z6442 u52 52),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3591,Z7220,Z3591,Z3591⟩⟩,⟨⟨Z705,(R (R Z5095 u20 20) u84 84),Z705,Z705⟩,⟨Z1746,Z5741,Z1746,Z1746⟩,⟨Z2662,(R Z6666 u52 52),Z2662,Z2662⟩,⟨Z3859,(R Z7502 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4215,(R Z7778 u108 108),(R u65 Z62 65)⟩,⟨(R Z1073 u117 117),(R Z5260 u109 109),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1953,Z6108,Z1953,Z1953⟩,⟨Z3071,(R (R Z6846 u28 28) u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z316 7),(R Z4498 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1368,Z5431,Z1368,Z1368⟩,⟨(R u46 Z2154 46),(R Z6316 u80 80),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3415,(R Z7014 u52 52),Z3415,Z3415⟩⟩,⟨⟨Z522,Z4842,Z522,Z522⟩,⟨Z1582,(R Z5613 u117 117),Z1582,Z1582⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z6536 u28 28),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3645,Z7273,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5120 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,(R (R Z5819 u109 109) u117 117),Z1765,Z1765⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6702 u52 52),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3923,(R (R Z7562 u52 52) u108 108),Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4282 u90 90) u109 109),(R Z7825 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1124 u88 88),Z5296,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u7 Z1990 7),Z6160,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3201 126),(R Z6874 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4576 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1391,(R Z5465 u109 109),Z1391,Z1391⟩,⟨(R (R u107 Z2238 107) u108 108),Z6352,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3472,Z7098,Z3472,Z3472⟩⟩,⟨⟨Z557,Z4892,Z557,Z557⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5664 u109 109),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6584,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3715,(R Z7357 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,Z5964,Z1822,Z1822⟩,⟨Z2837,(R Z6733 u80 80),Z2837,Z2837⟩,⟨Z4022,Z7613,Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4147 u20 20) u84 84),(R Z7733 u28 28),(R u1 Z18 1)⟩,⟨Z917,(R Z5198 u90 90),Z917,Z917⟩,⟨(R Z1866 u108 108),Z6010,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2951 121),Z6773,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4391 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5359 u90 90) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2044 56),Z6216,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3322,(R Z6915 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4763 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1475,Z5515,Z1475,Z1475⟩,⟨(R u46 Z2304 46),Z6416,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3548,(R Z7170 u52 52),Z3548,Z3548⟩⟩,⟨⟨Z625,(R (R (R Z5078 u20 20) u84 84) u90 90),Z625,Z625⟩,⟨Z1712,(R Z5713 u117 117),Z1712,Z1712⟩,⟨Z2645,Z6636,Z2645,Z2645⟩,⟨Z3823,(R Z7461 u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4191 u90 90),(R Z7758 u28 28),(R u65 Z34 65)⟩,⟨Z1034,Z5237,Z1034,Z1034⟩,⟨(R (R Z1922 u109 109) u117 117),Z6056,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6810,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z292,Z4447,Z292,Z292⟩,⟨(R u121 Z1279 121),(R (R Z5395 u90 90) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),(R Z6280 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3375,Z6973,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z477 78),(R Z4805 u109 109),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1553,(R Z5577 u117 117),Z1553,Z1553⟩,⟨(R u107 Z2434 107),Z6460,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3609,(R Z7252 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5102 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1753,(R Z5763 u109 109),Z1753,Z1753⟩,⟨Z2694,(R Z6674 u108 108),Z2694,Z2694⟩,⟨Z3864,(R Z7522 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4231,(R Z7789 u52 52),(R u65 Z66 65)⟩,⟨(R u24 Z1077 24),(R Z5269 u109 109),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z1963,Z6120,Z1963,Z1963⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6855,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4521 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1373,Z5437,Z1373,Z1373⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z6324 u80 80),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3425,(R (R Z7032 u52 52) u108 108),Z3425,Z3425⟩⟩,⟨⟨Z531,(R Z4851 u109 109),Z531,Z531⟩,⟨Z1591,(R (R Z5628 u109 109) u117 117),Z1591,Z1591⟩,⟨(R u57 Z2512 57),(R Z6548 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3656,(R Z7281 u52 52),Z3656,Z3656⟩⟩,⟨⟨(R Z781 u14 14),(R (R Z5127 u20 20) u84 84),(R Z781 u14 14),(R Z781 u14 14)⟩,⟨(R Z1789 u43 43),(R (R Z5828 u109 109) u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u126 Z2816 126),(R Z6712 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R Z3980 u20 20) u84 84),(R Z7589 u28 28),(R (R Z3980 u20 20) u84 84),(R (R Z3980 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4300 u90 90) u117 117),(R Z7833 u108 108),(R Z162 u20 20)⟩,⟨(R Z1128 u88 88),(R (R Z5319 u90 90) u109 109),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u7 Z1996 7),Z6168,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3208 126),Z6884,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),(R (R Z4636 u109 109) u117 117),(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,⟨Z1427,(R Z5469 u117 117),Z1427,Z1427⟩,⟨Z2253,Z6368,Z2253,Z2253⟩,⟨Z3500,(R Z7130 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z574,(R (R Z5059 u20 20) u84 84),Z574,Z574⟩,⟨(R (R Z1657 u80 80) u88 88),Z5670,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2596,(R Z6596 u52 52),Z2596,Z2596⟩,⟨Z3732,(R (R Z7393 u52 52) u108 108),Z3732,Z3732⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5151 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1829,(R Z5972 u80 80),Z1829,Z1829⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6741,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨(R Z4033 u117 117),(R Z7623 u108 108),(R Z4033 u117 117),(R Z4033 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4123 u20 20) u84 84),(R (R Z7650 u28 28) u52 52),(R u1 Z5 1)⟩,⟨Z882,(R (R (R Z5167 u20 20) u84 84) u109 109),Z882,Z882⟩,⟨Z1845,Z5984,Z1845,Z1845⟩,⟨(R u56 (R u24 Z2888 24) 56),(R Z6746 u52 52),(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩⟩,⟨⟨Z180,Z4332,(R (R Z7844 u52 52) u108 108),Z180⟩,⟨(R u24 (R u7 Z1139 7) 24),(R Z5340 u90 90),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨(R u71 Z2013 71),Z6180,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6889,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u24 (R u7 Z342 7) 24),(R Z4716 u117 117),(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,⟨(R Z1443 u90 90),Z5488,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2258,Z6382,Z2258,Z2258⟩,⟨Z3517,(R Z7148 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R (R Z5065 u20 20) u84 84) u109 109),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u1 Z1672 1),Z5687,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2608,Z6610,Z2608,Z2608⟩,⟨Z3756,(R Z7418 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4161 u20 20) u84 84),(R Z7740 u28 28),(R u65 Z23 65)⟩,⟨Z943,Z5212,Z943,Z943⟩,⟨Z1879,(R Z6022 u52 52),Z1879,Z1879⟩,⟨(R u121 Z2956 121),(R Z6786 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4423,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u24 Z1196 24),(R Z5367 u90 90),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2067,Z6232,Z2067,Z2067⟩,⟨Z3335,(R Z6930 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z427 65),Z4773,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1495,(R Z5524 u109 109),Z1495,Z1495⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6426,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3568,(R Z7195 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u78 Z684 78),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1734,(R (R Z5728 u109 109) u117 117),Z1734,Z1734⟩,⟨Z2652,(R Z6648 u52 52),Z2652,Z2652⟩,⟨Z3830,(R (R Z7479 u80 80) u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4199,(R (R Z7765 u28 28) u108 108),(R u1 Z39 1)⟩,⟨Z1047,Z5248,Z1047,Z1047⟩,⟨Z1928,Z6082,Z1928,Z1928⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6823,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z305 7),Z4469,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5413 u90 90) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6294 u80 80),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3384,(R (R Z6997 u28 28) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z493,Z4828,Z493,Z493⟩,⟨(R u63 Z1560 63),Z5598,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2461,Z6472,Z2461,Z2461⟩,⟨Z3620,Z7260,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5110 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1758,Z5772,Z1758,Z1758⟩,⟨(R (R Z2714 u84 84) u120 120),Z6686,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3881,Z7534,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4248,(R Z7799 u108 108),(R u65 Z71 65)⟩,⟨Z1108,Z5275,Z1108,Z1108⟩,⟨(R Z1975 u110 110),Z6138,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z3121 u108 108),Z6862,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u71 Z326 71),Z4531,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1379,(R Z5446 u109 109),Z1379,Z1379⟩,⟨(R u107 Z2230 107),(R (R Z6336 u80 80) u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3443,(R Z7051 u52 52),Z3443,Z3443⟩⟩,⟨⟨Z546,(R Z4864 u117 117),Z546,Z546⟩,⟨(R Z1604 u127 127),(R Z5639 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2547 121),(R (R Z6564 u28 28) u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3670,(R Z7290 u52 52),Z3670,Z3670⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5133 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1799 107),(R Z5848 u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6719,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3990,(R Z7594 u28 28),Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4131 u20 20) u84 84),(R Z7671 u52 52),(R u1 Z11 1)⟩,⟨Z909,(R (R (R Z5174 u20 20) u84 84) u117 117),Z909,Z909⟩,⟨Z1851,Z5996,Z1851,Z1851⟩,⟨(R u57 Z2941 57),Z6755,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z189,Z4364,(R (R Z7849 u52 52) u108 108),Z189⟩,⟨(R u7 Z1146 7),(R (R Z5348 u90 90) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),(R Z6196 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3306 126),Z6894,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4754 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1447,(R Z5495 u117 117),Z1447,Z1447⟩,⟨Z2262,Z6398,Z2262,Z2262⟩,⟨Z3524,(R Z7156 u52 52),Z3524,Z3524⟩⟩,⟨⟨Z599,(R (R (R Z5069 u20 20) u84 84) u117 117),Z599,Z599⟩,⟨(R u65 Z1695 65),Z5696,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,Z6620,Z2613,Z2613⟩,⟨Z3780,(R (R Z7432 u52 52) u80 80),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4171 u20 20) u84 84),(R Z7749 u28 28),(R u65 Z27 65)⟩,⟨(R Z964 u84 84),Z5220,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1894,Z6030,Z1894,Z1894⟩,⟨(R u121 Z2960 121),Z6794,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z270,Z4431,Z270,Z270⟩,⟨Z1235,(R Z5375 u90 90),Z1235,Z1235⟩,⟨(R Z2077 u120 120),Z6248,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3352,(R (R Z6944 u52 52) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z436,Z4782,Z436,Z436⟩,⟨Z1499,Z5532,Z1499,Z1499⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6434 u108 108),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3575,(R Z7201 u80 80),Z3575,Z3575⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R (R Z5091 u20 20) u84 84),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1741,(R Z5734 u117 117),Z1741,Z1741⟩,⟨Z2659,Z6656,Z2659,Z2659⟩,⟨Z3841,(R (R Z7486 u52 52) u80 80),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4208,Z7771,(R u1 Z43 1)⟩,⟨Z1054,(R Z5254 u117 117),Z1054,Z1054⟩,⟨(R u46 Z1935 46),Z6100,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6841 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4483 u109 109),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1358,Z5425,Z1358,Z1358⟩,⟨(R u46 Z2147 46),(R Z6304 u80 80),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3390,(R Z7007 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R Z517 u43 43),(R Z4834 u117 117),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1574,Z5606,Z1574,Z1574⟩,⟨Z2488,(R Z6486 u52 52),Z2488,Z2488⟩,⟨Z3641,Z7265,Z3641,Z3641⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5116 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1762,(R Z5784 u117 117),Z1762,Z1762⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6696 u52 52) u108 108),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3895,(R Z7544 u52 52),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4266 u90 90),(R Z7812 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,(R Z5290 u109 109),Z1119,Z1119⟩,⟨(R u7 Z1984 7),Z6150,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3197 126),(R Z6867 u52 52),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4548,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1388,Z5452,Z1388,Z1388⟩,⟨(R u107 Z2235 107),(R (R Z6344 u52 52) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3469,(R (R Z7080 u52 52) u80 80),Z3469,Z3469⟩⟩,⟨⟨Z551,(R (R Z4879 u109 109) u117 117),Z551,Z551⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5655 u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6576,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3692,(R Z7322 u28 28),Z3692,Z3692⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,Z5958,Z1818,Z1818⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z6727 u108 108),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,⟨Z4004,(R Z7603 u52 52),Z4004,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4144 u20 20) u84 84),(R Z7680 u52 52),(R u1 Z15 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5183 u20 20) u84 84) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1860,Z6004,Z1860,Z1860⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6760 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z194,Z4375,Z194,Z194⟩,⟨(R u71 Z1169 71),(R (R Z5355 u90 90) u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u56 Z2036 56),Z6208,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3319,Z6898,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4760 u20 20) u84 84) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5511,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u46 Z2297 46),(R Z6410 u28 28),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3545,(R Z7167 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z5075 u20 20) u84 84) u90 90),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u65 Z1703 65),Z5710,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2642,Z6628,Z2642,Z2642⟩,⟨Z3803,(R (R (R Z7451 u28 28) u52 52) u80 80),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z7753 u28 28),(R u65 Z31 65)⟩,⟨Z969,Z5225,Z969,Z969⟩,⟨(R Z1919 u109 109),Z6046,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2964 121),(R Z6802 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z289,Z4441,Z289,Z289⟩,⟨(R u121 Z1274 121),(R Z5380 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2081 u120 120),Z6268,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3359,Z6959,Z3359,Z3359⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4795 u90 90) u117 117),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u126 Z1541 126),(R Z5559 u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u63 Z2417 63),Z6446,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3593,(R Z7236 u52 52),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5096 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1749,(R Z5748 u117 117),Z1749,Z1749⟩,⟨Z2663,(R Z6668 u52 52),Z2663,Z2663⟩,⟨Z3860,Z7503,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4221 u109 109),(R Z7780 u52 52),(R u65 Z63 65)⟩,⟨(R Z1074 u117 117),Z5261,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1954,(R Z6112 u80 80),Z1954,Z1954⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6849,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4506,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1369,Z5433,Z1369,Z1369⟩,⟨(R Z2160 u58 58),(R Z6318 u80 80),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3417,(R Z7020 u52 52),Z3417,Z3417⟩⟩,⟨⟨(R u107 Z523 107),Z4843,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1584,Z5615,Z1584,Z1584⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6538 u28 28),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3647,(R Z7274 u108 108),Z3647,Z3647⟩⟩,⟨⟨Z777,(R (R Z5121 u20 20) u84 84),Z777,Z777⟩,⟨Z1771,(R Z5821 u109 109),Z1771,Z1771⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6704 u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3967,(R Z7563 u108 108),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4284 u90 90) u109 109),(R (R Z7828 u52 52) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1125 u88 88),(R Z5308 u117 117),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u7 Z1992 7),(R Z6162 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3203 126),(R Z6876 u52 52),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z334,(R Z4622 u109 109),Z334,Z334⟩,⟨Z1392,Z5466,Z1392,Z1392⟩,⟨(R (R u107 Z2239 107) u108 108),Z6356,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3475,Z7112,Z3475,Z3475⟩⟩,⟨⟨Z559,Z4896,Z559,Z559⟩,⟨(R Z1654 u88 88),Z5665,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2589,(R Z6588 u108 108),Z2589,Z2589⟩,⟨Z3725,(R (R Z7358 u28 28) u108 108),Z3725,Z3725⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5146 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1823,Z5966,Z1823,Z1823⟩,⟨(R u63 Z2839 63),Z6734,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z4024,(R Z7614 u108 108),Z4024,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4149 u20 20) u84 84),(R Z7734 u28 28),(R u65 Z19 65)⟩,⟨Z935,(R (R Z5200 u90 90) u109 109),Z935,Z935⟩,⟨Z1867,Z6012,Z1867,Z1867⟩,⟨(R u121 Z2952 121),(R Z6779 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4392 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5361 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 Z2047 56),(R Z6220 u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3324,Z6919,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4764 u20 20) u84 84) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1476,(R Z5517 u117 117),Z1476,Z1476⟩,⟨Z2306,Z6418,Z2306,Z2306⟩,⟨Z3550,(R Z7172 u52 52),Z3550,Z3550⟩⟩,⟨⟨(R u78 Z628 78),(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1723,Z5715,Z1723,Z1723⟩,⟨Z2646,(R Z6638 u108 108),Z2646,Z2646⟩,⟨Z3826,(R (R Z7464 u80 80) u108 108),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z35,(R Z4192 u90 90),(R (R Z7759 u28 28) u108 108),Z35⟩,⟨Z1038,(R Z5239 u109 109),Z1038,Z1038⟩,⟨(R (R Z1923 u109 109) u117 117),Z6068,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6811,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u78 Z293 78),Z4448,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u121 Z1280 121),(R Z5397 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6284,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3376,Z6976,Z3376,Z3376⟩⟩,⟨⟨(R u78 Z479 78),Z4807,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1554,Z5588,Z1554,Z1554⟩,⟨(R (R Z2451 u109 109) u127 127),Z6462,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3610,(R (R Z7253 u28 28) u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5103 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1754,(R (R Z5764 u109 109) u117 117),Z1754,Z1754⟩,⟨Z2695,Z6678,Z2695,Z2695⟩,⟨Z3866,(R (R Z7527 u28 28) u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4238 u117 117),(R (R Z7792 u52 52) u108 108),(R u65 Z67 65)⟩,⟨(R u24 Z1079 24),Z5270,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z1966,Z6124,Z1966,Z1966⟩,⟨Z3102,Z6856,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z321 71),(R Z4522 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1374,(R Z5439 u117 117),Z1374,Z1374⟩,⟨(R Z2187 u110 110),(R Z6328 u80 80),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3427,(R Z7034 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u107 Z532 107),Z4852,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1600,(R Z5630 u109 109),Z1600,Z1600⟩,⟨(R u57 Z2518 57),(R Z6550 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3661,(R Z7283 u108 108),Z3661,Z3661⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z5128 u20 20) u84 84),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R Z1790 u43 43),(R (R Z5833 u109 109) u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u126 Z2818 126),Z6713,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3982,(R Z7590 u28 28),Z3982,Z3982⟩⟩⟩,⟨⟨⟨Z163,Z4316,(R Z7835 u52 52),Z163⟩,⟨Z1129,(R Z5320 u90 90),Z1129,Z1129⟩,⟨(R u7 Z1997 7),Z6172,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6885,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4644 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1430,Z5471,Z1430,Z1430⟩,⟨Z2254,Z6370,Z2254,Z2254⟩,⟨Z3501,(R (R Z7135 u28 28) u52 52),Z3501,Z3501⟩⟩,⟨⟨Z575,(R (R Z5060 u20 20) u84 84),Z575,Z575⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5680 u109 109),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2598,Z6600,Z2598,Z2598⟩,⟨Z3735,(R Z7403 u80 80),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1831,Z5974,Z1831,Z1831⟩,⟨(R (R Z2874 u117 117) u120 120),Z6742,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨(R Z4035 u117 117),(R Z7625 u52 52),(R Z4035 u117 117),(R Z4035 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4124 u20 20) u84 84),Z7660,(R u1 Z6 1)⟩,⟨Z884,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),Z884,Z884⟩,⟨Z1847,(R Z5990 u28 28),Z1847,Z1847⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z6749 u80 80),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z182,(R Z4338 u109 109),(R Z7845 u108 108),Z182⟩,⟨(R u7 Z1141 7),(R Z5342 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),Z6182,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6891 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4751 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5489,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2259,(R Z6386 u108 108),Z2259,Z2259⟩,⟨Z3519,(R Z7150 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z5066 u20 20) u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u65 Z1689 65),(R Z5689 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2610,Z6612,Z2610,Z2610⟩,⟨Z3775,(R (R Z7421 u52 52) u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4162 u20 20) u84 84),(R Z7741 u28 28),(R u65 Z24 65)⟩,⟨Z956,(R Z5214 u109 109),Z956,Z956⟩,⟨Z1885,(R Z6024 u52 52),Z1885,Z1885⟩,⟨(R u121 Z2957 121),(R Z6788 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z247,Z4424,Z247,Z247⟩,⟨(R u56 (R u24 Z1197 24) 56),(R (R Z5369 u90 90) u117 117),(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨Z2069,(R Z6236 u80 80),Z2069,Z2069⟩,⟨Z3339,Z6931,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z428 65),Z4774,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1496,Z5525,Z1496,Z1496⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6428,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3570,(R Z7197 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z5088 u20 20) u84 84),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1735,(R Z5730 u109 109),Z1735,Z1735⟩,⟨Z2655,Z6650,Z2655,Z2655⟩,⟨Z3833,(R (R Z7481 u52 52) u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4202,(R (R Z7766 u28 28) u52 52),(R u1 Z40 1)⟩,⟨Z1049,(R Z5250 u109 109),Z1049,Z1049⟩,⟨(R u46 Z1929 46),Z6092,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z3046 121),Z6828,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4471,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5419,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2136,(R Z6296 u80 80),Z2136,Z2136⟩,⟨Z3385,(R (R Z6999 u28 28) u52 52),Z3385,Z3385⟩⟩,⟨⟨Z499,(R Z4830 u109 109),Z499,Z499⟩,⟨(R u63 Z1566 63),(R Z5600 u109 109),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2463,Z6476,Z2463,Z2463⟩,⟨Z3633,(R Z7261 u108 108),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1759,(R Z5775 u117 117),Z1759,Z1759⟩,⟨(R (R Z2715 u84 84) u120 120),Z6688,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3882,(R Z7535 u108 108),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z88,(R Z4260 u90 90),Z7802,Z88⟩,⟨Z1109,(R Z5285 u109 109),Z1109,Z1109⟩,⟨(R Z1976 u110 110),Z6142,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z3123 u108 108),Z6863,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4537 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1381,Z5447,Z1381,Z1381⟩,⟨(R u107 Z2232 107),(R Z6338 u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3445,Z7062,Z3445,Z3445⟩⟩,⟨⟨Z547,Z4866,Z547,Z547⟩,⟨(R Z1605 u127 127),Z5641,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2548 121),(R Z6568 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3689,(R Z7292 u52 52),Z3689,Z3689⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1805 107),(R Z5864 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u56 Z2828 56),Z6723,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3997,(R (R Z7595 u28 28) u52 52),Z3997,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4138 u20 20) u84 84),(R Z7674 u108 108),(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5176 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1854,Z5998,Z1854,Z1854⟩,⟨(R u57 Z2945 57),Z6756,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z190 u84 84),Z4369,(R (R Z7851 u52 52) u108 108),(R Z190 u84 84)⟩,⟨(R u7 Z1148 7),(R Z5350 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),Z6198,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6895,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4756 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1458,(R Z5499 u117 117),Z1458,Z1458⟩,⟨(R Z2263 u43 43),Z6400,(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3525,Z7158,Z3525,Z3525⟩⟩,⟨⟨Z612,(R (R Z5071 u20 20) u84 84),Z612,Z612⟩,⟨(R u65 Z1698 65),(R Z5698 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,(R Z6622 u52 52),Z2632,Z2632⟩,⟨Z3783,(R (R Z7444 u28 28) u80 80),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4173 u20 20) u84 84) u117 117),(R (R Z7750 u28 28) u108 108),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),Z5222,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1895,Z6032,Z1895,Z1895⟩,⟨(R u121 Z2961 121),Z6798,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z271 u14 14),Z4432,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u57 Z1239 57),(R Z5376 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2078,(R Z6256 u28 28),Z2078,Z2078⟩,⟨Z3353,Z6950,Z3353,Z3353⟩⟩,⟨⟨Z440,(R Z4784 u90 90),Z440,Z440⟩,⟨(R u126 Z1530 126),(R Z5534 u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2401,(R Z6436 u108 108),Z2401,Z2401⟩,⟨Z3579,(R Z7211 u108 108),Z3579,Z3579⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5092 u20 20) u84 84),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1743,Z5736,Z1743,Z1743⟩,⟨Z2660,(R Z6660 u108 108),Z2660,Z2660⟩,⟨Z3854,(R (R Z7488 u52 52) u80 80),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4211,(R Z7772 u108 108),(R u1 Z44 1)⟩,⟨Z1070,Z5256,Z1070,Z1070⟩,⟨Z1937,Z6102,Z1937,Z1937⟩,⟨(R u121 Z3059 121),(R Z6843 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4488,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1363 u28 28),(R Z5427 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2149 46),(R (R Z6310 u28 28) u80 80),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3412,Z7009,Z3412,Z3412⟩⟩,⟨⟨(R Z518 u43 43),Z4838,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1580,(R Z5609 u109 109),Z1580,Z1580⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6488 u52 52),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3642,(R Z7268 u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5117 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1763,(R Z5817 u109 109),Z1763,Z1763⟩,⟨Z2735,(R Z6698 u108 108),Z2735,Z2735⟩,⟨(R (R Z3903 u20 20) u84 84),(R Z7553 u108 108),(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4268 u90 90),(R (R Z7813 u52 52) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,Z5292,Z1121,Z1121⟩,⟨(R u7 Z1986 7),Z6152,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3199 126),(R Z6870 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4559 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1389,Z5457,Z1389,Z1389⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6348 u80 80),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3470,Z7086,Z3470,Z3470⟩⟩,⟨⟨Z553,Z4883,Z553,Z553⟩,⟨Z1633,Z5656,Z1633,Z1633⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6580,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3696,Z7337,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5141 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,Z5960,Z1819,Z1819⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6731,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,⟨Z4006,Z7605,Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4145 u20 20) u84 84),(R (R Z7683 u52 52) u108 108),(R u1 Z16 1)⟩,⟨(R Z915 u90 90),(R (R Z5185 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1863,Z6006,Z1863,Z1863⟩,⟨(R u121 Z2949 121),(R Z6762 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4380,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5356 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2041,Z6212,Z2041,Z2041⟩,⟨Z3320,(R Z6899 u52 52),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4761 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5513 u109 109),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u46 Z2299 46),(R Z6412 u28 28),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3546,(R (R Z7168 u52 52) u108 108),Z3546,Z3546⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R Z5076 u20 20) u84 84) u90 90),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1704 65),Z5711,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2643,Z6632,Z2643,Z2643⟩,⟨Z3805,(R (R Z7457 u80 80) u108 108),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4182 u20 20) u84 84),(R Z7754 u28 28),(R u65 Z32 65)⟩,⟨Z1023,(R Z5227 u109 109),Z1023,Z1023⟩,⟨(R Z1920 u117 117),Z6048,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6806,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z290 78),Z4443,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u121 Z1276 121),(R (R Z5390 u90 90) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2082 u120 120),Z6272,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3372,(R Z6961 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z470,Z4802,Z470,Z470⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5561 u109 109),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R Z2423 u43 43),Z6448,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3594,(R Z7248 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1750,(R Z5761 u109 109),Z1750,Z1750⟩,⟨Z2664,Z6670,Z2664,Z2664⟩,⟨Z3861,(R Z7508 u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4223 u109 109),(R Z7785 u52 52),(R u65 Z64 65)⟩,⟨(R Z1075 u117 117),(R Z5264 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1957,Z6116,Z1957,Z1957⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6852 u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4508,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1370,(R Z5435 u109 109),Z1370,Z1370⟩,⟨Z2171,(R Z6320 u80 80),Z2171,Z2171⟩,⟨Z3422,(R Z7023 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u107 Z526 107),(R Z4845 u117 117),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1585,(R Z5625 u109 109),Z1585,Z1585⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z6542 u28 28),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3649,Z7275,Z3649,Z3649⟩⟩,⟨⟨(R Z779 u14 14),(R (R (R Z5123 u20 20) u84 84) u117 117),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1787 u43 43),(R (R Z5824 u109 109) u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6708,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R (R Z3978 u20 20) u84 84),(R Z7568 u28 28),(R (R Z3978 u20 20) u84 84),(R (R Z3978 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4286 u90 90),(R Z7829 u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1126 u88 88),(R Z5315 u90 90),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u7 Z1993 7),(R Z6164 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3204 126),(R (R Z6879 u52 52) u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4624 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1393,Z5467,Z1393,Z1393⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6362 u28 28),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3489,(R Z7116 u52 52),Z3489,Z3489⟩⟩,⟨⟨Z561,(R (R (R Z5057 u20 20) u84 84) u90 90),Z561,Z561⟩,⟨(R Z1655 u80 80),Z5666,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2590,Z6592,Z2590,Z2590⟩,⟨Z3727,(R Z7381 u52 52),Z3727,Z3727⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5149 u20 20) u84 84) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,Z5968,Z1825,Z1825⟩,⟨(R u63 Z2842 63),Z6735,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z4026,Z7615,Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4150 u20 20) u84 84),(R Z7736 u28 28),(R u65 Z20 65)⟩,⟨(R Z938 u20 20),(R (R Z5204 u90 90) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1868 u108 108),(R Z6014 u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u121 Z2953 121),(R (R Z6783 u28 28) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4393,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1177 u88 88),(R Z5363 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2052,Z6224,Z2052,Z2052⟩,⟨Z3326,Z6920,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4766 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1485,Z5519,Z1485,Z1485⟩,⟨Z2310,Z6420,Z2310,Z2310⟩,⟨Z3563,Z7181,Z3563,Z3563⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1724,(R Z5725 u109 109),Z1724,Z1724⟩,⟨Z2647,(R Z6640 u108 108),Z2647,Z2647⟩,⟨Z3827,(R (R Z7466 u52 52) u80 80),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4195,(R Z7760 u28 28),(R u1 Z36 1)⟩,⟨Z1041,(R Z5243 u117 117),Z1041,Z1041⟩,⟨Z1924,Z6074,Z1924,Z1924⟩,⟨(R u57 Z3020 57),Z6813,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z296,(R Z4453 u117 117),Z296,Z296⟩,⟨(R Z1282 u90 90),(R (R Z5399 u90 90) u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2117 121),(R Z6286 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3378,(R Z6978 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z481,(R Z4809 u117 117),Z481,Z481⟩,⟨Z1555,(R Z5590 u109 109),Z1555,Z1555⟩,⟨Z2454,Z6464,Z2454,Z2454⟩,⟨Z3613,(R (R Z7255 u28 28) u52 52),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5105 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1755,(R Z5766 u109 109),Z1755,Z1755⟩,⟨Z2700,Z6680,Z2700,Z2700⟩,⟨Z3868,(R (R Z7529 u28 28) u52 52),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4239 u117 117),(R Z7793 u108 108),(R u65 Z68 65)⟩,⟨Z1082,Z5271,Z1082,Z1082⟩,⟨(R Z1971 u110 110),(R Z6130 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3115,Z6857,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z322 71),(R Z4524 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1375,Z5441,Z1375,Z1375⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z6330 u80 80),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3428,(R Z7038 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R u107 Z535 107),(R Z4860 u109 109),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1601 u127 127),Z5632,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 Z2535 121),(R Z6552 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3663,(R Z7285 u52 52),Z3663,Z3663⟩⟩,⟨⟨Z783,(R (R (R Z5130 u20 20) u84 84) u109 109),Z783,Z783⟩,⟨(R Z1791 u43 43),Z5838,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6714,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3983,(R Z7591 u28 28),Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4324,(R (R Z7838 u52 52) u108 108),(R Z164 u20 20)⟩,⟨(R u24 (R u7 Z1132 7) 24),(R Z5327 u90 90),(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨(R u71 Z2007 71),(R Z6174 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 Z3231 63),(R Z6886 u80 80),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4650,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1439,(R Z5481 u109 109),Z1439,Z1439⟩,⟨Z2255,Z6374,Z2255,Z2255⟩,⟨Z3503,(R Z7141 u108 108),Z3503,Z3503⟩⟩,⟨⟨Z580,(R (R Z5061 u20 20) u84 84),Z580,Z580⟩,⟨Z1659,(R Z5681 u109 109),Z1659,Z1659⟩,⟨Z2602,Z6602,Z2602,Z2602⟩,⟨Z3741,(R (R Z7407 u80 80) u108 108),Z3741,Z3741⟩⟩,⟨⟨Z859,(R (R Z5155 u20 20) u84 84),Z859,Z859⟩,⟨Z1833,Z5976,Z1833,Z1833⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6743,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z4042,(R Z7627 u108 108),Z4042,Z4042⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38711 ok38711)
