import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s25490 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8456142888) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 15301640264) (lf 1417261) (lf 1417261)) (node (lf 116562394103954) (lf 7453160227091591118868) (lf 116562394103954) (lf 116562394103954)) (lf 17249018049)) (node (node (lf 112710479093893) (lf 918828887755554860) (lf 112710479093893) (lf 112710479093893)) (node (lf 1387172460461703204) (lf 125359358771296) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510321749) (lf 882806692101259286) (lf 6510321749) (lf 6510321749)) (lf 3391803)) (node (node (lf 5838725143) (lf 14227767348) (lf 5838725143) (lf 5838725143)) (node (lf 5033746499) (lf 1130511268676403222) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 8560181054193896308774) (lf 1892455) (lf 1892455)) (lf 3539321)) (node (node (lf 6510092321) (lf 868406) (lf 6510092321) (lf 6510092321)) (node (lf 113263389532298) (lf 1130507971886301232) (lf 113263389532298) (lf 113263389532298)) (lf 974899) (lf 1105992))) (node (node (node (lf 1597575) (lf 1026932871938015272) (lf 1597575) (lf 1597575)) (node (lf 792728653582860428) (lf 1008918473160179788) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1098997070629994644) (lf 738671705165398036) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3383707)) (node (node (lf 1433745) (lf 94566456410156) (lf 1433745) (lf 1433745)) (node (lf 16644571321) (lf 1032298) (lf 16644571321) (lf 16644571321)) (node (lf 123160269275294) (lf 8191327228716233981974) (lf 123160269275294) (lf 123160269275294)) (lf 3342663)) (node (node (lf 1261056276323024916) (lf 868404) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 97926681079912863791333380) (lf 1130512368456482842) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394278) (lf 7969930285327948841008) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539327)) (node (node (lf 1351717) (lf 954865382698156090) (lf 1351717) (lf 1351717)) (node (lf 130306155323533) (lf 1130512370872401982) (lf 130306155323533) (lf 130306155323533)) (lf 9224480056518695862450) (lf 16644137080))) (node (node (node (lf 4630814725) (lf 16643981352) (lf 4630814725) (lf 4630814725)) (node (lf 11879702699) (lf 13691240524) (lf 11879702699) (lf 11879702699)) (node (lf 5973401673) (lf 936849887495585812) (lf 5973401673) (lf 5973401673)) (lf 3195163)) (node (node (lf 270353) (lf 112155286749236) (lf 270353) (lf 270353)) (node (lf 35738356211743) (lf 1130500272888872972) (lf 35738356211743) (lf 35738356211743)) (node (lf 1153045214564909264) (lf 130854232637472) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3359067)) (node (node (lf 15944730714125) (lf 123151745351734) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027736550504854519879) (lf 138003608223776) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 61030211084331) (lf 972888582535184458) (lf 61030211084331) (lf 61030211084331)) (lf 123154362794024)) (node (node (lf 1368103) (lf 918839882871832640) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 1130517869235929162) (lf 7449731143) (lf 7449731143)) (lf 7986667575) (lf 1026906483658768412))) (node (node (node (lf 106507) (lf 11543167020) (lf 106507) (lf 106507)) (node (lf 106114751783085) (lf 14228111444) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376104019) (lf 101165136347158) (lf 6376104019) (lf 6376104019)) (lf 3440941)) (node (node (lf 1220629) (lf 5771952180) (lf 1220629) (lf 1220629)) (node (lf 105015844126878) (lf 1103489670777962516) (lf 105015844126878) (lf 105015844126878)) (node (lf 55531981545509) (lf 882806693040783396) (lf 55531981545509) (lf 55531981545509)) (lf 3457387)) (node (node (lf 4228112411) (lf 123151745466422) (lf 4228112411) (lf 4228112411)) (node (lf 5973286981) (lf 1130512369261789222) (lf 5973286981) (lf 5973286981)) (node (lf 15906480301) (lf 8191327255104513048646) (lf 15906480301) (lf 15906480301)) (lf 9060286518)) (node (node (lf 7046766631) (lf 954875276826345544) (lf 7046766631) (lf 7046766631)) (node (lf 12396576851988690042896) (lf 7969669056758351577100) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 9445854497302812360888) (lf 10470015004)))) (node (node (node (node (lf 286739) (lf 8456159272) (lf 286739) (lf 286739)) (node (lf 59926672416805) (lf 136347495776328) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933972254741) (lf 8559964871516177481748) (lf 48933972254741) (lf 48933972254741)) (lf 3195139)) (node (node (lf 7527046280383705464964) (lf 112161729380396) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34638307680295) (lf 136354475212896) (lf 34638307680295) (lf 34638307680295)) (node (lf 6241820701) (lf 999900282413105174) (lf 6241820701) (lf 6241820701)) (lf 3277119)) (node (node (lf 86871553228934) (lf 704564) (lf 86871553228934) (lf 86871553228934)) (node (lf 13624713411) (lf 1130522263792844822) (lf 13624713411) (lf 13624713411)) (node (lf 65428391780391) (lf 909828291207708714) (lf 65428391780391) (lf 65428391780391)) (lf 3391869)) (node (node (lf 2885984291) (lf 1032246) (lf 2885984291) (lf 2885984291)) (node (lf 59928820162635) (lf 1130517867491098672) (lf 59928820162635) (lf 59928820162635)) (lf 13651122103079349665842) (lf 123151745466379))) (node (node (node (lf 1335443) (lf 704552) (lf 1335443) (lf 1335443)) (node (lf 1062946280693858444) (lf 1008918473831350348) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 103367511432038939215151126) (lf 855765297221861396) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195149)) (node (node (lf 1695883) (lf 1008900882987483180) (lf 1695883) (lf 1695883)) (node (lf 34638576050203) (lf 137999716098084) (lf 34638576050203) (lf 34638576050203)) (node (lf 14966964382) (lf 828752501724708890) (lf 14966964382) (lf 14966964382)) (lf 3178833)) (node (node (lf 3959676955) (lf 1032244) (lf 3959676955) (lf 3959676955)) (node (lf 125908377247941) (lf 1130534358689366042) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273498697) (lf 972881985465417790) (lf 57731273498697) (lf 57731273498697)) (lf 85771235541020)) (node (node (lf 29139809902597) (lf 123157785346106) (lf 29139809902597) (lf 29139809902597)) (node (lf 1062963875027697804) (lf 1130525565012131902) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 958517) (lf 918820090991149084))) (node (node (node (lf 11074183301) (lf 918828887084269612) (lf 11074183301) (lf 11074183301)) (node (lf 11745452199) (lf 14227783764) (lf 11745452199) (lf 11745452199)) (node (lf 66526426865737) (lf 7674737328758622568468) (lf 66526426865737) (lf 66526426865737)) (lf 3211553)) (node (node (lf 5436088337) (lf 7113982004) (lf 5436088337) (lf 5436088337)) (node (lf 69823216705583) (lf 1130514566540247052) (lf 69823216705583) (lf 69823216705583)) (node (lf 140752589619408) (lf 999906875724562464) (lf 140752589619408) (lf 140752589619408)) (lf 3318163)) (node (node (lf 10478164982626875818004) (lf 954875276826345526) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 126457193447558) (lf 1130500274499485732) (lf 126457193447558) (lf 126457193447558)) (node (lf 13355938164705535475786) (lf 1044949475108126800) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 1105960)) (node (node (lf 10847144907794660253730) (lf 918839885556187200) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 14966989007) (lf 1130525566220091472) (lf 14966989007) (lf 14966989007)) (lf 13872496543863466164312) (lf 918820090991411228))) (node (node (node (lf 1155211) (lf 8264979109117012951084) (lf 1155211) (lf 1155211)) (node (lf 97318457409680) (lf 1117015860944044118) (lf 97318457409680) (lf 97318457409680)) (node (lf 6376022091) (lf 972859988789952534) (lf 6376022091) (lf 6376022091)) (lf 3309873)) (node (node (lf 5704491029) (lf 136347495497780) (lf 5704491029) (lf 5704491029)) (node (lf 175926223028256) (lf 1130517865612050452) (lf 175926223028256) (lf 175926223028256)) (node (lf 107598678076771388835266596) (lf 1044936279626416164) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359091)) (node (node (lf 6375858207) (lf 136347495612470) (lf 6375858207) (lf 6375858207)) (node (lf 7047094345) (lf 1130525563401519142) (lf 7047094345) (lf 7047094345)) (node (lf 61030076833871) (lf 8191327260602071187536) (lf 61030076833871) (lf 61030076833871)) (lf 102263910219834)) (node (node (lf 1400875) (lf 112158642372680) (lf 1400875) (lf 1400875)) (node (lf 123709085556881) (lf 891813890684928012) (lf 123709085556881) (lf 123709085556881)) (lf 208914994790492) (lf 918828887084204072)))) (node (node (node (node (lf 1106053) (lf 102263037575208) (lf 1106053) (lf 1106053)) (node (lf 97318390292645) (lf 136347898544200) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726246480931749908) (lf 6493947549655459119124) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3260675)) (node (node (lf 385041) (lf 954857686116761644) (lf 385041) (lf 385041)) (node (lf 65425170161687) (lf 1117018059967381604) (lf 65425170161687) (lf 65425170161687)) (node (lf 8523620447) (lf 7969876227838769135638) (lf 8523620447) (lf 8523620447)) (lf 3408193)) (node (node (lf 2214780949) (lf 123152416636980) (lf 2214780949) (lf 2214780949)) (node (lf 14161633475) (lf 137999044313114) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643271) (lf 891813893100847152) (lf 128108608643271) (lf 128108608643271)) (lf 3506557)) (node (node (lf 6644129827) (lf 864793391492759610) (lf 6644129827) (lf 6644129827)) (node (lf 100344827939107644646129676) (lf 138001461477438) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2023651) (lf 9060728918))) (node (node (node (lf 106501) (lf 15033172008) (lf 106501) (lf 106501)) (node (lf 4228259887) (lf 1026932872340865100) (lf 4228259887) (lf 4228259887)) (node (lf 53332287348821) (lf 972858889278324756) (lf 53332287348821) (lf 53332287348821)) (lf 3162383)) (node (node (lf 1433759) (lf 126455380754476) (lf 1433759) (lf 1433759)) (node (lf 105015911211163) (lf 138002266234954) (lf 105015911211163) (lf 105015911211163)) (node (lf 12986944728738600517712) (lf 1044926379994693664) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391829)) (node (node (lf 102814874558611) (lf 12482723894) (lf 102814874558611) (lf 102814874558611)) (node (lf 954875284410613892) (lf 138000520839200) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66527500738601) (lf 999906881764573252) (lf 66527500738601) (lf 66527500738601)) (lf 94560953106443)) (node (node (lf 125905692565667) (lf 126456320278586) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465227) (lf 1103500669115629636) (lf 5436465227) (lf 5436465227)) (lf 2023543) (lf 10469310492))) (node (node (node (lf 1368199) (lf 11543150636) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 9150593983432754987092) (lf 16040452263) (lf 16040452263)) (node (lf 6510288969) (lf 8191264177221939052564) (lf 6510288969) (lf 6510288969)) (lf 3211559)) (node (node (lf 1204243) (lf 102261695397940) (lf 1204243) (lf 1204243)) (node (lf 96114251527134608588390430) (lf 1130485979774369812) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 7181492323) (lf 1044943972181000224) (lf 7181492323) (lf 7181492323)) (lf 3514795)) (node (node (lf 10537353356) (lf 112157300195382) (lf 10537353356) (lf 10537353356)) (node (lf 57729259987013) (lf 1130525563267301412) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742821) (lf 1071984267011932264) (lf 7315742821) (lf 7315742821)) (lf 9329164328)) (node (node (lf 1035923583015338118) (lf 105561572687936) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 1130531064717836382) (lf 16040714443) (lf 16040714443)) (lf 141303956300009) (lf 1116978477548503068))) (node (node (node (lf 1155085) (lf 864785693569187884) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 126450951569494) (lf 1466419) (lf 1466419)) (node (lf 1558297154291384394) (lf 7969732112650693017622) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3473717)) (node (node (lf 117108525670533) (lf 1026932871938015284) (lf 117108525670533) (lf 117108525670533)) (node (lf 141300197695665) (lf 137998775877654) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307766132901) (lf 828759099599880230) (lf 130307766132901) (lf 130307766132901)) (lf 3539315)) (node (node (lf 12819095703) (lf 15033172022) (lf 12819095703) (lf 12819095703)) (node (lf 5167996995) (lf 1130507971483648042) (lf 5167996995) (lf 5167996995)) (lf 13503584176538181550126) (lf 102263642112058)) (node (node (lf 90068884532267570048622602) (lf 14227767368) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 123159329734800) (lf 7969930265536739541004) (lf 123159329734800) (lf 123159329734800)) (lf 2105581) (lf 94565113888808)))) (node (node (node (node (lf 1597573) (lf 7114129448) (lf 1597573) (lf 1597573)) (node (lf 130303739125925) (lf 954875278302806092) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311307415701) (lf 7969687075554907602964) (lf 119311307415701) (lf 119311307415701)) (lf 3416479)) (node (node (lf 9961593105864873607178) (lf 1026915279752052780) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 1573049) (lf 15435907174) (lf 1573049) (lf 1573049)) (node (lf 8523604055) (lf 7969885235038023893014) (lf 8523604055) (lf 8523604055)) (lf 3178821)) (node (node (lf 729111) (lf 125351439925300) (lf 729111) (lf 729111)) (node (lf 46734412161093) (lf 1130500273828397082) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805324288199) (lf 7969876242132420296752) (lf 135805324288199) (lf 135805324288199)) (lf 3408255)) (node (node (lf 15235063971) (lf 8486421110491804434490) (lf 15235063971) (lf 15235063971)) (node (lf 114912724082829) (lf 138003608961118) (lf 114912724082829) (lf 114912724082829)) (lf 2056403) (lf 126452897923174))) (node (node (node (lf 1409392645) (lf 15435874344) (lf 1409392645) (lf 1409392645)) (node (lf 7449468971) (lf 13691076684) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348809) (lf 7674593213570546450452) (lf 53332287348809) (lf 53332287348809)) (lf 3293455)) (node (node (lf 1187857) (lf 136350985551916) (lf 1187857) (lf 1187857)) (node (lf 1126002723126591642) (lf 137998104789004) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123710025179345) (lf 108863999754272) (lf 123710025179345) (lf 123710025179345)) (lf 3539285)) (node (node (lf 837756402512576650) (lf 12885426230) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 56630151028807) (lf 138001997414432) (lf 56630151028807) (lf 56630151028807)) (node (lf 136355080093924) (lf 936857586492899398) (lf 136355080093924) (lf 136355080093924)) (lf 9060286504)) (node (node (lf 1026915284114751620) (lf 12483280954) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302214727) (lf 1103496271203270726) (lf 5302214727) (lf 5302214727)) (lf 8523800679) (lf 94568469331996))) (node (node (node (lf 335889) (lf 918828887084285996) (lf 335889) (lf 335889)) (node (lf 91880723694654925561987088) (lf 14227947604) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136354476007636) (lf 8191327227616722354196) (lf 136354476007636) (lf 136354476007636)) (lf 3195179)) (node (node (lf 10403094675) (lf 105560230330420) (lf 10403094675) (lf 10403094675)) (node (lf 105565935583406) (lf 1130496974890811412) (lf 105565935583406) (lf 105565935583406)) (node (lf 15369789635) (lf 6494001601647080685604) (lf 15369789635) (lf 15369789635)) (lf 3506533)) (node (node (lf 2214846491) (lf 1008922871206674486) (lf 2214846491) (lf 2214846491)) (node (lf 7047028807) (lf 138001058676774) (lf 7047028807) (lf 7047028807)) (node (lf 7315693613) (lf 8191327254005001420868) (lf 7315693613) (lf 7315693613)) (lf 9060286516)) (node (node (lf 2751782949) (lf 12885770304) (lf 2751782949) (lf 2751782949)) (node (lf 8781650092566125297862) (lf 666609712812425228) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 141303956185305) (lf 123155772080156))) (node (node (node (lf 81000834017446539126980612) (lf 94565114118188) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824099) (lf 8456585302) (lf 12550824099) (lf 12550824099)) (node (lf 794717) (lf 7969741119849947774998) (lf 794717) (lf 794717)) (lf 3408183)) (node (node (lf 116558702747780) (lf 112158642372660) (lf 116558702747780) (lf 116558702747780)) (node (lf 140750441873584) (lf 1130500273559961622) (lf 140750441873584) (lf 140750441873584)) (node (lf 9003074085041039229092) (lf 1044936279760633894) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3424633)) (node (node (lf 4362346525) (lf 15301640246) (lf 4362346525) (lf 4362346525)) (node (lf 7181262915) (lf 1130517867088445482) (lf 7181262915) (lf 7181262915)) (lf 131407076245678) (lf 9060401224)) (node (node (lf 783720904639398026) (lf 136347495612488) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 712787) (lf 6272568606372032331796) (lf 712787) (lf 712787)) (lf 1720444884563640414) (lf 105557411659816))))) (node (node (node (node (node (lf 286725) (lf 102258474139688) (lf 286725) (lf 286725)) (node (lf 26941055131685) (lf 15435874376) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132995625029) (lf 7674521155976508391444) (lf 51132995625029) (lf 51132995625029)) (lf 17248821441)) (node (node (lf 112711552966797) (lf 8265060173910305767468) (lf 112711552966797) (lf 112711552966797)) (node (lf 1387172460461703188) (lf 126458870415456) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510321741) (lf 891813891356016662) (lf 6510321741) (lf 6510321741)) (lf 3440955)) (node (node (lf 5838921751) (lf 1117009263874179124) (lf 5838921751) (lf 5838921751)) (node (lf 5570617411) (lf 1130512368188047382) (lf 5570617411) (lf 5570617411)) (node (lf 61029808365639) (lf 7969930279830390702118) (lf 61029808365639) (lf 61029808365639)) (lf 3187075)) (node (node (lf 87046201075363972919820304) (lf 136347495776310) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 112163810721930) (lf 1130511270421233712) (lf 112163810721930) (lf 112163810721930)) (lf 811091) (lf 1138760))) (node (node (node (lf 1204363) (lf 13690830888) (lf 1204363) (lf 1204363)) (node (lf 1062946280693907620) (lf 1026932871938097228) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232775720983) (lf 747678904554356756) (lf 52232775720983) (lf 52232775720983)) (lf 3178761)) (node (node (lf 1695889) (lf 8412724198492798189612) (lf 1695889) (lf 1695889)) (node (lf 16644571321) (lf 136347898544234) (lf 16644571321) (lf 16644571321)) (node (lf 15034212510) (lf 8560262110191096102934) (lf 15034212510) (lf 15034212510)) (lf 3195211)) (node (node (lf 1269787) (lf 136347495776308) (lf 1269787) (lf 1269787)) (node (lf 117111747289283) (lf 1130514567479771162) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076843046387410583718) (lf 8191327243009885143088) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 9060286475)) (node (node (lf 29139809902627) (lf 116560715481146) (lf 29139809902627) (lf 29139809902627)) (node (lf 130305886822541) (lf 1130514569895690302) (lf 130305886822541) (lf 130305886822541)) (lf 991349) (lf 1106046))) (node (node (node (lf 10000375941) (lf 1032232) (lf 10000375941) (lf 10000375941)) (node (lf 11879702695) (lf 1117004866230616140) (lf 11879702695) (lf 11879702695)) (node (lf 8120901719) (lf 7674728321559367811092) (lf 8120901719) (lf 8120901719)) (lf 3277083)) (node (node (lf 401425) (lf 116553870131252) (lf 401425) (lf 401425)) (node (lf 69823350956087) (lf 1130507969470382092) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709958062288) (lf 891820483057057824) (lf 123709958062288) (lf 123709958062288)) (lf 3391835)) (node (node (lf 51129237069845) (lf 7114129462) (lf 51129237069845) (lf 51129237069845)) (node (lf 12027736550504854511682) (lf 138004682096672) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 61030076801099) (lf 1044946176573243466) (lf 61030076801099) (lf 61030076801099)) (lf 126450682626059)) (node (node (lf 56628540153895) (lf 8486421113790339317824) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449862223) (lf 1130525565817438282) (lf 7449862223) (lf 7449862223)) (lf 16712130791) (lf 10469425180))) (node (node (node (lf 221195) (lf 1116987273641377836) (lf 221195) (lf 221195)) (node (lf 106114751766673) (lf 1117009264277127252) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376104011) (lf 882787994900365334) (lf 6376104011) (lf 6376104011)) (lf 3457325)) (node (node (lf 3556941843) (lf 123151745351732) (lf 3556941843) (lf 3556941843)) (node (lf 1581121) (lf 1103490770289606676) (lf 1581121) (lf 1581121)) (node (lf 57731139018789) (lf 909828290805055524) (lf 57731139018789) (lf 57731139018789)) (lf 3285391)) (node (node (lf 6375596059) (lf 125351037157430) (lf 6375596059) (lf 6375596059)) (node (lf 7047028805) (lf 1130514568285077542) (lf 7047028805) (lf 7047028805)) (node (lf 130307430383788) (lf 8560262136579375169606) (lf 130307430383788) (lf 130307430383788)) (lf 9328721974)) (node (node (lf 3288670245) (lf 112155958018120) (lf 3288670245) (lf 3288670245)) (node (lf 12396644407632502292496) (lf 7010456379322219577356) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 9445854497302812229816) (lf 94561490010152)))) (node (node (node (node (lf 548883) (lf 1035930175722176552) (lf 548883) (lf 548883)) (node (lf 11068532859376786292772) (lf 8456585288) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51132995510293) (lf 6051225691885624573972) (lf 51132995510293) (lf 51132995510293)) (lf 3219847)) (node (node (lf 7527046286980976582794) (lf 9150503889449974857772) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 34638307680279) (lf 15033417824) (lf 34638307680279) (lf 34638307680279)) (node (lf 6241755165) (lf 1044936278686892054) (lf 6241755165) (lf 6241755165)) (lf 3309887)) (node (node (lf 86871553228934) (lf 136347495612468) (lf 86871553228934) (lf 86871553228934)) (node (lf 14161584323) (lf 1130525562327777302) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 972878685991010346) (lf 61029808136231) (lf 61029808136231)) (lf 3416479)) (node (node (lf 6644080675) (lf 864793387868880954) (lf 6644080675) (lf 6644080675)) (node (lf 44535388921869) (lf 1130525564072607792) (lf 44535388921869) (lf 44535388921869)) (lf 2056437) (lf 126450683002891))) (node (node (node (lf 1597587) (lf 8456421416) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 123158993305676) (lf 1433647) (lf 1433647)) (node (lf 103367511405016791359471638) (lf 882786895388737556) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3244301)) (node (node (lf 1302663) (lf 1026915280154820652) (lf 1302663) (lf 1302663)) (node (lf 1414164371814629418) (lf 137999850315814) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1843297) (lf 101166075904032) (lf 1843297) (lf 1843297)) (lf 3211601)) (node (node (lf 3959644179) (lf 136347898544180) (lf 3959644179) (lf 3959644179)) (node (lf 117111747289221) (lf 137999715434528) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500755017) (lf 1044939579503476798) (lf 66527500755017) (lf 66527500755017)) (lf 837755301926486044)) (node (node (lf 55528894308389) (lf 1008908579568877626) (lf 55528894308389) (lf 55528894308389)) (node (lf 1062962225558880396) (lf 1130534361105285182) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2040053) (lf 954848888546983964))) (node (node (node (lf 13221666949) (lf 1008900880973856812) (lf 13221666949) (lf 13221666949)) (node (lf 12819226795) (lf 1117009263874195540) (lf 12819226795) (lf 12819226795)) (node (lf 5973385289) (lf 7969885233938512265236) (lf 5973385289) (lf 5973385289)) (lf 3277089)) (node (node (lf 11879456909) (lf 442420) (lf 11879456909) (lf 11879456909)) (node (lf 69823216705567) (lf 1130517865075179532) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859683) (lf 936857579513495584) (lf 1859683) (lf 1859683)) (lf 3408225)) (node (node (lf 10478164980977407000588) (lf 1008918473160097846) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 126457663250566) (lf 1130507971080994852) (lf 126457663250566) (lf 126457663250566)) (node (lf 13355938164705535475754) (lf 999917876880851032) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 327691)) (node (node (lf 10847144912193109426215) (lf 116561118134336) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 16040730831) (lf 1130531063778312272) (lf 16040730831) (lf 16040730831)) (lf 1693419988264583272) (lf 85767678918684))) (node (node (node (lf 1269899) (lf 837764095804915756) (lf 1269899) (lf 1269899)) (node (lf 864788446912544912) (lf 125351439925334) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6376022043) (lf 999881586956828694) (lf 6376022043) (lf 6376022043)) (lf 3375413)) (node (node (lf 5704687637) (lf 8456306740) (lf 5704687637) (lf 5704687637)) (node (lf 175926222913568) (lf 1130525562193559572) (lf 175926222913568) (lf 175926222913568)) (node (lf 107598678076773038304034852) (lf 1071957877390688292) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3391859)) (node (node (lf 10671579287) (lf 8456421430) (lf 10671579287) (lf 10671579287)) (node (lf 7047159881) (lf 1130534359494672422) (lf 7047159881) (lf 7047159881)) (node (lf 69826438324303) (lf 8560262142076933308496) (lf 69826438324303) (lf 69826438324303)) (lf 1035930177937129530)) (node (node (lf 58827831877675) (lf 116554004594760) (lf 58827831877675) (lf 58827831877675)) (node (lf 123159329751244) (lf 909828289194442764) (lf 123159329751244) (lf 123159329751244)) (lf 2105595) (lf 1008900880973791272)))) (node (node (node (node (lf 1138821) (lf 12885426216) (lf 1138821) (lf 1138821)) (node (lf 97318390292621) (lf 954875276960628812) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726248130400518164) (lf 7010456383720266088468) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3293443)) (node (node (lf 385055) (lf 116559775957036) (lf 385055) (lf 385055)) (node (lf 11437512784544503578662) (lf 125352782151780) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701911) (lf 8191237156723686408214) (lf 69825498701911) (lf 69825498701911)) (lf 3440961)) (node (node (lf 188437) (lf 15033172020) (lf 188437) (lf 188437)) (node (lf 15235375299) (lf 1130493676758532122) (lf 15235375299) (lf 15235375299)) (node (lf 135805726957799) (lf 909828291610361904) (lf 135805726957799) (lf 135805726957799)) (lf 3539325)) (node (node (lf 11208532131) (lf 102261695512634) (lf 11208532131) (lf 11208532131)) (node (lf 100344827939109294114897932) (lf 138001998348358) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2023635) (lf 15033491552))) (node (node (node (lf 172037) (lf 15301640232) (lf 172037) (lf 172037)) (node (lf 7449485359) (lf 125358016593996) (lf 7449485359) (lf 7449485359)) (node (lf 48934106603593) (lf 1044916484389994516) (lf 48934106603593) (lf 48934106603593)) (lf 3211535)) (node (node (lf 1695903) (lf 11543593004) (lf 1695903) (lf 1695903)) (node (lf 1126004372998078634) (lf 138003608412254) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12986944728738600517664) (lf 1044931877552914464) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3424597)) (node (node (lf 711654513434574986) (lf 102263037575222) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1026932878448541828) (lf 16845832224) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731139051561) (lf 1044942878038360132) (lf 57731139051561) (lf 57731139051561)) (lf 9328558120)) (node (node (lf 125905692565637) (lf 1035930177333149754) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465223) (lf 1130525565414785092) (lf 5436465223) (lf 5436465223)) (lf 8523817079) (lf 774704901304713244))) (node (node (node (lf 1630343) (lf 1116987273641361452) (lf 1630343) (lf 1630343)) (node (lf 16040583343) (lf 1008922873220038740) (lf 16040583343) (lf 16040583343)) (node (lf 8120967257) (lf 8560199058696801173524) (lf 8120967257) (lf 8120967257)) (lf 3227943)) (node (node (lf 1812111379) (lf 12482723892) (lf 1812111379) (lf 1812111379)) (node (lf 96114251522628260181950494) (lf 1130488178797658132) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7181459523) (lf 972891874627551264) (lf 7181459523) (lf 7181459523)) (lf 3391845)) (node (node (lf 86321998758028) (lf 13690830902) (lf 86321998758028) (lf 86321998758028)) (node (lf 4899528773) (lf 1130534359360454692) (lf 4899528773) (lf 4899528773)) (node (lf 7315742797) (lf 7674737355146901635140) (lf 7315742797) (lf 7315742797)) (lf 94567060275244)) (node (node (lf 126455515504774) (lf 123158187999296) (lf 126455515504774) (lf 126455515504774)) (node (lf 14966972615) (lf 1130534363252768862) (lf 14966972615) (lf 14966972615)) (lf 141303956299993) (lf 8412634117704157593628))) (node (node (node (lf 42334217805837) (lf 918828887084433452) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691421747) (lf 126452293746774) (lf 3691421747) (lf 3691421747)) (node (lf 1558297154291384346) (lf 8191093041535610290198) (lf 1558297154291384346) (lf 1558297154291384346)) (lf 3506485)) (node (node (lf 85771907383428) (lf 112157300195380) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115624272048) (lf 1130493676490096662) (lf 106115624272048) (lf 106115624272048)) (node (lf 128108474179749) (lf 882806693175001126) (lf 128108474179749) (lf 128108474179749)) (lf 3252619)) (node (node (lf 14966579351) (lf 1117015860944044086) (lf 14966579351) (lf 14966579351)) (node (lf 58829040083011) (lf 1130511270018580522) (lf 58829040083011) (lf 58829040083011)) (lf 16040902862) (lf 102263910547514)) (node (node (lf 90068884532267569981440010) (lf 116556688949320) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 8191327223218675843084) (lf 1728595) (lf 1728595)) (lf 140754267570412) (lf 11543085096)))) (node (node (node (node (lf 1138823) (lf 589864) (lf 1138823) (lf 1138823)) (node (lf 97318390243469) (lf 116561923440716) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098997070630109380) (lf 8191048004439824875540) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3449251)) (node (node (lf 1187979) (lf 94565114232876) (lf 1187979) (lf 1187979)) (node (lf 16644571321) (lf 1117019159479009382) (lf 16644571321) (lf 16644571321)) (node (lf 8523604047) (lf 8191246163922941165590) (lf 8523604047) (lf 8523604047)) (lf 3162439)) (node (node (lf 270357) (lf 15301640244) (lf 270357) (lf 270357)) (node (lf 55530505183301) (lf 138001058578458) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805324288167) (lf 7674737344151785357360) (lf 135805324288167) (lf 135805324288167)) (lf 3441023)) (node (node (lf 11476983971) (lf 918836585679126586) (lf 11476983971) (lf 11476983971)) (node (lf 112713566560397) (lf 134705745166440) (lf 112713566560397) (lf 112713566560397)) (lf 1859795) (lf 126452293746699))) (node (node (node (lf 2483134469) (lf 126452293746728) (lf 2483134469) (lf 2483134469)) (node (lf 4228243495) (lf 1117004865827848268) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769431) (lf 7674638249566820237332) (lf 66526963769431) (lf 66526963769431)) (lf 3326223)) (node (node (lf 139277) (lf 11543756844) (lf 139277) (lf 139277)) (node (lf 1564735) (lf 1130493675819008012) (lf 1564735) (lf 1564735)) (node (lf 141302345490649) (lf 118759604551712) (lf 141302345490649) (lf 141302345490649)) (lf 3359063)) (node (node (lf 1286173) (lf 112155286896694) (lf 1286173) (lf 1286173)) (node (lf 56630687899719) (lf 138002265882656) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638249700) (lf 972886383511928902) (lf 15638249700) (lf 15638249700)) (lf 112159246352424)) (node (node (lf 125355399856260) (lf 12885491776) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989323) (lf 1130517868967493702) (lf 6375989323) (lf 6375989323)) (lf 8523800663) (lf 918820090991247388))) (node (node (node (lf 598057) (lf 94563771793452) (lf 598057) (lf 598057)) (node (lf 11215841098488869093392) (lf 1117009263874359380) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15034163412) (lf 8560262109091584475156) (lf 15034163412) (lf 15034163412)) (lf 3244331)) (node (node (lf 10403111059) (lf 12885426228) (lf 10403111059) (lf 10403111059)) (node (lf 105565935583390) (lf 1130500273425743892) (lf 105565935583390) (lf 105565935583390)) (node (lf 15369789603) (lf 828753601907441700) (lf 15369789603) (lf 15369789603)) (lf 3359083)) (node (node (lf 2214846487) (lf 116555346772022) (lf 2214846487) (lf 2214846487)) (node (lf 57729796874309) (lf 1130507971215212582) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315497005) (lf 8560262135479863541828) (lf 7315497005) (lf 7315497005)) (lf 9328721972)) (node (node (lf 57727112241189) (lf 105561572851776) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712209) (lf 7010429357724455305228) (lf 1712209) (lf 1712209)) (lf 141303956185273) (lf 125354795368476))) (node (node (node (lf 81000834017453136398098442) (lf 11543314476) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12550824083) (lf 16643981398) (lf 12550824083) (lf 12550824083)) (node (lf 761941) (lf 8191102048734865047574) (lf 761941) (lf 761941)) (lf 3424567)) (node (node (lf 1237015) (lf 116554004594740) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 138001058545686) (lf 1597507) (lf 1597507)) (node (lf 9003056068993060733092) (lf 7969876236634862157862) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3449251)) (node (node (lf 6509830173) (lf 125352782102582) (lf 6509830173) (lf 6509830173)) (node (lf 99740291179273090748661770) (lf 1130525563669954602) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407076245678) (lf 123154362794056)) (node (node (lf 837765199746654346) (lf 8456421448) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5839151171) (lf 828744804740546580) (lf 5839151171) (lf 5839151171)) (lf 1720444884563640382) (lf 112155286732840))))) (node (node (node (node (node (lf 548869) (lf 7113981992) (lf 548869) (lf 548869)) (node (lf 26941055131661) (lf 126452293746760) (lf 26941055131661) (lf 26941055131661)) (node (lf 51133264076869) (lf 7969669061156398088212) (lf 51133264076869) (lf 51133264076869)) (lf 141303889002688)) (node (node (lf 6346382602072256233604) (lf 8412634126500250615852) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11363716796102272647188) (lf 15033253984) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510321693) (lf 909828289865531414) (lf 6510321693) (lf 6510321693)) (lf 3522875)) (node (node (lf 47832447049751) (lf 123151745466420) (lf 47832447049751) (lf 47832447049751)) (node (lf 6644392003) (lf 1130514567211335702) (lf 6644392003) (lf 6644392003)) (node (lf 61029808365607) (lf 8191327237512327004198) (lf 61029808365607) (lf 61029808365607)) (lf 3219847)) (node (node (lf 1335331) (lf 8456585270) (lf 1335331) (lf 1335331)) (node (lf 113263322349706) (lf 1130512369932877872) (lf 113263322349706) (lf 113263322349706)) (lf 811059) (lf 136348502523976))) (node (node (node (lf 1335435) (lf 1117004865827602472) (lf 1335435) (lf 1335435)) (node (lf 1062946280693907596) (lf 13690912844) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232641372183) (lf 792714901499150356) (lf 52232641372183) (lf 52232641372183)) (lf 3227913)) (node (node (lf 1302667) (lf 1008900881645305900) (lf 1302667) (lf 1302667)) (node (lf 1531963) (lf 16644030584) (lf 1531963) (lf 1531963)) (node (lf 123160269275294) (lf 8560289131788860375062) (lf 123160269275294) (lf 123160269275294)) (lf 3457357)) (node (node (lf 1946378259) (lf 8456585268) (lf 1946378259) (lf 1946378259)) (node (lf 125907840311491) (lf 1130517866014703642) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 8781623053369664536624) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 85771235426332)) (node (node (lf 29140078370853) (lf 102261695627322) (lf 29140078370853) (lf 29140078370853)) (node (lf 1062963875027697860) (lf 1130517868430622782) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 958565) (lf 774704900767809564))) (node (node (node (lf 11074117765) (lf 864785690750517292) (lf 11074117765) (lf 11074117765)) (node (lf 12819243183) (lf 1008922871206690900) (lf 12819243183) (lf 12819243183)) (node (lf 53332287332425) (lf 8191237155624174780436) (lf 53332287332425) (lf 53332287332425)) (lf 3490077)) (node (node (lf 663569) (lf 123151745204276) (lf 663569) (lf 663569)) (node (lf 34638576148527) (lf 1130511268005314572) (lf 34638576148527) (lf 34638576148527)) (node (lf 140752589668568) (lf 936856480001851424) (lf 140752589668568) (lf 140752589668568)) (lf 3440987)) (node (node (lf 18143888187405) (lf 589878) (lf 18143888187405) (lf 18143888187405)) (node (lf 113263053914246) (lf 1130494776941264932) (lf 113263053914246) (lf 113263053914246)) (node (lf 61030076801067) (lf 972891881070067792) (lf 61030076801067) (lf 61030076801067)) (lf 126453166161960)) (node (node (lf 56628540137507) (lf 918839884214009920) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027448523) (lf 1130534361910591562) (lf 14027448523) (lf 14027448523)) (lf 16645021926) (lf 837755299711893532))) (node (node (node (lf 352267) (lf 94566456148012) (lf 352267) (lf 352267)) (node (lf 864788446912544912) (lf 123152416637014) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6376103963) (lf 891795194289324054) (lf 6376103963) (lf 6376103963)) (lf 3178801)) (node (node (lf 46732801122323) (lf 7114129460) (lf 46732801122323) (lf 46732801122323)) (node (lf 35738356162593) (lf 1130512368053829652) (lf 35738356162593) (lf 35738356162593)) (node (lf 107598678076773038304280644) (lf 972878685588357156) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309935)) (node (node (lf 4228112407) (lf 7114244150) (lf 4228112407) (lf 4228112407)) (node (lf 57730333810761) (lf 1130517866820010022) (lf 57730333810761) (lf 57730333810761)) (node (lf 1957999) (lf 8781650087062056714310) (lf 1957999) (lf 1957999)) (lf 7113981963)) (node (node (lf 7046766629) (lf 1008918473160097864) (lf 7046766629) (lf 7046766629)) (node (lf 12396644407632502259728) (lf 855760899175350284) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2056379) (lf 94561624227880)))) (node (node (node (node (lf 548899) (lf 102261695397928) (lf 548899) (lf 548899)) (node (lf 11068532857727317475340) (lf 16643981384) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 102762974726248130400632900) (lf 6125012668180596998164) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3227907)) (node (node (lf 7527046286980775231620) (lf 918828890439909420) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 34638307581975) (lf 1117015861346893920) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 7305793441184017317910) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 10134634630) (lf 8456421428) (lf 10134634630) (lf 10134634630)) (node (lf 15235326147) (lf 1130531059885998102) (lf 15235326147) (lf 15235326147)) (node (lf 65427854647335) (lf 1044936280029069354) (lf 65427854647335) (lf 65427854647335)) (lf 3441021)) (node (node (lf 2886000675) (lf 864793390150582330) (lf 2886000675) (lf 2886000675)) (node (lf 44535388872717) (lf 1130531061630828592) (lf 44535388872717) (lf 44535388872717)) (lf 2007251) (lf 1106006))) (node (node (node (lf 1597603) (lf 1026943867054456872) (lf 1597603) (lf 1597603)) (node (lf 3288719403) (lf 9150593979034708475980) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215052822) (lf 891794094777696276) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3260685)) (node (node (lf 1433735) (lf 125355869110316) (lf 1433735) (lf 1433735)) (node (lf 1414164371814629402) (lf 138000118751274) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332689952801) (lf 101166210138144) (lf 53332689952801) (lf 53332689952801)) (lf 3342673)) (node (node (lf 85231410240267290920763402) (lf 102259413696566) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907840311429) (lf 137999849668640) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500754985) (lf 891820490707484740) (lf 66527500754985) (lf 66527500754985)) (lf 85771235688476)) (node (node (lf 55528894341157) (lf 125356808634426) (lf 55528894341157) (lf 55528894341157)) (node (lf 1062963875027648652) (lf 1103490773510832196) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2007269) (lf 1008892084880736284))) (node (node (node (lf 13221798021) (lf 1035922479140732972) (lf 13221798021) (lf 13221798021)) (node (lf 16040452267) (lf 1008922871877861460) (lf 16040452267) (lf 16040452267)) (node (lf 8120901717) (lf 8191246162823429537812) (lf 8120901717) (lf 8120901717)) (lf 3178789)) (node (node (lf 14026940557) (lf 136347495350324) (lf 14026940557) (lf 14026940557)) (node (lf 96111964126363120197550110) (lf 1130525561656688652) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913040483) (lf 972886377069330464) (lf 6913040483) (lf 6913040483)) (lf 3440993)) (node (node (lf 86322065875085) (lf 1026932871938015286) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035941177349128326) (lf 1130512369127571492) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13355929156955920744490) (lf 1044953873154637912) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 1138728)) (node (node (lf 10847144912193109418018) (lf 105560230510656) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13893198023) (lf 1130534362313244752) (lf 13893198023) (lf 13893198023)) (lf 1693419988264583256) (lf 1008892084880998428))) (node (node (node (lf 1400971) (lf 102266124582956) (lf 1400971) (lf 1400971)) (node (lf 105564995960976) (lf 15301640278) (lf 105564995960976) (lf 105564995960976)) (node (lf 6375956507) (lf 6125057705276382412822) (lf 6375956507) (lf 6375956507)) (lf 3391797)) (node (node (lf 46732801187861) (lf 954875276826345524) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691389105) (lf 1130534358286712852) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108474425541) (lf 7969930278730879074340) (lf 128108474425541) (lf 128108474425541)) (lf 3424627)) (node (node (lf 12819095707) (lf 1026943867054456886) (lf 12819095707) (lf 12819095707)) (node (lf 1663051) (lf 1130500274902138922) (lf 1663051) (lf 1663051)) (node (lf 69826438291535) (lf 8560289168072744091736) (lf 69826438291535) (lf 69826438291535)) (lf 102263641948218)) (node (node (lf 90067113590792198824411146) (lf 1008922871206674504) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912791199888) (lf 1044936278015803404) (lf 114912791199888) (lf 114912791199888)) (lf 2056429) (lf 1026915279751708712)))) (node (node (node (node (lf 1204357) (lf 112155286896680) (lf 1204357) (lf 1204357)) (node (lf 130304007577771) (lf 8265096220299510841420) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311307530437) (lf 7305604288900155785236) (lf 119311307530437) (lf 119311307530437)) (lf 3318163)) (node (node (lf 647199) (lf 954857687458938924) (lf 647199) (lf 647199)) (node (lf 11437512784544503578646) (lf 136354743648356) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701903) (lf 8560172038198548529174) (lf 69825498701903) (lf 69825498701903)) (lf 3522881)) (node (node (lf 5972877333) (lf 1117015860944044084) (lf 5972877333) (lf 5972877333)) (node (lf 8338874188302428700867) (lf 1130494776270176282) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777095) (lf 972878686393663536) (lf 131407277777095) (lf 131407277777095)) (lf 3359103)) (node (node (lf 11476967587) (lf 12482838586) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082885) (lf 138002266783818) (lf 114912724082885) (lf 114912724082885)) (lf 2023603) (lf 1117015860944044043))) (node (node (node (lf 303109) (lf 125352782102568) (lf 303109) (lf 303109)) (node (lf 3154468903) (lf 1026932873683042380) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882133) (lf 1071938082556870676) (lf 66526426882133) (lf 66526426882133)) (lf 3244303)) (node (node (lf 1695919) (lf 1116987273641803820) (lf 1695919) (lf 1695919)) (node (lf 1126004372998078618) (lf 1130485979237498892) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12986944728738332016672) (lf 104465953177632) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3473749)) (node (node (lf 837756402579759242) (lf 105557948629046) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1026937276495052932) (lf 138001460477984) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500509225) (lf 1071964475802632260) (lf 66527500509225) (lf 66527500509225)) (lf 9060139048)) (node (node (lf 94569074278532) (lf 12483117114) (lf 94569074278532) (lf 94569074278532)) (node (lf 6376005711) (lf 1130534361507938372) (lf 6376005711) (lf 6376005711)) (lf 8121147479) (lf 8264916049926136627228))) (node (node (node (lf 598021) (lf 94566456131628) (lf 598021) (lf 598021)) (node (lf 1450033) (lf 125358553464916) (lf 1450033) (lf 1450033)) (node (lf 8120901705) (lf 8191291198819703324692) (lf 8120901705) (lf 8120901705)) (lf 3260711)) (node (node (lf 1812127763) (lf 918839882200645684) (lf 1812127763) (lf 1812127763)) (node (lf 106115691405487) (lf 137998641659924) (lf 106115691405487) (lf 106115691405487)) (node (lf 7181459491) (lf 999917870841004064) (lf 7181459491) (lf 7181459491)) (lf 3424613)) (node (node (lf 10537304204) (lf 1117004865827602486) (lf 10537304204) (lf 10537304204)) (node (lf 5436416071) (lf 1130496976098770982) (lf 5436416071) (lf 5436416071)) (node (lf 7315742765) (lf 7969903274725300846660) (lf 7315742765) (lf 7315742765)) (lf 94567060389932)) (node (node (lf 1035923583015338118) (lf 125357211287616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714439) (lf 1130534363923857512) (lf 16040714439) (lf 16040714439)) (lf 136905775456441) (lf 112160655638556))) (node (node (node (lf 80999653353768227677749252) (lf 94563771940908) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959857203) (lf 868438) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154291318810) (lf 8560027923010472411158) (lf 1558297154291318810) (lf 1558297154291318810)) (lf 3522869)) (node (node (lf 116558702747794) (lf 13690830900) (lf 116558702747794) (lf 116558702747794)) (node (lf 140750441922744) (lf 1130494776001740822) (lf 140750441922744) (lf 140750441922744)) (node (lf 130307497435301) (lf 891813892429758502) (lf 130307497435301) (lf 130307497435301)) (lf 3375481)) (node (node (lf 14966841503) (lf 123153758814262) (lf 14966841503) (lf 14966841503)) (node (lf 7181279307) (lf 1130512369530224682) (lf 7181279307) (lf 7181279307)) (lf 16040902830) (lf 105562176553024)) (node (node (lf 102815948431523) (lf 7114244168) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839167571) (lf 5682272796012252938260) (lf 5839167571) (lf 5839167571)) (lf 69826975227967) (lf 1116987273641295912)))) (node (node (node (node (lf 1204359) (lf 8456306728) (lf 1204359) (lf 1204359)) (node (lf 130304007577765) (lf 9150539935839179931724) (lf 130304007577765) (lf 130304007577765)) (node (lf 1098997070630109332) (lf 8559982885914686996500) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3514795)) (node (node (lf 1187975) (lf 11543429164) (lf 1187975) (lf 1187975)) (node (lf 16644571321) (lf 15436071014) (lf 16644571321) (lf 16644571321)) (node (lf 8523603999) (lf 8560181045397803286550) (lf 8523603999) (lf 8523603999)) (lf 3227975)) (node (node (lf 729109) (lf 125352782102580) (lf 729109) (lf 729109)) (node (lf 55531042054213) (lf 1130507970409906202) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 7969885249331675054128) (lf 131407143297191) (lf 131407143297191)) (lf 3473791)) (node (node (lf 15235113123) (lf 112162668904506) (lf 15235113123) (lf 15235113123)) (node (lf 130306155323589) (lf 138004682702958) (lf 130306155323589) (lf 130306155323589)) (lf 1859763) (lf 1138794))) (node (node (node (lf 4630618117) (lf 868392) (lf 4630618117) (lf 4630618117)) (node (lf 7449468967) (lf 112158642618444) (lf 7449468967) (lf 7449468967)) (node (lf 6510288983) (lf 882806691967041556) (lf 6510288983) (lf 6510288983)) (lf 3227927)) (node (node (lf 2214731789) (lf 1116987274044571692) (lf 2214731789) (lf 2214731789)) (node (lf 35738356244535) (lf 1130494775330652172) (lf 35738356244535) (lf 35738356244535)) (node (lf 141302345490641) (lf 122058139484192) (lf 141302345490641) (lf 141302345490641)) (lf 3408215)) (node (node (lf 18143888236565) (lf 116553870278710) (lf 18143888236565) (lf 18143888236565)) (node (lf 12027664488512367419458) (lf 138002668584992) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 16644907238) (lf 999907981276201030) (lf 16644907238) (lf 16644907238)) (lf 116557292929064)) (node (node (lf 1026915284114751620) (lf 105561572573248) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731147) (lf 1130525565549002822) (lf 7449731147) (lf 7449731147)) (lf 8523800631) (lf 1026906483658752028))) (node (node (node (lf 1188989886728896516) (lf 1008900880973873196) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 11215908654132681342992) (lf 116556689129556) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16644833497) (lf 8560289130689348747284) (lf 16644833497) (lf 16644833497)) (lf 3309867)) (node (node (lf 12013756563) (lf 112155286896692) (lf 12013756563) (lf 12013756563)) (node (lf 864796144299262110) (lf 134702523645972) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15504007331) (lf 828755800930730020) (lf 15504007331) (lf 15504007331)) (lf 3391851)) (node (node (lf 4228128799) (lf 14227767350) (lf 4228128799) (lf 4228128799)) (node (lf 5436416069) (lf 1130511269750145062) (lf 5436416069) (lf 5436416069)) (node (lf 15906676941) (lf 7969930297422576746566) (lf 15906676941) (lf 15906676941)) (lf 9328836660)) (node (node (lf 3288670247) (lf 136352327729216) (lf 3288670247) (lf 3288670247)) (node (lf 53331750395977) (lf 7674512144379207122956) (lf 53331750395977) (lf 53331750395977)) (lf 136904835801273) (lf 126454307012636))) (node (node (node (lf 95118293082253) (lf 94566456295468) (lf 95118293082253) (lf 95118293082253)) (node (lf 102266595197074) (lf 1032278) (lf 102266595197074) (lf 102266595197074)) (node (lf 761933) (lf 8560036930209727168534) (lf 761933) (lf 761933)) (lf 3522871)) (node (node (lf 3691175955) (lf 1008922871206674484) (lf 3691175955) (lf 3691175955)) (node (lf 4765294659) (lf 1130507970141470742) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 7674737338654227218470) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473785)) (node (node (lf 53330676293661) (lf 15435874358) (lf 53330676293661) (lf 53330676293661)) (node (lf 113813212455107) (lf 1130534359763107882) (lf 113813212455107) (lf 113813212455107)) (lf 974947) (lf 125353386082376)) (node (node (lf 837764100167843978) (lf 15033172040) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14295916739) (lf 7231799298206673846292) (lf 14295916739) (lf 14295916739)) (lf 1720444884563509310) (lf 123151745187880))))) (node (node (node (node (node (lf 286731) (lf 442408) (lf 286731) (lf 286731)) (node (lf 26941055082509) (lf 868424) (lf 26941055082509) (lf 26941055082509)) (node (lf 51133264076821) (lf 8191029990041315360788) (lf 51133264076821) (lf 51133264076821)) (lf 3187075)) (node (node (lf 7526974222789667537028) (lf 918828889097732140) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1387172460461588500) (lf 1117015860944126048) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6241820749) (lf 972878684648833046) (lf 6241820749) (lf 6241820749)) (lf 3244351)) (node (node (lf 10256777044239291965458) (lf 7114244148) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 13356277955) (lf 1130517865746268182) (lf 13356277955) (lf 13356277955)) (node (lf 65428391780423) (lf 891813892698193962) (lf 65428391780423) (lf 65428391780423)) (lf 3375485)) (node (node (lf 2617548835) (lf 16643981366) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 1130514568956166192) (lf 1679437) (lf 1679437)) (lf 679987) (lf 123154362794070))) (node (node (node (lf 1597579) (lf 14227767336) (lf 1597579) (lf 1597579)) (node (lf 1062944631225090188) (lf 112158642454604) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038939215151174) (lf 101165002129428) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3178765)) (node (node (lf 1433739) (lf 123156845821996) (lf 1433739) (lf 1433739)) (node (lf 34638576115739) (lf 137998105485324) (lf 34638576115739) (lf 34638576115739)) (node (lf 123160269275294) (lf 855768595756744730) (lf 123160269275294) (lf 123160269275294)) (lf 3490125)) (node (node (lf 3959660571) (lf 16643981364) (lf 3959660571) (lf 3959660571)) (node (lf 125908377182403) (lf 1130525562596212762) (lf 125908377182403) (lf 125908377182403)) (node (lf 1908841) (lf 909831590682116158) (lf 1908841) (lf 1908841)) (lf 85771235524636)) (node (node (lf 55528357437477) (lf 102263037804602) (lf 55528357437477) (lf 55528357437477)) (node (lf 936861435992506508) (lf 1130522266477199422) (lf 936861435992506508) (lf 936861435992506508)) (lf 958549) (lf 85765396955164))) (node (node (node (lf 13221601413) (lf 94562832252972) (lf 13221601413) (lf 13221601413)) (node (lf 16040468655) (lf 116555346788436) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769429) (lf 7453376399873705295892) (lf 66526963769429) (lf 66526963769429)) (lf 3178785)) (node (node (lf 3288604689) (lf 125351036895284) (lf 3288604689) (lf 3288604689)) (node (lf 69823216705591) (lf 1130512367516958732) (lf 69823216705591) (lf 69823216705591)) (node (lf 140752589668560) (lf 972885277557686304) (lf 140752589668560) (lf 140752589668560)) (lf 3490139)) (node (node (lf 51129505521677) (lf 8456306742) (lf 51129505521677) (lf 51129505521677)) (node (lf 1035941177349128326) (lf 1130496975964553252) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076604459) (lf 999913478834339920) (lf 61030076604459) (lf 61030076604459)) (lf 9329000488)) (node (node (lf 10846928735012546469922) (lf 9150503900445091135552) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 14027448519) (lf 1103500669920936016) (lf 14027448519) (lf 14027448519)) (lf 2039929) (lf 105563585773596))) (node (node (node (lf 614411) (lf 7084387488397454164012) (lf 614411) (lf 614411)) (node (lf 105564995961004) (lf 15033172054) (lf 105564995961004) (lf 105564995961004)) (node (lf 6241738779) (lf 936831191234117654) (lf 6241738779) (lf 6241738779)) (lf 3211569)) (node (node (lf 3557007381) (lf 589876) (lf 3557007381) (lf 3557007381)) (node (lf 175926223028272) (lf 1130514567077117972) (lf 175926223028272) (lf 175926223028272)) (node (lf 107598678076773038304280612) (lf 999900283352629284) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3482023)) (node (node (lf 6375596055) (lf 704566) (lf 6375596055) (lf 6375596055)) (node (lf 5973352521) (lf 1130522264866586662) (lf 5973352521) (lf 5973352521)) (node (lf 69826438324327) (lf 8191291228506517274698) (lf 69826438324327) (lf 69826438324327)) (lf 864793387331960843)) (node (node (lf 7046832169) (lf 13690830920) (lf 7046832169) (lf 7046832169)) (node (lf 123709085573325) (lf 828752500785184780) (lf 123709085573325) (lf 123709085573325)) (lf 893021) (lf 864785690750451752)))) (node (node (node (node (lf 9518817198302440800260) (lf 12482723880) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 11068532859376786243596) (lf 1032264) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 102762974726248130400632852) (lf 6272586620770541846548) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3252619)) (node (node (lf 253969) (lf 8486457131592242069548) (lf 253969) (lf 253969)) (node (lf 65425170161703) (lf 15301689444) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510338135) (lf 7674728322658879438870) (lf 6510338135) (lf 6510338135)) (lf 3375425)) (node (node (lf 10604437638) (lf 1026943867054456884) (lf 10604437638) (lf 10604437638)) (node (lf 13624729795) (lf 1130534358420930582) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777123) (lf 7969876238833885413418) (lf 131407277777123) (lf 131407277777123)) (lf 3473789)) (node (node (lf 3422904355) (lf 105565599039546) (lf 3422904355) (lf 3422904355)) (node (lf 100344827939109294114947140) (lf 1130534360165761072) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2056439) (lf 136348502523990))) (node (node (node (lf 7158066364012550996100) (lf 123152416636968) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288719399) (lf 1008918475173527628) (lf 3288719399) (lf 3288719399)) (node (lf 1777753) (lf 936830091722489876) (lf 1777753) (lf 1777753)) (lf 3293453)) (node (node (lf 1695879) (lf 1026915281496997932) (lf 1695879) (lf 1695879)) (node (lf 105015911276699) (lf 138001460928574) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332555735073) (lf 999890383049900064) (lf 53332555735073) (lf 53332555735073)) (lf 3375445)) (node (node (lf 102815008792731) (lf 102261695397942) (lf 102815008792731) (lf 102815008792731)) (node (lf 125908377182341) (lf 138000118136864) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500738633) (lf 936856486981271620) (lf 66527500738633) (lf 66527500738633)) (lf 85771235803164)) (node (node (lf 88255274378863047984037892) (lf 1035930175990972474) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695823) (lf 1130517868833275972) (lf 1695823) (lf 1695823)) (lf 2007253) (lf 1026906483658653724))) (node (node (node (lf 1237127) (lf 94565113954348) (lf 1237127) (lf 1237127)) (node (lf 12819226791) (lf 123159530176596) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769417) (lf 7674755343157132083220) (lf 66526963769417) (lf 66526963769417)) (lf 3162407)) (node (node (lf 14027202705) (lf 8456159284) (lf 14027202705) (lf 14027202705)) (node (lf 96114251527134608856825886) (lf 1130534357749841932) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7181475939) (lf 999907975236206624) (lf 7181475939) (lf 7181475939)) (lf 3490145)) (node (node (lf 10537353364) (lf 1035940071326974006) (lf 10537353364) (lf 10537353364)) (node (lf 44535120453701) (lf 1130514568150859812) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 1071975470918910040) (lf 1941613) (lf 1941613)) (lf 136348502523944)) (node (node (lf 95668720124038) (lf 12885606464) (lf 95668720124038) (lf 95668720124038)) (node (lf 14966972619) (lf 1130534362850115672) (lf 14966972619) (lf 14966972619)) (lf 1693419988130267224) (lf 10469572636))) (node (node (node (lf 1663115) (lf 837764097147093036) (lf 1663115) (lf 1663115)) (node (lf 105564995944592) (lf 125352782102614) (lf 105564995944592) (lf 105564995944592)) (node (lf 5570650139) (lf 828752501456273430) (lf 5570650139) (lf 5570650139)) (lf 3424565)) (node (node (lf 117108525670547) (lf 1008918473160097844) (lf 117108525670547) (lf 117108525670547)) (node (lf 141300197744825) (lf 1130488178931875862) (lf 141300197744825) (lf 141300197744825)) (node (lf 130307766132933) (lf 8191327236412815376420) (lf 130307766132933) (lf 130307766132933)) (lf 3473779)) (node (node (lf 14966579355) (lf 123152416636982) (lf 14966579355) (lf 14966579355)) (node (lf 5302231115) (lf 138001058709546) (lf 5302231115) (lf 5302231115)) (lf 13503584176538449985582) (lf 102263910383674)) (node (node (lf 90068884478223274941366282) (lf 116555346772040) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123159329751184) (lf 7969876222341210996748) (lf 123159329751184) (lf 123159329751184)) (lf 2105589) (lf 1035922479140667432)))) (node (node (node (node (lf 1335429) (lf 5771952168) (lf 1335429) (lf 1335429)) (node (lf 95119232770189) (lf 8412670172889455689804) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530389) (lf 7674539170375017906196) (lf 119311307530389) (lf 119311307530389)) (lf 3350935)) (node (node (lf 647215) (lf 1008900880974135340) (lf 647215) (lf 647215)) (node (lf 11437512780695877238806) (lf 15301853284) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376054863) (lf 7674737329858134196246) (lf 6376054863) (lf 6376054863)) (lf 3547567)) (node (node (lf 270359) (lf 123153758814260) (lf 270359) (lf 270359)) (node (lf 1613893) (lf 1130496975293464602) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 1044936280431722544) (lf 131407277777063) (lf 131407277777063)) (lf 3383707)) (node (node (lf 12013838499) (lf 102263037689914) (lf 12013838499) (lf 12013838499)) (node (lf 130306155323595) (lf 138002669437008) (lf 130306155323595) (lf 130306155323595)) (lf 2056419) (lf 15301640203))) (node (node (node (lf 565253) (lf 126450951569448) (lf 565253) (lf 565253)) (node (lf 4228243499) (lf 126457528238156) (lf 4228243499) (lf 4228243499)) (node (lf 5973401685) (lf 7674584206371291693076) (lf 5973401685) (lf 5973401685)) (lf 3260687)) (node (node (lf 7600842271574581133446) (lf 94566456573996) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1126004372998013082) (lf 1130488178260787212) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12986944727638820388896) (lf 107764488110112) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3490133)) (node (node (lf 837755303000948874) (lf 105560230330422) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1630279) (lf 138001863180320) (lf 1630279) (lf 1630279)) (node (lf 136904835916005) (lf 909835988728627270) (lf 136904835916005) (lf 136904835916005)) (lf 9328574504)) (node (node (lf 125355869642914) (lf 102263037968442) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449747535) (lf 1130514570432561222) (lf 7449747535) (lf 7449747535)) (lf 8121147447) (lf 8412490002516081475612))) (node (node (node (lf 4899282949) (lf 94562832269356) (lf 4899282949) (lf 4899282949)) (node (lf 35737416605737) (lf 126458065109076) (lf 35737416605737) (lf 35737416605737)) (node (lf 136904298930389) (lf 8560226080294565445652) (lf 136904298930389) (lf 136904298930389)) (lf 3309863)) (node (node (lf 10134659219) (lf 105558888153140) (lf 10134659219) (lf 10134659219)) (node (lf 106115691405471) (lf 1130494775867523092) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504023779) (lf 1044957166320730144) (lf 15504023779) (lf 15504023779)) (lf 3457381)) (node (node (lf 1302559) (lf 112158642372662) (lf 1302559) (lf 1302559)) (node (lf 5973286983) (lf 1130500274633703462) (lf 5973286983) (lf 5973286983)) (node (lf 7315693645) (lf 7969930296323065118788) (lf 7315693645) (lf 7315693645)) (lf 11543863340)) (node (node (lf 26940786663461) (lf 1026926276613275712) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040845519) (lf 5534689831825006821388) (lf 16040845519) (lf 16040845519)) (lf 136905775325369) (lf 116558702215196))) (node (node (node (lf 81000833945388945089052676) (lf 1008900880974020652) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959873587) (lf 136347495776342) (lf 3959873587) (lf 3959873587)) (node (lf 1558296054108602394) (lf 6494001593950499291158) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 3359031)) (node (node (lf 116558232961156) (lf 1117004865827602484) (lf 116558232961156) (lf 116558232961156)) (node (lf 140750441922736) (lf 1130496975025029142) (lf 140750441922736) (lf 140750441922736)) (node (lf 9003074085041039229124) (lf 909828290939273254) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3408249)) (node (node (lf 999903581552459926) (lf 125351439925302) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 7181295691) (lf 1130514568553513002) (lf 7181295691) (lf 7181295691)) (lf 16040706222) (lf 105561572507659)) (node (node (lf 102816082649251) (lf 704584) (lf 102816082649251) (lf 102816082649251)) (node (lf 696403) (lf 675621310113693716) (lf 696403) (lf 696403)) (lf 69826438225983) (lf 94566456066088)))) (node (node (node (node (lf 1335431) (lf 1008918473160097832) (lf 1335431) (lf 1335431)) (node (lf 130304007577741) (lf 954875279644983372) (lf 130304007577741) (lf 130304007577741)) (node (lf 1098995421161226388) (lf 8781343814799604269076) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3547567)) (node (node (lf 1302673) (lf 1116987273641639980) (lf 1302673) (lf 1302673)) (node (lf 2031801) (lf 16643981418) (lf 2031801) (lf 2031801)) (node (lf 15034212558) (lf 7969930271034297679894) (lf 15034212558) (lf 15034212558)) (lf 3293511)) (node (node (lf 729121) (lf 15435874356) (lf 729121) (lf 729121)) (node (lf 55531042086981) (lf 1130511268944838682) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394310) (lf 8191246178216592326704) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506559)) (node (node (lf 8338730055520019054755) (lf 918836587021303866) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724033677) (lf 1130511271360757822) (lf 114912724033677) (lf 114912724033677)) (lf 1728691) (lf 16644104312))) (node (node (node (lf 2483200005) (lf 8456585256) (lf 2483200005) (lf 2483200005)) (node (lf 7449600047) (lf 136353133035596) (lf 7449600047) (lf 7449600047)) (node (lf 66526426882121) (lf 891813891221798932) (lf 66526426882121) (lf 66526426882121)) (lf 3408153)) (node (node (lf 3288473613) (lf 4832280628) (lf 3288473613) (lf 3288473613)) (node (lf 69823350956091) (lf 1130496974353940492) (lf 69823350956091) (lf 69823350956091)) (node (lf 141302345441489) (lf 127555697704992) (lf 141302345441489) (lf 141302345441489)) (lf 3424599)) (node (node (lf 18143888236557) (lf 5771952182) (lf 18143888236557) (lf 18143888236557)) (node (lf 12027736546106405347394) (lf 138003205521440) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 16644907236) (lf 1044943977549987910) (lf 16644907236) (lf 16644907236)) (lf 9060401192)) (node (node (lf 125355869642884) (lf 7822338327135587500096) (lf 125355869642884) (lf 125355869642884)) (node (lf 6375989319) (lf 1130534361642156102) (lf 6375989319) (lf 6375989319)) (lf 7986798647) (lf 10469408796))) (node (node (node (lf 1138699) (lf 94565113970732) (lf 1138699) (lf 1138699)) (node (lf 11215908654132681310224) (lf 136353669906516) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 136354476007636) (lf 7969687076654419230742) (lf 136354476007636) (lf 136354476007636)) (lf 3391789)) (node (node (lf 14161240211) (lf 116553870278708) (lf 14161240211) (lf 14161240211)) (node (lf 105565935485086) (lf 1130507970007253012) (lf 105565935485086) (lf 105565935485086)) (node (lf 1876069) (lf 828759099465662500) (lf 1876069) (lf 1876069)) (lf 3441003)) (node (node (lf 6375612447) (lf 116556688949302) (lf 6375612447) (lf 6375612447)) (node (lf 57730333745221) (lf 1103490771497566246) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676909) (lf 8560226107782356140102) (lf 15906676909) (lf 15906676909)) (lf 105557411676171)) (node (node (lf 57727649128487) (lf 12885934144) (lf 57727649128487) (lf 57727649128487)) (node (lf 101553310987325458780586000) (lf 8781316788803793485836) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 9445854497302812360920) (lf 10469851164))) (node (node (node (lf 112710479126669) (lf 7822338316140471222316) (lf 112710479126669) (lf 112710479126669)) (node (lf 29140480991253) (lf 136347898544214) (lf 29140480991253) (lf 29140480991253)) (node (lf 761885) (lf 7969786155846221561878) (lf 761885) (lf 761885)) (lf 3359035)) (node (node (lf 3691241495) (lf 116555346772020) (lf 3691241495) (lf 3691241495)) (node (lf 5033730115) (lf 1103489670912180246) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041038983332) (lf 7969885243834116915238) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506553)) (node (node (lf 6509830161) (lf 126452293746742) (lf 6509830161) (lf 6509830161)) (node (lf 927853687049044106) (lf 138001058758704) (lf 927853687049044106) (lf 927853687049044106)) (lf 974931) (lf 126452897726536)) (node (node (lf 837765199679471754) (lf 1117015860944044104) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14295916691) (lf 7305586274501646270484) (lf 14295916691) (lf 14295916691)) (lf 17249018081) (lf 426024))))))
set_option maxRecDepth 524288 in
private def p25490 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26431886070cca39c2709c06d049617940fd82011c2539c61198e638bca398a737c38107320e1c01880769cdb1bcc3294e6b840e08145a34e6982e238d2312c6f30c4938d6027810e80bf37e4119860b0bca030c02f8e69009e05c416c82e105c6029c05a81091bd62c5459681590c7a00ac06b838515ae2d8c09e809908da18c45b48607094a191c255818280bf179402f806300ca2c545aa816d1c6939a63058af51ccf045c5964e658a8e2d8a731c2d905c6097a31ec3bd07822d8c1878b60820f026431e81068c3b0a0430e82ac9cc31c5c33f4e5f81660b821ccc06f061e0e045638399177539761018aba9cb72d8c2858bb69cb31c143144de79bce096a72bcb651bee2af272acb151646142c1878b209b1b16242f48d8d0dd1394e31085fc9ca3168c3108dc69c9f01140424d9f96c638ec0618d9e9c9b056409f809900ee392e31887030c4d1f762f289b1024e1f7234dc0310c2a01740e48623001a181c34d833e9bef0f146fb4e49877a0f045db469f8d42185e04c86170c75185632786570c0e1854311869f0009183e3078e478c6a0262722c0c3046617947178b1716ea0f044d881291c87026431886350c0e183c311869d000b001402e4e418de61a7210bc21703f538fe03282330bca38fc1db8a99136207ac12d86650c0e18c432780991c7604a458a4e3f96ca2eec71d83c10cae185434f833f0602382c5e04e3d830a07fa71dc18d039137de0348df69c730c0421283429c6f142c19f4e359b9a092c719c02903fd38ae12581fe9c3f2e1c1878b849bd701ac6f54619861e2ef2305cdf90c32182a70ecb21061e2c8a333c83d03d6203a12cc07504b218a438286668c17383c0df824f00a2179416c82e1039e0b8c05280b302ae05d40b6802d030a064c1c28e2b1c3a387c3058203040a2aea70fcb4f03c6387a334c46d16f5186612780511bae186231ec63d0de618d212ec0990c72097430a8668800b001419f4e318a8e2c12717c06300ca2c5a716c045036921362b3884c8c3318641278e2780a2073a30cc069005a186471280b302ea0e140148dfb1c4e078c715cb19171638a62368b868c871b8c321460b847201941de854703de196430586330132031c588846d1681389e5898b5108da2d3a712c24f1bf9388e582846d1615186630c8df8901717940f588110ace202a710c7f10fee159c3f74619805237ec016824f00d238640e085e505760b6417082e30166055c0ba83850c3120162368b048c3317b41118e1d1c3e151c30c88049c3f08e40328b87169e2cec5e18203018e0f0c6f446198bca151c3f8880d107e09dc2de82930cf2186434082ad08da2d441018b8a9c3b2c5c5bd8e1b88da2dda70cc5e5033607fa020c18900ca0e7c1cc8bb5178a010417f800e9c2f179417682d89c2b092c1704e13845e17946f482e305b1384612782e09c1f17b42f28225045201b41258e0d832a07fa1a7c387061e0e6c1cc8bbf176a2f3417e834f1c122f4c705c3cf095138261d98163013218c431a86070c1e1aa434e83df091e0cf2703c7050c65379604c8de50c8d38162f28e0380d604d26f1cde3027e01a45674e018bd6179416c82e1048a0be26fccdf9015a38026fccdf91c032d0c6fe81711bff045c5874dfd8bca0b826fdc16d1b9937e60588b430236045c5768b0f01ae04220dfc5e500da06fa6fbc399070137d630a86569be71c646f8c70b0db937be32b80990c2a18e26f5c5e51bd506fe12581fa836f06dc00b81be9bdb06340e34deb81b604e26f4c2591bcf02643328de58e0618c26f1c13b027a04fc5768acf1bc3010c0424ddf877e0eec6eecbbf061e2f126edc5e5015602b41704dd9849e375e0c981ce9bab106407b4dd380a60c1c1a44dd1803200b40da4dcf8b7217ec310c7150c421c1e38385e89b9b179433ec06b02710b6e1e984a885b30b6c05882d88c3f187c33e4d97855a19fc34086210c3219ac37a86790502172c0ed82928c3b365c33f45cd881e1adc2e6861d0dfd372e2d785f29b93049c0a44dc78b6617f26e2c6f70cdb1c2c336461b8df2186c34982e69b8706640174dc18c421a3a6dfc045037136f62de85fc9b77060417446778e2e19da6dcc7151b2f1c5c335466f850617a46cb866e9b6f168c2e64db582060a52376c6ed0b111ace37d86b28d831c5c3604db38c3619ec14a4db18d5e1aee38b86ba9b5f179415a82b704f207e26d6c6fb0cdd36ae2e0843d1b53040c2144da7849207e26d2c55d06520e926d1c5c907e312c437c86fb0d990fae1f580a307e136862de82c30525065e0cb819505710f3615a82b900da065412581f8861f01bc1e6830f0709367e12d864f0e06199215cc5e50571367602983448a23144428c85a09b3702a4057802e9b3317a436a8d978df61c320ccc197033216826cac5e5136d15e612385788947180c2f9437f80de0c241bf449f894602cc24f437f872a0f141bf4d9388fa0dd42a98d9188e2363e2f486c11b1b1c5c3834d8b8b46172c2738d898dee1b4e38586d28b1b16642c68d878ac217ca6c2c47d06ea11da6c1c47908e5360637a8d7f8e2e1c526bec5a30b6a110c2e64d7b81be04ca6bbcd77149e35e621a8a669aef10ec2238a489aeb168c2db85cc9ae70ff41ff802e9ae311e424783f908e135be6b7893f089e25826b7c43b087e25022e4c5a30b91) (q (ReplayFast.packedGroup 6 0x125a4d0c9a513412c6e2e3829e8e63035c3984ad3855204b2468c47907f2123c239476d80ca07b23b2c5a316fd1b0e12b82ea826b179409a46ad8c7218bc04c83b507760efc7378b3a8d272d04340c5f70cbb15dc5a146178e161a0224bc11b15e10b2602983c7060e0d12162c65d0d9218ba0f7c0690196086c72741bf8df21a4a0d4c6170d5904d60cd824903fd04563b68115058a046c5694115822a0b140df883d1d0a04d20d1c4ab093d04d64688985059237ac74c8e9d057604d40d1816f161617dc2488497161d068e2f58e991d3a0aec36182f6826b1d944c28deb00d617ac74c8e9d05760bdc2f28af31192068c0d481a510be09843e281351b9a0554041802b01a2084c4a8838315ee2c140f783710c27197400786c90c251f166f587c49613086c1344afb8486073a56fc5cb14e317a437b870b0e1123461638aa08edb0b145888ad51bd6044c57842c5822a06fc74c8e9d057617943b6806b1bd63a2406c81371b9a04ec0ab816f058a045c5a088d1130a17dc248849716852346163810314f1125e468896e858b2ad45788b0b00c202f41628965058e29e2162ce99058a12644c242c5858a123c24b8de50305269608c811f15e126865848117167d1db62c58a708c3b177414f458b809e035c08641bf837e162c577861d164e05cc2f2876d021d18762f2861d1b2923462f582f7098e1fc61238e828b1737ac0df8d95022a162c06c8dcd01621f16059816f161617dc2ccc577161d162e0df8deb0b1616643e2841d0fe20a7c57d47f18bca365422b89a5093e39aa3e2c5e5134237ac0df8ad101d623422e6c5a307ee113423d85cc8cf7090c6eb41bf8bca24bc08189a4822b04540df8ea3163a19ec33fcea915bd19ee2f28d9501b237340b7861d175106fe2f2811511a220f43b7876d037e3a842f28ad3029e039c3e241bf8bda37ec58d8e17163219ec58981a503ae06fc58a8223049e386233dcdfb1c2e2c646ec81dd1629187624c89a4822b19ec08a81a10fe2232208ac1150bca370433d867f172205b4170824b126e0bb441e85ed0446232442f85a904ea069430e4b91926e0bb441e8b91049e094c6cb805e972326142f282e102ea3a9c593467f9c0204565c8867b11922abc751867b130a20f42c585970bda09d4156867f0e2e19ac37a8281050606840d5897709f2149c5bf89830bba04545d34b7f8b66172a33dcdc10bca09dc33d81a116fe0b64557861d11b12dfe5bf8b911c0338040b68b1a96ff20f42f289191bb60bb45bf82e1049e094c02f8d971bf63a826cbc1dd16312dfe48c816d02e229c673e8b1092333a8c390c11716691b0e03585e5027204d4014801501b206d410d815480bf017c5ab46858e321a0e38586c28cf72dfc2de8277107a24646cb85a9055a19fc34186850e2e1bec34b866b0cf61c8414082930356070c5388eab0bf929c66de858b0b2e17b47578ead093229c2757c49914d53ab629b84f89b2f2dfc6cb8dbd1d5a1c626cbc499120d24662de883d0b46365c48c85cb0dee3ab638586811d0d24662c585970bda149c29884f91231365e2d182771b2d2dfe13b883d16fe2a8c2d185b71b2e2492750cdeb1d0a2bc408d8ea096ff09dc49285a9107a1794156867f0e2e19ac7568b91163605b4170824f048a24945ac8b7f03ae0a02756c58b0b2e17b42cc892505020a0c0d081ab01c203ac5498a5d09f2177420e4dc18bca0b8c16c8981154209dc15686830df619ec33f87170cd62abc41e8dc11b42075c14089209d572a8c24c8a7683bf16dc2e5829303be0b9a754c11116693a9e24c89648df31bec37c4ea58c720262751cb1d1bd62bf2750cea102e237ac08480d715a53a865778dfb15a12bee57d8deb16351ac638586b09d3f16a408882829d3716a413a82829d330b8c2f28e9b1d32365274ec5e5131a3a6e74d82bd058e276a74dc985057e24da6e0ce8705ce370433f4e99858624ba74bc1f30cb61bcc3298e959c763a4e28085729d2316ec24985fc9d1f09d41404e8d87322e8a745c06b0bca07f40fd8029016237326f5c16b1bd53a2603585e501b2053409b4e8784ee0b1c1564e85822e044c56a4e83879615da38ac7170e2a371a740cb170a8e2c8a24ec129093a2c9a73fc3d70aed39ce180800e9cd712645854e5f82da0b820dfc1bf04aa017c73582530bca397a735c1bf04aa017c710c2530aed37ee06c8dfa9bc3027c0528de08fe316a43f84731809e05c408441bf837e094c39880b30aed1cc60df82530186388411785e505ba0b8c0ee87311bd20ebc2bb4e21837e094c2f2815705c120de59d815b16091fc613a861c837f06fc0ee87f0837f20dc6fc822f038206fc2cb858f1cc6151c0ee8e209cc7055c597815902b62c5c6f58af69c4338842808525061e367a41bc255106d15b631b8655013215b40e64e5d9cd6397455f4837906e37e402f8e69018e17940ee8e6300da092c0fd81ff1c1e007c014802d1bf639cc70980631cfb045c5774e73875e0edc1de83c3070a2f045e180cd02ea02da731ce731cc60ef41e08e791cf7045c5824e79861e39de08b8b029ceb2ddc1878b749ce70194738c11715ed398e0ee80c70c0f08cc04c86310c0e1994731483780be37e4119860b0b2e163c06181dd1ce22cec187852516720f042858743106e384c597880b1bcd39c61198067077a) (ReplayFast.packedGroup 6 0xef404c86310c661c0c38286270cb2197457b82a90a8e07ca317c00515de018c57e81570bd6095417b8e9d1c1a2c3c2b48ba68adb02c405285e5030a06340ff8af684bf0b640b9817515fa00145778af515e203042b6823b0c9e1c0c332862f04be3792317c17305b22bc4060800515de018c57a817515fa08ec0ab86570d9218e404c86530de61a1c32d862f016602c432e8af7031a0aa416781f30ad6166232ec00502e62bbc0318af1018202c405285e503f6084c1008b47156915b6031823b02ae02cc05880a50bca1d7c32b86530d921bcc31c868701320b341548af703fe00b41c28b05077a166216cc1570162045c733880905b208ec146856d0d26197405d89370ece2c2455c865304261bcc59786871c3124de15d80fb000a05da32ec157051a08ec2b6869300c602cc0588b090cae1b2431c80990cba15e61de83c10af11d9e1468693057617ac17b8dfb126d1a4e0028b108adb001458881d903ba0a3411d8157016602c42f2806316621a4c3b3818d055224cc16686870d121bcc37186530ada07346eb8b4285b3045c16c8b34974f08f406180990c621c0c332825e85b3045c72f8b411cce2e9c16c80051622018c0ab80b301622ccc1768b310186197459883c30c0d2e9e04f80b103ba2ccc5d38b309cbf05d459a4809822e202417182d916691bae38586eb0b1138f61a282fb001d20261718e67022e00141468e991c7a2c446fd8e5f0bca202415f88029cbf027c05881dd04da2e2a6fdc28d047603ec6fd89a09c9f08040f64dfb80c6393c59c8e5f1bf62cf272fc157013e02c406283b3013218d43798653161207741368b309c9f018c0ab830f1676127c1bb8375095612e459e80c5013218c431a87030de61aa432983df00b62c2271ec2bb01f6001424681769c330aa41664e0d816602c42bb4dfb8972127a5a3c031168d375e280857a968f04fc03a4b0d96fa08445a947898bd601940308067165e2afc5bb8e751bee10942638b79095a1e2209bc237045a2e02002c00502de04dc340451d816602c41dc83bd177a2f4c1b9c51d0af507562a38bc2826f001409b8e67016602c40ea83c30aee377a0eac0051bf6269400281d506e52b5611f8b7c83ab075434e86f30c6a048c08a8157016602c403282370132030456a85470cb907560ea8ad5800a02cc05880ab014a073c0168385022e2cea0eac9a5000a048c08a81d50a8e0dce08b8b2e85a302c40558dd683ab001405980b103aa15ec2808e390a3a045c59c41d5822e2d0a002c137024604540b7816d1bd6055c57a8af115fa2c2c4d280c11c022bdc0328237013218c431a87030de6188c34e81d5160a151c5878373000a2c3416881e715f1075605980b1015602941878385160600b417d830903aa2c0428087c586a60cfa390c50103a1001605980b10af614741b9850116062c341ac8004892f12b41f24373816602c428b857a85a337ac09b8af5134a2bdc0918115016602c405580a50cf62bec0e98af3005a07941c28b0d160a145c2a38b0e826f048c08a816f02da37ac0ab80b3016202942f2872105a22bc457e8b0b018208ec70084971c1a386404c8ab50c6218cc31a80310e061c1437986270c12194c3af81d915e6084457b818d06e6073409b8501027615ec03a8b0f03d617dc499475f816202942f28ded038e38f457b44979bd605b41688afd04762bc40608721024604542f582f715f20774172875f0f890b4616884970d5b03040618b30892f0b4424b81dd022e2cc224bc72102de37ac0ab80b3014a17946fd823b092e045c56a8b411d12036455c813700c204ec58486570d921ab2584c0b1014a17946f681c71c7a2cba168c16f05a21a0608b8b408cab0f0c6ef42d185a237ec3908117101202cc05886808af32cec1878b3885a302c404f826d03b21a4c390816f02ae02cc05880a50bca0b8c6fd823b0caa2c245a38b51042607fc55d81850aee01842bc8b530bee0b42584c16f04222dec10881570166027c05882690aee086c5be8abf078617dc030809905a218dc37186888ecf2cbc1088b2a8d27027c05880c101762cac5848ab88cab08ec3908123022a05bc0ab80b301621954371868905a2045c34947218e42048c08a816d1bd617ac2f28af115fa030411d8e4f05ee37940ee82e50f8a1d9c16387768f8b37ac578816d15fa0b940b78b0b1c02055c05885e51bd208047458af703d61f144c84e4f9bd605bc5858e0102da2bf411d8af10182048c08a8157016602c405285e51c1a026431887030c4e386455a8031092e2b4406c8137027601dc03a838704020e047458b0515ee151c2cc43739bd62bc405980a50056034406c8385001e2b445828373028a01da70ccdeb15e23a2408d8ad09c1b01940308af71c0f084c55a4e0187760efc582830f16051c860b6828d0e4137ee0b687209bcb2e041468af88cab08d40c680650c6e195404c81cd0a0215a42bd8ddf17a537662f282451cbd370600780991c0e18225a4c5e516922db40368e0c9b2f035c6cb45798d0e1a2c37986c90ca618e40e680990a020f0c2bc8dde9b2b36545944211832a08426cbc04f02e6042a6cac2a916f91a86027810c8d1b1a343504ba785da09b2109c0690bca084c0fd4b91848e15da5bfce4b01312cfe0ca81b485b3179416c49a580da04d2108c5e500da08440fe44978226))) (q (ReplayFast.packedGroup 6 0xefc5e981731bfe2d0a404c38516ed20160d183e48f8b385c5cc42d18322063c2ad8d8c852308dc154800d06f207ca101c00504062c6400080b3016202ac0528b3105222e2c0b9811715f10a462368b87070a00b40e74203816602c42bb820284bb079c1ac8e4284070974000860b166a080c00089a50c16097c12e80051c5e055c2f585e5168615e404c863516222cbc17b86f3055226444c6869d0a8e0a42101c25d16860014000825d0c16269412f8b351c5e055c74c8b2f0a8e15e404c86350de61a74148820316210a462bc80b3014a159c59d830f070a2ce417d8309067e0d4c59b42038552097400089a50bda17941688b2b0446080c437428b85220a2c6c64777861e2f0a16cc425020d09762f58001016602c42bb860b05ee26942f2825d05b2277c4c789d903d62df45b885f70ebf2dec333c1731ce10b664d285e505ca095c3338b7084bb00044d280b3016215dc305825f0bd60bdc00281570bda097417282d9163a01c409f8151044a1ee212ece2f0bca09744ef898f13b215ac6ca8baa85b302cc1728bab05b20edc1de83c11d190b6617280050002269471781571bce078c16c46579c922efc1dc8bc48c9b2ea40b98afc8c3b18c404c45999bee2e8a28ac2e50552219a16cc2d11695097e09b823116e1000605980b10aee00020d7ce2f162e0634317417d87760efc70e410d971a14545c2405787760efc5d1830f1741000616c81710002002e005823d047e2d6a005cb6b04762eaa000c59905b205c412f800502ae02c405285e500ae2dac5948b4317562f4c6ef8063013218c438186230c9a00045be81ff03f606140ca820116a6076401a862f00ba06bc08f8529173a2f3c30e8bd480030014594806302ae377c04c86330e0a196432080b3013e0294154818d03da08046f1812d001600042368bc5061e0e041c28bbf070e0c247268bb5159e0d4c6fb8e091799015e2cc82d902e2097c002805716d22ea4593810d16f60aa40be83bd0782186630c8bc282fb04345bd818d000a2c9c03181570166029404c86330c6a1c1437986590d3a07cc2a38bc3061e0e145de82fb0612142c3e28bb2821b0014593806302ae02cc05880ab014a17940ff802d030a06541c28b51178607641de862f0a02142c1a38bbc80af166416c81570786043402b865700c6026431a86f30d3a05f43af846d16c51d7e05887770ebe07740ec8b488eef02c405285e5030a07fc70d475f8786055c03181710c5e142c3bb875f0ad91dde28080b3016202ac05285e517422dc40ff802d06991d7e3af82e51c511d7e03183c3174e38a232bc5eb05b205c417b83c3000a055c58a8b1d16222c642fb81dd05ca1ddc5d3405785b205c408683c3000a055c0328057162a2c745888b1903ba0b945d3410d878616640028157016602940868115162a195c7178b171d0202642a3830f070a18d472a8b2105f60c243798b1f0d3a1f1232bc00502ae02cc05880ab014a17940ff8213042200b40c28ab7162601840ec862f0a02142c1a38b20821b0b6405880ab014a179402b8657165e07fc014810c8caf0f0c2cc815700c6026431a86f30d3a015c0be86310e06189c05880a50bca11b45bb81fb042608045a38ac882fb02cc05880a50bca0db41c2802d05f60c240ff8b7316aa1a4c73a4057878616640ab8063013218dc37186890c6a1bcc329869d0c621c0c31382d902e202cc05285970b1e195c1878381070a14941c382fb02fa0c241ed8df70ebe1d9c02b8ac7027e39ba3b3c06316ba2af401b813f00ed015e031850b1c760cfc02b83531c9a2b123afcb2d16722cdc349c50b0f8905f605280b305b205c41e1815700c6026431b86e30d12195c1c282fb061e18d4379869d02fa2cb459e8b3906aa38da0bec25f05b217ac26380a5016605c41e1815700c6026431b86e30d12195c1c08387061e18c438186a90c4e179434985f705520b3c4d989ab02fa12b4737850b16c91a4e5d28ba1095a0d541ef465782ae195c32ec46d1745195e2f285f705520b4c4db846d08d611942a2854116c62ac4147c28f051236322ccc25f000a030405d80c516222d0455c8b3d1bee15b62368b3a85b3097c16c800502ae02c405285e515de2bd458580630ada38042cc8af703fe00b40ca8af303b23834587823d0cae18bc06180bb1c0e2be232bc0b301561404285834d160518be6f781c88b330b6405980b10b320b6457a823504be2c2c700800515de20140028aef00c6055c05980a5061e0e1458182fb0612142c5808353067e1a74379863501320304578425f85b200142f2817502e62bf45778af504be07740ec8af915e6084457b82a91c1a2c3c31781c31266159c497462f85b205cc57a825f03ba2be4706800515de05d457e81d915e6084457b82a90ada018c11d8af10182055c3178b0f0b2e163c2f281f3135e19642928705061e18cc58283bd013118be0b982d915ea097c0ee8af91c1a0014577817515fa0764579821115ee0aa42f289b10b2e163c58785250a8e0c3c582425f85b205cc57a817515fa2bc405980b104be3a642cc856d000a2bbc031823b0182055c31786570d9218e404c8377078239e4582462f847617940e382bd0586204212fc2d902e62bd42b6800515de018c0ba8afd04762bc40608157016602c412f81c90a0218bc2bd8af9161e142c581830f160a) (q (ReplayFast.packedGroup 6 0x22e09d85ed04020dcc042808b008e0e921b9cbc1076a17b42f283a9159201cc4cf849107bd0dbe236816300c604ac30682ff86de39d2095c5e517822ddc1da806d026a07fc17f8185032a166202bc1290256015c1b982530c762ea21b9c0010bca18ec1708ba880af049c09480630af20dcc1ed86690456091c129824d01f62dc402b8b81017600c41028b7f00e9199e01080b686e715e403185ed0cce01bc1e88381070a0e1c17d8309075a01c4334822b04a603ec1b9865c8cd3184c333c57908da00042f28ba30c9b094c170457988da17941548579003e006c01080ad015e07fc404463b80c617941548b7b00da04d4126860d03fe2da45e18185032a08ec5a881d9006a18ec7418bc88c7703141d8862f01321404319857b0e0a0f543048e731779184e1e885768af311b409480630bca0aa42bc817700da04d412681ff030a06543068bb70b320f1c2bb460d8bca01b412681ff005a0f441c24599976e2f045b18b4f07aa03141da823b03b215ec280862e8af30aa4094836f877e11b4031836f07b60f2c2bc8b77165e02440378381018200c41c38e4d045615da2bcc3cb0adb09342bb436f877e11b403180010bda179417f806f07a20e041c28387005a0bec18483ad00e20dbc28e8091049a07fa28ec06306e703141aa8e0886df17941158231016e07fc0658b6c85ff179459d8b77178203040368135049a07fc1aa8b63032a08ec5a780418132076401a80058c6a189402e4001816202cc0028041017603140008ab7164a37dc2bb898c85a32f4c2128b0e84cb2b346fb8bc884072b3c6fb8bcc83df2f145e185f7131d03ee5d48ba5158611b42cc409196f62afc5bc846d1bee2dda000c0410186030459880011c2e2cca000c041018202ec55c80c5167a37dc59d8001134a2cbc7068b430a8e179459a809105520bfc59b8371073e266a048c041018202ec55c80c5167a37dc59d8001134a2cbc7068b430a8e030c5988091000a38bc59a856d05522d040b98af101aa03ec5958193043638b207dc0350312184c0f940418002001405980b101f60104590830f06e626320eace1716dd055e31d8098812f11fc15485e50a8e11b42378291136e07c40f9837b156617d4168404181f6000405980b103aa05d40b98157008207bc18783730406045c04b4203961e0ef458241ef82e614720abc157046e08e45d083731755055e4d28b7116ea0dcc4994041808207540b9817501f6001400089a51c5e055c05980b1013218cc38286410cb207bc187837304060994096800901aa07cc7188b0e84cb07541018175091a0aa43264203800226943338b2e83df2c0c5ba8ba101aa2b4a020c2651c1a010404bc5791685010600089a501f619a404b8125024e04ec10180051c5e02cc04f80ab027a04fc02083b7077a0e645738ac9176e07bc6f08b4f040200d40c481ed0cb61bcc3068e3c808304fc04b8125024e17946ee8de3159e0ec41bb836f0402086c5e6899b03e22d4c020865b0de61832334ce75077a2df2132c1d502e605d400089a504ca19a44998b488cd307540b98265024e04ec07d8203000a00044d28e2f02ae027c05280990c661c1432c86a30cd21a04187875f1686397c59d82910a8e0dec0f8838700e608040458ab88ebf049c09d81730406001400089a51c5e04f409f811715a22ad40f78ac48d0304ec59c813d027e2b9456381ef1bc221bc5a64669800226945a3426581f6000405980b106e609920eac1d50cd21a04585466983aa11b428e830f1cf62cea28ec0fb04cb39dc59c41d5800203ec28e89a502ee0014717815702e219741548237013219a431987050c821964706812d001207b40f9820104ca2ef45e9830f03a909960028001134a38bc0ab80990c6e1b8c34480fb0406027c058846d1bba17dc13282ce8a3b02cc05885770caa2ef428e87768cd304ec00089a501f605dc0b8865d046e0aa40028e2f02ae026431986370e0a1b8c32c86891c1a19a45de8bd316820c3c09e813f17862bac56685471bc208040f846698cba08dc154846d1bba17dc167817916720c3c2b6465d97422ea4187865c82ef19a473a40fb800a00044d28e2f02ae383443380fb16522c5c5848239013103ee07d875f10ce38340028001134a38bc0ab8b01013205dc0ba8b4996e208e45d541778002269400281771bf208e45a3ce71165d2c063af8b01091a05d4326ce5f022e1932580c0fb040600140bb8e171666045c07d8867000202cc05880ab014a2c2c2368b05070a24bc1848b0081f71d7c07d81710c9a19740028001134a38bc43381570ebe38345d58b710472026405980b1015602941c2892f06122e7a584c8671c1a000400280b3016202ac052898d070a24bc1848b1e95fb106422f4af3870e0e0256ac38707bd2b1657b8ab515e63784437c1891c9d1d7e00089a510de2b143af8b76958b3834437898d000a00044d28e2f10ce055c49980990c661c1432c82a915aa07b41008ac495ab000405880ab030a073a562c203134f027c058826883a714040e9426585c609924c8c01703a1263e2f289a708da1094582498d800226940028937822a3a04594466780022694333475f800226945978005162e11b43af4933846e2b52437c0b3014a0e14016886e925f18d4379869d05f600b41a98721067d21be00080b10156073a433ce0d0782) (ReplayFast.packedGroup 6 0xb411585e5051e09040fe807b0a07030c06280d58d0237dc5c4407b8402001402b830f00de0e1418483810caa058c03185e5013218c43818623054e17dc23583db1bee26e403180990c621c0c313806f07020e1c093807b1cde2af428580d488d717b42f283ad010615043f042a796d62efc5c78bb503ba00dc1a9805c851f015c03781ef016a0e1417d8381070e08ac002817716fa147414780bb012107be02b806f000a19540b1806306de07bc02889a502ee24cc04c82a706fe0f145b9892f07090a9e235846d134a2df42fb85e5137226945bc83550caa018c0b18933013218e436486e50c621c0c3548b7d0bee2ab415385710a06141c2c486ef0dce1b8455083e10aa615321b7c06f0002179405c80c30176031404881ff003e02dc1e28b8904262b2a0f7c0050576002c02b830f00de19540b180630bca026431887030c4e07bc2fb828f03f607fc0168195070a0e0c1e2836f0a83049c4dc4515806201e21b7c3870402026431887030c4e01ec1a780830fc10d3e5658abd158e2aec1aa850b03b2390a147c5f7000a195403181630576002c04c86390d921b940bb8b550517142c2b841ef80de018c00085e516fa07ec0ff8201005a06541c18b53070e0d3c01a8079159d015e23680050caa058c0318bc500ae07bc5d1824f048a15bc43341ef88da07bc5bb8057045602b40028bc515621194235865502c6018c00085e5055217dc4db85410a8a0a3c1218b870186026431b86e30d120b4c1458514851f00142368bc50bee07bc5bb82a900ae08ac056865502c6018c0008b63031a0a3c04c836f051a14560878e2286df0b4c34386f30ca601640e3428f88da2d8c2fb85e5055226dc2a285411562119423581630c6e1b8c344828f05a507be002865500c6058c02b822b08da09045c380c3014e04d45e2824b174617dc05a80ad01aa14041a58e5a81ab026431c86c90dca15c202bc36f000a11b45e280010bca015c0f7851501a915be0608b3a8a2b2ddc2f282a90bee1dcc3b880b7019e14520f7c00508da015c5bb836f0002179406a83c7176e02bc154810f03dd0d1e051826c80af00142368bc50caa058c031856f00ae0d1a2b7c0c301762e1c1098ac886df00142368bc508ca11ac32a816300c62f04062836f0ade2ddc3128ba3049e0914433cb63170e196e0ee86068adf195403181631782031411580990c721b2437280a7178a2ac42f2824b026a09045d18b63170e17dc0ee856f137215c46f382a70a1214142aa8d8c86df11b45e080c5000a2f1432a816300c600042f2865b068e2ddc1b780d4901317dc4dc4777895a26aa1a3c5e500da04d40ff8b63003e00b40c28195047a2d3c0ec862f0a020d1c72d465b88da2f040628005000217941ec833700ae2ddc31282e10cb91896236836f978a0aa4045c5f70bca26e202bc0af015200142368bc50caa058c03180010bca04d40ff8b63005206140ca823d169e02640ec86350de6194c0e3810905c2388c1468ba2800b018c02b808b06de01bc18783d10c1a0e145de8b7b06122ecc01b8353000a2f246fb8acd0176184c115824704a22e2c5b48205031a07740f6805d0c4a196a002c063018a0ecc2bb822b048e09441298b8b16d22ea40ee816100090dbe045805700c62f0c1b783cb0eee08ac123825104a609345c58b6917522dec061818d03ba058440483771d2d20261e582fe8eef3a0c1b743b181860ee412e436f81162f0c0318bc9018a0ec41b780b50456091c1288253049a2e2c5b48ba916f607740c6816105fd0dbe1b785768ebf0ec4180872186aa0cfa1b7c08b17862f241b78ba9076b00046fe436f81160f545de8355060202a41d880c500c605840208b7b046e026431a86f30d3a0cfc095c5010ae901062f2813503fe2da40ca823b00822d42045c12b07b6022c1268251048e08ac05a80a708da058c02b8063076a0c3c1c08df7072a0e1417d849b0d0215cc280860f16c20dbc5c2460f877e183c3344681818602ec56046698d3a194c19f835316ba2e0c0c681dd0391126e236816300c602445b68e7516aa2dcc05d8031077e077433443b5849a0944123822b016a2ddc5c38b6301860dbe0ee818d0bca15cc280862f093626e2095c08b04a608ac05a80a708da04ac32e8ba3174a0e041c2838705f61472095c08b04a2091c11580b5014e11b40b1806302560dbc1878381070a0e1c17d83091d260ed2334c353000b001404c43b582c6018c1da8b6517122eec5d781dd01860efc31dc3531c850ed60b18063018a0ed428e8b61170a06342bcc1dd0c5d0dbe5e08b8716c603141da818d03ba0bfe749862e8257022c12680ad08da058c17f408b8aee022c23680010bca0f4406ac2e11745022e7418613025608dc2bc846d02c6015c0318e231782035406283b5013218c431986350e061c1437986a90c82196434e812d0aee2f041da80c5015202bc05183d5176e0d541b9808b03d904ae236816300c604ac1b7806f07a200841c245799d0615e228acb8716ee0aec2f585ed0bca033459d82f71592089410285148af3013c02b836f046e184c2bc85768b330ed4062835507ca123c1a0457980c611b45e080c502c60ed404c86350de61a7431987050cb2190431887030d52013c00080a901460f545db835506e607b4045812d01a2042a1b9c185001a063419f872116c5)))) (q (q (ReplayFast.packedGroup 6 0xc3c5de83c1013218d43798653012e07345c5800d009b17944dc85671369003604c86350de61a7431987050cb2390c19f825d03c6003417e8bd116a207b45d9819309e6013410081b8839b0c3c1018bd3177a0f0411c80990c621c0c31a86f30d3a194c04b80510d52000412182d3179207340e98720839b01bc17d8383070e0f8204bcbd304722ef400085970b1e17945b48525031a142c0e6876b051a043c5854041800a015c5e9807b061e2ef41e0806f00c62dec09a8b69047a142c109809717520584020421380ae2dec03d80c306de09045c5404180de04d45b48203061e2ef40208e43041307745c54203861e2ef41a9835517660dfc5e44041861e2ef40378001048201041698355179101ee02b807b01822d020f7c50b135d0356120821280f7001402b8bd317860ef403d8ba9012e2dec2a380d5024b2da43e2860a81ab001402b8bd300c6048c2f287c51716077441f8607093a203204bc0010bca385203dc00500ae2f4c1de806302c208fc04c86330e0a190432c86a300f626945bd85470552025c0f98009025901ee002805717a60ef40318161047e026431987050cb22da403d8b7b0a8e0aa40c681f280f7015c5b4800517a60ef40318161047e0264233846f00f62e2c0ee80d481f717046c640d580da08fc04c86350de6194c55985e51bce08040fe8185032a18bc0e38b510a12141414482091b1901ee03686330e0a182431887030c4e015c03185e50482084c0fd81ff159a08040c2803100bf145403a837100b304940074057800a000402b807b00be016406a80c10176031407d824f054e182a06ac07b000a015c02f805902ee08e4037865502c6018c04c86310c6a1c0c37986270d521a7406a860b170219740458ba503de03ea06ac0050caa018c0b1807b00ae017c02c81770472026431a86f30d3a18c438186a90002090c16980d504060004169830f0bd6179428e808b092d0a2e1aa806f05150356000824305a6018c0b18239024e0354101cba51c2e2e5a06ac243013218c43818647061e00041a78091813218c438186a90c6a1bcc34e808b80de0d541f283e1091e0e1c19e82fb070501660b1806305520164121850300b2090c0454059812202ec06282030bee179402c8810812308dc0f480d50117022c048428b8e420d0417d848f15aa0e0a048c655046e026431a86f30d3a18c438186a90c4e0c3c2f28bbf171e0a2c04889b8851701bc1018bcd03df08141e28af30a29035632a80990c6e1b8c34480d50bee0b3c17180510bda09b4065867b044e099a06ac00105a6195404c86370dc61a2431a86f30d3a18c438186a900a20c3c5df8bcd01220b3c17181d3013218d4379869d00de1c8417d83470709017e03d8057000a0a2c0f7805f018602ec06280fb048a035202fc00500ae01ec14581ef02ee01bc05a838506120bec115830f0caa058c03180990c6a1bcc34e8399048a0a3c307850b00bd0e6600281770cba2d6c3498b9e83df01bc05a838506120bec115858f061e165c292865502c6018c2f282a903de026405d80c50732080c2fb89b30a16395a0f7c22b02c6179440486370dc61a2431a86f30d3a163c2cb85250caa2dac5df8bb503de0d4c24c833c8517015c000828b0182030c06280d5054f0b4c59e428b80f6001415381770472015c187806f0caa058c03180990c6218d438186f30c4e0a2c147854108d637dc1bf83c507020e141c382fb0cd2142c3b38b2c8a831954031816302ee08e404c86350de61a7431887030d52150428585988a83017c5ad428f82ee2e845b0865b17090a2e002865500c6058c03d82a702ee08e404c86350de61a7431887030d52163c02b830f0b2e149400085eb0bca0b4c235851d051626cc14784979672131c3bb428f86aa142c24b8b2c8517018c0b182390132049c145828e8a3b0c3c00085e50122126e5d082dd05da2e4a145c6310e06191c000828b069f0d3c2568b38851f00042f28b5b051e0b72145c6390d921b9411c828a85a701bc169446b800217941708ba4869f17945d082dd05c6060c59c42a7800a015c03d816300c617941548809054d0c8618480cb07590a9e15380bb018a080a153cb6b031a08dc2c7830f0b2e14940378655013218c431986350c6e1c0c38286f30dc6188c35486590d3a1a240f68321171e0a9c1028309159e0e6c1c14321861e2efc0378655000207bc0488bcd05a70f140678667070902461aa809083df17944d982d303862042048c06f0932124419e83df05f60e1c1c1407b8002179403d8091134a38445b84091800a01ec0bb805700de19540b18063012207bc05a822b049609041c2865d16b62e04184850b0186077431d8b9e83df0244002807b02ee015c00085e506de07bc0058233047a0b745ab828f85da2d620f7c06f0bca07fc0168383070e0e141e2819503f608042c7830f0b2e149432a816300c6026431887030c4e1aa428a834f0736020c23584910fba0f8c5b2850b177505de6fc8baa812301ec5b883b5000a2df45aa823d00f62dc40bb805700de02d41228381070a0e1c17d83090a3a126a03dc05700de001432a816300c617b40f780b504560e041c28387005a006417d830900f62694121817716e62db428e803706a6030c048809900e218c411287030c4e1a6403c83211cba137c0dc407b80ae01bc0f780b5070a) (q (ReplayFast.packedGroup 6 0x165c2c783d307ae05dc0268ba100ae2e143058b610a4a077441c883d0ace210a02bc001016a1794006800507a6126c026c00d000a0f5c0bb83d30792165c2c7804d174a015c5c4860b16ca149428581dd1071015e00080b50bca003400283c9009a2e9416e82ed172d0136006800507ae05dc1e783af091a018c2f28355009a08e402c80570c162e8c55784670a8e26d45508129013218c431a87030de61aa434e83e10ebe0e242838e5280af00141eb83c900b200340bb804d04720d541e783d3075e018c09185970b1e179429280730a8e015c04c8129136901ce0008b8716c6396c0ee8e3e80b3003400283cf00b22e8c70b8b9480b30164006800507ae05dc02685e500e501661d78063001a00141eb8177009a08e4094809900af18c438186a90269013600283d7001a015c02689a50c162dc2026c00507ae015c1aa800d02ee0f3c1e983af016a02a409185970b1e1794292805903f6080403b8129009a04262f289b080ef01dc03181cd170e2d8c046c1dd1bcd01de119823d16ad01665b68b5503ba142c7224057801a015c4d281d516e1015e006800507ae05dc1e783d307920ebc03185970b1e149402b808d00ee016406a8b55047a0424731869e80b301640ac8ab880ef17b4038838b075201da046c5e5039501de2f2899b133e159c4cc4057801a00141d780b500c600042f28129024e01dc02b805901aa2dc416e82ed16dd0166006800507ae05dc1e783af157e016455e4077801a00141eb8177079e0ebc5bb8b6300b308f402c405780620e2c03b86290e0a1aac02b400d800a000400680c1011a0b6c59c408d801a030405d80c5157201a40618b3102c20aa405c8001011a063c0c48df71679063e0288243016d023600283cf0119062619b85970b1e17945c8852516762d0c596854703dd058659780d51571049656580d516f1023600680c50176030c00285e5079201ec5e08b89159603545bc82a900e7151c4da400d800a00047058005000200341d784a8801b003411b8161000a018c00080990c661c1432086590d46023409280730411049604680050002043c254410d8a0218bc0ee81e10219043e1e983d7177d023600280010952003411b806302c2026431987050c821964351810f00e62ac409280510c6a1bcc34e86310e061aa41548005091a02d41e48bc106aa0dcc0f9804d067e0f841818d9280e70aa411b816100c6179423784670522151c1bd81f30ede07c44db83870ab600240c48191031e08042fa812d027601cc6c68aa7155201140464125821e159419b800d046e018c0b080990c661c1435186590552165c2c785e50a4a04940e5ce5b136104962b2858f066e165c29282a9046e018c2f2846f08ce0a442a3837b03e626bc0f8855b031a06440c7850715563632087c005024a043c5e283d7034709442bb410f800a0004101810e824b068c006823700c6058404c86350de6194c31987050cb20aa4002848d0bca04945b18b87031a07740f981ed1c76155426885490a1a1b7438587190bf220420d1c0050346090c0878e7f1789043e028800d046e018c0b080990c6a1bcc34e86330e0a196431887030d520aa400280010bca043c3af80570a020e1c1ba838b13221dbc0f884a90402028c1eb8089159d068e0028125178a0f5c5c84125801a08dc0318161013218cc38286590c621c0c35482a9000a043c000805706ea07cc254818d07ae2daa087c001095201ee1e483d71799015e1aa81a307bd0036002800d0002382a006c0050002003403d8057047e058400280630002026431887030d52043c4d28125134a072c00084a883970f245bc813586aa2012087c057047e0584002813500b2043c0e5420985b62eda0e5c00502c2018c0e5800105b62d820e5c23f01320004101806d000217940fd820105b618c43818665047e2e140ee825a821f01b411f806302c2026431a86f30ca600042f28337039a2d8c72d8b8703ba07240e58185051a07fc58280ad021d0736031809900020c0402f8b57039a080e05a84a8839b01b431987050c1218c4381862300c617940ff8017005206140ca8b45006a078c007805d01a60d5c1a98ad716ce37545ae405f80da026431a86f30d3a00042f2850b0ebe12a405a83c903fe2e240c2857880b301b40318099000a00042f28241042203540fd81ff0402061402c82db176e18cc38286090c621c0c3138063169a2b1c01a805e80b3018c04c86330e0a182431887030c4e073401a81d316c62af4180805883a7142c0ec862e839b18cc38286090c621c0c3138063169e2aec180803100b3016403a4135847e018c0b080990c6a1bcc34e800116ee2d54084812585b62dd2084c0010a161d7c5bc8097879212a202bc005001a000402b807b85b6195a02bcb7d00da04d45b582bb001605840318001013218c4381862300ae2e3c0ee807b05b62efa03dc00100f60d5c1aa8bcf179a0f2425c84a480f701b400085e500ba00c401a84a9159e2d4c05a821680af18d4379865316fa01b409a8b6b0576002c00085e5161a09040ec818703fe071c00f8029051a04245874041846208ec5ab400d80020f5c2544005800a015c03d830f177a010404b800d175204940ac8b40824b2f4c09282390782018c0c687c50a160824317400d812e018c0b082a90019025e05d80c504c900365e982390406) (ReplayFast.packedGroup 6 0x3400085e501520f5406a8deb02720364119800d0bca02d4054800101aa04e401481ff026e03646f5800507ae05a41e580af024a07442808517031104de09b825f16d906261478bcb16f22f045c48065076104962f280a90002003406a813901b237ac1e58129024a07c2094c217160d04961d7800d008200141eb8169079604a405a81d481ab00141eb8169079604a41ea83af016a2c645918b25164208c40ea400d800a00042f2800d163a3a8c0358202801b049400085ed01aa00344d28243031207ec08783db00de0e041c28321031d003606a80050002179400681cd00de0c3c1c28b21005604e20e6c00d024a035400081cd031212a41208deb03da07cc30c8b63160a17dc146898883e717940358001027203646f58005022a151c09541ed8bca01ac000813901b237ac15341cd800a00045908b29162a043c10882db16262c9c0ec85f71085003606a80010952163c0928597066e149400580d5000a00040b4800d06da01bc1c2802b05f60c246e68b1f16522c9c72a8353078217dc19f879b0d3a1bcc31a8099017604a46fb8ab6801b163c0928597066e149400580d5000a04540008657001a07346f581890482061403281f30a8e396c5e18b050bee07b20f9c5e500d6000409c80d11bd600140b48b0f05a22dac146810701822d0a0e6c58f0b2e0cdc292800500022c945948b15164e043c06785f70a1601b41208799016d003609283370cae00140b4800b01aa045400085e5018a07340358deb0272062406c8241030a091c03280990c6a1bcc34e800d054e109471841cd818a0cdc32b800516522c54591850b039906262f281f2821f001449b40d5821e035405a80af024a26940c481fb800a04540008b2516520b4c74040d5800a043c03d80b50152049400085e501aa07ec6f58139005203640ff82d9061e0b4c5dd41fb964a0f1c590407b816a02a40028115000217941e4807b079e2c945e081390a8e00a40ff8b7881ab163c0928597066e149408780b5000a000406a82d3179a2c945b28bc90a1637ac2fb8b0703db109453940d5800a05a4092800b016a02a400085e501aa37ac09c802901b2074e0ff82d8830b163c2cb83370a4a2dec145828881ab0ebc05a80a9000a04542f28b29162a2c8c7408067042203540ff8b13156e061405d81d2821f02bc0548125000a00042f28265021e05a40f689a5126608240fd41ed800a09940878169024a002c16e410f816a02a400281150002043c16d83cf03da151c5db42dd816a02a400085e503f637ac09c802901b207fc16c830f046708cc58142d9800a045409582a70a8e07c20fdc0c5075e02d40548005022a17945908b29061e3a04591821101aa07ec0338b13156e080404c80350716392c03c4265824a099404880af031317940548001041102462f280b50152000409c802903fe03646f58005022a02441e7818902ca2c3c58282cf8a8e2bda0c4c933000a0454147828b0312142c153cb0f0523044c576428f818a0ebc0e681f183e22c12048cdeb066e179405a80a9000204e401481ff01b20f6c1d7800502d20f6404882479616044c575409192660314123828b00ca0242145cb7d0a162d52123c3370b1e165c2928933018a0a24032824685132df45aa8af70bee0a344bf4265818a0ebc0028115165208fc13289a51c5e3a041e7816901222c9a132c005165208fc1aa80c5075e045458a850b04ca3a041e7825c84cb001410880d516262adc0ec869a84bb00145948b150a160cdc2c785970a4a08fc06283db075e05a41ec8b270bee1e6c123c0990c6218d438186f30d521a741454239964237ac09c8b0301b208ce0898ae4825704ac57b4125824a084e0028918840704e406c867e83e701ac7028139003a03640f980b6824b091c3f88129024a15da094c0c1018a2cf2092c00507ae05a41ea83d1075e02bc0548125046e1fc412380010bca04a41098203164a37ac09c8b0701b2085e0898ae88427001400085e51642082609c802915f5080e00280010bca07545918deb02722c1406c81f182262b9a094c12500ca08dc00283d702d20ebc04c86330e0a18241ea83d101521fc4123820303e204a45e0420380ca001408a80010bca2c845b08bb7027206341bc80d101b2003c0198ae483e300141eb816907a20ebc05480010bca07545918bc316c637ac09c8b0501a20a3416c41258fe204944d281f083e7032c0aa41f1800a2c5c0f7cdeb15ee1794035800102720364095c11315b104965c88125048e001405483d107ae0f540f881ed03de05a411d8128824b02ec06281248253019c1d78247000a026431a86f30d3a07545928129025637ac71c8b0683db001400085e5164207b45ba41f1800a00042f28b1503da2d520f7c005000217945918b7703db38cc09c416982ca05a45858deb164d075609581cd80ce1a7c3af41cb816a0b820c8c253076906267328b6a82ef06140fe82011bcd05860868572826b2e2c2128af882530f5c1e58bc8817300041228dfc80af01b412080b6809b01bc1c0400d86aa0032001c0990c621c0c311805d000618ba006c337067a0d0417d830100b2396c5e2400580020014006804d0172030406180bb018a2cd45988ab9048a01a459e83c900ad01de7108176809b0014000804d095101ce12282a680b301bc1c240579bb602da026c00d000a))) (q (q (ReplayFast.packedGroup 6 0x21e0348086810b01a4042410b809e042a0b0c5ad09ed04e62d684fe826f16b427d41358b5a13f2099c5af084104ae2d7841a825316bc20f41258b56178208ac5ab0bc5043e2f282b6821b1794159410980d635ea06ac06b0265034602983488173014c1a54099841a025633880918dce198a047c053069902362ee845c81171b24345407b99ee0a34642407780c202fc103803b00e901ce0d58d8a80cb064c1288e2680bf027c05184a880bb11bc2338d8c8067081c05f8de8801b033c1e380b680170fe46c94005819e0f2405b400396fe01e2000c5e50002000c708800300021794006806f000a04e401581cb070900160018005000217940058e15162d002e005800516322c540ee800d061e2c841b68033012a023c0498003022a165c2c7805d1bf2149472a880b0fde38ec70786151bee0d54592405d8006094c309400d800600042f2800d00d604e40148e2b001a37ac001805d1bf200cc00281151cc6151c41b405d8322000a006c0030002179470a80030002179400640338006017402f80330002389202fc0030002030406280730d5900ce02e806f00021794019813900560e1405a807680670174005830f000600142cb858f162a2c8458c81dd045e00cc6fc85250782142c0d787431c25017600180010bca3844001805d00be3764356405f81820014588405d800600042f2805d04560b8202ec0030002179402e806b027200a471580650016000c00281150bca01ec6fc805f07820ef431e85690ad639d40ee881103d6367a03dc065075e38840014065800601dc125807b00ca019c5bb407b800a0454005800300ba01dc125825300be37e40f785470cb62d8a03bc5e500020b84001405d8016000c15d800516322c8c58a805d075e0ef403b405d83ba00145918067000600042f28e13001b1934087400b8172000a003c24505c1000e109800d000a0004005800300a2269409b8041000e0c3c037836d000a00042f2805d1bba387c5908e75018604e4032802b070a0e0c1d783c5079e0e1c04c8bbb0c3218c42fb870314fa1aa424783e280bb01bc00085e500f6017409c86ad005603641c28383075e0f141e78387011602640328af70f122dea045c6310e061aa4094835507c10176002800116322bbc7178b2901860f0404c86310c6a1c0c37986a90d3a017402c82fb06122c7c1a9833d084a12a4593407b800a00046f58b191c5e2ca406183c1013218c431a87030de61aa434e805d00b200ac085405d800a2ca41e08b1901860f141e78b2501162c9a020c3d10345000e00580050002000c003ce0b02d1000e005830f00de001400085e5047200340058041006601bc00085e5000637ac09c802b070a02441e283cf160e2d945e68bc9051a17dc212896a80070104019836d000a2ca458c8b151caa0f0406181dd00ba01641848b1f06a6000c30a80070391017600283c5079e09745924033861e001400083d10c1a016401583091b9a2c7c58c8b21162a2c5c01b83530186077402e86230e06193c74a400b81aa002c4d2810f0bca01ac0008139005600a4019807b176e0144046407b81aa002c4d2810f0bca01ac000813901b200ac0148deb0066001408a89a500f60144148854716ea02360e780b50689002e01980d5001a0014000800b01a237ac046816502d20b6c581408d801a0354019800b01a217940358001027203646f581f101aa002c006803301a2001408a810906ee3a2c2f2806b000204e406c86ad1bd604340c480670119043657c811315b5034600280011652043c58c8b2316422c5403383bd01a20b6c0b440d183ba030c03680050bca026431886350e061bcc332865301a22bbc1468177038d03460ee80c300da1794068802903fa080412d40d18002014c085403381aa00cc4d280d08213001408a8deb00f6179403580010272036474240d1821e17940358001027203646f582d880f70b3c587405f970e2db42a38b8e8067035400680050016017c0198169031e024403d4033801a0354005805f0bca01ac000813901b200a46f5810909520354005800d00be01ac6f585e5000204e406c818901aa0034005805f1bd604942f2806b000204e406886ad066e195c019810d1d160236100808c824b163c19b85970a4a019c5e28b051786396c212878a821b2e1c6f28af9026a019c083403380be37ac35683370cae00cc0c281ed170e01940c68e5b0af104262f280b503a5017e19b858f0b2e149432b80051652043c5918b150a16017c08482cb1539017e2858067000a2c640ee80c300be2c9c2fb883a81ab03540d180d5031e035400084a9001a0354092816100d637ac00085e5027203640c4800d01aa04940b0806b1bd6000435685e50272007406c8577049a00ac020812b04660d340f8818d00ca04341dd824682c30104002800116462c5425480050ada2c5c0c680671632030c0b48b2702fa0582092c0d5034603540928deb031e003435685e500d6000409c80d90aee093401981f0831f001400084a902d100ce18083b900ce01042f2806b000204e406c8deb013218cc31a87050de6182432981ef0066062657a811315ad00ce2f2806b000204e406c80d11bd60634007803315b62b440ee828d1bd9049606a80051646068c0068005163200042548005162a07742bb824d162e06341dc80670462030c0b482fe81ab) (ReplayFast.packedGroup 6 0x7c39c81c30efe170c322877d037606ac0f08c748ccb013c33a86930ec219943bc810319411a5607582a68d2719d431c86650d17014c1aa8d608d13014c02783550d0f3264340c117199919fe16e82808cf717ac14046398c7219d633a878708a21de233ac43d08821dea31cc6390c6e013c334cc9f022e334a19fc33f1a45199e19f8d1e8ccb02bc05584a68cc7321c08b8cba8c7302bc05584a70c71197e32f811702362fea32fcc2702263182327c053185a30cc32786628ca7007400880f68c7318e42ee8051009e194c32f8c7a8ca7014c08b865319ae333c331c3590e71197e029804f194a326c1ac81e10e7118d624086348cbb19b4141465b8ef606043ba4659822e046c601465782061de232ac0ad013a09b2329c051195e078466b464f80a230cc0f08c228c9b1cfc08187348c97157c09c464580a60144320c4d70a4518f602981dd1a2118ee008801f037518e66a38637815e02741f7463587ea18d46d88daa8c6b03ac20f46338b36167c0cf42c5825603da124ccb303ba32c210ac249042a09a2116c22d058918c62da85b712cd18be2f285f28c4b155c31246298b0a0a12313c4cf04b915e62bf85810af1189618d852f04b9188e2d985c88c3b05440a7804301110e4e0e881f9072518662f883ad097e04aa30ac479092211c2107c559034e095c10746138e9a14d43c141258c020492308c1cf1b5a0a02307c6bb0851183624786088c171224074858e8b7f16fc2688d8c8c13040c6444607804a389a2fbc16b096517d610182648bdf0dd46b845ed8506151610987011b6d0896034806d044a08842af85448bd707cc33845e984e6039c14145e384e60a0a2f0c6f70cda068a2efc4cf04b50aa62b782a88b9f0dd423845cb87ee0a3a2b5c0e102a50aa6154856b01ce1ccc02d875a8ad7173c39242a98046004c079856b00da01ac2e587290e561c9c13b82830cd619dc39782770551173e02d872c8b97172c39b805b0ec50aa62e0810305520a522e5c023002603cc2b585cb00d201ac2e781030ed1172e011801301e6172a2e7cbf517ae04fc5fb45cb8ad6029c0128e2704ee01b403585cf050619ac2e582a9051a049c60642a997f20aa45fa45cf80d61d74093810317e9172e13b8e61024e0ab22ccc5c11b69163e1fa8437051d162624181ce8af30a3c2b8c28304261ae22b7c06900d605422b5c0a50046042a287c50f0b4115160098025037514263ce85550ead04f609e8508828316dc2a2413d827a30a40a08be48ad336cc38d45098a12329a286c2130a19151614a85419b6e187c380451d8dfe35d228bc3ef075114562488472856f0adc14a43998732073a1f2c3e504c91436380828a8a13304c0a28be2827b04f409f8bda8a0f011c04445058aaa159c6e745038bde17ac13c84ff8b42067415c43418a160d0227ec5b90bf513ee620835d187913e638a86f489ef362414544eb899e0aca274c47d09cf168c272ca711ae913363428472893b17fc08ac29902290b161028075058a1db20b5c21103a9036e0b580db0215126e24084b10d961b3435886f9054e0a3c1a8857f0b91125e2a582bb08eb07a4086426f81960222133c26f0142099a237c08302a911ae49384678ffe14c448d400585f200142644421899a096a20fc3f508620a3a07cc6010be503d607c801501e91076095841b8b360582209c24b05bd10460668088881f011c1cd830906611036139821305010f9610181d485cf09cc16182e71b42075c14043e18d621b4c12e858304c90f7e13982c305290f4e1948134879b0aec0be43cb83fa07521e3c6cb09610ef618b812a876b124423a43b184061bfc6db43998d660a3a1c5c5b31b6d0e2637b8db6870b03c4094438389b61364017436f88f60dba0dfc1bf05d10e0621a837686f729c42e44379832a06121bbca711b6d0dce36286f91b6d0dc6267854c86df0fdc23b434f809206ea1a6c35306ae34621a5c561075506662d08199005e13640de434984d202d41f64347813e09a21a2c0cf04d1082e034815280f701ec6934095812a082a19fc0cf04d90cf606783ec86430b5c05b4005848a05d4002430d860e0f4c6ce430b89e6177429f4303860e367217fc1bd005a0cca17ec4b907dd0bee0cb81b485bb072c33542cf85de0b3a16cc4f306690b4e066839f01110b46186830b0b410b3e2ed829a8597094c16f42b78cee19aa12cc0bf0076081c030825880670184019400380c2000a15ac5e507990036029800c85671694274412d80c604b203cc06100f101d60308074850b16a414242838b520a0a143c5a9050d0a9e2d384128523169c208428f8b4e103a140c5a905010a2e2d185ca8513168c2e742658b4e103212fc5a509d509762d284e484b7169427342478df61bb2121c6fb0d7d090637d86d483a71c2c0e942398e16197a119c7030c39085e34b869484271a5c33a42118da21b3a104c6d10d8d080e36886b683ff1b4435341fd8da219120fdc6e70dc107e637386a483e71b9c36b41cb8e2e072a0f8c7170db507be371864a835f1c140d741ed8e2617a20eac7110bd1074e38485e883a31c3c2f441cf8e1a17a20e6c6f10b11072e3748588801f184400741af8c12003a0d1c5a91d1d06460368da6811301a4044418f8b5a13e20c4c06f0705061603681f882fb179415a41778b56177a0b4c5af0839)) (q (ReplayFast.packedGroup 6 0xe8c62783010c5630ec0338009845e07740618e4700aa390407e83430012071408341b980020cd431b85dd070e06e461d81c7838e18ae32a82f185e217ca0dcc0bb0062014461c8011003e07741178079000630dc10084f30371108e057809d0cc90f8e1aa82fc835306a41f142fd85fa194c01a4207866a00d4057809d040e12f421183ee896b084c143442380020d9e25f85f2840f00d410386531881081e1aa803500a6194c61f41d98b6a36da01ac0ff03b200d4029804f040e12d431c8367192e346c211862a8c73014c0278686806b076407f80af013a013c00f863906a60d641ab86630cd2301463f8c911946030c0ee868b18e20fb46348035070e0e7c0af807917c119a607f834d0c71198e028804f069a31e231cc053009e18e464c811f18c918e602981190d0118ae0ee873e86c3109439f41d983b2014c02783611a7604646414361809e0d5c33141d981fe07641788654869b10943c6433f97720d745d641d9891a13140ec410186ae04020ecc63703b2081e027835506ae19a20ecc63700a619d43448d5c82030d541ac8d6a81ff076407f8639067e0d8408084c906a60d5c19f8001069a02bc056809d0d460fb2080c36103b203fc31c835306ae0d3419f820702010d3619a8bb0840f0d5c1a98001015e02b404e8051009e007c2f984bd192233ec1a6869d018608bc66383ed1aaa056c1c3856107420ee40c28bef0c56343a080c35706b20d4c1aa800100a2013c0108011003e35ac6818bc71aae327c69085f30d16030c0ee84ef19da0ccc01a83870ac20e8c5f88207020201e21b0c1d901fe18e419f84c90c72013c02983610d0d12f6057809d0d490d861b08053097a199e3338cc28d47361c134466780a6013c08b8c8c8c5700c435144bd813a02bc1f680ff03b218e419f8335073a00042f9433f815a014c301862b067e1aa425e86668d53014c32a8d1b06ce347219fc603015a0d541ab833f097a1954690433f867e35a2315c0af013a0144027801f018618ac1aa835306b20d5c35481dd0d5635646b48ca11ada1a2c1f68cef19aa0e1c1cf803502b601e45f946ab809e12f433446a99a0a12f4681462b80a618ac69d8d3d06ce12f469c462b8bfe180c14d410182021d5219cc4f90ec901e61178187040e000c03c83390c5639b40e446a78a1a178a19ac021002216bc2d683348d4b0e741f646a3840a000a34fc01d0022372c07b45cb88f6172a31cc0ff00a6013c31c835d06a61a7c64b811719951a7e029804f0972326c08b8cce8d3b02bc04e839707d918e60ec863901fd15162a28e9a8ca71064329469b87da1a662ae853e8c7300740088dd500a6013c34c83550c72323234cc699191e045c66246998972324c08b8cc881ff03fc3c9463b8dee19b42f144b580a6014467f836719f90dae1b5836706d2358a1b5cd5d06d6357a0ecc1d905fb014c0278bff022e30b20ecc0af013a0d541ac835703b2316c62b82fd18b9076607f84b50c6e0d4c1aa8c4303b218ec61b41d980a230e40ec8740896b0d4c1ab8355009e12d434c8659185d1a6602784b90c9f301408b8c30896b193c0008c5918aa3114250c4bf09420e742f944a1815e02741f640ff895603fa24dc4cf0aa2096a1d9c4d7031d0b6629f853d09ae04d20e3c0ad013a14fc2af826881fb08bc7528df501fa071a07fc0ff0936149c25083b306ae0b6414486ff042212d4057809d009e0fbc08b8c9e85b30ecc1ab835309360b6425080c5015e0274028801f07de340c6ab868b19da07643a7468b89e60d3a1d9c0c507661284057809d00a61a6a24dc2d9094202bc04e805309361a2c1b583630d321a6e1f78d5c8d330314057809d00a62bf41f78d528d1703141d98053018a11746b1449b818a0d4c1ac8357093611746ad449b86ae0d6416c84a1018a02bc04e8afd07de35aa16cc4a1015e027416c849b06b219961f78c568cb719b4143449b894202bc04e805309350b6625080af013a014c16c849b87de312216cc4a106a60d5c31b8c4305b2126c062853e8937014461c8527018a0ca42798c3703b21d3c39d828909060fc216cc35706a618dc62180511872031416c8c3703b2126a327c021002216bc2d6833515c1193631b863c8c97320408b8cb68c7b34e41a98d2e85b3008400882d889371d3c24d873c8c7713cc31d44a186ce031405780ab08ba12843454639822e330a253c053009e31940898c2c88b716cc2fc43b3889e10e43c743418ac2020c1d6428d8dee09263368280847b06ac0d141bb89de0cca07fc45d018b18e433281bb0492177406280ad013a014c028835519ea1d24136863c818b02ac0dd86650492177431c805300a2013c391865b0ec232e46568c6107660a3406280ff020632d41658cc1047a1a7c1a0424983761994028864d094e045c089845b0eea1d6432784190e72192c143866d0d220bac12a81e70491129e32681bb0cb602bc055804f094e31aa326c64d0c711a4e64e811719a1192e0d081ab034a1df432587528caf11e472941bb8cca06ec2ee863908b61e041aa835d00a6013c6418d2d0226106461f445b88b6199207ec0ff01fa37020ddc639037619361aa8053009e0da402d864d193906ee3b0804f0cae000430085ab015a02740288011003e1ce43498c7d03ce079463b8c6d04d206ec34bc55f0be51a4e3ac804f0022) (ReplayFast.packedGroup 6 0x36242e4474f80960cca25bc6e7039e160425b47498b2216c41e98db7034218ea3a1c1a510591c4e38982fc8e830c5c07081288e7f122c3d6473d91e2122c3de43cd9b8e048c1e6473b8b52103239ccdad0e09163e2c781848e6f16a40e946e188f21b8230dc61b05151cd62a9854889ef154427b86268e5f0fe452545498a9237cc390472d8ab2074a36cc1ad10bd17d62fa86d88e5706b40d587e68dab1b542e4472981d60a3a2c7c4db0b1d1c9e2aa81d48e471c7c390c5670b7217e238ec3f707c90e2613986eb07111c5e0d38d8a876b03ac1da471590ca040c450416784e6059c14046fd839e36b437e47138bd60a1a388c59d05691c3e10b86c287cb169c1f2470d835a1b5e36b8d74851b09cc1468db68ae336dc37b86d30cda0bf42058286845f15c4117470b909a2152381c87f111e154c3814709835a1c161398280896b12d40f6470383a207ec2a446fd835a0a1a378c5510de1152626885670a911bee2aa85531091103620681ec8de71bcc2ac8557110d1bce455855b14611bc62aa8553110915e62f58284876b15e41da46ef9b8a1722376c1a105011ba660f8c35027e2f7a373c5a906ed1b962b384fc8dc70a343b246e184e60fe46c646dd8b76394a36dcd9904b51b5e139828c81bf0c4406f8d9b00b10e561ca83c502560ff402c46d58dee1a0c6b846d18b6a29e2367c5d908b91b360378d73025605a418486c981de00ba363c5b712d51afe29788e68d7316ec24c8e528d6f01641e283ac8d5b29d43068980870b0cac1c243bd885e0ef2355c0d901e51aa60018784837f0b0c0df46a58f461e4c249878c85b30b6409c46a38b6a0cc234fc0e105051a7615d82928d3735d44c0469981d60a0a349c5ab0bfe17ca2e6c0eb0b990dc62a883708bf716f416185fa8d173a6c6e287648d1306740ca818e86e716cc22383730c7112f625e871a8d0f10d422489f68d0310d448443b59b6e1bdc33686b1076919d62c3828e8cd3068418b81348ccf35c453e451f8a6e135c28f40798a6e01e2332cd8f0c71198e24c86628c6b29744c28a79091e18d228fc5c30a3d198e19d8d648cab36b414346538ace280a326c5671505192e2b38a568c7b159c48f463b8cb61bda31cc3f70c29182626780738a6201ca153c4990c11098e22382a68453098c11440f98b5603e2315c2730b7d177627c8db68b1f065409a45759b3a14922b9c63b1ae913ae4928e91120d13760fd871d0bf506fe0df8d74836706cc09a44bd8df21d9225bcdad0505129e2d185a7120512860e986f70ec9108e0e986f70c45107e001875887c71bdc2e443bb888a111c21889f8876b0a3c1b5c58705050d862d98376869b29c414443438b6616dc467433f8c4635d44674335888a111c474433188760dda116c91b0aa2248205fc0bf04590c0623c83b482d705bc0b542fd8aa213aa151c2c31b7909a6240841e821305bc084425d861204a211ac1931c4d08be075858e840f167429142059a8635442a38d0c838f071c54785571471071e2a9855114650406080836a838b11fc6e441b98b420b4426e802e83370ae41704191833606420b5c3cf0949059e0b3816b0f6606ac3db416b834a069c3de41678f4a1ebc0d687a6820f15cc05a857481fb10dc21e804f8886294201ac55704b900461398d8c8007004407e80350006013c1ab80ff823631a2008c0fd006a03fc00880af013a0fbc1aa804f18cd03fe07e8035000603fc1a98107097e013c00085f3097a046c6314107809e0cd457f40ff806a03f4027800301c20d5432c8c6681fb044c00140c388f60fdc13240c18bf236046db40bb89de14fa010c021015e0162046c16b096d00de0da8134806b000c00880e1094d004608d80028013166c0944003806a014c0288001002202ec1ae8363000633d467e8b5f1a02177404684bf01fa17ca001c011006a000c0048037097e000402980c115c617ca060c0010d3d00de31b8009800602ec1b1835d00220004004803500a634e419f8d5f0bba0a8c251845c8007030c05d803706ba004400480ff015e02b404e8053009e007c31e8c830d3a059c1f68d3719720e1c2b083a1077603040c28be91a0e08d4001820504d23442061c0bb06c60044029804f0d2600d407f85dd018603f6057809d0d35030e2f8848d098e117205dc0110012014c333407989ae058202ac6fd05110046004804f06a6192c02d835506a603fc004804f00220d84647401186a60024027801117fa045c6154011806a015425f801106b20d4c000800901fe0d340278c950bba1a6434f405586b20d541a98009006a013c02a8079022e023464a40798c6e331202ac0530c990046004835306aa02bc04e804f00220fb4647401180b60d8407f4009806a008400880090662106407f82fd015e0274027835507da0d346014009806a00740088dd505fa0cd401a800107c6015400483590942315a004c035040e177407f82fd07c60154061842502ce0efc19a805101fa01e405d839f073630e461d8c4f00ce0c0400440bb822e2f6203cc335070e030c2ee80fd017600c40b380510a7e13cc083805b022e308c03c8c20820f045c61240fd8002071a061c001066a013c2508c0280ab0f8c17e80ff009e01542128637180501561f1800101fe0bf41df8207066a00d4028804f06b2108c31b8c031872059c0dc8bdd0736))))) (q (q (q (ReplayFast.packedGroup 6 0x7440fc8329062e29041b5c375071e0f74507431386261d8c22986ad14f90c4e2ae8085075611e42d481cf0df20dac2da831286d71e4404080690aba114c29181610a4e1b1c1bd43378f0a12c20cac19506520cdc167c2cf0aa615544444337832a10741be836b0b5211e40e787070602090c6bf8375066e0ca44f384390652289219bc4910e420ca451f8a37144a16ec1fc85f9084e159419b851e86d7065420e8479062e16a424881ed0e0e084c36085090cca0e4c038815102aa048c070836b08e519961ee8a068a130ca451c437d832a0ca420e837d08f216a4180837506c210ec22789e286fb16cc2d48479039e1be43be8db6832b1074042837d0cca1cd42a785ad0bca17cc1ea80f10a12179c24880c50a46058409a85d9036a04ac13c8197032a0fcc091814d021a11cc1d582bb04120b3c38f85530aaa3a444404735953e155445c47118e22154c2aa888a8e2322d42ad8a3a8ccb0df420e8085092211e42d481ed0e0e07541098d7f0d820844366871106021c841ba8a3f146e135c29b8a25026e23440d081230cc91c4623c85a9039e090c2488a7507f236ac4c046cd8aba36941d583db096212de217812b0266166c2cf814d056a0f4a1bec41d096e179c2a7837c896f12dc20e46c987ba359a25bc49108f216a40f687071ca2084c36082bb08f212dc2c3859f0bd6360a1bec4910b660c4c37b86f50cda1a0c6bf85fd0576161c6c1812302fa167c2ce837c8b0f0fcc2c387928a930dd42a44665856a198613882808bd7048c0be45238b36136c26c86c9025112960d28280883b27f402d883088370584388813887ab04cc09485d908350f462aa88a686cb0fcc09543139b6e0a2c217852708390c46291852107aa36720b5c365071d02160378085079e05ac25280b1816205d46d7425d8b5a1574317404189ae14dc0204085810a0db4187825d06220c4c1d6804d07a2147c45d849111121cd4458431386220974010836d0bd622f443285b70626062401680190d9a10bc3308db686270db42ae832906260584293828b0cc31bdc3418d71114117ae188825d010a22e4430836d0b520c042f5855311110eb62d685e50aba0ca418985f302c217641ca812b02660eb40a687868623021412e85550b520db4330847903da1c1c10986c11ae20c42198c5b706610c46332818906220c2409480e10bc625aa332c55d06520c4c09a81a10e0a25aa330c5550b520db4180c4790e0e1b040e881fb09220c0430a81230b0615fc2a68e5303d21d5a12ec8a7010a155433085a903da084c4b882730cca09723c9c69f02511996139855d06520c4c37681348cc3021433085e5151611f4515855d01f22a244b885eb8bd60c4e2cd83128cc3229c33086648083147c020852284bb0a0c0c480e106220972332c5a90aaa07b430f8213042e2a2c4e9897104e616f416182951d3e0ba2330c55506da199232ac6550cc119962d68a8b08fa28ac2ae83290c5e181403c8a830a9215ae24c8a66810b19940428a850f262962048c5a9039e07446d68091050a0834038856a8f2712043c9479981c2053a3c9c7490b522a3c45981ad039e36b438289808f1f0694382478d8b6e1b9a3c4c273130119960428a850f121e3416786648f1b2a142d685e50aba17cc52c878d0c022a7a3c6caa106da2764248863904121c7c3c5c2a3130119962d4836d08f229643328aa08f130214542836d14b20dcc55047878b36167c18882b50312157409a476f8bca00bc13c81b8859f28e42ad88b2810b0b3c0428a850e921dba3c2c48f14f11dbe2d4836d08f21dba3c1c2810eff19b435e4085810a0ca41848188810b0db4542808508f216a451c88b30ab61dbe3b783f914e916e63828982810b2a142ae836d010a04ac2178a9f154201e42488a99140e29d42dc833b07f235c421383c584861b12042c55d004216bc037859b07fa04d40b0805901460f141d68045010a35cc3178197029a04cc2ec8a9e8d372a3c2978a06859f2a14167869a8da316cc368476f83aa08246b8861514f112de094812b01c210bc25b4749951e1564459469b88f21df42d4869a8d5b16d4373469b951e22cc281c69b0ab229c2189c32902521574010859d09b60c4c3b6805901b202cc1e2876f01a90b3e54282cf031211e4188831306120df6094812b01c210bc1be854f096d0df609a837d02c10b3e2ae8329059e01641888313025204ac09a816101c210bc1bec1a10a4e14a2167c3290aba0f141d6837d014600842d7806f059e04a409580e1008610bc3a4862f010a03bc0a68503005d0b3e194855d078a0eb405a858f150a00842d7806f0b36167c09a8161008a18bc6b98197021a036c16786ac8dc71d94124cd8b0dee1614124463b8b0219ea2f5c273065215741e981610342149c37145298c760a22206c1ad0819108654888b514122a6c4c181ad0ab214a438285eb08411df621d844f13e91dee4a389fb091e040c6394741835a1d023bcc2c31d211dde0d681ab0fd51dd624887208ee706b40d587f48ee311e448b432b81020cac1d6476f80de0e140178309075a0534094476d857205f41258184896f168c25b476388f21d8a3b5c2730bd91da608181ad18dd1d9e2d183768ec711f4517475f8b2a05f23aec3dd09610dee2d1837a8eb7048c3abc2bb021d1d060e78dad04820a143a082b28eab) (q (ReplayFast.packedGroup 6 0xcde527848714550c6627288ca83f31394464416b85020694418416384e619ba09bc4d7026d03962da838081a714142b384d1092d02c62d481cf1b5a1c1401f827303aa082400884d51b26091c6c2816309a6003e069800e80df0104527403988f6145200ec01d00721604020806f016211e40b588f711d2240c49183f706ea03920b5c039003a0104058806f02d611e42c084a703f20c6427288be86330fdc18c80e501860dd4101851d119107fe1fb831907ba039406183750d620eac1e341f98b021394460416b8072007402080b108f2160403784a714e235d446140b180de23bc47188c5122a02c447e4039803a00e2096c44501cb0c641ee8265071e07e435a40b1863216dc0584039808205ac23d803901ca1c442d487071afe0754104836f025a07fc131c4450aed07fe508858f141104b62d48a3b1486255418085bd092209cc02e85430bf1039622380e50a9e0cdc2d981ff025a156c2a9885e83ff0fdc2d482731b6e1bdc33686b10dd60a0406184cb0cd104b64a8855510b103962d481d50422111c3c6871d01ca0c644a38373128503964ab893b084612441ad84b0807301040b5813b086600e2058c3b1018500e623d85a9054a07540ff820304120d7c4b98a2d13fe2a343ca8263150e146413983190b7a364c6c68375072202c40b184d509a600e4072800f825a190c007435f9af211ec2d481d504061e344a589410632030a0b5c51502d60d7c20743f187e236da207c5a90c0a103c22784f313e5181652d8a1d06d6298a207c5a9081e1e344ad836b12bd103e2d484f3143d0d7e1af855b0aa622421afca190aaa21fa0b5c5150b522854528895914a627b4526840f06ea16dc1bb81d5094207fc1af816a8b8b363c2a4458f86ea18e22c0c6fb0f02213a2bbc3190e3915261fb8d828a3328b41318d85150d0dbe22c836f14860dd4551451787ee361228ac47908fa2852285c291056a063a279c361089e27841b589ee86e70dd41b944ad83da084c140858106ed11661fb8514886710cc2a98555110510ce514855b1149103e50a85531499100626d84d90e690eee65b8d2f19e634c46968d35095a142c5414197852215740b0818f064a065c39a409981320a021d4ca590aaa224a19ac55d00320204196845c85df2cfc0da827902190a4e13985b7052500ee6898beb1a1200ec05f42918b3a136c3b640af82fa043c0578279086506562ae85ad0bca16840ca827b1b3601641d480690d6e02ac05682de81ef03dc0a7426387ee2942058ca5108f60a42037c06f11d22454222890280df01bc19a844f11bd01be471844911f9014e05280b0806f01a4037809b0152145a00ec041006e014c00e40af80d6006c3b1407f8902098a029c32d00a601fc3b6813101ed01fe13d80f680a70cb401480f6803b157401b8325065a082c00e8053015e097404282ef021a167413c81b5031d014e3448432803b082c057849f006e0cb4192825d008213b4279808505de053c0aa8051025e01fc207839f003a16542e285130a3204341ec801f0865007627680410a7a0eec39a801d0802014a1ddc02908020652028c051032203f635b810c810b053c06d865e803f007c0cf81f7016d014e2d681950ede366c0288053015a15dc292404f809e0eec22980fd1495013e0278d79010910ce3d18734809f013c522430f80d6029405382df0ec502be302825c813b01ac012876c810b27fc2198a688043027401040378aba00dc12e804108b2157422e8069010201fc042830f0042152439a4021815e00841f783a48a93181401482790d420b1408682ef0cbd0c3e2c780ad03ee1cd2042c59b0b3e100409a8131056900de016801909b200da020c30f065215241f582cf010a127c02089128a930c3c194879287ab241c46483ab07f236aa1d5c48f120d0df6484860d11950c3e1be80850756244c167849f07d6010629183d50a92170c18780408a9323d449088e706ea1b22291c491091e24321eac90911ea2484494891f091e15221d6c9091252239c48f863d0cc50eae2ae825d075a0f546d283ab01e21e1403f812b07de1764057852302c11e8e05681848f3b242474889288f37114c489437d86fa1e4e0428927059e168c489847903a61bdc6be89088f231ffc29a88e68f0f168c1a6437d86fa0e4c3c2c55d0b36167c1fe83d3056a053422e47818ab623ca3b1c17d021e01b435b475780d601b408747358d6e00bc366c1310ed91b1e00187808d6f09e413d802e841701ac10545238aba1364291806908b919be2d4866e8ccb0a0c336866488ef1c1c36088d108ee27041ba89cc8ccb1a446dd45098246053a25bc48f1b25117635b83aa887315bc0b780b0883b16d42db896087271174095437d88ba04ca1b5c375060106562d685e504f2136c2d04085832a02340424337866e154c2aa888c866f22dc2ad8a3c811b2a842aa88ba810b065420e808506521d8c2d4808d066e0ca418b81d103f20dac24783f90872364c4f44337941610e453c408d8b520ca418b81d103aa07e41088337011a0dae1b58329144d0cde1948a3d0cca0cda042c0850ec616a4550831394fa023638386c1039e090c2478d7107f20dd46d58956810b0c4c042855d075612dc23c855d1b4a0f6c2d485e503aa023410886cd091e0df407c8a7e86fb06044e8431395420c4c19487630b52) (ReplayFast.packedGroup 6 0x38415d81e9002e0ad424f801d020e0b141d1839f045a18bc2e88101033a0974106887884bb194c26e82fa833b207443e81a70ef5041e0be876d0572179406880f702a201c401685ab04ae170c059808f020e00a4350814f01c20aec0c881e9093e174c2eb85f307420e8c1be82650776083412e87190da619b4459828709c6065a068c01d03fe007424f817d0576053c3b6802d0b4a164c0ce80d1045a038417785a502fa0aec15c81e902a201c4106826304b90bbe00e849f02fa0aec0a7876d005a16942c9819d01a208b407082b903d205440388265841a22ea116c107045a0eb4132419d8eda0ae40ce8191005a0bbc05980f685f7133c2a542ef8ada15d2010c9d7115e008441a4197832e177a148c6dd14d9099e4eb897b04e61992132c4eb04c711e4310425d9d222272106c1ad0caa083212bc5e509fe1db2117c7490aaa22b20ffc5510e9107c61c283230d6d065e0d587f282d706b433d85de804311e4010412d8cda18fa069cd8f11a1031646882090e4d02c60d68610815f221c38489508157250c43c840d11c9023618e871c80df0fe425b406384e60fe407d40418de21bca01bc90d119e148c6d5402183021c3c0f6401d803a018c02080af004214dc031804100de09742ec8913120224a44908267020e18f447384451a4a214446d82570ffd0086031891300c60104480806f0aba00dc010831709020fdc055844504ca1abc360808d092211640628123032d0236046871c815712042d380630eb2211c47588e5032e155424881230b8901be037806311de0104037806311da169c020803900de02c4031858111f2235424887071afe0a8c460406f80c601044898387007224041c38581015601bc47240b180c60104057c60104ba244c47a85810072239c48080ab888a07fa037c3750b4e0fdc180812d11d5018e020801d00c6180412e8039045e01bc05582cf0b521c1c35d80af0b52073c35987070d7618040b581770b6218d43c480b0815702ac020801d00c6180412e803900de16a42a9870703da1b0410982ef06ea35c431c88a110561e3c4b540ab80820074031860104ba00e4117806f0c0209740558a3d143225442de8273059e02c624883f70b523634729870709960aec360845902461d7c06940ab8c02097416785a90e0e35fc0f885a90c02097416781cf0d661c1c35d85c302ee10bc05880aa845f0074031806f0082180412e80390a6e0b3c2d481d30e3208bc13185a905de0a441b58a0e8523111414842ef86d62982148c3dd0b52074c36584b10aee1244530426394b2098c503422f947207c65208775146d06561ee89f08157284c055894882d710bc05780b187ee1ca2057c95b148e02ae1fc848f1b55018e031806f003a010405780ab016200e426b85c302d616a4167831283270dd4333416b8b520b3c0ea820903a61c640b5830102460dd40698a1a815702bc0378041015600e40c98a61059e0fdc54e85a9032a09cc4c441958b7e26220c9c5a9059e010401c81d30e320c0424883750e42270c151894e815702bc031806f00820cd4055812303e201ac01083170b5211e40e981d50e3208241488a6107ee1c7422289470c562812010c3350aba0084200816082d70c0422c849106ea26fc1518948815f018c057806e81a716a40e786b303da084c1fb80d30be205dc2178799051d034e285818f04e21bb2058c01d0b86191426b855d066a065c0c78161006e04bc192873505de064c1658520815f11e42d480af059e0cda057c041066a02ac09180af08f20ea4046849108b21a1419640ab8aba02aa057c47903aa082452c84591541018e00e80af059e08bc29b806f0b52010409d82a5007207b410980d304e2065403180b11176129442140b18b520b3c0e9871902d616a40f682130cde0bec44488610b7a0fdc05842fb850216a40d283f70922364c41141958b520b3c0ea820905f6065453042fb8b52075410481d30e3214dc148c35f02d7192c4e585fb12b9034e069812301ee027c30e40d3859e0754104816b01a6065628b8a4081a7034c44a416b83aa08241af80d30e060dd443f40f78572104c0be40af803a09742ed85d90aba00dc117853700de010419a80af024605ac2ce8279036a04d419286b70d4a0312057c335003a09742e8855d006e010414882fb026a0c9405780f70b3e1adc31b819481ef03dc3b6416b82d607c62f383a9011a155422c849111620824391416b8b5207c424081d5041205ac45d835f890211620b5c5a904ce0d7c4ef884302d6283a1afc48103aa082422c41f18b5211e444980d394c21c1c0f880d314ad08be11782cf00de16a40208039066f074c19b40f7805203da19bcaa10e321244196c98105462762117c06f0082007412e85db14b2176413388b313b220f4503816b84ae111468a40ad81d608ba037c5a9003a01bc300825d086602b40f68213114e25c4139816a815b0074037860104ba02b2037ca8b00de2a140208a4f0b5228ac1fb856b1b2502b6020833680df2a2c2ae806f066a0cb4055c41b032e0c9405580ad05be02ba196c335003a01bc2d4835f150a15741e881d30e320a4429b82fb0c9a04d419280af057613f454141978aba106c1968037032d01be1af806f150a16a41e881d50412048c54583f70ad611ca1afc47b00dd0cc6461833111f50d6e6bb878d12b9))) (q (ReplayFast.packedGroup 6 0xd6c0fc8063003a0bba1b7c78d10bd0bbe23c82ef1136041c35642ef8b4a1564177435b83f2018c2a8847906be15441ad436b8aa20d6c1afc6ad0f1a216a1adc5a505dd0d4637b86f50d0635fc1e68472866f14244684255899e154412a41f980c6114c03185a5066e213c2ac847903f10d362d985dc866f018c147c55108f20a3a02ac05504b50cd630786f484c706b42ac85a504c60fcc159c1ad0b6e09cc1408671042607cc38082b3077a36da106c129062e067633d82fc81a716940d681cf018b09046d68287050203842c2819d025102460d682730419018e01083250122048c031409188f209942d28091035a034c44f409188f209942d281cf0e720312031c021064a11e413285a5057207a404884cf066a06b44318063113d024613288b50122260a19ac32508f2008413285a5039e36b419a870510c50cd62d281cf1b5a0b72198c351084d08be2a8822e865b168c42a826910c909562988716848f09cc2de8246812b07a415882f704aa025414043258042249a132c5590aa222d2072c26501ca0c4e00e8a8081cb0c4c132801d14aa120419285a301ca2262192c313003a099452a844709020c92072c10701c90c9654785a30aaa139446386ad12c50c4e132801d0603008454a42ef835a12b216ec9270e12261a02ac1f300a909a62db838884cb0994527826905ba0c4c2a8830105dd0c4e4528a6512de06b421a86d6860310742d284cf060206b444b885d086a0fd41c443018ae21014203871285df16940e780e51b5a225c384896085bb0994527890504d210d448885510b4a231423d84e484d300845444265803a041c13284810b4a09a422382dd095a06b4072889c85bb0994134844709021694010801d08d60d32147c5a5063109a613284810b4a008413481cf1b5a0904147843114ee227c0d682a385fa1024143428f8b4a12040108269039e36b4147871d099e13842dc428f8b4a12040e78dad03aa080c1fb828f01c20a8c38281ff035a227a151c509018909a624085a510a6242c4918727091e080c104854904d20a46091879884cf211446c88d70ff211ac2da81a7045d09960108a5f003a041c23c85a506b60cc2117c5c91b12177a062c98310c603144b4422d845a229a010c021003a2a04010822f1509098e139867e84bb16ec1fc8499099a17f2117c021045d095e01486cc845f229c267822d8b4a25c44898a67035a09cc1fc820d8b820b74382410188fa207a068c5c104e60b72040c08102a901764ad8709112100de13986988043008430085ab003a00dc1068491123616a402e8a6b12ee11e41fc822f01a1017600e8021006e083448d86010b5608bc23c85a90202124418081d30e3217e42a1805d14d908365378a93115e24744bd83f9091e11e42aa85a901a3074c35e8daa806f008401b822d08f2169430085ab0c5e153c0e78dad04ae034444d870912c9034624885a50e0e1b040e987190d7a0fe44688d71041a048c02e81e90b0a03446d5885e84af16942d586010c5e153c0e78dad099e0c0402e889d0e12259a117c54f0c5d02460d68273012108b601b80210c0216ac317854f08f216940e981cf0d7a08b41fc848f1b562622116c8a112d606b439c41ff84e617041234193891e29f201bc01d006e11e42d2810703a61c1c35e86c107aa1694267890907f2017430a40378b4a243449285510ee20fe40e986bd006d01be06d86a1005209ec3b64021803a00840378479008227540c9849103fe08b42d4891a845b074c1b58719054625da0ffc041144623c42dd85a91ca60b0c4a64193946a2a4c537891d07f2123c2d48d9280df007401084790b4a010403781ff032612441b581d30e321e2a0c9c4790b4a1c1c3608193116e17bc450419388f2169438386c103da084c0c98925035a1c144c241ff808201bc23c81ff0922169402081d30e320a8c4a9405d88f21c1c36081d30e3216ec74888d1045a01720ffc5a503fd01be2d2806f045e095c1b5887084af11e42d2836b03a607b438388d9139a1c6410986c1035a3a4446882bb024619840be422f892211e42d289c51382133c2dd83f91ca611dc6c6822d8576048c138817c83ff11e4513848f03fd0836468875b1d2101be4e489d100de276a010c01d0042041e3a485550aa222b2010c02102460074083820d0922275453688d104121c7c1518978841b29bc4688479041207542d4891c833b0c5c1594107820e16940108123033a11e40e987070e321b0424882a311a2259a0ffc181087a17da0cec491139e0fe446886c5048636ac49c41078042169409184790e0e1b044688a7c820316ec2de896281a306b40484099854636e4382408f835a0262010c01d020208bc00e8101011e246c2d4856f029e0384138849f01a20aec6d780a1016a0fbc14c80210922095a080c01d03fe023c0a780e104f2127c00e8101020e08b415d810f03d205440388dbf0532067410682c310c108b608381010b4a023c0a780e104e2199411642579a8e32f4257866e845b12444e785bb0cad0676248872b19cd041e080810711b60b0c46541078b4a098c3ce4101811e053c0708271125211e4337408f803a023c117808f029e03840be82bb003a034648d85a904ce124423c8290811f00740ff817d0eda0ae406880f702a201c401685ab04ae170c059808f00521a842d885a5029e) (q (ReplayFast.packedGroup 6 0x222047c59f02560e1419186a9061e1ada01dc021003a17fc08a801d00ba17fc2f286930042158c2d78053098a04bc159400b921624ac24c890b001623da010c05d003a16bc2f2803b0042023c2b185f3097600740a78131025e042c0aa807108ae099414e8a9f017202240d680990b3e09c41064099821a07a4046408f8042017400e8457011e1aa4031408f80ba007422b803b124e04340f4802104ca055403888b9011b0664047402180ba007422b826501c203c4010827104f206f4037829d0416133c04c89270cde11f4046888a8133007402e845701e2008413c81bd00de0a7410584cf04e2038401d82650b5e179404c812f00b217cc07284b9072e02e43378089035a339c2318ce28173242c46682a71255026600e84570d5209e42ce859504e2038408781e900da06440c280b5049a249c29f82830a4219c405c81fb062a01361b6854c8043017420b803b003a115c13285a5021a07a40268021124e00f426785a5018a1b7c0e7854d08fa118c52189c701322552026c01d00ba115c01d817d0f3e03bc097810b021a0274078805901ca12e406981f7037a0a741bb8927035a022201dc05d003a115c01d859f055e1aa4068804d00c602fc0a940d18142027c16f404d807609e402e80f1037a038400e8457053a01bc157827104ca0134493866f011206b4654846519cd022644f88bd054e218a026c439095202d416f4021954629dc0108a3a807b16940c681ad113e008445e403b80ba007401e84bf0be2115c152829d153e005c09782b105be0b2c05080b5048a093c04480d1009a00ec0aa80bf8a0e04a201dc13b029a06dc05f83130075034602e85f1003a12fc00b812f08ae0a743cf8257013a16bc195805902aa04a418b832307361cd40688591003e0684493819d033309cc4c340d18bca06643b780bf0a720e22044c3f30b26166c1fe80d080b3105c20c814d0c31005e3b680f7029e054400b802d013e02cc20c8059074a0222072c419029a131c70583a6807b01742f2801d0b5e17cc2b1836f08ae0a9414e8053025e0ac416f80b5048a094c12784a9153e00f4094839d098d00f622b813b083205342638397071e06dc01e4053803a179407b805301c90e3e29f8389840a1dcc235436f803a017422b83f30b26166c1fe8417029e04bc15880d1853a0b7c05a8253049e01646ce852506de14e4068820487030a746438d4f1a82342c2a38983020629da1bec12b073a132208ac59502290c562ce859f01e2106418a86b686270dd40c6c313111502fe66e8ceb0a8e338a01dccf7030e00ea01eccdb19be2f9c66e8ce1031a00f405f420b916a248c4c1876914ed018e2cf820b00c50346068846a86ef31bc08b8caa86df1084491435f8a5e14c440d435b924222cc386898081f7126407d432584d22182146c5a50a050176083805d0b4a18c4146847b06ed0a363188893120206b4146895c83ff11f450d40fb87f236a2072c0b102a102ae3188db6811b25545218301138d017602e808d015502c62f983a1098d02ae13882650156039406840ab8b4a240c491890b119a039423d84cf01f50236046801d0bca1a4c2a78a5908f60fdc055408d864a00742f286930a9e09c4046885107ee11ec26785a50e3a073c18e887503fe215a046c47b01620fdc23d84cf0b4a023447080fb117d0cc61fc81ca864b224c267832512010cb626789eb012224f2192ca4912ba02461fc80908627069c4124301835a16942de873b0e120264139821308c20732055c5a507ca0c74055402188fa008216ec47b00410a8e2dd85bd12d1017615182dd060211ec523895b0b7612641fc810308521af4336805d11fd0c0623d8a5c85bb169426782dd08f629244ae85bb09320fe408184290d7a1bac139890085bb11ec53042b389520f9c26442a3820e0a8c15985a5011a00844fb42b3811a283a151c5a514c2008452440918b4a0242068c5a5153e22e453d82dd130e133c068422d8ac61a4a072c3f70e5d034e1f483e7016d008624c835a803b0084189801d020e034c010847901ca29b20f8c273064a1e32072c5a30d45034e00e80210601018e0f8812880430084031827101a603944888a87114a25bc0d6828104261c042db82a305150396069806304e2167c072822d056610bc0b4812b01c20c5c19682fd08aa21da196c2b3045a034c22a88e285670cb411680e5099e154406980630b3e1694159885d0662225a159c2b312e10cb603180d3045a09c446285b7099e16946db86f70dd60fe4482422d80422a24069c021045a034c3be84511411034e23c8063045a0cb40698271003a041c2d281ed04260a040d6836e81a70cb41168021116a018c13280e50b3e11e4069432d845a213c2ac8021124623242d2847909c90bf60d6857905f90c96217837d02d10a3e45083f9065908b6072822d099e154403182710b3e0a3c23c832508a60d7a192c5a50e810a3e1168453051d02c62d280b0845b008419284cf0aa216941168863113e1704370422d864a018c2cf80e5004209c40d682810ce207cc17e83170725018e031822d15090df6070866e86cb18ec12d433187f2110c134422d899e018c11642438aa21c6438d86d30486177c19882fc86b70fe40ea86b904120aec2f58472854714c44174241839e36b412082a285df12641a841f9862e0d92031c06308a6) (ReplayFast.packedGroup 6 0x19e21786d680b301640334175907a154c41141718b7a15a46de416b822e31c20b2c5bb0ad23a420a9c48303a5053607685e2822b09d41564113866a0762087c55f001204d207fc083069503de30184c681cb154431340df8aba0f4a057c55f015d00462d4801081a7168c0ef40d18b4a1cb2063c47d039d031607385ec818313e431140bf892236f203ec07d045102e626c832702c102c61ff867c815f136c0d8818e8157127c1ec40a3805e04c43b1409d864e0ff4094409982ea05f204ac18909b20c2409a408f811e193a048c1171809023e08980fe811b16f41ef4089857e24b2023c04705a501be2d980c080cf345c0ee8cf880c735cc01780ef02d1017613e82d080b3079c0f08cf080af17843b2405388fa1ae2028c4bd08b5006616a83208017000c005801d085e180c26284390565005e03988268017000c0058017003200ee221845510e90066221801908aa27d200cc455099e24fc47085b704c5005e34384431491002e083800b11722a7c4938aa5130e133c18089dc8017000c217801d0bca1a4c2ff800b002e164c1be4017803a10bc24e400b8016000c00b8892801700742ff85e50d26000c217800b0032167c13c827b070a04ac191839d1b36130421c84a8803300742f286930bfe16ac029812f0031002e08380030076002c01d801d0bfe10bc02882710b2a05dc293816b0896239a028c03b0b4a01440d6847b0481014622588eb05ba238201dca5912020cb42208a48802f112c21b88748017112c21b89f48007000c083800b002e1b4434d85c90dea1aec01d804d10be03ec44d403b916e1c344c24017899e005c2d9803b1b1606b443084cf0b4a09a41fc889c802f0a3c386898880171afc1a185c90dea1aec00583431192249407d890680171afc1a184f70b921bd435d800b121203ec465400b921a233c47583f902060d4c21540038bca007402e85af0006180c2f981070016158c00e801708ae1aa4028827100c6038402b8983154629dc2de80fb0efe0a0a02bcaa50546133c2d282830cd60cc453d4051803a005c22b8051116a260c5518a77035a16f4139878301f5014622b88b908ae180c0d68aa505460144062871b14f606b424c85fd130e0aec139817d012a0432028c457141a2a9415181ad099e16bc2d285e507e6105c0aa80710162026424682bb0bfa090c38d824712d1002e2f2801d00ba16bc00186030be6002c2b1403d8b820fe41ba847d093203ec1e284708017002c00bc5e5003a16bc30185f3098a10e400c400b803a115c49340038016041c028803d0016017400b805101561bdc336800304e21a7c0314051802e002c35f833f0dee09c449083430b4a133c37583f9121100f62d280510a5e0a2437b86f90da619b402b803d039d0146028847d06d60a3443c40578b4a133c2ef8625035a220442c83f904d10146439870d1275007e2678624802f007c005803b00ba002c00b801f020e0d6c26785a50512015437b81ad0da6189c18b812b07e60c9201dc52f00b21c344a2401f802e002c2e386bf053a14fc6a64017820e002c02e85af003a179401d80170ac60d9c02885c70b4a0a7405586f70cda007c0e9803d88fa02ba00fc0ab0dee19b436986f50b4a133c00f85df0c4e06b418b803d0b0e16cc0e5826904fe13ec42b40518016005c02b404d835a1b8a00bc00b06b6002c00b801f099e002c02e803b020e169405580550dee06b40d586d30c4e0c5c09483f304d21f9200fc4cf0a5e01644fb80911289005e490800b003a017435f83430b921bdc6f886d30076041c04e85df0c4e068418b81290b3601342f884bf074a0cac00b836d01be04bc1b8801f08e9013635f83430b921bdc3698627062e04a404085af00a604bc1fe859b0b26007435f83430b921bdc3698627062e177c0d084cf1be208e420f809d0bca35cc00f810d00a207a40fb854d05f6034c1b68565074e01c405882db0a4a236c31e870b041e200200fc0d105be093c05a801e807b2234312887c807700ec070800b00ae02ac37b86d30cda013408384cf007a06b443d862511110166297887a80af1694083831908fa23d201dc0e1001600ec490804d04261c04055404d85060a1c13986d88077002c0708107099e00ec05586f70da619b401e81ad06be065a01ec055050a14bc13989448077017401e800b0b8e0a7420f803a807b16bc00e80530be212fc00b403b8016017400e809d0b5e1794097805901ca17cc1f483e7072e034c35f81070b8e00ec08680570a7e099c65f8d1705ca34aa01dc24b04a614fc102400380061d843868752804307a402640198be20acc262400b80ba0084083803b00322a7c2d2803d0b3e09c40b4812b0016038418b87130cde11f40c6403d803a017401081070076006454f85a5001600f414e806f19ca0ad40978067095202d41eb83cf06f20e02033c4c31a96019c0998155019a141a033cce501c203c414381bd042600b40f6818908c6350200cc01d011e095c1c384ab0536006421c84a9021602d405183af07ce0f5c1e782df04d634a468a8c87197635046a28d4f047e059406380670351006654f801d011e0a6c12b84cf0b4a130c1ca83e7124e022406d8d4b1a8211a40468d9d00320ff419182c502d102366438d4b1a8234ec2318425039e25a41238a7e811305f415c80f702a207a40b88071011a)))) (q (q (ReplayFast.packedGroup 6 0x2a045368493152d08062d4848901da12d20e2c1c50faa121451541f7922e126448241f3834e06ac42a41ef8ab2155c44441eb804a265a0f3ca590aa6286a0f2c7c701ce236a0f0c55311e9077e4da8553133907762a8818283a326742ab89ac838b120c24587d8837b0b1c748406188fa018202bc53100ad002e26f800a8007137c00141bb8c06131207dc5bb01f501260248dc2816f120c18f8447016d06de0af801c80cb170c28f864100ca0eca0dac2770b3106ce22b8168800b180c0028118833715846e5418589ae037a0c1c5a30941057e2b0862e82bb16b434b40c182be057406040d98ab60362090c103024105b6127816d05bd05de277853a82e716dc0b7c5a315bd02f62d481d103da07cc10980bc82d715640d686d30cda02f605e825a82b7114c1c5415989061d720abc6030c5d051e15e82c71379010e0a88043029d04b61e581c48243039c090812d0bc50516369866d0c52096a092c57f09120e6208fc11f01d203ac3df411f8fae039c480411d82de19f208cc60305e903ce2b083ec818b09cc06240a98abe04d2053c3f905dd02960f58070813709cc0ce86f71af902262b0801c80d717946e54069878238da02cc5130a1d00ae2ac85571119009e08c811d023e2fda012c2c30111004e3098012804701a403685f1044d004e05480271b3a004a00dc5c102060ada009c7a10036004c14c401b80360294054809b014e00ac0098527014e026c13680590e99004e154801b014a02a404d80a70a4e00ac0348023002601b4012806b0eae066c2ca8145024a0bb42bd856f01e608940da81470e8e1d443a287330e4a159c07386e8828f07840f381e519b105162ca8206827f15740b040098652002406f41178aa6122c0e941138eaa0392085c531013104262af832f0365021e11380cb010d03762d6855f0c5e0ca4041834101fe0e5425f845d0d9e02e206cc48503a5035e2db850d0e0903563fe890f034e212a064c7770e86228a05ec585050102ee2ac80ba80af06ac02b40bb835a065a05bc3e107c502660d581968127157c0c7409182de0262026c5b30ab2013203bc49108b501d62da848f1b4501c61638277055501861fc85ce8097057406481568067169c24481d2806317fc22b8176805b14cc54a402b8c0e02da014c60305c612ac2d780290056106401889a100ee17cc016806100960bb403a81e30065012e0158419006226842d78603098a083c264402d8c0613d401682f7043a06da016c4f500ee180c264804b05da00b427a839d05fd00b61ce8071043200b203bc11f022e321a03ac11f022e31fa030c11f02d500ce05e807704b218b404981ef030500c6301802b0832365c262402b823600a4301802b0992115c0188603098e0c340e781f68063180c26384c9085e123403881550f961f4408b85b507f2044a015c02900e205543e7807102aa00a430184ab0b5e024406d803308ae12e406e80d506b200c406d8001017a018417181830c92191c72c80750402045c60383bf005608cc05d8c0881ab036c164811717fd024616480290b5e035404880d7189a0dfc2368c4681af12e408f8c4a8123024401485af01aa035c1bf81171cd2301c2368c0081af0d5c25c80d9011d024601485af01aa042c08480d709720d5c048410986fe042425c835706b2316a085c0290b5e035406c80d706fe04261ac8c5d08da314a06cc4b902e605a41ff810a81af0b8c05e8029095605640c186491cb2191c00080610c0616bc262845706fe03646288031077201d406b823281b30b8c05e81590306191c0008061077e08cc17180bd02b2060c3248e59006201d406bc201017708ac06b80bb05ed035e1a282f281ab0b2400080bd00c2180c17184ab182a0d5c60c84b91836057c1df81830c8e08cc0de8e691826085417a402983ba035c06c8029027e051430185af01aa39a40de40dd82be056c60340d582760514015c16d01b60b2408b8bff06b2302470180d50c5e0054015839d03750366014813b027e106406e80d9009603ca016c04b0666158c016834f0441037639881de8167171c29f40298c0600a417a4033898a04240b440298276000406b81dd0c0616bc11484c508ae10641648033027a0bc40a3839d016a02cc70180d50052005401580dd066604342af8184827b180c17b4033827e00040a2807105c6306c09e8c1502be0efc1ac8c1d00b6085405d8c1100660c2c60540bb81760bc210ac231047608dc6088c0d181e033c10a82f08453180c2d781dd0002083e1e482f7028f17cc1ce833c81af051c20c804b01ad08363018205898a0f2419e40d782761aac09f813b01e6035c0efc11f022e317a0a3c5af0002128c1028169085e077c2a781470ece16dc2da893e8417027c05983ec840b051409f813b0c0610542628109023e30620efc145027e04ec3018a0d08ae13140b481cf021206f20eec6030992115c0ee8a0d0c061324263830d083204fc0a281df01b607da0fdc001094507de08b865906aa2ffa0eec0010b5e128c0ee814703ee16d44fd805b105507de2a78603099210bc3b341df982a0d5460b41dd8b46180c2648001085e051c2d783610a9e128a0ecc8511d3621b20e7c1731c6906f608b8bf480bb00b4015805c83530f0c1db84b0833b03ac32e4199889a12243b34197832e15f41b2419784920a2a0c6c5a904d1) (q (ReplayFast.packedGroup 6 0x4c2db85c90dea1aec37b866d0df2168c02f813f80b6239a02fc7050bc60684070800900be03a62a980c681c7171c15080130b6e17242d186f70cda1ffc3a585e301c2206c414810301c60cec280816c810b178c0708084804303a401080130b6e172437b866d0fb617a448d40e9827e004c01085b70b921bdc33686d3093606bc2a8890101d21efa09fc0130b6e172437b86d301ca154401085b70b921bdc33681610f7e11fc2734021802600842e382a114da040c29f8248804304fc00985b70b921bdc369849b034e154408585b70b921bdc3698df110a2008447a801f008d04fe009813f104e06343ff413f827e1ffa0dfc0f101de090a0d7c1ab031a17a43d54199926225f44c482bf0dc9064631885cd12b9063e46d81e50bc50236480808d14c106362a88d750dea16dc13981390dcd00862a880208227154c4a94021845e133c08981a1062e00820c4c48302e5026e04d89ca830f08e40fa863281c71bdc33686f50e0a038c2f1416d8dea1aec37b866d0856161c6e982471905058636b831709c206320a4c5a9022d00d6223803480eb10ec03a41418c061322032c53700c903162db80c481c700fc13980e28043020c01080fe827f0a2437b866d0da6133c12580e4809f013c6a641398b46133c27b8403039504c6009817282230a7c00240e98b4603a40cc40e381c619dc0818599052e061c11d81c90ca206bc26983fb0395026e46d809b139d042610d826e81fb11344ae40d388fe06fa065c971088e257205cc94d09161f02050c48b0fb5027e418843b1051027604e87d7090a293a04ec48109121f6203dc2731261019e23d8a1b09161f5a031c47b08fa285a030c88d090622a2012c20f103e12143d44013802604e200ac131029d004e012821902c2171c009852700c2052426b855f015e005404980b90342018c3c880671289018610c81610a4e018409f814b004a018403d82190a4e135c04981a102c202bc0098109047204fc3c88945137609cc38281f10cd6084c33680490cee1c0434882c301a6206a03dc1610a4e0094030855f027e086404e824f02c2086401280610a4e135c04981a1027e168c3c8807b128902762d781fa80f71c14109818f03d9018610c80478b8e0522012c0470432171c0a484d702c2149c01280610b26167c1fe8311032204340b682b880c309ac0888061004a1e4402385c702c208640a4829d04d2149c09f80130ae61b5c04f80e105760274094814f065e036c07e8267031206440d2823700f5009613481610432149c2e38149027e011c0308265004a09ac04fc2730b6e1b5c065814103b6098a023c16104b608642e381490222149c09f860304d2018404f8791008e10bc0dd84c90872025a04fc6030b8e052409f8265013e10bc0dd84c907920fb410580cf0142094a12dc06102c2149c10c85c7029204fc23c825a84d7086412c41118432149c0b085c7029204fc0a580618b46086408887070d82058413485270b8e052409f826b00c221f2135c21911ce08642d1811103da084c3c7881a84d308644a2426788fa21ca132c47d11b9018603088788433115413285350a4e086426b8093100e08ac3c8426588aa14d40b08527043204fc40382cf09d2208a02fca2501f62902023c5730dae03840d08155026e011c283805f098d032e2a08292813f15cc36b80e10342055409b85070142027c065825385c204f209fc4d7027d089e490885111a6029449442198a5e08620dfc47d0fa5058610e84d7037e1e440b089f1043a135c0df85270f22058426b80930342251434386d682c3149c04981a10a6a058436b8806837f06fc4f881bf0a6a209a0dfc1bf04a6089a0dfc79104a6251443d81bf034a1b5a129c791089214d40dfc3b50c6236dc37b86b1100e1dac20580c28223281c2aa887a811b178c0468111037d07860f089208463135c32083070621063e503855313cd04fe194813e82c3112441341398272206c2968a02827314d4295883880932a842a98a40802b005419781390a4e02e42d6801302c2166c2cb8591009104e600985270272063c197824283d716cc23c849107e101260248128824b1a0422188fa81d303a40924149805a05220a5c47f04a505264a281eb0dee19b450088e704e60a040d5881a80530524014814a844b11341124165820605920b8c103093205c2002c56f000a06ea0f5c28b0eca16dc4a3414784622802012c025126a00940a3898a804b07ac15e8025128d098e081881684b711f44f2412182f610f40904259888627da12bc54f1b95094e23e87c8847b08f440d424f849e122c24289e4849f1f3424187c8849b0a7c114424b862e06362c3818c80eb11e403a4237846e2052124cc8b0b16091e06d814e80931b1c02440058d8e0012121c6c7070503f636380fc81471b1c05140198d8e0062031c6c700c5090636386b683731b1c0dc402f8d8e00ba11cc6c71ae505e60bc82ea846f0dd440c42338aa2281a118c55910f502de0af800a806b121c18f80b70afa15fc2fa8034844f10d44fb40838ac2020c113422b83421b5a114c60305f10896075854482d300c422b859302d108862af8dca816f155c05b40d588fa05ba064c0c901a907de29181f680c321d4439849900c100b6016821d86be280410cc535106500b6506802d108108563ef85530fa9083e241873e840f) (ReplayFast.packedGroup 6 0x324487870512d900f64518483008100ee01d801500fa171c14f8087007900ee01d80150b8e028c0f9829f0a7e33a2051c03b002a025648e897b03de22ba01dc5c700760a7c043c005023208a42178086807700ec00a85c701a6069c14f80b319d100ee2e3803b053e0464114808785760d3424680cf01ed01060208182804b013401287fc80fb1fdc41a80bb100101b641688210906034202cc8f10f1e2532024c44f02b100f60c687650dee19b401e804902d61fec0c387a680931e943f185e90fc900f63b286f70cda060c05c873d0bd2059a01cc55903b6155c02a8848806f08340a0402582a61fea00ac0150026044c4a9863101a900662418182802b005400c85b70026008e080817502dd00660128019085e008458d80048033004c2db85c90dee009400c866d0b8e178c070814f01b60a7c32f401991ea24a4490803d121100560368015002616dc14586f908a6029a00ac06d004a008401c813f04e616dc00985c70b921bd433b80870abe025400082210046006400a80130b6e172437a8d7f0df2029c0248a4100ce267200cc0a9037e043a00ac2210046157c03e85ad064e0cbc1f58241006e0054276853d0b42144402c80af0156006405140158046024c12180ef0029029e2d18a8501d228aa024c5b70b921bdc30b84830091021e2db85c90df2036416785a3114e1624444406d804a008401c813f04e616dc00985c70c060a7c17a8229000a0aec21780010b92036411086f5019e19dc2638295091a0ce438a4039807210bc036855f004a008403e8d770376063c0a04039804201b42af85ad027e000425180130b6e172437b82730b4600e418b80a90996021c3754039802616dc2e486f70d6200e40cf408787ee29840538a1a8073004c2db85c90dee1ac404380390d2a029e527819503d5021e0618a60809316dc353878d01c2053c09181df1d0e0122036c06d0b6e032a036c025004204fc00985c700da0364217811080db004c036842f0376123416785a311662224449810d06ea06a2036c5b70b921bdc358868311662224036889280e316b40fd406d8a2e0a442e54067858e02fa012c0250026019c036895d11961f0c076863101fa172437b866d0d6207e2036c02500ce004c03681e702e501b62db801300da0a2c37b866d042a05340f0406d804a019c0984025834a00946b78025034a038c00985b705161bdc0128117034a114c0a440258362254c0d88025034a045c03681c50f1901b600982890dee179c30b855f0b8e0b64197808700da07a41938a4100e2267412080a7144906c600981b1034a07fc089805b03e1044e089898083ff045c0ff820509061e32102c1a5022e004c14486f702931f640a48a8483ff004c14486ff042206942a98a85140e05840ac411791961efc47a85b700260a2c37b85a3022e24820d8c80702ea208c00985b701a903662db86ef0f1d009601281a500260b3c06c81b103fe07bc6b741ff83fe113c127817310ad07fe3da885d1106122c0b941b1838a1e1a06cc79b0b46004c14486f712261efc42880d911e9009600981a5036200940c18842834b008430181a5000205720d2c0130c6207fc28681e5027e06943c7828701ce1f0a0ffc7ff0f62039c31888070d4e1ffa062c81b100e1ffc3d88455018907e62f182830cea25720f8c24f0f0d07be0d280d683cb21443dc85e910c1078e22480c283b7155c2ac885881a716cc069804102dd06360f7818c81a316cc3b2816f0dee063406885570fd106363f6855b104104260c6883c808b0114084410188f20402065c2cf002600e409880cb06f507260e4883283af155c4a941c98aae208a0d8c7f30ab6208a0d7c979020629b20d4c3f71b2104b623f812c834734fc1a98d32833f030c50d41939502155c515402b8056064a027c57d009d066623f87c280df06a424a806e832728d42ad88ae82370a2c37b80d11175021e0438222809f169436d402d8a7e00b4027400d801a046a027c45f009d064610284c8831f0f241f6418d8aa220ca0c3c48b01a105e60bc8a06830b3524699838d17d9033e06783488237046c1b4835d1a6505b62ae8dca82c305840b641798ca6283a0b6ca6709322a2a0b0c4910325046e6a483631a5d001e17c82f5000e09141a3410d88f607fa06ec47f01b902be05781b103ea146c0cf4105890605ba071c0e3089e10fc51040e393c610ec4f240dd88fa1eea04dc47f0f7d021616081050529017e0fc81ca806f08e42cf818703ea070434e810c8043008422a8258804300844c08037004224842e380130b6e172437b866d0542021202ac1ab0e09008602a80211272232c009880710c20a2438082170d86069408d852880ab004c02f80550042232c1448701042e1f0c403817901ce078c2944055804201540c888ca80ab0154009805f05121bd46bf86f70cda0084465809b0aa6037204dc0550026017c14486f51afe1bdc3368021013603764a980dd126206640d181a10309026e0098289011b1be42d180c680ab004c0108807119601544bc405f804224e202ac4cf0aa206ac02a4021804200de00985b70b921bdc336818f00be1bd433b813f0bd200dc16187e080bf1ec42f487fe806f16dc382861b03ae0a4a010c05f0042004c2db85c90dea1aec33b86f70cda00dc49480fb121100de01b808c80bf026c010c0e30042))) (q (q (ReplayFast.packedGroup 6 0x7c500881b00360152015c01f1402279c2ab801d0b4a283c02989f6803b007c5008a0f0b56251416182c71376265430085e5005600b400e80b7045900b6503801f1402283c4a288e7005621ec0d682730b7a1f3c01689fd005e27c422b80e7099e06b42d2828505fa017c335402f899e169407682850cd6072c1fa89f6805b007c500894511ce00ac43d81ad028e09cc2d284850c2100ae01587cf141e251416189bb1036007c50088e700aa084c0d582c7132a179430085a5046608040f689f10336052a015ca0f128a0b0c4dd881b003e280447380551b5a180416389950b4a16ac05b89e70aae031a013c68f004b35fc74889f680470b1c0b2401f93ee2514081801f1406283c2de88e704e6008c14b81c31035008e00f8a03141e25142de88e704e616a430f8a0709a20fe40e6401f928a239c2e1853709ae008c09b801f13ee08c40e0887b140e283c2de827302060a5c33c866d0c2e06742f480a513e21f3c4ca80310039008e011855f1ba2135c29b85c3062208d405a82511b3a147a011c5c30a6e135c03c8065060e0c4411a80b50605008630082f6803f14dc049401988761b52003c027011d000e1af8019000616bc003856103f600640108003000e008c37b86d30ade11bc01280e101de007c18b832301ca00bc33689210cb606ac74d81a1010607d4406401f8042000c00c80070b8e0d0423780ff072a105c1c9400b873a07ea003c5c70016180c00180210b5e006405b80068017008400c800b003d00960788080803f00b400180210b8e008c37b86f50da635fc00f802b01ca0c5c012829f134e0bca015c92102d62294435889b10be06f4015401f804618c4070801f0dee19b401d81d8805b008400c800b057618c401080230dee19b430b801f067207dc0b58033092221a200fc01f08f2046a012c14f016204a2011c76505120a2c2db80228007171c00184df053e00b2001c0190b8e137c00186030a7e000401b8d868007137c00180470892049405d88928007008401282890dee1bd40018034806f0a7c5cd40258686172437b86b10049001e301829f000d00d60b584df020e16943188035112622cc09c81d2804b137c0128046803300340d08037001a068400c83431b16133c49040339d360a4408a401f803e245a011c975087625aa010c02106be008c494898901ae06ac421402b817622da011c041007a008c2b08033005616bc0ab803903b900ae3b280410dee15442d2802b013a074a015c033007a008c2b0802b02ad00ce02485b3008213dc18b803d0eca008c2a886f70c2e19b40c18033009600e4301858d025604a421780e1033215cc04d404b934624044ae8e8702863a6a024c0410aa201643df404192421d9437b866d1302015441e403d807a1d9437b866d03c900f62d9804d124209543ff403b8eca1bdc30b804d044e232a01cc47908fe1f62015c5c7053e03d408f8adc804b0094480402389be008a012c31d03c5008e0118531004a208a011c02b0046068401bc0d7004606840eb8196805723d4012c023034200ac2ab8025032d00ae2338557005500d613a807a8057008c0d080dd00550096297804680470034010401f817622a200cc55711e9005e1398275100500360098017001a007c00c810b108500662ab8a40802f003400a8a96801b005c00f8015004601840068019007a208a006c01f002e008c00689a900ae20c2011c0151466008c2418017001a1d9437a80150076060a011c00d002a2a0200bc00d0eca1bdc369801f002a071c00b802500ce16cc01a84cf00e6008a01ac7650dee1b4c2d98a85107a120c0d5807304be05142c1831701c204a40b0859f06a100961718a33054a1d9437f82110dea1aec33b85b315021e5c103848308a60ce4028804900de12cc1f8823f018205fc0258ea50d1a022c166827314da06bc6d58297085a0fec0344017802a071c00687650dee1b4c00f802500fa1d9437b85b3008200d42678016804b00545198a55151e0dcc540400d80721d9437b86170cda1b4c00f8025002a018c0e3800d006e26b440781ab009e1b4c24d825f0636264a01bc6031d3603840aa814f0246045415d813d043e00046e5400d8ade180c2e3806b0a7e011c126829f04c2087c01b811902aa106416b800d0345018e3b286f70da6007c00a81c700c601b403ec8230356126c0a280eb143101b600a81c7011a1d92033c8230356126c51c4063802a071c2d9806302dd0106243804080c3155c01e81c8809f015c0d5849b133500e600f8015038e00e4027810b104501662d987b10c121f7a027c10b0306122c3d840399466028401c40418aae1cda01ec057133900e62d981c702dd007e00f8928806b2a1451c803514b1007e00a85c708d600e43b286f70da623d4490801f11cd00ee6bf819303a2019c4bc4039802a246a015c04f02dd009600a821d007600542d1803d0056063403e87650dee00943f587e903121f92015c015007600f401c802b03e6010405d89288083018405e88548073005401d803d0082013447a85b3007a1d9437b866d0072013437a86bb020a23143cd80fb1209010600a803b007a1d9437b866d0072010404c88488083005401d803d0eca1bdc33680390b6604140648197109500f601e806d00f900f604a87650dee19b401e8059110900f63b286f70cda16cc01e855b020a) (ReplayFast.packedGroup 5 0x201c2f1866b1afe1de441440059086000404485e501f22104418815b0dee19b400180e100161ffa001c001000e16bc0088015000a00340db86011082000c00c8832801b20a40028007002a00344208001106200442f2860104ae1ffc2d4801c801b001440387ff002608ac0064005905200044188011002a204c23c87ff100e09cc09d82a50b521d2c2e083f9091e007c00781d30cf2001200fc0150bce204c40388430586142412e40198002001c41880191051006e3ff8001005a20c200ac7ff000200ba009c001013d0046407880710521ffc13a80011062008c421400b8bc6201a002c5c10109000642180011026009c4034001800a0a7c00288410ffe00cc41385af0c0608a408c8001048a128c001883302ba05b400a84f109ea004c1a28823008a0612002c00508ae001e41380330ffd001641480290e9a1ffc0198827000a05a40708843004a1ffc4038273101e005c163801a800b06ec0a083c9039e001c4d080ef0d2600142cf800b023a0042005c1bb02820f2404884a8800b1a4c07880ef000a17540dd8141079216ac301812b001613bc0bb81910022007c0dc82af004100a63ff87b108fe00ac014880701c200c40b1403388f6201c13980ad105100c6084854f00e100be41887b1100e00b60908828805703144204029900e1ec43ff882904e617a4073866b0ce619dc0fe82030b32182c15d882708ae06cc099859f08fe00a4091812702fa203a013c829058605c413987fe804b115c0dd8141079216ac0ab8011025e025a00fc05d0e9d00460a88043019a004200cc5b5002601d400c83db06da369200bc017050500461d080f30821002602d8008801f09cc2d4801103da1c1c3378d91060a084c360828108e6062c01f800e803b11e40ea8209066d002600e8a0d0026283c00e8a0d008e239c00e8a0d0eca1bdc336800903421c144a2400991ce007450685b3002a007c4ca868b01c2002411289f0803f007450680150aba16b400f89bb0eca1bd46bf86f70d62055c4fe802509ae05e403b40258b5a007450680150aba055c4fe88e701be04d44f8831701d601fa00fc01d141a1d9437b8701042e1bd433b866d1036239c1738944803b00b44fe801d13760604013401d8056283c01689fd003a007c50085ab0c0200c43e780b7132a00bc012866a8063239c300802b005a27f400f8a010b4a16ac0bd80e70062057c4ca8233025900c6073802d13fa121400f8a010b4a21ec0a386fc805f239c00f823d1401009e507802d13fa007401382e8805b00b43e788e7128a09cc00e85e90cd619dc2cc89f6805b16ac00f8a010bfe00ac05b899513ee251413b88e7003a)) (q (ReplayFast.packedGroup 1 0x3842f18dad0002208c2d480c68003000c07087ff0002203c40380170cd619dc00282c7108500160da88288003000c07087ff000220c400288131086) (ReplayFast.packedGroup 0 0x12201c000801b0f610006001800102e9000e40387ff0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25490 : (runProg 6 (evenMask 217) (s25490,get4 s25490 0) p25490).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h4 h12 h28 h30 h45 h56 h64 h76 h80 h84 h90 h91 h94 h100 h107 h109 h110 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u61 := (R u62 (R u57 (R u45 Z3130 45) 57) 62)
  have good : Claims4 f s25490 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1076,(R (R (R Z5695 u56 56) u100 100) u120 120),Z1076,Z1076⟩,⟨(R (R Z2131 u107 107) u109 109),Z7047,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,(R u126 Z3303 126)⟩,⟨⟨Z291,(R Z5259 u107 107),Z291,Z291⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5840 u56 56) u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2360 62),(R Z7249 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3591⟩,⟨⟨(R u12 Z500 12),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u1 Z1672 1),Z6204,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z7616,Z2613,Z2613⟩,Z3864⟩,⟨⟨(R u12 Z777 12),(R (R (R (R Z5503 u56 56) u91 91) u117 117) u120 120),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6500,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R u57 Z2941 57),(R (R (R Z4502 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5142 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1123 u94 94),(R Z5718 u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2188 u110 110),(R Z7068 u80 80),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3341⟩,⟨⟨(R u71 Z321 71),(R (R Z5284 u107 107) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R (R Z2449 u107 107) u109 109),Z7287,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z3651⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1735,Z6268,Z1735,Z1735⟩,⟨Z2661,Z7723,Z2661,Z2661⟩,Z3886⟩,⟨⟨Z864,(R Z5547 u117 117),Z864,Z864⟩,⟨Z1966,Z6576,Z1966,Z1966⟩,(R u121 Z2964 121),(R (R Z4724 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1158 71),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u12 Z2251 12),(R Z7132 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3443⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z5316 u90 90) u91 91),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1559,Z6060,Z1559,Z1559⟩,⟨(R Z2501 u110 110),(R (R Z7452 u28 28) u80 80),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3733⟩,⟨⟨Z657,(R (R Z5447 u91 91) u100 100),Z657,Z657⟩,⟨(R Z1790 u3 3),(R Z6340 u80 80),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2723,(R Z7755 u28 28),Z2723,Z2723⟩,(R Z4162 u84 84)⟩,⟨⟨Z917,(R Z5599 u107 107),Z917,Z917⟩,⟨(R u7 Z1996 7),Z6656,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3034 57),(R Z4960 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5219 u56 56) u91 91) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1210,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1210,Z1210⟩,⟨(R u45 Z2296 45),(R (R Z7192 u28 28) u80 80),(R u45 Z2296 45),(R u45 Z2296 45)⟩,Z3530⟩,⟨⟨Z440,(R (R (R Z5354 u90 90) u100 100) u107 107),Z440,Z440⟩,⟨(R (R Z1605 u91 91) u127 127),Z6138,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2570,(R Z7523 u28 28),Z2570,Z2570⟩,Z3806⟩,⟨⟨(R u7 Z719 7),(R (R Z5474 u91 91) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u4 Z1833 4),Z6424,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u126 Z2818 126),Z7827,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4322 u91 91) u100 100)⟩,⟨⟨(R u4 Z980 4),(R Z5653 u100 100),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2053 u56 56),Z6913,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3119,(R (R (R Z5055 u56 56) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5101 u84 84) u91 91) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1089,(R (R Z5703 u100 100) u117 117),Z1089,Z1089⟩,⟨Z2151,Z7051,Z2151,Z2151⟩,Z3319⟩,⟨⟨Z296,(R (R Z5265 u56 56) u120 120),Z296,Z296⟩,⟨Z1352,(R (R Z5850 u56 56) u120 120),Z1352,Z1352⟩,⟨(R u62 Z2367 62),(R Z7254 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3610⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u65 Z1692 65),Z6220,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2631,(R Z7646 u28 28),Z2631,Z2631⟩,Z3874⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1927,Z6516,Z1927,Z1927⟩,(R (R u57 Z2948 57) u61 61),(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1128 u94 94),(R Z5734 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2212,(R Z7073 u80 80),Z2212,Z2212⟩,Z3373⟩,⟨⟨(R u71 Z326 71),(R Z5297 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1461,Z5898,Z1461,Z1461⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z7310 u28 28),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,Z3689⟩,⟨⟨(R u45 Z615 45),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨Z1755,Z6292,Z1755,Z1755⟩,⟨Z2669,(R Z7737 u28 28),Z2669,Z2669⟩,(R Z4064 u91 91)⟩,⟨⟨Z878,(R (R Z5569 u56 56) u120 120),Z878,Z878⟩,⟨(R Z1974 u110 110),Z6592,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4910 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5197 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1167 71),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2256,Z7153,Z2256,Z2256⟩,Z3470⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5323 u90 90) u91 91) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1568,Z6080,Z1568,Z1568⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z7465 u80 80),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,Z3756⟩,⟨⟨(R Z675 u30 30),(R Z5454 u91 91),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6360,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R Z2740 u61 61),(R Z7761 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,(R (R (R Z4178 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z940 u3 3),(R Z5607 u127 127),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u71 Z2012 71),Z6680,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R Z3092 u64 64),(R Z4991 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5228,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5800 u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u45 Z2306 45),(R Z7198 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3550⟩,⟨⟨(R u12 Z453 12),(R (R Z5361 u90 90) u100 100),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6152,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2585,(R Z7529 u28 28),Z2585,Z2585⟩,Z3833⟩,⟨⟨(R u7 Z725 7),(R (R Z5479 u91 91) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u4 Z1837 4),Z6440,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2837,Z7843,Z2837,Z2837⟩,(R Z4388 u107 107)⟩,⟨⟨Z1023,(R (R Z5662 u100 100) u127 127),Z1023,Z1023⟩,⟨Z2071,(R Z6994 u28 28),Z2071,Z2071⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z5062 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5114 u84 84) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1103,(R (R Z5707 u100 100) u127 127),Z1103,Z1103⟩,⟨Z2161,Z7057,Z2161,Z2161⟩,Z3323⟩,⟨⟨(R u7 Z305 7),(R Z5273 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1360,(R Z5858 u117 117),Z1360,Z1360⟩,⟨(R u45 Z2404 45),Z7268,(R u45 Z2404 45),(R u45 Z2404 45)⟩,Z3615⟩,⟨⟨(R u12 Z547 12),(R (R Z5399 u90 90) u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u65 Z1703 65),(R Z6236 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2642,(R Z7690 u28 28),Z2642,Z2642⟩,Z3878⟩,⟨⟨(R u1 Z830 1),(R Z5520 u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1949,(R Z6536 u28 28),Z1949,Z1949⟩,(R u121 Z2955 121),(R (R Z4618 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u7 Z1137 7),(R Z5739 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2243,(R Z7078 u80 80),Z2243,Z2243⟩,Z3382⟩,⟨⟨(R u71 Z330 71),(R (R Z5304 u56 56) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1487,Z5930,Z1487,Z1487⟩,⟨(R Z2475 u64 64),(R Z7421 u80 80),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3708⟩,⟨⟨Z631,(R (R (R Z5428 u56 56) u91 91) u120 120),Z631,Z631⟩,⟨(R Z1760 u100 100),(R Z6308 u80 80),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2681,(R Z7745 u28 28),Z2681,Z2681⟩,(R Z4123 u84 84)⟩,⟨⟨Z897,(R (R Z5578 u56 56) u120 120),Z897,Z897⟩,⟨(R u7 Z1981 7),Z6614,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3018,(R (R (R Z4918 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),Z5772,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u12 Z2260 12),Z7160,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3500⟩,⟨⟨Z387,(R (R Z5336 u90 90) u117 117),Z387,Z387⟩,⟨Z1578,Z6104,Z1578,Z1578⟩,⟨(R u57 Z2518 57),(R Z7472 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3763⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z5460 u91 91) u117 117),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1821,Z6392,Z1821,Z1821⟩,⟨(R u62 Z2777 62),(R Z7768 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R Z4188 u84 84) u127 127)⟩,⟨⟨(R Z966 u84 84),(R (R Z5624 u107 107) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2019 71),Z6704,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3102,(R Z5000 u100 100)⟩⟩,⟨⟨⟨Z247,(R Z5243 u117 117),Z247,Z247⟩,⟨Z1235,(R (R Z5807 u107 107) u117 117),Z1235,Z1235⟩,⟨(R (R u45 Z2316 45) u61 61),Z7211,(R (R u45 Z2316 45) u61 61),(R (R u45 Z2316 45) u61 61)⟩,Z3568⟩,⟨⟨Z484,(R Z5367 u90 90),Z484,Z484⟩,⟨Z1650,(R Z6176 u80 80),Z1650,Z1650⟩,⟨Z2599,(R Z7578 u28 28),Z2599,Z2599⟩,Z3841⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u45 Z1876 45),Z6460,(R u45 Z1876 45),(R u45 Z1876 45)⟩,(R Z2850 u56 56),(R Z4418 u127 127)⟩,⟨⟨Z1047,(R (R (R Z5669 u56 56) u100 100) u120 120),Z1047,Z1047⟩,⟨(R (R Z2082 u100 100) u120 120),Z7027,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,(R u126 Z3201 126),(R (R Z5069 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5134 u84 84) u100 100) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1109,(R Z5713 u117 117),Z1109,Z1109⟩,⟨Z2177,Z7064,Z2177,Z2177⟩,Z3331⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z5279 u107 107),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5863 u56 56) u117 117) u120 120),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u45 Z2413 45),Z7274,(R u45 Z2413 45),(R u45 Z2413 45)⟩,Z3632⟩,⟨⟨(R u12 (R u4 Z555 4) 12),(R (R Z5404 u90 90) u117 117),(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,⟨Z1723,Z6252,Z1723,Z1723⟩,⟨Z2647,Z7708,Z2647,Z2647⟩,Z3882⟩,⟨⟨(R u65 Z847 65),Z5537,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1954,(R Z6560 u28 28),Z1954,Z1954⟩,(R u121 Z2959 121),(R Z4706 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1145 7),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2247,Z7102,Z2247,Z2247⟩,Z3388⟩,⟨⟨Z334,(R (R Z5310 u56 56) u120 120),Z334,Z334⟩,⟨(R Z1498 u94 94),(R Z6044 u80 80),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2485,(R (R Z7446 u28 28) u80 80),Z2485,Z2485⟩,Z3715⟩,⟨⟨(R Z651 u109 109),(R (R (R Z5440 u56 56) u91 91) u120 120),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1771,(R Z6324 u80 80),Z1771,Z1771⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z7749 u28 28),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5585 u56 56) u120 120) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1990 7),Z6634,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3029 57),(R (R Z4934 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),(R Z5211 u91 91),(R u12 (R u4 Z158 4) 12),(R u12 (R u4 Z158 4) 12)⟩,⟨Z1203,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1203,Z1203⟩,⟨(R (R Z2289 u100 100) u107 107),Z7167,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3519⟩,⟨⟨(R u65 Z418 65),(R (R Z5348 u90 90) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1601 u91 91) u127 127),Z6124,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u121 Z2541 121),Z7490,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3782⟩,⟨⟨(R u7 Z707 7),(R Z5466 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u4 Z1828 4),(R Z6412 u28 28),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u62 Z2790 62),Z7812,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4266 u90 90) u100 100)⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2024,(R Z6886 u80 80),Z2024,Z2024⟩,Z3114,(R (R Z5039 u56 56) u120 120)⟩⟩,⟨⟨⟨Z270,(R (R Z5254 u100 100) u117 117),Z270,Z270⟩,⟨(R u121 Z1279 121),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 (R u45 Z2351 45) 62),Z7223,(R u62 (R u45 Z2351 45) 62),(R u62 (R u45 Z2351 45) 62)⟩,Z3574⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5372 u90 90) u127 127),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1658 u80 80) u94 94),Z6192,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2608,(R Z7595 u28 28),Z2608,Z2608⟩,Z3860⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5496 u56 56) u91 91) u120 120),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u45 Z1888 45),Z6476,(R u45 Z1888 45),(R u45 Z1888 45)⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R Z1072 u117 117),(R (R Z5678 u100 100) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 (R u45 Z2095 45) 57),Z7041,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,(R (R Z3232 u61 61) u64 64),(R (R Z5075 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5088 u84 84) u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1077,(R (R (R Z5699 u56 56) u100 100) u120 120),Z1077,Z1077⟩,⟨Z2141,Z7048,Z2141,Z2141⟩,(R u126 Z3306 126)⟩,⟨⟨Z293,Z5261,Z293,Z293⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5844 u56 56) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2362 62),(R Z7250 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3593⟩,⟨⟨(R u12 Z503 12),(R Z5380 u90 90),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u1 Z1674 1),Z6208,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2625,Z7623,Z2625,Z2625⟩,Z3866⟩,⟨⟨Z782,(R (R Z5504 u91 91) u117 117),Z782,Z782⟩,⟨(R (R Z1922 u109 109) u117 117),Z6504,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,(R u57 Z2945 57),(R (R (R Z4504 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1124 u94 94),(R Z5719 u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2196,(R Z7069 u80 80),Z2196,Z2196⟩,Z3351⟩,⟨⟨(R u71 Z322 71),Z5292,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5871 u117 117) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z7288,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,Z3663⟩,⟨⟨Z599,(R (R Z5413 u90 90) u117 117),Z599,Z599⟩,⟨Z1743,Z6272,Z1743,Z1743⟩,⟨Z2663,Z7727,Z2663,Z2663⟩,(R Z3927 u100 100)⟩,⟨⟨Z866,(R (R Z5548 u56 56) u120 120),Z866,Z866⟩,⟨Z1969,Z6580,Z1969,Z1969⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4726 u56 56) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1161 71),(R Z5752 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u12 Z2252 12),Z7147,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3446⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z5317 u90 90) u91 91),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1560,Z6068,Z1560,Z1560⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z7461 u80 80),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,Z3735⟩,⟨⟨Z659,(R (R (R Z5450 u91 91) u100 100) u117 117),Z659,Z659⟩,⟨(R Z1791 u3 3),(R Z6348 u80 80),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2731,(R Z7757 u28 28),Z2731,Z2731⟩,(R Z4171 u84 84)⟩,⟨⟨Z926,Z5603,Z926,Z926⟩,⟨(R u7 Z1997 7),Z6664,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3046 121),(R (R (R Z4963 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5220 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1222,(R Z5788 u127 127),Z1222,Z1222⟩,⟨(R u45 Z2297 45),(R Z7194 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3531⟩,⟨⟨(R u12 Z443 12),(R (R Z5356 u90 90) u100 100),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1606,Z6142,Z1606,Z1606⟩,⟨Z2576,(R Z7525 u28 28),Z2576,Z2576⟩,Z3823⟩,⟨⟨(R u7 Z720 7),(R (R Z5475 u91 91) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u4 Z1834 4),Z6428,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2821 u117 117) u120 120),Z7828,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R (R Z4324 u91 91) u100 100)⟩,⟨⟨(R u4 Z982 4),(R (R Z5654 u100 100) u107 107),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2054 u56 56),Z6923,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3120,(R (R Z5057 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5110 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1098 u30 30),(R (R (R Z5704 u100 100) u117 117) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2154,Z7054,Z2154,Z2154⟩,Z3320⟩,⟨⟨Z297,Z5266,Z297,Z297⟩,⟨Z1353,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1353,Z1353⟩,⟨(R u62 Z2368 62),(R Z7255 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3611⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5388 u90 90) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1694 65),Z6224,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,(R Z7648 u28 28),Z2632,Z2632⟩,Z3875⟩,⟨⟨(R u1 Z821 1),(R Z5509 u100 100),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1928,Z6524,Z1928,Z1928⟩,(R u121 Z2950 121),(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1129,(R (R Z5735 u56 56) u120 120),Z1129,Z1129⟩,⟨Z2213,(R Z7074 u80 80),Z2213,Z2213⟩,Z3375⟩,⟨⟨(R u71 Z327 71),(R Z5299 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5902,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2454,(R (R Z7401 u28 28) u80 80),Z2454,Z2454⟩,Z3690⟩,⟨⟨(R u45 Z618 45),(R (R Z5417 u90 90) u127 127),(R u45 Z618 45),(R u45 Z618 45)⟩,⟨Z1756,(R Z6296 u80 80),Z1756,Z1756⟩,⟨Z2674,(R Z7739 u28 28),Z2674,Z2674⟩,Z4068⟩,⟨⟨Z879,(R Z5571 u127 127),Z879,Z879⟩,⟨(R Z1975 u110 110),Z6600,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5201 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1169 71),(R Z5759 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u12 Z2257 12),Z7154,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3472⟩,⟨⟨(R u71 Z363 71),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1569,Z6084,Z1569,Z1569⟩,⟨Z2507,(R Z7469 u80 80),Z2507,Z2507⟩,Z3759⟩,⟨⟨(R Z677 u30 30),(R Z5457 u91 91),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6368,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R Z2741 u61 61),(R Z7763 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z942 u3 3),(R (R Z5614 u56 56) u120 120),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u71 Z2013 71),Z6684,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3093 u28 28) u64 64),(R (R Z4993 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5231 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1232 u120 120),(R (R Z5803 u107 107) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u45 Z2308 45),(R Z7199 u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3563⟩,⟨⟨(R u12 Z456 12),(R (R (R Z5362 u90 90) u100 100) u127 127),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6160,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2586,(R Z7530 u28 28),Z2586,Z2586⟩,Z3835⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5480 u91 91) u107 107) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u4 Z1838 4),Z6448,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2839,Z7844,Z2839,Z2839⟩,Z4402⟩,⟨⟨Z1032,(R (R Z5663 u100 100) u107 107),Z1032,Z1032⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z6995 u28 28),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,(R u126 Z3195 126),(R Z5066 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1105,(R Z5708 u107 107),Z1105,Z1105⟩,⟨Z2162,Z7059,Z2162,Z2162⟩,Z3325⟩,⟨⟨(R u7 Z314 7),(R (R Z5274 u56 56) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1363 u28 28),(R (R Z5859 u117 117) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2407,Z7269,Z2407,Z2407⟩,Z3616⟩,⟨⟨(R u12 (R u4 Z548 4) 12),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨(R u65 Z1704 65),Z6240,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2644,(R Z7691 u28 28),Z2644,Z2644⟩,Z3879⟩,⟨⟨(R u65 Z840 65),(R (R Z5528 u100 100) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1950,(R Z6544 u28 28),Z1950,Z1950⟩,(R u121 Z2956 121),(R (R Z4662 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u7 Z1139 7),(R (R Z5740 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2244,(R Z7080 u80 80),Z2244,Z2244⟩,Z3384⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1495 u94 94),Z5942,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2477 u64 64),(R Z7442 u80 80),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3710⟩,⟨⟨(R Z647 u109 109),(R (R Z5430 u91 91) u127 127),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1761 u100 100),(R (R Z6312 u28 28) u80 80),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2682,(R Z7746 u28 28),Z2682,Z2682⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z909,(R Z5580 u127 127),Z909,Z909⟩,⟨(R u7 Z1984 7),Z6620,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3019 57),(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5206 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5773 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u12 Z2261 12),Z7161,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3501⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1579,Z6108,Z1579,Z1579⟩,⟨(R u57 Z2524 57),(R Z7479 u80 80),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3776⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z5461 u56 56) u91 91) u120 120),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u4 Z1822 4),Z6400,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u62 Z2780 62),Z7798,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4206 u100 100)⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R Z5635 u56 56) u120 120),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u71 Z2021 71),Z6708,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3103,Z5006⟩⟩,⟨⟨⟨Z267,(R Z5247 u100 100),Z267,Z267⟩,⟨(R u57 Z1239 57),(R (R Z5810 u107 107) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u45 Z2318 45) u61 61),Z7212,(R (R u45 Z2318 45) u61 61),(R (R u45 Z2318 45) u61 61)⟩,Z3569⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5369 u90 90) u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1653 u80 80) u94 94),Z6180,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2602,(R Z7589 u28 28),Z2602,Z2602⟩,Z3854⟩,⟨⟨(R u71 Z749 71),(R Z5492 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1877,Z6464,Z1877,Z1877⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z4420 u127 127)⟩,⟨⟨Z1049,(R (R Z5671 u100 100) u127 127),Z1049,Z1049⟩,⟨Z2083,Z7031,Z2083,Z2083⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R (R Z5070 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1114,(R (R Z5714 u56 56) u120 120),Z1114,Z1114⟩,⟨(R Z2183 u110 110),Z7065,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3333⟩,⟨⟨(R u71 Z318 71),(R (R Z5281 u107 107) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5864 u117 117),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u45 Z2415 45),Z7275,(R u45 Z2415 45),(R u45 Z2415 45)⟩,Z3642⟩,⟨⟨(R u12 (R u4 Z557 4) 12),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨Z1724,(R Z6256 u28 28),Z1724,Z1724⟩,⟨Z2648,Z7713,Z2648,Z2648⟩,Z3883⟩,⟨⟨(R u65 Z849 65),(R Z5538 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1957,(R Z6562 u28 28),Z1957,Z1957⟩,(R u121 Z2961 121),(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5186 u84 84) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1146 7),(R Z5748 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2248,Z7123,Z2248,Z2248⟩,Z3390⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1553,Z6048,Z1553,Z1553⟩,⟨Z2486,(R (R Z7449 u28 28) u80 80),Z2486,Z2486⟩,Z3716⟩,⟨⟨Z652,(R (R Z5443 u91 91) u100 100),Z652,Z652⟩,⟨Z1773,(R Z6328 u80 80),Z1773,Z1773⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z7750 u28 28),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,(R Z4146 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5595 u56 56) u100 100) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),Z6636,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3030 57),(R Z4941 u90 90)⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),(R (R Z5213 u91 91) u107 107),(R u12 (R u4 Z161 4) 12),(R u12 (R u4 Z161 4) 12)⟩,⟨(R Z1205 u56 56),(R Z5784 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z7168,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,Z3521⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1602 u91 91) u127 127),Z6128,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u121 Z2542 121),(R Z7491 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3801⟩,⟨⟨(R u7 Z710 7),(R (R Z5469 u91 91) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1830,Z6416,Z1830,Z1830⟩,⟨(R u62 Z2792 62),Z7813,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4268 u90 90) u100 100)⟩,⟨⟨Z974,(R (R Z5649 u117 117) u127 127),Z974,Z974⟩,⟨Z2030,Z6892,Z2030,Z2030⟩,Z3115,(R (R Z5044 u56 56) u120 120)⟩⟩,⟨⟨⟨Z271,(R (R (R Z5255 u56 56) u100 100) u120 120),Z271,Z271⟩,⟨(R u121 Z1280 121),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 (R u45 Z2354 45) 62),Z7224,(R u62 (R u45 Z2354 45) 62),(R u62 (R u45 Z2354 45) 62)⟩,Z3575⟩,⟨⟨Z493,(R (R Z5373 u90 90) u107 107),Z493,Z493⟩,⟨Z1659,(R Z6196 u28 28),Z1659,Z1659⟩,⟨Z2610,Z7608,Z2610,Z2610⟩,Z3861⟩,⟨⟨(R u12 Z771 12),(R (R Z5498 u91 91) u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1894,Z6484,Z1894,Z1894⟩,(R (R Z2877 u117 117) u127 127),(R Z4486 u100 100)⟩,⟨⟨(R Z1073 u117 117),(R (R (R Z5679 u100 100) u107 107) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u57 Z2097 57),(R Z7043 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R Z3233 u61 61) u64 64),(R (R Z5077 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5098 u84 84) u91 91) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1079,(R (R Z5701 u100 100) u127 127),Z1079,Z1079⟩,⟨Z2147,Z7049,Z2147,Z2147⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z294,Z5262,Z294,Z294⟩,⟨(R Z1312 u28 28),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2364 62),(R Z7251 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3596⟩,⟨⟨Z512,(R (R Z5383 u90 90) u107 107),Z512,Z512⟩,⟨(R u1 Z1678 1),Z6212,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2626,Z7627,Z2626,Z2626⟩,Z3868⟩,⟨⟨Z811,(R (R (R Z5505 u91 91) u117 117) u127 127),Z811,Z811⟩,⟨(R (R Z1923 u109 109) u117 117),Z6508,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u57 Z2946 57),(R Z4506 u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5146 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1126 u94 94),(R (R (R Z5722 u56 56) u107 107) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2207,(R Z7071 u80 80),Z2207,Z2207⟩,Z3353⟩,⟨⟨(R u71 Z324 71),(R Z5294 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1447,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1447,Z1447⟩,⟨(R (R Z2451 u109 109) u127 127),Z7290,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3675⟩,⟨⟨(R u45 Z606 45),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u45 Z606 45),(R u45 Z606 45)⟩,⟨Z1744,Z6276,Z1744,Z1744⟩,⟨Z2665,Z7729,Z2665,Z2665⟩,(R Z4052 u84 84)⟩,⟨⟨Z875,(R (R Z5555 u107 107) u117 117),Z875,Z875⟩,⟨(R Z1971 u110 110),Z6584,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5195 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1163 71),(R Z5754 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2253,Z7149,Z2253,Z2253⟩,Z3456⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z5320 u90 90) u91 91),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1564,Z6072,Z1564,Z1564⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z7463 u80 80),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3737⟩,⟨⟨Z663,(R (R (R (R Z5451 u56 56) u91 91) u100 100) u120 120),Z663,Z663⟩,⟨(R (R Z1813 u100 100) u107 107),Z6352,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2732,(R Z7759 u28 28),Z2732,Z2732⟩,(R Z4172 u84 84)⟩,⟨⟨Z932,(R Z5604 u117 117),Z932,Z932⟩,⟨(R u71 Z2007 71),Z6672,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z4975 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5221 u91 91) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1229 u84 84),(R (R Z5798 u107 107) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u45 Z2299 45),(R Z7195 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3545⟩,⟨⟨Z450,(R (R (R Z5359 u90 90) u100 100) u117 117),Z450,Z450⟩,⟨Z1614,Z6144,Z1614,Z1614⟩,⟨Z2581,(R Z7527 u28 28),Z2581,Z2581⟩,Z3824⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5477 u91 91) u107 107) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1835,Z6432,Z1835,Z1835⟩,⟨Z2825,Z7831,Z2825,Z2825⟩,(R (R Z4355 u91 91) u117 117)⟩,⟨⟨(R u4 Z986 4),(R Z5656 u100 100),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2055 u56 56),(R Z6937 u80 80),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z5058 u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5111 u84 84) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1101 u30 30),(R (R (R Z5705 u56 56) u100 100) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2157,Z7055,Z2157,Z2157⟩,Z3321⟩,⟨⟨Z298,(R Z5267 u127 127),Z298,Z298⟩,⟨Z1358,(R Z5852 u127 127),Z1358,Z1358⟩,⟨Z2401,Z7265,Z2401,Z2401⟩,Z3613⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z5389 u90 90) u107 107) u127 127),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u65 Z1695 65),Z6228,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2633,(R Z7650 u28 28),Z2633,Z2633⟩,Z3876⟩,⟨⟨(R u1 Z823 1),(R Z5517 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1937,Z6528,Z1937,Z1937⟩,(R u121 Z2952 121),(R (R (R Z4610 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5172 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1132 7),Z5736,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2214,(R Z7075 u80 80),Z2214,Z2214⟩,Z3376⟩,⟨⟨(R u71 Z328 71),(R (R Z5300 u56 56) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5906,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2463,(R (R Z7413 u28 28) u80 80),Z2463,Z2463⟩,Z3696⟩,⟨⟨Z620,(R (R Z5419 u91 91) u100 100),Z620,Z620⟩,⟨Z1757,(R Z6300 u80 80),Z1757,Z1757⟩,⟨Z2675,(R Z7741 u28 28),Z2675,Z2675⟩,(R Z4076 u100 100)⟩,⟨⟨Z882,(R (R Z5574 u56 56) u120 120),Z882,Z882⟩,⟨(R Z1976 u110 110),Z6602,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5203 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1171 71),(R Z5770 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u12 Z2258 12),Z7155,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3488⟩,⟨⟨(R u71 Z364 71),(R (R Z5325 u90 90) u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1574,Z6092,Z1574,Z1574⟩,⟨(R u57 Z2509 57),(R Z7470 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3760⟩,⟨⟨Z683,(R Z5458 u91 91),Z683,Z683⟩,⟨(R Z1817 u107 107),Z6376,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2744 u61 61),(R Z7764 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z943 u3 3),(R (R Z5621 u107 107) u117 117),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u71 Z2016 71),Z6688,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3094 u28 28) u64 64),(R Z4995 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5232 u56 56) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5804 u56 56) u107 107) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u45 Z2310 45),Z7202,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3564⟩,⟨⟨Z459,(R Z5363 u90 90),Z459,Z459⟩,⟨Z1637,Z6168,Z1637,Z1637⟩,⟨Z2589,Z7557,Z2589,Z2589⟩,Z3837⟩,⟨⟨(R u71 Z745 71),(R Z5488 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1871,Z6452,Z1871,Z1871⟩,⟨Z2842,Z7849,Z2842,Z2842⟩,(R Z4406 u117 117)⟩,⟨⟨Z1044,(R Z5665 u100 100),Z1044,Z1044⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6999 u28 28),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R u126 Z3197 126),(R Z5067 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5127 u84 84) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1106,Z5710,Z1106,Z1106⟩,⟨Z2164,Z7061,Z2164,Z2164⟩,Z3326⟩,⟨⟨(R u7 Z315 7),(R Z5276 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1364 u28 28),(R (R Z5860 u56 56) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2409,Z7270,Z2409,Z2409⟩,Z3619⟩,⟨⟨(R u12 Z550 12),(R Z5401 u90 90),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1706,Z6244,Z1706,Z1706⟩,⟨Z2645,(R Z7693 u28 28),Z2645,Z2645⟩,Z3880⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5529 u56 56) u100 100) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1951,(R Z6548 u28 28),Z1951,Z1951⟩,(R u121 Z2957 121),Z4667⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5182 u84 84) u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u7 Z1141 7),(R Z5742 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2245,(R Z7081 u80 80),Z2245,Z2245⟩,Z3385⟩,⟨⟨(R u71 Z332 71),(R Z5308 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1496 u94 94),Z6036,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2479 u64 64),(R (R Z7444 u28 28) u80 80),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3712⟩,⟨⟨(R Z649 u109 109),(R (R Z5431 u91 91) u100 100),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1762 u100 100),(R Z6316 u80 80),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2686,(R Z7747 u28 28),Z2686,Z2686⟩,(R (R Z4130 u84 84) u91 91)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5581 u56 56) u117 117) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),Z6628,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3021 57),Z4930⟩⟩,⟨⟨⟨(R u12 (R u4 Z156 4) 12),(R (R Z5207 u90 90) u127 127),(R u12 (R u4 Z156 4) 12),(R u12 (R u4 Z156 4) 12)⟩,⟨Z1182,(R (R Z5776 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u12 Z2262 12),Z7164,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3503⟩,⟨⟨(R u1 Z398 1),(R Z5341 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1581,(R Z6112 u80 80),Z1581,Z1581⟩,⟨(R u57 Z2525 57),(R Z7483 u80 80),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3778⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5462 u91 91),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u4 Z1825 4),Z6404,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u62 Z2781 62),Z7804,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4218 u107 107)⟩,⟨⟨(R Z969 u91 91),(R (R Z5640 u56 56) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2022 71),Z6712,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3106,(R (R Z5009 u56 56) u120 120)⟩⟩,⟨⟨⟨Z268,(R (R Z5249 u100 100) u107 107),Z268,Z268⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u45 Z2319 45) u61 61),Z7213,(R (R u45 Z2319 45) u61 61),(R (R u45 Z2319 45) u61 61)⟩,Z3570⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z5370 u56 56) u90 90) u120 120),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1655 u80 80) u94 94),Z6184,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2605,(R Z7590 u28 28),Z2605,Z2605⟩,Z3858⟩,⟨⟨(R u71 Z751 71),(R (R Z5493 u91 91) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u45 Z1879 45),Z6468,(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z4422 u100 100)⟩,⟨⟨Z1054,(R (R (R Z5676 u100 100) u107 107) u117 117),Z1054,Z1054⟩,⟨(R u57 Z2086 57),Z7037,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3229,(R Z5071 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5137 u84 84) u100 100) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1115,Z5715,Z1115,Z1115⟩,⟨(R Z2185 u110 110),Z7066,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3337⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z5867 u56 56) u120 120) u127 127),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u45 Z2417 45),Z7276,(R u45 Z2417 45),(R u45 Z2417 45)⟩,Z3645⟩,⟨⟨(R u12 (R u4 Z561 4) 12),(R (R Z5407 u90 90) u127 127),(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨Z1726,Z6260,Z1726,Z1726⟩,⟨Z2658,Z7714,Z2658,Z2658⟩,Z3884⟩,⟨⟨(R u65 Z856 65),(R (R Z5539 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1962,(R Z6568 u28 28),Z1962,Z1962⟩,(R u121 Z2962 121),(R (R (R Z4712 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1148 7),(R (R Z5749 u117 117) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u12 Z2249 12),(R Z7129 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3425⟩,⟨⟨(R u7 Z336 7),(R Z5312 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1554,Z6052,Z1554,Z1554⟩,⟨Z2488,(R (R Z7450 u28 28) u80 80),Z2488,Z2488⟩,Z3718⟩,⟨⟨Z653,(R (R Z5444 u91 91) u100 100),Z653,Z653⟩,⟨(R Z1787 u3 3),(R Z6332 u80 80),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z7751 u28 28),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,(R Z4150 u84 84)⟩,⟨⟨(R Z915 u90 90),(R (R Z5597 u100 100) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1993 7),Z6644,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3031 57),(R Z4946 u90 90)⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R Z5215 u91 91),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R Z1206 u56 56),(R (R Z5785 u117 117) u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z7170,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,Z3524⟩,⟨⟨(R u65 Z430 65),(R (R Z5352 u90 90) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1603 u127 127),(R Z6130 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2548 121),(R Z7502 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3803⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u4 Z1831 4),Z6420,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u126 Z2815 126),Z7823,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4280 u90 90) u107 107)⟩,⟨⟨(R u4 Z976 4),(R (R Z5650 u56 56) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2041,Z6896,Z2041,Z2041⟩,Z3117,(R (R Z5048 u56 56) u120 120)⟩⟩,⟨⟨⟨Z287,(R (R Z5257 u100 100) u127 127),Z287,Z287⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u62 (R u45 Z2356 45) 62),Z7225,(R u62 (R u45 Z2356 45) 62),(R u62 (R u45 Z2356 45) 62)⟩,Z3579⟩,⟨⟨(R u12 Z496 12),(R Z5375 u90 90),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u1 Z1663 1),Z6200,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,Z7613,Z2611,Z2611⟩,Z3862⟩,⟨⟨Z774,(R (R (R Z5500 u56 56) u91 91) u120 120),Z774,Z774⟩,⟨Z1898,Z6492,Z1898,Z1898⟩,(R u57 Z2939 57),(R Z4490 u100 100)⟩,⟨⟨(R Z1074 u117 117),(R (R (R Z5690 u56 56) u100 100) u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 Z2117 121),Z7045,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3234 u61 61) u64 64),(R (R Z5081 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1088,(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),Z1088,Z1088⟩,⟨Z2149,Z7050,Z2149,Z2149⟩,Z3318⟩,⟨⟨Z295,(R Z5264 u117 117),Z295,Z295⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5848 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2365 62),(R Z7253 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3609⟩,⟨⟨(R Z519 u3 3),(R (R (R Z5386 u90 90) u107 107) u117 117),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u65 Z1689 65),Z6216,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2630,(R Z7645 u28 28),Z2630,Z2630⟩,Z3873⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5506 u56 56) u91 91) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,Z6512,Z1924,Z1924⟩,(R u57 Z2947 57),(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1127 u94 94),(R (R Z5724 u107 107) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2210,(R (R Z7072 u28 28) u80 80),Z2210,Z2210⟩,Z3372⟩,⟨⟨(R u71 Z325 71),(R (R Z5295 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1459,Z5878,Z1459,Z1459⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7298 u80 80),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3677⟩,⟨⟨(R u45 Z609 45),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1746,Z6284,Z1746,Z1746⟩,⟨Z2666,(R Z7735 u28 28),Z2666,Z2666⟩,(R Z4060 u90 90)⟩,⟨⟨Z877,(R (R Z5558 u107 107) u127 127),Z877,Z877⟩,⟨(R Z1972 u110 110),Z6588,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4905 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5196 u90 90) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1165 71),(R (R Z5757 u107 107) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2254,Z7152,Z2254,Z2254⟩,Z3469⟩,⟨⟨(R u7 Z342 7),(R (R Z5321 u90 90) u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1566,Z6076,Z1566,Z1566⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z7464 u80 80),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3739⟩,⟨⟨Z667,(R (R (R Z5453 u91 91) u100 100) u127 127),Z667,Z667⟩,⟨(R Z1814 u100 100),Z6356,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2735,(R Z7760 u28 28),Z2735,Z2735⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R Z938 u3 3),Z5606,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u71 Z2010 71),Z6674,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3071,(R (R Z4988 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5222,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5799 u56 56) u107 107) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u45 Z2304 45),(R Z7197 u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3546⟩,⟨⟨(R u12 Z452 12),(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6148,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2582,(R Z7528 u28 28),Z2582,Z2582⟩,Z3830⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u4 Z1836 4),Z6436,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2836,Z7834,Z2836,Z2836⟩,Z4371⟩,⟨⟨(R u4 Z989 4),(R (R (R Z5660 u56 56) u100 100) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2058,(R Z6949 u28 28),Z2058,Z2058⟩,(R u62 Z3191 62),(R Z5060 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R (R Z5112 u56 56) u84 84) u120 120),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z1102 u30 30),(R (R (R (R Z5706 u56 56) u100 100) u120 120) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2159,Z7056,Z2159,Z2159⟩,Z3322⟩,⟨⟨(R u7 Z304 7),Z5272,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1359,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1359,Z1359⟩,⟨(R u45 Z2402 45),Z7267,(R u45 Z2402 45),(R u45 Z2402 45)⟩,Z3614⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5397 u90 90),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u65 Z1698 65),Z6232,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2640,Z7663,Z2640,Z2640⟩,Z3877⟩,⟨⟨(R u1 Z828 1),(R (R Z5518 u56 56) u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1945,Z6532,Z1945,Z1945⟩,(R u121 Z2954 121),(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5174 u84 84) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1135 7),(R Z5737 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2242,(R Z7077 u80 80),Z2242,Z2242⟩,Z3378⟩,⟨⟨(R u71 Z329 71),(R Z5302 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1485,Z5918,Z1485,Z1485⟩,⟨Z2469,(R Z7420 u80 80),Z2469,Z2469⟩,Z3707⟩,⟨⟨Z628,(R (R Z5427 u91 91) u117 117),Z628,Z628⟩,⟨Z1758,(R Z6304 u80 80),Z1758,Z1758⟩,⟨Z2680,(R Z7743 u28 28),Z2680,Z2680⟩,(R Z4088 u107 107)⟩,⟨⟨Z887,(R Z5577 u117 117),Z887,Z887⟩,⟨Z1977,Z6612,Z1977,Z1977⟩,(R u126 (R u121 Z2997 121) 126),(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5204 u90 90) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5771 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2259,Z7158,Z2259,Z2259⟩,Z3498⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5326 u90 90) u91 91) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1577,Z6100,Z1577,Z1577⟩,⟨(R u57 Z2512 57),(R Z7471 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3762⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z5459 u91 91),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1819,Z6380,Z1819,Z1819⟩,⟨Z2772,(R Z7765 u28 28),Z2772,Z2772⟩,(R Z4182 u84 84)⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5622 u56 56) u107 107) u120 120),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u71 Z2018 71),Z6700,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3097 u28 28) u64 64),(R (R (R Z4999 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5234 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5806 u107 107) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u45 Z2313 45),(R Z7205 u28 28),(R u45 Z2313 45),(R u45 Z2313 45)⟩,Z3566⟩,⟨⟨Z473,(R Z5366 u90 90),Z473,Z473⟩,⟨Z1639,Z6172,Z1639,Z1639⟩,⟨Z2598,Z7561,Z2598,Z2598⟩,Z3839⟩,⟨⟨(R u71 Z746 71),(R (R Z5490 u91 91) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u45 Z1873 45),(R Z6456 u28 28),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R Z2849 u56 56),(R Z4408 u117 117)⟩,⟨⟨Z1046,(R (R Z5668 u100 100) u117 117),Z1046,Z1046⟩,⟨(R (R Z2081 u100 100) u120 120),Z7012,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,(R u126 Z3200 126),(R Z5068 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1108,Z5711,Z1108,Z1108⟩,⟨Z2166,Z7063,Z2166,Z2166⟩,Z3328⟩,⟨⟨(R u7 Z316 7),(R Z5278 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1365 u28 28),(R (R (R Z5861 u56 56) u120 120) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u45 Z2412 45),Z7273,(R u45 Z2412 45),(R u45 Z2412 45)⟩,Z3620⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R (R Z5402 u90 90) u127 127),(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨Z1712,Z6248,Z1712,Z1712⟩,⟨Z2646,(R Z7695 u28 28),Z2646,Z2646⟩,Z3881⟩,⟨⟨(R u65 Z845 65),(R (R Z5531 u100 100) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1953,(R Z6552 u28 28),Z1953,Z1953⟩,(R u121 Z2958 121),(R (R Z4683 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5183 u84 84) u117 117),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u7 Z1143 7),(R (R Z5744 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u12 Z2246 12),Z7090,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3386⟩,⟨⟨(R u71 Z333 71),(R (R Z5309 u117 117) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1497 u94 94),Z6040,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2480 u64 64),(R (R Z7445 u28 28) u80 80),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3713⟩,⟨⟨(R Z650 u109 109),(R (R Z5439 u91 91) u117 117),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1765,(R Z6320 u80 80),Z1765,Z1765⟩,⟨Z2694,(R Z7748 u28 28),Z2694,Z2694⟩,(R (R Z4132 u84 84) u91 91)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5583 u117 117) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z6632,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3022 57),Z4931⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5210 u91 91) u100 100),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1193,(R (R Z5780 u56 56) u120 120),Z1193,Z1193⟩,⟨Z2280,Z7165,Z2280,Z2280⟩,Z3505⟩,⟨⟨(R u65 Z415 65),(R (R Z5343 u90 90) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1582,Z6120,Z1582,Z1582⟩,⟨(R u121 Z2535 121),(R Z7486 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3780⟩,⟨⟨Z705,(R (R Z5463 u91 91) u127 127),Z705,Z705⟩,⟨(R u4 Z1827 4),Z6408,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u62 Z2789 62),Z7808,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z4244 u56 56) u120 120)⟩,⟨⟨Z971,(R Z5642 u127 127),Z971,Z971⟩,⟨(R u71 Z2023 71),Z6884,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3107,(R (R Z5018 u56 56) u120 120)⟩⟩,⟨⟨⟨Z269,(R Z5251 u100 100),Z269,Z269⟩,⟨(R u57 Z1248 57),(R (R Z5812 u107 107) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u45 Z2320 45) u61 61),Z7216,(R (R u45 Z2320 45) u61 61),(R (R u45 Z2320 45) u61 61)⟩,Z3572⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5371 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1656 u80 80) u94 94),Z6188,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2607,(R Z7591 u28 28),Z2607,Z2607⟩,Z3859⟩,⟨⟨(R Z754 u80 80),(R (R Z5495 u91 91) u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u45 Z1885 45),Z6472,(R u45 Z1885 45),(R u45 Z1885 45)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4467 u127 127)⟩,⟨⟨Z1060,(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),Z1060,Z1060⟩,⟨(R u57 (R u45 Z2089 45) 57),(R Z7038 u80 80),(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,Z3231,(R (R Z5072 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5141 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1118,(R Z5716 u127 127),Z1118,Z1118⟩,⟨(R Z2187 u110 110),Z7067,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3339⟩,⟨⟨(R u71 Z320 71),(R Z5283 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5869 u56 56) u117 117) u120 120),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z7283,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,Z3649⟩,⟨⟨(R u12 (R u4 Z564 4) 12),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,⟨Z1729,Z6264,Z1729,Z1729⟩,⟨Z2660,Z7715,Z2660,Z2660⟩,Z3885⟩,⟨⟨Z859,(R Z5541 u127 127),Z859,Z859⟩,⟨Z1963,Z6572,Z1963,Z1963⟩,(R u121 Z2963 121),(R (R Z4722 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1149 7),(R (R Z5750 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2250,(R Z7130 u28 28),Z2250,Z2250⟩,Z3433⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5315 u90 90) u91 91) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1557,Z6056,Z1557,Z1557⟩,⟨Z2497,(R (R Z7451 u28 28) u80 80),Z2497,Z2497⟩,Z3719⟩,⟨⟨Z654,(R (R (R Z5445 u91 91) u100 100) u107 107),Z654,Z654⟩,⟨(R Z1788 u3 3),(R Z6336 u80 80),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z7752 u28 28),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5598,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),Z6652,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3033 57),(R (R (R Z4949 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨Z194,(R (R Z5218 u91 91) u117 117),Z194,Z194⟩,⟨(R Z1207 u56 56),(R (R Z5786 u56 56) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2294 u76 76) u100 100),Z7184,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3528⟩,⟨⟨(R u65 Z431 65),(R (R Z5353 u90 90) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1604 u91 91) u127 127),Z6136,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2560,(R Z7512 u28 28),Z2560,Z2560⟩,Z3805⟩,⟨⟨(R u7 Z714 7),(R (R Z5472 u91 91) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1832,Z6422,Z1832,Z1832⟩,⟨(R u126 Z2816 126),Z7825,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4319 u91 91)⟩,⟨⟨Z977,(R (R (R Z5651 u56 56) u120 120) u127 127),Z977,Z977⟩,⟨Z2052,Z6900,Z2052,Z2052⟩,Z3118,(R (R (R Z5051 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨Z288,Z5258,Z288,Z288⟩,⟨Z1296,(R (R Z5816 u107 107) u127 127),Z1296,Z1296⟩,⟨(R u62 (R u45 Z2358 45) 62),Z7244,(R u62 (R u45 Z2358 45) 62),(R u62 (R u45 Z2358 45) 62)⟩,Z3589⟩,⟨⟨(R u12 Z499 12),(R (R Z5378 u90 90) u117 117),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u1 Z1666 1),Z6202,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2612,Z7614,Z2612,Z2612⟩,Z3863⟩,⟨⟨(R u12 Z776 12),(R (R Z5502 u91 91) u127 127),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R Z1919 u109 109),(R Z6496 u28 28),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u57 Z2940 57),(R Z4494 u100 100)⟩,⟨⟨(R Z1075 u117 117),(R Z5691 u100 100),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u121 Z2119 121),Z7046,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3302 126),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25490 ok25490)
