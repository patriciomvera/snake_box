import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s30023 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 112155823800331) (lf 1044939579503476798) (lf 155653)) (node (lf 26941055131685) (lf 136354475212896) (lf 26941055131685) (lf 26941055131685)) (node (lf 123159866572952) (lf 1117004865827668044) (lf 123159866572952) (lf 123159866572952)) (node (lf 3195139) (lf 1103509465343000646) (lf 3195139) (lf 3195139))) (node (node (lf 112711552835717) (lf 83568521297944) (lf 112711552835717) (lf 112711552835717)) (node (lf 136352328261784) (lf 9150593961442522431532) (lf 136352328261784) (lf 136352328261784)) (node (lf 1035953273856082082) (lf 137999716098084) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244337) (lf 936857583271591944) (lf 3244337) (lf 3244337))) (node (node (lf 13745439023113) (lf 1008892084880850972) (lf 13745439023113) (lf 13745439023113)) (node (lf 55530505183301) (lf 126450951569460) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076604459) (lf 134704671129620) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490145) (lf 101165002129428) (lf 3490145) (lf 3490145))) (node (node (lf 6375858207) (lf 688182) (lf 6375858207) (lf 6375858207)) (node (lf 14698504387) (lf 8043699252721969889338) (lf 14698504387) (lf 14698504387)) (node (lf 1728691) (lf 138001058676774) (lf 1728691) (lf 1728691)) (node (lf 85765396856843) (lf 1044949473094860826) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 1089541) (lf 1008926169741606923) (lf 122060287705182) (lf 1089541)) (node (lf 130303739076749) (lf 900814488306368556) (lf 130303739076749) (lf 130303739076749)) (node (lf 9224371956933029609626) (lf 9150621000632472748108) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195149) (lf 134706148016238) (lf 3195149) (lf 3195149))) (node (node (lf 1543675923) (lf 1026904284635758616) (lf 1543675923) (lf 1543675923)) (node (lf 1126004372998013082) (lf 136347495350324) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9003074085041038983332) (lf 134702523547656) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522875) (lf 6272559594774731063308) (lf 3522875) (lf 3522875))) (node (node (lf 972861642219094152) (lf 918820093004709916) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1026932878448541828) (lf 1026926274868150326) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315497005) (lf 138003206029334) (lf 7315497005) (lf 7315497005)) (node (lf 3457387) (lf 1071957876316946452) (lf 3457387) (lf 3457387))) (node (node (lf 6644129827) (lf 109964048269376) (lf 6644129827) (lf 6644129827)) (node (lf 130306155323533) (lf 900825485704495168) (lf 130306155323533) (lf 130306155323533)) (node (lf 974903) (lf 1130507971483648042) (lf 974903) (lf 974903)) (node (lf 13690830859) (lf 114362765885472) (lf 13690830859) (lf 13690830859)))) (node (node (node (lf 13221601413) (lf 7084252369413516525592) (lf 1044949475913433156) (lf 13221601413)) (node (lf 1450033) (lf 864785692227010604) (lf 1450033) (lf 1450033)) (node (lf 6376054815) (lf 126450951569492) (lf 6376054815) (lf 6376054815)) (node (lf 3293463) (lf 936830095480487944) (lf 3293463) (lf 3293463))) (node (node (lf 46732801122323) (lf 1116976278525526040) (lf 46732801122323) (lf 46732801122323)) (node (lf 1564858) (lf 109958276907060) (lf 1564858) (lf 1564858)) (node (lf 128108608413863) (lf 1130484879725854732) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260743) (lf 936833394283855884) (lf 3260743) (lf 3260743))) (node (node (lf 119857237680274) (lf 1035913683316555804) (lf 119857237680274) (lf 119857237680274)) (node (lf 1477237857281687620) (lf 5772050486) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7449976881) (lf 1130534358689366042) (lf 7449976881) (lf 7449976881)) (node (lf 3408249) (lf 828753600967917590) (lf 3408249) (lf 3408249))) (node (node (lf 10773348923200854310916) (lf 126457259802696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1958111) (lf 1116998268757917760) (lf 1958111) (lf 1958111)) (node (lf 9445854497302812360920) (lf 1103509463866605616) (lf 9445854497302812360920) (lf 9445854497302812360920)) (node (lf 5771788299) (lf 882806693175001126) (lf 5771788299) (lf 5771788299)))) (node (node (node (lf 109961364447364) (lf 123155503644696) (lf 1071978771601277022) (lf 109961364447364)) (node (lf 3691405331) (lf 1035922479140995116) (lf 3691405331) (lf 3691405331)) (node (lf 1153045214564909264) (lf 8486511200076538052698) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3277089) (lf 972868788104249352) (lf 3277089) (lf 3277089))) (node (node (lf 1237015) (lf 8043555121041219354652) (lf 1237015) (lf 1237015)) (node (lf 6644342851) (lf 119852807929908) (lf 6644342851) (lf 6644342851)) (node (lf 13282196222757368004680) (lf 1103464382010146836) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490133) (lf 114361558466572) (lf 3490133) (lf 3490133))) (node (node (lf 121506572230797) (lf 12482723892) (lf 121506572230797) (lf 121506572230797)) (node (lf 119311039013001) (lf 119853881704502) (lf 119311039013001) (lf 119311039013001)) (node (lf 679987) (lf 134702523777060) (lf 679987) (lf 679987)) (node (lf 3383707) (lf 972886381230080022) (lf 3383707) (lf 3383707))) (node (node (lf 1884327) (lf 868436) (lf 1884327) (lf 1884327)) (node (lf 119860928987282) (lf 1035937872303800392) (lf 119860928987282) (lf 119860928987282)) (node (lf 1941725) (lf 1044939575007182910) (lf 1941725) (lf 1941725)) (node (lf 918836583665713163) (lf 855785096081817648) (lf 918836583665713163) (lf 918836583665713163))))) (node (node (node (node (lf 548875) (lf 112157300195335) (lf 999906881764573252) (lf 548875)) (node (lf 26941055082509) (lf 15435907174) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794139) (lf 112157300277324) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 134704134701130) (lf 3293443) (lf 3293443))) (node (node (lf 112161729912964) (lf 1035911484024471576) (lf 112161729912964) (lf 112161729912964)) (node (lf 34638576115739) (lf 1035922479409578028) (lf 34638576115739) (lf 34638576115739)) (node (lf 57731139018789) (lf 138003608412254) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424565) (lf 118761215557640) (lf 3424565) (lf 3424565))) (node (node (lf 1261021641035644936) (lf 7084387479601361141788) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 97926090784102505085681668) (lf 102260219002934) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13355938164705535279146) (lf 1103512760522489876) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3391845) (lf 972867689397911572) (lf 3391845) (lf 3391845))) (node (node (lf 53330676293657) (lf 15301640246) (lf 53330676293657) (lf 53330676293657)) (node (lf 42336231399437) (lf 981886979388653626) (lf 42336231399437) (lf 42336231399437)) (node (lf 958565) (lf 1130514568285077542) (lf 958565) (lf 958565)) (node (lf 900805692213133323) (lf 118758396182560) (lf 900805692213133323) (lf 900805692213133323)))) (node (node (node (lf 4630585349) (lf 1117012562409111559) (lf 1071984267011932264) (lf 4630585349)) (node (lf 1062944631225090188) (lf 981879282806997036) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14832853197) (lf 126450683002964) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 134706148081774) (lf 3211535) (lf 3211535))) (node (node (lf 3422773267) (lf 981868287690981400) (lf 3422773267) (lf 3422773267)) (node (lf 35738356244535) (lf 918839882200645684) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029942616103) (lf 1130511267736879112) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375425) (lf 7231790286609372577804) (lf 3375425) (lf 3375425))) (node (node (lf 972878684850651272) (lf 85769021194268) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 56630687883331) (lf 109956800512054) (lf 56630687883331) (lf 56630687883331)) (node (lf 130307430383788) (lf 137999044313114) (lf 130307430383788) (lf 130307430383788)) (node (lf 3375473) (lf 936857584076898324) (lf 3375473) (lf 3375473))) (node (node (lf 11476983971) (lf 119859653066816) (lf 11476983971) (lf 11476983971)) (node (lf 8707854109071898132620) (lf 8412634137495366893632) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16712130791) (lf 134704671309866) (lf 16712130791) (lf 16712130791)) (node (lf 16643981323) (lf 828753601907441700) (lf 16643981323) (lf 16643981323)))) (node (node (node (lf 73735) (lf 702645111867277336) (lf 8560199086184591867974) (lf 73735)) (node (lf 3288702993) (lf 900814489246040108) (lf 3288702993) (lf 3288702993)) (node (lf 23623114846) (lf 1035947767908483158) (lf 23623114846) (lf 23623114846)) (node (lf 3195163) (lf 936831194992132104) (lf 3195163) (lf 3195163))) (node (node (lf 46732801187861) (lf 105563585773596) (lf 46732801187861) (lf 46732801187861)) (node (lf 175926223028256) (lf 1008918473160097844) (lf 175926223028256) (lf 175926223028256)) (node (lf 8781695141208057757862) (lf 1130496974353940492) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424585) (lf 101164465258508) (lf 3424585) (lf 3424585))) (node (node (lf 1286173) (lf 105564659515436) (lf 1286173) (lf 1286173)) (node (lf 119311039013063) (lf 126450682986550) (lf 119311039013063) (lf 119311039013063)) (node (lf 1657385143260479536) (lf 16443179040) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 3506553) (lf 972874286601994262) (lf 3506553) (lf 3506553))) (node (node (lf 125355869642914) (lf 13690912844) (lf 125355869642914) (lf 125355869642914)) (node (lf 123709085556937) (lf 981890278997311552) (lf 123709085556937) (lf 123709085556937)) (node (lf 9445854496202495295672) (lf 13960151157) (lf 9445854496202495295672) (lf 9445854496202495295672)) (node (lf 136347495333899) (lf 118759605190694) (lf 136347495333899) (lf 136347495333899)))) (node (node (node (lf 106507) (lf 136349643374616) (lf 106507) (lf 106507)) (node (lf 1387172460461703188) (lf 1026915279752052780) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 7181475939) (lf 1026940568922259546) (lf 7181475939) (lf 7181475939)) (node (lf 3309861) (lf 114361558433800) (lf 3309861) (lf 3309861))) (node (node (lf 47832446984211) (lf 864776894657495068) (lf 47832446984211) (lf 47832446984211)) (node (lf 14161584323) (lf 7114244148) (lf 14161584323) (lf 14161584323)) (node (lf 136904835899593) (lf 1103472078591655956) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424599) (lf 8560172032700990390284) (lf 3424599) (lf 3424599))) (node (node (lf 120956816408716) (lf 688180) (lf 120956816408716) (lf 120956816408716)) (node (lf 7969930299079227113608) (lf 125351439925302) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2007267) (lf 1130512369127571492) (lf 2007267) (lf 2007267)) (node (lf 3506559) (lf 1044953870872936470) (lf 3506559) (lf 3506559))) (node (node (lf 58827831877675) (lf 15301640278) (lf 58827831877675) (lf 58827831877675)) (node (lf 12544308434414017740820) (lf 9150566955237920948296) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986733119) (lf 1103490773510832196) (lf 7986733119) (lf 7986733119)) (node (lf 1026922976333217803) (lf 999900284157935664) (lf 1026922976333217803) (lf 1026922976333217803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 123151745449991) (lf 999907981276201030) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 94563637559340) (lf 97318390292645) (lf 97318390292645)) (node (lf 50033349713947) (lf 8486484170782192386124) (lf 50033349713947) (lf 50033349713947)) (node (lf 3514795) (lf 1130525565817438282) (lf 3514795) (lf 3514795))) (node (node (lf 9961448981879765155846) (lf 7527172385566955733016) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 1414164371814563866) (lf 109955995058228) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 107598678076773038304034852) (lf 1130485978969063432) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3359031) (lf 1044953869933412360) (lf 3359031) (lf 3359031))) (node (node (lf 101715094462601) (lf 8412553052910864777244) (lf 101715094462601) (lf 101715094462601)) (node (lf 125907840311491) (lf 1035930175722176566) (lf 125907840311491) (lf 125907840311491)) (node (lf 7315742821) (lf 1130496975025029142) (lf 7315742821) (lf 7315742821)) (node (lf 3539301) (lf 8191120062033862934548) (lf 3539301) (lf 3539301))) (node (node (lf 87046201075363972919820304) (lf 105565599039546) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12249124496039062568972) (lf 8486484160886587736122) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007269) (lf 138003206160422) (lf 2007269) (lf 2007269)) (node (lf 981870486713761803) (lf 13960151072) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 4630683653) (lf 1117015860944044039) (lf 999917877283504190) (lf 4630683653)) (node (lf 4228259887) (lf 94565113970732) (lf 4228259887) (lf 4228259887)) (node (lf 14832738461) (lf 1026940568519524436) (lf 14832738461) (lf 14832738461)) (node (lf 3326223) (lf 1071984262515638376) (lf 3326223) (lf 3326223))) (node (node (lf 12013707411) (lf 1116976278525362200) (lf 12013707411) (lf 12013707411)) (node (lf 4228341815) (lf 105560230330420) (lf 4228341815) (lf 4228341815)) (node (lf 65428391780391) (lf 134704134160392) (lf 65428391780391) (lf 65428391780391)) (node (lf 3506497) (lf 972858892767887372) (lf 3506497) (lf 3506497))) (node (node (lf 85232590831888008332066826) (lf 8265123215508996046876) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12027736550504384708614) (lf 109958276907062) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 909415) (lf 1130500273828397082) (lf 909415) (lf 909415)) (node (lf 3482023) (lf 999917874464931860) (lf 3482023) (lf 3482023))) (node (node (lf 15235113123) (lf 12885770304) (lf 15235113123) (lf 15235113123)) (node (lf 1712327) (lf 981890277923520576) (lf 1712327) (lf 1712327)) (node (lf 1693419988264583272) (lf 134702523875376) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 94563771711499) (lf 114361558663204) (lf 94563771711499) (lf 94563771711499)))) (node (node (node (lf 1122313) (lf 10200989720) (lf 8781695123058330501190) (lf 1122313)) (node (lf 1573041) (lf 8265060173910305767468) (lf 1573041) (lf 1573041)) (node (lf 123710025212113) (lf 1035951066443415638) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375389) (lf 101164196823048) (lf 3375389) (lf 3375389))) (node (node (lf 86321931657363) (lf 119857237147676) (lf 86321931657363) (lf 86321931657363)) (node (lf 141300197695665) (lf 1117004865827602484) (lf 141300197695665) (lf 141300197695665)) (node (lf 1908841) (lf 1103490769752735756) (lf 1908841) (lf 1908841)) (node (lf 3342667) (lf 7010528436916257636364) (lf 3342667) (lf 3342667))) (node (node (lf 18143888187405) (lf 11543429164) (lf 18143888187405) (lf 18143888187405)) (node (lf 119310502125705) (lf 123151745466422) (lf 119310502125705) (lf 119310502125705)) (node (lf 974965) (lf 16443441184) (lf 974965) (lf 974965)) (node (lf 3375485) (lf 118759605059606) (lf 3375485) (lf 3375485))) (node (node (lf 125355869642884) (lf 126457528238156) (lf 125355869642884) (lf 125355869642884)) (node (lf 6107603027) (lf 1008911876761583680) (lf 6107603027) (lf 6107603027)) (node (lf 2105595) (lf 16846094520) (lf 2105595) (lf 2105595)) (node (lf 112155286749195) (lf 936857585284857894) (lf 112155286749195) (lf 112155286749195)))) (node (node (node (lf 1155085) (lf 8486276976612030644248) (lf 1155085) (lf 1155085)) (node (lf 34638307581975) (lf 8265123224305089069100) (lf 34638307581975) (lf 34638307581975)) (node (lf 6913024067) (lf 1026943867457142880) (lf 6913024067) (lf 6913024067)) (node (lf 3260711) (lf 1071957875511640072) (lf 3260711) (lf 3260711))) (node (node (lf 84023517546408279781031942) (lf 1035913683047710748) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15235342531) (lf 1035947767908483124) (lf 15235342531) (lf 15235342531)) (node (lf 1117020816129425608) (lf 1103478675661520916) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3440987) (lf 1044953870201847820) (lf 3440987) (lf 3440987))) (node (node (lf 2214846487) (lf 15301640244) (lf 2214846487) (lf 2214846487)) (node (lf 1663051) (lf 7527136375461634375738) (lf 1663051) (lf 1663051)) (node (lf 2023651) (lf 134704671260708) (lf 2023651) (lf 2023651)) (node (lf 837753097467133963) (lf 828753601236353050) (lf 837753097467133963) (lf 837753097467133963))) (node (node (lf 90068884532267569981440010) (lf 123159932829786) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12618104422856248672326) (lf 1035937872572366920) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 210014640521278) (lf 1130531062973005892) (lf 210014640521278) (lf 210014640521278)) (node (lf 105558888153099) (lf 8560172052492199690288) (lf 105558888153099) (lf 105558888153099))))) (node (node (node (node (lf 1335443) (lf 119852807929867) (lf 14497218744) (lf 1335443)) (node (lf 130303739125901) (lf 94565113954348) (lf 130303739125901) (lf 130303739125901)) (node (lf 1558295504352788506) (lf 9150593979034708475980) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227913) (lf 134705074274398) (lf 3227913) (lf 3227913))) (node (node (lf 2214731785) (lf 900803495471939608) (lf 2214731785) (lf 2214731785)) (node (lf 105015911211163) (lf 119852807667764) (lf 105015911211163) (lf 105015911211163)) (node (lf 9003074085041039229124) (lf 1130494775062216712) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391803) (lf 5682263784414951669772) (lf 3391803) (lf 3391803))) (node (node (lf 119307280490633) (lf 864776897476165660) (lf 119307280490633) (lf 119307280490633)) (node (lf 125907840311429) (lf 105558753935414) (lf 125907840311429) (lf 125907840311429)) (node (lf 893005) (lf 1130512368188047382) (lf 893005) (lf 893005)) (node (lf 3228009) (lf 114361558532116) (lf 3228009) (lf 3228009))) (node (node (lf 2617548835) (lf 123157785346106) (lf 2617548835) (lf 2617548835)) (node (lf 130305886871693) (lf 1035930175990972474) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147479) (lf 1103512761730449446) (lf 8121147479) (lf 8121147479)) (node (lf 425995) (lf 130854232637472) (lf 425995) (lf 425995)))) (node (node (node (lf 11074084997) (lf 85772107743256) (lf 936859786321412164) (lf 11074084997)) (node (lf 7449468971) (lf 837764095804915756) (lf 7449468971) (lf 7449468971)) (node (lf 53332690034719) (lf 123152416637012) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162391) (lf 828739306377019400) (lf 3162391) (lf 3162391))) (node (node (lf 14161207443) (lf 9150566928849641881624) (lf 14161207443) (lf 14161207443)) (node (lf 12886466746) (lf 109956934729780) (lf 12886466746) (lf 12886466746)) (node (lf 128108608643271) (lf 1130525561388253192) (lf 128108608643271) (lf 128108608643271)) (node (lf 3227973) (lf 972859992279531532) (lf 3227973) (lf 3227973))) (node (node (lf 120407060603027) (lf 9150566931048665137180) (lf 120407060603027) (lf 120407060603027)) (node (lf 57729259987013) (lf 1026932871938015286) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076833839) (lf 1130514567479771162) (lf 61030076833839) (lf 61030076833839)) (node (lf 3424627) (lf 118757322391574) (lf 3424627) (lf 3424627))) (node (node (lf 29140078338053) (lf 13422477384) (lf 29140078338053) (lf 29140078338053)) (node (lf 1827019) (lf 981890277923536960) (lf 1827019) (lf 1827019)) (node (lf 136905775325369) (lf 138002669371440) (lf 136905775325369) (lf 136905775325369)) (node (lf 105557411659787) (lf 8781695104366632828964) (lf 105557411659787) (lf 105557411659787)))) (node (node (node (lf 9740205138888510980100) (lf 112160387203096) (lf 130856380924014) (lf 9740205138888510980100)) (node (lf 3959857203) (lf 94563772039212) (lf 3959857203) (lf 3959857203)) (node (lf 9445746397716005191888) (lf 1117018059967332438) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3522845) (lf 118756382867464) (lf 3522845) (lf 3522845))) (node (node (lf 85772108734610) (lf 10469851164) (lf 85772108734610) (lf 85772108734610)) (node (lf 140750441873584) (lf 125351037141044) (lf 140750441873584) (lf 140750441873584)) (node (lf 7047274569) (lf 134704671064076) (lf 7047274569) (lf 7047274569)) (node (lf 3375445) (lf 936845488911941644) (lf 3375445) (lf 3375445))) (node (node (lf 1279038238836817932) (lf 126455380754476) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 128107668906181) (lf 136347495612470) (lf 128107668906181) (lf 128107668906181)) (node (lf 974931) (lf 138004682096672) (lf 974931) (lf 974931)) (node (lf 3473789) (lf 7305766419586253045782) (lf 3473789) (lf 3473789))) (node (node (lf 10847144912193109417990) (lf 14630469716) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6107586627) (lf 9150503904843137646664) (lf 6107586627) (lf 6107586627)) (node (lf 2105581) (lf 1130514569895690302) (lf 2105581) (lf 2105581)) (node (lf 123151745204235) (lf 114361558712362) (lf 123151745204235) (lf 123151745204235)))) (node (node (node (lf 81000833945388945089052676) (lf 1035911484024455192) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11437512780695877238806) (lf 9150566939844758159404) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15369789635) (lf 9150621013826612281444) (lf 15369789635) (lf 15369789635)) (node (lf 3457325) (lf 8560145008904202862600) (lf 3457325) (lf 3457325))) (node (node (lf 1245335) (lf 864776894657511452) (lf 1245335) (lf 1245335)) (node (lf 1613893) (lf 123152416636980) (lf 1613893) (lf 1613893)) (node (lf 59930565173323) (lf 1130512368053829652) (lf 59930565173323) (lf 59930565173323)) (node (lf 3318163) (lf 972859992816402452) (lf 3318163) (lf 3318163))) (node (node (lf 4228112411) (lf 12482723894) (lf 4228112411) (lf 4228112411)) (node (lf 12175328511995280900106) (lf 8412580091001303466042) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 2056403) (lf 1103478676869480486) (lf 2056403) (lf 2056403)) (node (lf 981868287690473483) (lf 114361558581274) (lf 981868287690473483) (lf 981868287690473483))) (node (node (lf 12483657899) (lf 136354072559706) (lf 12483657899) (lf 12483657899)) (node (lf 123709622395033) (lf 981896874993287244) (lf 123709622395033) (lf 123709622395033)) (node (lf 17248821441) (lf 138002669551686) (lf 17248821441) (lf 17248821441)) (node (lf 105560230330375) (lf 882809992917844030) (lf 105560230330375) (lf 105560230330375)))))) (node (node (node (node (node (lf 286725) (lf 112155958018059) (lf 1071961177267748926) (lf 286725)) (node (lf 26941055131661) (lf 126459138850916) (lf 26941055131661) (lf 26941055131661)) (node (lf 136354476007576) (lf 981896874993303628) (lf 136354476007576) (lf 136354476007576)) (node (lf 3227907) (lf 1130531063107223622) (lf 3227907) (lf 3227907))) (node (node (lf 112711552966797) (lf 83568655515672) (lf 112711552966797) (lf 112711552966797)) (node (lf 16644513944) (lf 8486529189186280128556) (lf 16644513944) (lf 16644513944)) (node (lf 1876069) (lf 138000118751274) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 972886380290555912) (lf 3309873) (lf 3309873))) (node (node (lf 18143619768329) (lf 1026906483658768412) (lf 18143619768329) (lf 18143619768329)) (node (lf 55531042054213) (lf 136347495776308) (lf 55531042054213) (lf 55531042054213)) (node (lf 58830516477995) (lf 138003206012948) (lf 58830516477995) (lf 58830516477995)) (node (lf 3514795) (lf 114359141662740) (lf 3514795) (lf 3514795))) (node (node (lf 35736342732825) (lf 704566) (lf 35736342732825) (lf 35736342732825)) (node (lf 119860459299010) (lf 918836585679126586) (lf 119860459299010) (lf 119860459299010)) (node (lf 9224480056518695862450) (lf 1130507971215212582) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 85765531074571) (lf 1071971070859132954) (lf 85765531074571) (lf 85765531074571)))) (node (node (node (lf 872488965) (lf 1026940568519524363) (lf 127557845844072) (lf 872488965)) (node (lf 792728653582860428) (lf 918828887084285996) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9224362949183415074970) (lf 1117004865827848268) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244301) (lf 138004682899566) (lf 3244301) (lf 3244301))) (node (node (lf 1812111379) (lf 1035911484024717336) (lf 1812111379) (lf 1812111379)) (node (lf 1126002723126591642) (lf 864793387331960884) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1892455) (lf 138001058430984) (lf 1892455) (lf 1892455)) (node (lf 3244351) (lf 6493920523659648335884) (lf 3244351) (lf 3244351))) (node (node (lf 972878684850667668) (lf 981870486714220572) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1026932878649892996) (lf 1035933474257109046) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15906676941) (lf 1130525562327777302) (lf 15906676941) (lf 15906676941)) (node (lf 3506539) (lf 936856484565254164) (lf 3506539) (lf 3506539))) (node (node (lf 11208532131) (lf 112163071557696) (lf 11208532131) (lf 11208532131)) (node (lf 121509793800333) (lf 918839882737614912) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986798679) (lf 1130512369530224682) (lf 7986798679) (lf 7986798679)) (node (lf 688139) (lf 127557308317728) (lf 688139) (lf 688139)))) (node (node (node (lf 11074183301) (lf 8043483061248158040088) (lf 1071971073677705284) (lf 11074183301)) (node (lf 35737416622125) (lf 8043645201829859950636) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101321435) (lf 136347495776340) (lf 15101321435) (lf 15101321435)) (node (lf 3326231) (lf 972858892499451912) (lf 3326231) (lf 3326231))) (node (node (lf 29139004497941) (lf 94568469331996) (lf 29139004497941) (lf 29139004497941)) (node (lf 1581121) (lf 1117002666804314164) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 1130488178260787212) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293511) (lf 972862191302819852) (lf 3293511) (lf 3293511))) (node (node (lf 119859250954395) (lf 11543150636) (lf 119859250954395) (lf 119859250954395)) (node (lf 114912455614661) (lf 119852807913526) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449944113) (lf 137999849668640) (lf 7449944113) (lf 7449944113)) (node (lf 3424633) (lf 972868789043773462) (lf 3424633) (lf 3424633))) (node (node (lf 125905692565667) (lf 13422641224) (lf 125905692565667) (lf 125905692565667)) (node (lf 1071978771065159878) (lf 8265123235300205346880) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9445854497302812360888) (lf 1130534360165761072) (lf 9445854497302812360888) (lf 9445854497302812360888)) (node (lf 119852807651339) (lf 891813892429758502) (lf 119852807651339) (lf 119852807651339)))) (node (node (node (lf 13422895236) (lf 125354526933016) (lf 13422895236) (lf 13422895236)) (node (lf 12550824099) (lf 94565114216492) (lf 12550824099) (lf 12550824099)) (node (lf 1153045214430691536) (lf 1008926170412744794) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3178789) (lf 8560054936911655288840) (lf 3178789) (lf 3178789))) (node (node (lf 47830433718291) (lf 774704904928591900) (lf 47830433718291) (lf 47830433718291)) (node (lf 5033746499) (lf 123151745466420) (lf 5033746499) (lf 5033746499)) (node (lf 136904835916005) (lf 1130488178797658132) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539285) (lf 118759604977676) (lf 3539285) (lf 3539285))) (node (node (lf 121506572181645) (lf 12885426228) (lf 121506572181645) (lf 121506572181645)) (node (lf 128107132035209) (lf 1117012562409111606) (lf 128107132035209) (lf 128107132035209)) (node (lf 13651122103079349665842) (lf 1130507971080994852) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 3408255) (lf 972888580253368342) (lf 3408255) (lf 3408255))) (node (node (lf 15436406946) (lf 16643981396) (lf 15436406946) (lf 15436406946)) (node (lf 46734814781461) (lf 109958277021768) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058959936815324) (lf 1103509464806129726) (lf 1153058959936815324) (lf 1153058959936815324)) (node (lf 102260219002891) (lf 891813893100847152) (lf 102260219002891) (lf 102260219002891))))) (node (node (node (node (lf 286739) (lf 112157300195339) (lf 1071964475802632260) (lf 286739)) (node (lf 11068532859376786292772) (lf 136354877866086) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232909905995) (lf 1117004865827684428) (lf 52232909905995) (lf 52232909905995)) (node (lf 3318163) (lf 138002669584458) (lf 3318163) (lf 3318163))) (node (node (lf 918828892453707908) (lf 83569997692952) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 34638576050203) (lf 1116987273641803820) (lf 34638576050203) (lf 34638576050203)) (node (lf 107598678076773038304280644) (lf 138004682154094) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473717) (lf 999913475613114376) (lf 3473717) (lf 3473717))) (node (node (lf 84122774184073) (lf 7527109337371195686940) (lf 84122774184073) (lf 84122774184073)) (node (lf 97926681079912863791333380) (lf 102260353220662) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13355929156955920744490) (lf 1130534358286712852) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3424613) (lf 8560027921910960783380) (lf 3424613) (lf 3424613))) (node (node (lf 87045020344130017658339344) (lf 15435874358) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 59928551710733) (lf 102261695627322) (lf 59928551710733) (lf 59928551710733)) (node (lf 958549) (lf 134704134406182) (lf 958549) (lf 958549)) (node (lf 918820090991050763) (lf 101166881308704) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 1409392645) (lf 1117012562409111563) (lf 7305793463174249873470) (lf 1409392645)) (node (lf 1062946280693858444) (lf 1008900880973873196) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14832853149) (lf 7114244180) (lf 14832853149) (lf 14832853149)) (node (lf 3244303) (lf 1103509466953613406) (lf 3244303) (lf 3244303))) (node (node (lf 5570256915) (lf 1008889885857857560) (lf 5570256915) (lf 5570256915)) (node (lf 4362592315) (lf 105558753935412) (lf 4362592315) (lf 4362592315)) (node (lf 57731273252903) (lf 1103490769484300296) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408193) (lf 7305577262904345001996) (lf 3408193) (lf 3408193))) (node (node (lf 1269787) (lf 1116978477548601372) (lf 1269787) (lf 1269787)) (node (lf 12027664485213765386246) (lf 109956934729782) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1957999) (lf 1130493676758532122) (lf 1957999) (lf 1957999)) (node (lf 3408241) (lf 972886381095862292) (lf 3408241) (lf 3408241))) (node (node (lf 12013854883) (lf 123158187999296) (lf 12013854883) (lf 12013854883)) (node (lf 8707854107422429315212) (lf 8486421113790339317824) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16645021926) (lf 1130525563669954602) (lf 16645021926) (lf 16645021926)) (node (lf 94561624227851) (lf 972870989006585892) (lf 94561624227851) (lf 94561624227851)))) (node (node (node (lf 188423) (lf 9150287705672744402968) (lf 1044949476047650886) (lf 188423)) (node (lf 4362477585) (lf 8043681230626878980140) (lf 4362477585) (lf 4362477585)) (node (lf 193520556818464) (lf 119853881704534) (lf 193520556818464) (lf 193520556818464)) (node (lf 3244315) (lf 972859992011096072) (lf 3244315) (lf 3244315))) (node (node (lf 46732801122309) (lf 109961632350236) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115691389105) (lf 1026932871938015284) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076843046387410583718) (lf 1130500272888872972) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457353) (lf 118756651302924) (lf 3457353) (lf 3457353))) (node (node (lf 18143888236565) (lf 109962706092076) (lf 18143888236565) (lf 18143888236565)) (node (lf 128107132035271) (lf 7114227766) (lf 128107132035271) (lf 128107132035271)) (node (lf 202317522370608) (lf 138001460477984) (lf 202317522370608) (lf 202317522370608)) (node (lf 3539321) (lf 855785094336987158) (lf 3539321) (lf 3539321))) (node (node (lf 1026915284114751620) (lf 119860458373196) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 123159329734856) (lf 9150566950839874437184) (lf 123159329734856) (lf 123159329734856)) (node (lf 2056411) (lf 16443375800) (lf 2056411) (lf 2056411)) (node (lf 102258474139659) (lf 999900283486847014) (lf 102258474139659) (lf 102258474139659)))) (node (node (node (lf 221195) (lf 774702702281457688) (lf 221195) (lf 221195)) (node (lf 11363716796102272647188) (lf 1035922479141011500) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6778806339) (lf 9150612001129799385178) (lf 6778806339) (lf 6778806339)) (node (lf 3162407) (lf 118759604944904) (lf 3162407) (lf 3162407))) (node (node (lf 84022336846697872777953286) (lf 85767544537116) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15235326147) (lf 136347495612468) (lf 15235326147) (lf 15235326147)) (node (lf 1117020816129425608) (lf 1130493676355878932) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3490135) (lf 8191264172823892541452) (lf 3490135) (lf 3490135))) (node (node (lf 990878240020267148) (lf 704564) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8560226109437932765320) (lf 1117018059967332406) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2007251) (lf 1130514568150859812) (lf 2007251) (lf 2007251)) (node (lf 3539327) (lf 1071975468637208598) (lf 3539327) (lf 3539327))) (node (node (lf 90067113590792198824411146) (lf 15435874390) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1531287650685190164) (lf 9150593976835685220424) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 7449862207) (lf 134704134651972) (lf 7449862207) (lf 7449862207)) (node (lf 102261695397899) (lf 1044936280431722544) (lf 102261695397899) (lf 102261695397899))))) (node (node (node (node (lf 1204357) (lf 123151745449995) (lf 1044943977549987910) (lf 1204357)) (node (lf 97318390292621) (lf 981879282806980652) (lf 97318390292621) (lf 97318390292621)) (node (lf 1558297154224275530) (lf 981896876067078220) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3383707) (lf 1130534361910591562) (lf 3383707) (lf 3383707))) (node (node (lf 1140957193) (lf 900803493995544600) (lf 1140957193) (lf 1140957193)) (node (lf 1414162721943142426) (lf 112155286749236) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 130307766132963) (lf 1130488177992351752) (lf 130307766132963) (lf 130307766132963)) (node (lf 3408183) (lf 1071975467697684488) (lf 3408183) (lf 3408183))) (node (node (lf 119307280507017) (lf 837755299711893532) (lf 119307280507017) (lf 119307280507017)) (node (lf 125907840344261) (lf 102261695397942) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315742797) (lf 134702523662358) (lf 7315742797) (lf 7315742797)) (node (lf 3359079) (lf 855785094202769428) (lf 3359079) (lf 3359079))) (node (node (lf 87046201075363972919787536) (lf 12482936890) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1495254455082844172) (lf 981886980462428218) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 2023543) (lf 1130525563401519142) (lf 2023543) (lf 2023543)) (node (lf 1008892084880637963) (lf 14497021984) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 4630814725) (lf 1117015860944044043) (lf 1044953873557291070) (lf 4630814725)) (node (lf 7449485359) (lf 1116987273641377836) (lf 7449485359) (lf 7449485359)) (node (lf 1826911) (lf 1035947767908483156) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 1103512766159634536) (lf 3195157) (lf 3195157))) (node (node (lf 14161191059) (lf 8265123213309972791320) (lf 14161191059) (lf 14161191059)) (node (lf 4228341807) (lf 1116998268757737524) (lf 4228341807) (lf 4228341807)) (node (lf 61029808136231) (lf 138002669043720) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522881) (lf 8191020978444014092300) (lf 3522881) (lf 3522881))) (node (node (lf 85232590957989897477251082) (lf 8412697168098940895260) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15503794375) (lf 112155823800374) (lf 15503794375) (lf 15503794375)) (node (lf 7449927727) (lf 1130507970409906202) (lf 7449927727) (lf 7449927727)) (node (lf 3506545) (lf 1044953870738718740) (lf 3506545) (lf 3506545))) (node (node (lf 8338730055520019054755) (lf 136352327729216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1827025) (lf 1035933474257272896) (lf 1827025) (lf 1827025)) (node (lf 206716307161204) (lf 1130507971886301232) (lf 206716307161204) (lf 206716307161204)) (node (lf 1008900880973791243) (lf 8560172045895129923620) (lf 1008900880973791243) (lf 1008900880973791243)))) (node (node (node (lf 40133852274697) (lf 102264782405656) (lf 999913480042299466) (lf 40133852274697)) (node (lf 12886352044) (lf 8412634126500250615852) (lf 12886352044) (lf 12886352044)) (node (lf 123710025179345) (lf 123152416637014) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440925) (lf 882780298318970888) (lf 3440925) (lf 3440925))) (node (node (lf 86321931657349) (lf 123155772080156) (lf 86321931657349) (lf 86321931657349)) (node (lf 1153027620231119024) (lf 5772050484) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047274597) (lf 1130514566540247052) (lf 7047274597) (lf 7047274597)) (node (lf 3375437) (lf 7453250294686092181516) (lf 3375437) (lf 3375437))) (node (node (lf 10477894764999764770828) (lf 119858310889516) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 119311039013061) (lf 125351037157430) (lf 119311039013061) (lf 119311039013061)) (node (lf 958563) (lf 16846094368) (lf 958563) (lf 958563)) (node (lf 3391869) (lf 999900282413105174) (lf 3391869) (lf 3391869))) (node (node (lf 56628540203047) (lf 13691076684) (lf 56628540203047) (lf 56628540203047)) (node (lf 5704933443) (lf 1026926275271098432) (lf 5704933443) (lf 5704933443)) (node (lf 2056429) (lf 138003608961118) (lf 2056429) (lf 2056429)) (node (lf 5637586955) (lf 1044949473900167206) (lf 5637586955) (lf 5637586955)))) (node (node (node (lf 42334217707533) (lf 83566508015640) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424633159703) (lf 8412697176895033917484) (lf 65424633159703) (lf 65424633159703)) (node (lf 7181459523) (lf 9150612004428334268512) (lf 7181459523) (lf 7181459523)) (node (lf 3309863) (lf 7231979435594699227144) (lf 3309863) (lf 3309863))) (node (node (lf 10201784466) (lf 85769020932124) (lf 10201784466) (lf 10201784466)) (node (lf 14161633475) (lf 119853881704500) (lf 14161633475) (lf 14161633475)) (node (lf 136355080093896) (lf 134702523645972) (lf 136355080093896) (lf 136355080093896)) (node (lf 3473755) (lf 828744804740546580) (lf 3473755) (lf 3473755))) (node (node (lf 4228128799) (lf 15435874356) (lf 4228128799) (lf 4228128799)) (node (lf 58829979623499) (lf 864793388674187322) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023635) (lf 1103509463061299236) (lf 2023635) (lf 2023635)) (node (lf 918817891967762443) (lf 936842191316533274) (lf 918817891967762443) (lf 918817891967762443))) (node (node (lf 102815948431523) (lf 125358956118106) (lf 102815948431523) (lf 102815948431523)) (node (lf 12618104422856248672278) (lf 9150620998433449492552) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 210014103650366) (lf 1130534361507938372) (lf 210014103650366) (lf 210014103650366)) (node (lf 981890277923356679) (lf 1071971072335527984) (lf 981890277923356679) (lf 981890277923356679))))) (node (node (node (node (lf 1597587) (lf 123151745466379) (lf 122059750834270) (lf 1597587)) (node (lf 97318390243469) (lf 1116987273641361452) (lf 97318390243469) (lf 97318390243469)) (node (lf 12765570287405265141786) (lf 1026932872340865100) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260681) (lf 138003609157726) (lf 3260681) (lf 3260681))) (node (node (lf 3288473609) (lf 918817892505059352) (lf 3288473609) (lf 3288473609)) (node (lf 102816351084699) (lf 125351036895284) (lf 102816351084699) (lf 102816351084699)) (node (lf 9003074085041039229092) (lf 1130496974085505032) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440955) (lf 666609712812425228) (lf 3440955) (lf 3440955))) (node (node (lf 119309428007061) (lf 918820091528314908) (lf 119309428007061) (lf 119309428007061)) (node (lf 1026932878649893058) (lf 105558888153142) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 892973) (lf 1130514567211335702) (lf 892973) (lf 892973)) (node (lf 3359083) (lf 118759605043220) (lf 3359083) (lf 3359083))) (node (node (lf 2885984291) (lf 125356808634426) (lf 2885984291) (lf 2885984291)) (node (lf 121510062301381) (lf 1116994970223198266) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121147447) (lf 1130534359494672422) (lf 8121147447) (lf 8121147447)) (node (lf 12482723851) (lf 891820483057057824) (lf 12482723851) (lf 12482723851)))) (node (node (node (lf 13221568645) (lf 6346382606463792283672) (lf 8560199085085080240196) (lf 13221568645)) (node (lf 4228243495) (lf 7379562415175108132908) (lf 4228243495) (lf 4228243495)) (node (lf 6510338135) (lf 1117015860944044116) (lf 6510338135) (lf 6510338135)) (node (lf 3211543) (lf 936825697433911304) (lf 3211543) (lf 3211543))) (node (node (lf 12013756563) (lf 8486511163792654336024) (lf 12013756563) (lf 12013756563)) (node (lf 12886466746) (lf 981894675969933364) (lf 12886466746) (lf 12886466746)) (node (lf 135805726957799) (lf 1103509461182251016) (lf 135805726957799) (lf 135805726957799)) (node (lf 3162439) (lf 828747003226963980) (lf 3162439) (lf 3162439))) (node (node (lf 120409073885339) (lf 8486511165991677591580) (lf 120409073885339) (lf 120409073885339)) (node (lf 40136939708425) (lf 1035940071326974006) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960495) (lf 138002669191194) (lf 7449960495) (lf 7449960495)) (node (lf 3506547) (lf 1044917583901622294) (lf 3506547) (lf 3506547))) (node (node (lf 55528894341157) (lf 119860189937736) (lf 55528894341157) (lf 55528894341157)) (node (lf 1958091) (lf 1026926274868330560) (lf 1958091) (lf 1958091)) (node (lf 141303956185305) (lf 134704671359024) (lf 141303956185305) (lf 141303956185305)) (node (lf 109955995041803) (lf 828755801064947750) (lf 109955995041803) (lf 109955995041803)))) (node (node (node (lf 9740205143286557491204) (lf 10201235480) (lf 1044957173300133982) (lf 9740205143286557491204)) (node (lf 3557187603) (lf 981879282807242796) (lf 3557187603) (lf 3557187603)) (node (lf 1013431976714764496) (lf 126450951569494) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178785) (lf 1044909887320227848) (lf 3178785) (lf 3178785))) (node (node (lf 83572884127876) (lf 136349911810076) (lf 83572884127876) (lf 83572884127876)) (node (lf 1597507) (lf 126450682986548) (lf 1597507) (lf 1597507)) (node (lf 8121032805) (lf 1130525561656688652) (lf 8121032805) (lf 8121032805)) (node (lf 3391829) (lf 855785093665898508) (lf 3391829) (lf 3391829))) (node (node (lf 1279039888305586188) (lf 11543593004) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 119310502109321) (lf 1008926169741606966) (lf 119310502109321) (lf 119310502109321)) (node (lf 974899) (lf 1130494776941264932) (lf 974899) (lf 974899)) (node (lf 3506557) (lf 972881983183503382) (lf 3506557) (lf 3506557))) (node (node (lf 88859811120685952352403462) (lf 15033172052) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107586579) (lf 109956934828104) (lf 6107586579) (lf 6107586579)) (node (lf 2105565) (lf 138002669486142) (lf 2105565) (lf 2105565)) (node (lf 7113981963) (lf 8191210146121038413866) (lf 7113981963) (lf 7113981963)))) (node (node (node (lf 81000834017446539126980612) (lf 83569997676568) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 136902151184537) (lf 8412724198492798189612) (lf 136902151184537) (lf 136902151184537)) (node (lf 15369789603) (lf 1117018059967381604) (lf 15369789603) (lf 15369789603)) (node (lf 3522861) (lf 936856483759947784) (lf 3522861) (lf 3522861))) (node (node (lf 1237138) (lf 85767544553500) (lf 1237138) (lf 1237138)) (node (lf 46734412128323) (lf 1117015860944044084) (lf 46734412128323) (lf 46734412128323)) (node (lf 59930564976683) (lf 1130514567077117972) (lf 59930564976683) (lf 59930564976683)) (node (lf 3375457) (lf 8559964871516177481748) (lf 3375457) (lf 3375457))) (node (node (lf 6375596059) (lf 12885426230) (lf 6375596059) (lf 6375596059)) (node (lf 12175328519691862294538) (lf 8486367067296275890234) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2056371) (lf 1130500274633703462) (lf 2056371) (lf 2056371)) (node (lf 1008889885857349643) (lf 1044936278955327514) (lf 1008889885857349643) (lf 1008889885857349643))) (node (node (lf 102266125508770) (lf 125359358771296) (lf 102266125508770) (lf 102266125508770)) (node (lf 136904298930329) (lf 1008918473160163404) (lf 136904298930329) (lf 136904298930329)) (node (lf 141303889002688) (lf 134704671539270) (lf 141303889002688) (lf 141303889002688)) (node (lf 105560230330379) (lf 891817192172601406) (lf 105560230330379) (lf 105560230330379)))))) (node (node (node (node (node (lf 548869) (lf 981896874993221643) (lf 114362364133444) (lf 548869)) (node (lf 24741897609229) (lf 15301689444) (lf 24741897609229) (lf 24741897609229)) (node (lf 136354006106264) (lf 1008918473160179788) (lf 136354006106264) (lf 136354006106264)) (node (lf 3252619) (lf 1103512763877933126) (lf 3252619) (lf 3252619))) (node (node (lf 94568470126724) (lf 981868287690719256) (lf 94568470126724) (lf 94568470126724)) (node (lf 136352328261784) (lf 1026915280154820652) (lf 136352328261784) (lf 136352328261784)) (node (lf 57731139264581) (lf 138001997799494) (lf 57731139264581) (lf 57731139264581)) (node (lf 3375413) (lf 936859782294880264) (lf 3375413) (lf 3375413))) (node (node (lf 18143619751945) (lf 1035913683047727132) (lf 18143619751945) (lf 18143619751945)) (node (lf 55531042086981) (lf 864793387331960886) (lf 55531042086981) (lf 55531042086981)) (node (lf 13355938164705535475786) (lf 1103509461987557396) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3539297) (lf 118757188173844) (lf 3539297) (lf 3539297))) (node (node (lf 53328528777241) (lf 14630469686) (lf 53328528777241) (lf 53328528777241)) (node (lf 1679437) (lf 981886979388637242) (lf 1679437) (lf 1679437)) (node (lf 2007157) (lf 1103490771497566246) (lf 2007157) (lf 2007157)) (node (lf 837755296490422283) (lf 1044925280483049504) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 1409359877) (lf 119853881704455) (lf 130856380727406) (lf 1409359877)) (node (lf 1062946280693907620) (lf 94563637575724) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9224371956382669815962) (lf 119852807929940) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260685) (lf 134705074339934) (lf 3260685) (lf 3260685))) (node (node (lf 5570207763) (lf 83569997938712) (lf 5570207763) (lf 5570207763)) (node (lf 9224227823600260169882) (lf 102260219002932) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 57731273482279) (lf 1130507969201946632) (lf 57731273482279) (lf 57731273482279)) (node (lf 3277119) (lf 828743704692031500) (lf 3277119) (lf 3277119))) (node (node (lf 7969822186296669536392) (lf 1026906483659014172) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1630279) (lf 105560230330422) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 1103509462121775126) (lf 15906676909) (lf 15906676909)) (node (lf 3539307) (lf 972885281584218132) (lf 3539307) (lf 3539307))) (node (node (lf 11476967587) (lf 12885590080) (lf 11476967587) (lf 11476967587)) (node (lf 130305886822541) (lf 8043699256020504772672) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986798647) (lf 1130514568553513002) (lf 7986798647) (lf 7986798647)) (node (lf 15435874315) (lf 122060286967840) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 13221666949) (lf 8412417942723020161048) (lf 1044953873959944260) (lf 13221666949)) (node (lf 35737416605713) (lf 864785693569187884) (lf 35737416605713) (lf 35737416605713)) (node (lf 15034212570) (lf 1008926169741606998) (lf 15034212570) (lf 15034212570)) (node (lf 3408153) (lf 8559955857719852957704) (lf 3408153) (lf 3408153))) (node (node (lf 46731190542357) (lf 10469408796) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738356162593) (lf 112155823800372) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870068535266394310) (lf 137998104789004) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342663) (lf 8191048000041778364428) (lf 3342663) (lf 3342663))) (node (node (lf 981886983818403986) (lf 11543167020) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 128106595147973) (lf 123151745450038) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315726385) (lf 138000118136864) (lf 7315726385) (lf 7315726385)) (node (lf 3449251) (lf 972870988067061782) (lf 3449251) (lf 3449251))) (node (node (lf 125905692565637) (lf 136352864600136) (lf 125905692565637) (lf 125905692565637)) (node (lf 15101206733) (lf 8412697187890150195264) (lf 15101206733) (lf 15101206733)) (node (lf 9445854497302812229816) (lf 138001461477438) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 125351036878859) (lf 909828290939273254) (lf 125351036878859) (lf 125351036878859)))) (node (node (node (lf 109961364447364) (lf 126454038577176) (lf 109961364447364) (lf 109961364447364)) (node (lf 12550824083) (lf 1116987273641623596) (lf 12550824083) (lf 12550824083)) (node (lf 1859683) (lf 9150593986731289870426) (lf 1859683) (lf 1859683)) (node (lf 3195173) (lf 855785093397463048) (lf 3195173) (lf 3195173))) (node (node (lf 47830836387863) (lf 85765531271196) (lf 47830836387863) (lf 47830836387863)) (node (lf 13356277955) (lf 125351037157428) (lf 13356277955) (lf 13356277955)) (node (lf 128108608659657) (lf 134700106776596) (lf 128108608659657) (lf 128108608659657)) (node (lf 3359063) (lf 1044936278015803404) (lf 3359063) (lf 3359063))) (node (node (lf 86321998758028) (lf 13422362676) (lf 86321998758028) (lf 86321998758028)) (node (lf 128107668906121) (lf 123152416636982) (lf 128107668906121) (lf 128107668906121)) (node (lf 2023669) (lf 1103489671851704356) (lf 2023669) (lf 2023669)) (node (lf 3441023) (lf 118761215672342) (lf 3441023) (lf 3441023))) (node (node (lf 1400875) (lf 14630469718) (lf 1400875) (lf 1400875)) (node (lf 1531287650685304900) (lf 1117002666804428872) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 7986864223) (lf 1130531062570352702) (lf 7986864223) (lf 7986864223)) (node (lf 102260353220619) (lf 114361558761520) (lf 102260353220619) (lf 102260353220619))))) (node (node (node (node (lf 548883) (lf 5772050443) (lf 114362498351174) (lf 548883)) (node (lf 11068532859376786292748) (lf 16643981418) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232909905947) (lf 8265123241897275113548) (lf 52232909905947) (lf 52232909905947)) (node (lf 3449251) (lf 134704671572042) (lf 3449251) (lf 3449251))) (node (node (lf 253969) (lf 837753099212242968) (lf 253969) (lf 253969)) (node (lf 1414164371814629418) (lf 102258474139700) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 107598678076773038304280612) (lf 1103463281693196296) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506485) (lf 1044949471886901256) (lf 3506485) (lf 3506485))) (node (node (lf 101715094462613) (lf 837755298235498524) (lf 101715094462613) (lf 101715094462613)) (node (lf 97926681115941660810297348) (lf 981886979388424246) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941613) (lf 1130488178931875862) (lf 1941613) (lf 1941613)) (node (lf 3457381) (lf 828753600833699860) (lf 3457381) (lf 3457381))) (node (node (lf 87046200935750735069642768) (lf 868406) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1495254455082893380) (lf 8265123232001670463546) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 958517) (lf 138002669289510) (lf 958517) (lf 958517)) (node (lf 85767544340491) (lf 104465953177632) (lf 85767544340491) (lf 85767544340491)))) (node (node (node (lf 2483134469) (lf 1026943867054456843) (lf 8560172060188781084734) (lf 2483134469)) (node (lf 3288719403) (lf 1026915279751790636) (lf 3288719403) (lf 3288719403)) (node (lf 15101305037) (lf 136347495612500) (lf 15101305037) (lf 15101305037)) (node (lf 3260687) (lf 1130531064717836382) (lf 3260687) (lf 3260687))) (node (node (lf 10134659219) (lf 1035911484024733720) (lf 10134659219) (lf 10134659219)) (node (lf 4362592311) (lf 981890277923356724) (lf 4362592311) (lf 4362592311)) (node (lf 61029808365607) (lf 1130512367248523272) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440961) (lf 7453151215494289850380) (lf 3440961) (lf 3440961))) (node (node (lf 50031738724379) (lf 1008892084881113116) (lf 50031738724379) (lf 50031738724379)) (node (lf 12027736542807803314182) (lf 981894675969933366) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449960551) (lf 1130494776270176282) (lf 7449960551) (lf 7449960551)) (node (lf 3441009) (lf 118761215655956) (lf 3441009) (lf 3441009))) (node (node (lf 15235080355) (lf 125357211287616) (lf 15235080355) (lf 15235080355)) (node (lf 8707854109071898083468) (lf 918839884214009920) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2039929) (lf 1130534359763107882) (lf 2039929) (lf 2039929)) (node (lf 837764092583575563) (lf 828759099465662500) (lf 837764092583575563) (lf 837764092583575563)))) (node (node (node (lf 319495) (lf 94568200896536) (lf 1071971073811923014) (lf 319495)) (node (lf 11215908654132681342992) (lf 900814490588217388) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 193520556818464) (lf 1117012562409111638) (lf 193520556818464) (lf 193520556818464)) (node (lf 3277083) (lf 8559964864919107715080) (lf 3277083) (lf 3277083))) (node (node (lf 83417800140907063963435012) (lf 10469670940) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 141300197744825) (lf 1035940071326974004) (lf 141300197744825) (lf 141300197744825)) (node (lf 9076870068535266164902) (lf 134702523580428) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162443) (lf 1071933684510359564) (lf 3162443) (lf 3162443))) (node (node (lf 18143888236557) (lf 112161729380396) (lf 18143888236557) (lf 18143888236557)) (node (lf 114912455614601) (lf 136347495596086) (lf 114912455614601) (lf 114912455614601)) (node (lf 202317522337840) (lf 138002265882656) (lf 202317522337840) (lf 202317522337840)) (node (lf 3187075) (lf 882806692101259286) (lf 3187075) (lf 3187075))) (node (node (lf 125355399856260) (lf 123158993305676) (lf 125355399856260) (lf 125355399856260)) (node (lf 1728595) (lf 8412724209487914467392) (lf 1728595) (lf 1728595)) (node (lf 2056379) (lf 16846028984) (lf 2056379) (lf 2056379)) (node (lf 105557411676171) (lf 1044936279760633894) (lf 105557411676171) (lf 105557411676171)))) (node (node (node (lf 352267) (lf 774702704428941336) (lf 352267) (lf 352267)) (node (lf 1387172460461588500) (lf 94565114232876) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6778806307) (lf 1035947768177016922) (lf 6778806307) (lf 6778806307)) (node (lf 3211559) (lf 999900281473581064) (lf 3211559) (lf 3211559))) (node (node (lf 84023517438318590189256710) (lf 981870486713958428) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 13624729795) (lf 1008926169741606964) (lf 13624729795) (lf 13624729795)) (node (lf 136355080093924) (lf 1130494775867523092) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359067) (lf 8781559983183671934988) (lf 3359067) (lf 3359067))) (node (node (lf 120956816359564) (lf 14630469684) (lf 120956816359564) (lf 120956816359564)) (node (lf 8560262138234951729288) (lf 126450951569462) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2007219) (lf 134704134389796) (lf 2007219) (lf 2007219)) (node (lf 702645106632753163) (lf 101165404782618) (lf 702645106632753163) (lf 702645106632753163))) (node (node (lf 90068884478223274941366282) (lf 868438) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 52232641470487) (lf 8486529204579442917448) (lf 52232641470487) (lf 52232641470487)) (node (lf 210014640652382) (lf 134704671522884) (lf 210014640652382) (lf 210014640652382)) (node (lf 918839882200645643) (lf 1071957878195994672) (lf 918839882200645643) (lf 918839882200645643))))) (node (node (node (node (lf 1335429) (lf 125351037141003) (lf 1071965575314260038) (lf 1335429)) (node (lf 130304007577771) (lf 1008900880973856812) (lf 130304007577771) (lf 130304007577771)) (node (lf 1558297154224275482) (lf 9150566957436944203852) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178761) (lf 16443441360) (lf 3178761) (lf 3178761))) (node (node (lf 2214731789) (lf 900803494129762328) (lf 2214731789) (lf 2214731789)) (node (lf 105015911276715) (lf 5637586996) (lf 105015911276715) (lf 105015911276715)) (node (lf 130307766132933) (lf 137997836353544) (lf 130307766132933) (lf 130307766132933)) (node (lf 3424567) (lf 8781695088973470040072) (lf 3424567) (lf 3424567))) (node (node (lf 119309428007063) (lf 864776895999770652) (lf 119309428007063) (lf 119309428007063)) (node (lf 112713432342661) (lf 1116994970222805046) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315742765) (lf 138001058545686) (lf 7315742765) (lf 7315742765)) (node (lf 3408231) (lf 882806691967041556) (lf 3408231) (lf 3408231))) (node (node (lf 87046201075363972785569808) (lf 12482953274) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 114912724082885) (lf 1008908578226700346) (lf 114912724082885) (lf 114912724082885)) (node (lf 991351) (lf 1103509463195516966) (lf 991351) (lf 991351)) (node (lf 85769020735499) (lf 122058139484192) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 9463472261) (lf 125351439925259) (lf 936857587298123844) (lf 9463472261)) (node (lf 3154468903) (lf 7084387488397454164012) (lf 3154468903) (lf 3154468903)) (node (lf 53332690034775) (lf 119853881704532) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227925) (lf 1130534363923857512) (lf 3227925) (lf 3227925))) (node (node (lf 10403111059) (lf 8412697165899917639704) (lf 10403111059) (lf 10403111059)) (node (lf 4228309039) (lf 918844280247222324) (lf 4228309039) (lf 4228309039)) (node (lf 108203214782563847118798918) (lf 134704671031304) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3547567) (lf 8559955859918876213260) (lf 3547567) (lf 3547567))) (node (node (lf 85232590957989897410068490) (lf 8486484144393913319452) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 126457260597442) (lf 981896874993221686) (lf 126457260597442) (lf 126457260597442)) (node (lf 909359) (lf 1130511268944838682) (lf 909359) (lf 909359)) (node (lf 3359091) (lf 101165136347158) (lf 3359091) (lf 3359091))) (node (node (lf 1351717) (lf 112163608428616) (lf 1351717) (lf 1351717)) (node (lf 1958097) (lf 105560230494272) (lf 1958097) (lf 1958097)) (node (lf 141303956300009) (lf 1130514568956166192) (lf 141303956300009) (lf 141303956300009)) (node (lf 3624304651) (lf 936859784173928484) (lf 3624304651) (lf 3624304651)))) (node (node (node (lf 9739988966106397196292) (lf 105563317338136) (lf 1044949476316086346) (lf 9739988966106397196292)) (node (lf 1466419) (lf 918828889097732140) (lf 1466419) (lf 1466419)) (node (lf 123709890961617) (lf 1117015860944044118) (lf 123709890961617) (lf 123709890961617)) (node (lf 3473693) (lf 891787497707929608) (lf 3473693) (lf 3473693))) (node (node (lf 702645114753925252) (lf 125354795368476) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 140750441922744) (lf 119852807913524) (lf 140750441922744) (lf 140750441922744)) (node (lf 66527500755045) (lf 134704134193164) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457357) (lf 8191120057635816423436) (lf 3457357) (lf 3457357))) (node (node (lf 1279039888305635348) (lf 123156845821996) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 128107132035269) (lf 126450683002934) (lf 128107132035269) (lf 128107132035269)) (node (lf 958547) (lf 138003608223776) (lf 958547) (lf 958547)) (node (lf 3416479) (lf 1044936278686892054) (lf 3416479) (lf 3416479))) (node (node (lf 10846928735012479320070) (lf 136353133035596) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5704933395) (lf 1035933474525855808) (lf 5704933395) (lf 5704933395)) (node (lf 2056413) (lf 134705745166440) (lf 2056413) (lf 2056413)) (node (lf 5771804683) (lf 1071971071664439334) (lf 5771804683) (lf 5771804683)))) (node (node (node (lf 42334217805837) (lf 837753097467363352) (lf 42334217805837) (lf 42334217805837)) (node (lf 11437512784544503578662) (lf 8486484153190006341676) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7181459491) (lf 1035951066711900256) (lf 7181459491) (lf 7181459491)) (node (lf 3195179) (lf 7305766411889671651336) (lf 3195179) (lf 3195179))) (node (node (lf 10201784466) (lf 1116978477548339228) (lf 10201784466) (lf 10201784466)) (node (lf 15235375299) (lf 1117012562409111604) (lf 15235375299) (lf 15235375299)) (node (lf 136355080077512) (lf 138001058529300) (lf 136355080077512) (lf 136355080077512)) (node (lf 3490139) (lf 7231799298206673846292) (lf 3490139) (lf 3490139))) (node (node (lf 6375612447) (lf 868404) (lf 6375612447) (lf 6375612447)) (node (lf 58829979607107) (lf 864793388808405050) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023603) (lf 1130534359360454692) (lf 2023603) (lf 2023603)) (node (lf 83568521052171) (lf 936845489851465754) (lf 83568521052171) (lf 83568521052171))) (node (node (lf 102266125508770) (lf 126458467762266) (lf 102266125508770) (lf 102266125508770)) (node (lf 12618104419007622332438) (lf 1117002666804592712) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17249018081) (lf 1130514570432561222) (lf 17249018081) (lf 17249018081)) (node (lf 981890277923356683) (lf 999917876343980080) (lf 981890277923356683) (lf 981890277923356683))))) (node (node (node (node (lf 1597603) (lf 125351037157387) (lf 127557308973160) (lf 1597603)) (node (lf 130304007577765) (lf 837764092583657516) (lf 130304007577765) (lf 130304007577765)) (node (lf 9224371956933029675210) (lf 9150611993433217990732) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293449) (lf 134705745363048) (lf 3293449) (lf 3293449))) (node (node (lf 3288604689) (lf 8043699234030272217112) (lf 3288604689) (lf 3288604689)) (node (lf 1126004372998078634) (lf 126450682740788) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9003056068993060733092) (lf 1103478674856214536) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473723) (lf 6051198665889813790732) (lf 3473723) (lf 3473723))) (node (node (lf 119309428007049) (lf 8043699236229295472668) (lf 119309428007049) (lf 119309428007049)) (node (lf 918844288368394372) (lf 981890277923356726) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315693645) (lf 138002669158422) (lf 7315693645) (lf 7315693645)) (node (lf 3391851) (lf 999900282278887444) (lf 3391851) (lf 3391851))) (node (node (lf 2886000675) (lf 12483117114) (lf 2886000675) (lf 2886000675)) (node (lf 130306155323589) (lf 900825484362317888) (lf 130306155323589) (lf 130306155323589)) (node (lf 974951) (lf 1103478677137915946) (lf 974951) (lf 974951)) (node (lf 12885426187) (lf 1044942872669356064) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 10000375941) (lf 702645108377616408) (lf 118761216049220) (lf 10000375941)) (node (lf 7449468967) (lf 7527136367765052981292) (lf 7449468967) (lf 7449468967)) (node (lf 6510338079) (lf 125351439925332) (lf 6510338079) (lf 6510338079)) (node (lf 3227927) (lf 666607513789169672) (lf 3227927) (lf 3227927))) (node (node (lf 14161240211) (lf 1008889886529028120) (lf 14161240211) (lf 14161240211)) (node (lf 12886466746) (lf 1008916274136809524) (lf 12886466746) (lf 12886466746)) (node (lf 131407277777063) (lf 1130531058946473992) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211591) (lf 7010456379322219577356) (lf 3211591) (lf 3211591))) (node (node (lf 120409073868947) (lf 8486529180390187106332) (lf 120409073868947) (lf 120409073868947)) (node (lf 57729259986953) (lf 112157300195382) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927727) (lf 1130525562596212762) (lf 7449927727) (lf 7449927727)) (node (lf 3252619) (lf 972867689532129302) (lf 3252619) (lf 3252619))) (node (node (lf 55528894275589) (lf 123158724870216) (lf 55528894275589) (lf 55528894275589)) (node (lf 1827015) (lf 1035933474257289280) (lf 1827015) (lf 1827015)) (node (lf 141303956185273) (lf 138003206242352) (lf 141303956185273) (lf 141303956185273)) (node (lf 112155286732811) (lf 828759099599880230) (lf 112155286732811) (lf 112155286732811)))) (node (node (node (lf 9740205143287027277830) (lf 10201251864) (lf 1071978771064406110) (lf 9740205143287027277830)) (node (lf 3959873587) (lf 1008900880974118956) (lf 3959873587) (lf 3959873587)) (node (lf 1153045214564942040) (lf 136347495776342) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211553) (lf 8560027915313891016712) (lf 3211553) (lf 3211553))) (node (node (lf 85771907383428) (lf 774704901304713244) (lf 85771907383428) (lf 85771907383428)) (node (lf 4765294659) (lf 7114227764) (lf 4765294659) (lf 4765294659)) (node (lf 7047258185) (lf 1103509461450686476) (lf 7047258185) (lf 7047258185)) (node (lf 3424597) (lf 882806691430170636) (lf 3424597) (lf 3424597))) (node (node (lf 86322065875085) (lf 136350985551916) (lf 86322065875085) (lf 86322065875085)) (node (lf 128106595131529) (lf 1026940568519524406) (lf 128106595131529) (lf 128106595131529)) (node (lf 811091) (lf 1130496975964553252) (lf 811091) (lf 811091)) (node (lf 3539325) (lf 972885281718435862) (lf 3539325) (lf 3539325))) (node (node (lf 1368226) (lf 15301640276) (lf 1368226) (lf 1368226)) (node (lf 14698569923) (lf 109958277005384) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 138003206357054) (lf 2007277) (lf 2007277)) (node (lf 864793387331960843) (lf 8560172049193664806954) (lf 864793387331960843) (lf 864793387331960843)))) (node (node (node (lf 95118293049477) (lf 1116976278525083672) (lf 95118293049477) (lf 95118293049477)) (node (lf 12886417560) (lf 8486511174787770613804) (lf 12886417560) (lf 12886417560)) (node (lf 15504007363) (lf 1117019159479009382) (lf 15504007363) (lf 15504007363)) (node (lf 3178801) (lf 972885280778911752) (lf 3178801) (lf 3178801))) (node (node (lf 1253401) (lf 85767678771228) (lf 1253401) (lf 1253401)) (node (lf 55531042021443) (lf 1035953265466703924) (lf 55531042021443) (lf 55531042021443)) (node (lf 61030076801099) (lf 134704134258708) (lf 61030076801099) (lf 61030076801099)) (node (lf 3408225) (lf 828747003763834900) (lf 3408225) (lf 3408225))) (node (node (lf 4228112407) (lf 13422362678) (lf 4228112407) (lf 4228112407)) (node (lf 14698520779) (lf 864793390150582330) (lf 14698520779) (lf 14698520779)) (node (lf 1859795) (lf 101166210785318) (lf 1859795) (lf 1859795)) (node (lf 10469212171) (lf 936856484967907354) (lf 10469212171) (lf 10469212171))) (node (node (lf 12483649698) (lf 126458870415456) (lf 12483649698) (lf 12483649698)) (node (lf 136903761928345) (lf 1035940071327039564) (lf 136903761928345) (lf 136903761928345)) (node (lf 3162371) (lf 138003206422598) (lf 3162371) (lf 3162371)) (node (lf 981894675969933323) (lf 114361961480254) (lf 981894675969933323) (lf 981894675969933323)))))) (node (node (node (node (node (lf 286731) (lf 1008918473160097803) (lf 118760410644548) (lf 286731)) (node (lf 59926403964965) (lf 136354743648356) (lf 59926403964965) (lf 59926403964965)) (node (lf 1117015867454455960) (lf 1026932871938097228) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3260675) (lf 1130534361642156102) (lf 3260675) (lf 3260675))) (node (node (lf 112160656171140) (lf 1008889885857595416) (lf 112160656171140) (lf 112160656171140)) (node (lf 1531963) (lf 9150611975841031946284) (lf 1531963) (lf 1531963)) (node (lf 59930162520133) (lf 16846028917) (lf 59930162520133) (lf 59930162520133)) (node (lf 3391797) (lf 8560199052099731406856) (lf 3391797) (lf 3391797))) (node (node (lf 1261025489527685140) (lf 85769020948508) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 55531042021381) (lf 918836583665713206) (lf 55531042021381) (lf 55531042021381)) (node (lf 13355938164705535475754) (lf 1130531059751780372) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3375461) (lf 1044916484389994516) (lf 3375461) (lf 3375461))) (node (node (lf 53330676293661) (lf 15033172022) (lf 53330676293661) (lf 53330676293661)) (node (lf 59928551710789) (lf 1026922976333430842) (lf 59928551710789) (lf 59928551710789)) (node (lf 991349) (lf 1130512369261789222) (lf 991349) (lf 991349)) (node (lf 864776894657298443) (lf 101166210138144) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 2483101701) (lf 119853881704459) (lf 1044957171689521246) (lf 2483101701)) (node (lf 1062946280693907596) (lf 94563771793452) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15101305051) (lf 123151745466452) (lf 15101305051) (lf 15101305051)) (node (lf 3162383) (lf 134705745428584) (lf 3162383) (lf 3162383))) (node (node (lf 1812127763) (lf 1116976278525345816) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 981886979388424244) (lf 1564735) (lf 1564735)) (node (lf 61029942616135) (lf 1103489669972656136) (lf 61029942616135) (lf 61029942616135)) (node (lf 3350935) (lf 7010429357724455305228) (lf 3350935) (lf 3350935))) (node (node (lf 972878684850667656) (lf 1035913683047972892) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 56630687899719) (lf 1116998268757737526) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906480301) (lf 1130534358420930582) (lf 15906480301) (lf 15906480301)) (node (lf 3285391) (lf 8560172037099036901396) (lf 3285391) (lf 3285391))) (node (node (lf 12013838499) (lf 12885606464) (lf 12013838499) (lf 12013838499)) (node (lf 8707854109071898132676) (lf 8265060184905422045248) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986667575) (lf 138002669322282) (lf 7986667575) (lf 7986667575)) (node (lf 868363) (lf 127557845188640) (lf 868363) (lf 868363)))) (node (node (node (lf 13221798021) (lf 8486204919017992585240) (lf 8781695121958818873412) (lf 13221798021)) (node (lf 4362477613) (lf 9150449846254446313516) (lf 4362477613) (lf 4362477613)) (node (lf 1843297) (lf 1026940568519524438) (lf 1843297) (lf 1843297)) (node (lf 3522841) (lf 828744803935240200) (lf 3522841) (lf 3522841))) (node (node (lf 46732801155093) (lf 10469425180) (lf 46732801155093) (lf 46732801155093)) (node (lf 175926223028272) (lf 981896874993221684) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870068535266394278) (lf 1130493675819008012) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408201) (lf 8781343810401557757964) (lf 3408201) (lf 3408201))) (node (node (lf 119859250946194) (lf 102266124582956) (lf 119859250946194) (lf 119859250946194)) (node (lf 110514274869385) (lf 125351037141046) (lf 110514274869385) (lf 110514274869385)) (node (lf 202317522370664) (lf 138000520839200) (lf 202317522370664) (lf 202317522370664)) (node (lf 3473785) (lf 828759098526138390) (lf 3473785) (lf 3473785))) (node (node (lf 94569074278532) (lf 13690896460) (lf 94569074278532) (lf 94569074278532)) (node (lf 15101206729) (lf 8486484164185122619456) (lf 15101206729) (lf 15101206729)) (node (lf 9187586568371679461560) (lf 138002266783818) (lf 9187586568371679461560) (lf 9187586568371679461560)) (node (lf 136347495333895) (lf 114361558679590) (lf 136347495333895) (lf 136347495333895)))) (node (node (node (lf 13423018121) (lf 10201415704) (lf 13423018121) (lf 13423018121)) (node (lf 1387172460461703204) (lf 981879282807259180) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6913040483) (lf 8486529214475047567450) (lf 6913040483) (lf 6913040483)) (node (lf 3227941) (lf 882806691161735176) (lf 3227941) (lf 3227941))) (node (node (lf 47832447000599) (lf 837755296490618908) (lf 47832447000599) (lf 47832447000599)) (node (lf 13624713411) (lf 126450683002932) (lf 13624713411) (lf 13624713411)) (node (lf 136904835915977) (lf 137998641659924) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408215) (lf 7453340366678639755276) (lf 3408215) (lf 3408215))) (node (node (lf 120956816408724) (lf 13690830900) (lf 120956816408724) (lf 120956816408724)) (node (lf 8560262142083443769540) (lf 1117015860944044086) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2056437) (lf 1130511269615927332) (lf 2056437) (lf 2056437)) (node (lf 3473791) (lf 1044949472826425366) (lf 3473791) (lf 3473791))) (node (node (lf 25841543503907) (lf 15033172054) (lf 25841543503907) (lf 25841543503907)) (node (lf 1531287650685304852) (lf 981894677043822664) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 7986864191) (lf 1130534361105285182) (lf 7986864191) (lf 7986864191)) (node (lf 981886979388424203) (lf 118759605272624) (lf 981886979388424203) (lf 981886979388424203))))) (node (node (node (node (lf 548899) (lf 119852807913483) (lf 118760544862278) (lf 548899)) (node (lf 11068532857727317475340) (lf 918828887084269612) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232909840411) (lf 8412697194487219961932) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 138003206455370) (lf 3482023) (lf 3482023))) (node (node (lf 385041) (lf 864774696976515096) (lf 385041) (lf 385041)) (node (lf 1414164371814629402) (lf 105557411676212) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 107598678076771388835266596) (lf 1130484879457419272) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522869) (lf 999917873659625480) (lf 3522869) (lf 3522869))) (node (node (lf 119307280507029) (lf 8043618171436002656284) (lf 119307280507029) (lf 119307280507029)) (node (lf 125907571876035) (lf 1026922976333217846) (lf 125907571876035) (lf 125907571876035)) (node (lf 893035) (lf 1130494776001740822) (lf 893035) (lf 893035)) (node (lf 3506533) (lf 972868788909555732) (lf 3506533) (lf 3506533))) (node (node (lf 87046201075363972919820312) (lf 16643981366) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1495254455082893324) (lf 8412697184591615311930) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 2040053) (lf 134704671277094) (lf 2040053) (lf 2040053)) (node (lf 85767678558219) (lf 107764488110112) (lf 85767678558219) (lf 85767678558219)))) (node (node (node (lf 2483200005) (lf 123152416636939) (lf 8560181067388035842110) (lf 2483200005)) (node (lf 3288719399) (lf 1035922479140749356) (lf 3288719399) (lf 3288719399)) (node (lf 15101304989) (lf 1008926169741606996) (lf 15101304989) (lf 15101304989)) (node (lf 3293455) (lf 1130534363252768862) (lf 3293455) (lf 3293455))) (node (node (lf 10403094675) (lf 83569997955096) (lf 10403094675) (lf 10403094675)) (node (lf 4362592303) (lf 1008911876090232884) (lf 4362592303) (lf 4362592303)) (node (lf 56631493189671) (lf 1130514566271811592) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473729) (lf 936830095748923404) (lf 3473729) (lf 3473729))) (node (node (lf 85231410240267290920763402) (lf 1035913683047989276) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12027736550504451858438) (lf 1008916274136809526) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 909419) (lf 1130496975293464602) (lf 909419) (lf 909419)) (node (lf 3457393) (lf 1044949472692207636) (lf 3457393) (lf 3457393))) (node (node (lf 12013887651) (lf 126456722931776) (lf 12013887651) (lf 12013887651)) (node (lf 1712331) (lf 105558888316992) (lf 1712331) (lf 1712331)) (node (lf 1693419988264583272) (lf 101166881873968) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 864785690750451723) (lf 8560081973902582349860) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 581639) (lf 10200973336) (lf 1044953874094161990) (lf 581639)) (node (lf 1450156) (lf 918828887621337132) (lf 1450156) (lf 1450156)) (node (lf 23623114784) (lf 1026943867054456918) (lf 23623114784) (lf 23623114784)) (node (lf 3326235) (lf 936833394015420424) (lf 3326235) (lf 3326235))) (node (node (lf 83418980732527781374738436) (lf 10469687324) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 141300197744817) (lf 112157300195380) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870067985174806694) (lf 1130507969470382092) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195211) (lf 828753600296828940) (lf 3195211) (lf 3195211))) (node (node (lf 15944730714125) (lf 11543412780) (lf 15944730714125) (lf 15944730714125)) (node (lf 128107668906183) (lf 119852807929910) (lf 128107668906183) (lf 128107668906183)) (node (lf 202317388120112) (lf 16846028832) (lf 202317388120112) (lf 202317388120112)) (node (lf 3219847) (lf 114361558548502) (lf 3219847) (lf 3219847))) (node (node (lf 1026915284114751620) (lf 125358016593996) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5839167571) (lf 8486511185782886891584) (lf 5839167571) (lf 5839167571)) (node (lf 25502318700) (lf 16443441336) (lf 25502318700) (lf 25502318700)) (node (lf 112155286749191) (lf 1071957877524906022) (lf 112155286749191) (lf 112155286749191)))) (node (node (node (lf 614411) (lf 8043555118842196099096) (lf 614411) (lf 614411)) (node (lf 30239992635415) (lf 1116987273641639980) (lf 30239992635415) (lf 30239992635415)) (node (lf 7181492323) (lf 1117012562409242714) (lf 7181492323) (lf 7181492323)) (node (lf 3227943) (lf 1044936277747367944) (lf 3227943) (lf 3227943))) (node (node (lf 84023517546408279848181766) (lf 1026906483658752028) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 14161600707) (lf 1026940568519524404) (lf 14161600707) (lf 14161600707)) (node (lf 128108541542600) (lf 1130496974890811412) (lf 128108541542600) (lf 128108541542600)) (node (lf 3391835) (lf 999917873928060940) (lf 3391835) (lf 3391835))) (node (node (lf 2214846491) (lf 15033172020) (lf 2214846491) (lf 2214846491)) (node (lf 8560262142083443753096) (lf 136347495776310) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 2056439) (lf 138002669273124) (lf 2056439) (lf 2056439)) (node (lf 774702701744422923) (lf 118757590827034) (lf 774702701744422923) (lf 774702701744422923))) (node (node (lf 90068884532267570048622602) (lf 16643981398) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 52232641372183) (lf 9150611991234194735176) (lf 52232641372183) (lf 52232641372183)) (node (lf 210014640652350) (lf 1103509465208782916) (lf 210014640652350) (lf 210014640652350)) (node (lf 105558753935371) (lf 8560145030894435418160) (lf 105558753935371) (lf 105558753935371))))) (node (node (node (node (lf 1597573) (lf 7114227723) (lf 114362766786634) (lf 1597573)) (node (lf 95119232770189) (lf 1026915279751774252) (lf 95119232770189) (lf 95119232770189)) (node (lf 1558297154224209946) (lf 1008918473831350348) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211529) (lf 16846094544) (lf 3211529) (lf 3211529))) (node (node (lf 3288473613) (lf 8412616101106624823320) (lf 3288473613) (lf 3288473613)) (node (lf 105015911276699) (lf 5771804724) (lf 105015911276699) (lf 105015911276699)) (node (lf 128108474179749) (lf 1103472077786349576) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359035) (lf 5534689831825006821388) (lf 3359035) (lf 3359035))) (node (node (lf 101715094446217) (lf 8043645193033766928412) (lf 101715094446217) (lf 101715094446217)) (node (lf 125907571875973) (lf 918839882200645686) (lf 125907571875973) (lf 125907571875973)) (node (lf 893029) (lf 1130507970141470742) (lf 893029) (lf 893029)) (node (lf 3424615) (lf 891813891221798932) (lf 3424615) (lf 3424615))) (node (node (lf 1335331) (lf 119859250413626) (lf 1335331) (lf 1335331)) (node (lf 112713566560397) (lf 1026922976736215098) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 1130531060959739942) (lf 8121147495) (lf 8121147495)) (node (lf 11543085067) (lf 127555697704992) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 10000343173) (lf 1117019159478976519) (lf 972886384317087812) (lf 10000343173)) (node (lf 4228243499) (lf 8043618180232095678508) (lf 4228243499) (lf 4228243499)) (node (lf 6510338139) (lf 1117012562409111636) (lf 6510338139) (lf 6510338139)) (node (lf 3277077) (lf 5460866824533992112136) (lf 3277077) (lf 3277077))) (node (node (lf 12013723795) (lf 981868288764755992) (lf 12013723795) (lf 12013723795)) (node (lf 96111964126363120197550110) (lf 109956800512052) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 108203214782563847118798886) (lf 138003205914632) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178821) (lf 8781316788803793485836) (lf 3178821) (lf 3178821))) (node (node (lf 102814874558611) (lf 981870487788011548) (lf 102814874558611) (lf 102814874558611)) (node (lf 1646665) (lf 1008918473160097846) (lf 1646665) (lf 1646665)) (node (lf 7449960551) (lf 1130512368456482842) (lf 7449960551) (lf 7449960551)) (node (lf 3391859) (lf 114359275880470) (lf 3391859) (lf 3391859))) (node (node (lf 29140078338083) (lf 13422461000) (lf 29140078338083) (lf 29140078338083)) (node (lf 1663175) (lf 1116998268757901376) (lf 1663175) (lf 1663175)) (node (lf 136905775456473) (lf 134704134488112) (lf 136905775456473) (lf 136905775456473)) (node (lf 102258474123275) (lf 999917875538673700) (lf 102258474123275) (lf 102258474123275)))) (node (node (node (lf 79791760533807327459983364) (lf 109961363914776) (lf 127557846040680) (lf 79791760533807327459983364)) (node (lf 3691421747) (lf 9150503889449974857772) (lf 3691421747) (lf 3691421747)) (node (lf 141302345441489) (lf 125351439925334) (lf 141302345441489) (lf 141302345441489)) (node (lf 3490077) (lf 114358336356360) (lf 3490077) (lf 3490077))) (node (node (lf 702645114753925252) (lf 126454307012636) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 140750441922736) (lf 123151745450036) (lf 140750441922736) (lf 140750441922736)) (node (lf 8121032807) (lf 138002669076492) (lf 8121032807) (lf 8121032807)) (node (lf 3490125) (lf 8781415867995595816972) (lf 3490125) (lf 3490125))) (node (node (lf 1279039888305635340) (lf 125355869110316) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 114912455598217) (lf 7114244150) (lf 114912455598217) (lf 114912455598217)) (node (lf 974947) (lf 134705744511008) (lf 974947) (lf 974947)) (node (lf 3441021) (lf 1071957876451164182) (lf 3441021) (lf 3441021))) (node (node (lf 10847144907794593103878) (lf 704596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6107619411) (lf 1116998268758081600) (lf 6107619411) (lf 6107619411)) (node (lf 2105589) (lf 1130512370872401982) (lf 2105589) (lf 2105589)) (node (lf 119852807667723) (lf 999917875672891430) (lf 119852807667723) (lf 119852807667723)))) (node (node (node (lf 80999653353768227677749252) (lf 1026904284635496472) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11437512784544503578646) (lf 981879283881033772) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504023779) (lf 1117015860944126048) (lf 15504023779) (lf 15504023779)) (node (lf 3440941) (lf 972881982243979272) (lf 3440941) (lf 3440941))) (node (node (lf 10201784466) (lf 837755296490635292) (lf 10201784466) (lf 10201784466)) (node (lf 8338874188302428700867) (lf 1035951066443415604) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030211084363) (lf 1130507970007253012) (lf 61030211084363) (lf 61030211084363)) (node (lf 3539291) (lf 936831195797438484) (lf 3539291) (lf 3539291))) (node (node (lf 2080595991) (lf 16643981364) (lf 2080595991) (lf 2080595991)) (node (lf 12175256454401242972170) (lf 8043645209526441345082) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 2056419) (lf 1130496976098770982) (lf 2056419) (lf 2056419)) (node (lf 83568655269899) (lf 855785094605422618) (lf 83568655269899) (lf 83568655269899))) (node (node (lf 11544125602) (lf 14630600794) (lf 11544125602) (lf 11544125602)) (node (lf 136904298930377) (lf 112155958083660) (lf 136904298930377) (lf 136904298930377)) (node (lf 17249018049) (lf 134704134668358) (lf 17249018049) (lf 17249018049)) (node (lf 1008911876090232843) (lf 1071975470382039088) (lf 1008911876090232843) (lf 1008911876090232843))))) (node (node (node (node (lf 106663500726404) (lf 7114244107) (lf 130855843856494) (lf 106663500726404)) (node (lf 130304007577741) (lf 864785690750533676) (lf 130304007577741) (lf 130304007577741)) (node (lf 9224371956933029675162) (lf 1035940071595622476) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178765) (lf 138004280246376) (lf 3178765) (lf 3178765))) (node (node (lf 1204243) (lf 981868287690965016) (lf 1204243) (lf 1204243)) (node (lf 1126004372998078618) (lf 7113982004) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9003074083391570215076) (lf 1130500272620437512) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506491) (lf 6124985642184786214924) (lf 3506491) (lf 3506491))) (node (node (lf 828746454143238280) (lf 8486421093999130017820) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1026930679425286276) (lf 1008911876090232886) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693613) (lf 134704671146006) (lf 7315693613) (lf 7315693613)) (node (lf 3441003) (lf 1044936278552674324) (lf 3441003) (lf 3441003))) (node (node (lf 3422904355) (lf 136351925076026) (lf 3422904355) (lf 3422904355)) (node (lf 114912724033677) (lf 8043681241621995257920) (lf 114912724033677) (lf 114912724033677)) (node (lf 974935) (lf 1130500274902138922) (lf 974935) (lf 974935)) (node (lf 13690830855) (lf 1044943972181000224) (lf 13690830855) (lf 13690830855)))) (node (node (node (lf 11074117765) (lf 6862891440528599253016) (lf 999913479639646276) (lf 11074117765)) (node (lf 7449600047) (lf 864785692092792876) (lf 7449600047) (lf 7449600047)) (node (lf 6376087639) (lf 1117018059967332436) (lf 6376087639) (lf 6376087639)) (node (lf 3277079) (lf 828743704423596040) (lf 3277079) (lf 3277079))) (node (node (lf 1220629) (lf 9150593950447406153752) (lf 1220629) (lf 1220629)) (node (lf 1573055) (lf 1026930672914726964) (lf 1573055) (lf 1573055)) (node (lf 135805324288199) (lf 1130534357481406472) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227975) (lf 7453178237092054122508) (lf 3227975) (lf 3227975))) (node (node (lf 102265051635858) (lf 1026906484061798428) (lf 102265051635858) (lf 102265051635858)) (node (lf 57729259970569) (lf 1117004865827602486) (lf 57729259970569) (lf 57729259970569)) (node (lf 1958118) (lf 1130531060154433562) (lf 1958118) (lf 1958118)) (node (lf 3375481) (lf 8560027923010472411158) (lf 3375481) (lf 3375481))) (node (node (lf 10773132750418740527108) (lf 125357748158536) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1958087) (lf 105560230510656) (lf 1958087) (lf 1958087)) (node (lf 136904835801273) (lf 1130525564072607792) (lf 136904835801273) (lf 136904835801273)) (node (lf 5637570571) (lf 855785095410728998) (lf 5637570571) (lf 5637570571)))) (node (node (node (lf 10201669764) (lf 119856968712216) (lf 1071984268622545000) (lf 10201669764)) (node (lf 3691405347) (lf 1026915279752036396) (lf 3691405347) (lf 3691405347)) (node (lf 1153045214564942032) (lf 8412724223781565628506) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244321) (lf 828753600028393480) (lf 3244321) (lf 3244321))) (node (node (lf 85772108734596) (lf 774704903452196892) (lf 85772108734596) (lf 85772108734596)) (node (lf 5033730115) (lf 136347495596084) (lf 5033730115) (lf 5033730115)) (node (lf 8121032777) (lf 1130534357749841932) (lf 8121032777) (lf 8121032777)) (node (lf 3473749) (lf 891813890684928012) (lf 3473749) (lf 3473749))) (node (node (lf 121506572230805) (lf 442420) (lf 121506572230805) (lf 121506572230805)) (node (lf 128107668971721) (lf 1035947767908483126) (lf 128107668971721) (lf 128107668971721)) (node (lf 811059) (lf 1103478676735262756) (lf 811059) (lf 811059)) (node (lf 3359103) (lf 8560172038198548529174) (lf 3359103) (lf 3359103))) (node (node (lf 15436406946) (lf 15435874388) (lf 15436406946) (lf 15436406946)) (node (lf 14698569875) (lf 1117002666804412488) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 1130525565012131902) (lf 2007261) (lf 2007261)) (node (lf 900822184887795723) (lf 8560181056392919564330) (lf 900822184887795723) (lf 900822184887795723)))) (node (node (node (lf 112710479093893) (lf 864774695634255896) (lf 112710479093893) (lf 112710479093893)) (node (lf 16644571321) (lf 1008900881645305900) (lf 16644571321) (lf 16644571321)) (node (lf 15504007331) (lf 137998105485324) (lf 15504007331) (lf 15504007331)) (node (lf 3211569) (lf 8560172030501967134728) (lf 3211569) (lf 3211569))) (node (node (lf 18143619768341) (lf 981870486713974812) (lf 18143619768341) (lf 18143619768341)) (node (lf 46734412161093) (lf 125351439925300) (lf 46734412161093) (lf 46734412161093)) (node (lf 61030076801067) (lf 138002669142036) (lf 61030076801067) (lf 61030076801067)) (node (lf 3440993) (lf 972862191839690772) (lf 3440993) (lf 3440993))) (node (node (lf 6375596055) (lf 13690830902) (lf 6375596055) (lf 6375596055)) (node (lf 120410282221763) (lf 9150449853951027707962) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859763) (lf 134702523793446) (lf 1859763) (lf 1859763)) (node (lf 774704900767711243) (lf 936859783502839834) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 1417261) (lf 15033253984) (lf 1417261) (lf 1417261)) (node (lf 136354476007624) (lf 112157300260940) (lf 136354476007624) (lf 136354476007624)) (node (lf 3187075) (lf 1130525565549002822) (lf 3187075) (lf 3187075)) (node (lf 1008916274136809483) (lf 999903583229689918) (lf 1008916274136809483) (lf 1008916274136809483)))))))
set_option maxRecDepth 524288 in
private def p30023 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dda8e4c43f16e9471e172831ca38301248e051c585160ada8e1c6190d010176024805ca383009c02a4001820602641178000a37f36b48d58d74a22701b40378da5075e369a339c237045a36ca320c23f1b59000602480010df219cc0ea800b0006444a000c0490c3a19040005131a26207628dec5cb130946ee2e585cd05562c328d5c1a523552a9606280c315491ae639e86b8a373069411346c58d4e1b128dbc2cb04a146d62e6821303f146ce05680daa2a7454c04851b1807e085c8d7c1a5038d46b63148090a2eb172c2e6917501d6027c0a251ab8b9a08440fd5173a2e6062a8d4c049012601dc02b91a78c32188a8d2c3d7086a10528d1c06d03d546362c3918ca34342dc057816ca33f1d8c34cc7550d314676024809902e2062c07591370cbd24a62ea85cb0ba211141e3846291e7010c06d41ad8b2a10dc0d64849909221ec56e80c511e5212642480c3018e24a2424c8a5019221228cdc4470889466610d824e8b6316c48cbc5cf0e821d543a95195802600d48c9c16d028946462e8811705a9463e05680f68c231844370518d8b2a16c20a1c5cb0b9a051c0a185d50032004c05781c7043605b28c1c7630ddf1d5437747438e8a1d0a317c62f012138b669991051a2d2e5e2e6899d172e0ac44c64b9b8dd61c0c3b44b978b9a26742e589f713da167c21f85f10ec61d5434c91828db71d5436d4b958b1a096413444d58b9617345c98b9b172a2e5c5cc843709aa38b28c5c59f087617c28c4c25904cd461e2e585cd015e05740a2518584ba0ac41475183851e09644ba51819a5e140469c5091a122324a8bfc0af216d339e673917f1982052c661517f82a205346714ce799ce34a40a78cc4a2eb03ac05380a119c545a68ba9169199145f62978a08a2f71cf433751799a2233bc64d9177820203aa8bac209040635728b9c65f0c331cf430c5171995e0edc6565165809a45928b7c09d1a8545b60258091226603c234bc7610d2d380e25484b31c0545ae04e809b192945a61008cc6a2cf14c45b65165804a01528b1cd89096637d2310c74f0c41420e2b185cf21061cd28b0c6130be1457e2c3861321cd45768398706a2b737e41de8e1aa21f158c8878706a2b301b4026819d228e07b433691578e9e19d2898d1310cdd45560269146a2a7189c3a6861e8cd700d4042460b8b9a14bc5cc45ff8baa00d401b816a800b19ac33985ff0c1618543618004a2a318ac04846058122189c31585ff0c0a185435f8005800a01628a7c73d0d7d453633986f90d85452e026804f1b0d45260cb81fca28f06740eb514585c60fbc1985143a16e450600c81fc8003015400080eaa27f00e484d513d80ee0934310913b8e9e19fa89cd133012144de39e863ca26b14bc4d851338c7a44c639e862a8d07182c3414005800a0cb2897c06b00da34ba31cc74d0c7143f602a809121fa1852326c7270c9944b62e681a903f944662e69118a2234444335512b8e9a19aa894c74f0c91449e07e818aa24b174c2e68227045606940fe46bb8e9a1aea891c65b0319448604e911f8316447604890fd0cb5446e2e685cb0285446616582bca22f173416051158c7e1c9c338511381d6015431c91118e9a1852319c74f0c65443e3b08734a21b182c339510b806a017a884c7630e3b1d5438e51078ce60244305862ea20b17342e590fea20717340fc41c9839200540e85101833a075287fc0b5028d19f612680910cfa43f63a68626a1f7068c0ee50f98ece1cbe2a4860f8c1e1cba87bc5d30aee159c01c803b093d43d62ca85ef21e741d42d750f185ca0cd2877c017003a071a876c03b211d43ae2ce875f8bde184e3af86130ea31d442e750b78b9a172c0a350798b2a41e20d6c4df216d06ae0d581ad0b0518463088748a1d3061422550e78b2a17c2872c7410d0f1d5434350e38b160f3c1f350e18b460c9c1f846b18d620b2286fc5a10be143760c482c8a1b71aa4348c7610d21436622486898db61d5437e460d8d120b2430686aca1af1d7c3b08684a1ab09a4852c5cf214a1a222d9c5870b65434e1e790bea1a3039c13b47398e72158a867c6530dbb1d1436e50cd8db21bb63b086eca197183434a8276a1930fc4863c6d90dcb1d8437250c58b9a0a7c150826303ed430e32990c18e8a1a22240c0190036120285fc5a7217b039c1f950bb8aee15a484450b98bda151c3af87610e5142de2d790b588921d0c3a286fea16716841568274a163162c1e783e4a15f004c00d831c834f069c0d282a2a15b0a8c0d281f68b9317d42e442a38b9a0a8a360c6c121571c9c31f44b9897212fc2c150a98a2e162424890a78b9e1c2c852c7450ead428e2fb85c8a14316a42e3509f886e113284ec42d0759426e1b18062a1330fdc2e450978b1e172284ac4f509de16a42e285d10b05424e1ae8062a12332bc2078cb8a11f0d5c031508d86ae0182845c5cf058e1d4c3aa86aaa11310c42f1508786e6144c20990858b9e1bb4841c7610ea1420628983730a111c263aa8708a0ff1484105c20b0b9e19e43988758a0fb10b42f1507b86e6106205ec0b3017a059a83cc5b120ef17bc83ac73f20e71d843af50718b0e16642d9506f8b0e166c2d9506d8b0e16cc2ad8266a0d7146c123854ea0d30974154828c83c706a40f15067886a0f5c2095065848e146c10545af8b0e16ba831c3270681) (ReplayFast.packedGroup 6 0x4cc5c8800b0146052429b81eb1a1637cc0ff8203008a021466f4d698ade32042bb8325099e067c2e591e5033e32046b4921d00d601248ea80910c521d3c3678c7f0b9a0ecc9018dad23a2477a6b4c56f0aee0c9426785cb1b1a35a4711521d82f205bc6a54c8199020ed40cf85cb0b9a076c6ed4c81876a31fc2e68d8d1b4e376c11d81f902f2320263fd117015248746dc83b318fd487605483b51b71485628089f6a40707e4640c1ff00d601240cf91bb0cf931fe6d98dc30bd636fa0edc28b132d02a664085cd058202a40ed912d033e12b663f84ad237e47ec8e7c5eb239d47ee6ed83b11bad46fe2568e230762381a645cda70762368a256c3b5077e37e2054c5cd0582076c896806b009202a427d91ed012218a43a786cf09f6076c896819f00d612b48ef83b30772484c8e98e0a89f70f0490140a983b644b40cf806b009213ec8f680910c521d3c36780a91b4202ae6ed8de7075e474c6ec40a980d6012404886290e9e19d4324819f0b9617348df828b172604d42f585e9001602ac0548c8b1c460ebc0f5920d0a2a140c84151bf8bd646fa8f5c289190f13f427b908289f701ac2e585cd07760ed47058ddb190e13ec6d34c8182f232028e7c5cb0b9a37fc6d58e2f076e0a2c8e78e10a3bf067c0358e2f1b5647ec70891d385c6477a8b1c5cb0b9a2e3421d8b88895b44b42568daa89f70a2c11b8b93012213ec28185e90c521d3c3249215026944c60bc817b1bbd33b6898809083b7445c0ed8ddb1b06067c2e585770ade0ec41da91d31bad076e0ed819f0b9615dc2b783b3077a0f049098c7f22c636320edcced23aa076c8f583b12437386c8a4c5eb1c45076e2bb856f064a133c0ed8d930bd6366a0edc17900d60124048862b0e7a19bc0cf85cb0b9a486c2598b9105160ac42f58dab2292076a90dc17900d6012404886290e9e19240cf85cb0b9a38bc6458e23237e0ebc906828b172604d427d85030bd2485605580a9210533b60bc819f00d601241dd83b5077e382c70d8d8d1bf208ec04886290c561d3c39e86490d7e482c8a28ced1a3948063a786cea3d737fc2f58e06a3cb360c6b48de6a3a7379c8b1c4cf1ad312cc2978c6c9ab7333c8da8da099db03ec0bc806b0b9a006404f80ad03fa04d4098828b23d53216048913301d932062e6816f0582352a0cfc19f23a60ecc8f2460b8a62182a63fc3b3077a37e20cfd1d30772067a0eace0b1c4614040ea43799a8a46d466241f199ae46d46d3419f833e024c04d91d30766484c7058db919ae46d46d381ef851614042e6899c83ab0c942bb856f0b9a48046c6419fa3a60ee40cf41a1858a2df20cfc1d5046e01ac0bc8049012218a43a786490cea1b3c90a819f23a60ecc705419f851608dc0bc806b0822476c280837903e207bc1c285210016066c0d0819f03fe179c097814900ea420c63f8c81007e022a0ead1d30772474c0ea84ada25a485a0ead21523a6485c67681d5077a37d20ead1d302f201ac256841103a912b61de8d8683ab08fc02480910b9a07e40fe81ff032e06941de862b0e7a19bc313874d0cc608fc0248c851ad2009c0e081bf03ae075428b8257095933b611f806b02f20124048862b0e7a19bc2e6832519da36248b1914903ad33b6035804901220b8c90c86290e9e1804313874d0c2a01ac02485cd03fa005400c8197034a356c013801100aa028c07e80db19d9486602485cd096607f40cb9106a3bb01248ee52178766369a90ad1d324270f041d98e22a37f18ac39e866f0c4e1d3430a8dad225a366c15391d5009217348df8199238207f40ea80fd003209c40798d26a42308c411d8d7aa3bb12cc88351d3a3a647ec8e991dd01323552902cd931c5e15dc2b785cd1bfe48062678b9989662e628eed1d31c22477488b8ddea3bb48048e98e2f00d601240bc823f012218a43a786490cea1b3c902912d23ba36aa902d20123a638bc0358179009208fc04886290e9e19d46c992051b561404145819d03e148168e98d93240238bc0358179047e481470d44b189fa420a256c4b1095a420a907c5a72105481602485cd03fa065c1d89107096637fa8e9d1d3240a0ebc8f2c5cd0582376a8e9d201240a17ac8e94de7a22e379a6f9c0491c0e37cc01491e480f7008c03d5205a402103c2e69205241b17ac709460581361812905c4a30a7d47fe8ff8090a413080c51a520781fa03d2900d201240548161608dd8a4070ed470d5201876a103c1dd8e0aa3ff18ac30c8058a3fb38bc1f78d26a3df172c6ef8d171bce376c1f783af23de312a8fdc3af1c3547e66d58da7081e0ebc6d251f7872e0daa8facdab0bd636b2318c631012147761458501081e10448ed81ef03e20de464485e723b947ce691840f1a3547b632091eca3e3375c6ef83b7081e37628f7c5011bb147b66d082391bcd47ae6a2814b19dd47a68968da6a3cf040407651e5867601628f1c4a303c147865cb91811a81334e6698cdf081e477e280837a8c8308dc32051dd8342067c2909082a3b708dc145800d001e04d41ba81f08c0b0cf40248604a33b040c8ce51d98c4e024251ac2c5051628d28ebc673046236828ead1d5047a08fc6c151d59b3608ec6f351d3875e388a8e8c5eb1b41451e2599146a39f14045c95107a20e075a39bc7550e6e158a8e6c2ab12f146ee15691baa397172c2e68b1d0562)) (q (ReplayFast.packedGroup 6 0x2e646564375876a34ec1da81db0782376c70584fb051617442ea845f0567103c8b141f1801632ca0edcd691b5a369c1d991d11b55060639386368017445c00580490b9617340f881811a6638b4882814706ea006404f80af056637641db8dd707760ebc1dc837903fa47b46ef806d02fe076c04842b38016060469985cb0b9a051c00c82b303ba360a159c00b030238b415981711a950ace0f881811b66002c7168d330b9617340a380af19ee04041ba91650c2a1d34313822f00de012404841db809218ac39e863d1a3a46ec70d418183020eec1d783b9243506060ed8181225a450466141818c0a076c0f8800b23aa190488282b302fa06041de8d188567076c8ea81f10c0a0acc320c00b1a82330c6988d391a6e34b40378641077a0602320c09b00162e5c02480910c4e1d3430a86411a1a09c42968cec8c83026c0058641015a338c8b281051a5119060058049240e470402a8d2b004200a40d2801f05ca34d2302c1db03e2002c5cb8605225a330c882837518fe19046888cee99f70b140c54cef9986172c2e68147015e027c882800b172e012467d806f012218ac39e863d171233bc28091fd23ce342a677c04919de472c6d54b899712349a67dc0491b4a346c67d8e1100da04041f78c8499f336d46cf85011b85181600586051a220602302c1f103b6475430282b38b9617340a380af013e006488283750b9a07f41594605801635046618d391a5a18140b98d288c0b01bc0058d31013648621bac0990136351a0edc1f1001601242e585cd076a0f041df83750302451c8828147003202bc0fe867303b637d468c8cf900de040404886270e9a18548b281dd1b0d076e0f885cd0b96451c0a3801903fa19cc00583c103020ed40ed81df094612f430246738ce6475c6cf46059c3e369c6dc806d0c09076e2e685cb03e2451c0a3801903fa02bc04f910500160f040c083b506ea012490881db00da0244313874d0c2a0dd46c68d1d19fe04048b251478016322e1da8d3a83e3002c5cb81f11916379c8a385011bb20ebc6ed514799160de2661c00b23c1322e64581f1225a45040058b971a7635041d791809917002c688818103e22e5c2e585cd23aa330c8df9133220a051c00c809f015e07f46458501228e0edc1d78df8a28f0acc1ba83b11be944ce69d83b11a6d34460058b970b9617341d99213077234ec70581470a0200640fe8da6998707c466183af2435330e005818103e247545cb85cb0b9a330c88281470032027c05781fd056602648fa8d590a023532661c00b172e17346a08d2d1a72460403791b503fa330c0cb809323b90ace0058b970092076c03680910c561cf431e8d110a02362468d82b319f534460248d271a160acc6cd41db809201440ed8d771a2201bc1388091226645e28a0c5cb0b9a450263fc17d1a4e346c5c4c5011a210ace138917683e30ed46ed81f1076a0dd400585cb0b9a0eec1e0818118fe34ec27d8e0b220a051c0378d1d013e0fbc5c482b322d931fe00583c103020efc1da83750092172c2e68c7f1a6e01b411b9105028e024468c809f015e18ac67c873d020218f4075914704e2361a8b6c2b122d9472e1f791e683e30ed46ed83b503e20dd604c8d4e83e3002c1e08181077e07c411b806d076a01242e585cd012218ac39e863d06ea451c69d84fb220a051c68e809f015e46ee1f791e719fd451e00585cb0b9a34dc8a0c14719a700640ee437583e201b411b800b0782060402480910c521d3c30083bf07760ed41ba8cd31c150dd6036800b172e01242e585cd1a6e361c6fa8147033a0dd404f80af0022009467c41f1876a47a40f84d758d7618521bcc00b0b961734699819f1b4107c60f8800b07760f041df837918fe076c0c0823b19a507c604981f099a701bc0058049012218ac39e86bf1a7613ec9059105228a347263fc00b0b96173469b819f1b450de600585cb0b9a34b40cf8d7683b7002c2e585cd1a7236940cfd141028d06060be81811a46441469e400ba22e0de40cf800b0136024c63f8cd30b96076c6f383af242a376266bcd831bce172c2bb856f099e375c2598c6c83b717342e5819f03b60de6005809b0132351c005809301320de2669c5cb0b9a36e46ed8e2303e20a2c2f58b931c3614041dc8e0a98ff0ed463f4c81a2521af263fc00b0126026c0cf85cb0b9a36e46ed81db03e102ae1628b76815346ec8e54085858a472a005d117033e320489684ad228e335c90e806b009231fc0548c81225a475c04886290e9e1b3c0cf80ab228e335c90e806b009231fc0548c81225a475c04886290e9e1b3c33a8649033e0a2c09a8133001a002c051814903d607fc1018201239e01ac1d983af23be334c2f580851a16010c6ba51cf8b9a172c5c9852f1c45451e640912d1b4202a40cf8df38ba246ec16b91ca99af4874035804918fe02a4640912d23ae0244314874f0cea19246f98cd71adf0ed46ed4cd7833e01ac14581350266002c051814903d607fc1018201076a33fc66b8d6f008602126f9d12d1ad30ed46d34c819ad232040cf81e5095932066b491fb243a32048ea8df31ad232040cf8dad242e473a6f9cc7f0b9a480a6b4d21d00d6012464091d5012218ac39e866f0c521d3c33a86490c4e1d3430a8c7f064a35a46f9828b1b06451c6f34df38ade15dc267819f00d6172c2e68b93026a) (ReplayFast.packedGroup 6 0x7be03a800b0d9e07bc652837503de01d40058ca50bce0aca0f7c6cf00ea002c0f78caf06ea0acc0f7800b195e179c03a41ef8d9e0acc03a81ef0bce0dd689685d3049e43ec1ba82288bcf44b42ea85cb0ba2174c128824f05aa43ec2f3822883df002c65f800b225a07bc64d46cf87820ace03a912d225e002c2e59131056632946ec8da11a96377c2078d6f1bce47b428088251726375c8e986cf0e9e18a40488095199e47bc01a805f02263772159c2b31c2248341da8e0a856701d41598cc3225a174c87d921b06ea19be114824e86eb15dc2b7803500c60d8c1a684c503c10ace03a83b50ba2175422f912d1c360acc6d341db809e37e203ac1db00ea34c40058c931a760ed48f08d4106ea150c69f419d8076423203ac07503b637640358d4b02de35bc3378dc51b66352c04e8d83009a08bc04886290e9e19d46f3800b194a376c0ce83751b4119ae2d09082833b08bc0058ca50baa067428081ed03fe08041018d63199e00e4335805f022e059a337cde71b6610462a18de486eb174c2e68363227e018c00a8035045607ea144c03900c507ae155837483ab104484140858b9617345bb8b7d081e1404717407583b601d4908817900d602146c48db51a9a0b1404e82891b6a35341628e130ba20b5c2e68da5051614bc5be408583b607540f580850cde0ecc6a7466fa42219bc1d98d8c8cdf0274162817900d60a2602685cd03f207fc33e4193888e00d40c88193029203f404383c900c102162e881db05ae01d43378cc30512021451b8d928513174416b8a371aa9021601a85d105ae172c1628085051214bc5e4428982f201ac04e804d24220244315873d0d7e174416b8a37058a24245c0828892131044644804d0aee15bc2e684cf1bfe0b8c259833116f62f542cf91ea810b38bc20780848cdf174416b85d502d219bc6ac85eb1aa919be2e585cd058a19bc51b8c8919b60de60a6891712120de448c466f8b9638bc66f840f029a245a144c5d105ae0a220f5c5d105ae28dc6df83b31b71075603a81eb07660ef46d3828b03aa37e20d0c00b0b9a32fc64d8c950a020a2c0d041eb83b607aa03ac1db00ea17340fe8197076a0efc8a58d8d00d605e490886370c561cf4337920b03ad2e061a6806283d707ac6c9840f1be501d60ed80751b4a0a2c6da85d105ae353416283c10d4b172c2e68b772392384203ac3b500e918b60bc806b1b3e33246a2814d012e0b1488e81908c0b18b404841eb809a17440ed82d7242205e403580ab026600d43028b811be6103c6aa82c5013a024431687270d4a47145c881eb1ba52e066df8a37881e02a2302c5d105ae367c6a291f9010907ae088805e826717542e985cd044e05a4099828b03d618142078d552412336a302c5cb0b9a2ddc51b82c5040633120f5c5cb0b9a351c6658dbf029a103c48741338b96367c6648d451b560534162840f122d02ae00585cb0b9a326c64f8c9521220a2c055407580ea35dc14581db1af6172c2e885cd05ae350c1628b77081e0f046c9407583b607c49088075078201340bc806b1b4e0a2c0ce86370c521d3c324867503d607fc3358605029204cc09780a723e518de6dc8d4f013a0242302c5d50cd6059c085c0ad021603d203ac5d103b60b5c2ea85d3075205a41e085d3044e17542e585d10b9a117c6d3828b1c36103c4878b81171a2ddc51b8075030e3312300c2d504a1179e885811d09f7118c22244f787f2118a1bac5cb0b9a2c4c5868373160d0ace14582b2851302a42078e1a83b70a240ed83252265076e0ed828918fe35046968d391a6646d42ea85770ade174c2678d3709662e64686827106ea0ea42f583b31a790a2614484f7064a47ea27bc1db03ca0a246ad91ab1ac600b46c1804d18fe376403591d50b9a07f40cb8dd705c62e6468b80a702ee0044300874f0c52024404a8d4a851331fc2e681db03fa00548da8289076207c45cc84f71c16174c2ea83a91a3a388c64383750a5a459a27bc33300c50a2663f81db17320a241d98e0b0ba617548da83a90ade15dc2678e230c0a0dd427b8d8c86eb172c1ba8b5e89ef12cc6fc437596da0dcc59d428998fe18dc2e681db03fa31fc66b856f0aee133c1e184fb173200541448b9100c60f1c1588374851315bc2bb84cf0b960a246cd8d871b26365c20784a716bd0a262e5828916be2d3c70191fd1c0d0a262e6840f082238bc6448e0316da2c4427e84f70512179c8414cd783e20ecc6614b998b9a076c5cc81fc9987002c65f85eb197131fe1da8d3b077e0ed46ed83b503b617340fe81f11732382c1e083b50b9a07f400a8d1d1c36103c02f806318fe321e1388d8c98ff172c5a783ef087637f41fc8b5a9733006407d4b938016329419285cb23e2376c1a68063006e00d42ff8ce7126d2e4620791f304e2364a320c8f7055a2422302cd8d04e23472256c03500c50de614484110bce321a1bac5cb0b9a2c348b18d9304e2348a0edc37523c20dd40ed8379095a0ecc2198ddb051607548ad44ad8c0a0c941d88e0b1c36103c25646058aee15bc26783c309f618146ec8637a41a3842302c6051bbe38bc1458501240918162b78577099e103c256860519ae14046f346058b96173414585eb1722366c2558e3489f70d8c27790f700c50de600585cb0aee15bc2e68c99194a32bc65f828b0a022e4c84883bd099e))) (q (q (ReplayFast.packedGroup 6 0xfa21f3c58b07cd099e2c6826686f701bc1bd43e58b160f92248c5890921122e2c4848a891b162424646e18e8a1ce236bc7450e2d1b563a286e88d931d1436446958e8a1a52368c7450e1518fe3aa863e8c071cf430146cf8e7a1c62333c73d0ccd18d639e86348d9b1d348ec45fd8e9a17f235ac74d0d991ace35a86b28d431ad4350468f8d6a1a3a33dc6b50cf5196635a86588c8f1ad432346cb8e061c0235fc7030de91a9e38186ea8d4b1c0c37046a38e061b5a32bc7030cad19e639887208ceb1cc436a46738e621b2a338c7310e1918263b086088cdf1d8438d46698ec21c4a332c6f90cd1198639386608cb71d3c33245cf8eba173a324c75b0b9d18fe3a985ce8c7b1d642e746378eae173a2b1c73b0ac5182639a85628023182400846078c0e0042301c603002117f62fe801082fb0264024817c8c5b16348c445c98b1e1722315c58f214118a62c790a28937164424d429f8b9a0a7a2e0c58f0b81107e2e5841e8843172c21044238b96108a20ec5cb083912662c8849889431644250449d8b22127224fc591093d170e2c785c28b8f163c2e345c58b1e1712152c5cd05490a862e682a0853b173414e44258b961092313c37101d5182e00591708c03002c65f45ff801632e22f3c00b196d159e0058cae89f7002c65644d5801632a2208c00b19350de60058c9486eb002c64842b38016323a145c00b192507be0058cbc83b7148c2f1410d821a463a0c9c0fd231d05f68b9805482f31cc433c4145a27619d2099d1370d4503ae88b8074815310ec53340918d4e1b42042c03900bd01d60488dc70122371403a808501220684075812b220a2e5c2e882d3228202a2075c0750366024488285d50b96174c2e68147015e064c091806306c20d6c1d3409180ea002c0998075001603ac0428091225a19cc03a8179032604746a9807522360524042912d0ce605e40c980fd028a05f4025806f03b60274162911e83b702146de4145828a01d20bcd1050016327c8b58c91192a05f4162917f191e03fc00591051922012c037911b0292447a048c07500160244099cca502f2064a048c07500160244075ccaf03260474707409180ea02142b785d105ae02448bf819301fa04740d9856700c603ac1b185c104fd03ae8828133242205140be81ef0c561cf431e81db029203ac0508d0283b705f4882813303b645d20f7c06f0c6d03ae0be86270c561d3439e865b0c7a03ac1388d7b1a8645bc67d4145a20a3482048c06f24224414099800b0b96173464c8c9f22d6324464a827102fa0b1404886270c561d3439e865b0c7a07ac64780af028a09f40a4912683d7028407f80ea810b02148a0807483a317340fe41a18016328a042c075010a002c65281b300be37140058ca502f304746ee40a983d602a2042c075010a06cc2ea85cb0b9a017c0bc91b503fa00640a2816d232209420bcc07502f247542e881a10c0106ce01b85d50b9617348ca41a1810a064c2bb857b051607440d980fd220a04cc0958b970af2068401a8063211e0d3417b801f013e07bc6c48d1b04e20aca0f7c133171207bc159c17d01d618fc39386710a5e366c8808dac83a302140c981170ace15dc2e98039227e423c24c85d50b9617340e681d10032086c8c9428b82562e5c7058da70a02388a0f7c2711aee14046cd4179876a01d4882808502562e5c2ea85cb0ba617340bc91b503fa0ea400a801900be05140b69191022e02a46e381eb86e6345414581ea82f301d42e8817903de1802145c2711b0107ae0f58b1683df02140c9811d1c1e02140d0824f032604741da812b172e441488d80831a4207bc1b98c87237907be4bf81db84e236420d0c5d30cdd064e2ea85cb0b9a017c8858013006e464a0bcc14300e904ce025804d1a1d02160958b97001617346578085197e14048a18c9a8157006485b408580160ed46594075810a01d48968c8b23c1021603a912d0016174c0f78085194a37646d98da11ade379c28080ab0266018c01b8039006a17fc112916919ce238a099cde71b66002c6528363082102ae6ed80858ba207bc16b8075225a17340428db51a9a3694162828b16fa1a941e0852f1c2502162e881ef05ae01d4055813303b605e414581a1170201d40f785d105ae02ac09981db02f20a2c0d0819301560a2c0d0912d0ace172c2bb856f0ba6423c031836306c2131424c80850396089404483c90889072e0d181cc810b15bc2e885670b820a2c2ea808508ba135467c8501058a35620c9d12d0ba6089c14585670aee15bc847806306c6131424c81930c16174c11385cd1b8635648b48a348327068c0e541798ba20b5c89686731b3e36b46a282c502f20d342568d45190617542e585cd02d20de46644179a25a367c6a282c50bd636ac04e8179225e172c6d1804f0122189c3a6865b0566064c22242b3809e17ac6d585cb233618b20edc07503de174416b80ab225a04cc6d3828b034244b42e882d703b617542e5806300be13ec2e583f90889076e6d39149051636fc6aa82c5010904ce1da8132834317542e585d30b9a00dc01a85ff0076339c1d5890f12260dcc485413380ea0efc0f785d105ae02ac0bc912d0ce644bc1e081331b4e076c01a86370c5218ac3a7873d0c9219d435f91db0a7e0efc0ed84a303420cdc03141a1865a37e2055d12d0016327c05583c10341) (ReplayFast.packedGroup 6 0x46a62f0816902ce00f4044516788ee459a8d1c6a30e1d354e24d8499008e354a8cdc63d0cea0e4a8cac4370825464e296846f0a0946462938083044d46261878317003d460615682c8a2f30b4c1208548a247163489151779cbe3f0419d8fc2a2eb3eec7e285011f9d1cb6368872ca2e716a48b8c5f70b8545be31b90c104cd3d1e7a38fbd04e23f828b6c58719ad45ae36c86e507e545a606290e2a2cf139424c51658b4a11bc841516384ba0ac46ff515b817e0f9a8acc4670b12420a8a6c3c908c5452e83985eea29302fc1f451478ac6450635283e4a27b10c41d4513b8b661d0428d863e9dfb3c0477e814d1d4944e6134868f0e9616ca686c0bf1a1944ce338868aa263095c0618268a25f095c1345127817e05aa83cc587056241e26b7cd6f0b9d448e852862ca23f11a42464d0d8b0e192431b86a51a1944761b98504a20f4264880c3d107cd43de2d390d0a1971a3435283e6a177169c07380c507e6431c1f350a387ce428613490998d1e1b8a849c5e102d142462198414a11f18f430785468e5f1cbc31e508d8c7a19c42454ed98cf2141a765cced0a0d38d631e8e2f8c1e152a716d0cb0ec938463478e109c471d248374e1f886e105270dc6e10ec9345668a86369c27352c1f245b18b0e16c2708c74b0b5d383e0a78eca9c1701040444e0793ba271c18089b69c07145429b90ea9bff14540f487510d2e0a320d7c1af0362160a0efc1a303bd37f617184b3066137e61098088827f0a6409f4df58b3a17ba6f9cee500563c7a6cdc5171b35379e1e884149bcb11a42474ddf8b0e37768cb906e9bb7091c8454dd98a92183c3a34dd7a30610526e9c40f06ed371e8d380769b8b1b2c32440bb8176051a642c04b19090516116824d028a468a045c49f0a4614940454dc3894e0cb26dfc0b501f536f60b8913901dd07d614c81f49b73141c6dac2a703ca0a726d9c6bf0ed21bcc33c852f0a0a36b62ab85ec9b5743043564da788623696041816c9b4725dc26d89709b430fec2e44d9f8766118a6cdc4670919364e1e78d929b2f1b2c3b44d93a3160f9c36e87649b230fec6c6c42f08b9037e2fb85e281b3037c00980d89b13145c3a84d87854e0b526c1c58b0c7935ee2fb8d7784f617126b7c65902b135a6368871e9ac709ac2af848e8647163431e431b8636005c1914d5b8c7a183c2a74d598e4a19ec8324d5580820e5c6a9c2e70639353e2e085710935353612b868f04cd352e35286489a8f1b6c384848b0aba0f9220dc43f083535161e786db07c9142628785089a870aac1484cdf8a32337a13bc257055a09da69fc63d0cf2142a69ec57d0936126402382e9063934ee34d90c1172934d668c83e68a1314bc2844d33854e0a7a691c42b1a4534c633786d29a531b6c21d8d278dfa1122691c13b083d347623d801e9a3710dc20b4d198d4a1d242d94d1780d601bc66283d10de2345636e83e69a2316542d94d0f8e8216ca686c74307ce15642d94d0b8a320e3a67fc47b08f2007a67dc3e7017e05b267cc06f00da143c2844cf7848e0832677c0c902b133b633c863c85271d4412c86970525338e12c829299bf01bc034838e99b71d0c38f4cd7a32e16ca0abc06b00d2061c0ab4ccf8de2332e3a185b2999311a42854cc587a21062661c29905811b0e33a8654800f0134361914f221a454400381d68d9b01bc3664cbf8026071a65ec42908452e260c58b8900ed32e60208086996f010c0e64cb38c421af2657c09301363b62360c2e3067a187e1968d7500b103c602583ef228a1b0407841eb8056012c04a8cad03d618e430f4cad82a201da15bc231058a0ada654c59103993296014809b067e0162651c42f02d9327e014833b065a35d402b4c9b806a021a64cc527075511861fc845b88c2176c22d4c958076424a649c2c502e605f2648c03906ca018a647c03d01b5322e1b080668e1b0d7c3864c89804e01623a2c74507e90bc6885816485df0bc41778582990f0bac18e4757843e1d5a168c2d10bc5320e21a818c98ff0d440304b99804601525cbd0db058d1d8601b876097270b741954b91815a03ea5c6c18d00f22e26310865c970309641464b7d803a07325bbc2670d0e1aac1634753892e1d4a51bc2210bc528d625184f292331a5c3a8491387de03c2484c6cd224520960d381c68ec3045c02f41818302181a3aec28705711d6e30486848eb312ac16e832c8eaf0e8404447558a2e18fa3a9c2e5068a0c7a3a7d0a7091d073e00c81ce8e9b0c4c29190bb09311d1635385628e7b05bc0a5802502f91cee1cf80888e730b9418f47358b9e1cc635982c885d70bac17485828e4f184c2f64721806e017a38dc6490e331b2c2244717845e025c01682090e051c4e1e882ff07c91c362df84f28e174534196470380d244f2380c04d220d1be60268cec800b013c00246f580d246a20f5c17103d500060b8800080f701a403d46eb846a4562005c00b21211ba62c7909880b3012402c40558092015202dc04900b5015e0248056891f1624247412f80d604ba0f6c06d03d904c60358130826b01ac09a432d809e0cb203bc06900ed0cae027832a8663013c198432f809e0cba0ebc04d03ad076602681d881e3012c07840ed809603b2077c04b01dd0dde037837680f301a403c426b8b1a09aa134c58d04d109b62c6826c87d7162c1f543e98b16)) (q (ReplayFast.packedGroup 6 0x9a2970c58f0bea178a664c51119914b7e05f8da6a5bb168415685ee99f710c43a086db19f54b6e35f87690bd94b661f486a50e1d49f693e85530aaa142c4508418a4fb1d4469f86ed24f906c60d881a509354b0656a92c115b9336e2cb8cdb1a71333e2ca8ccf25694b5e1899166a5ab0be424c4141816a0502969c5b30e821a1c36d9284a5a306d417c849ea19b419c86690e2a59f48448c652cd8c1a44ba965c4db24c54b262718477257d314e21f8c52a44b138c91252c782560a9c37092c584aa0a7a961c71d0e56151a8fec59d23f94b068d58ad6a57f16a426252bd8a622f5295dc53118814ae6860826ca56f10dc21d8c24a0bb10dc82e52b587a24652959c3d1198a43341f24c51887e3142420c0c9018e2102950c3cf25414ac600b81cca55f15942f14d35879e34d230fc61f024d037e2c780dea55b0c9c25a52ab834a127a954c0c921c54a9e18190b0a54b03240c392a3a47e438a22cc3c907ee1162950c0c91a694a7e29790f49a6b166469a4315862a0eb2872c25701924394837529d8a1214bc94dc6790ece17ba94cc319038a127a94bd0c104d14a562c3858b15bd4a4e2988df4a52306d41364ced8a12143c676528f8e8216ba946c589250546fe26e91bea51702bc06e5289834a0732943c2a705ad4a0e2889282a50b0f9c2b08268a50711a469f4d6f8b1603246b7527b8b2a335a939c51718f5498e8cb918ca45f0f3c8b252298a2e143c57f4925885e2492381c0970e05484e04e922e971b02545c640f182fe03c2827c51124c539ee19e8e7aa08b411482751ab8a5e46aa8e8c17b23a146fe28891be9b67143c6d950bb879e42ea656c02b1959106e1eb841a8e7b041439e5145809e451237ac0230de944b6215927a9bcb00ac9144d9b8862484a6a0c5111bc934e628791929a6f134c6cd4d2f855a437a03dc09300f51ba62fa86e89a5b01ac0378d39076e34dc0368d2f225a34b41dd8d410aee15bc9395281811200540fb527f8966001293ec55d083149ee09d8420a4f304ec93bc41f0b020a8a93ac06b00da338a939c4b3099e1e92938d0c304d149be0ac80c9102d49ae037881f20ce209a1c7c7990a1a49ac2c6806f00d218f433a838ea4d71634286806f00da49ac291880b19da1422935d26b0b1a143441a8ced24db01bc0368508a4d749ac3cb85270f4149ae286806d00d206ec107867b0b1a173a934c54f04820b62933c0190026073266dccdb0b65324e08280251925187e07c8b910251001630f8004a4cb010c06e5263860a37927b7c50f0a32145c60d4ec38a36298a707cec31c1e3dba930cf351cd5496e26e925a98f3137426c84df18f12fc6298852f17e1497e26b89c0a4bb26fc92dc4df140d4966182830313692fce26984dd09b62fca5f6cbef09ae2fb2928cee91cfe008c928525782260d8403042eb8b060bac23fc47f003d43ce2ca90f30bd9495615182c0a4a706a40fb52518126371c02a524f816a03ca926c8c311aa06ec46244b78a6217bc3b286950dae09d42af84b6a497196c33652498a3a122a923c2572105474e25991d2a48b10c40b6522f82a248ba921c6230cce0702920c3d107c948fe36d86fd089d41d62f690750b652e360158b8ca3b306648ec523d8a2e124291dd10d03ad37166e2844e88af115422b523982e202746425237838e127a91ac151171302545c44ec382a2052c76152338426093a332c665038148c60bf83ef01d90a061618280a45f082403b5035a06a0cfc8254de9867e37a2916c5170b9d48ae0b8817ca453054404a8078a44f18d43254b8d82a22e32000c2710001489623b84988c2318448c652238a620ab46fa52218d1e09b222bc4570bc5487e0c3844ea43b16bc872d0e504d1413e81b833f209d411619d833d2089455628f81bb04da44cc2484235846a455233fc65b0cfd486e708912e8acf189c2b34e7b867239ea90cc4770935133627a84f308ee127a264c4cd0ae213227a6cf4d02063e3a90bc33b200948562ca85ec9b7b09c411d8dbca427149c04183ac86ef0b8c1bb52118e821a1c133461f801e000c30f50e1879e4382906c3271e2d482e29285e2a413031c1f54b7784ae2dda64fc2dd193d481e89982669c8f03fc7234f359e6a040c0828ef29e6b3c040808f349c93392407f8e409f2b040c7ca51fb8b4247ea902c5f705a9480e38c85f0a3fb14c42f651fb8bda1c6638c8768a3f30ab486f91f5858e47ce359876aa3e310ac09d8166a3df1a1c1344ef78206041477b51eda1821bfa8f5c42b0bc5426684c8b94a3d3149425051e788ee132a8f2c4490dca1bea8f0c3cf23be431c85f51df818e438a8eec36500cd476e00a81dc856f05cc15b51d9845e1c02002c00503ad475e215816ca3ab06648e9c23d03ad018601a8060835706ac0ee51d1881e04d28e7c2f50b05472e0228320a39302e407d492582d2328c057814691df18f433c8504914319e437944858b121a1434786090e9612142d7484591de228442280c71249228606180c9114123be43b88ef018a2b628e2c5cd0bc50dbe2fc85e286db0db41d8836e9ac700dc032448f8606358c1f4855d0ac2123c89982689ac71b7c37186710d1e358a8dfc303237b11a424550a38ab2156c85151bb885e117a8d5c50f086e46ac2ae85590a0a46d688485eca35710dc2878db323290f8e2ae83e3091d) (ReplayFast.packedGroup 6 0x137c42b40bd817a0492458d3e700320f849e843c3a4a60bae7d2829c817b0c4c218844506320c440b380bd02da04dc6aa839f11620bac25d84bf07850bae2c882ea916316ac45852378876478245fc1671b7e048a45ec5fb26f122e622293ed27e24082092c523024a48dc96b85ab0862148c97893fb00fe22c69e893e6824b04942919236824b148c21892f100fe4f9c23d849909a24aac7d282a302564de42fd829d059a0a9c9fd93d10b26049400c80f701b6018445e83ff24c222fc45c92e9116122fe2d78749253e4cbc45748bd8a4648dc092937907fe10c429192f100fe018495593e70bf60064131847b01ee036c14e8499054e0b342689261117e4a7c45e53fb8afa16041f0849f026e42b2092c523024a48de00e801708f248da092d3790bf60ffc291843125e201fc9bc93e71f4a006495580fb053a0a8c166815d095a049205ec0bd07c14f2e0b6807123351bfe21a93cb08920dcc37f86d527f14ba68d2843525d14f7e54f8a9927be2a5a9fccae910f62a7c9f983d7217d4fde237852d0a0d3fce5098af3155a2bc4123852d1fe54fd621a8aeaa7e72bcc21a8ae8a7e310ec21b8ae0a7df137c4b253eda7da2bec26f8abca4c7161c93153ed95da2b8c57c90f315f54fae2908acea7d33e9414f53e79f4a007c9f2c13703ed3e961318265003d324e7478fa519263fd286ac58d21a94f8e1238a8aa7c32d8c5ac8b3f16de10d484353df86e64f2a978d2f107554f7652a8a7f1bb62f429edc15d053d4f665ad8b3727af1d44376907aa7ab14bc8fd53d386e646529e8c5910b9a098c23d8582a79f0dcc8d553cd886a11229e5c43525d2419a9e4c43b278f167c29785eca78b143c28d8a76a73f143c9cf53c3a786144c28a8a56a7872a2c2908c22a78315641538507082a4d2e0f2934a8b8f138c2e34a558a1e29529dfc51b14614ef621d8bb8a77704ac14f51f5a3ea17ba9dcc52f06e642049d6850503ca0a9c2ae82a1276f04ac83d4ba7974e4b7459b53b5a6061272993c499264e12829d9cdd923194a4605f9290a76341cc9a853af89960efc26353319686091c97e9330a5af148c96b53798b22148c9aa52b9a5ba0ab48fa51958ea21bb431e8679086e346c8ca812b0aba1564285916103ca4de233bd2b90ced4eb629785050aae17ba865d0cb04d5449e2c686370c7a43040bc826b224e083a357c1790d5e0b1a893c071224d4dd60dd93750b614e8605f8166a0bb166c9804bdd97924af482e41ad97ba4e840d68c34a75714c49d4c2470a954e9e05f812b02cd4e960da84772747134424e5279885649e498b852326514e862c6861318864b249ce539f8a362a2a9cecc35272631029cdd37702cd0bae2e6801f04c60baa874c43b21d14e6634386e6a72f1bc436a90bea72b0b9c1c14a558a32146c52a5393886e47f29c8c6d50de12a1628d851715094e3e2cc9300a71b2f2453b8c6916c22dde12381bb16ed35360dd8d4ca5df10dc977538b855a462a9c4c1bb12a94b36061818325994e1e53c931916c54e165b182ad17954e0e21b8d2ea70306ec4ae4c55887e10dc62a41f783ee0a8a94bc587252d4dfe2ba829ea6fb06ec4a9537b82564de615382a0a4e3095c061927102b14dde05f912ea52f4c0431b855b252d4dd62ad92ce8d63195c35850e7813a4762699d0e7025634ca9b9c58d1a994dc6156908aa32714dc8c991091be94aae95581f6a6df163431f536d87ae29629b5d06718594da60dd9367855a2dda9b2c3d71859316e8c9910926a1165e2cb859918b54506181870fa37a45043875363837625229b0c58b0c7d4d7e0b08228a6bb429c8de535b818e0f9a955c47b25554d661828e12a6af0c0c1f253558b9a422257bc6ed0cde2bda9a9c5150c914d4629b859d0bd936d612a8db4a69f0f447094d0f84ae1cdc68743e387c6420a851c0c721454d360c392cca69704ac150534983764be29a3c5eb21154d162b2856909894d0e12a82a295ef464c57892b515ed33260f28cc8a68342841f5533f8bc217641fd845ca60f4c1c387533d887617b299dc3cf21954ce62888515142d3476250849b0632347299bd13304d94cd63679150a66716549805331a3ea4b72997c6cb26554cb621d9160a65710ec2245329885204ec20f857d0b0242b424f839702d14c9e2bf90aca64b0f3c991d0cb225d384e2c58e12a643162c9908648a423484483753218d4a477a98fd0a123bd4c766da85ee8c8f039c3718647020d4c6e29b8af6a63306ec827c25704cd1b4618285130b16192431b92830d461b441c88205209d49e62159278a39f0bcc8e75221a442173a529c51114a5283e28a8513141d4c5e9409315827605a26a6cd4d0b9d4c4e989851f0a3a2952989ca850a42306a529c5150a26294a988c0c921454c3e01f8086a61b0ab439a52d384820892851d0a325a54b3615692cca617192485282690d4a15841f453098a26144460e53078d4a0faa982c3ff1f9148fe91f83eaa60706d413353018b1a335a97fcd4b07d51cc6398876aa5fb0ab45a152fb87a20f3c62352f988d21444853848ca423095c90848ef88d2144447752f78192345a97ac5a9099d4bce2cf843f22c14bc61d783aca1e714bc21f90f2a5df10ec62352ed8e3e1b448de52eb8b32335a974c6ef1a4d4b2e28b92caa5cf006c00b80daa5cb095c13552e3818e)))) (q (q (q (ReplayFast.packedGroup 6 0x1c7483985ed0be6155c6dc40bd817a01cc52a8811252a11d44158afa88eb01cc09d80bd10224a5421587cf08662954414847515b920de29785a10bd920c62978726905334340b34811817a01cc40893c310521634415c63f0dfa04ec2158449086605a494092769053204405e93c30b1a01cc09d842b0c6e43049cd8b66902301cc05e8a551021204e17f90b0902304ec21593a1252d1f3e09d842b24f21082389c43322591ade6a98d3d084510e615081e50a0d01ce05e8073252a494c21c8beb15e910e6039843915be02f45688afb252a0f4458193f5210d10e605e8073252a10e441592531bba4f7a2fecddd153d14ee12f8181019911d6297875120e6485221cd25325d62b8a1eacaf91592494c1e9c6490ea21afc839866f277106e60639100825f3cc4993826304ca4622039c0bd00e606e409789f886174cd427042fb84ae4352097c30b07a216349e186490d7e1a949a783e7017e03040658a0d07a604bc52b837320ce29ba097c58d2786192435f83d105f20f5431b90c102920a1c29d91650bfa41ec17d9087025601ac21c812f0c9611d494f916688eb20dc23a45fd984211dc27293b48a770f449f043d584aa095c95593b7167d0f4e17c83d10b1a4f0c31b90c10c921afc0a48287183220cc4188a811fae0bec843812b02f64aac097825504ce0f4c325430b8b1a4f0c32486bf1876310c600837326d506e605e81b914aa41749808599169d0b362ec84a0837302f403981b907a2163419b82cd0c9218dc82e934f0d4a1afc860874305f20f9c05f80c101960c2c29d812b09764aac12a918d07aa099a2cbc1b5093914ee1e8907b0b66463483693a50b2d11ce23b849c86170be42418a23061604ac25d906d07aa4632185c7cf0fa2331416f830b0d6e17f40db906c87b707949a143d99c0614dc2378db88723314c20a41b9949e06e44e389e106e6163432486bf20ce41745a0430da34a30aa0dcca4f0b1a0cdc0a48483050e204c4088a5d18722fec1b986490c6e1a8c35f90c1168a095c2cd826904ce06e40db84730aba0f641ed8d3f0bfa081435b830d072111ce84386e120f605ec23980a3165d01ce05e807324a614ec5688ac315be2bd43898b028a7701cc05e9253252a20a429d8beb9bba2a6229dd253252a20ac29d8ddd152114ee1e882ff0a7649041b986a51c462a7a5f4c3d105fe14ec92083730db64fcc693482ba4a63774549482980e602f49299295232e41bc54a4073817a01ca389c3d106e614ee17f853b07c9180e0ba8b888a770e3433a86de88eb180c0db904e87ab06d49d143d3836e180a166c50d08ea166c38941b18b360b32039cec3036216345f593c30c92173c3a886a50d961a3c3378c7717d22d8c6378829105629e460a82ff04ae384c1f5919b089215741e983d5019601cc21e8267036e081430185070a76454263bc58d0ea241cc32486bf1c3e31dc89c92b517e931de2c68c23167e46542d0843704ae075427e85ec97d72954999447588ea14842898a308e270f442c682570b661d0434386db0e6e099c920846525a111d659e8515144506c676181491dde06c2166cd19248106c62c682870c921a8c35286bf0e262d9c60c8beb106620c41668c6518ee3f5c12b82ff0b42421c8418373072206c40bd847508e600ac0608b2f825e193430347138b1a1924352905d166e2cbc3898b5a9d8716347618a4f258249ec61b52c1949e16349998c4327a63002527ca4f0a42144c5314a4f97fe14545274ec38b1a30ec5a28ec31bb942168428de6a56b0dcc95a52ab897642b424f929f8bc2059a929ca0f27d6286289cc2ff269d40c65628ad51feb2b741b992c09faf30641668c6520f631da7dbc015003a0c725cfcb9f05fe2e92798c4bb215a126a66bc5cf0d1e099c2ad8cd69c3f0f4470f4eef9dde144c28a8a509ddf305c2908a7e9d872fec2898c389aab11ec23c93e6992712ec291849909360c440d393e6917f151c45ec50f1d8522e6218852300fe0c6497848b1a35e071c25fc263053912de2d084b6897715fc23d81f687870a7c13193e6859b31941e88c3a83630fa461d40bd817a04ec0d684310a460df41de83c1059a32f41888313063215cc2be858107be007c15192530362133c27942cd87660df41d341ad8a464ca48964125879e384a05ec12506260ffc9bc81ad117a02f425d82cd078512ee18c83110a46498417543c386320c4c188852324c23e949f382a3003236fc06d8d1d0512049a0d6c445024a0c4c1ff831906224de42188523029216442e68497035a17ec9f682c327e23edc25d9021059a0b441e18ff511623f5c38b857527b63bba25dd3ed27e217ec22284310292173479888b9059a0b440b69031095a324a0d6c4d1024a0c4c1ff831906224de445e80bd117e0b3445885750b2616ac25d84bf053e04ac05e80bf0b1a049418982f91aaa06b49cf92ff186e4ba461641ad8b661d043a386db0c1e0fac0d6850f21e714bc2a341ad9d8606b26aac0bd017e049417c8d55273e319463b852f18aa42e26aac5b30e821b6c6aa83e90ac244e26aacc27187243cc61748bf86320c449f383190032036c07d8c95024d02f6291812506220c6405e9261117a4de445f82cd053a15fc13181c7093522fe21881671b7e0c4c1ff88bf1aa949860d893e69aab10c4189816d073e0184930905710d2) (ReplayFast.packedGroup 6 0x22da528d0f313a522c631f872b24d120a61fe827c8fe72fdc599826311351ade2c685cf0d1e12ec538825521aa20a41334537808205aa21ec3fd06160f441f380c7279a22ba185cb4b18562294131c3d7086a42fa101c7510cde18fc395820306e634e48358958840741ac4a6412f84c6080c215813b14ba46a4097420384c6091405e86b70a6e128c23b88b10405092617f8e128407163452a87510cde18fc3b1872b0b5a120c5288b450a5e33e410183371746290c58e87f30b4220dc2f7843d0a8e152c15a82490615080e29787510cde18fc3b1872b1746290c5d28b9f2336384c2a5855d0406141a5d1d2dd275228a25a2ca5b176214bc9984a518b1a295432486bf0c7e1d8c5289195086e04ac1b98b1f106e2cca29bc6b7048a2d1429b4a71897607dc8568015003a0c7424e45378b1a29543a8866f0c7e1d8c5d18bab0b3a14dc23785ef0a0e0a9c0f282a1025629c25d9d18909312eae5af8bc7174f14bc96e4ba3a32a10dc1b99351175634bc59d4b6da32a10dc70f837326a22ff25a2c26311722a241888fa50a4622e493082bf05392a2645c8523165d29c62c686490d7e18fc3b18a5114e22a2412b8b45178e48bc5dc4b45855a4b748c5853718912a265af8b4f08764d42538ca5b18662ec497e8e0294a3465470f843706e62e8c6978b328d6f098c12286b7116229542c686490d7e173c347863f0ec611dc5388a8902562c7c5288b60963f163431b86dd0b9e1a3c1e88b1f0bc22cde9d083e6963f3cc424d8255260522c623b85231172126c15f88b08d6f163435b8a550c7e173c324872b0ec61a3c35f939d168a28ac09584bb14a11ade29188b914ba04ac35b8b37163d1ade45e93c5086e387c8c186b6968b295470f8c6d17924eac53b4b3786262cbe6aa8498963f18fc324872b0ec61afc9ce8e1f18da2f245f38a7709b241aa544ca711c3e2f245b0938b189529c661a8bb527062d2a52bc3c3104b160421cc3b90845098e131843909a2163452a83d98c7e1cac87942638a46098c09d84bb07b2209424f83111f4a0f0a1ecc43100fe05a21e1c2bf053d098e13188b90a4612ec412849f06220afc1e14263848a22e405e85230872138c268812b07b215fc13181c7093e0c447d243d98a1e163452b86490d7e0f6470f895287b316343a8866f0c921afc1ec8e1f13e9295e2c6894f0ea219bc31f872b07b214bc5d982470a9110e605e84e30b1a10e452a8a570f9e10cc5384a57817a13a421c83cb14aa138c26882450b1a18fc3b18a570a7e1adc5158433055a2f7221cc0bd0b1a10e40d6843314fa146c4ad4a7d89c629c631f87630d6f1adc2d08d2f257a17b235bd1fd16d910e612280bd09c64de42de84390a4613442c688b90d6e04ac25d8825093e0be418883c3054e295c36d863f24824f1252bc76314ae29dc52293831461295e3b1872b145616842f7906b257928ae5b0939316d927de00c801d07c11ade2c686b7278a387c21b86bf0ed2146c8fe8a888d6f192435f8e1f13ed10e629f8253176a298c62082470a623fb21c8c0c7263d091605e8391048a17dc9bc8a7113fe3bbc2c6863f0c921d443b186bf0cde14bc51593b90d6e1f3c21984388d6f16343a8866f0c921afc31f87630d6e2d6c12b85a114ae17bc8b882a726fd28ae05e8391048a17dc9bc89ff0a5e1634777863f0ec62fec59b85a1106e17bc21982a70f9e0a8460681e51456103c67646698cd21ca2538c0bd09a209142fb93791dde163431f872b21e627fa528c257209e09a4414c1b5017e4a7c24d424590523bbc1c8858d14fa18fc32487510ec61afc33782450f9e10cc29784398bda17cc2ab82a708710916777852f174e4ee458f4243848a090c30246b797f64ee4617412f897604bc35b45e59dde02f426884e30c7e19243a8872b0ec61afc33785e50f9e10cc9a889fc8bcb14bc2a485e514a24ee45384a7d90523bbc1c8858d14fe2f4431f85cf0c6e1d8c33d86dd048e29f459787cf086634bc5b24b2f94fe2f441238c39182e3bbc25d858d18c60f4459781e520fe08340da8071093612742f082f9229205aa597c58d05420a9c9ee4a7d89a2356a414c39114ba22e405e83910b1a2cbc291850f0c7e1cac3b184bb09c62094297849f06220f0c1538df5179e20a453e4b2f94fe2f441238a5d0a361344271863f18ea1cac298854894bb148c99383191925288e4aa85e5848e26aa1c8c0bd025604ec2f285f726f23bbc1c88a230bee04ac2c6863f0ec628ac5ad82570b42295c2978d870bdd295e13d90d5018e22ca515c58d0c921afc52b4a238b1a192435f8a5c872316341c845e5827604ac2c68a231dde192435f8a2b0bca297252bc3d120f6105421f8c048bcb16342e7868f0c7e1d8c35586930bca29c44108bc316b6095c156904f1a5e46048598e03211605d487345e58b1a192435f863f0ec60f44662907b082a4f645d385e514ad29766178bfb20f60f5c6134a2b8b1a3bbc1c8c6490d7e30e463183d10721288e4ed8a230a1e14bc52e8a2a963f2f0c96e8b5a945714bc2c685230a1e18fc3b1872b117228ac58f85a11aaa17bc24d82a7116128ae96e8829145529762c6863f0e562972414c24710512976268854694af13f49234a23827604ac2c68c6314fe2f441e882470a3618fc324872b0d7e10549a388298a36152a23ac72b0e52)) (q (ReplayFast.packedGroup 6 0x162421d8811189529062c48ba514821d4437691a51c3e2eba520c6131481289e6978a2695ef167c8d286bf0ed234bc2f6852f146129065dc93c71791287e0398a8500e60f0c50f92ef1482163457b8bb1177645841568b689777163497788311763167c2d08b5295ef4bbc5e98bbb15af167c4184a4195ca2bfc2cf852f0bda1d8c56b863e943f01cc57b83c3179e16242188bb1054e0a7c150825503ca287c156863d0cf22f0c59b8a30943f16245d28bc3143e29045218a450b422f725d8c3c30b122ec41e180a922c22fde2cf85a1144d02a621b80a897632ec45e74beb9a5e2fa686b904e976306ec2188167017e2ec25e7cbcf054e43125eec469106e0f5c70d4bcf952e4fc42c49160952f167c2d08a96978706ec8934bb18b1248825d5c437087622a25d2c43727792e8e2978b9fa5362db62348506966f11a4599c52f0a0d19de12391f8841f06ec33b820e87870f0c09d8b1d0b022cbe151842b262d2c76215813b0872348a542c50f15092bde2888a8482d7034c03f816a878704ec57b858107852c0609d83c295ef04ec1be8cbc95af162c56c4acfa09e2b36899911e95931cb42a74ac189ba26da55ec30309ba0f443874ab18c7a11a476c4aafa1ba36ac1344aa98d0e1912549ccbd073205a2544d39107e5228666288a10a0929f60dd916e94e32e8c6f3438d86e60e3252ecb31149a35345604a5786064d3a247cbe7116e29dc06381bb091d28ae06382fa942b0dcc182924125661b7c095867919920a8a092c3050249283e2c49348917f294c989482b8b9a07dc1518019105522c621a9397234920ae00e83e1035d20962c492f88f9f0c1438746ff818e42822f2c167191e05a20d6c0c7268104be1b990cc817b0f3c8b54073835a01cc09d812f017a2b743e786ff0866297429784d109c622fc56d93b10e5106b60d68073085604bc57c8a150b1604ec57183cf26a61a9459b41ad8b1601cc09d812f0bca02f450c851b104a4de40d68a5d0bee10cc53e48258dfe01ca2f2c073027602f42f2937914ba16f427185bb0a7e14bc81245e580e604bc2f246ff827610ac3e78a57017a10ac2e680df027646a22f2d2530b1620aa25dd0770b6511d612389a486174e44833424581fe112a101c58724f501ce097824515f2080c185824500e604bc579820309d204bc52a93f3159e11d452886ff15d111d60978add0b162ac431f87631a5e2a7a122c12f048a2bb4122812f0a5e2a649f891fa87ab091c4d4424584060c2c122812f15ae162c1ea430d906e2e6c85f424584060914185c3131172148c03984e9165d091609790310b160f4450784370ea2421c83988371525080e039812f061a134427182030bee4de452a9031048a2b2457c8aed06e64c6c57b87290a8d091612293f3159e2b041858af2848b29544b6852f086e09145f48acd07a7167485c4245a79e2ad2101c30d09c61344097820326f216ec1228af9155e2b5c50a850f2636162c123872e848b094c29f8245155a2bcc509852f048e3fda122c2530a7e10dc1228a1915622c0412385311fed091629f852f20c20ecc82c4203861a138c268812f04062be456b858b0bc9080e1e58a5504a614fc7f9824515522b14567858b04050c36097830d07a62be45578ad7142a143c2c5881087a70c341e988b915120c4409784bb14222b7456a8aab117a14bc12384371f4a11d42a544bb861a0f4c54482f9025e162c25d8af314262ab49e288118a5e1fce1238e3489770f441f286d90dda387c0958a5c87a70f4c09784bb15911ade376841489770f4c0978ac507a604bc563858b07a60c340979253155210dc3a890731a5e2a4a1e9c12f07a510f669490b087a70e14929843d15f22b5c576858b07a510f61c29253087a09167fa838524a62fa41228ac0887b2b542c58649265e2b82186c12f0bee4de4929830d157a2b2456b8aed05fe2be492086df0db219e483986ed27710c361868a93158e2b3c21b93d4861b494c186843d17d23fd221ed3cf15810c3656a8abb05fe2b849f890d9216109161b9858b232904be408812f116217dc9bc8245027610ac3e7830d03ee29c40b380150032294406d430d885604ec412430b85fe436492042458976204409785f726f222c41228b3314aa0c342c687510c7e18dc37286fd0dba1adc61a830b087a1fca35bc30d0b1a18dc36e863f0dfa1d4437290730bee1adc21e85c10b2616a458e825714551ade9958c4a861b17dc9bc830d0256295435b430d8b1a2db45278c350ea21bb41864b6d8b1a2db45cf8521149a387c17f8ba38de21b749204b9f8ea21bb470f4b6d8b1a2954324932f18952cce25d82450b1a144c3a890730dda19bc59993b913b12cce95a8b1fa792279225dc811025e22c412285f726f212ec5ff8b3d1826168412b8a55163b0f442c690830ea211943768b1c94a30ff43f9c27b0c5112ee2fb937914aa16343a890730fe6294409584bb16664adc41b44bb94aa16343a890730976300c608843b23f912ee25d8b1e8fe716342fb937914aa1d4437286ed08ee16a48b889cb04f61fcc58ece1f02562c7a528ca551396163432486bf0c7e1d8c5b648b1817a04bc2fb9379048a22c42c68a55105522c62fb937909d2138c2688a550b1a18fc3958a5121e6163431b86dd0c7e1d8c39585f7273a151c5f882ff11624d3c1f5827b018e) (ReplayFast.packedGroup 6 0x11fe2c392ea88fb11f423f441587ae192497986bf054e4eec20a44858b3612123f9c59f01ce34bc258cb9b07e50f8e1f184b101d201cc4588a6d150a4e3a3adc5b30e821cfc37790731a6610522fec1e50e3a2db2258c0e90b120f8c50c851f0bf90f8e28880e904d7162493d41f7a40e35020eac1bb04ae1d6a074c0a900e603a46398a87187e31ec28a858b03aa160412a8b6b0b4218fc3b181f718d60f448ca84b10fe507de5b58c7b1a4610cc41b41d581d202a40398c73187e162c63d8a870a2a18fc3b181f718d646543f984fd03aa31620fbc13b053e0a9c8c58c5881d302a45d780e915022bec0dd937316cd03a60548baf163e16240748a1b151611a40fb858114662c7453c83d10e2609aa0fbc0a903ee29e41e8843707c604ac70f86f114661c4e12b85a10dc10f8e14f8a33054e095c2d08e1b21bd07de054813b14662c7453783cd087607da074cb1f01d209542c080a9175e162453e80a9175e16245818aa108d2168458e8af507a21b84135c6f10e3e1d9451340e9963e02a45d785890e2603a463784370c7e1d443b186ed1c3e04ac14f8b6f054e437a074c46901522ebc2c480e90376173c3a8863d0d1e1bb43388b3703ca2b5c5b182570b420f8c1354b378b121d443378b3681d302a45d7814915422bd45d2812b01d12e9621b8469054607942834713975e162409d829f054e1c4c5818b6f03762e92389c13b0546079414f82a708562ebc2c48bbb0c7e2f0c94187630ab60dc438985f0977704ec14f82a70856059c05f8d9315d52ebe28f851115152e96215813b0b42095c893916103ca10cc93b45078a5e20dc8848506963f02a458f8ade96cb06ec2c4931904ae16845f586850c1210cc1e68d22963f29940dd8b1f26e62d325abc58725d6313a538d05d15c922c62c4851f0f9306ec66b47c78a3e162431f875125f21cac337854904022db229dd2ed16d912162c482570c12451c242873f04ce12242d743998b36343a074c58915d62bd43e487c716062a841e78435234a11a42d388b114e20e6437882fd060e03a436e86e10a76438a58fc51f0a22298a57cc58925952a262d380e707332a2420a40a9873202a403989fa8e53452c3944a7f84d24e641f9439981520e6457c8b6514fe06ec28f825715ff16248b74af7854e2902529c5110b1219ec47743998152279c054839908d2294c2c4859f07ae10fc57b852f0bda1d945d4898695ef02a44b74a5388d214445768c4516b6167c12b858921060f3c6174a418b3e0f5c21f8dd70be1287e00c93e4942f144471787668eb7169c3ad904e915f169c12b875a906301fc922416b885604ec1bf816b1f490e66215813b0a22163c03983c30bee471458e85290b020a7c15182a703ca0df4896843307310c3612b92e283ef18fc3b185a121be420c15392c4815302a42fb858f00e622bc0fb830d0b1a20c46348c5715ee2eba418c073015222bc0fb830d1762163c2fb8a170b1a4bbc4184a178a1a4d54529430d97624bbc2fb8a1715fe2bbc186851504f60b5456c82a70b1645820fbc1f7115f02a40398a1f16ae17dc2c78a41115e2bde2869355262522be52085890bee18fc31b876321821b7458f8437174a0a9c5d78c2b03722bdc4574baf8c7e1d8c21b8ba5054e1d4437691a50256431258fcb61263229da520c5890a2218fc3b18a41163d2d5e09d8b1d0b020a8c0f2829f054e02a42c785f7085647142868a1f0b1218fc3b1918b175e29b45ab81bb04ae449a5d7c13b0b12163c2fb842b238a14343a8866f0546079459b4ba984ae169c3704a1f815201cc50f93f1152e16242fb8a850c7e45843738763054e17b42978af315ee4fe250fc0a9152e01cc09d8b1d0b020a7c153858f0bee10ac8e2850d0b1214a41be912d10ef10cc8b043998a5e287a186cae515fe2a6c43b83d7061907de03980a9176217dc2c7813b08562c748e2858107be0a7c15181f7054e00545d4827b05b205a46fc8399225a10cc9014ba9827610ac2f241cf8086073a5d2d18b21be2d5a57bc27b05a9287e5b691090be520466d6850681530f0c0398a1f015222fc4088af725de2e945d4858d279e2bfa5d4c63f27a61d8c6978b68974b22fc6038acb0b3e16348b082ad16712bde62392ef0b3e2bbc2c69161055a2d72408cbd317524f3c5e241d58ea21bb431f87630b3e462c8d281d5054e04ac96246d186e61b42054c073143e22fc1e18af7102202a256bc437053a0a8c153812b22c2156420a48118b1210dc4088a4114da167c8b082ad1461204621b8589048e290431f87510ec61bb46978b3d153e06ec83f81e516ae46949bd918a815301cc1e18a1f15ee22fc2c4881101522b5a57bc8bf174a162438d4a1f80e62a1450f47f3886e162c31f87f30ec636b2520c5890c7e1d443b186ed0cde289e21b84690a5e17cc9e085ec8fe710dc31f87510ec61bb433785f31c3e141c153934a8cf716242e7867b20ca14043f94a1f944e0f0c50f812b148201cc9778af718ae2eec5724af78b3e469435f87690c9217b42c6852f15fd290603992ef18d2311c577852f0b3e16343934a27943e04ac1e18a410b122ebc0548bcf15ee184c5134bcf8152162456bca6715ae29da5d7c589102210dc31f87510ec61bb48d28e1f082a15642f6852f185520462c4863f0ec620446978b4f0b3e17b42978b609023))) (q (q (ReplayFast.packedGroup 6 0x27e41f186090ac61b6435f83e7017e49140b383a1025642448dd416b80e610bc6168c4302d630dc1f1843f0bd905ae1328581027605ac21141258bf216242178adf16062bac5508469079e169c30485630e0e1a9c8df8ac3079213f48dd887d086642f2074cbaf04aa075407483c3024a11a45458c5d18de2dbc5eb843f0ced04962c4812507c61c54841416b82d61792074ca6518862d345db80e908d22d920eac58915662b7c5818aeb154211a429783cf0b3e1f1a092cc4d079e22ba074cc2d14ca310c5a68c3707ae289a054c75b00e617d421785cd25c21434132857501d204944158a5f14da04ac14b813b1b7e0b5c16a824103920754054848f07a2226418192410dbe183c26e854e81532ba454f887b01522bca0eacc2b14c62b745a588a5158206ec0738f3d0b7e3cfa092c0e900e610bc2e692e10a1a29dc0fb81d50d6e04945e48b61055a4e320fbcbb514c62b745a5824726d104961e8812483ab2ba41e7812481d301cc21785cd25c21434132857504aa03a44158a5f14da04ac09d81d5041a22549be81f7060626ea106c89509f107564b4894f0376099c5608acc81d301cc21785cd25c2143412a81d50d5e03a453b8811116206ec12a8afe81d311a42c48a1514ee03a45338a29041a0f3c43b40e9837603a40dd93731659285653b84f891630f442348589269e18dc1818a4917522882408c3d108d2162452b8ab9241e2a4227cc4690b122b8454c8abb079e169c88791be83ab11a4039842f0b9a4b84286857504aa162435b8b451022075427c8a3f14b2289443bcba90a5e1d9496e41d58b1211a45a288110bea21dc26885c107ee13740ea4877837611a42c48acf223e2d04383859f07ae1822408cad315562a5454b852f07ae1f1e70d92dc8e1f14b495641d588d22f6c59483d703a91ade03986af885e1734970858106fb04ec549420d94862af451d41258b12384c1818a5c81d30c0c0fb40a9887e0832038c071117e1d6c074837d024a0f8c2c480a9142a2042054c0a918150df609d8b2e81d3162461680e9015230da074cc43185a167c09d829f05460a9c0f28ba280e303a41be8baf0b1201c462e80a918dd01c603880730bf22ebc50f8589085e1abc1f187c7185a1c3c5f283c92376118c21983f90bca04ac35b87508f8f2ebc2c480a88bdb167c234858915be14bc2f688b10ec91abe1be89f88bfb167c25885ec841b0f3c2d380e715120fcc09586e702ce1b6c8ad4071975e16242fe8c5d17ae02a463793e315162ebc039842f02760a7c15182a703ca05a403886af041917f65d789e306fa21dc1f1852f0f8e167c2fe47c794de1f1c5e04877975e2f2c53c8c4d048e167c2978af50376285c2f782a7053a07946ac8b6c8f8f294c70984890f8d1c562cf85a116b119ee2d48a7081d301cc2178a85143e1c54536882b025621dc074867b07a2295c44ccbe31662296c44c467b98562d2c53d88a481d301cc38a867b085e29b407448778bea10bc1fd83c508c520ae03985f5085e173497081690bca0e841fd846281d32a1443b882b0b2616a41e8870f0a5e17f452480e917c120ae43b84090b1e01cc4158a5f0256225252dc43f151122561e8870f0a5e28b45958ab91456225243bca5b0812163c415812b10ed29ee21f8a4b87ae2a2243bc52f145a29645ed84dd0f8d19ee38a8a850cf61624039887714ee162452b80a917c521de0548c2a8cf72a1438a8a4b07a201cc217870f0cf6164c2d4852f0bfa21dc5368a4890ef17d42c480e917c22d545de8459055a21da33dca4b07a21c3c23484090b1e01cc415812b14ee14bc4508a2d173a292433d87c709124d3a53bc42f14d91c3e18184dd0e1d29c62fa83f714d3139c2e04a4b9496296e2c985a90a5e17f452c80e9185117f621f8a2d0bda04ac3b185fd0545292e20480730bea163c415812b0a5e28b452c87c709a213742e083f717b528b62cf843f07ae375c2f6471580e610bc5428a2d06fa296c2c985a914da292c5f38c4b186a31b418184dd064e119c2988d470e2a12d2525c9d914d2299c53a8a4b079e134c8a04a6d8bea0fdc8a64a6981d227d252dc07314be296c45b8c4b186a4c845794a5f8bea0fec6bb4a5b88d2162452f8a2914b6299c2d0852f079e284c5d4871f0eca4c745b64a5f8bea14bc3e384d109ba17041fb89ba94670ab43099292945b2c045428589135228b453b8b61055a376a516cb01130a26a42c4863f0ec62e9a1bec07306fa110c8964a2788d207562c481d494330c0c5ec48af8b122d8c457938691632ea45a6481198864d646114125989a049460a475b80e610bc2e6852925c1140e2c4863d0ce2384c6a08c4289fb0f2427b44f987a24db220ac3fb04f90f8e1e8936481d3134c29687c6815310fc20a407387c601cc0748c7114f614540548b5718e503a603983e3140a01cc54283e300e613e42c08b1d01d24bbc3ad8255116228641e785950b0e16cc66787410e7e1c7439b90730a0613f44084a1994e22d4a458cad920ba2d1a3adca730a2a289a27cc8b100e60f8c07485870eb6145499c8a5f09f228b23adc3e300e622c407492ef0b0e289c50c859515b22b941e7875a944f2d7482e8aee9433417420a8b52916301cc1f180e902760a7c1538a851162457c82e843b16a522c62ca8587265a2b9227cca6914e60f3c66784f90731) (ReplayFast.packedGroup 6 0x11406e42e785ce2fd2098c1772156193433080ed190604c264cc58f050a33ca649c84f10b6032441c4c8f991e12a42558e04991f36642538d849903003419544158b8210542e14847908e249c06388f098f731ec6408189030a2322640c9ab0306234a63dc86110aa061c41c4c77823a322a639c96326c626b2638c045236531be28993d698db032486a4bc39c1e2f0a5e4cbc91a5d31ae19f8f2298cb438c2c58d4a91df16244774c5d8a4e422262cc51b1bb5314e7c681031e95313e0118702989b134419e90349883451464091d09877148c68e4c398a46126209ec13d03e60baa09ec01f027a4fa2440c50f22d901ee8d3807a90e721cc44080c9107930de06488c6985f026c6db4c2d8b3638448274b7d808e2df418f4c2ba71227ea613c0c9119d124628e839323461242611c55f04cd30862c8858f09e9305e0a8924c982b35d458c4c138a3e4dd2603d10f091530160cc8bfb845e075a5fac39706412fae1cf8cb8925714449ae48f59256031c47a4be98192234a5f3c52d0a8d2f961549069058e07949694be388d22aca5f0c2a921152b361208acc97bb351c9474ac986e60e0c81c470f83e60a8a33fc525093508b656484908403136438741bf813608b40cd80270402093433f81be97b7012404d822d0c092f660d18cb697532ea48e044b18b3e12c42f84bd7806a02225e0c03f01112ef61e790c8851b0ac412e828c96f72dec5de8bc08943148c25040b3815e02cc20f43d389a614c41e94b7b82a22f02591cb7b05622c8a5e7c09300b1184e2878bcf0cf214149d685530c252f3e3b3863d0aa217ba5e4d1f323012f0e7588eff029a3c125e0cec902963aea5dec14f1ed92ede5db8a0709a6282a5ddca07270225da5dbc4db09ae280a5d7ce6b02063d425d5c0a701d92ea68e1824c8517446c1454ba5895600125d1c2e306592e760118056828b066c100814497373f0c1388ffa96ff00e40e681c716ef149424c4b7386c612b45b6c3cb075e0eaa5b5c5f508c52d9e23b84e309352d960d481dc96c300dc06d40098012003c3804611818e47ba1ccc58d07310f9e1e7861107cd2d5e70d85f0968b0a9c3959178966f4a4c8ae8d36959b11a43388679159a123251fc52f147e0b5c12093b296634b0c2824ab18b122ac2568cad11a212cbe25984a92025274e287851913a52cb62d08e2d21bd2cae28e8c22965301248ff4b1f804a028c0a580990262185c02b4b1985c60caa589c0a302de04c2489c17f12251b1e36d86c69617026c02c4b03a0e210ec85a4b018b3e38b48c54aff9ea63e547364afba00612cc7fd470b83321c2a579c0c9225d0a3e12c828e95d70f3c1f84ae98676410256ed0a724912b5e7e183ef1f952b4e08080ff1cb52b3656681b503ca0892568cd450e8111662168458959f00ac9094a1981fe28622f6c0830bd929b62168a6c83ab14440ea4acd8a222db2561c5f923752b062939298957b14448de4abb8bea364255cc095195904e6215813894e314945384ab38b1a491a551c04d1b791c2e259870b23a528660b88a189543162431f46ffa3be096437f4a9f808a42bc06b4a93808a0c72548c50f0a32308a545c1fd04512a2621b90de950f00ec032487ba08a39f443d8e909503103c1bb4a7d8942126c23c831c8c2f44a430b4a7b8866117253bc38300e929c623d81c3093529be0b68169015e23ca533c01f026e4fa2532c43b0e35297679a8e511c8e38fa52bc25914ad296e4b4896505fe259a52cc201058d295e155828e891f0ecc21041398272123a529ca250bc529260f4828c947f0a9c87a4a3b808e1262513c019197d28968d0816894430b9c00f4a1f870611e4173849e9437285c7828e4302063be250cc0a101d9285e50b8e4b020a3ce250bc0ff020239620f6c50103d9285662a8c4d08763192306c60d04cd07de2c0857f03ed103634c8737081a0a3a4ddc58d252909de2d0827691830aac164487b86723a0a21cc42b07be04e421c842b083e04e400f46d18da221ea458c2ab162522be44c91cd12f5229605c8582905720ac80d473b80821cea44cc2ad0562264225dc595097522562ca907490f72dfc1588b268f8f4adc3e34877855617c48cf82909057407c2f58ffc80033e5c7378f5520023fac0008fcc905304640b24811810644f2149c58d05251f2615582ad16151f1e613843f185d1d6e5d588b3087e22aa38ac04501b51c1e5b982b116311b4615682ab16291ade34a87648d5f10bc97040b1816202cc2c146a78b8620a42e046778b2a1c52335c0c7254517b62188c988ac72fa496e450385564a4a27cc5190b9d123e1ef841e88170aac4b043c3951e0ac4551437d8a5e42e217bc42f08c509ae19d8108841b07941b8850a83ef0bdc7d241d588d21412074c43f01d105ae2c4851f1bba1f2454f407180e22a141354125855a0b1a074c3d7217902a61828a1880e301c40548baf0ada09542c48073085e173407485290bc617e40ea816b03ee04941e8934f060a308c59f84690cd507de5688b0314361b4457a41d580e616042218d2282d72ebc2c48c43169a30dc234866b0a5e162431f88ef0ec6102c41b4125979629e45b1938516ed03a65d7856d04aa1604039842f0b9a03a42fc85e3024a05ac1be81d5151631740dd83cf0a064c8418188c109fa2fd20eac0730bf2162421784690e2a)) (q (ReplayFast.packedGroup 6 0x83a6cfc09b0d8113f621684fc8a77144429d4bab876e0ec41d4417782ee2eaa6ccc2cf0bc532b619c8cac97e715c42bf857717e53646216852307920c4c1d34bdd86c60d746cd4649860a2f721c3c3d10c924d3c35f8387082533ee1e78cfa9b0b10ec9014d599ab201ca6bbc69504e9356629393549aab14c48474d538b0e18fa69ec0e71a79353629887289a9716a48f390fb2431351e27391729a7f3e8c2df8f909a7b0ac412e8b009a7714642a34d3984ba43da69bc5f9085e367a699cdd90b5d2c8e2c58b229a5315041634d278a4e4712691c51b0c6d31f62c8920a98a714bc2988c7c8757314c73241d39f323d5c0818e7081df10a4291837f06220eaa006c0930046015430a86390d7601a4024817f24620fbc87e800d01de074c19847298e52151a68cc5310e592aa60738aa89a2b4cdc69b4d0f9f0e3d040818e5e9a1b12542774cf988ce2dea669c58b1a29330686d8274997b166c2d8448d8b1a18f42e786710d1e308c2464c7f8a5e46d22f9d0f90be531e60b8818c9893040c9154b1f820a2c7a48ac0c3018e2452451c313094121e643c88a3139d2afe02292e7063d2ade55f8ab5956a0c1455b48a39c0e21e417f89be90f349647034847908e228c06280c910f1228e45180c315b531062fc91c486d30edc1d78368870f0e1c38d4aa98186041c554912e97e70bbc19a4b1b8f922c6a4e0c9c109a613644df49c193821374501400f98f2003a0f6c5650ade07b25f6c1191ac5019601c8064956314445584baf8b1a422a5bdc3052491092628c82489647031468a40d58036005c06a491387924272408cc49087631823aece8f1d2617ac73b441786e636cc20b472d8a2e134c23385470e5a122a3accbaf1f251c2e28793f68df3149424f46eb826e0a8c10b81648d9b1a3c28d85ce8c6307a414643e5879e0c141f2462f9b7e05921cbc52700e50cbe2c59084856f149c408427181fa036452e4211872e4e5208ac03718fd03c62ed816c801f2fcc5f64007a466000e7578115000632f474d4003800603ec7578d3b001e03c474f8e971d5e08bc691800707de0842078ceaf075e3ab46a68eab1d5e03c4108c3b31d6503c6757800f076a3adc591823305c601bc6918d291c6e01240019151229e03c467c833081e308cc6918d291c6e012436686150006128c0ef8e9d01e24702007ceaf1d460ec400741ed8a4e0dba007ceab001e07b474f8eaf1a5238dc74d80990092000c1da83b3075e34f475b8eb31d5a05d40379151229e33e46fe41ed849e1784099cb6521f608a2007ceab1d5e003c0998eb51a5238dc66083b504a20ecc1d78eb7049e3acc75681ed0052009c7548e9d06aa125c10e80df09e907b60ff825104e23a7c0f68e9d04223a8428086ea83db475492581ec84e30b8c13883310d7a455c0ee8b651a7109c60018cf883db0b8c0ff8cc123aa0664385866d03820cdc8ab848309ea07b406f82151d4104ce8f18e9f1d5e0ed475b84b3022b0ec4755400f801e128c699800f095212ac75b83bf1d55003e6a38eb7022a003c74f41159a5238dc6a68eab21f63a746938d291c6e0cf401380030d820164756861507721aec7598cf9065d003e11e8d291c6e352c007833d000903c66868e9a813f00ec02f400f9a9a3aaa004c1750d99000e0018d0f1d65000e0018cd31d3d000e08a8e97001209c40018ea6801335347558d471d6e12cc078400380063a8c8db8ea48007045474b817f1a9a3aac1f7804b1a7e027c0098d23001238dc74d8003190a18c407e86c51d621d640324003803201b4750800303f9001e25980068007000c74c8d4d1d56045474b809f050e0a647538271122604cc15b40099a46045474b817f1a9a3aac1f78d3f000e12cc75b800900de0eec7564009822a3a5c69f817f1a9a3aac1f7809f1a323212003c00700120cc2001c0031a8e3ada001cd4d1d56334c74f84b3022a3a5c04f80031a4603c47578ea304e20ecc1d78ea71d4a3acc75682cb0eba3102001cd4d1d56334c74f84b3022a3a5c0bb806b009634fc3178631221a1b1437c8d531d462dec8e98e37001e000c19880e721f9354e08a8e9719a63a7c37c8ea504e246dc75346f99a9a3aac08a8e9702ee34fc0358cd31d3e12cc37c40f19a9a3aac08a8e97013e3abc1d983af1d6603c47564d4d87623aba5bdcd230966476474e8b7b1d5d352e6948d271c6d34a66948eae9a8f0ed47574d45853e07f269fc01903ba3a7c7578d3d847a34ee1da8eb69a733a840cb81ed847207b2699c1e11d3d1d6619b836506b63ad43ac8ea89a533a9463b8eb0842308441274d2781323a6a0d7c1af03f9348e04e8e9a9a3b026c8e04d1982063a6a687c3b31d5d229605b88a49a1b03f408180f51d2d33e61f78cf883af003400780ed222a075a0ecd11103b12c8e0bf817b164533e607d8e96999f0d8c0334cc9a3b6018a65fc113033932f60b8816f16472c8c74b4b7ba27e150c75a4b798966453c8bd832d001e474a08ac0f91d4a04547584b239b7e3a62588cd3b051d284610d873a91bf2dec77e48dd8556264a436c86d16420ac45bc486d855a0aac587486b96460ab41558b10907720ec43588df018e2372435c0c3018a284241dc86d107603244354cb99e9a399a656c2dd1b85072e2c881ca990738cc70084b31b292fd6023832085cf01042c882e681bb) (q (ReplayFast.packedGroup 6 0x1b6c4098e7717411d1e48a87fb0ff205242cd888b01fa135c2d787470e92183c3658d3b175a020c67d8bb49a77113c22485191a7605d42a78233224106c61e881b107330e6417c8465093d09862568e5e84bf008c5c4418184c2097c0c04ff38db6166c2c383cf21c61cdc13080cc980f11a460344cd85f213327f5c50f0c7d39de21783f915be36fc0b344cd8a4613342504b4ba6ee25d24cece7712e9075618281d491173f5c4ce888b12ea428c5a5499d9fae3fac43342a9a09e256c154899c9fd73f5c7f589749fdb145c5024feb89ae166c2d787410d0e0c347eec9e11faf135c7174fa386be13d248ac50f1bbd10e621c813b0bc9223e0308d6302d921064208915111d35166cd8a21056d09ae13583f4854b3514152426b84d60fa274bc4311d2d30ee61c8c3a85ef17e417b4c2b8a2e30aa741c42f1d0510e600d8438944b17545124c3988f230e271ac06b1c6906be14a81ae83a3174c0e882289a97175401a803702d92b2602490fc882b102456441318bea1052053c0a702612cc62878b30974b138c6a546eb867a2e92132c2650dd52ea604d8ba8847b08f493f42018b4608027ccc5170a1e2da2106cbef041a17b27cac081008a4bc273cd02f1cf20cec816489b86060c0444d4eb78a5e2e7a504c2b11a7115662178ca3015e05a226bceb70ab2135c7ca8a0908fe260a7caceb709b6262275bcf9509b616b46d18eb720b93e562ac84d71bbe28262878a0925ae274a7c9c5d904493db610d808888eb11d44a74f0787f217e42314485879e1212740c5f909f935d612b8e7a98a335d45d1457f8ada15fa408c811086e31422acc5591e0d089e11382249cf703249a04dfd84ae31b2626cc4d1cf63a0266bce69067a40322accf6d08ee156426893ef09be19fc0da921112f915662ac84df136d29366fe873b194515669f78f6d09be29342688cd7036a156417c8472949b143c28d8a4c9f1b1a1434890b29edb16b471b4f5981924cea7abc47d098d3d4e08d82d498730c4461c488d8a3222327a8c03f008605b279dc477275d3cd6217836e9e6314941b74c1f8a1e146460f4f2386260f246c88367876e0d9a47bc52511ed3c1e26f925e868f0d1c87d91e6844f4c3c1134eff8192334a77ec4270bc53bbe0918127006e018a5f4cbe913b53b66020816c87cb1b6c1f24ec39e9e040c7344ebf844a386c1134e05802601f47024ea58c7e422c3b18ea49d770f3c06490ca9d6f143c5024eb5815e035a759c52f1a753ac653d91609d5f03e47a84ead810610c40b44b0181ce2c02755c43722c13aa6073843f16593a9e2fc82d69d4b150c2f74d379a6e3632751c8cb12fa259442b8aa913713a862c4908c955306145544e9f9dc2405c1c4900494ff169c53f4e9d84a208925f1d24f02cd2c8e1e78b22938726dc4df8517137225f44e18965079e169c5f14891860a2242477c37311dd3a6e31b90c11d334b7c8974dc58a32371274bcd2700e13a4e16381e5048246422acce130ab245b2747c52701bd3a0e1fd8b6a97df149c0418228959b183c28b8acd0a9107561b981d497bf145c149472d860a1cb2054cbdf01522fba73ec42708b92a86550872a914b229407a420188de080273bc257017e4872738c2831cdb17e416c41958a2644720c7c0c9264502360ca808d031d29fe073825714fd296612b839085530aa452c90689733095c5cc4e678106149c1154e598a4a1aba324c51d0c912b7628e846715b9375e15483aa9ad316a42e24b9b97363d625f3c50f17cd30ae23384d3091514de022853695d33a34574904a925b10fc21b812d125915fe2bf85750af616040d584ca859b13a416684e9157b17042b8849c83ab2af46b481d495db375c49f4acb985625ba55bcab715b20bfc5654ae3a7e22b8c5764e479baa38de71b84db24b938de92d89c49c6b01a40378ebe8c2714bc3094e2f8a1e498a489c527122538b64ae82471365388e93280dd093d386e01f81cc8c2f2c4c30b8054800701645e78025000538462c680c924412b8e21f8ae29c1f411c7ee85012075381e0688164965f40a45978fcc9c07380c0b24e0582ca05b4215814680ab009404c810500a9380e8eb90fe9bfb17842ec84629beb0c149838b7a8e631cc49494ddd8a321d42660ccc10591241e28789069767145c8ac492b8b1224aa43ec0c710f92e662cd921c96e743b45b944e589ca4862584c4770df12b7e13f8122954b18e450c4a8d8a1e25d247cc52f0a1e423a47bca711765229e54688f701922c223a9c0470ea5190632082ab114d23d685780dc914f0ac447c487581262e6241fcaa5107e21d243ed0992201212e42588f5018a030c56f484b914e212c064887c9bb7030c591856121a937667838ad31e752aae2c5858d15552ffe2c5858d12d122362878bfe907f223448680c7107d223606480c311192e1e5c38af3122123060a588c09baf4c4461e41af8aea15b42bd8581035d370e05b80fa9b7b0ac486f4b1f82de2c7a6dcc59f267936ce2878b3287a7145c1e94bdb80da2f6a6d6c09b00b910e600c843880e3120c0384bf38ad22fca6c6c5f91b1907b621681ec822b046408a4b9d81262e725e7c023179d2c4e0a58b1288b317d422c4dab86c22fb25cfc511173d1f3e28887ce99af163466b45078a1e141a21cc013087103a62cf80e88e271634389420f8a3e) (ReplayFast.packedGroup 6 0x149c041843114a511ee7db847a9d2329c400f81c5187511ee292847b0386127a743c43721b2440273cc5cb08523a3a73bc52d211d0e4e33a860f072608242a64e75a18e4402100c4d9040139ce21b8d969cc710ec6cb4e5d97e643c424c4d978892365c8fe45e581561792726c4310a46294a0edc43103b5256e28d850f12b52b662c5858d15b1056e861815a9c9303244f14689a1c61a24874455d9c2615747504e458b3a36662cf89ea9ad710ec2cf8d679b0e45825eec859060a216a452cbdd10991206452848101e935762ec82d89a570c0c5624add8b122b725f3c59f087e1c9a1ccc517073108061008be68cd3168c2988d2a840319a41004d2b88761c9a675c5db05a92f760dd884e95d314bc4ba44bf83e612fa27bc42f09ed24863438699051d0c5604184311b4e097c0b4407f886201fc18a411b89b6046a37ac13701a2059a1a2c3b1077a2b0a12fc0af0e29046e43a8ae90a4e0c1c041843102d2097c2bb85690236330c6cc919084bf0c1c43a8ae9010610c40b48da70a4e16b4241811b198645fc8c88133059e0b2c6cc825f12423754978834509d9046e183887515d216b424184310106149c6d38169015e046c1acc71525e1097e1da83bb056d046e07e8da7010607fc1618149023613d45ee833706b2179c12f86f50a4e10c416891911cce331e0d28cb68deb39ac37a8ee286b30d641af8d9a84bf32d437a8cd8823703f408d90231f2e4004772811902e62e240118e6e823703f408b811b1f4e40cc7788e9102e6097a574c483147f2a1493149218ade4aba418c0d31061242e00e92b0851f2e549d3828e913728dc537489181020c7a183c4db060e1444931430792ea26342cd830724351d562c487549077226c44841d189062ba20d9c05f1a96442c01c801503a200dc2ea803b19d620ec2e681fb1aba359c2e580170ba64bc41c18d6b198e0e240d98d2b029e24840f4890a882b143c51f435d870a10521a3c35d068d36162cf8d84907f052441f4dd982220a0a6bbc517091935a612b825912f110e621584389a9b14749b74d3b9986424a67dc4db12ad335e0698ed8947b146c28c8a3c8e971d2c2314a1f893e0d7424d491580ea0b2c0d0488d943e01d243ac8750b36135c4e985b08b5f16bc43ac20302d7143c0b545af89ae166c2d7888d0b6116be43a84d70b3616bc3a0868715e6220446c4875922a25d203dc07b10e90f561ea8952997b36341af8ac298af17e45df4c4d8a1e4efa61fc427083d30f62878fec9507145c5414c2d96ca3d0a60ec03f1ed92cc6237852d06e62cc21a2c4f5068a133a56ec30515b9306e7c28f3f020639724a3c247128d0e6626e8398982711a43044b7b8a1e49ca46ed0cf22d102a646e80a88e9f16243a74b2b9dee39220aac18302a92ba69848b2a933b0c1496c8b7a912f2ba44ce8e44912739e44498e73067a40aa449c33f067239d2448c8931122225a5b8c327201d2c5e58b82b1055a2dc258bcb0705562c5a604c0fb023d2f9629792ba959b134c5664b758b9647aa58dc5a10bde35dc3b247c996360ac43e48b7491bb2f946048c3e8e0f23743834c0985fe0c0c60e4be586020c0c6004bbf8b963bf25dac5310ebd2e862ce8d4c971739bc7cb81031ea914ee297853a9697445c7534ae99bb204140818efa95a7006c18f4ad19f3a39fc0818f5e94c710ec4de4a57860610f2522d03d1d120cfc82b499d95a63932471c5f71ad1230646084a909564052460cfc3094e3f3a445c09301323b22404c2ef003d1fe66268ae88a033a1c73185011d291d2e1d9845c8e93414482485011fbd1d1e66b901c8e5314bc3944671a01a485c7344649a03e405c2808fd888ff11fc803448b9302039c4eb448789c645ca242c3c1076a116a23fce6b0676403a1f3d01d1cd20cfc80243998b1618f433883030916157470942fd85820b52154c4d308ce37d20c0c5cb085631f20b5c5191679049652b88c1172903060608fd71319030648a897509ae166c12b921d060e24544ba818105fa05ac2cd888b09ae0e644d885af0e821d2c34386990d660aa42cd84d70b5e1d2c359873f0d2241cc3a086ef04ae487405f8c2d036a148c21780fd23e2059c418812b026e33fc65e849f278a22f417c8cc5055a4b7413b812515a2030403782c9046648e21ccc4d70302295465e42fd85fa24540c089750b36135c2d787410d0e1d2c3598699055226c217ec915030225d42cd84d70b5e1d04343807305fa245446c416b8b3605ac26b85af0e821a1c0c0891512ea0e641f3893f15e630f21f3c4d70b3616bc3a086871826238c5798a6287330e640388a048733166c26b85af0e821a1c34c874b0d660aa20b5c91517a624540c0816b1489060648a897504ae06042cd84d7243a0c1e46c80c913c10bf657989e0836312b41154181922a166c26b85af0e821a1c0c08e9912e9060648a83e70e8e0604292859b09ae16bc3a0868716961d2c35986db0d3225d461681b517ca06c417e8b8b23e2312a17ec3cf073242c20c0c7470b36135c2d787410db6052448a888b01fa161c23f880b1836302440483cf21620c1c17e8649090e12147f981810e6d192682e897488ff1d1c2cd84d7122a192462b8f6f08fd1d1e48a89e087cf24542cd84d707ce26746d343e7922a2efc3a38bd11116135c2d68bad176a0f9c8c680bf0e82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x115c7e5839d02ea0ec418d818d1f86120c24a865f1f9a135c36783b5118213820fdc0a70e9a3f02053c1fb00b63f240538f410e1636ac7e3470b85f2052422381931cbe3f1c7c38c790cbe18645ce86bd876245da0fdc0951f0d02b66d58fc880b73f1c1d7805a814f3f2403cc0ad021e03d202dcfc700f2016c1af8fc880b73f147e48fc700f20d247e180a71f8236ac72f80291f9a0cdc02d86150d762e8c1da88c080b7397c0c9805a814f3f1c03c83531f9101e67c380791f922fb405380d9021e3d047e383b11f8645dc4dc83ef07663f2a03ccfc71f9236ac72f809900f23dc40fd86150d6a0ecc1e583af1f960ec47e28fc3070a2a020fdc0a71f823f246d58e5f0052064c0fd805680f3029c7e08fc91b56397c01481490326057476786bd00f2188c30c81fb17391af61c483af1f8907ee053883081bb095c7c6912e814f3f240538fc301ba3f1c1ce839b0802043c7a0870b1cbe0ffc6bf8d81022a3f2c1f789b9067a3f342dd85e2822b0ecc7e340dd87963f1a057ce5f03260e7c76783951f8a30e419e8fcd05c602bc51a8330815f397c0498023070a011435e862100f205240a6928b1ee1029e0228d7f1b021ce405380dd21e211dc05885a92609029e05380d10032011439c82e5063a00340c9807303f60edc1df917510cd029e02280db1f92011439c82e5063a00340a480af1ee2064c1de8115021e3f2c72f8f411f0e02640538bab0ea643c41ff85a91e752eae30d81931f5234741278fbc815f011439c82e5063a148c0578cff1c46011439c82e5063a148c218815d175530ee104807a987330545ce419383263e1a5cdc3b11f8514ce2998fce9227493c7a041938326397c07e88b99f92019c1b08fc6906345dc1d88fc6832701440828f0d0326343a3a6cfc90e170d6c5f645b582263d022d2c2991f75159e2c48d888943341c68285e2862b020c740831512250d662d282ad0a6247d20edc59103b50c4e2fb84e90e990b4629f9028856f16a42e040ef8a4a022c00685912432128407788471092178c1d1822903ca143c385867917fe18f20d4c8cd12d2030c42d40ef801a036433f84650942149490c808b0b22178c76e839b074608a40f28bff1e0606a40778f2e835306a40c2814710cd06a64ff81478a5e3b2a077c8cb09b2235a05dc0fd00f5022e2bb8ac10a4a022c24c831300c602ea045c5cd011603bc0e181fc81df15ec2bb856f0af20e2c64a80bb8ace0e540f8408b8aee2b040068525017608a4045839f192a07c205dc0bb03e2324470b40bb875e03aa006c591010639341688359001a17446d38ead015e020c2c881471f0a0c4407785ed239e0a6c05d41479cce0b44128400d9b4e3ab405782d1010615cc2b88ac1106222e461d86f90b6a3254188801f03e606a40a382b707720edc66180c101f61b4413f898f07563ffc5cd8edb1e9639940068fbe856f10c415b83b30839051e4188ead1b4e02bc2b88ac111721be4188801f03e6051a45ccda71d5a02bc0418f8501de051c6d38ead015e3e1461c85b510620b4445c85fa90630b441acc25123210b461688e91092e366c1d785ec85a33a442188591010614947338da71d5a02bc1ac883119fe127c1898c95144a3cd474782d107fe187a1accda71d5a02bc04184310a4a0d62748cc391d22369c0578eac9d2702fc55c4db986e6184a5d7c58d175e173c120868f1b4e4a44733428f8b1a14646ee85cf0d2e0a3a5c0cda7017e2e5434286870d2e1aac7498b809573162c985428f8d1e0a3a1bec50f0b4210dc1be49098b420ac4755415b818644c40c2815a913704ac70f471993f627a444d86fb20e61c6244dc9fb265627a238cd3c914091c36287837c8bcb0264484438b8b22127c2e985828487499c7a882430bca0732121c89b0391082e156897c83cf13d472341b788761c646dc418b8c4a0e2c0378095157218140c581b703ce090c1054627866e0cd41d8801b01ee3d92305c409088918061da83c108bd097612c825d12bd007600b8063034217347ef8fed0c02005c03185770ade006c00e85670c4e0edc510860b099e07c426a833903de1c342f34fed803a0772300c01700c600740ee85cd0c023f7e16083bb00e918062bb856f0c022fc426782ed0acd3f6628d8efe9d4310bc53745c78b52171a45cc1f311720f146a246b78b523a8213ac5a104ea1adc86f4aaf84ae0ab45574fd785622c02335c1890cd53e9e23b84e30b5243ec9d74f9b8d0e1b6c134856126b53b2e2878eca92af255c4d646b38b3e260a092c6b30d1e1a840924f85838a070c00f4e55809e01bc8a84e5382da05a40578b60959b17dc16b4347868e459a522c4e30cfd01060238041151524ae03981f890f729141d8887a904b394c19c833f1ca9083628885891256209431e82f9036a19e41064249879e0922296c52d1599091621d83cf1b7217f43b187690db61b2c12290e29edb0edc1d890f1074d3d7e2fc8edd8b223b7279fc58d24413cde98889b69dfb31b44db44e1867a1382640c6390d760fbc64092309df7254412389a69ca73e6c19e8e529def333c5b54ad380262b4a56cc58915b13b7e4c380e713cd3b76291907c9caf3c0c72b81011e6d38e676f8e3906763b72778c5db05b13b8e1d884ce9db343c41f34ec989da2edc0f74ea189c6170a4abc24712ad3a6692790929d2b) (ReplayFast.packedGroup 6 0x15d42c786290ae242544b2897d04ae12cc465852d1296146c77e452d8df2148664a861e89e713844be896504ae17dc46588572262430475189bd09e6252c4db8c6d0a2e14644df89b501163b72279c9650b1a348a259c8cb12ca06d44db897d04ae12ca270c9c510ea270c4e2896509c2003479b88ca89c327144a584d70a36498c4e244db8b1a18dc55c90c105f2165c13644b594be04c2259cebb1371126e12b8d2f26e642cc0ba91d8832b11bc0ca447192ea14b431e44598b52138c79d44558b1a3a6a20ac52504510e7606389da872b3e9c90c437b8192276a1bbccbb0127380419d8dee8007024c6e380028663212c183884486532104474430b9f3e3e7419d8e5a861314bc0db42638616098a15bc4e3056d0b8e2168d2685bf10544ba42db914e09b213fc0c9157109868719209047f0bfc4dc42399476126a10bcbf3093d07ee290863683272304597418d92be25140dd89888317043c6384177914a218a0b7d18f17c505365a48e631681052e2c5858d152902f605e91de8283162c532413f818a030c54a412d97ae394a08ac5911e61035e2198458819b0334542851715362d1c5a992a11a6a4b7c48140cda4520334287851715d90336542859b0106491405f84d7243648a2057c32908e212d2056c5311209029e07d8122814710b497040918a1e1cba047c12d230901e615691f480b7091c4b1405780b628fc02b405b80ae33ec26d89890a36377a02bc2531c5a07245dd827f1f5901561278d5c809f3f4c82f84b32095012e7ea84ab209900f6298917c8077213462c885480630a640fe400980123e1a015c4d7140d00267e3811502ea02bc7e2803d1e1a064c0048fc1006200ac7e4803b066e0d841a48e5f1f86026402b86191ca900ee0048fc1015e3f1401e8f0d00763b3c1c48de50c42012c5cd403b80763f240158009022a05d40578fc5007a3c341d88fc301ae3954027913700f245da027c02b007a3c340048fc1006204540ba80af1f8a064c06b8e55229e186402b8b1900b6397a025c02b015e3f1408a817500de013c06b91ac8077012c7e480af1f8a00247e082df022a00f478681931ee2103c589864b0c9e44dc0488dd307120bfc7678b1f1cbe495c7a0803b02ed012e01e8f0d00123f040188115015e3f140c9804b1ee2028c0a5840f00aa033a025cfc900123f0408a8175015e3f1401e8f0d032635fc6c0808f088e02b4767804b0132027472f8fbd006a085a025c193007a3c340578fc5022a05d40048fc1011e111c0568ecf1f92012c7a09257014d02b61c48b8c814f00ac01e8f0d00123f0401880af1f8a04540ba806f0326397c02481fb22a1012e015803d1e1a02bc7e2811502ea01bc0c980a100963212047cfc9005602bc7e280091f820b7c01e8f0d006204540ba806f07960e141d88fc3009e035c8a891ad226e1ae431083091bca45dc7678079a4ae01e40534055a44e2c4a015c02b00aa397c5cd805b822a016c45c405580123f045cd8193011e327c1da85328057023c01e8f0d00123f0401880af1f8a064c0158e5f07623f0c8bb80ac805700ac7a080091f8202bc7e2803d1e1a0ed47e783b11f863f2492b81131d9e47741c48fcd1bca32cc656402b815e3f140048fc1007a3c3408a8a1900aa397c0158ecf095a00f478680a103260cdc1a680cd1f850156855861b007a01547864009822a00f478680091e82012c50c90ab0c3643b402a8e5e80970fbc5cd400980120cdc0a680af1f8a04540ba806f032635fc8768e5f009202640258f7102de3f347e483b1027e3f0c20482e3028243fc0c585e51caa111c21a914f0662128c27985bb1ab20f2a0c5c3b51f9e08fc11c85a51f7d04fe1d88fc321da012c7b8813f015e3f1400490ed1cbe02640248337029a04540ba806f032617948d6844724020ddc1c283ca827f02d401e83b51f9e08cc11f82391f7a3efc7dd8299027e48cc701416f867a2e6a025ce5f007a3c340578fc5022a103c30b4009829a3f240258009197e397a004c0af1f8a04540ba803d1e1a064c02480250132015c30a861b0d761ad40048661031a0ed41d88fcf1f860b8c58c8ba3086a14e41bd404b9f920d4c02589b8829b00f4786814902a22fac7674115822a3f2a06bc0950132098476740cda4620fbc059c6430d8a2e4a057c3af1f8d02b660a805680973d0401dc3b107662b5a015c171007a3c34050804b02a200ac03781931afa286431d913721561884319865f1bca03341c283891f8200ec1ab831d05b6062c30340a794323d0203cc3ef1226016e1f785b51f9100f67e48fc707623f1c0568fc300b600f405384531f0e3f2c03c8fc10166043c1fd8f4107de02bc47a40b3807a2fac767804500b6114c7e58f8708aa064c54f8eb501ae0e547b880b31f8a0534207884280f3016c7c384531f96029c72f80991f86064c19d802900ae185464080791e8102b602d803d07f20362053c1190e4100f67e3803d1f82029c7678f8702ba3dc40b7805b0292111c0c980ad1cbe00a404c818d0cbe07ee30c86bd00ad00f60538ecf1f0e05747b8816f007a052402d8fc703f643b472f41fb888e064c6bf8d810132063432f86610c3207ec7d48d1d1f7a3f2410bc75708ad07ee39d8a11042e3ef45ed8fba814f3f1c7c381fb1cbe024c0538fc100b6052422381931afe36047e4835308a6)) (q (ReplayFast.packedGroup 6 0x93a1bdc5f705b104a6002847f07624062056c8e3015a27f4471875713d5048e1e5839b1d1d02b605680a711c617dc2e2858f0246143428c851b02520dec59d8c570c7630421bdc0ad11c617dc2e281ed14d628bc4188a5910e104a65fe81ed14c1048e69b80ad014e238c091812916aa37f44974129879e0bec77f890482470bec5a440ad815a238c56d40ad91c62b9c05385f7015a25bc6c38d92815b17dc47185c50ae6029c54e80ad024604a429988e30bee425c2688ceb1de210b41538241183e2ba42f9414d8bee17142b888e3212e4cfc22d861f06c6325489f8746825310cc21f845d084e2bc2091c8f1153a213c06c80e721763be4219843b087e36fc4b78c3f15e102b61e780a71a6e25bc21d90e31b261b6415386e5095e42fc42740a78246238c4b987590b1a053409185f70b8a164c47180a7015a276c5fe843b0a32359a056c0c9014e1d643f9858d029a048c05f88e30ea60dec48f851914c9029e3ac87f3015a095c0a68123017e17dc84b84d10b8a164c4718d37025214cc6758ef1014e0a9c120801300c60f1c27484610866307c41c80c9079e24f44a0891f060a16d241ccbe50be51d663f98123017e238c3a9875906f620c6216853286f70dec49d4759817e1fcc3a9814d0246238c41880c9079e1d6429789409063238c09189de904b145c53247f38246238c4238d37029a1fcc3ab88ba8fe7031c4ed8757887606a680c83b32041053609188e3185202fc471812315ce0324063892f0ea622b2091c5f705aa053405f8757029206a416085f70b8a15d409182d91b7e237c91982a28eaf1d5c0a688cc8eaf053405f875310b6122c757414d829a1d5c69b80bf118a031401d8129024614cc6df842d19362f0a3abc757029a03240638d370bee425c268803b0a6610b42138ceb1de223441538241087e14c44e985f28eaf053469b8c2712d505360a6896b018e03240a688cf017e1d5a3acc43b0eb105361e780bf0a6205344b782450876213c3acc5fd01c2048a0a6c0bf0192031c0a687578ea600ea0a6ce6311a502b64af8757029a260406488fd015a398c48040ad829a257c4c080c911fa0f3c063883d11c602b405f812301c214cc21385fd087e23fa0a6c8e31a6e1d640a689da8eb334dc05f87530eae257c06388831cc6221a3abc95f017e238c5a480c9018e241444487538bee17142ba84af05b2048c0538dbf0026381c1278ead1bf249523a7c52f20151d364d888d9030e27fa325c64b130d1d1e24f84ee8e73225c01d47298ce20012178cf0f01fe04147a18e61249e0bc2385cf6502063a22367c31b007621e465c46c58b9e1d3c3478c228d7317849af46b5995e025c71d451f8b5229a228ec3f70bea13a413e90968937143c73b44558b36332a1cacfa70c0d0c560d480c5018e2312125c845066e0c04181883b1236030c562420d8eb200ea038c63f0ec61aac31b8695055a4dc4164824b093500ee03880bf072a218c01d88590a3a162442d8bdd19264d3c42f842b279505de1ca820d10c501c61ca88630076216428e884f10b62f7455c403b872a218c106807110aa213c1ca88630b12163c01d8861085a17d40bb8d2710a60aac5c08839024a48b20bbc03b10c217d42c7884f072a218c2c4884d02ee147c891863710a6430474b8c9304d900ee0388447007631ec42a839510c6162428b930d10a100ee1ca88630a2e01c442a884f072a218c2c486370c7a43040bc831510a600ec22a885080772154427839510c616244268177007641946da8266862b213c1559123175e05da038c39510c601c441c885110b61ad42888866841b2be44344071909e0e5443188670a2208340bb80712246214a106c39510c6219c23486b910c20c5400284dd04191ae61ca886310ce11a41068527072a218c43385110862162426b88691cf21794428885f1212214a327c42f18f90e5642e839510d216644408866872b1ae442c85230c9e10b4536800510ba17d42c8885b0b160f3c1ca84e310ca3db41938531109e1b14426851b1dfe2f9c41c8b7510bd1b163278a6d00ce13ec72c80d919263cac2df8f16872b193c53686c50a460e52362c85d000a148c4328e5d064e1364298853f20a11af62d485b91cba1d1a35cc64f0bea217428c885b0b160924002863f0cf60fdc3b1886523fa10cc21f8e7d10bd1ad66fe884e8c9f218442e830910cd192e4bd8187118d190e46b898b1aea277a185c825061518ee883912e8b6b16242da40af8b4602ba319c11301f10d1e1a384e48c530cdc4e0461b85fe10f230bc0b701ed181e23b8a448bcb173406f45b58a22301a2d2c4d920c50e36289838c8b2f146c67b45398a1e1ca2299cda107f62dac30f836321363bbc00980fa8a5b0fec69b44e1960215843f944b389c611ca105c6ff13b6260412c8fd6800b12cc270800510ae082c74183b31575082e4de89b90416298c2cf92028417001442b84e1054e082c4d084af84f64812002c9b912fa169c073896504ae16344db80c7079e477c30886d90c8a1a4c3738609020e042487b827907ea026415a84af000913ce2e5801d14ed12ce25989a1119625f4105896504ae26dc5798c6d0d0a1a1c83986ab1a524b72259c4e112ca12cc4db84f307f626e442b8a5912f913ce4dc89bd119625944db80c914c6436487144b389c213cc13d8d7b0ae6) (ReplayFast.packedGroup 6 0x7b400284e90b8215cc0de81e9037e0f5c58e89d883d33d0c0868f0e837f12ac2528744837b3da40868f32825f029c0a685f701c60adc0cd827b00760f3c063839123be095c36c81e1131603e4372812f07ea3d0c0f684ab000a13a47b4412f829a029c13d803b0322477c2fb80e317fe0e4412b86dd1ad2031c09781fb128904be2e68e5903023b7c4c2812f1319066e2d185a7131506462fb80e3056e035c053827b007605344b3897f13a2271c12b85a701ce0f3c063861106f6191434986e7020e042413c83f307ea0264219823d1b1a09144e640e3814e09ec07c8191014e035c0cd814d01c609ec1618f391ede06f40ff896704ae273c3cf87a10b4e00ec4e383cf018e184477c86450d261b9c39592e7021243dc13c83f5239602640b9823b1eba19f48a886eb06062de42a441bd939e259c0e4894d03763cf20cdc0a704f603e40c880e30292029c13d803b029a0b0c79c819b054e0b2c7a4809d037a07a479e81f92216286c725821d02c608647a28145037e34e4490869283d30b0c053827b01c60b2c7a481ff029243ec0428f431c960874117822103d107e675c8f49036a1c5c6168222837b038c0e48f3d03360a9c0a681bd1b0a2b2a0dec0e31a42035c2c785291e69066e566824f159a038c79c8149014e09ec01d81ff037a07e479e823712e20974725821d0132087c10a8eb91e8a01dc0cd924284bb00ec3b08ef9018e277211bc19101c6029c13d803b029a08dc885809f0ec23ae47ae91d719460c141c489d904c6276a11bc0e3014e09ec56681bd03fe3ce47ad81730292392c0248099043a087c10a8eb91e8a01a403b823722a50876053827b0076286c0718d2101ae037c97391cb02c63d7475c887907120da47b141f9814e09ec933825c837b008402f8e4b004e008c79e821b1d71064607180a704f600ec0a6895f13120aa407c8d2103f22b340c881bd07a63cf410e80de83f3038c053827b01f207e44c38485131a14bc7b5419181c6029c13d814d12be03e479c8d21055207fc4c4814900760b0c5668f5b02e60f4c06f898d043e3ae40b6809500ee1d8431186251c9618643308bcf032213742cf843b0e190f4e215842f130a26044c3843521b206e2154c1c9031a03e479e425d810a23cc50d40e38bee038c102c42f0e95038e0538ad9029a09ec01d80e71312035c4bf8edf03f2038c1618dc512fe052401d80ff233a081474483b3076a1d72102c09f0ec23c94182898083f30a9c6c2814c83d3313c75c40d78b1e17dc05380d704f60aa462e825d039210c406f814d02de00ec1e9847f08b607e40f480e71e7a3d144a78f39014e09ec01d82051d721d841d0870a83d307244c68979128a06340f48faa88b717dc2c78e9713b90f4e05f8a172216491212ec0a704f610c40a683cf0b1617dc154858f18ba256c06b816f00760f4c230845b08fe031c4af897512e225842d3856704ba304a23fc1c91df23c24073818c88c317dc2c780a704f6035c0a6843102de00ec74b8d5912e226246c68a17086629fa22dc0bf18c90f4e218827b05ef442c72942a98bce352c02f40d7814e09ec2fb80d6829b029c13d85f70552053417b89e901af076c18980d685ef029c13d803b13ae0aa40a689ed12d6031c4c185f70b1e3a5c4ca887d172a27943428e790d2e18c44a8414d85520bdc21680a7029a27a413d80d912d600ec4eb80c71a063a3c0e4895103763c2217bc0a712d609ec01d89d7119e036417b414d814e09ec06c88cf12d600ec4eb814d05ef0f4c4f3414d814e09ec06c88cf055225ac01d89d7018e10b4536814c8553029c4b5827b0076275c4c185f713920aa44f482f713d90f4e063839b830a3c1217bc0c704ae144c17b89b909d217042b884da85ef031c17f93408553029c4e4896b04f600ec4eb80c70bee27b423482a913d616a42e084d11be90aa606382a8829b029c13d80050a46019c2f28e431ad239ec19d8f2d07623caa09fc873027e23ec06388e4825308ac69d822281af175444785e6815b029c13d842f05ee059c667924f1435029e094895f0bee425c06b84e90252029c427896b12e202b41e98129086610ec0a6896e81af035c094896a81af00140568129014e213c731896f029a10cc8fe87650daa43844b440a791c6029c0568129073604a44b5845b015a119c09480a70bee425c26880e70a6225a41e7899d048a25bc2fe80d712cd116e09485f7212e116c274897088b704a405680a711c60e6e002896b06f703f407381ed864e189c7b0918f1e5504a62fb9097025202b405384d1225e1a2c342860f20e64a4c153853103da1532094c5f7212e04a4274837a83db09041694129814e02b409481ed11c643c41cd897d1a6e036490689828737238c09490f103da02b41cd8b7112f90e6e2fb88e321e20be405680a7212e163c4dc888316a2365c68c843716a62d3c24a8b7511fa06145b88b51247e2d020f6c1290bee148484b41298bee425c0f684e9025107b60f6837b9312163428b80ad0a6217dc84b84d10b8a164c3af863f168907b62fb909711c607b409484ee83db17dc84b84e903da111c053839b0e3107b605385f7212e17141bd84e903da0e6c4fd41ed9a6e095c1cd88d513ba31b454281ed1edd0e6e28b82fa86f717dc2e285710aea15cc84b858f212a04a62fb85c50ae204a41bd82890df2))) (q (q (ReplayFast.packedGroup 6 0x8740068ad9043a003412e806b00da20d43f58bdf12e90976037806d19d90876215823f02d2097410e806b00da201c4cc89db0a32350c2c5891884c31fc415587e4848b1f7493a87b8847f08fc041823b1042091421f881a847701bc11d88052356202a11fc23f085609842c7806b00de01b47bf8f730432084c1dd8b751eea3e0c2a18f790b7a3e02130c3af091d0976035806d0fda1f7428c82930f7109160358807105e105c410420b8476082a11fc083046e082c10e823b80de01a468581f90da61bb4935421d841604ec10e423780de01b43fb882f0a1219e43b38ba70fb10876035806f00d201b468586d30d2e07e43f58d430ff5082e035806f00da1fb4405850923561c9440286a10276350c3f041fd8bea0ebc8dd41ed83da34b405585cd03fa444a0dcc7ab0b4221da0adc69d02b305e42cb4007800e1ea405383f707f60564217888f00da07b42e68d2d228610420acc0070f52056c3cc822102b2029c1fb83fb0bf206e4107821d041506e603580690efe1dbc0dc87b08443446c696421d8b1e0e3c5df821d0eda4bdc3bc421d80d601a40638d1704c21e44371865919dd083e2168e8e841701ac034878b0ee6200c0dcc8dd19dd056e00387a9014e0fec03580690f7e06e43ba4159814e0fec035806902b21efc3ba815b03731e3493887d282b7029c1fb83fb03fe06e20acc799014e0fec1fb815903fe056c0dc876c82b7029c1fd83f702b207fc034806d018e083c0ad86e30d1e0c343c181b9885e223c0dc81ed871e1aba0adc0a7018e345c1fb858f0bf20984871815a837301b4881841082b7206440e878f1006148c5ba415982b2194c86086dd02b60324942415b909e45a43e0415980d601a4677815902a70314427400782a6056c3d4800703da06e43ba81b900de203413187d283f7100405341b98372213c03787c104c61ed20dcc06f00d6331437b86a10de619d437886dd1a2e17dc2c780690372032493a87710eda3564685877283db206400387790f86203c8ef86e30d1e0c343eb4007871e07b43e180a7101e0ff43fe881904f617dc2c7806900da111430d843b265e201434f876924ea462c3f382a726aa0b4c7a987910192001c78841ed814e0e3c1fe827b0bee163c035806f00d207b437b86590d42082c93a821d044220349598cef03f64d543c7422180d62bdc257420b83da1bc436a86dd0f821eec3df83d7086a4d5c870820b0f8908760f686f10daa1b743f187e50fbe0f4421a935721c21fa4105c6b70f4907b6035806f198a419c406415b82a601ac03788331042206c1eb815b12de0e3c20c85e50dee2664350927482b71f6440d85a10bc2029c035806f07ae10fc20d8a4b0de21dec36e86d507fa0fc43ff89db064e42c495387a505f24894416415380d601a43d4858f0bee029c0f6815302b625bc3bd83fd10361ffc4ed838f0bca2dd42148793100e33bc867881282b7054c0f680a70bee163c0ad838f0bca2dd4214820b0eda1e2c1fe878f0c361e22105c42b0f19056e2fb838f0bca10a40ad858d04161dd4400827b101a35ac28988168417029c0358069019233bc32986dd07d6438c0fd83fd0eed07ee11f880282b7029c3df87bd109e0ff43e0861b0f75054e2fb858f03f60e3c5ba820b02a61e043c792370f05054e0358069030a03140a986530dba438c3e0815b0fa9082e035806912de1f64938879283f7276c2fb858f00d21efc3e9838f02b62dd43c641ed8bee163c0f681fb0fc61edc03580691ade0e3c5ba878483f7146c28c87ad1cf21f820f6c5f70b1e07ec1c78b750f3201ac034806d24ea1a7434f86750cae33bc66f82930a3607b20fdc06f00da1e6493a869d0cf2142440b41f980de01a40368d0b1a6214220f6c78b1cf21dfa0f4c4451022409a0dfcb2b1cad06f68dc822a8323007c7d2870e829b435412c899e825f12fc039412d96f62a44006939e81c733cc67a85e281af068c70d40ad860a48f2053c0ad014e09ec01d814d01ae038c46388c511a648dc46640e381ae0534053827b007602b418a80d901c604b41cd8986825b2aa452c89da81c700ec1cd896e81af029c13d803b015a0c5406c814d01c6257c07380d681c7029c13d814d015a038c06c803b062a340c096842d1d1e04bc46391690dc61a3c1368f5f031904be52c803a825b0534053827b015a038c01d91df0dc61a3c18a912f02d64c82071c03b062a036424580d781f23be2056c5f701c60adc06b80a704f600ec0a68191015a257c4b9896901ce078409684e9025e3da47a184ab09523d841df8f6a825f029c13d80f8825b001417f8627064e40dc7b090af01ed02b6053827b029a04bc0de8993015a260401d8b950d0a1a4450440ad814e09ec2fb80e3056e078406b803b017e07e40568181085603e40968a16815b04bc05381bd1326260412b85f701c60adc4ef814d04f600ec2458bff033627641eb81bf01f23da4056820a837b17dc07182b7014e09ec01d81e1037a02fc0f681e903f30bc47c441ed814e06f405f91f1025e27644c08257029a09ec01d848b01c607b41538ea883db029c13d81ed1b7e185c14f41ed9ed2285c274806683d306f405f80a7025e260412b85f701c60adc4ef814d04f600ec2458bff033606fc1eb91f113b106f605385f701c60adc0f0812f1302095c4ef814d04f600ec2458bff0336) (ReplayFast.packedGroup 6 0xb4670888fc83732834287806c809f06e43fc404b8096013a15ec4d7147d0aee546921118990aa6827862d160d0a4e0d0911909e506fe0df803a8097012c25484a71fa104c627185a902610a4686a856119a509c62978c3484d7125c79d4263885a022c08a426180ca2a1c24f407191b24c444f04007800e01c212fc00721cd09760038ac8848b001c594423f800e48e211dc007154508de00386048023001c0084221800e1c0210ed005092e3ec2107c4ed027a13ba105c52f0ebd07e6292808b111907b614c8e0283d32ad41808d2a839f1adc2ec8b66837316fc338419f9eb22bca0c9ca590dfe2c320bcc937262230d20adc51913950566633867b18bd055e6018b35113a29645fc413d87fa029a091c6110d1a191437386a504d503c60638f9a813f0bb417a84ce8103073c479407f80ce01bc01d809f0102017c01b8da300fe322c78d80c701e2369c18a407f9e3200ec063807f01e321d44f1407f8a4e01fc18a409fa046322c80e4081810a027c8f4406f8bee45c48b9857100de0b5415380810246294437480850cfe00ec38c84d301e1048e144867f138102068b9806f22e2048c5288da10ae215bc0538005138214940404123a2e215bc05380f902460fdc107803b0d9e396413841238bee03e416a82a700de45cc09180f10075048e0f08009095200ec29f81d281e3262c4f589fd01ce2c0421d85610961020624c81230d7901be03780f91eaa07fc1618f9702e20204885805f1dca008401b8f1f01fe48d2040c06f01f22e2c01d406f814e0b0c037810f1b7e044c7cb8f1f1ef61cf4737406f94a236848b88573014e45cc2fb81ff05863d547cb82d502e2020408f82c100de07a41688e79163a2fc41e588f507cd020607e84ad02323b946f992351e3d01be8b981e114a214fc168819317e20ec476c406d931e25dc46d8dfd13c501ae724897680d3020c6514031874a424c12f816c800f001c018859b0b321f52018c0070b661d043d3850f1aa6001e01880070f3900c6018879700d201b403581590ca901ae0cf806b00d21e8c6778798806303c4018813d0102276c410806b00de01a466286f70cb233bc4b74031810201ac037806d02ae1c8c35f815b006205e4040806f00da4a34411403181021ea42fa81570e461a8c01882210372337c76e8804837302040ab87230d7e056c337806b00de10642aa850f0ea1055e040806f00da055c284815b80d601bc413841b103d055e037806d0dda055c28485671069055e37687a90bea00c4110926d1dba202c0ad8816827b00c4037806d027a1bcc33c85090f2904f604080310f2201ac037841b0f1d03c60408031000e04f43c3879101e21e0a09ec08100d601bc09e81570ca21bb468d87c3101e03249a687d6827b0204003806b00de01a43dc87f51a361bdc32c813c833f00c43be41478b1248b209eccef0fdd0206040813d00de01b428487250d42051c0038244828f01bc03685090cf21d9c39286a100d6350c5d387ca827b001c040803100d601a403687950fd61fec6a1869f0cae49bc4ba40818f5200c41108081027a051c0cf882f084e0e3c970419f80de01b428487230cf21a8c3b38ba719be1f420a3c19f0a1e07e40a3878a833f1e5440581570d86337a0a3c06f00da055c32a86590cf2067a09ec081000e1fec0fc87ec8103001c037806d01021fec28785090cf20c8c3dc40818f5210a401882210a4e4b84040857d07ba04f4417881f0876167c0dc413d80de01b4284866f0a1e184c9468751054e162c09e8ac1102902060a3808108661ea421480310442149c9708031037301bc03681ed18fe1422040c7a9085200c4110852725c210740dc8147010207b63ca882f030e055c32c87050899051e03685510aae16840a387da837310a401882210f52149c970806f037217a43098795105e061c3588156837310a420e87a90062088429392e1010220bc21d881e81030dfc214806f00da143c284929d0a5e1c7433782a70e5604f4293808100d206e41d6831915b21d420dcc3b50a960b1476641798a1e49f20adc58b1bb900c63d4800703da00c2078c2ad00d601bc68d9183151101160638aae806301140188072808b01ac022843301e21f743e69185233e36f2078c031008a10cc078820b0f3503c6035806d02f10116036815b01e201143ee82bb0f960ab47ed4045806203c403681b900d608742cf8877008908763f8803101e206e4105c2ab046d06e6035806d0f5e05e60dc87ac81e300c407887b308761ec2078c0f1133210ec3f240f181e201ac03682910d3a19e40bc86a10416087211bc06b00da0a4434e817900d2165a10ec06900da165c3fd420b80de01b428a819f8a16154c2e740f18062098421d80f082b700c449540f180d601a403687f713321ecc0ad8d42808b1ee428d829280630874018823f008a38d4037806900da067c7694045806208741dd82bd01e200c415d8069047e01b476b80451daa17ac76840f1833e011411f806b00d23b1476385eb1d79011610e84448063082c75682bf097e04dc11f820b0b1e35640188d9b1a8a01140784031875e0e5c037806900da44f47698e3503e600c41da8ee71dda0ecc2f58eea8417082c0378069047e01b476981f31c6a00c4773821d04761fdc15687d8841708fc0358069075e3b0410e820b046d087611f842b262a)) (q (ReplayFast.packedGroup 6 0xdac019807f808e072a019c00f185e16442c785dd1ada009c3608e0905ce3354115820919f62eea015ccb1005301fc0498d71005200cc6f684890b22163c015403381260ebc70680cd012632d40078dbb00fe35c401383431bf600a46cf84a3006503360668028812700a42c8858f012638da070cb650449024e1da834900521344040c5910ad215942c784c5176d00ce040802981260cdc0c5835f197601fc1a98029001e370458586150d7600cc1d9834906be38041a98def05ba0cdc715832d06560fbc69283b5094615b40708dbf03c649520c5c09300fe16442c78e271ae20d2c14084ec8127001403f85910b1e076427a8d7303160ec4049418b801e37042c8831b073e062c1c28c3b19b907662c8858f09ea32ea019c1d9006632ec1af8c208067076401984a3001e08f4118833706920d4c1af8e011bde370416e809b048a3222118c23d184237540078dc11bc608c42c885d70b1e0b5c6ab8057050a0b140ff80fd175108f60ec807f0b22163c7d18d7283b301fc6b8803303b208f4140c3370946003c7138cb51b7637ec1aa8027013637b402c82dd048b185435d832c847b16442c784f51c4d076671385910b1e0d2c27a40f38a5e310a019c0330b22163c29f84ed1bc6105c7194033806632ec03f8de301e600a46ab83bd02e6003c6e082310136024c12240338b22163c27640298052329c0198c9681e716442c780f306aa13aa079c07f1ae6378c65d8027001e37041188d5702e632ec0078dc10136062c12e407f83b201fa070cc8f190501fe00785910bba0f9c1bb80f3017e01fc07084d1064215a42b2823d09960d2409040f381c216442c78bb701c20c8400780f3069236ec19080e101e60d2465a807f06420cdc07080f306920a0468084a301fa16446d6861522560d3c6638da8869f08d46c74281801e16442618bd91a12150c67840f389a20f4a03fc0e109a215a42b2807f01e608f604080e0820312ac50540818b220e5a03fc0e1064201fc00785910b1e0d2465a8dbb1bda026c652861d0d0604046808bd90102363c0ff822f05020932080c5910b1e0cc411e8d1f020200ea11ec5df02dd038619080e106960d2471340e186420cdc1a780e1047a003c2c885dd07cf068c5b28ebf039108f60078dc1013638046ca823d076a38ca1e9c5690aca03ce87d84ca81c30c8403f85910b1e0d7c27680f305060f4c070812087a716442b4856507a503ce2c7859109da15a42b280f307a72f641da84ce81e71644933832106be0f4c0798d1e87a70c841af812106ef164493380fa869f0c8465d835f19690c860028c2107620dda0ecc047001e16442ee81c9121632a4190839f037901fe0da85910b1e01fc6ea84f506be373a0dcc22f03b22c2a03fc00f1b6215142c7859100fe368a05dca0713c60c144ea407f8b1e135c9b9898e801f06e403f85910b1e13d403f800f0176332465d400f8ad21594007834f275d003e007807f0b22163c27883a5876a3872007c0bb00fe16442c783a509e2003c65d8e1d1c4e31dc6ea43a5869e02ec03f85910ad215942c784c7199238dc65d40bb81760ec41d2439b89ea387205dc07f18420e6c03f80050b22163c049831b070a0f4c70e839f1c4e337405d840487a7164403f831b070a0e6c002858f067a37ec6fb8405073e03f403d8cd0812701441e98092805300a40138d6486ef0ddc1e9c3d31bd232aa1e9c339067a329a1d2c34f037238721cdc1ff049d0d3e03f8c20837301fc066c5910b1e38da03fc59100fe033461e825109a209040dc85950b22046c699852f140906e62c8858f0bba278c4bb8a0713de28340dc83cf141e1f3c4ae89d5010604ca066c0cd04a20e6c03f8591041d033603f84d1048216442b48565069e133c29583a510ea03349d943a5869e0f4c20c434f874a01fc1a78e1487a715a42b284cf0a5601fc26882410a2e2a842a4439b8bbe0e6c17b858f05060f4c01d439b81b2177c2eb858f0bba0e6c14180e2873716442c7833086670a0c52e407f80fe106c1cd858f050501fe2c7839b10d216441998bbb04a20a0c03f83d39a920f9c65043338b1e0e6c43485df0b220ccc8cc9267010a23cc53780f507a6212c1f843338736177c2c885d70b1e35cc6b88bb708060ccc30093448317177c2eb85dd1976355c7138105020612840c58d2487370944222843507ea177c2c7856b073607849a283b507760f04783841d142a38aa1cdc43507ea15a42b284cb07351116128843507ea177c2c8858f0ad62edc9a283b507760f04783841d142a386221ac43501823a0443a44358b222be44fd859115f22c0c4f4441b89ae375220cc58f0b22281a1fac3f509ae389c1a48e1c87eb16442c7833307e9105e2f58e2a88232eec6b643f5976e0e6a1f8cc8d020633921f3c5df0bae1774082810301c6463c68943d38b22163c1988ce0874b15a42b283b51dc50e6e2c7853f18a638ca1cbc58f176d0e3e5dd8ce887130314344437f8b3e0ac48684323885e0c8a1bdc5630a824d9a1b4cfeb12e902962c485cf0d1e18fc3b186930b3a119c55992dd225e0ab413b8d2f0e6a4dc4052853d01fe0fb411f43238b9a4b82092c503024a1daa186c58d1466001a180c2630bf206043278ea7183a07e204bc0970412093217acb87114d0bc628d850f14710bb6569831b0e2a3692169c6650021) (ReplayFast.packedGroup 6 0x2e3c02e8c0e80b3003c04280fd0092001402b851d01024b345ae40578a2e030c17d898480a7003c49c8bcb15ea4b345b14049801e01244688183135101264f2896d014a0124029805901fa003c4d488d100ae276414391df072203c4371825b0c8a1aac32c810702aa039409a864d046e0abc16440a581fa03644b680591c7a0cdc03340978e622bc2049c0a5000d02164f8898511a2003c0428aad134a03249928bb8810b23444c2896d030e02143438af30b1a3fac61a40858d564602040c00f134a0196064829080bb000c17140598186031c4914057807627944b6819313b1003e007803393f200ae4b684d70b2a16c42878178801f029c01583fb001e0014019805900ae276402e8a59073222d202ec39916b90166053800f000a00ac1fd8033169e30944548a2b0a1e312a02bc003014e003c002802b07f600cc2c6805712462d0c44f825722621a14347869109f20dfc5fc8b85085a148c6204057800600ac007800504920f3c05383fb006617dc0ab8263085a148c8e2819310863f64437403391da213c56a8ae107322c8c1248aef0a362b1c1318a128057003c002802b04f600cc02b8ad515c2295c577848715e208044ba40578066015c02c8c47061231a202cc02b0066015c02c827b090e27949978e630d1a24d45798b5e80b309ec6188c25090e398c61940578b1a00cc02b88251849015e007803787320012019c96f12622d6c4ed819f188900ae0fd800f814e0fdc09e88d1001e00ea00bc01700bd00a61d7939506cd003e4f289f107122762001c5910b1e003c27a800f0052000c2c783651bb2373a007c02b001e00dc02b80331c51015e00183611c3a00ac0018351010100de01480030b1e00dc0898404806f16442c78058805316442c78029006e015c02cce371c4d015e61080378052000c0498029005638a400780339b76150c7134029805200ac2c8858f006600dc9a283b300ad00de0018365184100ce1de8029800600cc0148c8b006e00cc68f8e250762389c0158e291bf64d1404b4029805200ac0078033000603f408e805d1c5236ec68f8e251aa2028411983b1047e0fbc6fd4029805600dc01980030b22163c0148361069a02147134029805200de001803306c644fc001800f0bbe16442ee8067095a018c115803700ca047402e8d7119b201646a840658bba003c11585df0b22175c6b080e3199a352402cc16d182d00ce00185910b1e016470a803300ca00ac00185910b1e0d447008085a68a2eda02cc02b064a01649a280851c52347c7128e27012f0fbc25389ea810b000c2c78085080604746e540858bae177c22f40658bbe175c2c7845f07fd016600185910b1e3854019c36509e900ae001802b00b200cc042811d01260e9426880330b2243ec2b485650b1e2edc1df84ca80670164019802b0006003c2c8858f0bba019408e8361221608ac208406580ca01640018e2701270d8c70a40658066003c2c8858f0bba13440498d7100ca03845dd409380b2000c1a68e1480cb363c71385690aca163c6fd84cb02010176001811d01250166001800f0bba01740d8805880bb0a240014059800600ac02c811d1ae200cc2c8858f17750166019802b0006003c2ef85910b1e17740328061111e08ac425805d071d00ce01984330a562252019c02b0006177c0198059012e047417b40978006177c17b80030127045c68040598066000c2ef80bf02da12b401985df017e05b4015800300b201fe08e910a80b300cc2ef80bf02ce385419b8003069a0d5c6df8d1f1bf635447128ded07de02cc50c40338056000c02c805d00660d84680802b00ba14ac001800f0b22175c2c7833102222b7c94384ba806700ac01980030b1e385408e840280bb000c08b80d880b300cc01583b51c2a000c2c7811d080d00ce01580030bbe175c22f8c7708b900ae001802b1b9e0d846e5402b8b22163c0f340298b1e16447234003806600a400785910b1e01fc2518003005632746ce8d79185e08d4895861500b20cdc92d84f51b81016600785911912016402e8d5f0042009407e926701b633c2015c58f000601fc25180330052003c2c885dd0126072493381ff1d7e00540cb802b185e362c1178bfb22f644ac3408615049a0b0c04b833724b60e6a04bc05900ba009407e80db1931000e2ee80972362177c01481a51952011c1d68043004216440e481ff00fe00cc0078f6f019a1ad465885dd0bbe0eb425185910b0a362c66a8deb19fa08bc43c833700b206e4001861d02a21a0c986824c819b003c6db40978052003c6db8093805232c401980291b1601fc2c78093004e128c2c88c0522561854585925b012d024e0148d6c80ff00a42c8858f00fd00ce01485910b1e00cc03fc4ed00af2edc70e4033805232c401981cb012e01fc049802900ae033204bc0290b22163c19b839a80af062c2c7859100ae0b0c0e484a31c4237dc6b68233004e2c2c30a861d0d761a0c5d180971c120b9c66a40cd8396128c01480cd1bed072e01980290982387203fc029196200a46fb8033005201fc0c5c4bd1c3901fe04984a3005216442b485650b1e131427a833700fe03360078c2f0b1e37ac64f80fd0506372a03fc00f0bba01fc11582e71ada38240138c511615024e00780928067003c0198093805236da019c4d1094600a401585431c42130c6fb833d000a)))) (q (q (q (ReplayFast.packedGroup 6 0xc1418021885e39b40d0821f0179000e034887900ee01a42fc842f0ab2023405380f519460d1444780050636013c22980db0042005400181ff02920b0c04a85bf03ba02a40948ea681530c2c16183b50596224c26481730c523ba45688b88812b3e3c71c90091972180a046c06900ee10bc43a831b0ab2223c01d8e3709ea02a407a8ad080ef14b40ad818100d201dc02b80a880ef06040ad8069063617e429680fd085e111c0ff8149058638dc27a8f9d1be2023405e865f0cba186431081971dd2025403b802d00463ecc1448e7e832f37c42568099043e39fc7d98d1d1fe106062fc8179885e14940c08101124a0b04180415b885e0f1c78340bb90ea02ea062c0c50c8e45a20acd1f1001d0356293842d0179013e02783370bea056422f842d0bc246ec1fd80d5066a0efc912815b0b7e036478c884904961d3a0adc5f502b2117c2f09225085a46ec1fd80d902b62124422824b09ba14bc82340d587f6006c07b85f502b246ec06a81970b7e05e20cbc0d90306056a0c9c9f70165062e08b8d6283070c54649417994ba00ea0adcf2f18d639020acc3bd009d055e2f0822a8007000c121415580063a5209ac0030901048e0018b748237000c25c411180062022084c0031e69041e0018d588203000c62040e580063172071c003190d03860018a528163000c05840cd80064712061c00308ad02f6001836e8167000c0d540a580060bba04cc003146d023e00185e2810b000c2c14081907e243406388e680e3015c43a80710862003426b85ad010213342c38073231a1d0404286db07d602fc34c9263151a0aec1788167124204ac1588ce30a1e081c5184085917a18fa040c003018221d42918f3518ae15e42b785770af60e2c512821101d501c626b8e2f00e225d203cc429001d004691d801080af015c0604031800600c479a4057857a015c08d871880af015c43a8069800610bc2fc852700ba01a462e80831d5a3e5405581cd1515015e00184d70bf2015c08d807910ea149c02e8c57001e02048c68b990e821a1c34c808f05e902067cc820280f3135c08d8903127e095c8c687410e7e41cc43a80030d3216542fc85870a4e017462b8911001e41e46de82b1051a13fc2064057823625c2015c03b115e0eaa007c0571352003c04080fd00f207ec0154081801e00ac0428099095e276c0408c248133227c042c03b13ca00ac13d808500f2001417f800f070a17dc40986df0db619cc37e85a50796026418d90af0d6e03ec63090f11e9e11241f7900c8133003c042838500f2025e1e59004801f00ac007852d0076276403c8085000a0bfc4b681ad04ae2612042c0851396000c015800f0a5a01e42fb8005012e3a5c9bc8aef16ba30c462388b51762095c97d80c701ce048c8974097812e02941608098814b14b4217852701060bb49784099849e3a9a04bc5f703b600341278b4a810b021401580a700f210042fb827b05f90216001800f005617dc6ac8c0d014e01e42008c03095e02061538d8480f300ac007807901020c4c053813d07ee021404b8b4f184a300c28c8a2b15c1025e0428097036e02144ed8b5b181a1464515896e812f025c2978c62812f10ec8f2843b012e14c45af90d31865025e295859f00564b241928aeb04e1021645988a9061222da03cc02b00f20fdc053808080f3000c03c802b001e02042fb813d010a2b844b78ae3109e2b5454b8a991a7a039c1e78aa707e63a5c37383e5158d02160158081027a02145ad8b4f110a2d0c21d8093a1b2477a042c02b010204f403c89e50b42095c2c480850eb611043e380e723be031c1e786110db219143498609020e042487b827908da119c04c82b5044102162d0808513b622cc07380bc810b276491b803a8103015c4d4407980ae00ac5e28c47014e04f41fb88b518be30c4577923716b9015e4b6898500ae016628b858d0125015e4c289f3055a1634015800f061a3164286837b0a3206d45b38057001a272a02bc2c314ea0f541ac404989b20012019c257055a1832015c02b018227e2015c9f9023600ac28d89f90b0e18dc22a8984805727cc4a989f9001e003443a400f930a015c4b6830d0066003c28b851b14e5003e0428049006600ac1fd85f5001e0adc1ea851b1452290c1ac8a74805700ac28d8a78806700ac04280330bea27e2019c085006601740ad4033801e26a401980590a2e27ca02cc08500920fec15b896d13ea265c09288d08093012401d405386060012024c05310ea01640248053010a001403c89331b224b5c1b8893519b624da03cc96d00ae014c85192cd16850166183805280af003c4d4405380920014042800f00a60fdc02b805900f22ab404b8bc509d23c8c51e8080812f01640078079155a030c02b8a430092001404280530cf62f1c0dd8d1480f3025c02c805700f1025e02c81830092001404280530cf64b34156809680f32d3c514851b16462d0a02cc05700a623840248005010a19ec49a859d001e245c298824700f223fa02bc049000a0214029867b01fa003c28e80571266245c49a85170b1216742988059121e0aac3af405980a6015c007808501fa0124002867b126a147449984d30bea017448e8add1245015e00780850092001433d8057155a2bc40c18731055a2a6202bc00f010a03f402480050a3a17d4223805702b201645e281250a32) (ReplayFast.packedGroup 6 0x4a2013c0030c16000c00680f5004e0a540068003013e14948b385aa813f15c407a809f16ee1344135828300d2092204fc29501e9009e00681e708f6003400181e70796065410081c3058603d429281490b9a087c07e86f5013e335c51082252432018c268828306e63ed48298fa11d0a05d4013817c813f0f2c23b80f516ee1344141824900d2077404f422581c6471c24b857e83cf06541008003001a03d429282ae8387070c0cac4a303ce000c091858d01ea003406d813901770dcc0ca80bb18b5070e2ed8201044a000c00680f50a4a070c157d167052b0be4135c26b032e0c240cf426b83b20dcc1c686d30dda072c20941c3838611dc00180f5001a0f2c0ee826b16ee1344124828300d2027a124c9db06fa05e204fc37306ba40e41dd809e844b080400180f5001a149406d85cd1612139490c82f909a20a0c1248241044a08ac16b807d052a038a141c19706fa06aa124c4d1071a1a8c399854e843f0a0c203901883fb0abc80b41f5846604ec0df80bd001e15f4179852503223e1429b849e837f04ec1198248835b04ec7564177879e0fa2084c1ad0436067a075c06907d5021605b8084810338fc1408f1680d714640348e12802b0054040808900d6064a044c3fb014d020600a818280ff020401d4015817e17e42178ca30006059c075845f002a42dc00983c50111005605f80eb000617e42178ca308be36340848055074201fc0448015002605dc010852d0b7e03ec1d881dd0e720ed426480490076277c063897282ef10bc07580bf194636340b381bf07f205dc08080c7024506fe2fc842f08be000c08483a1011200545e08d8d00aa01fc39d83af049e0ec475383b5054e07d429480f5043e127426886770a7103ae05f842f02ce34dc65181bf01d60fe4927910b066605da075c453025603ac0848003057614341e082bd03fa148c7058101027201a4821421f856a087a0fece3709ea07f215ec433047a0cbc02b40eb877203aa0dfc021085e34dc2298e83111e059c92781be8577072401f8523011107f60fe8fb8843f14a407a84930e9214041408e0e80ab0b64047821f00a90ad60248e3708ee0802158cf4f01fe3e42157d01b081e3de2155c5890d890a4e21d82ad09c10a364c584d313110a16024898a800b0d0400242818676001213cc33d000909c619c800484b70cfc0024259864e0012126c40907c1092e2048382801f107c00742498842003a122c423001d090e212800e847f0e04007423d8886003a09dc13b001d08de1ee800e846b0f7c00742338856003a118c427001d08b62e5800e8083005402041f98b9607e2110c5170ab9086e2c58be68433145c116419588de16740ca837307a21c7c45092c7232508469e480f4841f137400242099c8a1d7a103c9810282261a0adc2ad130503ce12c825702b501c61b6807080af015c079420380ae281a036c05700d901ae02b806a829b015c0a6420180ae282a0fec0571775074602b81d083ef015c71641e780ae314a0f1c0570da1076602b83e28397015c62a41b980ae2dea0d8c05716b106b602b8c008357015c59f419f80ae302a0cbc0571831064e02b88da8303015c593417980ae2d320b9c0571401057602b8a4682b7015c58a414380ae267a09cc05713a904de02b89ee825b015c4ae412380ae25da08ec0571365045e02b898e8203015c4f140f580ae283206dc0570259030602b852f16dd02f609c800e817710dc4ed40aba09e18b416d40a9a09e18b450e4095885a0402038c87b0009015e7ee8d110e86161c02b89d30c6d015e688874100ae4c44546936080af015c038800d012901c603882030a362c0c4a84071818202ac054807112de25544c389991ad20ac422a869b149227fa038c5ad0bf20bf414180bb1ad201c427e88748177135c16f4071800a01c426f81b5259d02a606080a900ae098c43a40a9815202f2055c0ab017602a60a480a8817702ac06080bb017b25bc4c388d321ca276a05dc5cd01aa16ba055c0c10156015c2e68f5f10e902ae2c38955130e166c89d40a98182025400184d71c5e27fa04ac4d71c5e2362046c527075222441d340778246003a027c0a7000a17842e9852d0062223c1e2804e80d30bfc0024029811a01dc05480290006442c04a85ff0b960de40349187220a0acc1ba80ff0eb501a62e58069001d00a62e5800f005202ac04a806980d2002a055c5d50052059c08b81191ba100a603b80a9010615dc2e98003017612b450f80ab0b9615dc2b785d10b9a077416082d500ea04741db83bb0052133c10740bba20a461c2e58095023e17fc13d8875142902a62ea85d30b9a2a2c055816880ef175403b808d8ba2173416082d680ef086c0a1816880d30ebc0f840038bf205e403b8003221615645b08ca28007000c034802100ee39c2034c003004201a42b785771d92023404a8ac3197a0d241da84c4812b0ee448a408d92523632034c003085e02f410f802100d201dc74c808d1946156438a803b017632e2046c07700060a0c010c3f7014d000e0348077085e223c001808d0042087c14980de804301dc21780690636223c010887909a90086753808d014e10bc03b888f000a01a418d804f08a6000c010816f0b7216fc03e80df076208640fe82c1076a10e40fb82a302ba04dc04a819303b9025639c8f570c5102362178077111e)) (q (ReplayFast.packedGroup 6 0xd941af80e08063009c4ba896b00620084184896e8063027c013804f011209ec018831b00fe025a04fc027009e028c4b4896b04f6121c020897280ff00c40f48ab6809f009c018804f0636029c03f85bf0016100400a884f12ce25ac4b4895f01d6027c36e8231022a048a027c027009e03640538401002a213c4b580a312be039c07c8ef480ff009c02780d9014e100400a807f1e2a028e0188a5a80ff009c02780d9014e100400a80310636121c4b990f112d6096478b404f804e029c2008003009e093c736404f804e029c2df8031009e01fc03a8fa708e61164045cfb703b901fe01380a7080210bc0b785bf0016223c4278031112e4b9c54980a2809f009c0538401085e05bc2df800b111e213c018831b00fd00c601380a70bee022c21881030286213c200888f009e16fc005816f03b600c403fc07f014703fc568404f804e10c4080804f0145050e013808b0bee09ec062c2d9018a093a081c027004225bc4b5808b06262b644ba8feb0ec64f22062c0270bee00a4072408b818a009c045810312e2148c7d38b66822f045c0134137872a009a045c027026e050c04582631d1e25bc03c81451ce627aa0a2c30912e9050e013813702062b9457e8e6312de045e044842d022d04de4b4858b12e625ac4a1851b079e19a4669801512dd048e2c58d231285040e08180c592d2009c09e884f004225bc4b588c512be06140624103841e040c0298968822f009c06c8e8f00ce048a081c22112d101862e985d503423734030819d16d903fe01389690bee014c034897103b6259a070c0271a7e3b0c2df8e8d02063d9a046c027014e477452e407f841e25c203ac04912e5005e1ce896e8017009c05385cd0ade08b48b8827b022e0fdc305800b01b2005c2ff828b056624b403f4017804e002c88d856f22e209ec2ea85d301b2029c08b857706c20d6c8858499075a339c00b9119224a49340d94017845a01d400b824a8017009c2b7917104f6175417b80270baa045c2b7917104f605bc11680a707ee182c2fb85ff06ea02341bc80ff05664b9c070917f0015038611685d50ba6092c1d783b723ee038208bc0270ade45c413d806703de04dc014811703e213ec13884d50e76289209bc0d90247060c1594117804e17542b7917104f6223c1d881f08213009c0f080b30afa4afa05ec109022e048c12d80bd1c9d048e81c840f1ef9045e745825b207d040644781a081eb04ec14f40f380f2037a074c459004d023621f808c814b009c2d480a5049a046a046c4371155021646a89ad13f626249a6897080fb39ac8038281201d01b68e48084804f048c046806d004e03a403e8015011a0404632813681d303a40138015011a04040b98141026d03a6046814c813f39d407440658b160f3c2cf8608804f0194013819280cb048c080808d00c9009e013808d0246050c04f811701e6078c186858d02ba37fc07a409f83c6048c2c6808d013e06042d0875f0a5e03d204fc1e30286048c0a2809f170206aa04fc09f051d0516046830c811f03240bb408d8a1e03d2020d0b10d8e09640248004803b02340a2831b0a4e023c020801d063d0516569831b0a4e16a42e88041063e11f417480b325e9023618d83b707620b940464139a03a09e4734412d81023c52094c20f0e31003e09d800e823b3fe41408ffa82133e0482d840f20a9036e7208f2f04f23ca2060cee11ef2053c78c40bd9d0a103c745409f813e10c428c8138813f04042178233017a26ec04f838702e502f62188138813f10bc0e58232804f047404f851b022e009c0fb81010b164dc204fc0270259027618282aa80fb009c039405786220c64533402781ea048c013809d054e01f409d812b1481009e01382030a220274153807d0276015c00189a71b722ebc0cf409d813a0a740f28027040603d42978ab0813b01f409d80570006009c1018123013a0f444d2805902f102760138203013a03d42c485110c6d0276013812300fa0a6c12a813b0256080c2c490c101ea11a41338c6f036a2fbc38981aa80fb015c00180270406162403e809d05420a7c0f2825501ea06e42348b330e3e19e43b386770dc20f5c4d38ba70361027602b842f02ce02fc153807d03b219dc01382030b1203d4234809d04aa1824091868504d10276013820301ea19dc15181e51d6d01f602b842f02d2015c217807d047a02f400782370321015e02b81ad004e080c07a846900ae08cc09d85890cee0274153809f037e091421983cd0b022d5c15181e5173e048c12b80c0813f027415380570276009c10181d101ea0dc41db83bb2326080411f83b9013e02f42b9857d0322476c267409d80ae04ec14f8581013d015e02b8ead00ae009c10180f50a5e02744778196813b03d4013820308d216249e7819f07ae167c10887630e3a1cdc1ed8db280af05cc09580db020e17ec161812b01ea036c21b8057106e045a02bc027040603d423481b9086e0a1c3b187670ed21c24377860f0d96346c6f383710bda0be46a0805702f2427c2a58507013a051206dc0f5279e14bc516819e813f08cc12283b9001d009e04f802701ea003406d852f0246149408483730b1a18dc3a890c10cde1414840855f03ca099c0da8e9c813f009c2e6823303ea31f411e85fa804f1734013813b046607d463e83b9048a160411b8235053e3e140c882cf00fa) (ReplayFast.packedGroup 6 0x31627380268187000c43f40c180062a3a053c0031641029600182528147000c4d5409f800626ba04bc4e9004d02562e18026811b1714013408980062522040c5bb004d01fe0018b0480f7000c4c84079800609f203bc37b26e501be00185190a1e2eb2035c00b1199019e00588fa80a3000c4d3404182760a8201bc95f055a00c60018962805b000c20583c28047000c15f4021801623aa00ec0530a2e384a00bc0170076009c00e83fd20310076001801d201a0ef41df82bf1055007600e82891cd206d4192813905021ca410e8b7c803b009c00e81cf1b9200844f58049093627b2010c027003a073c0118525004240641fd802d13b627f412c8041201a0be410b402d8006008c7318973135e277c95283cf11ae003403589d08047009c001802120320fec1298fe51df6288c7318959048e26ba00ec0271f62008480c83fb003a2b2c011896b13d206ec4a840239b92008c2198a850e35008e21d901a803b3ec40109019002e07fc0148fe5003a3b84111802d006239a408981191e9e3c647c880a102a207ac567862316ca18d489b866722f600240678a19033230141378273079e2ecc0e0401d802e12b47348d1d0c2a008c89580370946014400e8c050011007601390190b76149c25e84c10e520e8c066801c80a3009c010901907f604a480e403789de270480e4031802e008c1c2807a8053000c12840218076005e00b80211cd1005e07e801705621c8478c4017800600a407e910b1f22042c9278f1902ca030400b8189065100a601380fd20320fdc03340219f22014407e81051d86463c78c401594da009a009c5190a2e2ce2005c0030016276c4d28187089e2ffc37e8feb13c1002e4b489810016009c00189a5055a16342fa89dd0262277c9498359024a41cc23a89931bba01744e3400b8006269402c8980800700dc4eb80370006276c18489e08007009c01b801304f6029c2df8015004200a4005831b0062000c06c887913ba083c793400b804e008400a80a7002616fc005827b0062000c2928067026e036472e80c301b500c60148037149e005401882fb130100a601380a7002616fc00585f71dba009c05380130b7e002c06a8027002607240108015006e09ec018803b129e27740dd8028809f00ec4c38a5913cd00de013801304f600c401b80c7007500de01b851b009e2514013850d014e004c2df800b006218ec0798a54809f009c00980a70b7e002c28680df0062143c28c8517009e18ec03c89d2809f00c459e807922021b8c347826d036a2da4013801304f6029c2df85f7114603ba01bc291006100a610780270042029c00985bf1e1604340c58c1a8027004c0148183004e013c014801301b200dc018803b00ee0084037800900fe3c7c04084ab09523c5c1df8f208103235c4fe8aa9131501fe013802900ee004c06c80a706be3c6203bc027009e00a400980d9006e00c4053805500c63c5c04082590c8501be01b81e080c70ec478c404f809e275a02acc8b1e31013e01b89eb005200ec01880f10ec6009c2fb8d87252500a60138037002600c42c6813d011200a44f389eb119e275c06480491aaa3a1c2868519045a03cc4e44029806e00a402a8029006e004c018804f2552398c46b404f804e00a403185a7027a00dc00980310db21b8c372868f15e6235c21d825915d500a60138063011200c4014804e80c7009c0448987004e260c09e8037002600c44c0898b118e066c21d8259177a4aa202ace6313bd013e99289da806f009c6a380310b1a013c28b8055006e29944eb4055804e00a4027851700aa02244f38c6513b501560138029009e145c8b984d1090e351c009803101b200ec02a80531bb63c548aa88c311a6045c18d40558076004c06c802901f2122c779404f804e121c009803111aa2774064804f13f602244f4803b18ca1bfc2868f6f012a266a027c027090e111c38c4029802a004c5f48030801f10cc21b8233001d008e18d80a28027009c2fb82d9013e013c0098c1d00520f2c01380130bee0b6404f8c1d004600a601380891d41008e01385f705b2027c0098c1d009e0a240a480a7058639a47c88ee1004631247a7802903f6009a014c10f0c5d004e013804f014e02340018401004e018c04685f705b200a4009821300aa05840b1811f1b860a8c17e4013804e018c027809f011a17dc16c802905aa01fc05f801300de085406f815f00ee3edc5454077804e17dc16c808d042a01dc031804f013e000c1e5809680df009c031804f013e023400183cb0bee0b54153803104521054849831b02561ca458883bf076e3a7c3248b828027009c2fb82d5011a018c03f80d1009e027c00183cb0052004c114841521260c6c09d82970e5201bc05284ee8027009c04680a70bee0b54031807f01a2004c07e804f013e000c1e582d90052052410a81af03e603142db80e302221ca2062c1ff14fa1c6418d8879041e494203fc16d02ca047c0f686b880c7009c2fb808d009e0b54053806717da12b4031807f02da381414c86b8814721e4802408d811a009a04bc729012e0edc0fe40138026034c604404f804e013c046c5f7049e0b62027c027027a01bc27480a70b6e00a46a3804f007604d4046404f804e04f4037918f0076009c02780a6813f009c2fb80c4812f0ef41d9872880ef009c2fb807680ff12b4414404f89a2))) (q (q (ReplayFast.packedGroup 6 0x4a949a689828043008447c897480c7035481940618a5e0242014c5271b4e020c65b80290379017e23b81970ba203fc058834700da0482005c0e300ce0d64005405988760142008c1990021015e21f89ea80ab14bc4c6404f808e4a22000c76100010116081800080770414038402b848e2512012c4d1050a03fc0c3401d848e250a00cc0790001005e2ed81668013231c15680de80030094004810d0002007400b8049050a01d4186809e802f00045ff801d010900060228019000213241da801680030004012800901fe006404a8dbf0ba2011408680e900760ec401580fa8033000407d803b0342008c0128009008a043407480011b7e006405b80b915a6046c152814d00f9011601d800103c203fc0d091c9016500ee0008633004900ae1db80b701722b4c1de8243023602f200ec001005603dc4ad8001004a04146df801c8057256c0008025016a0024082801d8a1e274c4ff89e113da033c4ba8ead254a2362004c0f900030024000805512de261c051801d00b227ea004c00101fe005c00480950ba20ec401583b5099100ae07f83b5021100760bb819e8013026c0008055001206540128081020e031c00e8bff02aa2a140d8806300be02fc08f84ad2489007602a8009002e00a40ca801d0136009401d8061191606247288f8b048e00ac040810701ca03544a38dd7128900ae0128c8b0076015452e819501362e2c011825b00563d340978057157d002600e8025021a00ec004829312be19ac4c0401d81e6038c0008045009e01441e78087018e00740734087802e00a402883b3087606dc7f48543204d013e012810d00750116018923700a1000602a802500020434022804f010e014407180310126478401d40938186024c060408780aa0004022804f004a043401d818908961bf436d808712be260c8ef8980810f0094086803b0312112c37d90731a5d011602a8001008a013e01289db12de04340274045804a0004086843b0013014401d898313ae01144b5400180aa065402a809b01ae068401280170052008c1d881e1076a00240008081020e03940a68afb010e3f82000c02901ae000404d804913820a1400680871e8d035e01280d700aa026c0868119095a49140ca40d7804a322c00b409b80d6015404d805113ce25ac467898315e647b490f409b80d601541e7809b12de261c0c788d28137008400b8029076610ec0db8a650a823fa2046cc3712bd018e4b58971079e007202fc05f13124c944f4405f80a6145c55c4055804a041402f8183004a041402f80d900aa008c7894055804a017c08280d9011a018c012810500be023406c810b1de6015471f8f17025a005c2298beb1e3a2974780888b07de213c02888830476037202ac0550049023609f82ad02ba06ac0a980e280bf10bc01281050216223c02f407d823a399202fc01700460094082803b08a60eac57f85eb076a074a01ac15b00a1009601a810f0222025c00b8ad9004a0f2445f84d1211e017c0dc80250a62021c6d78d5b0a362a0a01ac035021d017e01280a4806b005c088805f08a200d40b780f9024d017e01280a50372017c7f3807d04b2021e4ac8247013d01f6012819c80bf009400b80a50762017c0ce8fe280bf005c1d881ad202100d600b84510309009606b8009006a017c6df8023005203e45c880fb01fa02dc14f814d1cca3ddc7f08f13045e026c012825d02f63ffc1d981ae80bf049c01ac02900fa043c00a810f020201f4099836300be00d40ab8462806b0404885803509ee021a02fc133035200e403e8097039a06941b1805f021e13dc04685e1085a089a046c07d06c6118c087407d837201f42568029021e0404088808d09de15c42928261030a0a240ab407d805206e400b83b100fa043c0d08101026613bc3278beb092e343411541338222043a06bc13316ca00a40f080ff02e6023406b8f928267078407f808d0bb204ca0dcc0ff011a06a6080810e832b0f2c00b410f835203fc0b9810f011a03142ec85db00523f9c00b83cb16e60ec41d9807d20420e7c0ca8b7d045506a60d481b913d606ee21d89fc837314fc0dc4195833a10ec0ca41b98a6240920d6c433087e08c40d641b3807a274c10441b181c626044c9819b17c106be0a68ffc835b040422e40218b1616340104127824e0832005c00b124d021601e908e8007000c04241ab80060ca2015c0030055009e1918026833f073c013419d80063bea0cdc00308e9065e15b8026832b000c511419380061d320c8c51f004d062e001864a830f12d401341858a66009a0c0c4b3004d016e001805a82fb181c01341798006255a0bbcfa7004d05ce2e3802682df3bdc0134169957a009a0b1c0031555058600187c882bf000c58b415d800621020a8ce59004d053e1668026829b000c4574149800619020a2cba5004d050e001886c827b000c4354139800631ca09bcb67004d04d601380030d4d04c600188988253000c38341258cf6009a091d225004d045e00192bc822b353c0134113800644d2088c5c9004d043e3158026821b0ff4013410b87ee009a082c3fb004d040e2de8026820317d401340ff8b52009a079c00312f503c60018bd281df000c5ea40eb80062c92073c0031359038e00189a481c3000c4d140df8006232206dc0031799035600182b881a7000c5e840cf800626c2063c4e3004d) (ReplayFast.packedGroup 6 0x1dc00e80e6800300240038001003e000c0da8019002601dc00a801d1216044c00d40158b1a0224366904e8027001c0008073003e26040048003036a007401489891ede02744bf4009800e000400f8003036a006401e8013002e0054485801b130e262c4c0859d0011006e0da85a100ee038c00480a2802b006400181b5003e000400b8007002600f429f81df14e207140068015003611e447b8b770796471c82f804b050a01dc04f40178016143c067898d032600ca005c06b0b1a173c0058f3e8027001c000801f0b1a000c0da895b00e6173c79f806b00171a3c827808c8013005c09d812b086e4b6c70f4007803e163400181b5000e173c891868f209e25e2003c01f000606d428b850f000e004c03b80f0800f002400c80210a32053400f8003036a0034003800b0551004e28b8009029a008400f8013014e2e045874007801a001a004c14d0002007c00181b50392289c00480230a3602a4342800b20e603fc23b8239038e068c7ab852b17ee17ba011c58d0b9e448c347904f0152316403f40098b1a143431f876302ee0022010c14d000606d400f80ab0002163434785cf0a1e1a1c355868520e600842f78541058e033a010c55b0b4203ac0c5860c80171a148399293001636642f7400b803e163434785cf0a1e1a1c3558541058e045a004d2931c8a27ac0dd85f08003007c00181b50032061c07f859300160004217823100120094055868520e617c49498056801300042168231085e00640c38575003e000c0da8009054e0a7c095802100ce05ac708832f087e23f2010c01f00020024216858d000606d4156904f00de4292004c019030e03fc000842f00d610b4118801f0b1a000c0da806102d64bcc1684001801600640c3856f0202007c00181b50002002463e8023004100260c38593020a00940154001830e15bc080809900120394485816d17ea000401d402b820202ac342907314f617c2012c1870ae204a40b0802501560524346868f1c221a940a3808f0a1a4b540a14025830e03fc09e8531025215bc080800901ca050c396815e8017006400181b50016007c01280ab0d1e04040c3856f03923b742c68a550b9d009600c810502020812005c019020a04040128205000600640c382a7003e06d4005802b209e0234136402b8b2603fc3429073007a17ba012c003003243bc01291af05d5002e00c818701fe066c00540258072011c01d4021830e15c42ba829d034a013c5bf803a803f2ffc54b803712ea2ba4007401d82ee000a00bc1a7002a010c01f8164802b007c06882648013061c2b78150800f07142928123028a0b9418e8f85021a017a001c0030012001c2c4820f09a6145c00a801712be168475240178012001c0018589041e134c28b80150eaa0c343b180550d6617ba00ac0f3013e168409280a300b24582003c015000e00240018bff007a005c2d092b90a8a1d7a00bc03d17fe00244c6898b0a1e43aa003c0150946005c56c898912e230f4003401781fe48640c085d90a4604d404580e8802b005c00a8019002e03fc0c3800901b63614028401782c6002407980cf007a1684007c50f0ebd00260018019054e00dc00480e3001e005c016814d01e6033c015803d04ae143c0248c6d021a053c18b830f01be01447d2821b01e9005e004800f005a005600c80ff030e038c0c082f9014610f4028400f8012000c01b801901c6083c2698517029a03cc086809f04ae06440928c6d0146037c2b382fb0dda02fc00b889b02b100260018019055a0024241828d01fe061c28b8207130500261568003006e00640a6802d00ba2634297850f00120a14012847702fa01cc04684da801301740a682ad054e04340a78317061e00d417c8fa5043609fc07a88c68007002400c8003030e15c407f896912be00c44b98359244600743b1867f0e1225c46158cf900a600544b340098032000c0c3857501fe003c01082a7029a00d40158531005a145c02e83cf043603d477f800880bb038c1568980805b039c15689888057262c156809e8043008400c8003020a0404015805d00c500ae00c8003004210b4007858d030e164c0828101150a3ac2010c58d0032000c0c380ff0365003e2c680190006061c07f81050202045429181b30006040400c810502d20be408a850d030e15c433f8021055a003c033827f118d003e156800f1301008607182f90a1a09fc06f800f85f2143400c81051d262932001c003004200ac007858d04ae00b40be867f001a0184156806f01c611943a8806500a101862c685a100da307c186806080db168429889d30ebd018660f820b01dd00b6010800f187a0c34067858d11f1003e0078ad924520f644ba400f92de00ac01085a1000605f433f8a8d0a7e2ba42be8e310ebe1c9c007802c805700842d08003005601cc4ba8a8d01aa00b42978de10ebd00ae4ad858d0042000c18680730112033c8b1807a8043008401580a5031a3ebc0bc8517091a257a015c02100aa052c0018f990e5e0904733802a8043052c0018021001a05ac015c63d0c1e2634759897e804301cc07980d5014a052c015806111623fba001c021130e234c4ed896f01922bcc17d86850a1a145c2879073000604dc069922318e90086035802100da01c403a88fd120e050203ac30d0a1e2362038c02101be01b6064806d00a24c94079406d8192)) (q (ReplayFast.packedGroup 4 0x145c847400581fa2ffc26882570b420ab400482c917921cc466086ab0d5a1aa402686870d2a1b24839912f04ee4b74017817f014214d400881d707da0fbc304846b05c20014062809714050026156825701fa134462c830d0a2e00240078013163642cc2a08b968027145c1568199002615048ea82c70cda1aac32d8687038200bc897401382ea097c95c400f855a14c425b9293009a06643b187650d0e1a5436b912f04ee00bc05081c105a6198c0578aa48013145c156825723f2437c13a8b2d0a821d8c3b2804d033205c434386d7225e00bc05081c105a6198c31c912b01da02bc5fd40038006003c03b8003001e0ab400084d112d2004c4b88b370011004e5ff8003001e0ab400080c712e64a4c1b48762801f00c4071800304ae003c00b8c6c801f038c2c580030b42004c2e681130262003c0674013800600540ff80df01c6000402284d10036002c00980e7060a3534056872b0e221a3c97280cb0a8e124410c85350e05004e000804509a2031c63e809f0026033a00dc0310a32002c00a40178a1e033a009cb310465002e06f80e501c1000e001895e801342a44b980c500a5000e5ff800109a2000c06380079316126c4c640039aee2622000c003036a007c00480010016145c003801d1311001e00181b5003e000400585170012) (q (ReplayFast.packedGroup 3 0x25cc2938470800f145c4b484d10ab90016001803117fe146c02d937112bd000e5ff800300020114268800501c603cc12b85a1000e04e40448097018e146c04f8c6d0a62037c5da814d26f2038403483931b05001e07985a104ae038c00181b50002001c073851718da0024089875e8013037c071804509a20a9c0a685cd019e002c29781d5060a01040f2853a800f03cc12b80e3008a13440638525013e14c400382a7029a07e406680cf0a1e31b406f800b004e02ec11940078a62168407185ef0ec61a1c57980df001a038428c8ba0800b00040018019000a2ffc26880070002000c00c800517fe134406380551312) (ReplayFast.packedGroup 1 0x2134400180051286001c4b880c712e62ffc24d8974800f25a45ff8517000e014c18280c512ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30023 : (runProg 6 (evenMask 217) (s30023,get4 s30023 0) p30023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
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
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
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
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h44 h46 h56 h63 h64 h80 h84 h90 h91 h94 h103 h106 h107 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u39 := (R u103 Z1977 103)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s30023 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4515 u106 106),(R Z7739 u28 28),(R u1 Z5 1)⟩,⟨Z1077,(R (R Z5176 u20 20) u84 84),Z1077,Z1077⟩,⟨(R (R Z2290 u106 106) u107 107),(R Z5715 u106 106),(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,⟨Z3319,Z6646,Z3319,Z3319⟩⟩,⟨⟨Z292,(R (R Z4803 u91 91) u106 106),Z292,Z292⟩,⟨(R (R Z1443 u90 90) u91 91),Z5296,(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R Z2556 u117 117),Z5898,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3547,(R Z6864 u40 40),Z3547,Z3547⟩⟩,⟨⟨Z548,(R Z4959 u91 91),Z548,Z548⟩,⟨Z1724,(R (R Z5408 u90 90) u117 117),Z1724,Z1724⟩,⟨Z2735,(R Z6154 u44 44),Z2735,Z2735⟩,⟨Z3762,(R (R Z7072 u28 28) u80 80),Z3762,Z3762⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u103 Z1908 103),Z5534,(R u103 Z1908 103),(R u103 Z1908 103)⟩,⟨(R u121 Z2963 121),(R Z6412 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4059 u90 90),(R Z7390 u40 40),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨Z35,Z4623,(R (R Z7763 u28 28) u44 44),Z35⟩,⟨Z1121,(R Z5210 u91 91),Z1121,Z1121⟩,⟨Z2345,Z5745,Z2345,Z2345⟩,⟨Z3373,(R Z6686 u40 40),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z389 1),(R Z4862 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1497 u94 94),(R (R Z5325 u90 90) u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2612,(R Z5990 u28 28),Z2612,Z2612⟩,⟨Z3596,Z6889,Z3596,Z3596⟩⟩,⟨⟨(R Z594 u80 80),(R Z5008 u117 117),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R Z1763 u106 106),(R Z5437 u91 91),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u62 Z2792 62),(R Z6220 u44 44),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3806,(R Z7136 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5115 u20 20) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1966,(R Z5594 u117 117),Z1966,Z1966⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6460,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,⟨(R (R Z4147 u20 20) u84 84),(R (R Z7474 u40 40) u80 80),(R (R Z4147 u20 20) u84 84),(R (R Z4147 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4738,(R Z7810 u40 40),(R u65 Z68 65)⟩,⟨Z1182,(R Z5238 u107 107),Z1182,Z1182⟩,⟨(R u63 Z2420 63),(R (R Z5779 u106 106) u117 117),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3428,(R Z6743 u40 40),Z3428,Z3428⟩⟩,⟨⟨Z450,(R Z4899 u117 117),Z450,Z450⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R (R Z5359 u90 90) u117 117),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127)⟩,⟨Z2649,Z6032,Z2649,Z2649⟩,⟨Z3647,(R Z6927 u40 40),Z3647,Z3647⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5047 u117 117),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R (R Z5464 u91 91) u106 106) u107 107),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u56 Z2882 56),Z6292,(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3859,(R Z7217 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5133 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u103 (R u71 Z2023 71) 103),(R Z5623 u107 107),(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨Z3118,Z6526,Z3118,Z3118⟩,⟨(R (R Z4279 u90 90) u107 107),(R Z7589 u28 28),(R (R Z4279 u90 90) u107 107),(R (R Z4279 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R (R Z4761 u20 20) u84 84),(R Z7850 u44 44),(R (R Z189 u67 67) u72 72)⟩,⟨(R u57 Z1251 57),(R Z5272 u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2505 u80 80),Z5818,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3472,(R Z6814 u44 44),Z3472,Z3472⟩⟩,⟨⟨Z493,Z4929,Z493,Z493⟩,⟨(R u1 Z1669 1),(R (R Z5382 u90 90) u107 107),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2690 u20 20),Z6102,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3713,(R (R Z6996 u28 28) u40 40),Z3713,Z3713⟩⟩,⟨⟨Z687,(R (R (R Z5074 u20 20) u84 84) u90 90),Z687,Z687⟩,⟨Z1862,(R (R Z5484 u91 91) u117 117),Z1862,Z1862⟩,⟨(R u57 Z2947 57),(R Z6362 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3881,(R Z7274 u44 44),Z3881,Z3881⟩⟩,⟨⟨(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5675 u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3207 126),Z6593,(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨Z4379,(R Z7688 u28 28),Z4379,Z4379⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4537 u117 117),(R Z7745 u28 28),(R u1 Z14 1)⟩,⟨Z1088,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1088,Z1088⟩,⟨Z2295,(R (R Z5721 u107 107) u117 117),Z2295,Z2295⟩,⟨Z3325,(R Z6654 u40 40),Z3325,Z3325⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4808 u91 91),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1459,(R Z5303 u117 117),Z1459,Z1459⟩,⟨Z2576,Z5942,Z2576,Z2576⟩,⟨Z3566,(R (R Z6874 u40 40) u44 44),Z3566,Z3566⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4966,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1734,(R (R Z5421 u91 91) u106 106),Z1734,Z1734⟩,⟨(R Z2743 u61 61),Z6166,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3776,(R Z7091 u44 44),Z3776,Z3776⟩⟩,⟨⟨Z777,(R (R (R Z5096 u20 20) u84 84) u91 91),Z777,Z777⟩,⟨Z1931,(R Z5551 u107 107),Z1931,Z1931⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6428,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨Z4075,(R (R Z7419 u44 44) u80 80),Z4075,Z4075⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4641,(R Z7768 u28 28),(R u1 Z39 1)⟩,⟨(R Z1127 u94 94),(R Z5214 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u126 Z2382 126),(R (R Z5756 u106 106) u107 107),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3384,(R Z6698 u44 44),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z404 1),(R Z4868 u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1554,(R Z5341 u90 90),Z1554,Z1554⟩,⟨Z2620,Z6000,Z2620,Z2620⟩,⟨Z3614,Z6893,Z3614,Z3614⟩⟩,⟨⟨(R Z598 u80 80),(R (R Z5017 u106 106) u117 117),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1779,(R (R Z5444 u91 91) u106 106),Z1779,Z1779⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6236 u80 80),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3826,(R Z7153 u40 40),Z3826,Z3826⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5119 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1974,Z5602,Z1974,Z1974⟩,⟨(R u121 Z3046 121),(R Z6478 u44 44),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4183 u20 20) u84 84),(R Z7491 u28 28),(R (R Z4183 u20 20) u84 84),(R (R Z4183 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4747 u117 117),Z7821,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u56 Z1198 56),(R Z5249 u107 107),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R Z5791 u107 107),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3443,(R Z6759 u40 40),Z3443,Z3443⟩⟩,⟨⟨Z459,(R (R Z4908 u20 20) u84 84),Z459,Z459⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5366 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2662,Z6056,Z2662,Z2662⟩,⟨Z3654,(R (R Z6936 u28 28) u80 80),Z3654,Z3654⟩⟩,⟨⟨Z652,(R (R Z5060 u20 20) u84 84),Z652,Z652⟩,⟨Z1849,(R (R Z5468 u91 91) u106 106),Z1849,Z1849⟩,⟨(R (R u56 Z2900 56) u64 64),(R (R Z6310 u28 28) u80 80),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨Z3863,(R Z7244 u44 44),Z3863,Z3863⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5139 u20 20) u84 84) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2067,(R Z5628 u117 117),Z2067,Z2067⟩,⟨Z3123,(R (R Z6549 u28 28) u40 40),Z3123,Z3123⟩,⟨(R Z4307 u90 90),(R (R Z7593 u28 28) u44 44),(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4766 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5279 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2512 57),(R Z5824 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3495,(R (R Z6843 u28 28) u40 40),Z3495,Z3495⟩⟩,⟨⟨Z509,(R Z4939 u90 90),Z509,Z509⟩,⟨(R u65 Z1694 65),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2706,Z6114,Z2706,Z2706⟩,⟨Z3719,Z7014,Z3719,Z3719⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1866,(R (R Z5495 u91 91) u117 117),Z1866,Z1866⟩,⟨(R u121 Z2951 121),Z6376,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3885,(R Z7288 u44 44),Z3885,Z3885⟩⟩,⟨⟨Z1032,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1032,Z1032⟩,⟨(R Z2161 u46 46),Z5685,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u63 Z3230 63),Z6602,(R u63 Z3230 63),(R u63 Z3230 63)⟩,⟨Z4399,(R Z7694 u28 28),Z4399,Z4399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4561 u106 106),(R Z7751 u28 28),(R u1 Z18 1)⟩,⟨Z1103,(R (R Z5198 u90 90) u106 106),Z1103,Z1103⟩,⟨Z2313,Z5727,Z2313,Z2313⟩,⟨Z3337,Z6664,Z3337,Z3337⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),Z4838,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5315 u90 90) u91 91),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2586,Z5964,Z2586,Z2586⟩,⟨Z3572,(R Z6879 u44 44),Z3572,Z3572⟩⟩,⟨⟨Z580,Z4973,Z580,Z580⟩,⟨Z1744,(R Z5426 u91 91),Z1744,Z1744⟩,⟨(R u62 Z2777 62),Z6188,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3783,Z7115,Z3783,Z3783⟩⟩,⟨⟨Z782,(R (R Z5102 u20 20) u84 84),Z782,Z782⟩,⟨(R Z1949 u46 46),Z5561,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6436 u44 44),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4091,(R (R (R Z7448 u28 28) u40 40) u80 80),Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4665,(R Z7791 u44 44),(R u1 Z44 1)⟩,⟨(R u7 Z1137 7),(R (R Z5218 u91 91) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u126 Z2394 126),(R Z5762 u106 106),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3390,Z6709,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z421 65),(R Z4874 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u63 Z1566 63),(R (R Z5348 u90 90) u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2631,(R Z6010 u40 40),Z2631,Z2631⟩,⟨Z3618,(R Z6897 u44 44),Z3618,Z3618⟩⟩,⟨⟨Z621,Z5029,Z621,Z621⟩,⟨(R Z1791 u39 39),(R (R Z5450 u91 91) u117 117),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6252,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z3830,(R Z7167 u44 44),Z3830,Z3830⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u103 (R u71 Z2010 71) 103),(R Z5609 u106 106),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6494 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,⟨(R Z4219 u107 107),(R (R Z7526 u28 28) u40 40),(R Z4219 u107 107),(R Z4219 u107 107)⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4753 u20 20) u84 84) u91 91),Z7832,Z141⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),Z5261,(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120)⟩,⟨Z2482,(R Z5797 u107 107),Z2482,Z2482⟩,⟨Z3451,(R (R Z6783 u28 28) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z467,(R (R Z4913 u20 20) u84 84),Z467,Z467⟩,⟨Z1650,(R Z5371 u90 90),Z1650,Z1650⟩,⟨Z2666,Z6074,Z2666,Z2666⟩,⟨Z3670,Z6973,Z3670,Z3670⟩⟩,⟨⟨Z663,(R (R (R Z5064 u20 20) u84 84) u107 107),Z663,Z663⟩,⟨Z1853,(R (R Z5474 u91 91) u107 107),Z1853,Z1853⟩,⟨(R u57 Z2933 57),(R (R Z6334 u44 44) u80 80),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3873,(R (R Z7253 u28 28) u44 44),Z3873,Z3873⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5143 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2089 57),(R Z5634 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3195 126),(R (R Z6556 u28 28) u44 44),(R u126 Z3195 126),(R u126 Z3195 126)⟩,⟨(R Z4327 u91 91),(R Z7613 u40 40),(R Z4327 u91 91),(R Z4327 u91 91)⟩⟩⟩,⟨⟨⟨Z247,Z4779,Z247,Z247⟩,⟨Z1358,Z5285,Z1358,Z1358⟩,⟨(R u57 Z2521 57),(R Z5839 u117 117),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3503,(R Z6847 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z519,(R Z4947 u90 90),Z519,Z519⟩,⟨(R u65 Z1701 65),(R Z5392 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2716 u84 84),Z6126,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3737,(R Z7032 u44 44),Z3737,Z3737⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1871,Z5510,Z1871,Z1871⟩,⟨(R u121 Z2955 121),(R Z6386 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3995,(R Z7322 u28 28),Z3995,Z3995⟩⟩,⟨⟨Z1049,(R (R Z5165 u20 20) u84 84),Z1049,Z1049⟩,⟨(R Z2210 u44 44),(R Z5698 u117 117),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6624,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨(R Z4435 u107 107),Z7710,(R Z4435 u107 107),(R Z4435 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4591 u107 107),(R (R (R Z7759 u28 28) u40 40) u44 44),(R u65 Z31 65)⟩,⟨Z1112,(R (R Z5204 u90 90) u117 117),Z1112,Z1112⟩,⟨(R (R Z2320 u46 46) u61 61),Z5736,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3353,(R Z6678 u40 40),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z339 7),(R Z4845 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1487,(R (R Z5319 u90 90) u91 91),Z1487,Z1487⟩,⟨Z2607,Z5980,Z2607,Z2607⟩,⟨Z3591,Z6885,Z3591,Z3591⟩⟩,⟨⟨Z587,(R Z4987 u117 117),Z587,Z587⟩,⟨Z1757,(R (R Z5433 u91 91) u106 106),Z1757,Z1757⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6208,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3795,(R (R Z7132 u28 28) u40 40),Z3795,Z3795⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5108 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1960,(R Z5577 u117 117),Z1960,Z1960⟩,⟨(R u57 Z3021 57),Z6446,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R Z7452 u28 28) u80 80),(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4733 u20 20) u84 84),(R Z7803 u40 40),(R u65 Z64 65)⟩,⟨(R u7 Z1145 7),(R Z5231 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2405,(R (R Z5770 u106 106) u117 117),Z2405,Z2405⟩,⟨Z3422,(R Z6721 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z428 65),Z4881,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R Z5354 u90 90) u107 107),(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R (R Z1600 u79 79) u87 87) u91 91)⟩,⟨Z2642,Z6020,Z2642,Z2642⟩,⟨Z3635,(R Z6913 u44 44),Z3635,Z3635⟩⟩,⟨⟨Z632,Z5034,Z632,Z632⟩,⟨Z1821,(R Z5458 u91 91),Z1821,Z1821⟩,⟨Z2838,Z6272,Z2838,Z2838⟩,⟨Z3837,(R (R Z7198 u44 44) u80 80),Z3837,Z3837⟩⟩,⟨⟨Z881,(R (R (R Z5129 u20 20) u84 84) u107 107),Z881,Z881⟩,⟨(R u103 (R u71 Z2018 71) 103),(R Z5617 u107 107),(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨Z3107,(R Z6516 u40 40),Z3107,Z3107⟩,⟨(R Z4263 u90 90),Z7566,(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4757 u20 20) u84 84),(R (R Z7845 u40 40) u44 44),(R Z164 u20 20)⟩,⟨(R u57 Z1242 57),(R (R Z5268 u106 106) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2501,(R Z5805 u107 107),Z2501,Z2501⟩,⟨Z3458,(R (R Z6789 u44 44) u80 80),Z3458,Z3458⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R (R (R Z4917 u20 20) u84 84) u117 117),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5376 u90 90) u106 106),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u56 Z2672 56),(R Z6086 u44 44),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3707,(R Z6987 u40 40),Z3707,Z3707⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5068 u20 20) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1858,(R (R Z5479 u91 91) u107 107),Z1858,Z1858⟩,⟨(R u57 Z2940 57),(R Z6348 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3877,Z7258,Z3877,Z3877⟩⟩,⟨⟨(R Z942 u20 20),(R (R (R Z5149 u20 20) u84 84) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u57 Z2100 57),Z5661,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3201 126),Z6580,(R u126 Z3201 126),(R u126 Z3201 126)⟩,⟨(R Z4343 u91 91),(R (R Z7647 u28 28) u40 40),(R Z4343 u91 91),(R Z4343 u91 91)⟩⟩⟩,⟨⟨⟨Z269,(R Z4794 u90 90),Z269,Z269⟩,⟨(R Z1365 u28 28),Z5290,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2541 121),Z5855,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3531,Z6854,Z3531,Z3531⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u79 79) u91 91) u107 107),(R Z4953 u91 91),(R (R (R (R Z544 u67 67) u79 79) u91 91) u107 107),(R (R (R (R Z544 u67 67) u79 79) u91 91) u107 107)⟩,⟨Z1712,(R (R Z5399 u90 90) u117 117),Z1712,Z1712⟩,⟨Z2725,Z6144,Z2725,Z2725⟩,⟨Z3756,(R Z7049 u44 44),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5088 u20 20) u84 84) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1894 u39 39),Z5515,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u121 Z2959 121),Z6406,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4019,(R (R Z7357 u28 28) u40 40),Z4019,Z4019⟩⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R Z5170 u20 20) u84 84),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z2286,(R Z5709 u106 106),Z2286,Z2286⟩,⟨(R u126 Z3306 126),(R Z6636 u40 40),(R u126 Z3306 126),(R u126 Z3306 126)⟩,⟨(R Z4453 u117 117),(R Z7733 u28 28),(R Z4453 u117 117),(R Z4453 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4519 u107 107),(R Z7740 u28 28),(R u1 Z6 1)⟩,⟨Z1079,(R (R Z5178 u20 20) u84 84),Z1079,Z1079⟩,⟨(R (R Z2291 u106 106) u107 107),(R Z5717 u107 107),(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3321,Z6648,Z3321,Z3321⟩⟩,⟨⟨Z293,(R (R Z4804 u91 91) u107 107),Z293,Z293⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z5298,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2560,Z5906,Z2560,Z2560⟩,⟨Z3550,(R Z6865 u44 44),Z3550,Z3550⟩⟩,⟨⟨Z551,(R Z4960 u91 91),Z551,Z551⟩,⟨Z1726,(R (R Z5413 u90 90) u117 117),Z1726,Z1726⟩,⟨Z2738,(R Z6156 u44 44),Z2738,Z2738⟩,⟨Z3763,(R (R Z7077 u40 40) u80 80),Z3763,Z3763⟩⟩,⟨⟨Z770,(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),Z770,Z770⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5538 u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2964 121),Z6416,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4063 u91 91),(R Z7391 u40 40),(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4627,(R (R Z7764 u28 28) u44 44),(R u1 Z36 1)⟩,⟨(R Z1123 u94 94),(R Z5211 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2346,(R Z5748 u117 117),Z2346,Z2346⟩,⟨Z3375,(R Z6688 u40 40),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z392 1),(R Z4863 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1498 u94 94),(R Z5327 u90 90),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2613,(R Z5992 u28 28),Z2613,Z2613⟩,⟨Z3609,Z6890,Z3609,Z3609⟩⟩,⟨⟨(R Z595 u80 80),(R Z5013 u106 106),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R Z1764 u106 106),(R Z5438 u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u126 Z2815 126),Z6224,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3808,(R Z7147 u40 40),Z3808,Z3808⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5116 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1968,(R Z5598 u106 106),Z1968,Z1968⟩,⟨(R u57 Z3032 57),Z6468,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R (R Z4151 u20 20) u84 84) u106 106),(R (R Z7481 u40 40) u80 80),(R (R (R Z4151 u20 20) u84 84) u106 106),(R (R (R Z4151 u20 20) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4743,(R Z7811 u40 40),(R u65 Z69 65)⟩,⟨Z1184,Z5239,Z1184,Z1184⟩,⟨(R u103 Z2429 103),(R (R Z5784 u106 106) u117 117),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3430,(R Z6744 u44 44),Z3430,Z3430⟩⟩,⟨⟨Z452,(R (R Z4904 u20 20) u84 84),Z452,Z452⟩,⟨Z1606,(R Z5361 u90 90),Z1606,Z1606⟩,⟨Z2658,Z6040,Z2658,Z2658⟩,⟨Z3649,(R Z6928 u44 44),Z3649,Z3649⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R (R Z5057 u20 20) u84 84) u90 90),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1845,(R (R Z5465 u91 91) u106 106),Z1845,Z1845⟩,⟨(R u56 Z2885 56),(R Z6300 u80 80),(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3860,(R Z7223 u44 44),Z3860,Z3860⟩⟩,⟨⟨Z897,(R (R (R Z5134 u20 20) u84 84) u117 117),Z897,Z897⟩,⟨(R u103 Z2024 103),Z5625,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z3119,Z6532,Z3119,Z3119⟩,⟨(R Z4283 u90 90),(R Z7590 u28 28),(R Z4283 u90 90),(R Z4283 u90 90)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z4762 u20 20) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u121 Z1279 121),(R (R Z5273 u106 106) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2506 u80 80),(R Z5819 u117 117),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3488,Z6827,Z3488,Z3488⟩⟩,⟨⟨Z497,(R Z4933 u117 117),Z497,Z497⟩,⟨(R u1 Z1672 1),(R (R Z5383 u90 90) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2694,Z6108,Z2694,Z2694⟩,⟨Z3715,(R (R Z6997 u28 28) u44 44),Z3715,Z3715⟩⟩,⟨⟨Z696,(R (R (R Z5075 u20 20) u84 84) u90 90),Z696,Z696⟩,⟨Z1863,(R Z5486 u91 91),Z1863,Z1863⟩,⟨(R (R u57 Z2948 57) u61 61),Z6368,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z3882,(R Z7279 u44 44),Z3882,Z3882⟩⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z5155 u20 20) u84 84) u106 106),(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨Z2145,(R (R Z5676 u107 107) u117 117),Z2145,Z2145⟩,⟨(R u126 (R Z3210 u94 94) 126),Z6594,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩,⟨(R Z4383 u106 106),(R Z7690 u28 28),(R Z4383 u106 106),(R Z4383 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4539 u117 117),(R Z7747 u28 28),(R u1 Z15 1)⟩,⟨(R Z1098 u30 30),(R (R Z5185 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2306,(R Z5723 u107 107),Z2306,Z2306⟩,⟨Z3326,(R Z6656 u40 40),Z3326,Z3326⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4809 u91 91) u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1461,(R Z5308 u117 117),Z1461,Z1461⟩,⟨Z2581,Z5950,Z2581,Z2581⟩,⟨Z3568,(R Z6875 u40 40),Z3568,Z3568⟩⟩,⟨⟨Z574,Z4968,Z574,Z574⟩,⟨Z1735,(R (R Z5422 u91 91) u107 107),Z1735,Z1735⟩,⟨(R Z2744 u61 61),Z6168,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3778,Z7093,Z3778,Z3778⟩⟩,⟨⟨Z779,(R (R (R Z5097 u20 20) u84 84) u91 91),Z779,Z779⟩,⟨Z1934,(R (R Z5555 u107 107) u117 117),Z1934,Z1934⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6430 u40 40),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨Z4079,(R (R Z7434 u28 28) u80 80),Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4643,Z7769,(R u1 Z40 1)⟩,⟨(R Z1128 u94 94),(R Z5215 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u126 Z2384 126),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3385,Z6702,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z405 1),(R Z4869 u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u63 Z1557 63),(R (R Z5342 u90 90) u106 106),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2623,Z6002,Z2623,Z2623⟩,⟨Z3615,Z6894,Z3615,Z3615⟩⟩,⟨⟨Z599,(R Z5019 u106 106),Z599,Z599⟩,⟨(R Z1787 u39 39),(R (R Z5445 u91 91) u107 107),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2825,Z6240,Z2825,Z2825⟩,⟨Z3827,(R Z7154 u44 44),Z3827,Z3827⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5120 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1975,Z5603,Z1975,Z1975⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6484,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩,⟨(R Z4195 u91 91),(R Z7508 u44 44),(R Z4195 u91 91),(R Z4195 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4749,(R Z7825 u40 40),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u56 Z1202 56),Z5250,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z5792 u107 107) u117 117),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3445,(R Z6760 u44 44),Z3445,Z3445⟩⟩,⟨⟨Z460,(R (R Z4909 u20 20) u84 84),Z460,Z460⟩,⟨Z1637,(R Z5367 u90 90),Z1637,Z1637⟩,⟨Z2663,Z6060,Z2663,Z2663⟩,⟨Z3656,(R (R Z6942 u44 44) u80 80),Z3656,Z3656⟩⟩,⟨⟨Z653,(R (R Z5061 u20 20) u84 84),Z653,Z653⟩,⟨Z1850,(R (R (R Z5469 u91 91) u106 106) u117 117),Z1850,Z1850⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),(R Z6316 u80 80),(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩,⟨Z3864,(R Z7248 u28 28),Z3864,Z3864⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5140 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z2082 u72 72) u120 120),Z5630,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6550 u28 28) u40 40),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R Z4315 u91 91),(R Z7594 u28 28),(R Z4315 u91 91),(R Z4315 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4768 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1312 u28 28),(R Z5280 u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u57 Z2515 57),Z5826,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3498,(R (R Z6844 u28 28) u44 44),Z3498,Z3498⟩⟩,⟨⟨Z514,(R (R Z4942 u90 90) u106 106),Z514,Z514⟩,⟨(R u65 Z1695 65),(R (R Z5388 u90 90) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2713 u120 120),Z6116,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3722,Z7024,Z3722,Z3722⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1867,(R Z5497 u91 91),Z1867,Z1867⟩,⟨(R u121 Z2952 121),Z6380,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3886,(R Z7289 u44 44),Z3886,Z3886⟩⟩,⟨⟨Z1044,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1044,Z1044⟩,⟨(R (R Z2162 u44 44) u46 46),Z5691,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u63 Z3231 63),(R Z6610 u40 40),(R u63 Z3231 63),(R u63 Z3231 63)⟩,⟨(R Z4407 u117 117),(R Z7695 u28 28),(R Z4407 u117 117),(R Z4407 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4563 u106 106),(R Z7752 u28 28),(R u65 Z21 65)⟩,⟨Z1105,(R Z5200 u90 90),Z1105,Z1105⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5728 u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3341,Z6672,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z335 7),(R Z4839 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5316 u90 90) u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2587,Z5968,Z2587,Z2587⟩,⟨Z3574,(R Z6880 u44 44),Z3574,Z3574⟩⟩,⟨⟨Z581,(R Z4975 u117 117),Z581,Z581⟩,⟨Z1750,(R (R Z5427 u91 91) u117 117),Z1750,Z1750⟩,⟨(R u62 Z2780 62),(R Z6194 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3784,(R Z7128 u28 28),Z3784,Z3784⟩⟩,⟨⟨Z783,(R (R (R Z5105 u20 20) u84 84) u106 106),Z783,Z783⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5562 u117 117),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨Z3018,Z6440,Z3018,Z3018⟩,⟨Z4095,(R (R (R Z7449 u28 28) u44 44) u80 80),Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4667,(R Z7792 u44 44),(R u1 Z45 1)⟩,⟨(R u7 Z1139 7),(R Z5220 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2401,(R Z5763 u106 106),Z2401,Z2401⟩,⟨Z3413,Z6710,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z422 65),Z4876,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u63 Z1568 63),(R Z5350 u90 90),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2632,(R Z6012 u40 40),Z2632,Z2632⟩,⟨Z3619,Z6898,Z3619,Z3619⟩⟩,⟨⟨Z623,Z5030,Z623,Z623⟩,⟨(R u103 Z1797 103),(R (R Z5454 u91 91) u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u56 Z2832 56),Z6260,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3831,(R Z7168 u44 44),Z3831,Z3831⟩⟩,⟨⟨Z859,(R (R Z5125 u20 20) u84 84),Z859,Z859⟩,⟨(R u103 (R u71 Z2012 71) 103),(R Z5612 u106 106),(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6500,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨Z4227,Z7544,Z4227,Z4227⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4754 u20 20) u84 84),(R Z7834 u40 40),Z159⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z5262,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2485,(R (R Z5798 u107 107) u117 117),Z2485,Z2485⟩,⟨Z3454,(R Z6785 u80 80),Z3454,Z3454⟩⟩,⟨⟨Z477,(R (R Z4914 u20 20) u84 84),Z477,Z477⟩,⟨(R Z1654 u94 94),(R (R (R Z5373 u90 90) u106 106) u107 107),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u56 Z2667 56),Z6080,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3671,Z6976,Z3671,Z3671⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z5065 u20 20) u84 84),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1855,(R (R Z5475 u91 91) u107 107),Z1855,Z1855⟩,⟨(R u57 Z2935 57),(R (R Z6336 u44 44) u80 80),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3874,(R Z7254 u28 28),Z3874,Z3874⟩⟩,⟨⟨Z935,(R (R (R Z5144 u20 20) u84 84) u117 117),Z935,Z935⟩,⟨(R u57 Z2091 57),(R Z5639 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3197 126),(R Z6560 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R (R Z4331 u91 91) u106 106),(R Z7625 u40 40),(R (R Z4331 u91 91) u106 106),(R (R Z4331 u91 91) u106 106)⟩⟩⟩,⟨⟨⟨Z263,(R (R Z4784 u90 90) u91 91),Z263,Z263⟩,⟨Z1361,Z5286,Z1361,Z1361⟩,⟨(R u57 Z2524 57),Z5841,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3505,Z6848,Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z540 u67 67) u79 79) u91 91),(R (R Z4948 u90 90) u117 117),(R (R (R Z540 u67 67) u79 79) u91 91),(R (R (R Z540 u67 67) u79 79) u91 91)⟩,⟨(R u65 Z1703 65),(R (R Z5393 u90 90) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6130 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3738,(R Z7043 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1879,(R Z5511 u106 106),Z1879,Z1879⟩,⟨(R u121 Z2956 121),Z6394,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4007,(R Z7338 u40 40),Z4007,Z4007⟩⟩,⟨⟨Z1054,(R (R Z5166 u20 20) u84 84),Z1054,Z1054⟩,⟨(R Z2212 u44 44),Z5700,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6628,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨Z4437,(R Z7726 u40 40),Z4437,Z4437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4595 u107 107),(R (R Z7760 u28 28) u40 40),(R u65 Z32 65)⟩,⟨Z1114,(R Z5206 u90 90),Z1114,Z1114⟩,⟨(R Z2321 u61 61),(R Z5739 u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3355,(R Z6680 u40 40),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z340 7),(R Z4849 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1490,(R (R Z5321 u90 90) u91 91),Z1490,Z1490⟩,⟨Z2608,Z5984,Z2608,Z2608⟩,⟨Z3593,(R Z6886 u80 80),Z3593,Z3593⟩⟩,⟨⟨Z588,(R Z5002 u106 106),Z588,Z588⟩,⟨(R Z1759 u106 106),(R (R Z5434 u91 91) u107 107),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6212,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3801,(R (R Z7133 u28 28) u44 44),Z3801,Z3801⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5109 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1961,(R Z5582 u117 117),Z1961,Z1961⟩,⟨(R u57 Z3022 57),Z6448,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4135 u20 20) u84 84),(R Z7461 u80 80),(R (R Z4135 u20 20) u84 84),(R (R Z4135 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4734,Z7806,(R u65 Z65 65)⟩,⟨(R u7 Z1146 7),Z5235,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u63 Z2407 63),(R Z5772 u106 106),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3424,(R Z6726 u40 40),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z430 65),Z4884,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u127 127),(R Z5355 u90 90),(R (R (R Z1602 u79 79) u91 91) u127 127),(R (R (R Z1602 u79 79) u91 91) u127 127)⟩,⟨Z2644,Z6022,Z2644,Z2644⟩,⟨Z3642,(R Z6922 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z635,Z5037,Z635,Z635⟩,⟨Z1822,(R Z5459 u91 91),Z1822,Z1822⟩,⟨(R u63 Z2840 63),(R Z6276 u40 40),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3840,(R Z7200 u80 80),Z3840,Z3840⟩⟩,⟨⟨Z882,(R (R Z5130 u20 20) u84 84),Z882,Z882⟩,⟨(R u103 (R u71 Z2019 71) 103),(R Z5619 u107 107),(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨Z3114,(R Z6518 u44 44),Z3114,Z3114⟩,⟨(R Z4267 u90 90),(R Z7568 u28 28),(R Z4267 u90 90),(R Z4267 u90 90)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z4758 u20 20) u84 84) u106 106),(R Z7846 u40 40),(R Z165 u20 20)⟩,⟨(R u57 Z1245 57),(R Z5269 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2502 u80 80),(R (R Z5807 u107 107) u117 117),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3469,(R Z6791 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4919 u20 20) u84 84),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1659,(R (R Z5377 u90 90) u106 106),Z1659,Z1659⟩,⟨(R u56 Z2677 56),Z6092,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3708,(R Z6992 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5069 u20 20) u84 84) u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1859,(R Z5481 u91 91),Z1859,Z1859⟩,⟨(R u57 Z2941 57),Z6352,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3878,(R Z7261 u44 44),Z3878,Z3878⟩⟩,⟨⟨Z943,(R (R (R Z5150 u20 20) u84 84) u106 106),Z943,Z943⟩,⟨(R u57 Z2102 57),(R (R Z5663 u106 106) u107 107),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3202 126),(R Z6584 u40 40),(R u126 Z3202 126),(R u126 Z3202 126)⟩,⟨(R (R Z4355 u91 91) u117 117),Z7657,(R (R Z4355 u91 91) u117 117),(R (R Z4355 u91 91) u117 117)⟩⟩⟩,⟨⟨⟨Z270,(R (R Z4795 u90 90) u117 117),Z270,Z270⟩,⟨Z1439,Z5292,Z1439,Z1439⟩,⟨(R u121 Z2542 121),(R Z5858 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3534,(R Z6858 u40 40),Z3534,Z3534⟩⟩,⟨⟨(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107),(R (R Z4956 u91 91) u106 106),(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107),(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107)⟩,⟨Z1717,(R Z5401 u90 90),Z1717,Z1717⟩,⟨Z2729,Z6148,Z2729,Z2729⟩,⟨Z3758,Z7051,Z3758,Z3758⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5089 u20 20) u84 84) u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1897 u39 39),Z5516,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u121 Z2960 121),Z6408,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4023,(R Z7360 u28 28),Z4023,Z4023⟩⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R (R Z5172 u20 20) u84 84),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2287,(R Z5710 u106 106),Z2287,Z2287⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6638 u44 44),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,⟨(R Z4455 u117 117),(R Z7734 u28 28),(R Z4455 u117 117),(R Z4455 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4523,(R (R Z7743 u28 28) u40 40),(R u1 Z7 1)⟩,⟨Z1082,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1082,Z1082⟩,⟨(R (R Z2292 u106 106) u107 107),(R Z5718 u107 107),(R (R Z2292 u106 106) u107 107),(R (R Z2292 u106 106) u107 107)⟩,⟨Z3322,Z6650,Z3322,Z3322⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4805 u91 91),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5299 u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2563,Z5926,Z2563,Z2563⟩,⟨Z3563,(R Z6869 u40 40),Z3563,Z3563⟩⟩,⟨⟨Z557,(R Z4961 u91 91),Z557,Z557⟩,⟨Z1729,(R Z5418 u91 91),Z1729,Z1729⟩,⟨(R Z2740 u61 61),Z6162,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3764,(R (R Z7078 u44 44) u80 80),Z3764,Z3764⟩⟩,⟨⟨Z771,(R (R (R Z5094 u20 20) u84 84) u91 91),Z771,Z771⟩,⟨Z1924,(R Z5543 u106 106),Z1924,Z1924⟩,⟨Z2965,Z6422,Z2965,Z2965⟩,⟨Z4067,(R Z7409 u80 80),Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4633 u117 117),(R (R Z7765 u28 28) u44 44),(R u1 Z37 1)⟩,⟨(R Z1124 u94 94),(R (R Z5212 u91 91) u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2347,(R (R Z5753 u106 106) u107 107),Z2347,Z2347⟩,⟨Z3376,(R Z6690 u44 44),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4864 u106 106) u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1499,(R (R Z5330 u90 90) u106 106),Z1499,Z1499⟩,⟨Z2617,Z5996,Z2617,Z2617⟩,⟨Z3610,(R Z6891 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z596,(R Z5015 u106 106),Z596,Z596⟩,⟨Z1765,(R (R Z5439 u91 91) u117 117),Z1765,Z1765⟩,⟨(R u126 Z2816 126),Z6226,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3809,(R Z7148 u44 44),Z3809,Z3809⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1969,Z5600,Z1969,Z1969⟩,⟨(R u57 Z3033 57),Z6472,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4171 u20 20) u84 84),(R (R Z7483 u44 44) u80 80),(R (R Z4171 u20 20) u84 84),(R (R Z4171 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4745,(R Z7813 u44 44),(R u65 Z70 65)⟩,⟨Z1196,(R Z5243 u117 117),Z1196,Z1196⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),(R Z5789 u107 107),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3433,Z6746,Z3433,Z3433⟩⟩,⟨⟨Z453,(R (R (R Z4905 u20 20) u84 84) u90 90),Z453,Z453⟩,⟨Z1614,(R (R Z5363 u90 90) u106 106),Z1614,Z1614⟩,⟨Z2660,(R Z6044 u80 80),Z2660,Z2660⟩,⟨Z3651,Z6929,Z3651,Z3651⟩⟩,⟨⟨(R Z650 u69 69),(R (R (R Z5058 u20 20) u84 84) u91 91),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1847,(R (R Z5466 u91 91) u106 106),Z1847,Z1847⟩,⟨(R u56 Z2891 56),(R Z6304 u80 80),(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨Z3861,(R Z7234 u44 44),Z3861,Z3861⟩⟩,⟨⟨Z909,(R (R Z5136 u20 20) u84 84),Z909,Z909⟩,⟨(R u103 Z2058 103),Z5626,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z3120,(R Z6536 u28 28),Z3120,Z3120⟩,⟨(R Z4291 u90 90),(R Z7591 u28 28),(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R Z4763 u20 20) u84 84),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R u121 Z1280 121),(R Z5275 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2507,Z5821,Z2507,Z2507⟩,⟨Z3489,(R Z6839 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z500,(R (R Z4937 u90 90) u91 91),Z500,Z500⟩,⟨(R u65 Z1689 65),(R (R Z5384 u90 90) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2695,(R Z6110 u80 80),Z2695,Z2695⟩,⟨Z3716,(R Z6999 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z5076 u20 20) u84 84) u90 90),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1864,(R (R Z5490 u91 91) u117 117),Z1864,Z1864⟩,⟨(R u121 Z2949 121),Z6370,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3883,(R (R Z7283 u40 40) u44 44),Z3883,Z3883⟩⟩,⟨⟨Z1023,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1023,Z1023⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5678 u107 107),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u63 Z3228 63),Z6596,(R u63 Z3228 63),(R u63 Z3228 63)⟩,⟨(R Z4387 u107 107),(R (R Z7692 u28 28) u40 40),(R Z4387 u107 107),(R Z4387 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4555 u106 106) u107 107),(R (R Z7749 u28 28) u40 40),(R u1 Z16 1)⟩,⟨(R Z1100 u30 30),(R (R (R Z5188 u20 20) u84 84) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2308,Z5725,Z2308,Z2308⟩,⟨Z3333,(R Z6658 u44 44),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z304 7),(R Z4816 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5313 u90 90) u91 91),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2582,Z5958,Z2582,Z2582⟩,⟨Z3569,(R Z6876 u40 40),Z3569,Z3569⟩⟩,⟨⟨Z575,(R Z4969 u106 106),Z575,Z575⟩,⟨Z1736,(R Z5423 u91 91),Z1736,Z1736⟩,⟨Z2772,Z6172,Z2772,Z2772⟩,⟨Z3780,(R Z7097 u28 28),Z3780,Z3780⟩⟩,⟨⟨Z780,(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),Z780,Z780⟩,⟨(R (R Z1945 u40 40) u46 46),Z5559,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6432 u40 40),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R Z4083 u106 106),(R (R Z7444 u28 28) u80 80),(R Z4083 u106 106),(R Z4083 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4651,Z7774,(R u1 Z41 1)⟩,⟨(R u7 Z1132 7),(R Z5216 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u126 Z2388 126),(R (R Z5759 u106 106) u107 107),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3386,Z6704,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z415 65),(R Z4871 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u63 Z1560 63),(R Z5344 u90 90),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2626,Z6004,Z2626,Z2626⟩,⟨Z3616,Z6895,Z3616,Z3616⟩⟩,⟨⟨Z609,(R Z5022 u107 107),Z609,Z609⟩,⟨(R Z1788 u39 39),(R Z5446 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u56 Z2826 56),Z6244,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3828,(R (R Z7163 u40 40) u44 44),Z3828,Z3828⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5121 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1976,(R Z5604 u117 117),Z1976,Z1976⟩,⟨Z3071,Z6492,Z3071,Z3071⟩,⟨Z4199,(R Z7512 u28 28),Z4199,Z4199⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4751 u20 20) u84 84),(R Z7826 u40 40),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1203 u20 20),(R Z5254 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z5794 u107 107),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3446,Z6762,Z3446,Z3446⟩⟩,⟨⟨Z461,(R (R (R Z4911 u20 20) u84 84) u106 106),Z461,Z461⟩,⟨Z1639,(R Z5368 u90 90),Z1639,Z1639⟩,⟨Z2664,(R Z6062 u28 28),Z2664,Z2664⟩,⟨Z3661,(R Z6945 u80 80),Z3661,Z3661⟩⟩,⟨⟨Z654,(R (R Z5062 u20 20) u84 84),Z654,Z654⟩,⟨Z1851,(R (R Z5471 u91 91) u106 106),Z1851,Z1851⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),(R Z6328 u80 80),(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,⟨Z3866,(R Z7249 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5141 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2083,Z5632,Z2083,Z2083⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6552 u28 28) u40 40),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨(R Z4319 u91 91),(R Z7595 u28 28),(R Z4319 u91 91),(R Z4319 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4774 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5281 u107 107) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u57 Z2516 57),(R Z5828 u117 117),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3500,(R Z6845 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z515,(R Z4944 u90 90),Z515,Z515⟩,⟨(R u65 Z1698 65),(R Z5390 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6120,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3733,Z7026,Z3733,Z3733⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R (R Z5080 u20 20) u84 84) u90 90),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1868,(R (R Z5499 u91 91) u117 117),Z1868,Z1868⟩,⟨(R u121 Z2953 121),(R Z6382 u40 40),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3975,(R (R Z7297 u28 28) u80 80),Z3975,Z3975⟩⟩,⟨⟨Z1046,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),Z1046,Z1046⟩,⟨Z2202,Z5693,Z2202,Z2202⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6614 u44 44),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨Z4427,(R Z7696 u28 28),Z4427,Z4427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4567 u106 106),(R Z7753 u28 28),(R u65 Z22 65)⟩,⟨Z1106,(R Z5201 u90 90),Z1106,Z1106⟩,⟨(R (R Z2318 u46 46) u61 61),Z5730,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3351,(R (R Z6674 u40 40) u44 44),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z336 7),(R Z4840 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1484,(R (R (R Z5317 u90 90) u91 91) u106 106),Z1484,Z1484⟩,⟨Z2598,(R Z5972 u80 80),Z2598,Z2598⟩,⟨Z3575,Z6883,Z3575,Z3575⟩⟩,⟨⟨Z582,(R Z4981 u106 106),Z582,Z582⟩,⟨Z1751,(R Z5429 u91 91),Z1751,Z1751⟩,⟨(R u62 Z2781 62),(R Z6196 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3786,(R Z7129 u28 28),Z3786,Z3786⟩⟩,⟨⟨Z784,(R (R (R Z5106 u20 20) u84 84) u107 107),Z784,Z784⟩,⟨Z1951,(R Z5568 u117 117),Z1951,Z1951⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6442,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨(R Z4107 u117 117),(R (R Z7450 u28 28) u80 80),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4679 u117 117),(R Z7798 u40 40),(R u65 Z62 65)⟩,⟨(R u7 Z1141 7),Z5222,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2402,(R (R Z5764 u106 106) u117 117),Z2402,Z2402⟩,⟨Z3415,Z6712,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z424 65),Z4877,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u63 Z1571 63),(R Z5352 u90 90),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2634,(R Z6014 u44 44),Z2634,Z2634⟩,⟨Z3620,Z6899,Z3620,Z3620⟩⟩,⟨⟨Z625,Z5031,Z625,Z625⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z5456 u91 91),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6264,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,⟨Z3833,(R (R Z7192 u28 28) u80 80),Z3833,Z3833⟩⟩,⟨⟨Z864,(R (R Z5127 u20 20) u84 84),Z864,Z864⟩,⟨(R u103 (R u71 Z2013 71) 103),(R (R Z5613 u106 106) u117 117),(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨Z3102,Z6512,Z3102,Z3102⟩,⟨(R (R Z4255 u90 90) u91 91),(R Z7552 u40 40),(R (R Z4255 u90 90) u91 91),(R (R Z4255 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4755 u20 20) u84 84),(R Z7835 u40 40),(R Z162 u20 20)⟩,⟨Z1235,(R Z5264 u117 117),Z1235,Z1235⟩,⟨Z2491,(R Z5800 u107 107),Z2491,Z2491⟩,⟨Z3455,(R Z6786 u80 80),Z3455,Z3455⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4915 u20 20) u84 84),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5374 u90 90) u106 106),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2668,(R Z6082 u40 40),Z2668,Z2668⟩,⟨Z3675,Z6979,Z3675,Z3675⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5066 u20 20) u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1856,(R (R Z5476 u91 91) u107 107),Z1856,Z1856⟩,⟨(R u57 Z2936 57),(R Z6340 u80 80),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3875,(R Z7255 u28 28),Z3875,Z3875⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5146 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u57 Z2093 57),(R Z5643 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3198 126),(R Z6562 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨(R (R Z4335 u91 91) u107 107),(R Z7626 u40 40),(R (R Z4335 u91 91) u107 107),(R (R Z4335 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨Z267,(R Z4785 u90 90),Z267,Z267⟩,⟨(R Z1363 u28 28),Z5287,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2525 57),(R Z5843 u117 117),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3519,Z6849,Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z541 u67 67) u79 79) u107 107),(R Z4950 u90 90),(R (R (R Z541 u67 67) u79 79) u107 107),(R (R (R Z541 u67 67) u79 79) u107 107)⟩,⟨(R u65 Z1704 65),(R Z5395 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6132 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3739,Z7045,Z3739,Z3739⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1888,(R Z5512 u107 107),Z1888,Z1888⟩,⟨(R u121 Z2957 121),Z6400,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4011 u106 106),(R Z7348 u40 40),(R Z4011 u106 106),(R Z4011 u106 106)⟩⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R Z5167 u20 20) u84 84),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R Z2213 u44 44),(R Z5703 u117 117),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3302 126),Z6632,(R u126 Z3302 126),(R u126 Z3302 126)⟩,⟨Z4439,(R Z7727 u44 44),Z4439,Z4439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4599 u107 107),(R (R Z7761 u28 28) u40 40),(R u65 Z33 65)⟩,⟨Z1115,(R Z5208 u91 91),Z1115,Z1115⟩,⟨Z2342,Z5741,Z2342,Z2342⟩,⟨Z3357,(R Z6682 u40 40),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z342 7),Z4851,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1495 u94 94),(R (R Z5322 u90 90) u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2610,Z5986,Z2610,Z2610⟩,⟨Z3594,Z6887,Z3594,Z3594⟩⟩,⟨⟨Z592,Z5004,Z592,Z592⟩,⟨(R Z1760 u106 106),(R Z5435 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u62 Z2789 62),(R Z6216 u40 40),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3803,(R Z7134 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1962,(R Z5589 u107 107),Z1962,Z1962⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6450,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,⟨(R (R Z4139 u20 20) u84 84),(R Z7466 u80 80),(R (R Z4139 u20 20) u84 84),(R (R Z4139 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4736 u91 91),(R (R Z7808 u40 40) u44 44),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),Z5236,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u63 Z2411 63),(R (R Z5775 u106 106) u117 117),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3425,(R Z6733 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z431 65),(R Z4885 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R Z5356 u90 90),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨Z2646,Z6024,Z2646,Z2646⟩,⟨Z3644,Z6923,Z3644,Z3644⟩⟩,⟨⟨Z644,Z5042,Z644,Z644⟩,⟨Z1828,(R (R Z5460 u91 91) u117 117),Z1828,Z1828⟩,⟨(R u63 Z2843 63),Z6284,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3854,(R Z7211 u44 44),Z3854,Z3854⟩⟩,⟨⟨Z884,(R (R Z5131 u20 20) u84 84),Z884,Z884⟩,⟨(R u103 (R u71 Z2021 71) 103),(R Z5620 u107 107),(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨Z3115,(R Z6520 u44 44),Z3115,Z3115⟩,⟨(R Z4271 u90 90),(R Z7578 u28 28),(R Z4271 u90 90),(R Z4271 u90 90)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z4759 u20 20) u84 84) u107 107),(R Z7847 u40 40),(R Z166 u20 20)⟩,⟨(R u57 Z1248 57),(R Z5270 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2503 u80 80),(R (R Z5812 u107 107) u117 117),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3470,Z6804,Z3470,Z3470⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4921 u90 90),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u1 Z1663 1),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2678 56),Z6094,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3710,(R Z6993 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z683,(R (R Z5071 u20 20) u84 84),Z683,Z683⟩,⟨Z1860,(R Z5482 u91 91),Z1860,Z1860⟩,⟨(R u57 Z2945 57),Z6356,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3879,(R Z7268 u44 44),Z3879,Z3879⟩⟩,⟨⟨(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R (R Z5151 u20 20) u84 84) u106 106),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91)⟩,⟨(R u121 Z2126 121),(R (R Z5668 u106 106) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),(R Z6588 u44 44),(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨Z4371,Z7665,Z4371,Z4371⟩⟩⟩,⟨⟨⟨Z290,(R Z4797 u90 90),Z290,Z290⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z5293,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u121 Z2547 121),(R Z5864 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3545,(R Z6859 u44 44),Z3545,Z3545⟩⟩,⟨⟨Z546,(R (R Z4957 u91 91) u107 107),Z546,Z546⟩,⟨Z1720,(R Z5403 u90 90),Z1720,Z1720⟩,⟨Z2731,(R Z6150 u40 40),Z2731,Z2731⟩,⟨Z3759,(R Z7058 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5090 u20 20) u84 84) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u103 Z1899 103),(R Z5517 u117 117),(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨(R u121 Z2961 121),(R Z6409 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4051 u20 20) u84 84),(R Z7372 u40 40),(R (R Z4051 u20 20) u84 84),(R (R Z4051 u20 20) u84 84)⟩⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R Z5173 u20 20) u84 84),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z2288,(R Z5712 u106 106),Z2288,Z2288⟩,⟨Z3317,(R Z6640 u44 44),Z3317,Z3317⟩,⟨Z4483,(R (R Z7736 u28 28) u40 40),Z4483,Z4483⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4527,(R (R Z7744 u28 28) u44 44),(R u1 Z13 1)⟩,⟨Z1083,(R (R Z5181 u20 20) u84 84),Z1083,Z1083⟩,⟨(R Z2294 u106 106),(R Z5719 u107 107),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3323,Z6652,Z3323,Z3323⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4806 u91 91),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1447,Z5301,Z1447,Z1447⟩,⟨Z2566,(R Z5934 u40 40),Z2566,Z2566⟩,⟨Z3564,Z6872,Z3564,Z3564⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4962 u91 91) u117 117),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1732,(R Z5420 u91 91),Z1732,Z1732⟩,⟨(R Z2741 u61 61),Z6164,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3775,(R Z7080 u80 80),Z3775,Z3775⟩⟩,⟨⟨Z774,(R (R (R Z5095 u20 20) u84 84) u91 91),Z774,Z774⟩,⟨Z1930,(R Z5545 u106 106),Z1930,Z1930⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6424,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z4071,(R (R Z7413 u28 28) u80 80),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4635 u117 117),(R Z7766 u28 28),(R u1 Z38 1)⟩,⟨(R Z1126 u94 94),(R (R Z5213 u91 91) u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u126 Z2377 126),(R (R Z5754 u106 106) u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3382,(R Z6694 u44 44),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z398 1),(R Z4866 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,(R Z5332 u90 90),Z1553,Z1553⟩,⟨Z2619,Z5998,Z2619,Z2619⟩,⟨Z3613,Z6892,Z3613,Z3613⟩⟩,⟨⟨(R Z597 u80 80),(R Z5016 u106 106),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1773,(R Z5441 u91 91),Z1773,Z1773⟩,⟨(R u126 Z2818 126),Z6232,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3823,Z7150,Z3823,Z3823⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1971,Z5601,Z1971,Z1971⟩,⟨(R u57 Z3034 57),(R Z6476 u40 40),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R (R Z4175 u20 20) u84 84) u117 117),(R (R Z7484 u44 44) u80 80),(R (R (R Z4175 u20 20) u84 84) u117 117),(R (R (R Z4175 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4746,Z7817,(R u65 Z71 65)⟩,⟨(R u56 Z1197 56),Z5245,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2454,(R Z5790 u107 107),Z2454,Z2454⟩,⟨Z3439,(R Z6754 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z456,(R (R (R Z4906 u20 20) u84 84) u91 91),Z456,Z456⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5365 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2661,Z6048,Z2661,Z2661⟩,⟨Z3653,Z6931,Z3653,Z3653⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z5059 u20 20) u84 84),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1848,(R (R Z5467 u91 91) u106 106),Z1848,Z1848⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z6308 u80 80),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,⟨Z3862,(R Z7238 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5138 u20 20) u84 84) u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u103 Z2061 103),Z5627,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z3121,(R Z6548 u28 28),Z3121,Z3121⟩,⟨(R Z4305 u90 90),(R (R Z7592 u28 28) u40 40),(R Z4305 u90 90),(R Z4305 u90 90)⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u84 84),(R (R (R Z4764 u20 20) u84 84) u117 117),(R (R (R Z192 u67 67) u72 72) u84 84),(R (R (R Z192 u67 67) u72 72) u84 84)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5277 u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2509 57),Z5823,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3491,(R Z6840 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z503,(R Z4938 u90 90),Z503,Z503⟩,⟨(R u65 Z1692 65),(R (R Z5385 u90 90) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2700,(R Z6112 u80 80),Z2700,Z2700⟩,⟨Z3718,Z7003,Z3718,Z3718⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R (R Z5077 u20 20) u84 84) u90 90),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1865,(R Z5492 u91 91),Z1865,Z1865⟩,⟨(R u121 Z2950 121),Z6372,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3884,(R Z7285 u40 40),Z3884,Z3884⟩⟩,⟨⟨Z1024,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1024,Z1024⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5683 u117 117),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u63 Z3229 63),Z6600,(R u63 Z3229 63),(R u63 Z3229 63)⟩,⟨Z4391,(R (R Z7693 u28 28) u44 44),Z4391,Z4391⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4559 u106 106),(R (R Z7750 u28 28) u44 44),(R u1 Z17 1)⟩,⟨(R Z1101 u30 30),(R Z5197 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2310,Z5726,Z2310,Z2310⟩,⟨Z3335,(R Z6660 u44 44),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z305 7),(R Z4828 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5314 u90 90) u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2585,Z5960,Z2585,Z2585⟩,⟨Z3570,(R Z6878 u44 44),Z3570,Z3570⟩⟩,⟨⟨Z576,Z4971,Z576,Z576⟩,⟨Z1741,(R Z5425 u91 91),Z1741,Z1741⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6184,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3782,(R Z7103 u44 44),Z3782,Z3782⟩⟩,⟨⟨Z781,(R (R (R Z5100 u20 20) u84 84) u91 91),Z781,Z781⟩,⟨(R (R Z1948 u40 40) u46 46),Z5560,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6434 u44 44),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4087 u107 107),(R (R Z7445 u28 28) u80 80),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4659 u117 117),Z7780,(R u1 Z43 1)⟩,⟨(R u7 Z1135 7),(R Z5217 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u126 Z2390 126),(R Z5761 u106 106),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3388,Z6708,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4872 u107 107) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u63 Z1562 63),(R Z5345 u90 90),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2629,Z6008,Z2629,Z2629⟩,⟨Z3617,(R Z6896 u40 40),Z3617,Z3617⟩⟩,⟨⟨Z620,(R Z5024 u107 107),Z620,Z620⟩,⟨(R Z1790 u39 39),(R Z5447 u91 91),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6248,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3829,(R Z7165 u40 40),Z3829,Z3829⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5122 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u103 (R u71 Z2007 71) 103),(R (R Z5608 u106 106) u107 107),(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6493 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,⟨Z4203,Z7520,Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4752 u20 20) u84 84) u90 90),(R Z7828 u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R Z5258 u106 106),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R Z5796 u107 107),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3449,(R Z6774 u40 40),Z3449,Z3449⟩⟩,⟨⟨Z462,(R (R (R Z4912 u20 20) u84 84) u107 107),Z462,Z462⟩,⟨Z1641,(R (R Z5369 u90 90) u117 117),Z1641,Z1641⟩,⟨Z2665,Z6068,Z2665,Z2665⟩,⟨Z3663,(R Z6961 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z657,(R (R (R Z5063 u20 20) u84 84) u106 106),Z657,Z657⟩,⟨Z1852,(R (R Z5473 u91 91) u107 107),Z1852,Z1852⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R Z6332 u40 40) u80 80),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,⟨Z3868,(R (R Z7252 u28 28) u40 40),Z3868,Z3868⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5142 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u57 Z2086 57),Z5633,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z6554 u28 28) u44 44),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩,⟨(R Z4325 u91 91),(R Z7596 u28 28),(R Z4325 u91 91),(R Z4325 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4776,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1355,(R Z5283 u107 107),Z1355,Z1355⟩,⟨(R u57 Z2518 57),(R Z5833 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3501,(R Z6846 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z518,(R Z4946 u90 90),Z518,Z518⟩,⟨(R u65 Z1700 65),(R Z5391 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6124,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3735,(R Z7031 u44 44),Z3735,Z3735⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1870,(R (R Z5504 u91 91) u117 117),Z1870,Z1870⟩,⟨(R u121 Z2954 121),(R Z6384 u40 40),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3983,(R (R Z7303 u44 44) u80 80),Z3983,Z3983⟩⟩,⟨⟨Z1047,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1047,Z1047⟩,⟨Z2207,Z5696,Z2207,Z2207⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6622,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨(R Z4431 u106 106),Z7703,(R Z4431 u106 106),(R Z4431 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4575 u106 106) u117 117),(R (R Z7754 u28 28) u40 40),(R u65 Z23 65)⟩,⟨Z1108,(R Z5202 u90 90),Z1108,Z1108⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5734 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3352,(R (R Z6676 u40 40) u44 44),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z337 7),Z4843,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1485,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1485,Z1485⟩,⟨Z2602,Z5974,Z2602,Z2602⟩,⟨Z3589,Z6884,Z3589,Z3589⟩⟩,⟨⟨Z586,Z4983,Z586,Z586⟩,⟨Z1754,(R Z5432 u91 91),Z1754,Z1754⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6200,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3787,(R Z7130 u28 28),Z3787,Z3787⟩⟩,⟨⟨Z811,(R (R Z5107 u20 20) u84 84),Z811,Z811⟩,⟨Z1957,(R Z5573 u117 117),Z1957,Z1957⟩,⟨(R u57 Z3020 57),Z6444,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4123 u20 20) u84 84),(R (R Z7451 u28 28) u80 80),(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4701,(R Z7799 u44 44),(R u65 Z63 65)⟩,⟨(R u7 Z1143 7),Z5227,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u63 Z2404 63),(R Z5766 u106 106),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3417,Z6713,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z427 65),(R Z4879 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1574,(R (R Z5353 u90 90) u106 106),Z1574,Z1574⟩,⟨Z2635,(R Z6016 u44 44),Z2635,Z2635⟩,⟨Z3632,Z6900,Z3632,Z3632⟩⟩,⟨⟨Z631,(R Z5032 u117 117),Z631,Z631⟩,⟨Z1818,(R Z5457 u91 91),Z1818,Z1818⟩,⟨(R u63 Z2836 63),Z6268,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3835,(R (R Z7197 u40 40) u80 80),Z3835,Z3835⟩⟩,⟨⟨Z869,(R (R (R Z5128 u20 20) u84 84) u106 106),Z869,Z869⟩,⟨(R u103 (R u71 Z2016 71) 103),(R Z5615 u106 106),(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨Z3105,(R Z6514 u40 40),Z3105,Z3105⟩,⟨(R Z4259 u90 90),(R Z7561 u44 44),(R Z4259 u90 90),(R Z4259 u90 90)⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4756 u20 20) u84 84),(R (R Z7844 u40 40) u44 44),Z163⟩,⟨(R u57 Z1239 57),Z5266,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2497,(R (R Z5803 u107 107) u117 117),Z2497,Z2497⟩,⟨Z3456,(R (R Z6788 u40 40) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R Z488 u106 106),(R (R Z4916 u20 20) u84 84),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5375 u90 90) u106 106),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u56 Z2671 56),(R Z6084 u40 40),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3677,Z6981,Z3677,Z3677⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5067 u20 20) u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1857,(R (R (R Z5477 u91 91) u107 107) u117 117),Z1857,Z1857⟩,⟨(R u57 Z2939 57),(R Z6342 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3876,(R Z7256 u28 28),Z3876,Z3876⟩⟩,⟨⟨(R Z940 u20 20),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u57 Z2095 57),(R Z5648 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3200 126),Z6576,(R u126 Z3200 126),(R u126 Z3200 126)⟩,⟨(R Z4339 u91 91),(R Z7627 u44 44),(R Z4339 u91 91),(R Z4339 u91 91)⟩⟩⟩,⟨⟨⟨Z268,(R Z4793 u90 90),Z268,Z268⟩,⟨(R Z1364 u28 28),(R Z5288 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2535 121),(R Z5848 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3530,(R Z6852 u44 44),Z3530,Z3530⟩⟩,⟨⟨(R (R (R Z543 u67 67) u91 91) u107 107),(R Z4952 u91 91),(R (R (R Z543 u67 67) u91 91) u107 107),(R (R (R Z543 u67 67) u91 91) u107 107)⟩,⟨Z1706,(R Z5398 u90 90),Z1706,Z1706⟩,⟨Z2722,Z6136,Z2722,Z2722⟩,⟨Z3741,(R Z7048 u40 40),Z3741,Z3741⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1893 u39 39),Z5513,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u121 Z2958 121),Z6404,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4015 u107 107),(R Z7353 u28 28),(R Z4015 u107 107),(R Z4015 u107 107)⟩⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z5168 u20 20) u84 84) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2285,(R (R Z5708 u106 106) u107 107),Z2285,Z2285⟩,⟨(R u126 Z3303 126),(R Z6634 u40 40),(R u126 Z3303 126),(R u126 Z3303 126)⟩,⟨Z4443,(R Z7729 u44 44),Z4443,Z4443⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4607 u107 107) u117 117),(R (R Z7762 u28 28) u40 40),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1118,(R Z5209 u91 91),Z1118,Z1118⟩,⟨Z2344,(R Z5743 u117 117),Z2344,Z2344⟩,⟨Z3372,(R Z6684 u40 40),Z3372,Z3372⟩⟩,⟨⟨Z387,(R Z4860 u106 106),Z387,Z387⟩,⟨(R Z1496 u94 94),(R (R (R Z5323 u90 90) u91 91) u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2611,Z5988,Z2611,Z2611⟩,⟨Z3595,Z6888,Z3595,Z3595⟩⟩,⟨⟨(R Z593 u80 80),Z5007,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R Z1762 u106 106),(R Z5436 u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u62 Z2790 62),(R Z6218 u44 44),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3805,(R Z7135 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5113 u20 20) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1963,Z5590,Z1963,Z1963⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6452,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,⟨(R (R Z4145 u20 20) u84 84),(R Z7472 u80 80),(R (R Z4145 u20 20) u84 84),(R (R Z4145 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4737,(R Z7809 u40 40),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),(R Z5237 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u63 Z2413 63),(R Z5777 u106 106),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3427,(R Z6738 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z440,Z4887,Z440,Z440⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),(R Z5357 u90 90),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127)⟩,⟨Z2647,Z6028,Z2647,Z2647⟩,⟨Z3645,Z6926,Z3645,Z3645⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5043 u117 117),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1834,(R Z5462 u91 91),Z1834,Z1834⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6288,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3858,Z7213,Z3858,Z3858⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5132 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u103 (R u71 Z2022 71) 103),(R (R Z5621 u107 107) u117 117),(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨Z3117,Z6524,Z3117,Z3117⟩,⟨(R (R Z4275 u90 90) u106 106),(R Z7588 u28 28),(R (R Z4275 u90 90) u106 106),(R (R Z4275 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),(R (R Z4760 u20 20) u84 84),(R Z7848 u40 40),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨(R u57 Z1250 57),(R Z5271 u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2504 u80 80),Z5817,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3471,(R Z6808 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4927 u106 106),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R u1 Z1666 1),(R (R Z5380 u90 90) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2683 56),Z6100,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3712,(R Z6994 u28 28),Z3712,Z3712⟩⟩,⟨⟨Z685,(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),Z685,Z685⟩,⟨Z1861,(R Z5483 u91 91),Z1861,Z1861⟩,⟨(R u57 Z2946 57),Z6358,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3880,Z7270,Z3880,Z3880⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z5152 u20 20) u84 84) u106 106),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u121 Z2128 121),(R Z5670 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),Z6592,(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨Z4375,Z7671,Z4375,Z4375⟩⟩⟩,⟨⟨⟨Z291,(R Z4800 u91 91),Z291,Z291⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5294 u117 117),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u121 Z2548 121),Z5878,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3546,Z6861,Z3546,Z3546⟩⟩,⟨⟨Z547,(R Z4958 u91 91),Z547,Z547⟩,⟨Z1723,(R (R Z5404 u90 90) u117 117),Z1723,Z1723⟩,⟨Z2732,(R Z6152 u40 40),Z2732,Z2732⟩,⟨Z3760,(R Z7064 u44 44),Z3760,Z3760⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5091 u20 20) u84 84) u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1902,Z5519,Z1902,Z1902⟩,⟨(R u121 Z2962 121),(R Z6410 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4055,(R Z7383 u40 40),Z4055,Z4055⟩⟩,⟨⟨Z1076,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1076,Z1076⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R Z5713 u106 106) u117 117),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3318,Z6644,Z3318,Z3318⟩,⟨Z4487,(R Z7738 u28 28),Z4487,Z4487⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30023 ok30023)
