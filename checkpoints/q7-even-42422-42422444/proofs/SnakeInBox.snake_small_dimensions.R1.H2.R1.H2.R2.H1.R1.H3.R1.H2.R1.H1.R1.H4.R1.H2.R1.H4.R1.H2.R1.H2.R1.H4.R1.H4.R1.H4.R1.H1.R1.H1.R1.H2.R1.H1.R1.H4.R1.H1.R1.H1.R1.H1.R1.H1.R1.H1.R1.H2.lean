import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s29606 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080949679992307723) (lf 130854232637520) (lf 90117)) (node (lf 88859811120685952419553286) (lf 131948912394280) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 62127843434569) (lf 15435907174) (lf 62127843434569) (lf 62127843434569)) (node (lf 679987) (lf 855768600991186956) (lf 679987) (lf 679987))) (node (node (lf 106507) (lf 12885426187) (lf 106507) (lf 106507)) (node (lf 91882494649641645491159056) (lf 8486529189186280128556) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 8120901705) (lf 1130534357481406472) (lf 8120901705) (lf 8120901705)) (node (lf 17249018049) (lf 6494019608349008805910) (lf 17249018049) (lf 17249018049))) (node (node (lf 46731190509587) (lf 774704900767809564) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362575901) (lf 13422362682) (lf 4362575901) (lf 4362575901)) (node (lf 15369789635) (lf 16846225440) (lf 15369789635) (lf 15369789635)) (node (lf 3326251) (lf 127553684242458) (lf 3326251) (lf 3326251))) (node (node (lf 85835946946058649289785356) (lf 8043744272225569259548) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 98531217821735768159698950) (lf 963875880487796800) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076604459) (lf 15570813045) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539301) (lf 891803991590617126) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1204359) (lf 136348502523944) (lf 1071978769856446558) (lf 1204359)) (node (lf 58827831861283) (lf 954857684640153644) (lf 58827831861283) (lf 58827831861283)) (node (lf 14430134467) (lf 1026937270387376212) (lf 14430134467) (lf 14430134467)) (node (lf 2023543) (lf 101164465651724) (lf 2023543) (lf 2023543))) (node (node (lf 702640716170477700) (lf 963880280748900424) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12282388643) (lf 8043645207327418089526) (lf 12282388643) (lf 12282388643)) (node (lf 9224371956933029609626) (lf 1130534357749841932) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3547567) (lf 8191237156723686408214) (lf 3547567) (lf 3547567))) (node (node (lf 14295474325) (lf 8855211860285916020764) (lf 14295474325) (lf 14295474325)) (node (lf 141300197695665) (lf 981901273039798330) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307497435301) (lf 138001058676774) (lf 130307497435301) (lf 130307497435301)) (node (lf 3506491) (lf 15570763808) (lf 3506491) (lf 3506491))) (node (node (lf 6375596055) (lf 11543085096) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964805) (lf 126457259802696) (lf 48933166964805) (lf 48933166964805)) (node (lf 1957999) (lf 138004682096728) (lf 1957999) (lf 1957999)) (node (lf 3539313) (lf 7305793452179133595690) (lf 3539313) (lf 3539313)))) (node (node (node (lf 2483134469) (lf 864791188308672523) (lf 1044946177512521798) (lf 2483134469)) (node (lf 90673421238059478307651620) (lf 8855301941074556616748) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 117112082825364) (lf 1117010363385987158) (lf 117112082825364) (lf 117112082825364)) (node (lf 16577650871) (lf 693635712381304852) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187857) (lf 16107044871) (lf 1187857) (lf 1187857)) (node (lf 105015777091735) (lf 12214681654) (lf 105015777091735) (lf 105015777091735)) (node (lf 778331) (lf 1130511268676403222) (lf 778331) (lf 778331)) (node (lf 3195157) (lf 84667764310042) (lf 3195157) (lf 3195157))) (node (node (lf 12416360585) (lf 1035913683047759900) (lf 12416360585) (lf 12416360585)) (node (lf 13624729795) (lf 1080989262411497530) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288199) (lf 1130525563669954602) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293511) (lf 1071967769371164704) (lf 3293511) (lf 3293511))) (node (node (lf 3422855203) (lf 954868679756480552) (lf 3422855203) (lf 3422855203)) (node (lf 127556839325832) (lf 981894677043822664) (lf 127556839325832) (lf 127556839325832)) (node (lf 132507192058063) (lf 1044926382142177288) (lf 132507192058063) (lf 132507192058063)) (node (lf 3416479) (lf 1071957878195994672) (lf 3416479) (lf 3416479)))) (node (node (node (lf 188423) (lf 109960491499578) (lf 1044957172897398858) (lf 188423)) (node (lf 1062946280693858444) (lf 7896161321232462676012) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 135804116066455) (lf 1117024657037197418) (lf 135804116066455) (lf 135804116066455)) (node (lf 893021) (lf 81369766690836) (lf 893021) (lf 893021))) (node (node (lf 1543675923) (lf 1080981567373705302) (lf 1543675923) (lf 1543675923)) (node (lf 16711622839) (lf 1026920777712959542) (lf 16711622839) (lf 16711622839)) (node (lf 6376071249) (lf 1130514567479771162) (lf 6376071249) (lf 6376071249)) (node (lf 3244321) (lf 909828290133966874) (lf 3244321) (lf 3244321))) (node (node (lf 85232590831888008332066826) (lf 8412616103305648078876) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907571875973) (lf 117660629778496) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835916005) (lf 138002266783818) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424599) (lf 90165859713060) (lf 3424599) (lf 3424599))) (node (node (lf 88255274378863047984037892) (lf 981901273039798312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6376005711) (lf 136353669906516) (lf 6376005711) (lf 6376005711)) (node (lf 141303419363505) (lf 891787498379329544) (lf 141303419363505) (lf 141303419363505)) (node (lf 774704907143184412) (lf 12752191576) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 548871) (lf 1116978478823964700) (lf 1071978769453793374) (lf 548871)) (node (lf 126455045701766) (lf 7084369473998944649260) (lf 126455045701766) (lf 126455045701766)) (node (lf 1728595) (lf 136355548954736) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 104463000141836) (lf 2023635) (lf 2023635))) (node (node (lf 1155211) (lf 963875879145439243) (lf 1155211) (lf 1155211)) (node (lf 132503030833297) (lf 1116987273641803820) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232909905947) (lf 137998104789004) (lf 52232909905947) (lf 52232909905947)) (node (lf 3187075) (lf 792716003158392854) (lf 3187075) (lf 3187075))) (node (node (lf 1243039678052057092) (lf 981870486713860124) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12886466742) (lf 109958276907066) (lf 12886466742) (lf 12886466742)) (node (lf 1035953273856082082) (lf 792723702222815268) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178801) (lf 747687700647411744) (lf 3178801) (lf 3178801))) (node (node (lf 121506572181645) (lf 981870487788011548) (lf 121506572181645) (lf 121506572181645)) (node (lf 118211393167559) (lf 981890278997311552) (lf 118211393167559) (lf 118211393167559)) (node (lf 13355929156955920744490) (lf 138001997496390) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3359083) (lf 1044957170481479718) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1335435) (lf 864785690750451723) (lf 1044943978355015748) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 1035922479140782124) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8043744303020015894674) (lf 9150621005030519259220) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147447) (lf 104463000600588) (lf 8121147447) (lf 8121147447))) (node (node (lf 647215) (lf 109960491778120) (lf 647215) (lf 647215)) (node (lf 12416491669) (lf 109963377180726) (lf 12416491669) (lf 12416491669)) (node (lf 761947) (lf 138001461182484) (lf 761947) (lf 761947)) (node (lf 3260681) (lf 82469278318614) (lf 3260681) (lf 3260681))) (node (node (lf 10256777031044682629126) (lf 7379517370382741323804) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 140750441873584) (lf 1117009263874179130) (lf 140750441873584) (lf 140750441873584)) (node (lf 1062975421309026468) (lf 137999850012710) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3408193) (lf 12751405088) (lf 3408193) (lf 3408193))) (node (node (lf 12819095703) (lf 1026915279751708712) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964745) (lf 7896161336625625464904) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856929839) (lf 666607517010395144) (lf 62129856929839) (lf 62129856929839)) (node (lf 3252619) (lf 909820588586516522) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9463472261) (lf 12214951990) (lf 127556637032518) (lf 9463472261)) (node (lf 90673421238059478307602444) (lf 7896107278036934131756) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232775721031) (lf 9150612001129799385178) (lf 52232775721031) (lf 52232775721031)) (node (lf 206716307161204) (lf 738671708118220820) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 5435957261) (lf 16644104312) (lf 5435957261) (lf 5435957261)) (node (lf 105015642742935) (lf 8043735279319965663286) (lf 105015642742935) (lf 105015642742935)) (node (lf 778271) (lf 1130525562327777302) (lf 778271) (lf 778271)) (node (lf 3211543) (lf 828755800259641370) (lf 3211543) (lf 3211543))) (node (node (lf 101165137297544) (lf 7379562406379015110684) (lf 101165137297544) (lf 101165137297544)) (node (lf 15235375299) (lf 1117019159478976570) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 138001058758704) (lf 131407143526567) (lf 131407143526567)) (node (lf 3260747) (lf 122052099637280) (lf 3260747) (lf 3260747))) (node (node (lf 11476967587) (lf 105560230330408) (lf 11476967587) (lf 11476967587)) (node (lf 12175256455500754599946) (lf 8855464086054305038408) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131957436235982) (lf 882806691161735176) (lf 131957436235982) (lf 131957436235982)) (node (lf 3539325) (lf 891809489148756016) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1237127) (lf 119856096297018) (lf 130849266401360) (lf 1237127)) (node (lf 3154468903) (lf 954857686116761644) (lf 3154468903) (lf 3154468903)) (node (lf 1108003719927611542) (lf 1130485978969063432) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2105595) (lf 693636811356061718) (lf 2105595) (lf 2105595))) (node (node (lf 5570256915) (lf 1080983766665396314) (lf 5570256915) (lf 5570256915)) (node (lf 16711688377) (lf 1116992771199942710) (lf 16711688377) (lf 16711688377)) (node (lf 5973352481) (lf 138004279803930) (lf 5973352481) (lf 5973352481)) (node (lf 3162407) (lf 104463940124698) (lf 3162407) (lf 3162407))) (node (node (lf 8043492070650799079562) (lf 117658213859356) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1026930679425286276) (lf 12885770304) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835915977) (lf 138003608961118) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440987) (lf 1044928583178731558) (lf 3440987) (lf 3440987))) (node (node (lf 11611185285) (lf 1026938369496236072) (lf 11611185285) (lf 11611185285)) (node (lf 7449731147) (lf 14362165334) (lf 7449731147) (lf 7449731147)) (node (lf 9445818464107210014896) (lf 999873890375827464) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 864776894657298443) (lf 891820490707484740) (lf 864776894657298443) (lf 864776894657298443))))) (node (node (node (node (lf 548883) (lf 1105960) (lf 127556637933638) (lf 548883)) (node (lf 22542605918217) (lf 7896026213243641315372) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107619411) (lf 963886875604074580) (lf 6107619411) (lf 6107619411)) (node (lf 2056371) (lf 1044925282898968588) (lf 2056371) (lf 2056371))) (node (node (lf 1155085) (lf 1026926274868150283) (lf 1155085) (lf 1155085)) (node (lf 131953275011216) (lf 12214288438) (lf 131953275011216) (lf 131953275011216)) (node (lf 12765570287405265141786) (lf 792710508083281932) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3252619) (lf 891813891356016662) (lf 3252619) (lf 3252619))) (node (node (lf 117108525670547) (lf 7084324429206577840156) (lf 117108525670547) (lf 117108525670547)) (node (lf 1581121) (lf 14362001466) (lf 1581121) (lf 1581121)) (node (lf 13134604257418382426148) (lf 1130511269615927332) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3359031) (lf 101166210138144) (lf 3359031) (lf 3359031))) (node (node (lf 990878240020267148) (lf 8855464061865049227292) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127008023109831) (lf 1035933474525855808) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742821) (lf 1130534361642156102) (lf 7315742821) (lf 7315742821)) (node (lf 3539307) (lf 792726998811541546) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1597603) (lf 11543863340) (lf 999906875724660804) (lf 1597603)) (node (lf 11476942986) (lf 7379562415175108132908) (lf 11476942986) (lf 11476942986)) (node (lf 48933972254741) (lf 8412697199984778100822) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798679) (lf 8781541968785162420236) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302673) (lf 14228185172) (lf 1302673) (lf 1302673)) (node (lf 11946721428) (lf 8412616117599299239990) (lf 11946721428) (lf 11946721428)) (node (lf 761885) (lf 1130488178931875862) (lf 761885) (lf 761885)) (node (lf 3244301) (lf 127553415872534) (lf 3244301) (lf 3244301))) (node (node (lf 14429642899) (lf 9150404801462079504412) (lf 14429642899) (lf 14429642899)) (node (lf 5570601027) (lf 1080981565829988410) (lf 5570601027) (lf 5570601027)) (node (lf 61029808136231) (lf 1130534359494672422) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522881) (lf 107757508788256) (lf 3522881) (lf 3522881))) (node (node (lf 2214846493) (lf 1116992771199516712) (lf 2214846493) (lf 2214846493)) (node (lf 48933703852041) (lf 8855392028460266979400) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584210991) (lf 792708304429383688) (lf 7584210991) (lf 7584210991)) (node (lf 3449251) (lf 1044957170749915178) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000375941) (lf 1026920777309929483) (lf 1071965570348023878) (lf 10000375941)) (node (lf 130303739125925) (lf 116559775957036) (lf 130303739125925) (lf 130303739125925)) (node (lf 52232641372183) (lf 1117012562409242714) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303956299961) (lf 101165002522644) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 3288604689) (lf 963886877818667092) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651925142) (lf 9150539923744552026166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1004422578034032798) (lf 1130493676758532122) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3326231) (lf 765696604954247194) (lf 3326231) (lf 3326231))) (node (node (lf 50029859676187) (lf 8043645193033766928412) (lf 50029859676187) (lf 50029859676187)) (node (lf 55531042054213) (lf 109964048269376) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805189808295) (lf 1130514568956166192) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244369) (lf 1044926384021225508) (lf 3244369) (lf 3244369))) (node (node (lf 12013854883) (lf 1117002666804314152) (lf 12013854883) (lf 12013854883)) (node (lf 120410416439491) (lf 1080973869248757832) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856716849) (lf 127555697967112) (lf 62129856716849) (lf 62129856716849)) (node (lf 3441023) (lf 1071953475720052784) (lf 3441023) (lf 3441023)))) (node (node (node (lf 9740061023700435124228) (lf 131950724382778) (lf 130857453863000) (lf 9740061023700435124228)) (node (lf 35737416622121) (lf 8412679162496524402732) (lf 35737416622121) (lf 35737416622121)) (node (lf 48934106603593) (lf 1130494775062216712) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105565) (lf 792716001010778134) (lf 2105565) (lf 2105565))) (node (node (lf 14161191059) (lf 1117018060974129252) (lf 14161191059) (lf 14161191059)) (node (lf 1414163272303001626) (lf 954868679756480570) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 1585318751787155488) (lf 138000118136864) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3309863) (lf 882790194729222170) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 10469851164) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 8043735284817523802176) (lf 1630279) (lf 1630279)) (node (lf 136905372803273) (lf 138004682702958) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408225) (lf 101166210547750) (lf 3408225) (lf 3408225))) (node (node (lf 1026915284114751620) (lf 119853881704488) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893198023) (lf 126458467762266) (lf 13893198023) (lf 13893198023)) (node (lf 1153054011597586608) (lf 1044957168468213768) (lf 1153054011597586608) (lf 1153054011597586608)) (node (lf 954848892238331932) (lf 108863999836230) (lf 954848892238331932) (lf 954848892238331932))))) (node (node (node (node (lf 1138821) (lf 119852807553035) (lf 15570813008) (lf 1138821)) (node (lf 1333091880732491784) (lf 9150404810258172526636) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14698586323) (lf 8486484175180238897236) (lf 14698586323) (lf 14698586323)) (node (lf 1126035161941164210) (lf 1044928581433901068) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 9887652997286160605194) (lf 1116998270033264704) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3959840787) (lf 100062672142390) (lf 3959840787) (lf 3959840787)) (node (lf 122610245066907) (lf 1130512367516958732) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326211) (lf 882809990636142614) (lf 3326211) (lf 3326211))) (node (node (lf 1220741) (lf 8043555121041219354652) (lf 1220741) (lf 1220741)) (node (lf 1441187618913386528) (lf 868410) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 128108474425509) (lf 138004279885860) (lf 128108474425509) (lf 128108474425509)) (node (lf 3359035) (lf 1071953475719790624) (lf 3359035) (lf 3359035))) (node (node (lf 2214846487) (lf 819749693805658152) (lf 2214846487) (lf 2214846487)) (node (lf 8486466157489772093574) (lf 116561655005256) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7315693613) (lf 16845045840) (lf 7315693613) (lf 7315693613)) (node (lf 3408241) (lf 999900283755282474) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1409359877) (lf 94567328989228) (lf 127556502880324) (lf 1409359877)) (node (lf 26941055131661) (lf 8043645201829859950636) (lf 26941055131661) (lf 26941055131661)) (node (lf 117112149942421) (lf 8855464093750886432854) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130775) (lf 127552744783884) (lf 16712130775) (lf 16712130775))) (node (node (lf 1302663) (lf 15301959780) (lf 1302663) (lf 1302663)) (node (lf 1396180759362289702) (lf 116560447045686) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 14832803997) (lf 1130496975025029142) (lf 14832803997) (lf 14832803997)) (node (lf 3260687) (lf 765696601867157530) (lf 3260687) (lf 3260687))) (node (node (lf 7896026205551422750854) (lf 954848888547131420) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 13356277955) (lf 119853881704506) (lf 13356277955) (lf 13356277955)) (node (lf 128108608643271) (lf 1130511270018580522) (lf 128108608643271) (lf 128108608643271)) (node (lf 3162439) (lf 108857557303328) (lf 3162439) (lf 3162439))) (node (node (lf 10625612834976808796176) (lf 7114014760) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 128106595131529) (lf 963880278534307912) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960495) (lf 127552475889672) (lf 7449960495) (lf 7449960495)) (node (lf 3187075) (lf 101166881570864) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 1080963975456096310) (lf 127556905467978) (lf 13221666949)) (node (lf 792728653582860428) (lf 126455380754476) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 118211661586583) (lf 9150666049822886068324) (lf 118211661586583) (lf 118211661586583)) (node (lf 140754200477880) (lf 882786896731209748) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 11879456909) (lf 1117009264881107028) (lf 11879456909) (lf 11879456909)) (node (lf 1515703) (lf 8412697182392592056374) (lf 1515703) (lf 1515703)) (node (lf 1004422578034032798) (lf 138001058578458) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3277083) (lf 792718202181648410) (lf 3277083) (lf 3277083))) (node (node (lf 50029859659795) (lf 109961632350236) (lf 50029859659795) (lf 50029859659795)) (node (lf 125907571876035) (lf 8412616123096857378880) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076843046387410583718) (lf 138004279984176) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424597) (lf 104465954013220) (lf 3424597) (lf 3424597))) (node (node (lf 1351717) (lf 868392) (lf 1351717) (lf 1351717)) (node (lf 981897982089117834) (lf 125358553464916) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657386792661942320) (lf 7305793433487435923464) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 9329000455) (lf 107764891713604) (lf 9329000455) (lf 9329000455)))) (node (node (node (lf 13490004101) (lf 900825483422728203) (lf 13490004101) (lf 13490004101)) (node (lf 62126769446953) (lf 9150548925446248644652) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526426882121) (lf 137997836746760) (lf 66526426882121) (lf 66526426882121)) (node (lf 25636552814) (lf 999881586956828694) (lf 25636552814) (lf 25636552814))) (node (node (lf 12013756563) (lf 131948912394251) (lf 12013756563) (lf 12013756563)) (node (lf 4362575931) (lf 1035933474257109050) (lf 4362575931) (lf 4362575931)) (node (lf 7181475939) (lf 138001997414432) (lf 7181475939) (lf 7181475939)) (node (lf 3195179) (lf 8781541976481743814682) (lf 3195179) (lf 3195179))) (node (node (lf 33537051025429) (lf 8043735265026314502172) (lf 33537051025429) (lf 33537051025429)) (node (lf 98530627489893313900199942) (lf 9150539929242110165056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117024664621465800) (lf 138002266832970) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3375461) (lf 909831589474156582) (lf 3375461) (lf 3375461))) (node (node (lf 56628540153895) (lf 1117018059967332392) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040714439) (lf 126459138850916) (lf 16040714439) (lf 16040714439)) (node (lf 974947) (lf 675616915288408076) (lf 974947) (lf 974947)) (node (lf 1035913685262712860) (lf 999910180299456586) (lf 1035913685262712860) (lf 1035913685262712860)))))) (node (node (node (node (node (lf 155653) (lf 1080949681804935196) (lf 122058139484248) (lf 155653)) (node (lf 88859811120685952352403462) (lf 136347495776296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7583965257) (lf 136354877866086) (lf 7583965257) (lf 7583965257)) (node (lf 13651122103079349665842) (lf 693631313797922828) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 221195) (lf 12886040640) (lf 221195) (lf 221195)) (node (lf 91882494649641645356941328) (lf 1035922479409578028) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1794139) (lf 1130484879725854732) (lf 1794139) (lf 1794139)) (node (lf 17248952513) (lf 1044928582104989718) (lf 17248952513) (lf 17248952513))) (node (node (lf 46731190509573) (lf 85765799608348) (lf 46731190509573) (lf 46731190509573)) (node (lf 4094009373) (lf 954873077803057210) (lf 4094009373) (lf 4094009373)) (node (lf 15369789603) (lf 138004682096672) (lf 15369789603) (lf 15369789603)) (node (lf 3391789) (lf 1071941381092147226) (lf 3391789) (lf 3391789))) (node (node (lf 85837127663781805736280076) (lf 9150548916650155622428) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 113812943986883) (lf 8855401031261475225664) (lf 113812943986883) (lf 113812943986883)) (node (lf 13355938164705535475786) (lf 16846225598) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3359079) (lf 1044946175365038118) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1335431) (lf 136348770959400) (lf 130857454518382) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 963864884029112364) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430134419) (lf 9150611997831264501844) (lf 14430134419) (lf 14430134419)) (node (lf 991351) (lf 101164465717260) (lf 991351) (lf 991351))) (node (node (lf 774698310208405636) (lf 981894679258415176) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282388627) (lf 8486367065097252634678) (lf 12282388627) (lf 12282388627)) (node (lf 9224362949183415074970) (lf 1130488178797658132) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178761) (lf 891795194960723990) (lf 3178761) (lf 3178761))) (node (node (lf 14295408773) (lf 9150359765465805717532) (lf 14295408773) (lf 14295408773)) (node (lf 106115624272048) (lf 1026937269984591930) (lf 106115624272048) (lf 106115624272048)) (node (lf 1062977070778040516) (lf 138001461329958) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3522875) (lf 108864402407456) (lf 3522875) (lf 3522875))) (node (node (lf 10671579287) (lf 954857684640038952) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 13422641224) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929895) (lf 138004280361054) (lf 62129856929895) (lf 62129856929895)) (node (lf 3359091) (lf 891806190077001770) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630618117) (lf 900819990092513334) (lf 8781560015069509140550) (lf 4630618117)) (node (lf 90673421184014633310388236) (lf 9150449846254446313516) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 990909030104334484) (lf 9150666042126304673878) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1117028512710705334) (lf 104463537012756) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1140957193) (lf 16107233392) (lf 1140957193) (lf 1140957193)) (node (lf 101717107859607) (lf 131953610063926) (lf 101717107859607) (lf 101717107859607)) (node (lf 778327) (lf 1130512368188047382) (lf 778327) (lf 778327)) (node (lf 3227925) (lf 84668301180954) (lf 3227925) (lf 3227925))) (node (node (lf 101165137297544) (lf 85769020981276) (lf 101165137297544) (lf 101165137297544)) (node (lf 14161600707) (lf 1117018059967332410) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288167) (lf 138004279935018) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342663) (lf 122052099571744) (lf 3342663) (lf 3342663))) (node (node (lf 2886000675) (lf 963875879145439272) (lf 2886000675) (lf 2886000675)) (node (lf 127556839309448) (lf 8855419050058031251528) (lf 127556839309448) (lf 127556839309448)) (node (lf 16108085478) (lf 828759097586614280) (lf 16108085478) (lf 16108085478)) (node (lf 3441021) (lf 104465416519728) (lf 3441021) (lf 3441021)))) (node (node (node (lf 319495) (lf 475147) (lf 1071984268219891786) (lf 319495)) (node (lf 3288719403) (lf 8043735273822407524396) (lf 3288719403) (lf 3288719403)) (node (lf 1108007568553951430) (lf 137998776573974) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 892989) (lf 127553281589268) (lf 892989) (lf 892989))) (node (node (lf 1812111379) (lf 1117010364392734806) (lf 1812111379) (lf 1812111379)) (node (lf 1581241) (lf 8855464076158700388406) (lf 1581241) (lf 1581241)) (node (lf 6376071201) (lf 137999044706330) (lf 6376071201) (lf 6376071201)) (node (lf 3277089) (lf 101165405175834) (lf 3277089) (lf 3277089))) (node (node (lf 120407194837147) (lf 8855337961075482624028) (lf 120407194837147) (lf 120407194837147)) (node (lf 125908377182341) (lf 119859653066816) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108608659657) (lf 16845832272) (lf 128108608659657) (lf 128108608659657)) (node (lf 3490135) (lf 127554355331108) (lf 3490135) (lf 3490135))) (node (node (lf 11611185315) (lf 1026937269984591912) (lf 11611185315) (lf 11611185315)) (node (lf 7449747535) (lf 119861129461846) (lf 7449747535) (lf 7449747535)) (node (lf 132507057856689) (lf 891787498916200456) (lf 132507057856689) (lf 132507057856689)) (node (lf 819740897712504843) (lf 122058542874718) (lf 819740897712504843) (lf 819740897712504843))))) (node (node (node (node (lf 155659) (lf 3892641803) (lf 130857454469230) (lf 155659)) (node (lf 1035927981061849222) (lf 7379517379178834346028) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5839167571) (lf 8043744303011894837332) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 891789696731185164) (lf 2023603) (lf 2023603))) (node (node (lf 1269899) (lf 981890277923356683) (lf 1269899) (lf 1269899)) (node (lf 132504104607889) (lf 9150666019036560490540) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232909840411) (lf 1130493675819008012) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 792716003695263766) (lf 3195139) (lf 3195139))) (node (node (lf 1220755) (lf 1116978477548240924) (lf 1220755) (lf 1220755)) (node (lf 12886466718) (lf 1080973869248479290) (lf 12886466718) (lf 12886466718)) (node (lf 1876069) (lf 1130500274499485732) (lf 1876069) (lf 1876069)) (node (lf 3244337) (lf 792723697592205344) (lf 3244337) (lf 3244337))) (node (node (lf 86321998758028) (lf 8855419025868775440412) (lf 86321998758028) (lf 86321998758028)) (node (lf 127007486189767) (lf 8855419045659984740416) (lf 127007486189767) (lf 127007486189767)) (node (lf 13355938164155175485482) (lf 138001997561926) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3391851) (lf 1071984265803972646) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597579) (lf 900814492534374444) (lf 8781541999571487998020) (lf 1597579)) (node (lf 94569476931722) (lf 94565114003500) (lf 94569476931722) (lf 94569476931722)) (node (lf 1744981) (lf 1080980466318524500) (lf 1744981) (lf 1744981)) (node (lf 974951) (lf 127556100653068) (lf 974951) (lf 974951))) (node (node (lf 81605370723245044590002182) (lf 1080973870792310856) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12349489316) (lf 7822320307239519846454) (lf 12349489316) (lf 12349489316)) (node (lf 6241869909) (lf 1130512368053829652) (lf 6241869909) (lf 6241869909)) (node (lf 3293449) (lf 999881586957221910) (lf 3293449) (lf 3293449))) (node (node (lf 10256777044239291965446) (lf 100066027552796) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1597507) (lf 981902372551442490) (lf 1597507) (lf 1597507)) (node (lf 1062977070777794724) (lf 137999850078246) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3440961) (lf 122058542137376) (lf 3440961) (lf 3440961))) (node (node (lf 14966579351) (lf 1035922479140667432) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852101) (lf 8043735289215570313288) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584211047) (lf 666607517547266056) (lf 7584211047) (lf 7584211047)) (node (lf 3375481) (lf 93464394596394) (lf 3375481) (lf 3375481)))) (node (node (node (lf 10000343173) (lf 954863185889493046) (lf 1071965570347958342) (lf 10000343173)) (node (lf 97318390292645) (lf 8412616112101741101100) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232775720983) (lf 1035947768177016922) (lf 52232775720983) (lf 52232775720983)) (node (lf 1693419988264583256) (lf 747678907372978196) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214731785) (lf 16643981323) (lf 2214731785) (lf 2214731785)) (node (lf 135802505322663) (lf 8486457137089800208438) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376087639) (lf 138004279771158) (lf 6376087639) (lf 6376087639)) (node (lf 3227927) (lf 855777398023864346) (lf 3227927) (lf 3227927))) (node (node (lf 12349259912) (lf 105563585773596) (lf 12349259912) (lf 12349259912)) (node (lf 8338874188302428700867) (lf 131948912394298) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008828350631) (lf 104465416757296) (lf 127008828350631) (lf 127008828350631)) (node (lf 3293515) (lf 15569977376) (lf 3293515) (lf 3293515))) (node (node (lf 12013838499) (lf 1080969471201902632) (lf 12013838499) (lf 12013838499)) (node (lf 12175328513094792527882) (lf 9150611991234194735176) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040902862) (lf 891813890416492552) (lf 16040902862) (lf 16040902862)) (node (lf 3359103) (lf 8781541988576371720240) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1368199) (lf 125351036928011) (lf 1071978764487606352) (lf 1368199)) (node (lf 7449468971) (lf 8855392013067104190508) (lf 7449468971) (lf 7449468971)) (node (lf 1108007568553853078) (lf 1130488177992351752) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056429) (lf 693636811892932630) (lf 2056429) (lf 2056429))) (node (node (lf 10134659219) (lf 125351439925259) (lf 10134659219) (lf 10134659219)) (node (lf 33539064487979) (lf 9150666024534118629430) (lf 33539064487979) (lf 33539064487979)) (node (lf 1585318752055656528) (lf 1130534358689366042) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3211559) (lf 999903581216423962) (lf 3211559) (lf 3211559))) (node (node (lf 981871590655615114) (lf 119857237147676) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8412670170696942895236) (lf 131954281152576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136905372803301) (lf 15570763893) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490139) (lf 855780697364103206) (lf 3490139) (lf 3490139))) (node (node (lf 15369347237) (lf 1117010363385823272) (lf 15369347237) (lf 15369347237)) (node (lf 6375989319) (lf 131955757547606) (lf 6375989319) (lf 6375989319)) (node (lf 1085498367919587504) (lf 127552476282888) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 864776899690758172) (lf 107764488208452) (lf 864776899690758172) (lf 864776899690758172))))) (node (node (node (node (lf 548899) (lf 327691) (lf 999910180702109770) (lf 548899)) (node (lf 26940786663433) (lf 8043600165833586163756) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839151123) (lf 8855401042256591503444) (lf 5839151123) (lf 5839151123)) (node (lf 1859795) (lf 828755799320117260) (lf 1859795) (lf 1859795))) (node (node (lf 80999653353768227677749252) (lf 105560230330379) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131954281685136) (lf 954863182198292534) (lf 131954281685136) (lf 131954281685136)) (node (lf 122610379350219) (lf 1130500272888872972) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260675) (lf 101165136740374) (lf 3260675) (lf 3260675))) (node (node (lf 14295408787) (lf 7379472334386467536924) (lf 14295408787) (lf 14295408787)) (node (lf 35738221944865) (lf 14630469690) (lf 35738221944865) (lf 35738221944865)) (node (lf 13134604253569890156580) (lf 1130512369127571492) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3408183) (lf 127554489204768) (lf 3408183) (lf 3408183))) (node (node (lf 120956816359564) (lf 9150611967044938924060) (lf 120956816359564) (lf 120956816359564)) (node (lf 7896134315035445444742) (lf 1080969471202246720) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742765) (lf 138002265931850) (lf 7315742765) (lf 7315742765)) (node (lf 3285391) (lf 1044931881982099498) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 963864884028997643) (lf 127556502814788) (lf 7158066364012550996100)) (node (lf 1417261) (lf 105564659515436) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400632900) (lf 981902373625217110) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986798647) (lf 999876089399083020) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695889) (lf 14630469643) (lf 1695889) (lf 1695889)) (node (lf 12349374612) (lf 900819988146356278) (lf 12349374612) (lf 12349374612)) (node (lf 6241820701) (lf 137998775877654) (lf 6241820701) (lf 6241820701)) (node (lf 3162383) (lf 1071939182068957206) (lf 3162383) (lf 3162383))) (node (node (lf 14429708439) (lf 864776894657544220) (lf 14429708439) (lf 14429708439)) (node (lf 5033746499) (lf 1117010363385823290) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219142) (lf 1130500274902138922) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3547567) (lf 107758045659168) (lf 3547567) (lf 3547567))) (node (node (lf 35736342732817) (lf 475176) (lf 35736342732817) (lf 35736342732817)) (node (lf 128106595147973) (lf 9150539933640156676168) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960551) (lf 891787497707929608) (lf 7449960551) (lf 7449960551)) (node (lf 3473785) (lf 104465954111536) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11074117765) (lf 100062672109579) (lf 1071984267951456326) (lf 11074117765)) (node (lf 130303739125901) (lf 117659287601196) (lf 130303739125901) (lf 130303739125901)) (node (lf 103367511432038939215151174) (lf 9150666044325327929434) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956185273) (lf 127556100718612) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5436088337) (lf 981901276328181844) (lf 5436088337) (lf 5436088337)) (node (lf 9076626847213796245654) (lf 963870382929657910) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610177982622) (lf 1130494776270176282) (lf 122610177982622) (lf 122610177982622)) (node (lf 3162395) (lf 8191120065332397817882) (lf 3162395) (lf 3162395))) (node (node (lf 32437539397651) (lf 8412580074508629049372) (lf 32437539397651) (lf 32437539397651)) (node (lf 55531042021381) (lf 7822320312737077985344) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076870068535266394310) (lf 138000521101360) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342675) (lf 1044928583044513828) (lf 3342675) (lf 3342675))) (node (node (lf 15235080355) (lf 14227767336) (lf 15235080355) (lf 15235080355)) (node (lf 113263322349706) (lf 1117002666804592712) (lf 113263322349706) (lf 113263322349706)) (node (lf 62129722499121) (lf 104462732099592) (lf 62129722499121) (lf 62129722499121)) (node (lf 3473791) (lf 127555160703024) (lf 3473791) (lf 3473791)))) (node (node (node (lf 9740205138888510980100) (lf 136347495383051) (lf 1071984269562069086) (lf 9740205138888510980100)) (node (lf 35737416605737) (lf 8486466138791496826924) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426882133) (lf 1130496974085505032) (lf 66526426882133) (lf 66526426882133)) (node (lf 1941725) (lf 882787994900365334) (lf 1941725) (lf 1941725))) (node (node (lf 10403111059) (lf 126453166194790) (lf 10403111059) (lf 10403111059)) (node (lf 1414163272302936090) (lf 963875879145439290) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 1585317652275527712) (lf 138000520839200) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3408169) (lf 8781532969282489057306) (lf 3408169) (lf 3408169))) (node (node (lf 18143888236565) (lf 131951865233436) (lf 18143888236565) (lf 18143888236565)) (node (lf 47834058006599) (lf 8412670166292385923136) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117024664621465828) (lf 138001864179780) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440993) (lf 127555698212902) (lf 3440993) (lf 3440993))) (node (node (lf 1368103) (lf 1080983764853276712) (lf 1368103) (lf 1368103)) (node (lf 14966972619) (lf 14630600794) (lf 14966972619) (lf 14966972619)) (node (lf 958563) (lf 1071984263790706696) (lf 958563) (lf 958563)) (node (lf 963856091224653852) (lf 108863999901766) (lf 963856091224653852) (lf 963856091224653852))))) (node (node (node (node (lf 1204357) (lf 126453166161960) (lf 122058542137432) (lf 1204357)) (node (lf 1400875) (lf 864785690750566444) (lf 1400875) (lf 1400875)) (node (lf 14295916739) (lf 981901274113589332) (lf 14295916739) (lf 14295916739)) (node (lf 991349) (lf 1044931879968833548) (lf 991349) (lf 991349))) (node (node (lf 95118293082253) (lf 13422911560) (lf 95118293082253) (lf 95118293082253)) (node (lf 1499315) (lf 1080963973643714614) (lf 1499315) (lf 1499315)) (node (lf 122610245001371) (lf 1130514566540247052) (lf 122610245001371) (lf 122610245001371)) (node (lf 3449251) (lf 127556100734998) (lf 3449251) (lf 3449251))) (node (node (lf 14295408773) (lf 8412490002516081475612) (lf 14295408773) (lf 14295408773)) (node (lf 1441187618913386528) (lf 16107044922) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 125909316706469) (lf 1130534359360454692) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391803) (lf 12752191520) (lf 3391803) (lf 3391803))) (node (node (lf 6375612447) (lf 94561892663336) (lf 6375612447) (lf 6375612447)) (node (lf 8486466157489704943750) (lf 117661166649416) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177957) (lf 138003608223824) (lf 16175177957) (lf 16175177957)) (node (lf 3441009) (lf 127555698245674) (lf 3441009) (lf 3441009)))) (node (node (node (lf 2483101701) (lf 1080958477897957420) (lf 1071964470836396100) (lf 2483101701)) (node (lf 59926672416811) (lf 8412580083304722071596) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510330671253) (lf 1035945569153761366) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130743) (lf 1071933684510818316) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695879) (lf 15435874315) (lf 1695879) (lf 1695879)) (node (lf 1396180759362289686) (lf 119858981978166) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 121510666338460) (lf 1130500273559961622) (lf 121510666338460) (lf 121510666338460)) (node (lf 3293455) (lf 792718200034033690) (lf 3293455) (lf 3293455))) (node (node (lf 10134659209) (lf 963856087936090140) (lf 10134659209) (lf 10134659209)) (node (lf 13624713411) (lf 1080983764853276730) (lf 13624713411) (lf 13624713411)) (node (lf 128108608643239) (lf 1130512369530224682) (lf 128108608643239) (lf 128108608643239)) (node (lf 3211591) (lf 999907975236206624) (lf 3211591) (lf 3211591))) (node (node (lf 1335331) (lf 131948912001064) (lf 1335331) (lf 1335331)) (node (lf 127556839325892) (lf 8855401035659521736776) (lf 127556839325892) (lf 127556839325892)) (node (lf 7449927759) (lf 1044925282630533128) (lf 7449927759) (lf 7449927759)) (node (lf 3219847) (lf 101166881636400) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 1116992772206690358) (lf 1071967769371213898) (lf 13221798021)) (node (lf 1062946280693907620) (lf 11543593004) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 135804653068487) (lf 1080990361923174502) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905708339384) (lf 891794095449096212) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 11879456905) (lf 1117009265149542484) (lf 11879456905) (lf 11879456905)) (node (lf 16711622839) (lf 8486484158687564480566) (lf 16711622839) (lf 16711622839)) (node (lf 6376104025) (lf 138001461231642) (lf 6376104025) (lf 6376104025)) (node (lf 3375389) (lf 792718202718519322) (lf 3375389) (lf 3375389))) (node (node (lf 50031738740763) (lf 7822320292945868685340) (lf 50031738740763) (lf 50031738740763)) (node (lf 125908377182403) (lf 8855337980866691924032) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870068535266164902) (lf 1130534360165761072) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473749) (lf 127555698196516) (lf 3473749) (lf 3473749))) (node (node (lf 55528088969251) (lf 16107044904) (lf 55528088969251) (lf 55528088969251)) (node (lf 1695823) (lf 126458065109076) (lf 1695823) (lf 1695823)) (node (lf 1657386792527724592) (lf 882780299124572168) (lf 1657386792527724592) (lf 1657386792527724592)) (node (lf 85770966990876) (lf 108864403341382) (lf 85770966990876) (lf 85770966990876)))) (node (node (node (lf 13490069641) (lf 900825487919087680) (lf 13490069641) (lf 13490069641)) (node (lf 91880723694654925561987088) (lf 8412697176895033917484) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5973385289) (lf 137997836812296) (lf 5973385289) (lf 5973385289)) (node (lf 25636552798) (lf 127553415413782) (lf 25636552798) (lf 25636552798))) (node (node (lf 14161240211) (lf 131950724382826) (lf 14161240211) (lf 14161240211)) (node (lf 4094124077) (lf 105560230330426) (lf 4094124077) (lf 4094124077)) (node (lf 6778806339) (lf 138002265882656) (lf 6778806339) (lf 6778806339)) (node (lf 3244331) (lf 909811792493494298) (lf 3244331) (lf 3244331))) (node (node (lf 18143888187405) (lf 8412670146501176623132) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217785703672605851654) (lf 8043744292016778559552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117024664621449416) (lf 16845881424) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3391845) (lf 104464745431078) (lf 3391845) (lf 3391845))) (node (node (lf 88858040197222780681601030) (lf 126450951569448) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040845519) (lf 15301689444) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 675616915825278988) (lf 974931) (lf 974931)) (node (lf 85769020735499) (lf 127556906319946) (lf 85769020735499) (lf 85769020735499)))))) (node (node (node (node (node (lf 286725) (lf 1116978478555529244) (lf 15570763864) (lf 286725)) (node (lf 127005875298467) (lf 1117024657037197352) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436416017) (lf 16107044970) (lf 5436416017) (lf 5436416017)) (node (lf 2056439) (lf 693631314334793740) (lf 2056439) (lf 2056439))) (node (node (lf 352267) (lf 954868683447631936) (lf 352267) (lf 352267)) (node (lf 106114751766673) (lf 8855473077860397006892) (lf 106114751766673) (lf 106114751766673)) (node (lf 52233044189211) (lf 1130485979237498892) (lf 52233044189211) (lf 52233044189211)) (node (lf 141303889133760) (lf 8781415873493153955862) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 1243008891726479364) (lf 10469310492) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 106115691372703) (lf 981894675969933370) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007363) (lf 1130494776941264932) (lf 15504007363) (lf 15504007363)) (node (lf 3457325) (lf 999883785980543002) (lf 3457325) (lf 3457325))) (node (node (lf 86322065875085) (lf 8412697168098940895260) (lf 86322065875085) (lf 86322065875085)) (node (lf 118210990497987) (lf 8412697187890150195264) (lf 118210990497987) (lf 118210990497987)) (node (lf 13355938164705535475754) (lf 138004682752110) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3424615) (lf 91265371340838) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1597575) (lf 819749693805658123) (lf 891820483728162884) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 981879282807029804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698569923) (lf 1035944469642133588) (lf 14698569923) (lf 14698569923)) (node (lf 8121147495) (lf 127555697999884) (lf 8121147495) (lf 8121147495))) (node (node (lf 774704907278172292) (lf 1026930675263766600) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12416606373) (lf 864791191127326774) (lf 12416606373) (lf 12416606373)) (node (lf 9224371956382669815962) (lf 137998641659924) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211529) (lf 891795195497594902) (lf 3211529) (lf 3211529))) (node (node (lf 1237015) (lf 819740897981153308) (lf 1237015) (lf 1237015)) (node (lf 140750441922744) (lf 1035944469373550650) (lf 140750441922744) (lf 140750441922744)) (node (lf 1062977070778040484) (lf 1130512369261789222) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3350935) (lf 111063425695776) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 963864884028997672) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852103) (lf 131954818023496) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584211051) (lf 1130534363252768862) (lf 7584211051) (lf 7584211051)) (node (lf 3391859) (lf 891806190613872682) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630683653) (lf 12214919222) (lf 108857557385286) (lf 4630683653)) (node (lf 90673421238059478307651596) (lf 109962706092076) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 120960574849172) (lf 8486529214475047567450) (lf 120960574849172) (lf 120960574849172)) (node (lf 2039929) (lf 891794094777696276) (lf 2039929) (lf 2039929))) (node (node (lf 2214731789) (lf 16107044875) (lf 2214731789) (lf 2214731789)) (node (lf 135802102669479) (lf 136351656640566) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376054815) (lf 1130514567211335702) (lf 6376054815) (lf 6376054815)) (node (lf 3277077) (lf 999883785980084250) (lf 3277077) (lf 3277077))) (node (node (lf 10067542152) (lf 1080949679992553500) (lf 10067542152) (lf 10067542152)) (node (lf 15235342531) (lf 126450951569466) (lf 15235342531) (lf 15235342531)) (node (lf 128108608413863) (lf 1130534359763107882) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195211) (lf 15569911840) (lf 3195211) (lf 3195211))) (node (node (lf 3422904355) (lf 981890277923356712) (lf 3422904355) (lf 3422904355)) (node (lf 1663051) (lf 9150566955237920948296) (lf 1663051) (lf 1663051)) (node (lf 131957436235982) (lf 1044931879700398088) (lf 131957436235982) (lf 131957436235982)) (node (lf 3473789) (lf 1071961176730878000) (lf 3473789) (lf 3473789)))) (node (node (node (lf 581639) (lf 1138746) (lf 122052099637328) (lf 581639)) (node (lf 3288719399) (lf 8412670155297269645356) (lf 3288719399) (lf 3288719399)) (node (lf 999917328870719638) (lf 16845881461) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 761917) (lf 127553281654804) (lf 761917) (lf 761917))) (node (node (lf 1812127763) (lf 1117010364661170262) (lf 1812127763) (lf 1812127763)) (node (lf 16711688377) (lf 9150611981338590085174) (lf 16711688377) (lf 16711688377)) (node (lf 6376005665) (lf 137999044771866) (lf 6376005665) (lf 6376005665)) (node (lf 3178789) (lf 127555698114586) (lf 3178789) (lf 3178789))) (node (node (lf 120407060603027) (lf 9150485866255372320796) (lf 120407060603027) (lf 120407060603027)) (node (lf 1026937276696404162) (lf 125357211287616) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 136905372803303) (lf 12348989528) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359067) (lf 1044957170347261988) (lf 3359067) (lf 3359067))) (node (node (lf 125905692565667) (lf 116555346772008) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302214727) (lf 125358687682646) (lf 5302214727) (lf 5302214727)) (node (lf 141303419314353) (lf 1044943974328483848) (lf 141303419314353) (lf 141303419314353)) (node (lf 819740903416971292) (lf 15570813112) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 548875) (lf 105562444922920) (lf 107764890861636) (lf 548875)) (node (lf 126456052375686) (lf 100067101294636) (lf 126456052375686) (lf 126456052375686)) (node (lf 6107603027) (lf 8412679184486756958292) (lf 6107603027) (lf 6107603027)) (node (lf 2056419) (lf 76971182915596) (lf 2056419) (lf 2056419))) (node (node (lf 1400971) (lf 981890281211904064) (lf 1400971) (lf 1400971)) (node (lf 105564995944592) (lf 864791188308705334) (lf 105564995944592) (lf 105564995944592)) (node (lf 12765570287955625000986) (lf 1130494775330652172) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3219847) (lf 8191147084731138834454) (lf 3219847) (lf 3219847))) (node (node (lf 14295408787) (lf 6715389547731715719196) (lf 14295408787) (lf 14295408787)) (node (lf 105565935550622) (lf 1117002666804314170) (lf 105565935550622) (lf 105565935550622)) (node (lf 59930162520133) (lf 138001058660388) (lf 59930162520133) (lf 59930162520133)) (node (lf 3260721) (lf 127554354970656) (lf 3260721) (lf 3260721))) (node (node (lf 120956816408724) (lf 9150566931048665137180) (lf 120956816408724) (lf 120956816408724)) (node (lf 127008023060679) (lf 9150566950839874437184) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 1130525565549002822) (lf 1941613) (lf 1941613)) (node (lf 3441003) (lf 855780697632538666) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1335443) (lf 900814492802809900) (lf 909834882774548548) (lf 1335443)) (node (lf 11544125578) (lf 1080958476085575724) (lf 11544125578) (lf 11544125578)) (node (lf 51132995625029) (lf 1117009263874359380) (lf 51132995625029) (lf 51132995625029)) (node (lf 974935) (lf 891789697402585100) (lf 974935) (lf 974935))) (node (node (lf 1187979) (lf 1117002667811340360) (lf 1187979) (lf 1187979)) (node (lf 12349489300) (lf 7896107283534492270646) (lf 12349489300) (lf 12349489300)) (node (lf 6241869853) (lf 1130514567077117972) (lf 6241869853) (lf 6241869853)) (node (lf 3178765) (lf 1071939182068891670) (lf 3178765) (lf 3178765))) (node (node (lf 84023517546408279781031942) (lf 7822239228152575868956) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4765294659) (lf 1026938369496236090) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 1130525563401519142) (lf 1892455) (lf 1892455)) (node (lf 3473729) (lf 130854635290656) (lf 3473729) (lf 3473729))) (node (node (lf 14966841503) (lf 94565113888808) (lf 14966841503) (lf 14966841503)) (node (lf 44535120437257) (lf 8412670170690432434248) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856897103) (lf 738665108095631368) (lf 62129856897103) (lf 62129856897103)) (node (lf 3408249) (lf 127554757984298) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074084997) (lf 963870381587218443) (lf 999907975236354118) (lf 11074084997)) (node (lf 97318390292621) (lf 8486403088396713525292) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106488855) (lf 8855473103149164445786) (lf 48934106488855) (lf 48934106488855)) (node (lf 206716307144792) (lf 7305676346494193844244) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 3288473609) (lf 16644137080) (lf 3288473609) (lf 3288473609)) (node (lf 135802505322647) (lf 954863183674900534) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376087583) (lf 1130534358420930582) (lf 6376087583) (lf 6376087583)) (node (lf 3277079) (lf 7305676349792728727578) (lf 3277079) (lf 3277079))) (node (node (lf 12349243528) (lf 7822284264148849655836) (lf 12349243528) (lf 12349243528)) (node (lf 1613893) (lf 136347495776314) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 138001461411888) (lf 135805726941383) (lf 135805726941383)) (node (lf 3178833) (lf 130857453862944) (lf 3178833) (lf 3178833))) (node (node (lf 15235063971) (lf 1116998268757737512) (lf 15235063971) (lf 15235063971)) (node (lf 12175328519692063694858) (lf 1035937872572366920) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1974385) (lf 101164197216264) (lf 1974385) (lf 1974385)) (node (lf 3383707) (lf 96762929479728) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1630343) (lf 7114014731) (lf 130857453862992) (lf 1630343)) (node (lf 7449468967) (lf 9150539918246993887276) (lf 7449468967) (lf 7449468967)) (node (lf 9076798001593970114710) (lf 137997836353544) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056413) (lf 1044919786011836438) (lf 2056413) (lf 2056413))) (node (node (lf 10403094675) (lf 125353654567012) (lf 10403094675) (lf 10403094675)) (node (lf 32439015923739) (lf 900825483422728250) (lf 32439015923739) (lf 32439015923739)) (node (lf 1585318752055656480) (lf 137999715434528) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3227943) (lf 127556100767770) (lf 3227943) (lf 3227943))) (node (node (lf 981870491076804746) (lf 125354795368476) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1026937276495052932) (lf 136352327729216) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132506789388489) (lf 16846225592) (lf 132506789388489) (lf 132506789388489)) (node (lf 3539291) (lf 1044931881713664038) (lf 3539291) (lf 3539291))) (node (node (lf 125905692565637) (lf 1026940568519524392) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731143) (lf 136353804124246) (lf 7449731143) (lf 7449731143)) (node (lf 1153054011731837104) (lf 999873890375893000) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 900805696709787676) (lf 107764488273988) (lf 900805696709787676) (lf 900805696709787676))))) (node (node (node (node (lf 77978150488493595035746308) (lf 116553870016523) (lf 12751405136) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 819749697295401004) (lf 26940786647049) (lf 26940786647049)) (node (lf 102157552558725185994768402) (lf 9150548947436481200212) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1859763) (lf 855777397084340236) (lf 1859763) (lf 1859763))) (node (node (lf 9887580933094851559428) (lf 1080969473014235200) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1466419) (lf 963870381587251254) (lf 1466419) (lf 1466419)) (node (lf 122610379350171) (lf 138001058463756) (lf 122610379350171) (lf 122610379350171)) (node (lf 3285391) (lf 101165136805910) (lf 3285391) (lf 3285391))) (node (node (lf 1286293) (lf 94568469331996) (lf 1286293) (lf 1286293)) (node (lf 175926223011888) (lf 15301640250) (lf 175926223011888) (lf 175926223011888)) (node (lf 13134604257418382180388) (lf 1130514568150859812) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3424567) (lf 891809487940616224) (lf 3424567) (lf 3424567))) (node (node (lf 1302559) (lf 1035913683316555804) (lf 1302559) (lf 1302559)) (node (lf 8486430125394151096454) (lf 1116998268758081600) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584194661) (lf 1130525565817438282) (lf 7584194661) (lf 7584194661)) (node (lf 3342703) (lf 104465954062378) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1089541) (lf 981879282806915083) (lf 1071964470836330564) (lf 1089541)) (node (lf 26941055131685) (lf 7822284272944942678060) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726248130400632852) (lf 9150566962934502342742) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986667575) (lf 127552744718348) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302667) (lf 14630871130) (lf 1302667) (lf 1302667)) (node (lf 1499191) (lf 8855337975369133785142) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 1130493676490096662) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 8781650060673777647638) (lf 3211535) (lf 3211535))) (node (node (lf 14429905047) (lf 900805692213379100) (lf 14429905047) (lf 14429905047)) (node (lf 5570650179) (lf 1026940568519524410) (lf 5570650179) (lf 5570650179)) (node (lf 13208400242012121219110) (lf 138001058709546) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178821) (lf 999906875724562464) (lf 3178821) (lf 3178821))) (node (node (lf 2214830097) (lf 119852807700520) (lf 2214830097) (lf 2214830097)) (node (lf 110514274869385) (lf 8043744296414825070664) (lf 110514274869385) (lf 110514274869385)) (node (lf 61030076833871) (lf 74772159660040) (lf 61030076833871) (lf 61030076833871)) (node (lf 3506553) (lf 882806693846089776) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221601413) (lf 100064887128118) (lf 111056580640842) (lf 13221601413)) (node (lf 97318390243469) (lf 119858310889516) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038939215151126) (lf 1035953265735155812) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140754200477928) (lf 7305793440084505690132) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 5436219409) (lf 116557561544788) (lf 5436219409) (lf 5436219409)) (node (lf 9076653868811560468630) (lf 8855401025763917086774) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610177917086) (lf 1130496975293464602) (lf 122610177917086) (lf 122610177917086)) (node (lf 3195163) (lf 1044928582373425178) (lf 3195163) (lf 3195163))) (node (node (lf 50029725442067) (lf 8486367050803601473564) (lf 50029725442067) (lf 50029725442067)) (node (lf 11953940559313576148996) (lf 7896107289032050409536) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266394278) (lf 138000521166896) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375445) (lf 828759099465662500) (lf 3375445) (lf 3375445))) (node (node (lf 12013887651) (lf 14630469672) (lf 12013887651) (lf 12013887651)) (node (lf 119860593516682) (lf 9150666034429723279432) (lf 119860593516682) (lf 119860593516682)) (node (lf 1657386792662171728) (lf 104462732165128) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3506559) (lf 1071953475720118320) (lf 3506559) (lf 3506559)))) (node (node (node (lf 79791760605864921497911300) (lf 136348770959418) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62125695672361) (lf 963864885371519020) (lf 62125695672361) (lf 62125695672361)) (node (lf 5973401673) (lf 138001058430984) (lf 5973401673) (lf 5973401673)) (node (lf 140754267504860) (lf 82468741054486) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 12013723795) (lf 1080990363735162982) (lf 12013723795) (lf 12013723795)) (node (lf 11584825526706189451290) (lf 981890277923356730) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1859683) (lf 16845832224) (lf 1859683) (lf 1859683)) (node (lf 3457321) (lf 7453376403172240179226) (lf 3457321) (lf 3457321))) (node (node (lf 18143888236557) (lf 136349911810076) (lf 18143888236557) (lf 18143888236557)) (node (lf 56630687899719) (lf 8486457142587358347328) (lf 56630687899719) (lf 56630687899719)) (node (lf 1080992019110461640) (lf 138001998397510) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3490145) (lf 1071957877524906022) (lf 3490145) (lf 3490145))) (node (node (lf 30239321546787) (lf 1117012562409111592) (lf 30239321546787) (lf 30239321546787)) (node (lf 16040714443) (lf 131956025983066) (lf 16040714443) (lf 16040714443)) (node (lf 958547) (lf 855765302456254476) (lf 958547) (lf 958547)) (node (lf 981870490002604060) (lf 127556637884486) (lf 981870490002604060) (lf 981870490002604060))))) (node (node (node (node (lf 1335429) (lf 9329000488) (lf 15570813016) (lf 1335429)) (node (lf 58827831877675) (lf 900814488306401324) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916691) (lf 8855419056655101018196) (lf 14295916691) (lf 14295916691)) (node (lf 958565) (lf 104465953816588) (lf 958565) (lf 958565))) (node (node (lf 95118293049477) (lf 954873081494143048) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466531) (lf 1116992771199549494) (lf 1466531) (lf 1466531)) (node (lf 9224371956933029675210) (lf 137998105182220) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3482023) (lf 882787995705966614) (lf 3482023) (lf 3482023))) (node (node (lf 1745045) (lf 8486276978811053899804) (lf 1745045) (lf 1745045)) (node (lf 106115691389105) (lf 16643981370) (lf 106115691389105) (lf 106115691389105)) (node (lf 130307766132933) (lf 1130496976098770982) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440955) (lf 12348686368) (lf 3440955) (lf 3440955))) (node (node (lf 2080595991) (lf 864785690750451752) (lf 2080595991) (lf 2080595991)) (node (lf 1646665) (lf 119860189937736) (lf 1646665) (lf 1646665)) (node (lf 16175177901) (lf 16846225488) (lf 16175177901) (lf 16175177901)) (node (lf 3457393) (lf 909831589742592042) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630585349) (lf 1116987274916986924) (lf 909835981749305414) (lf 4630585349)) (node (lf 24741897609229) (lf 8486367059599694495788) (lf 24741897609229) (lf 24741897609229)) (node (lf 120960574963908) (lf 9150621006130030886998) (lf 120960574963908) (lf 120960574963908)) (node (lf 16577781975) (lf 1071984264059142156) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695903) (lf 868363) (lf 1695903) (lf 1695903)) (node (lf 11437512780695877238806) (lf 125356540198966) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826911) (lf 138001058545686) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 104463939665946) (lf 3326223) (lf 3326223))) (node (node (lf 12416376981) (lf 981870486714007580) (lf 12416376981) (lf 12416376981)) (node (lf 14161584323) (lf 1117012562409111610) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777095) (lf 1130514568553513002) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227975) (lf 127556636950560) (lf 3227975) (lf 3227975))) (node (node (lf 2617548835) (lf 136347495383080) (lf 2617548835) (lf 2617548835)) (node (lf 110514207752328) (lf 9150548940839411433544) (lf 110514207752328) (lf 110514207752328)) (node (lf 7449927727) (lf 855775197792616456) (lf 7449927727) (lf 7449927727)) (node (lf 3375485) (lf 999900284157935664) (lf 3375485) (lf 3375485)))) (node (node (node (lf 7231862348606289805445) (lf 105557411708939) (lf 127556905533514) (lf 7231862348606289805445)) (node (lf 1062946280693907596) (lf 131952938975276) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122609976533143) (lf 1117019159479009382) (lf 122609976533143) (lf 122609976533143)) (node (lf 140754200363192) (lf 891794095985967124) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 96766755176584) (lf 1035945571368353878) (lf 96766755176584) (lf 96766755176584)) (node (lf 12953526455) (lf 981884781439172662) (lf 12953526455) (lf 12953526455)) (node (lf 6376104017) (lf 1130511268944838682) (lf 6376104017) (lf 6376104017)) (node (lf 3490077) (lf 1044931880908357658) (lf 3490077) (lf 3490077))) (node (node (lf 50031738707987) (lf 7896107269240841109532) (lf 50031738707987) (lf 50031738707987)) (node (lf 125908377215173) (lf 9150485886046581620800) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870067985174806694) (lf 16845881528) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490133) (lf 104464611213348) (lf 3490133) (lf 3490133))) (node (node (lf 55528357437477) (lf 16643981352) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436465227) (lf 14227947604) (lf 5436465227) (lf 5436465227)) (node (lf 141303419363561) (lf 882780299661443080) (lf 141303419363561) (lf 141303419363561)) (node (lf 85764591550475) (lf 111063426596938) (lf 85764591550475) (lf 85764591550475)))) (node (node (node (lf 900799099506311300) (lf 12885426183) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 91882494582086001678942224) (lf 981879283881033772) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8120901717) (lf 1130525561388253192) (lf 8120901717) (lf 8120901717)) (node (lf 25636487262) (lf 1071939182068498454) (lf 25636487262) (lf 25636487262))) (node (node (lf 7748434236364146507923) (lf 136348770959466) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094124061) (lf 1080969471201902650) (lf 4094124061) (lf 4094124061)) (node (lf 7181492323) (lf 16844980256) (lf 7181492323) (lf 7181492323)) (node (lf 3260715) (lf 84668301574170) (lf 3260715) (lf 3260715))) (node (node (lf 33537319477269) (lf 8486457122796149047324) (lf 33537319477269) (lf 33537319477269)) (node (lf 98531217821732469624815622) (lf 8412679173491640680512) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030211084331) (lf 16845881432) (lf 61030211084331) (lf 61030211084331)) (node (lf 3424613) (lf 1071961176059789350) (lf 3424613) (lf 3424613))) (node (node (lf 88859811084653856798556166) (lf 1080990361923141672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1071978770998051014) (lf 131956697071716) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 811091) (lf 1044917586317459468) (lf 811091) (lf 811091)) (node (lf 85771235967004) (lf 12348751952) (lf 85771235967004) (lf 85771235967004)))))) (node (node (node (node (node (lf 548869) (lf 1116978477548142603) (lf 130854232637528) (lf 548869)) (node (lf 100066766635142) (lf 819749694074175532) (lf 100066766635142) (lf 100066766635142)) (node (lf 12396716465226540187664) (lf 16643981418) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023651) (lf 8781343810401557757964) (lf 2023651) (lf 2023651))) (node (node (lf 614411) (lf 963875882433953856) (lf 614411) (lf 614411)) (node (lf 132504104607917) (lf 9150620983040286703660) (lf 132504104607917) (lf 132504104607917)) (node (lf 51133398278171) (lf 1130488178260787212) (lf 51133398278171) (lf 51133398278171)) (node (lf 3162371) (lf 828759098526138390) (lf 3162371) (lf 3162371))) (node (node (lf 10182981046450943836164) (lf 954848888546983964) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105565935550622) (lf 1026930672914726970) (lf 105565935550622) (lf 105565935550622)) (node (lf 15504007331) (lf 1130496975964553252) (lf 15504007331) (lf 15504007331)) (node (lf 3522861) (lf 127553684307994) (lf 3522861) (lf 3522861))) (node (node (lf 121506572230797) (lf 8486484144393913319452) (lf 121506572230797) (lf 121506572230797)) (node (lf 127007083520195) (lf 8486484164185122619456) (lf 127007083520195) (lf 127007083520195)) (node (lf 13355938164705535279146) (lf 1130514570432561222) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3457383) (lf 127554489548838) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1204363) (lf 94561892663307) (lf 891820484265033796) (lf 1204363)) (node (lf 90068884532267570048622602) (lf 1026915279751823404) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698569875) (lf 8855473099850629562452) (lf 14698569875) (lf 14698569875)) (node (lf 8121147479) (lf 909831587729326092) (lf 8121147479) (lf 8121147479))) (node (node (lf 385055) (lf 109960223342664) (lf 385055) (lf 385055)) (node (lf 12013838485) (lf 9150449851752004452406) (lf 12013838485) (lf 12013838485)) (node (lf 1810525) (lf 1130494775867523092) (lf 1810525) (lf 1810525)) (node (lf 3227913) (lf 1044946174291296278) (lf 3227913) (lf 3227913))) (node (node (lf 10256632915856606773254) (lf 7084369465202851627036) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 140750441922736) (lf 1080980466318344250) (lf 140750441922736) (lf 140750441922736)) (node (lf 1044961022799544484) (lf 1130514568285077542) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3375425) (lf 12751339552) (lf 3375425) (lf 3375425))) (node (node (lf 14966579355) (lf 981879282806915112) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453641) (lf 136352864600136) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856929871) (lf 7305577260705321746440) (lf 62129856929871) (lf 62129856929871)) (node (lf 3424627) (lf 8781541985277836836906) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4630814725) (lf 12214255627) (lf 999907975236288582) (lf 4630814725)) (node (lf 90673421238057828838834188) (lf 7822320301741961707564) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1761367) (lf 1026940568922259546) (lf 1761367) (lf 1761367)) (node (lf 1693419988264583256) (lf 81369229426708) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3288473613) (lf 16107266160) (lf 3288473613) (lf 3288473613)) (node (lf 105015642841255) (lf 7896161326730020814902) (lf 105015642841255) (lf 105015642841255)) (node (lf 778319) (lf 137998776270870) (lf 778319) (lf 778319)) (node (lf 3162391) (lf 1071941381091754010) (lf 3162391) (lf 3162391))) (node (node (lf 12349259924) (lf 1116978477548388380) (lf 12349259924) (lf 12349259924)) (node (lf 14161633475) (lf 1080990361923141690) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 101166881873968) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244363) (lf 130849266335776) (lf 3244363) (lf 3244363))) (node (node (lf 11208532131) (lf 1026926274868150312) (lf 11208532131) (lf 11208532131)) (node (lf 58829979639883) (lf 1026930673317609544) (lf 58829979639883) (lf 58829979639883)) (node (lf 16108085454) (lf 104465953783816) (lf 16108085454) (lf 16108085454)) (node (lf 3506557) (lf 891809488611885104) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1122439) (lf 116557561364538) (lf 15569977424) (lf 1122439)) (node (lf 7449485359) (lf 8486457131592242069548) (lf 7449485359) (lf 7449485359)) (node (lf 1108007568553951382) (lf 1130480481410842632) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1711431637323710524) (lf 1071984264596013076) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 5570224147) (lf 119856096428122) (lf 5570224147) (lf 5570224147)) (node (lf 2039993) (lf 9150620988537844842550) (lf 2039993) (lf 2039993)) (node (lf 6241853473) (lf 1130525562596212762) (lf 6241853473) (lf 6241853473)) (node (lf 3195173) (lf 909831588668850202) (lf 3195173) (lf 3195173))) (node (node (lf 711654513434574986) (lf 116558702215196) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 954873085387358340) (lf 126456722931776) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 132506789404873) (lf 16845832280) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391835) (lf 1071984265669754916) (lf 3391835) (lf 3391835))) (node (node (lf 15369281699) (lf 1117009263874179112) (lf 15369281699) (lf 15369281699)) (node (lf 6375989323) (lf 126458199326806) (lf 6375989323) (lf 6375989323)) (node (lf 1153054011731837160) (lf 74772696924168) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 85765799510027) (lf 130854635896942) (lf 85765799510027) (lf 85765799510027))))) (node (node (node (node (lf 286739) (lf 109960223064104) (lf 108864402489414) (lf 286739)) (node (lf 26940786663461) (lf 7822239236948668891180) (lf 26940786663461) (lf 26940786663461)) (node (lf 5704933443) (lf 8486466160781729382484) (lf 5704933443) (lf 5704933443)) (node (lf 2056403) (lf 999876089398689804) (lf 2056403) (lf 2056403))) (node (node (lf 1663115) (lf 1026926274868150279) (lf 1663115) (lf 1663115)) (node (lf 131954281685164) (lf 900819985864540214) (lf 131954281685164) (lf 131954281685164)) (node (lf 12765570287955624935450) (lf 1130496974353940492) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3227907) (lf 8781442895090918227990) (lf 3227907) (lf 3227907))) (node (node (lf 10537312403) (lf 774704901707366428) (lf 10537312403) (lf 10537312403)) (node (lf 12819284126) (lf 14227767354) (lf 12819284126) (lf 12819284126)) (node (lf 13134604257418382426180) (lf 138001461313572) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3309873) (lf 792724797103849504) (lf 3309873) (lf 3309873))) (node (node (lf 120956816408716) (lf 1026906484061798428) (lf 120956816408716) (lf 120956816408716)) (node (lf 127008023044291) (lf 9150611986836148224064) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584194667) (lf 138004280164422) (lf 7584194667) (lf 7584194667)) (node (lf 3457387) (lf 7305703380186586021930) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597587) (lf 11543085067) (lf 107758045757508) (lf 1597587)) (node (lf 94569476931722) (lf 1116987273641410604) (lf 94569476931722) (lf 94569476931722)) (node (lf 51133264076869) (lf 9150666041026793046100) (lf 51133264076869) (lf 51133264076869)) (node (lf 974903) (lf 891789697939456012) (lf 974903) (lf 974903))) (node (node (lf 1187975) (lf 1117002668079775816) (lf 1187975) (lf 1187975)) (node (lf 101167016476820) (lf 8043681236124437119030) (lf 101167016476820) (lf 101167016476820)) (node (lf 761941) (lf 1130525562193559572) (lf 761941) (lf 761941)) (node (lf 3195149) (lf 999881586957287446) (lf 3195149) (lf 3195149))) (node (node (lf 12282159251) (lf 8043600157037493141532) (lf 12282159251) (lf 12282159251)) (node (lf 5033730115) (lf 117654858416186) (lf 5033730115) (lf 5033730115)) (node (lf 65428391780423) (lf 138004279902246) (lf 65428391780423) (lf 65428391780423)) (node (lf 3506497) (lf 891820483057057824) (lf 3506497) (lf 3506497))) (node (node (lf 999903581552459926) (lf 1116987273641295912) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 48933166948361) (lf 954873079279550536) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584211023) (lf 747672307484590088) (lf 7584211023) (lf 7584211023)) (node (lf 3424633) (lf 1071950177185234986) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221568645) (lf 981884780365135883) (lf 127556637098054) (lf 13221568645)) (node (lf 95119232770189) (lf 9150485875051465343020) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641470487) (lf 1080983764853407834) (lf 52232641470487) (lf 52232641470487)) (node (lf 141303956300009) (lf 7305703368091958116372) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 5435957257) (lf 963886877550231636) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925158) (lf 8855392018564662329398) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610177982670) (lf 137999044313114) (lf 122610177982670) (lf 122610177982670)) (node (lf 3293463) (lf 765696604417376282) (lf 3293463) (lf 3293463))) (node (node (lf 1269787) (lf 7896071240443822080028) (lf 1269787) (lf 1269787)) (node (lf 55531042021443) (lf 1117024657037197370) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143297191) (lf 1130512369932877872) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211601) (lf 855775199671664676) (lf 3211601) (lf 3211601))) (node (node (lf 11476983971) (lf 13422362664) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 8855473093253559795784) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856946257) (lf 101164197281800) (lf 62129856946257) (lf 62129856946257)) (node (lf 3408255) (lf 127555160637488) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1122313) (lf 9329000506) (lf 127558247759960) (lf 1122313)) (node (lf 1450033) (lf 8043744281021662281772) (lf 1450033) (lf 1450033)) (node (lf 5973401685) (lf 1130493675550572552) (lf 5973401685) (lf 5973401685)) (node (lf 2105581) (lf 8781343815899115896854) (lf 2105581) (lf 2105581))) (node (node (lf 12013707411) (lf 1080989264223535204) (lf 12013707411) (lf 12013707411)) (node (lf 1414163272303001642) (lf 12885426234) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 1585318752055590944) (lf 137999849668640) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3260711) (lf 7305793443383040573466) (lf 3260711) (lf 3260711))) (node (node (lf 981871590588432522) (lf 126454307012636) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1026937276696404100) (lf 7896161332227578953792) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 136904835899593) (lf 130854232694894) (lf 136904835899593) (lf 136904835899593)) (node (lf 3318163) (lf 101166210482214) (lf 3318163) (lf 3318163))) (node (node (lf 15369281669) (lf 1035947767908483112) (lf 15369281669) (lf 15369281669)) (node (lf 7449862223) (lf 125358956118106) (lf 7449862223) (lf 7449862223)) (node (lf 1153054011731804336) (lf 127552476348424) (lf 1153054011731804336) (lf 1153054011731804336)) (node (lf 10470121500) (lf 127556503666756) (lf 10470121500) (lf 10470121500))))) (node (node (node (node (lf 1106053) (lf 117656804573224) (lf 122058542137424) (lf 1106053)) (node (lf 1333091880732508196) (lf 8855256905078282829868) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14430150867) (lf 8412697198885266473044) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 7305676342096147333132) (lf 1728691) (lf 1728691))) (node (node (lf 9887652990688889487364) (lf 1116998268757737483) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959873587) (lf 981884780365168694) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066955) (lf 138001461116940) (lf 122610245066955) (lf 122610245066955)) (node (lf 3318163) (lf 127555698081814) (lf 3318163) (lf 3318163))) (node (node (lf 14295474325) (lf 7822194192156302082076) (lf 14295474325) (lf 14295474325)) (node (lf 175926223011872) (lf 15435874362) (lf 175926223011872) (lf 175926223011872)) (node (lf 128108474425541) (lf 1130525563267301412) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522871) (lf 127555160375328) (lf 3522871) (lf 3522871))) (node (node (lf 2214846491) (lf 1080949679992946716) (lf 2214846491) (lf 2214846491)) (node (lf 8486466154191170060422) (lf 9150666030031676768320) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194605) (lf 1130534361910591562) (lf 7584194605) (lf 7584194605)) (node (lf 3375473) (lf 101166478917674) (lf 3375473) (lf 3375473)))) (node (node (node (lf 872488965) (lf 981879286095626284) (lf 999906875724726340) (lf 872488965)) (node (lf 33538393350187) (lf 7896071249239915102252) (lf 33538393350187) (lf 33538393350187)) (node (lf 102762974726248130400518164) (lf 1026938369899003990) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712130791) (lf 999876089399148556) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695883) (lf 15301640203) (lf 1695883) (lf 1695883)) (node (lf 30239992635415) (lf 9150485880549023481910) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832853149) (lf 1130494776001740822) (lf 14832853149) (lf 14832853149)) (node (lf 3244303) (lf 1071984264730230806) (lf 3244303) (lf 3244303))) (node (node (lf 118209782145171) (lf 10469457948) (lf 118209782145171) (lf 118209782145171)) (node (lf 6644392003) (lf 1035947767908483130) (lf 6644392003) (lf 6644392003)) (node (lf 13208400238163494748198) (lf 138001461362730) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3195205) (lf 108857020432416) (lf 3195205) (lf 3195205))) (node (node (lf 4362346525) (lf 125351036928040) (lf 4362346525) (lf 4362346525)) (node (lf 128106595147913) (lf 8412679177889687191624) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960527) (lf 74772696530952) (lf 7449960527) (lf 7449960527)) (node (lf 3539321) (lf 891813893100847152) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074183301) (lf 1080963973643681803) (lf 999910174259544138) (lf 11074183301)) (node (lf 130304007577765) (lf 125355869110316) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511405016791359471638) (lf 8855473108646722584676) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1153058410315186360) (lf 882786896194338836) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 9731940489) (lf 1080980468130512980) (lf 9731940489) (lf 9731940489)) (node (lf 12953526455) (lf 9150548930943806783542) (lf 12953526455) (lf 12953526455)) (node (lf 122609909481630) (lf 1130500273828397082) (lf 122609909481630) (lf 122609909481630)) (node (lf 3244315) (lf 7305703371390492999706) (lf 3244315) (lf 3244315))) (node (node (lf 50031738724379) (lf 9150449837458353291292) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111478853827) (lf 8043681241621995257920) (lf 117111478853827) (lf 117111478853827)) (node (lf 8781695141208057757862) (lf 1130525564072607792) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391829) (lf 1044931881579446308) (lf 3391829) (lf 3391829))) (node (node (lf 15235113123) (lf 15301640232) (lf 15235113123) (lf 15235113123)) (node (lf 119860392116362) (lf 119860995244116) (lf 119860392116362) (lf 119860392116362)) (node (lf 1657386792662171696) (lf 127556100620296) (lf 1657386792662171696) (lf 1657386792662171696)) (node (lf 3539327) (lf 1071984266475061296) (lf 3539327) (lf 3539327)))) (node (node (node (lf 9740205152083120300038) (lf 900825483422728199) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 62126769446957) (lf 8855401020266358947884) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120901719) (lf 1130514566271811592) (lf 8120901719) (lf 8120901719)) (node (lf 210014640652382) (lf 82469277925398) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14161207443) (lf 1117019160485757030) (lf 14161207443) (lf 14161207443)) (node (lf 1414162721943142426) (lf 1026926274868150330) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6913040483) (lf 16845881376) (lf 6913040483) (lf 6913040483)) (node (lf 3522857) (lf 891797393983979546) (lf 3522857) (lf 3522857))) (node (node (lf 15944730714125) (lf 7896161312436369653788) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687883331) (lf 8855392024062220468288) (lf 56630687883331) (lf 56630687883331)) (node (lf 1117020816129425608) (lf 111063426048074) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3514795) (lf 891817190964641830) (lf 3514795) (lf 3514795))) (node (node (lf 30239724216359) (lf 125351439925288) (lf 30239724216359) (lf 30239724216359)) (node (lf 14966972615) (lf 136354072559706) (lf 14966972615) (lf 14966972615)) (node (lf 958515) (lf 675616912067182604) (lf 958515) (lf 958515)) (node (lf 1026906483658555403) (lf 111063023091786) (lf 1026906483658555403) (lf 1026906483658555403))))) (node (node (node (node (lf 1597573) (lf 131950724382760) (lf 127558248546398) (lf 1597573)) (node (lf 58827831894059) (lf 11543199788) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698602707) (lf 9150566961834990714964) (lf 14698602707) (lf 14698602707)) (node (lf 958549) (lf 909828289194442764) (lf 958549) (lf 958549))) (node (node (lf 6346382602072256233604) (lf 963880280480464968) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466515) (lf 105565330604086) (lf 1466515) (lf 1466515)) (node (lf 9224371956933029675162) (lf 1130525561656688652) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3514795) (lf 882787996242837526) (lf 3514795) (lf 3514795))) (node (node (lf 10537312389) (lf 774704904928591900) (lf 10537312389) (lf 10537312389)) (node (lf 141300197744817) (lf 963886874261880890) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108474179749) (lf 1130500274633703462) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473723) (lf 12348751904) (lf 3473723) (lf 3473723))) (node (node (lf 6375596059) (lf 900814488306286632) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453701) (lf 125357748158536) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676909) (lf 138004682096720) (lf 15906676909) (lf 15906676909)) (node (lf 3482023) (lf 104465013866538) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 100059450884107) (lf 8191264204709729747014) (lf 1409392645)) (node (lf 26941055082509) (lf 864785693569187884) (lf 26941055082509) (lf 26941055082509)) (node (lf 120960574963860) (lf 1080981565830152278) (lf 120960574963860) (lf 120960574963860)) (node (lf 16577781943) (lf 855768601528057876) (lf 16577781943) (lf 16577781943))) (node (node (lf 927828394321723526) (lf 1138794) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 105015777091751) (lf 126456051843126) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376087639) (lf 138001461198870) (lf 6376087639) (lf 6376087639)) (node (lf 3178773) (lf 891797393312579610) (lf 3178773) (lf 3178773))) (node (node (lf 12416376969) (lf 1026906483658801180) (lf 12416376969) (lf 12416376969)) (node (lf 15235326147) (lf 125351439925306) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777063) (lf 138000118448170) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260743) (lf 1071965570347876384) (lf 3260743) (lf 3260743))) (node (node (lf 2885984291) (lf 12885426216) (lf 2885984291) (lf 2885984291)) (node (lf 1044945627757707400) (lf 8412697192288196706376) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 110620845065368920025317422) (lf 7305658325498614562824) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3391869) (lf 127555698294832) (lf 3391869) (lf 3391869)))) (node (node (node (lf 73735) (lf 109960223064122) (lf 1071967769371279434) (lf 73735)) (node (lf 1062944631225090188) (lf 136350985551916) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804653068439) (lf 9150666050922397696102) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056411) (lf 8781541973183208931348) (lf 2056411) (lf 2056411))) (node (node (lf 1204243) (lf 117657073172566) (lf 1204243) (lf 1204243)) (node (lf 136902151184567) (lf 8855419040162426601526) (lf 136902151184567) (lf 136902151184567)) (node (lf 6376103969) (lf 1130512368456482842) (lf 6376103969) (lf 6376103969)) (node (lf 3178785) (lf 104465953931290) (lf 3178785) (lf 3178785))) (node (node (lf 85231410240267290920763402) (lf 8043681221830785957916) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111478853765) (lf 116561118134336) (lf 117111478853765) (lf 117111478853765)) (node (lf 132506789404901) (lf 138001998348358) (lf 132506789404901) (lf 132506789404901)) (node (lf 3359063) (lf 891802892078989348) (lf 3359063) (lf 3359063))) (node (node (lf 10773096719422698307588) (lf 963886874261880872) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5436465223) (lf 131955623329876) (lf 5436465223) (lf 5436465223)) (node (lf 132507192074417) (lf 1044942874816839688) (lf 132507192074417) (lf 132507192074417)) (node (lf 774704900767711243) (lf 12752191568) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 1138699) (lf 12886007872) (lf 1138699) (lf 1138699)) (node (lf 91882494649641645491191824) (lf 8855419034664868462636) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426865737) (lf 138004279656456) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249018097) (lf 855775198732140566) (lf 17249018097) (lf 17249018097))) (node (node (lf 1220629) (lf 1117024658043895920) (lf 1220629) (lf 1220629)) (node (lf 4362575917) (lf 1116998268757737530) (lf 4362575917) (lf 4362575917)) (node (lf 15504023779) (lf 138003608223776) (lf 15504023779) (lf 15504023779)) (node (lf 3309867) (lf 999883785980477466) (lf 3309867) (lf 3309867))) (node (node (lf 33537319477261) (lf 9150539909450900865052) (lf 33537319477261) (lf 33537319477261)) (node (lf 98531217821735768226848774) (lf 8486466149786613104704) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 59930565173291) (lf 138003609010270) (lf 59930565173291) (lf 59930565173291)) (node (lf 3457381) (lf 891803991053746214) (lf 3457381) (lf 3457381))) (node (node (lf 88859811120682653817520134) (lf 1117019159478976552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465225) (lf 136354743648356) (lf 5436465225) (lf 5436465225)) (node (lf 811059) (lf 828747003226963980) (lf 811059) (lf 811059)) (node (lf 1080949681536499740) (lf 15570763856) (lf 1080949681536499740) (lf 1080949681536499740)))))))
set_option maxRecDepth 524288 in
private def p29606 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d128b9c66d0092012c0c8474187d20fb46c346978dd21bc434486970d461d048b951978d22465635b80aaa2db45b4133865f22de335469d8d3f18e60fb42e88c4d168e056c05586b30d6e1a2434886a30e7a45ce8b98074a32702ac1bd86b723231ea439e518f849e08b262dc08504ce197c8c783e30ba2316c6268b47043a09f438486890d661ba4055918b02b6334a8c7c65f1a5236248c583ed0de21a5c3a0837b06fe0ccc2238d9307e613628c6c1bb0461462e0e181fca313197c1ea51878cbe11728c2d0ff230700b4118518180c607ec88e81bb046234ca22ec45d09b145ee32f83e907da354485d8d4ea2371604199848b079d32d6045911a8e1f42ec6c6468d8e1e452c8958d710d1a32d469a516581be039489b8cd4996b35c4387868d0cd2021465a832906120c2c15a82c9032a06b40d29164a2c3039434a49bb940208744dd515d80e2000c093427f84fe02aa65acd710e1e3524346d14b225601ac336865f057e0c3c10380b5017a06540d681a5006206ec0e3818f07b232d43468cf319ae324c6858d331aae35440ba848b047a2462346c06122de45748b0868d046a08e4645516184ce33ec64d8ce11b2a03440ba83ef22754576336818f0cbe323c6838cd519e234f46a0823f02ea122c48c4cb5835202d48958cb519711c3e035915d038e45846b886690e1e06540d681a9034a0ca418482b522f545fe8bb80aa8d2b1a54055517d8f521b2a8bdc08922b645bc8b28d48a2f3114465e49cb939216944e5516584ce32f467a8cd900c20394068812722ca45de36591018f521ada34ac6950d711c3e334910084ff1aec13f86970e1d45d60ce819f199145ce003837aa2e31604662516f8106021466a516d81aa033463c516b99ae067465d515f8f721b1a8aed15d00d618448af8206a277018489d516980c200ec06580710156445688a86a2a2cf11440965165997a35a403083ef0155458e0359161857e081a346c26b010a197c1f4858114fa089437c868d0d6a02ac0688ccf091633fa65ac02d226e00c432f80bd035a06a41ec8cbb196a32c46628cc9046a16042458a7ca2bb18448ae915f857e0aaa688cd1118de0e8c689515d803a19ac044915b04b6442c051515b839e08c28acc31d057e0c2234ac6950d9a049a8abc26500c602ac88c86b706221a4418486ed056a07ea8aac311056a0c22898d1310dd1454e0ce8126a2a309ec85c81faa29f1ee4374514d81ca122c0b0514b8cd609741309149811a072411847498f721ce236cc7bb0d6900260b086d50db21a3434a86b50e9202ac00483c8a27303940309138a28f03448a251038cd2440a8a2c1b90156445436f51438cbe05ae045816aa2831844302806900d60b4c886513f81620a3289ec6890d4601c289dc0e5015644e635a86b70d1a1a4436a86cb02c212fc0945137834a43fa890c21301a2448403181b90dbe1b8437186890d221a5435986a70e1a02ac03b82810802367a89ac7930ddd44ce09380710d8e44c63dc86a2a25f0b8c1844d71a25e0b8c6b8512f86120b646b8512d8f9a1e8a895c08d045944a60ba87e0a24f1f3c3c5c7c10f15449637880ab0d2e1aea88dc65f2235448e35886910d860412890c1950cbe065c0cc8ceb199a447e045911aa23b070c0fd511b81e605ba88cc27b222f02ac38491158f721aca889c051013d444632f83eb07ce443e6c890bb1b2d443605c830ea21702c4187510980d6441e0e38206a20b01ac0e382088f3b1f4c2eb869d8d3a1e72881c0db22030ca418550858c4619e48429074a1f701b419c90faa1ff197c87ec08b02dd421e3119086a1f7183c3028395072e0fdc23350cb817a0c2a38bc4810806432a350c6a10e2d074e0e881d30c311a7e34f87b4a1f31c9c18b50f7826a0b4a87ac6230cf5435e86b87188d371ebc34d872b062943ce14d82aca10318ec84042df8c761a0416f8658a1ab19fc86a50f1826a11a2877c1cd006543b60e4805303e143ae317867aa1d31c9c388c7cd0e21439e17382aca1cb105c871c4b9022e10fa870c2e321bf047415650dd8c72436e34090d985ca19623d3c7a70c051d663d887588ecb1f343b250d78f9a1eaa86ac5650ca9434e2b88654a1a31a6c38a82ba8ebf1f343af50cf851602fa866c6770baa1f2c3e68796a19741d4864c4eb218f1ebc3d88772a18b148c861c6730879430631782b8a17f187c238840b086542f600d802f06cd08ae04681c9045542ee04783f106820f6285cc6e90f721c2285bc0b10166135285ac3a51bc942ce03683950c7a0e4a858c73f215f1e4c36645398a72150430c50ad816e02ec01950ab8cce1df43d887c2839b072c0e68618a15301b41f88392a14f179c1fd80bea14b181c3098466a1471a0432e50a18c6e196a84fc33d067e0a9c30c509d80ce036c03e509b80ce0ee403e50998216078c019446b8c0a119c597446588d6182423244d398ee122c63e44cf89a602f426750978842108c30b90930555425633383150f7e1f04394509383de079c01950918f9a1ef2847c61b0c921444846c7ad0ef71f043bd508b8c2e18240d181a505a14226254848ca10f192433c90858f56420e3e687caa1030b8432c507f88ee11f4609464b8c3618a4325507d88361074019507b852e0be4177507988ee12045aa4aad88ee1204556507783f2085a83ac61b0c8d) (ReplayFast.packedGroup 6 0x484436387b90d461b343c986ef2486084410986cb0f521b5c07281710d52058424592451aae06b46a65245a3fe345c0d68d0ea487032c0ca80bd00be1b3c038826504d209b4002803b1a1607fc90f852d0b963512900c0cb2456065490086cf04ca09a466b921f19a94806915821304224802354d22b032a017c32f86a90f261b34908812b19c2111c85d84cf19be114467346a981961aa49229242a403480466b52458dde19b4915818f017a02d432f83d50076001468a924704264912923c0cb032a02f402f86cf03fe09b42968d790b9635c2921c66d2456063c02f8071042608449218d15248b47fc6a85243817a02d48c45241a45605c40ca80bd016a017c32f8cd30106039490886cb0f521b5c0b0924107aa349a920c48b247f34b40d68d22a47b021467884e51a7d48ee1318d4ca4730b64168523785520c9291ac0bd07ca0fa46c68da52467153c2e551bf8cbe46fa688c0bd016a017c037865f1a2a42ec1ec8d1306560cec2288d1106f1441e05c9106a4630e8c1bd518d8a5a08228aec0bd0a7e172a899d18d19e11b3e02f86ab0ede1bc40fd800f000a44ca355c05f0d561b3c8ae511187de4442880d1010401340668085df1a0548be67d90bb19f133b6678921319d948b606580cf19f948ae0d381a519ee35fc2728d7aa453484c69b80bd016202d432f82930bbe36142c083d51af1489e13481c3010a1ae437780ab040614b42da85cb22223692912d17d0dad1b6600a80ab0db21a2a685cd0b229234ca160c2c108d5484e0e49212a4470f646a847438e4a1d0a910c0d9243e34741358d231a620c742ef8292a43f0224126822ca43b177c2e3519ba33602aa90dc6b50155473632f91cd024e022c06f816ca43302348ad5217a3f20c6a90ac17102ea468464a5213811a092c11751afa35e06e28b1c1c722c548460728126897f12a420884bf0919483e0d2830a842f47d410b86f50f6547d630d91f4a41b0bfc139831aa4170be418a52098cd608c412f41c5838a47f403782d9196a1844302814322260b42903c7cf0e371f0438d520580be032c0cc81b9024e45f437052038cbe133a900ccd123ff036412a828ca3fb071416c8cd8a343022406c8255234147e63d7872aa3ef0764158512f8c92445633387ad0f821efa37ac79f0de934ae055911500e531966778b819a5a138c6954853827a0c9234fc69f0eb91c6686384ec838b071438c446b863a0c220e2c65f038a2ce4307912f23e6319409282e7169a47d43d587cd0f9643d425e84cb08d507160e28b8110a62a928fac6230c912e060e28853061235748f9812518ca18bc1738b95170212f487a91f70f952e0632f8b890c0a183c6bf84cb08ce2e028e8c61123a1329e6538d1ea3d30b8c1554ad38f9e1d9e3e0876690a70b8c38cc61123d235720e2c31105f20c248f98c65024a35740e2829705e21c6439187cd0e661eac3eb885305ce2b4a628c27906292b4e875865f18a2181430784bd0996119c62048538c5219220e2c65f15ba214c4ec8311061247cc09282f90c0a183c8fa8ae923f20bc417981c5053247f439887330fae43d425e84cb08ce2b4a8fec061062a0c5c13982710332089409391fba2fa1bea8fcc62306220c24632871923ef1f343d58648a3eb0c4418482e71ab943e68ea87190f9a43e23d7c7b10f5d47ce66d8cb5197d47c607f82aca3df32d466c51ed8ec61ddc3ea47578f821d5a8f5c115055947a6156911319b1479e1ec8d78a3cb08c469b51e38b9a170a8f0c62d098619ea8efd1b51af147766bc83e91b09476e0d2830ea3b306ec1174cb5834632d28ebc08b0cbe00dc01c8c97195203b40c2816ca3ab0a5c17851d38f9a1f2c87a46c18d821eec35251d1a2260ab28e7ccd50b023382881c0b12205134e2698c6a899b056c2668ce6a2cf098c1328d1ca2cb01846a08d3b22ca06848b351bf87d60f9c8df511381da44da652c0b1016a444a641cca5239e320c0b98c86a39f05ec0ba8ca2994b32946678177191109fe2e185cb0b9a0f6c13f51c7a38e0c3a8d8d1b11962065c65951cd824e03940708ca2a397018c35c86ef015616ec10151c9844a02ac36c86f8a25f0b6489751c785ae0c2a348c65f1a7a42ec69d468980c6099c05586b70d221bb435986890e12462c88e82b506120c442d58280a2af02341168231046606ec8ab51c5838614c410151c381564706880911ca37306a4160830ea35f1b848c2c7a90d4d45160318213235d329e6b882670d1a47048e19185237206a465a82c119a60c246778311032e04fc09e8c71194e017c0b99144a3731a348c291c3196e46e40cc8ceea30b01fc041808519a634740d29184a387034467751b98d1a32dc0308d712382099c05586b70d221b2c8dc80610cbe04a422384cf098634b28e0c65f07d20fb48dfcd27217634928dec061015645dc09651b981be03948dc51bb8f9a1c628dcd13719a546de05e830ea36b197c8d9c08f07a946c60cc819d199d46be01c8070a35b349c2988d868d5f1eec3575117a22e09f28d5c65f19a6338429890bb19bd46a6848867aa34f186c87a90918cce42443e551a5a1061de28d1cd89230e366a896c5110c0644b43bc51a180a6027a375c08500c6070c8c582250dd6467e3dd86f8a2034404376518787ee461a8cec19702ea02ac04a919b8d661ee435651998b4a)) (q (ReplayFast.packedGroup 6 0x2f405c80b500be08c490f9213006206ec6438cd1010200dc10880ab03fa1acc29685310f72337c1b9c6a306e51b3e1f78b81032a017c04180ab0d661ee43518c930d9e33bc68c8cec8d9f0fbc5c0819500be020c0558c930d661ee435686ef0352020c05a8d37045a487c11986cf192d324e1f78b81032a017c04180ab0d6a1eec3a286ef035202f405a865f07aa020c1f78d7909160f362c083cc97031bbc0d4870d819633da377c0010dc6332465984e5198d07f689281fc8dc700040d686a9835632fa2d6c0bd2439080605a81bb038608c465c40778cbe0fa41f6922e800701dc10040018002000c67b4077a1720a02001c0010b6a33fc2d68003245602f466786a900ee1b8c132826904da33cc6788d0322560a1c2e346e3a456333c0418195017a02d402f8cf5063a33cc06686e31a06172c2e3852d0b9a0a0438587a90dda07f48c591328dc733cc1f791570d1233c2354d22b199e020c0ca80b100be084c1088cf519e633b4235831d0d5116b6000922b0b6a16b466745b5835a33da2d6c0830622000c00081950162017c67f85ad042608442da830919e633b4354c2b5052648b41348d0107de45822dac1950162017c8f28d4d1a1e360c1468293242647fc2ef9229046634dc64b8d8504d2030c1f791c88b5b000467f831100ee33da1b9c395073a01d213dc7c10f4a180a03bc0e50006000402f865f06120ad403b8cfb0916275203bc195017a02d432f90bb07b233e40188451046204b467886cd04d244d488e40358466088a001ccef00030dcc0d686a9170206b4065922b032a02f405a805f0cbe16d464a91390dde1b8437187a90f261a3c35386cb0dda1ae4386800100e2084c0fb81f519ae355c04180e5015600541f3832b244500060658195017a017c0008003025200d410981f71aae02ac1f391b51aa100d622380cb017a02e402f8077073a00d46858d5704d2462c228852d0732353a01ac037000a000401a80cb032a02f402f826504f60a0405581fd02e217342d685c722411bbe64a80cb032a017c0dc817119461b1c36687b90f261a8c38486b90dde45ec03880350002001401b8c9304f7065405e80b1016a099413d8281015607f411985cd0b5a027c2e38ca0992702c405a80a1192545ee0d682131aae13946a94ca3832a032c0dc8171227219a42da82b50612325419481ad245602c405a805f194603940ba81290986327c68b80530141328e6688ce7098604a407082a9194544e664a80cb2456065405a805f0422346435186a70f721ea436386e10e1606e489c8cd704ca09ec1198235045a335289cc171035a0654072817302ea04a42618d57193e32bc132827b0466329264ac5b5056a06b4065922b032a017c2358cd91ad2039464a8d0d1a321a8c3dc86c70252112c6b34c95a456336404180cb032a02f405a805f2426485469a913904d202ac1f391891ac116d691581950dfa325466b8cd9063a16d264ac1950dfa032c02f808301ca484490286c70d9a05c40ba87b90f2616d435186b90dde34648bd831d1929346602f8211007601c264acc95234234321b9c6a9019648ac0ca805f06e6348c37e8cdb1a9a039490892050d8e05c40ba87b92402325c3518073234200ec68743738d520dcc6914d0781ca020c68c815e86e748ac0658195017a02e402f866d0cd2336c8f2808301ca341c0b8818d031e46fc0dc8051064e1b84371921f0f521e4c69b868f0d4e1b2c35c8269025202ac223922100e600541ce837306560e4c6ba5221816202d401d8d0f04aa028a354c311237e1aa2683d2012456336c0728125035e032c0ca805f0cbe488403986a30f721b1c6835221816202d401a80370142325a8f2c0b50376070c8f252019af635f61d88d7ca39705cc0ba8ca9192e014405051bf856a0c24697cd7d09d235ea68cc65f0dae1ea43658d07825233a622384ce8d530c44065922b032a02c402f86a90b6a334c04192110d8e1b343dc87930d5a1a8c35c86ab015633a4682803b00e208546978d1f1a420a34910823324023232674c0cb016202d402f8ce900e200d401b8c8d2342027c68f824f22cd33a69158cd301060c4406580b104e2347c8d0828d191a08cc367c03724011aae8df923e8b6b48ac0ca80bd016202d432f86fd0b6a335c0e286ab19a2484c1498ce90bbe33ac1ea91ce8d57032c9158195017a017c10881bd0d9e1aac136876f19d61bc48e545b5832a1bf468380cb00be020c90886c70d9a1ee43c986a30d721bbc2da8c9322f600dc10880708dfb032c10982650d9d16d602f819524221b343c986ef0d8e1ee435186ad1a0e032c05e85b51a321b3c038826d000a00ec37e91cb83fe14b42e54d19819602c402f8211051a0a4c1199241239609b437e85df1a86484c68c5241810602d40dd80050462323c900c1750125472e04181950dde02f4101852d0b96472c37ecd452426346a2dac05f032a484436687930dfa1bbc35c8083019602f405881c304d202ac101852d051a172c1198225244e16d40d68d849a0f032c0ca80b100be480404192110d8e1b343dc87930d461ae437786fd2486084c108917b243e0a3414991ff0466341c68c81c304d2177c11280ab040616d468d517b832a02f468581c304d202ac101917b0a5a172c6ad46a9862248ac336818f24824804041866d2456063c02f81952402) (ReplayFast.packedGroup 6 0xad410685451a8506be4d6922b000248648b7819500be2bf44dd8d07035e34e46b8826b01561acc35b87b90f521b7c3658caf1986332466b8cfe998732bc0009219135a2bf49158d07035e34e46b8826b137645bc0ca865f0916330c85d913b1989330e4d6922b000248648b781952276330a657d22b000248648b789ad1376065402f8afd1a0e06bc69c8d7104d602ac35a87bb0df2197c0b881571a2232bc6c64d1182ae05c49158001243245bc37789ad1376065402f8afd1a0e06bc69c8d7104d602ac35b87a90d961cf435a87bb0df2197c245910f217633ec662817302ea32b464d91a1194a08cc688510f82aa065466184cb224134e63778001245606bc8ac89ad017a48cc6af4d07935a06a45c049bb817a197c68391111b1a48d44dd4d07a46636341f08d88995f33fc85d817302ea36546578c9f0b023294119822699bb197c8874ccb935a000405e915d2466363a5c0c65f1aea35fc85d848b1af12bf6348848b1a8126b69158001243245bc0ca805f15fa332c4d68ceb19aa337413580aa935b2bf400092190cbe44f44d68b39170206b469b8d8522c233062c08d789703197c89e89ad1672446c6658afd06e248ac000921922de065402f860d0c0a06bc89a8d71015616cc2d28b81166e2cec89c85530ace039458283a7198d26b689e911b032a017c4d68cc1035a341c65f4cc1a236332c57e922b000248648b7819500be06bc6b88cc1015609ac69c80e51971330666089ada236332c57e8155135a06b469c9132a27b44f488d8ccb15fa48ac000921922de065402f9155170202ac8c4913586e2197c302860f08da06bc89a8d709703446c377922b000248648b781950d6a1eec36a816101ca2e0465f5155a27a446c6658afd2456000490c916f032a017c0ae9155015634e48c4c1ad22f734dc1358d849a73000490c922b032a02f405a805f0cbe06bc6b8826b19723504228848b224234f436683d90f260cac19d873f06f20e8c69c5155832a197c35b87a90d96330425e81ad0d531aa4674912099831adc3d486cb0d661ee436f911b0dde0004915819500be06bc8ac8cf51982335e0dc91552421330688d8ccb000202f405c80b50cbe33242458cc507b2335c19d8cc0a237332c57e922b000248648b7819500be04940d486a91a6e361413580ab0d6a1eec3a29161223635e28b0d22b000248648b78ccb032a017c57e8d851a6e09ac05580bd017202d432f83d919ae0cec6b9513d82ae054c89cc9ad035a2bf44d68d7103520dc400092190cbe1814307846d226644d61358cb91a8211442dc8c32a26726b40d486ef00024564665922b243245bc0ca805f01561adc3d486cb197a44842288d68935b05c46658afd0dde48ac000921922de065402f8d371b0a33dc135817302ea02ac6548c970d6a468465287bb1a1e08cc34586f9135934469158001243245bc1118227037e346c68b85811a2133766658afd000248ac05e80b9016a197c6ac83d919ae0cec66e4035837e00d2890c05f0251441e05e80b1016a197c1ea80a11936122c64f50b988a233126acc001243248ac0e291cf19d533be2c083ce99db02c405a80a099af1adc3d4873d065600c402f83a3231a0dea668c2b5040d332e57e83ed194735c46c24afd817a02d432f8afd07ca0f7c1ea8d9295fb1bbc000922b15fa336c8ac8cd895fb02f42e5852d000245740ca8d831b3a06a40d683a719962bf46d145b58b6a33fa5c9d1591ad12bf60728afc9703456465e4afd80be2bf2377c0010dde3534346915d1ab12bf6228812921620dfa4e5d1b51b0d26ee85d8d94935b000490c8d37245645bc05e80b500be197c01d81bf002a0894195858123cd1bbe0009219017a02d432f86690cd62e042e3868d064e1b8c4dd89cb0dde09e46c28d371aba360c57e8031038e0f6412d8d790b0226b257ec0012456336c90c916f032a02e402f8209040e151415a82c31aea32fc1f691608ddf2e0400080bd0b8e1a3433483271376272c90c86e32456000490c916f032a017c66d8d850b5e02ac3779118939702f42e3827704ea272c6c249bb8cd2000405e8b810b8e1a341939219194626ec57e8b93043a34da4ddd21904e626ec69b4ca38002486405e8b810b8e1a3437180bd1b0a328c1f491de994748ac66d8001243245bc0ca805f222e02ac377c2150d6e343c37787a9220e32fc36582b524212e06334866b170217b23a0c7411b220f946cb46a98d5235fa64ac0011927486469b4b818cd219ac000915d0be11bbe6878d5d0586441a371d23b1a6d000637781a90002348a2d6d13d0d6509f66ac853d1a9d00065c080bd04fa172c29686ef03521b8c000819500be47cc67b91e51afe020c0658c9303fa084c2d64c938cbe0f9c1f58d79217635d25c0c27d0dde06a45c082650b5b35342d68d8297031bbc0d48d2284fb1bbc0d4827d0e1f36141368d2284fb1bbc0d48d850dde06a4371827d1afd1b3e3878d9484fb2e0437781a90d9e324c64a8d23194609f410982111a15328e0d491e484fb0fbc0ca805f010602ac35987b90e1206a40fe80b51a6e353411682330b5609f264ac6ef035248ac66d4c938dde06a49158c9319b51b3e1f78b812456065405e80b500be197c36781c519a632548b78cd5239e02ac2c090bb07b21adc8d58cdf06560cec3d48cdd0e7a48c264ad22b032a))) (q (q (ReplayFast.packedGroup 6 0x16b60008cab06150dce041800100be02348ad8d2d04620c3c13681bb03920ad468b821103f61bc43b786bb137602aa0aac15500290566916837302a205642d68ca304d644440cf808300be02ac35b87a90e7a33043468b8115fa35ea660c1512222020c0cf837302b216b4651826b00be02ac35b87a90e7a335c6bd8b2fa2b2358a2d6d22d06e60544651826b0cbe056485d9111033e020c02f80ab0d6e1ea46608b2f0b59329e6538d20965f1bb439e8afd165d16b66518d751a4a16b46a74cc182a24444041819f06e6328c135805f01561adc3d486ed0e7a197c0ac90bb1982335e32f90bb00022bf4665cd750616330e18e8d5e99832cbc6c44caf800232b66918cad0615325615a830e965f09ac000805f1a5235ec0e18531061e0ad41014afd80be0e9c047865f09960de419583d686e7197c0ac90bb02a244440cf8083000218143078ca306e6486457e8d37061e0c2c38482b505920c4465c846d19e203942289205237a055c2dc8b2e86e732541b98158995b0c7469043738cbe023c1b94c9b8b4a16ac8cc81571329325632f815921760544888819f0106017c6a28d1d1a6e09b438491970d96000418782b522ca32e48dc8d348e13033406180cf1a7e354c90f8c9c8d7b00dc04b4373846200c41eb415982a2122c6cb81591a7a09ac888819f0106017c1b980ab019633ea1b9c1510916365c0ac8d3d04d6067c000805f0d6e1ea436586ed1af20c3c18582b5078e1af4693415982a2122c6cb9111033e020c384815906e51c2606680c31aa2487c64d45ad84261a221b9c05f011a456c1188d27004600c40dd81c904da3454055821100761acc0fe87b90a5a0dcc8d643c780be44741098d61063a35420acc0b702a2122c6cb9111033e020c02f915b0462349c0e4826d1a2a02ac108803b0b59054632f83c7098236546cd83dd02b205446a087091377065c67f47098b9614b42608d95000235fc18789bb0e121aa61ee805f06661aa2384cd8d0a7a368a36ac05f0d530e9c1bd41518b8e17342608d9b019e1aa4041800100be19ac046915b045a08c469682330046072405f8d17051208446ab826104ca445c04d8151120505662608d951b3602dc1fc8d8d06660e9c6bf81591a82325436a91748dd34474374869705031ee429687090502170a64ac00106160c3c1d384c11b2a0ccc1ee80cf0106017c4dd837b0a5a170c2e68c9504c6355c655c31d1ad132561ee89ad81561acc3dc89ac93770ad46ca83dd019e020c02f873d0e7e1ea43c986b70d9a02ac1348d2d0d7b0b24908807682b3000418782b51b36033c041805f22b608c469681bb0392345c108803b00ea1a8c3dc8687002a05640aa86bc835f06bc05549ad8e9a101a3a0c21303f91bbe867831d22811aa60ab815d0d521bbc66480011afe0c3c18582b50622481467f42818b9a0a02377c65f078e122c354815d02ae000403b8d79061e0c2c15a8311240a33ea354c6a91afe1b568dc8d688d7b366c04183dd0d7a350413491c28d7b366c1ee8083029e19b48ab8d57243e063c48246a98916197c1e38d7923723582348c08d046200c432f83f507b10f1e04783f507a906be35b918500e9003e9198d888003003c06680cb000233cc0d7915919e906be386800f800248ac05e865f135a003c66f90bb2466356201acd75217634dc6c283cd1af1003e66581af035a02f432f800f006a42ec8ee4035a36a1d02007c3c7199602f400089ad035e06b401a800f245648648b7819500be197c05586b30d6a1ee43dd86a30e8a36146ba90bb1af24804677800700e50f1e66580bd000226b40d781ad006a06ac90c8691195d06be0009219035e332c05e89ad006a35c413586ef0447456469a41af9996000437789ad1376003c915921922de065402f80ab035e45640d48d712456000490c916f032a017c05586b50f761d14007865f04460f1c85d86a9002203946778cc48d530f1c111865f217648ac000921922de065402f80ab0d6e1ea436586b50f761d1435987b90d46003c65e9121088e1aa46778d608d5302f405c805f0656001c1c9839d00e50f1e4d68d5e844700040dfd2191a6906be35a87bb0e8a1b548b781950cbe06bc0b080111a6e35d46c290bb19de35e20d7c0b1016a05c48e58cf682bf1af405540779992122c662400f935a000405e865f035e06b401a800f00ee42ec91991dc80ef06b44d68d74806b324c1358d7524663612007c035035e06ac0d689ad2456000490c916f032a02f402f865f01561ad43dd86d50df235d485d923300ee06fc0af800f01ca08a48b88ccc837f06bc35b87a90d9606b425e81950cbe05743544077835a325201ac1af035600d466581bf00ee340a0dfc001243226b434880a902aa055c0b886ef245645bc0ca80bd0172017c0b98175078e0fa48da8cc5195a326c6c391a1194a3454119803b037e088c37d87a90d1e1a9c365801500e64484195839d088e0e4a1e3c15719ba0f1c58c46918d220fa46a24035835e06b40009219199645ec0d781ab1996055c4d686ef2456000490c916f032a017c32f80ab0d661ad43dc87bb0d461be465780352176055c0d68d85198248ac000921922de017c1148005240201ca01ac17119f205cc0ba8cab1932468465280351a2532be9158001243245bc0ca805f01561adc3d486cb135a02e469d8cb92422) (ReplayFast.packedGroup 6 0x34840008007061e0ad4185831d0622020c02f826d0a6202ac36a86b304221ee467a8d0d0dbe48540dc40138002001c185831d0026358a36ad1010155004e00383fb0daa0fe4000830b063a004c6af46d5833e26ea009c00700020c2c18e8d2107f6001c000830b063a35a400383f5016e0004185831d0106004c1348b931ac20ccc36a86a8972714b42e185df050e08b46a146d582a2020c5c9401380020c3c15a805f01561adc3d4873d0dda328436a8013040532862d0852d0b8613946804007800e35ea64cc3db0cbe2bf485d8d9b07ce364a003c00719320f6c3e54c999a46001c3e5815101060fdc1fd83f31aea328c6bc853106662e4c3544c8f8e7632363dd874498b7023405f400782a2020c02f865f191a001c3678d7f1a4635d40cf90bb1af2316c38780ab0d661ad43dc87bb0d461d141e48d7d191d316e62d85c68d9f197c1f083dd0d9d325e02f80ab0d661ee43518075000a07f264ac289017d001e64681510106017c32f80b707b635fc6ba819f21760fe46bc870f194602ac35986b50f721eec35687450792001c64a83cd1a6d325690f822d192e08cc04b4c8f8cbe42ec6bc805f0656001c19780751ae608446c18d0f0766147c02d8368991b020c02f837107be0e9c6468afd0e1e35fc0cf80ab0d6e1ea439e84c306e20de41bf832b066614bc8d68d96991b0e9c1ef808300be35fc691819f191a328c387853101561adc3d4873d09860dfa646c3df02a2020c1fa8d7906662e4c354852d0b86316e2ef8d8297271cec3dd874507910546916815093fb00041858669238e0ca24fdc0010cd219ac91985c70b9635d429f830b198617c2113c6690cd617b430686051a4a353c2ae82130ba2089a29ec65f09a909f605591770251000e000805f0cd219ac185830f0b8e172c18882b50b9a17c4296853d04fa349410980028f97197c00084d482ab19a43358b9282a3197c0a8800102aa1352384c14f032e46c467b864785920c3a297c65f02bb023c1ec415582a2183430286690cd60fdc1fd8ca302aa35d464c815d1a9e17b434685d11a4a1574109822793fa16cc500415d800205441fb8ccb02ab05441fd8ca307ee183430286690cd605546bd815d1aa617b43468d290aba14c410989fb0b4a27f20aec00102aa35ec0adc30b063a358a0aac15107f6328c1f983db0106017c334866b074e0554135815d0bda089c3468d791a9a16042e88b4b02b626b2113c15107f619a4335815d0bda328c0aa826b074e0fcc1fb83db0106053c02f860d0c0a15741148581044e02ac0ad84cd991a16ac5a542298002017c6a88d27235a084c62d42278d6e1ea439e83a700be13320aec15107e61c240ae8d7922b235820aec15d0e1205441fd8ca302aa09ac1d383f707b602cc05d84bd0106017c334866b066616045848227168a14bc2d58b4b0bce15b42b88b3f04122d3430e81bb21ea08a43e586fb0f9a1ea43d5873d0c8e11dc1bc4227874e2c2430686050a5a154c35485670e760a443dd82330df2089a0aec70902a20fcc000815702ba323c6bc830f06160ad4164831119f648146624c8f87b6020c0a883fb19460554135805f02b602ac35b87a90e7a0e9c266c65f06661332384c15102aa0fcc0008709191e35e4185831d1ac1323e0a883fb0c0a0fdc306855d194600042c08b450a6232b2384c15107f6328c0aa826b07e60f6c041800100be056c05586b70f521cf43768caf038614c43548203192a35e20aac15107f6055438492190d1a34da384c15107f619a433581550bda0e9c65183f307ee0f6c05b814f0c1a18142ae8223045a08cc0ef815b191a14c43848d1e991b46645a341df8e82020c02f81df1aa2349c10985d1222d1d06133826d1a3d088e02f806f1a663474109853122d905560aa9219044634da0aac15107f6328c1fb860d0c0a15740aa8b190b662c5a0aac15107b6020c000815b02ae32843a08155243e34dc185831d1a6905560a883fb19460fcc1ed8c8f02aa3232650c15107f6328c1f983db1a7a349c0aac26d02a91d0601b8333012a1ac43d4873d0e8132661fb8d8895fb18343028afc991719a433583e319ba2e4e2e385cb0a7e17c25c0c7cf0ced2bf62e385cb0bbe15623a0c05f0cbe0e9c26643d5811e0f52372c08f0cbe0f561f983d4899b33a41bc41df8106017c05584cd1a3e023435987b90dca08b4118823303760724682803b042a077a266c08d00be02ac35b87a90e7a14c435482311aa606ec3a04155811a020c02f80ab02a20004909921f045a08c411981bb02aa1334378c65f0d7b0fdc26a44cd8d661ee435680830d7a32620aac08300be02ac35a87bb0d161acc3dc86ad099a00ec35d8d27191a0ccc0aa46bb80be14c410881fc899b1ad43dd868b0d661ee4356808300be34546458333006e05560aa809286e70dcc1d48da086e7023402f8075006e00ec650918f1a350566334866b0b8e172c29e85f082a3197c0a88159099a42ec6c683730d7635fc4dd86899b4a1a2413583ed0106017c0e185ad0a621bc40fe47098cd219ac2e885ed0b662d2a1b9c15102b2369432f84cd217636341f68d410e120dcc6bf46f18426355a266c159099a1aee0658cfe899b05440ac8da51b2a0fa46bf83731a82160426686899a5a2e4c34644cd82a205646d283731a82020c0a785ad1aae084c34484cd1371)) (q (ReplayFast.packedGroup 6 0x117465f4223801e088c00381591ae9088e1fc8d74801f001c0a8865f0c1a1814334866b06e208a42f6800f0d1a35c42ae828103be347c29885a51895003e00780010cbe088c26a86de844708a4141921922f6001c1118d4c8507001c334866b045217b41b881510c1a18142ae8ca31a9a0a062e881de8453003c1d3800702a2197c334866b0b42171c2e585f10ace157c2b28bbf178a18748434013800e3532007c00702a2197c334866b001e4864009868d0bda353411486df194634dc1f985d104ff35e42c08c4e8453001c007921900261a346a6917b04470e9c041805f01561acc3dc874d194600d62e884068027003c00083fb00261b7c323917480270fd41fd800f24320e9c1b8800702a2000402f865f0c0a183c009830b061e0c4415a82bf059211b401a822904c6088c619821f165508a61d380070106017c05586b70f521cf436589bb044635a413f90b88447355c2288cba806b0dc46a08d3d19720ccc8b284510da21d0c1bc401387ea0fec003808300be004c91d80ab1afe1adc3d4873d074e017c6bc833309860de2009cc93001f0e9c1b8800702a2053c32f860d0c0a19a4335800f0bda15740d78013033e328c0ef85d11a9a347c6ab80350a620fcc62585810451077e32f8c4f0b66313201ac05f1a3e342c01a853104221a5a009c007001e06bc041800100be02ac00986b70f521bb40ef830f1ae20ad48e28ca683bf001c00781af074e353469180830426325c2988ca2835f1c3c3a08d708027001c05b814f074e003c0d7822d046208cc018808300be02ac35987b90d46004c11181df1a62084c1b942238cbe0f5a0d7c3710c0a18342ae86690cd617b41118d448027347c6858d5b037a1aea007c3a7000e000402f83fb001e029c0cf86df1a5a355c185830f04260c4415a80130dd23502009c0b7046208b40dd823322a1003e1fd80070106000402f800f061e0ad40098d2d1aae084c13280ab238206ba009c0070026086c140916704d2347a140c0130002003c18782b506160c441fa83a7000e020c02f80ab0d6e1ea439e86ed050209fc1e38d2684ff020c02f80ab0d6e1ea439e86b50f761d141d3815106661aa41e783790a5a111c13f821d19310a0602f8d5106660de46a48451237232ea009c001001e0c2c18883f5016e0e9c003808300be004c118822d039208cc0d7828104ca349c682803b042a01d435186a70f721ea439c870b0d520a0c29691e28503001c02f8d1f1aa2342c199803b042201d435187b90e720de42248d54835f02dc1d3800106160c44009822d04660fd402f80ab0d6e1ea439e86ed006a09fc88c852d04261aa4693403580020c3c15a80b71a3e342c10891808027017c6998d1d04ca084c0558c9705021aca007c0b7074e001c041805f001e34dc11881c91a4635346878265042600ec0d7400f87ea0e9c003808300be48ec05586b300261ee4296874d0b8617342034007800e00d41ed81bf0b5a003c65183e90a7916b60df83db07ca14f68da8d92837f0f6c1ef83e307ba337491989ca806b00d40038b2f1af600d600380010e1200d400392190002197c2d6830f056a0b240df86ef13f635c426a808300be350429e826b22fd1bbe0df85ad000e000418782c9056a456401a92191726328c91984e519f106fe2d68007006a06fc8ac87cb1ad106fe2d681bf06e2001c000830f05920ad41859159006a48640a8865f0c0a183c25e8b9308da328c64c85c70dde0a1c473821d106d16b601a85ad0f9635fa2d6c4e519ed00d60039219000200d418791590e120ad416485ad0d122e4c6b8453d80be14f25c9c08300be34d413580ab0d6e1ea4365921119791a261fc8d5e8b5b00d40038001061e0b2415a870922b24864041805f0cbe0e9c5c98d710b5a1a241f981bf04d602ac35b87a90e7a1b2c67489bb86f20044199812d198906fe0039159037d1a263448d408b5b0e9c1b881510106017c302860f097a16b4236826b01561adc3d4873d22f2197c4dd4b93806a001c8ac83fb1ad2183c01a800700020c3c164860506e20fec236870924320544041805f0cbe16b45c980ab1932087c650c4c31865326632f84c316552e4e1fa8035000e000418782c90e12017c35b87a90d962e4c66280e508a204a25c9c6b50f761d140a8808319311bc614380a28b5b139467840358de200d436f83f71ae900d63788007243216b48bd81510106017c32f80ab0d6a1eec3a280348de3001c0a880830002017c1d38b93033a1b7c65f83f31af20ccc1e487470f521cf43784b93800e48642d6917b02a2020c02f80ab17261ad43dd87451afe0fcc6bc8c9986660f225c9c3a70b5a001c0a880830002017c05586b70f521cf46518b930de31bc46ae4b93897a0dc432f86050c1e11b465f8451137730cc2d9837e8de301ac1618207041a00b42968139088e0dfa36fc19f1afd16b61fd8cf709ca35fa29ed2111991004e35b87a90e7a1aa46bc400780021844302800706160c3c18e82d300260f6c29e85ad15fa461c64c45ad9ae244441f691a28a7b0f6c1ef853d0d9d056e2c08d348027056c0098007000214f42d646d58c36421a009c01302b7001c000815a8027004c003800106160c742d686f11abd16b613684e50b5909b6000830b063a33d2009c00700020c2c18e8013032e33d2009c013000e35c4000830b063a) (ReplayFast.packedGroup 6 0x6b423580088007001c0ad800302a20afc235830f0cbe2b741ec8049035a443488589f1035e056462581f918c9056630686050aaa05642ae415182b647f415f800702a1000e0ad91fd057e001c18781ad035211ac336865f0c0a183c0c78003131206ec2338ca080070afc18781ad0005056e15f800708d60f640b7815b035f012415f830f017a02d4184910b0de2171a0adc15b1ae105be15f800708d63364003866d057e063c0b7846b061e06a40d680bd0612197c69a85811ae2171c14381af127a087448c41af8c0a183c0dd8467035d06ee67f8175193d06be32f8c99043a130c537416f857e054618781ad08d6000a004c00319b1001e00486050c22001c0a882d28133197c04c84cd02ae326c4cb41518c2202ae09d82ac8133077c2d58c4a80ef16940ef400987b2001e15a82bf010e19b418e82c1061646c40d680770012001c909921f2256063c11980990081001e15a8009057e0c7418580b1016a19b400380ab0092050413240ab8cda063c04cc141190625c2003c2b500120afc18e830b035a02c416091b1079a021c0008c7118fa31cc1f3826903860a3411982250df21eec35a80070155002603b82bf063a0c2c0d680b5058246c41e680870cda0024909921f225608c40c78233003a01040a091cd19061b1c36587b90f521ab436b8099199e45342da40998466021c0a88099190d054604380e502c2441c04cc0c5013101060008c6b18da134c6378c6701ca01040ba80c50126058435687b90da5002615f831d061606b405e80b1017202d416091b102a200240b782690b02087c6698d2d1ae20dcc24585cb15fa01f41c68c9882df0afc18e830b035a06ba004c2bf063a0c2c16091b1016a054403b81ad010e06bc0b782810376333c2da814101ca0f9c2458c83001105be15f831d061619b40b781c4837702f48d883cd0cda063c13f8141239a1b343c986b9244e1aac0554151800231c463982690b0206ec6404077857e0c7418581ad017a02c416091b1079a09bc043865f196e32c46598c630402332403b83e7051a08cc29e8cb902a209a45c4822516720be437d86ff05da0c543d4876f0e521bb43a587c104060f3c3d2862b066a0cdc301453d857e0b0418e830b035a32c403b8cb30cda197c90f818f190a05d44b54151810e32e40a882690b96331c29680d3224a080a22ec0e1024d0f660008c74879b01840318cb68377021c031800118f2001c1ee80ab0d6e1ea437683cd040606ec0e1823118e50f36000852d0b86177c63f43c7838e07c21b9c04b009245cc6418936857f34bc67b4283871a11a2140c27f19fa0324644427f81a6031464e426d800231fa132c18d014108a60338228845b0fec2e34229809a01f2113c3f70ab9088e2b3807c83f704fc16a41c5809233b20d7cd3f19e213946a0416f828206320acc3b700f9004e8cd8096800f000463680d318f1000e2458d688003001c0098001061e0afc8e8800281bf1e4c3624003800e004c000830f057e000c66c4021a41e476c18e82d28027004c4fe80068027001c00180010c221814185830f063a47bc16940078006000432f8cdb011605bc017800707ae35e2003c00323e6336c32f808b000205bc06f8021005a001c00981c5010e056469192191a6e1b8c2c08ca3044606bc02f81fb0155088e1ed83e5246635d20fdc05f0d6e1ea43658cd1024d056600191f302b206be0cc8cf682b3001c6a6800323e6336c32f808b000205bc0768ca90026451435187b90d8e1acc132808701be017c055812907b60f9c22384d91afd05460a88ccc8027032c0668cf2800f000c0e2800100be197c0098cdb23e6328c045816f23ae00bc003808504d616046bc90bb07b235d41ed83f3245a35ec6bf83a7034234aa0a8c5811971004e00180010cda197c9168cdb1af6022c8a1816f004203b40a8800323e6336c8eb805f07b60fd41fd83f91af235fc6ba83330025054605f80d90325004e1d3845100e60de4007c7490d45001e00180010cbe336c69b808b230605ba001c0030196033467980070006032c13640078e1a000e00389fd1af6001c32f800f07b602a41ef83e307ba33746458003002642ec6bc401387be0f7436786e51b0d003e00381510cbe19a433581590bda004c3468d71001e17444f98213194d003e007800702b2004c3468d71044e06bc041814f0002017c68f81fb0156067c8b591871aad07ee000805f0d6a1adc3dd87a90e8a1bb41118d33011a08c41878d0b03760ad410881fa8447197c85d8d5102a2020c1e64013800e19a433581590bda003c0a88013050608b400980070cd219ac0ac85ed001e0544000865f044609fc0ce82290dbd09fe0ac870f0026001c334866b0bda003c0a8808300be328c691827f0ba20a04109808d0a5a445c0fe823323b108b600980070cd219ac0ac85ed001e05441168283a43209fe32f8ca31aea34dc2e890bb04fd08b600980070cd219ac0ac85ed001e054411183f70dbe197c0a8800f02b2001c334866b0bda004c11190bb0e1e02dc041805f1946348c6bc85d10426313c88b8581046608b469b42238c1a18146c8855d0501056600780070002088c187815902aa0afc3444159800e0a0c1b9800304ca0564692437380020c3c15a808300be0fec1fc8d251b1a084c132819f22ae02ac8e08d3a8507353c1fc81588453)))) (q (q (q (ReplayFast.packedGroup 6 0x8741e791bb05dd32c60ea81d70c3132be072827c995b138c2748de8995732ac27084e91e6932ae81b84e51e6532a63158678994f3fb41d68ffc994716546354ca1a3a61eaa64fd08d0c91327617f831688b7108422d83450c31326e1c280328e0301a43804c9980b61bb264bc61b0c960bfc88a4c938ec21612645c5d719131a743d94ad395a61232380c06d08c9127624e8700990f16041e54c858c060f5a360c4b70321041e1d7843100e61b040834c8381f243f213ec06104f9320602d803298ff141463ec63f0c3131ee05985c698f302cc104801d00f931de0d180f3027120de1f8883698eb06648bf812a98e7036405147858f0a192a638c66518d2130c3aa8c6fa10619da636c93906022bc2635c4f70a2131a6205846f0869319e3bc8c65a1064782631c5ab1ee9312e29a849f0ef130ce332875988161d625c9c4f722592e2630187d48eb311bc8f084350eb21f42597c2e723d52cae31d856b0cfe195a57ec41f04c92b76076816693fb169433c49fb8c16439a4e5c43d0c26148a4ddc4190879265e17c82f2906f0d040ef47cd8cfe19d21b7c59b0be10d961b2801f06dd1f2e1e6869d0bb51f2602a833b06cd1f1e30a85288f8b14f41eb47c38c7243623e0c4b5083210fa2c4c5910b111efe3ab877b0a1e17f421945878b1e161a3dec1eb05611eee2b685228f730b8c15947b1826a190423647a98c820b423d3c35d0f4b105c22047a3898611dc276479f86ba11123cac6130a4a148c02d833d06cd1e4e20b843e8f1f0a6c157478d8c8204d416845878b4a161a3b9c35d2189123e260848e8ea71d4c3b947898eb210d23c3c62320ea1e163d590830cf51e0e34186748eff09e42ed477d8a061404019475d89621d723bbd1f9062d1dd609082b08edf09dc122476b85c60ca23b1d11520e9162604380850b111d863d7878c8ebb020c0408301036e060a3a9c7af20e9162627c85888e9b0a5c17b474b80aa02822a6c54d1dd51d16357873a8d5b457c356409382f6024a3a0c0c70086004a007c03d07460dec00780728e7b068c07981668e73036c027909a8e6f07c414e82ac812f032402180968a9b059c0b580fb04010016357919f00090f862a683e107d640f22a6d05707be40fa2a3c5470a9a1862399c08903211cc625c86748e4b0d141a186188e470cfc1b3471581620c1a387c0d90ded1c3614d82aa8e170a44384c68306491c1e03481a9017d1bae01b83ad0dd51c1687483148e07177c14846ff80920282375c6eb00e51bde02986f68dfb014405046f98526167412f46f784aa028a378c32d06f11bbe07581388ddb0cfc1b546eb8d4a1abc04a46e9825242bc1ca46e781620c2a372d1bb079d1b8e16b830e8dc30ce41b346df80620da236ec1cd03e10586094922502c11b5e196837a8da716541e946cf8d7e0412002c093000a0892366d12301251b2e20a8689062d0cfe19f833d0c311b1e33f865c8d8b0f5c30184ea8d87067c89d40138102004a0fec06303f91aee062919c8d7306648b446b78232426222ec19908b9088e03382228d6b066489046b383321bf2355c2690dd501d61d890b480bf017c03a407380be01ca289c61d0a25025e0408096844b02141124161810605821bec06506f90dee032837a8127020404943cb810e0f2a1bcc06506f10e06032838086ff01941bf41ff80c607fa101c063040504b6030812c82530184094412b80c204aa093c061024d0f2604383c8812b020404a44378c3e10da21ac61f0869192630d86488c9b186c32644338c3e10ca28ac61d0a29143e30e850e8a23187428846a98f621e9a353c7b10f091a663d887608d2f1ec438a46938f621df21e9c7c107a51a3e3e0870287271ea41c9468b8f521b0a19bc7b9066d1a2639987308d0f1ccc39146678e661c1a323c7330ded180e3bb87748b6b1ddc3b545ad8eee1d8a29ec7770eb9134e3bb86dc899b1e7c3c744a58f3e1e1a251c79f0efd0e663e6839889431f343c4449f8f9a1e0a1cbc725072d1276392879486e71eec1b9448b8f761cda235c7bb0dcd10563e4866687af1f1c33343d38f7e199a1e7c7bd0ccd0f363e2866687371f0c33343998f46180a1cbc7530829005634c8014872b1a4c00a43938d1e00521b9c68b00290cde343801480e3032c02f8070866b0394030915285db18e432c42c18cfe434a052c0890149028e04480a2840f01ac1034281811e0f4a13fc08f07ad082e035820a841301ac104420d80d60832117c08d045d099632f849e8463197c250421f8cbe128a100c65f0939077e0368394827301a409c40a18112028204fc089013d01f6033807c82d3022c0b441678116059a0b6c08b02d9071632f84a4837701b41cb41b980da0e620d7c06d0725000e1e2800282df0234118415b8c6e43520acc34121510546026909c8003000463e40cd800231ea04cc00118ed01de37081b880e346bc03840418f3e1c12010c0cd22890026036839a800f135426b841f0945000e15f86110c0a000c65a802080070afc043866d000e0c3c885910d061202d405e8195035206b40019213243e44ac118818f04660a1c00e85c71ae201040ac8009013247f2004c2bf000e442c886830f017a0c24001912b050e171c05a8231003a021c0ca81a9035a484c90f8233008205646b8800900ed0106000804118d1002615f8007061e) (ReplayFast.packedGroup 6 0x156c1d4846b080a00046a2806b0552208435acf6104223e122adc46b1a8a156c240847b023a23622adc00100da4112235c00108d6398a2abc55b0c0e155a235c00100da396c000839d004a005c1d18e5706d201ac725851f1c920844408440580d2019c0a543ff87463faa000c001017602e446483b109ae353a0f0c6230ced000646483ad076200041ff8405073a111c0368025002e413c8138f3906d201a40368ea500d63e04011850b0a3e3d7c108803b1a3206f435186a522be11ac35a81e1001608cc35c8269045e3e92464cd45195e12044644caf8002019c0368de29187126c26a40018806230c0008cae9a6f009400b859b06d132be1d38067074a37ba000c3a5074e000434180671bda02e405d84d700ce34dc320830d1ba900061cf83a7074a019c0008ddc87930ccc1e4451d833a32ba000c025002e0e741b3839d0a3a0e946a78001017602e426a8d75896a19d2000c0bb0172019c32f84d50001147601280170a3a0da26b9cd551b9535a625784ec9ac303fc0a14d5f8b36148a28ac5990a29357614383289ab7019c03481429ab312a48d44d5786a60dca6aac3a7075a3fa26a9c745012935462cf86749a9f01b40338ded074e41326a6c40b08653516034806705ce052a470c2790635003e196800e910f221c13c88e09a8701b40358067074a0ec46df489f88de11ec44f4d3b81720c3480a4d37817602e4036806909ae34dc26a4d3980da01a420b84689a6f107c2344d35a1d60c54699c6890fad34c61078dc49a5f12e41b34d2d896e19d2695c59f03d61f1c1554d298b3e14aa693c2111bd5349627f85589a4700741034d21a15a077a1fcc3f903bd347e05985ca9a3b0cec0ae4499893243f268dc1d3040d04b60ce80e5025917be1a48618840709a410145eb8bd619bc2f74d17830a2b7268ac2b5061e374a0b0c19d01ca05cc0b04d1381ae01f2688c14f05e133fe03480670289330e20b8cc18c82186247ac35111e713e428748dd85b243ca42cc3510f7d1d662578758909313fc67f481d853e044c158481b86b20d8401945c5999a0b8c05b80b510b2171440d830f0b9616ac7f345c59092171440e82e3016e02d466188dd061e135c2618fe28b8b07e4171881d1982333466780b70b8a207442c8029040e001c05a802b0c7200241878e7f1efa3ddc7bd85a3089a237a42ccccf118d21562d98534903b3334667881d0fca15ca40ec029040e333466782e3103a216440f8d0d11e920766668ccf05c6215440d80b7103a17142d1900a90ab333466782e3016e023c04688551f363fec2e288f30b02402a42acccd199e0b8c05b85c50052081c68688552015343e349879a90ab168c42a4d0d83f23dca685c6371a0f1a0432b4d05869a1102681c0890116062a680c61b090212c43b14ccd999a219267fc5630a4533b6257861f19d933ee2928cf38c2a0aaa666cccd19e6233228ac1dd0a2933ce171868119e533de31b865699eb1eb43244cf3816a33c6187832499df420c33c4ce98b3619d2666cce9199a1fba674c84919d220c2676c2970fc133a630d88bf052e12c43f04cdd87a61eb432647f18fe210523f2c089011a167c3f24ccf811202341438cdc9977022404584b9024206422a6c6290c910a0e31e8282846302dc05a808f0116153426b823091d3186c89748e789f21442446c0b5061e0afa404c593117d1fd62068434860f023c04584b50832087a003c307016a3334003830f004e02d409c87f5198632ec40447f585d2333c4044307800e33344328027016a04e418387f5199e0b9c40447f5919a02dc05a82ed0ce219fc2a684d50b8e239c44687f510061ff426085a5204122360ab888c91cf022c7748eeb09c63af2446c88d11d2239c2d281b71e59333e09e8cce99bb167412e4cbd879a128c2874cb984ba02b414947e583d6097a003cccd10ca049400387e5196718a414b82bb19ae1922429d0910cf11f8617d8cb2800f1f8400380b5061e214a476c6150561214e667884b8ce2214a3f5c7eb0b2a164447d47eb91da163c47747e19092001c25386730c36333443281250112023414b862910961fac17c82bb0e261a5c38d83d30e5641ec18a826f047609743f0484b816a0c1c0448ccf027a32e238eccbd1095001e05a80270272153466680070e3a1fd41878cce99b318a466c4ccf8112333c65eccbd1c8605dc7044cdb8e361c4a667c0890116212a65fd0d10fa1212e65f8ebc8fe31a1c8ea471d816a009c09c80070f263334432871d0fca212c0ab87f08e3b02d401381390f26049438e47f18112022c6678e408e3b0a5c38e86290fe211f466cc2bb20ea335e35087b699a30544194471d8c520a5c17e815705e2434438e4ccf9d8605ec7024007816a0c3c00348d38a7a1ed432546e582ae1b941784007804e02d409e8139199a219408e854d0112022c00388d30fea3ba479481751c511536047808b083e087a003c00702ae1fc423e8fe0800f023c15f80b7016a022c7748ebd09c6001c2a648d388fa234a425c47d10953336044808b022a062a34fc69f08691aa635487d0999702b41484cc78d3a0f323c4c78907351f163e28432998b186c3b14cc38c7233063408658997f38fc0bd8e00997b05cc0ba8df49977022465cccb91c3a05d478d4cb981163b7a65bc055014532d62c985b307a61f3c6544cb38b26)) (q (ReplayFast.packedGroup 6 0x7748475111898619da874c4f70c4a423a75ec5a121d116b630185ad0a7a18b420584c31d79443e31f82d29ad3130c6b447c58c3e1f12886c5650cad441e320813508cd440631e838d08c5029602980a4a1d309bc2f550d38b423dea2f7c3470bdd2a1e2c18a868aaf157c82685571a724422862c5912189160e27e85b30b05434613785f0a18f2fec2cc8a5aa18b164c52b50bb8a5214942b68366a17312bc2588966a16b014c05050a9836e1b2a84ec26f04b5426e2c88b64a13316445ff50878b2225b282bc5670aad413627f855f0a490fc631e855286830d041f88280a07f0eec02783c0a05313e42c89021a1561442804c63d0ab93fe60ab89609fd32e242754f99817a0c323a9c75309d93e1600088ac8ec7189c3b14f818b2a33727bfc6130aa53df690b90749ef718bc33c4f758c7a118a7b0c4fd0c4a09ec67a41d786920cec29141c983ae07242924f5f9dd6233e46787d09e73108c0194f358c26181c2314f2d8b564212408c56110213bae31585ab0ced3ba665185d7041e14d25e7c5a50b662f3a761c47709022ea275ec43308a60e7c2754e7f88461862731c4c11941398684190ea9cbb03544d64ca7994e373a72dc47d086d1bbe377814a8047008c0b74e5789e6431c326458b89fa16cc2c54e4b898613b2724c4c308de06dc6b4d1e1171235a2721c351217d2f466ca8bd09c8316948424e3f88f611bc5dc4e29836e38263bb864a9b070a1c6c14e0580b6098263ac06118e932160db8c849beb165420a4d7b89f235ea6f4c47b08fa25926eac47b08fa2f2a6e2c62311d1370623d847d17a536de13c87ca9af7188c84747618ec2161a6aec475182133ae23d847d08de2ef2670c62b03f235ea66fc5a50da91d8e23b87628f0b18bc3c24109808a0422299c62b0a6531c63168c7088af189c22b437380c60dca47ac59111e9024e01f8092891f12a424746eb81921baa461c1a71185221e01f888699ab1a0c6ae4cd381b60a42634c4af18d11176030845c8d23020c32f808719c242ec66f808519aa4864669869119d618343028db69b7f197c915816a81f7069c07d4d13822a2372024c0491a25094e1298dbf014600741174dbf816608bc01882809b6f14c42ae88ba9b6b1a3c122443183ba16646354109886204226d9c1c7041536ae2ed8c890c9936a630b82d286fb0cb41be46ef8dde0532101c1c3040531b663682f905fa25326d3c2f905fa253a6cdc4ab1b3536967fd900b0b023e6a6d1cda31b4a16545fd4da5980a368e2c7859117f9368653485971855115e239840b08ad366e259896a9b2f190431f81ba89e30e9c2784d958b5616945e64d398c7e13fc2a9485b81b60a4a03ac85b1bd601d46f7485b9a72216a687c351139d126668785d681f703ec24c46ff81ae1bfa6c9c1c903e1364620c82649b1b069c56e4d878c320cfc6c2c507006531be3118c6e9b071a0c2f64d7f839e08ba461c3f3118535f617386569af716ac33c87d10d2e1a9c2ffc2b90bfe14d2625c4f7194616ac6254d798c0e18343098d4f83a608226a1c08301ca067436c4d3b895610342194c85990a13ca698c19901a209f268cc4bd194132b618b872b119f1ebc8fa4001800203fc67f48c9a0123fe42c08f98913f02bc00b80a2910f05ec4434373810a070c1b94887818a025240bc06d00d618f42ac481189fe148a380c69d0d12175c33183148d73087483d45338b5614ca224c5ab1951026631390748003026400084bd0e0201b468c86b9089232b469d839d00da01a444f83af07624094751843b0896233a224c4bd0e020e740338811113e0ea41d284490742233c21d8dda902312f4380806b00d235ec1d38f851d520aa42288f610422205a04cc001013220446bd8cad00ce0e946984811897a1c040368069110e23246a183b11d463f1c22588109a8701b469dd04509ca3ce2443c4bd0e0201ac03483a9074e3e147548fcd08a2204610988168d77221c40b46b980da1ae435d88108d7301b403386b91b4d34c62718db4813301a40338099029534660368d311a320ea469bc3a71ff934667f9832187623fc204cc00100da019c04c83211a2a179468c885b1bc934660338d391a760e946f544f1a0520ebc827409981320e74036867509e2345469b85e31a32216c6564d199a3234e61d48d389a3334646bd44f1873a019c18e8d4f1af235ec1d282e909e2350a6bdc0671b6e13946f34d79874e0ea480a4d4f873a01b4656885b05d213c2656c4bd00da019c6d98cad1bc5350e1d48dea9a77019c6f74d39874e419a0fec1c303f9328665091f49a6301b40338dcb1b9e0e946e64d1980da019c6f283a11bbd34560578292813302ec0358067004a14bc001c00301311fd625587f4995f15742d0908498df41d463787aa91c70e9c81748d9823a33fa464c06d00d63e046a18f7e90b741241d8904e9023396c1d88e5c8d770ea41d38e608d7336ac1d28da880171cfc8c890af232a002c09446b589f2164428846b389fe14922adc6130c0e11a2038cd311b81000603880011a8a02e40338de7090211ec23a88d911c634e43208d1510b513c605785e30af6167c148446b81061aea038c46b080a00042ad83a90d7219343da87b70c061a2427884eb0cca12c4154806b0d6a01a47548f61033200ec0388311062a01ac7c280691d521acc15a8d3a8d73) (ReplayFast.packedGroup 6 0x1540ea85ea84930bfc7c283150e521c9c347871b210609249158593169247545744f8585fe1a6c83a45eba49617aa5bcd24f16f13d7630f8cb483ab02ec119805518e602ec119851f03aa0154044924483ab075428f80bb00aa02249298f851eba33ac08a8d130562185c14a860b24860ce42348463024a12f48b38cbf8c5e32fc8754f5d817607547ae52538a3e01547ae8ceb022a0ac465086170c160a7414f84bd08c60ce46904f5d8a3e344c1848f5ca4a30ce4921524f954e2bfc6768b949f3f12045814f5d9f863d7411a8f9ea4830b4c07b86188177015405d8c73248149363208e7ea483490405d85eb00aa492e68f80a2a493149430a85010a060ac4923c10f0065490605d80550112147c92087c9248b32dc057923aa483147c05d80550112166c415923b2481490e14e829f0065490602a8cb70162347c2f6867124820d9c85e833d244643f49005241897a328452f52358c3633722eec2a10bb9483e527847b14d9470651485b31455456e8e08a3e83ab02ec11781d50a3e46ba7b0c61b1ec134d620f92228bbb0a8c01940bb83d6015404485dd0f920cec8ad80bb246930d67ef84e91e352d362618c34954b12f491145dd8b362d3412d85dd0972045c55286750bca1494309843e954b0afc907818c8bbb166c5a6825b04de01542ee804906ce00c428082090a4a17940018675031201541b38339004a026c0248089154a12f41fe80bf028a1c1c0998ceb097a3ca2552cd13154a32845628b1d05f234d291fc2f90cf6481c1794b4d804601540448b4d24770d6c91ac1171a5f2074158829d00652d3602a8367006205ba552cca116d92a8e55285b315452be657d85b315f12d265a685b316911cc617c8e088bc3130c650416382c606322eec59b0bba096c2ef85e10a4a18342808d2f0ce917762cd85cb02de02f401881c906160afc1b385dd0e6148ce6e88fbf04263dca914c4b920fa48a4019523183d6098287bc64121ed48be08a82b2a45b185c1675167a2ce2b42761cec316ba11ec5bc4ec388fa3b0a915cf7b0cf218ac5735229822210fa077c0ef01e218628fec62323f9489e87e818aa44b19c40c65223896e0802910c2e1059d430614b81f92181487e13c8d34a43b109c13248cf83d614a21b6c8cf03c1005e00b802500ce01b41b683bc88f311e423f8473177111e65d784791821485e31e8554905700044155215867206ea908c4ab17e5481631f8554801f032c1f2800ea39f16948e75201822a06323b2c765079d47fe31691df0ced47f6316862f15ad47e6699867895a718b4265841115a619da848d091089147ce1a88ba6a3df12e421f512385fe448a844c4fd0b09303623b8c0c8ec7186c3b145f5898218bc87587cf23521d9c2fa9088a19f1a0c8678328a3db18f430c8d858a0a36128f3d13d006547963149114a3c700c40f851dfa3da11526c3c63d1b0d1236300848ca22b13e42c89114a3bb034c4d651d988ee11f453051d7869a11128c0c2ff2301239e2c888e68d9f0cdc36751cb871a0eea897c68f0e5142362108505225d41de2108c7e8d3f1a7c32648e7a0ea42344734cef8ef61d5c47391cb0869191e3c0864720ed1e5e6778796a3a70b6c8e8c5692141473e2c882790932239a8e6c6931945443633f863b05b644328e5c0ff23ed471e31c82c0a38b015c1e351c383b20aaa8e0c5b3147946fe27c8584a15742ac47951b989fa18cc2d191b583f214d21c1c3830695431e0188428a18b431486340098e4a0022814c61d20511af623386bd08d146c605984d6a35f045415851ad8842424a6d5c2791b5546ae13c8a30a2d3165c2d59168a34709dc13a89c4a33f0b8c8f5519d8ade46328cdc2750bad46662108618a32f16948a8519585b643ca3b2c7650919463e08f81ef0561463617490a29777130c77547c38d0211bc23d87c31775462e13c89a6a31309e44d551879036148a8c2c5a51ef5460e1b08526a30309cc69a517f8cde0ca25c0c3d3170145ee1f98280a2eb13fc8ba47bb8b361eea8bcc38d078145de27f8526a2eb0e341f851738b3641328b8c59b0a5545ae257916aa2df2f742c98a50a2db00740188366a2d712a45eb4c7d89fe31f2649cc930c9136866d0858f0b2629aa8b4c27522a1459e23d8ab6a2c309cc18a4ec389022d4a675cceb1d86458272dc4af1cb545962548c1ea2c3305423a8bb2a0370fcc8ad501589fa168c2c244d181661342795d015202e13a4795501589c613847934f299e524054272901a8e67022c39940d78326035c0a2515f81660a428aec4a91575456e19d8280a28b45142c9858f14b945668ac8c4f0b2629fa8acc58f0b2e29f2544ca890b26163c5455157980e164c52f51558972045c22251538a0613fc6905151991647d2637c4c308ee31ba18dc72906352a266308597151145168a28c04a29b12c44b8427f867609fa8a2c59714b5450e2548bf28bd316842f4514189522fba89ec63f0a0e186289dc4a916c544e62548950a26b423483a51338b3613fc2af8522a25f18f430c4e619cc2139c26d912d862e34cc8754e618c9638243d584df1cc1449e258896ca24b12c44a5512384e64252654c5b30b06449c65451218b222f626c1c59d1b05447634d8648a19343243264f7f9efe118a64fc591193e23ca88dc59907a544661a88ba2a22f16cc3158676a22b))) (q (q (ReplayFast.packedGroup 6 0x497e32f84b70f990c5e1808316a4bb16846c1525b884611a292cc449234a328a92bc2d721e54956256925385fa0f4a927c2d70e190c9e1438683064d493602d85f6942b0b6450a522388e6488c326524b8a623fd201ac0d50069221e0e9820a820f0f941998378807300e408346ad910e1ab422e4d91896a3642922c73f215e04a291dcd3301ad344614b8d10882703842098454897f055c25f40e781ce038421a5237874640ca915c35d0f751d4e257847d0ea532266448648a4530a541cc5227852e0ae2911c7ad243b1d5c6a6521b8b561124774c4f70b2a1f3c3e887d30ef61a9c34e8ee8a2a309d42cb9150a413189432487ab21061122900c35d137547ae2cd835d10914706658816ea37f153c1044c4b8c56312a1f0c4bd07c146b62c891be91e716444794093818a024a0c7c4b7031d3e7e2cf8f9e937712d44dd469580c21a52361c0830d85002e030800a807b0eb401e80728a3b020c28e5199809a43ba88dc61d2235459e2758b890cf5458630e83d2850b0a1405f515b871a1192889c279212943ee02c83668eef1ddc32450cf836e12c427650bd8b96179a85dcc070b1e3022826c4c121d5403e05e85c6a01b04dc1694fbb8bba49321f8c3910b820fc270ec6090c1603f228bc50106b6148a0e4c1ad061506262578b9881e718fc2ac40bb8176459a012c0250b3603cc0f5825f0fca38740c481c900460a961b1923a831312e42cd80f303d600941528e1d0a2e06246c34f9f8a0607942924b4d89822d327c2c4cf07f907262cd825f1c3a3e140e48d869f0b166c12f808d04c2145c2f28189241219d27acc503031139fe210834a800b001490d4e1d8b36097c294850302dd374e32091989b0f05bc12f46c589861b1268fc1c721ed342614d8c7e99bb08741204cc19eb6389411e8f9a993b045c3e04c9186b6106c2214c838b262c6257cc59316d1205e31e8e7e854b0a9428085248f2b12bc5f041898b3606222fbc08f15f103ce0798025022a064a19ec4af16bd0a36056828c854b14942958615231e0d9a0c7c165243903ce2fb81ef031e12e425b84a70cda00940798ceb1d860cf4152920f22ae045468982ff0316459c0a785f517ed0cf62cd91330abe13fc31e881706ce1e5430c802b067903ce0c784b901e6455c4ee8a5f18e6129c8918b6c98e7187c5f040f38b3603cc842867118e517de079818f004a166c2fb42a5a3ea1edc34486d51942138c15245f78972129c6418b6d22ae277452f827305fe0c5484a87290c3e17dc6848c910e362ca411e82ee990719c436a8c738b4217b25bccfb31c3a08fc7ac40f3896e063c012913f01e647ac08a829f244d03ce0c78b79096e0094154818b227e43f40a880f296f300940c7828d0162045425b818b19060ac20c7c683004a166c3718b790cea1a0c0c78193222648da5bcc4b70d0600948cf811505c60a7c0c583251693069487e4af9867600ca44fc5a10da91b8e171922e87cf11f47cf4189803a00c485d4025804a1a0c0c4859b0972048433a860f0c22110c8c782b10a3e07ac05180d90be10626012818903d6014c3418089113e028c05880b301b2433c37183268313009457c81890f710f861f383e095f3166c8268683009219d430683d90a522be40c6813d0c0a183c0668ceb21f611a257cc2bf217a44da574c02d226e0afa048c34702b90096012915501212b9e30985288177120405d4249849249348d64aa385fe4582543cdcf1f76084c7b844d183560512244c0b109a110a638d827b09120bc2078c42901e20ab250ac20921ed233e0c2814c88bf0fdc0ef409188be014c04888cf004a44cc02480890b36028c05780d91a3e17b43389093021e0634079c0f3028926e62328cea88bf00942cd85290c2a46ba152c0d7193a470206bc2f9062d024646780252266166c28085291372007c05186e7084a12dc32f8049012233ac08a814d01ae0a9430c845f1e55116e17c91d484930a6c6604091803e028c37384250122344c50a84b723ea32843d684bd0e3609940a786d522b62a8c57c82fb23a9024621284b7003e07640248091014602c40599201029e344c124915708b6488c1e2883715ce2c7431782f923aa1c7c343871b008213343eb87290cf60c5c5748b79150d2ba65a48bd295cf2ba46548ae688b7109432f84d709360d2c22d82a51fc1092631191f519421eb43db871b0d121b54124866509be0c5a5bcc21d048d28565bc8a429373233c2cd8025226631ca124c61b142a0bfc1248cdd22c2164c11d82f31371285630d91c105f247541798cdd0afa2852639c01f005e028c05880d91a3e43f42f6867124012d26272900d1ba60e8c80748cf919e18540f591ae83ab12dc0ea48cf8b36009446747c9826205120eac42702ca07548bd821e83ab12dc91182650502059485640bb955611f455b40258176166c8268055011207541198c7300490cf6305829b2486346c19c8558804b01541b387c903aa08cc05d855f0b36413402a8049011200940178339067a155c65b85c10162036437385f1057e19c45a48ceb09ae488c87e818d05523f825a4cd87054a0a9c0a641d58176166c8268055011207545a48c7386b632dc05781e724512d260ea80bb0abe01540248367067201d452241d583aa02ea2f5c63f0bba18620eac59b03d6413205dc0bb0466015463980bb0466) (ReplayFast.packedGroup 6 0x7e43d085a10bfd29a668f924e8f43299c4d182b503f21e846d9820b053a47a23d0c2e318c51e5e2ec8a4714da47642e6856314ca16543cb82e31c32283c314854d0f5a1ecc3d5877b0d3a420c3d0921709ea18548e185108f4316842ea84e10ced1e5e2ec8a470ac629942ca8a6d23b218f43cb91e9249e185c3088d1a8f2f29940ec9273141e18a484784f914d117662e6839d08f6120423a920f14c2437451a8a6b08f612041ce920f08ea298486e8a3508061764533856114ca16542ed87a10d121e5a967d0f3259b47143864797a41628822ecc62b0b561e5c2ec4d6988de35a2844d2350c9a1e1c3db84df0d12035a64dc5b3211124ce23b80988fb31e7433e47b18fb21ec409b8c9a891b43d43e7871b0ece1234178490f9266244417c890e92670bfc17d8932a57f0c0c17e8a2ea4a301b492851f782ce05b40d38200990f0fa46434d0f9a1e275a8f3c725035d405608f810f1b093ed602c86ec9a1f343c4e94f8b8ada14920c8c05700a606427c4c21d20293d9614d8d0923cd35d62ce8d749ec71df40f591649e1b03b40b44f0b852a47da784c1eb1b8719cc95f87c78f8e0ac26d8c427084a424a6d7d243057e18626d6c47d1989084e6e18fb9075a3ed2107c213041e36c41088f0e841f08541078dae84273c2c6d682131e1112662cb85ab093210c26f8c2fd198936e67c58f67042237ca693cd271e1a3d942728f629a4f349c6dc82111e2613947c44db99b7213946f84d279a4e3e1a965c63b0cb54b26341859d050e17c2963d243056123b64768526a30713fc2b19182a4e349c492742af85360b6408c82ae8f1b0a6c16c878ca58b0b6438652c385b24b0c02b804d02914b0e019810b11b9386614d82d921ed34961c68d249c23493c373495f86020be449e423d8966257a11ac23d1c36384411a8e18a58318fc1684de387460eb46f141fd84d207f295fc35b06c610ec69752bd853e043c3de50158b1e4052912c35d0882184c3dd51658b3e14a2177c21d052e0bec1774f93a44a0ca27abc10f03193d4e0f48123056108fe2579164847b08fc7c9823d1ead08fe11f82391ea54aee3388192990f0cbc6434b6f88ee11f45b741bd867206ba02fd1052212157c939403ba49e0832008c1bd0076017a006c3df03320e9422692bb001a004295dc3a50332113400546d787be0e7c36b52b987e6126c0ae52b78a96154430c437981f64a2a005c00b06f11bc61cf86f0a56b1b443a1837ea16342c409552b388a20dfa898c8dd2211092e12582909cbb06a409c4de786660dea6eec5d11cb9017e898805e98f301ec06e43b7876e151463c81de99030cfc6404d2381661722471c0b300f916fe691807c893b09ac112849d0b7d125e1f9849683fb02140fe409b8136064a1d1c3a311c637721d1c39f0746379a933c47d16e539e673a84e11cf11f663208466800b01fc135858107d21f640024c858332113409543cba4ce16043a78c8d079509f61808c84802309f4005801106f14ac67ad8f730422374224ac1a7092a05aa235c04308d54abe18082f912694ab617f830112254aae1d3839f1bbd4aa6027807ca54f12cc5ed478f85b21e3a360c08901161b02468c47d08ee2342952c40b08e610d286bc64b21ae41ea951c35d250122d625488b4a4cb0b9c9324875843a21d2950c0b5061532162588c84a53f00ac00c8368838b107c0e251518b4a454294ec60b0555316e2ce87cc8047097c0118c5aa5371a1431d830ca53312c44a65135a26a23ca94bc4b1095e25ea89cc4b1227147e612f80d981b202826a9c58f1989333e8fc80d68e930c0c25883d2872f165466241ff999e33320dec1bd042207fa1b8c37108c500561cb80148e6b1d2439a40c98192354c083529589ee32f201ec0cf007942ae2c890aa8eef18a43bb5217a42e40241c6857aa52718bc17e8852a34b27f48d286b4a36b18cc8da41d783ae0a02595c2db1655324e27e85a31925427617c907b062a086e10d909ca5230be484a41d183a20aaa947c1dd0d69125e1a3849702b94a36077803299bb0bec66e528b8c3215740e9928a8dbf007436f528b858e081a944c29d05553eee1478f6d8b3e07ac3594f518b3e14926ddcfbb0065335e3148dbb19ae47d2048c41f012136ee0fc922680e33d440388dba9ea33d4410982111ead3d467a882151ed9477e0ce8197033e39e2535c9a304f229aa224ca3d08922902878c64121e135d632f8d7483c313040f048f5881618b48f084c308de477a23fc8f508fe44d2943c05908794a1614b82ee806b0f8c01a52838972110a940c417087948b6304922c9dab02140418ed4a0c7071c1648206a083187c25983d29f073e0c820853120c5322664485daa4ff0aa419442c5841a082416281d2a4fb0b8c0a54cb181ca04a2117ccb1045d49ee322857a80e70ccc1f2837a806f00dc039527981ee04e293bc01b24ed0b0e16482c3064549de0178368a4eb167c2914f2b8982257a794cf2b1e51073e0e78206a4e70f1c938c29b05ae015c15647018b56112413c87d30e021f5a937c349043e099480d8526857b018403182bca4db19bc12d526b8b3a096a934c1350295499e1ee8406a4cb18e432d5263a48600cc08582ac8d3f102c239869e9a3f0b6414d8d1f1429498608e8440a2f718942d986768693184c132821f069245ea354c6a90cf5)) (q (ReplayFast.packedGroup 6 0x1b3e14d863f1a7213fc39281048d9b441409d92c08d7f3d3479e85311e251ac63128c928d1741fc621846f185d10e62618c38844b070c1348224876f003476d4395872a39f40cb8e6e872b06740cc8ec6872712c44b943738ac634e219bc42701f9093e1db8545006208220e5c6f102ef1d1404b4109a38a4292082c06700964a32071d00b24963dca06fcbe1096625d2062c04d0e6d027e1818a2081270f8c6ee40399f5a38d411c8fce8043394437b83370e7a3b8c071806921e60acc156800703960a7c0108fb92342484c8848e211f2e3dbc01f81770386018c04f80931b9a0314195803300b63fac01c8ffc818f02c40d4870b227d031607180830d9d024e72883370dee1cf4771808301c643cc15982ad000e00847dc91a11c4244247b792131f2e070c0318093053e072c305861700d2358c02681511bb21cdc1958ffd103604247f5409f818a3c72049c03f00d208cc0f4924306560e4c35880931e39008615682b3066e43cc00386f70e7a3b8c0348e51013e07a488492431ede0cac063802101a23c72063c6f71ca200fc71086bf21690086031823301c6020c0638e21049e3e5c0e18373072a1a9406f8021020a10e46e640c781c605dc366409f855a0cdc30586170566394437b873d1dc6038c6b1809f045e38847cb803f02ee031c11c86cc813f1bdc02986bf013d0cde7288e931e3a1bdc34583371c411a2e070803f02f60314082868b0d62025237bcfdf055a0a7c159818b0dee35820c5c18b032612dc5a44d61a1e60c2237bc6bf0dee43cc194867123b60632647c3870ab91afe05890f3061e3f7a21cc1710dfd0cde37f81251ac10426041804502121afc19b910903863dba1e4c29b21e6186421c86ec820f0f2464781069b1b167c2b691c31f3e206a24ac0fb1b1a125421f452f834e0fcc87f802f0a5d49ae5ff859914bd49068f3855c8e0b1c148604cdba3aa336c86050ab8c3a42aa0b5c1a702d546d68da87aca42f11f43fa51f78ac61aca13ec40304f91236260848ca387470c29151c98b2237128e2c45f0ab5470e3be81ed0a55461e7cf9186891b055c256848c800b05d40cb80c5000946f61f491bca36b1d5c3fa50a9896242a28ccc4b1126d46260db8316a2cf06dc06b51538b4a1f6289ec4af2531447e23e8b0ea2232f742c78bdea1df15f411250ed836e333a86cc3490a5132fe25e8125197d409e30586110c2e47027f8d1f7043d03e607c816c9f1713043c34855821a046c01945ad8c562152238c4710b590fae1f592b2801b034c0064f7f8c5a444266ec59319b9075601681d487930f941e44a678d02299a6bac6831ae9395e17092ca8de30f7c3784de38b363e2a6f0c24f21d916fe06d85be806f030c01b4ddb850e49aa0d1c1a3223d376603391988beb12a42fa4da9854649026b9c59d1b0d350e0308d4283ab006c0ea4163896e058a6a7c50122a50a86150913c976b130c5da4d3380ae43ba658c19d19610c7e18f8674949318246d445578b3617041c58556874729241d183a9074a0e846ed4a49949234cc1d783ab1bc134ce81283b11bb1292652490269a1735cc7f844e18d021382651c11d0f250c4e1898e569917130c8b34c638986292a3a9c63506ea13dc0fc85368be31a0c145859b0ada17c238cc4c32351115638c80988827049423640778816189c23e84af20ea1d4c3d687ab0f6a1d5c3af8603254a353422a841309d601140cc810501a61a2c03b4c5f8ad2342a2d6c4af0b590db62d0836c949706dc5254c5d82360d7c22047898c3e1e22625c62d241634cc33d4c3586ae10f23b2c4ad02ae1d92540cc8b0c9129ce31e838d1efd29c61c6863d082e118a535c34d1091299e31b90d894cb16ac27b91b48dcb0a5c3724a61869a44ca525d0eb1a660c5a524cde3208928465088c5f0b663182508c5a50b563172507c63d08d126ae16c9263023243ca42ac4fd10a926a60cd8786893309d424c49a58c3a187c5d649a3810a47224cfcc351fc11e866a782d28bff166c29245d9a2160a42299c2db0e19138617284498556182c32c4249853609221b8c5d90bfe1e841b8846f0a661124524856f14e11126270853321ba11244cf8a4b0ac21c04526499f8ade15a43808a8089c311bc4d284e121ba2672299c2e70a66142c2e682ed0d020a3c4cc870d232a471470c499986123eca299c59508de29244d282e70ad229cc27b85ab0bae1e643cd877b0d4e328c8da81d90e1a2842270c4e1133e15a44d54449946215a42248a3c86e31e842ff85d9148e15bc2b48a651346299c27b85950c5616ac77485d722223bac3cd8a61097a1304353863914c614cc20f83708f43297c23e8a508c6704540a6431b8f960f4c274831a8bff17fc2ec863308fa297a3cbc29704f518ce31986370ad2436c5188279133d18ce2378633149229cc2b78a71134a09e451b82df21b6284430581f9189607648f44633a1ba18cc8c48a3c8c67112413c84e1933e15bc4d482e70b2a12bc30f85ab0c6626643cb87990f9e17542708eea8f2f1dec65181d90e1918ce2d585951ef61f3c92c83d303b20c049178900889343742e68a310ade28ec4ce862b0b563ba422445ff8bb2173452389a314d628d42ff856f0ad2299453382df141e18cc86e8a61177616ac77445ff8f2e29b453386250c921eac38887b3094a47644d18a69141e) (q (ReplayFast.packedGroup 6 0x14ec2a1824f000a0e74033808f024e1adc6ee8dbf07aa46cc1979108824f023c30c83470209034e01c824f000a1c2c0e3806701a6049c884815f0412002e1ce81c70a7e367c834904b1e8e3f4481a8e93089a0664068832d20b60f94005415f81a6049c01c824f22620504002804d038e019c10480d5856a04941ce81c70a5a150c29d853f022a0a9c61c868d0c323a4c1be83dd072a088c06a815f20be410c0068f408447088c7ea415f810e01840af86950e8603940398ef8824f00e4898814100f60014092826f220a44248e885630ace14fc148885b04ae045461c8d71063e129c6d18e8d1cee1f644b940d38072093c8988141000a1c2c02681c700ce44148e885430ac6159c29d83c70216045415381272432034c884885b0d9a0c140b38285118e169445f4285860a095c1f185a1024a0e746f392c3050a0edc673832e876f09bc901831f094e368c7468e7712e616944b8432f86560ad429683fd1a12154c22540d3854e0e740e38207006b0f8c08a852d0b42049415a8c390d1a1864749837d006a034c1bf80730dae113481640d381263bd4777832f01a50df6045908b1bba3c32069c3e3076e3b3477a85d101aa0f2a049c3e300c2020c0ce80e501261a540698f14806b1cfc8c890af0ea20cd401a83b6824f44c40268039220a0a9c08a810b0a76150c12780050e160e740339219024d0dee1f4902482db3bc476c87411c05049e29681c7024e022c6ee816c824f0df41bd819d024d0dee77e8ecf1dee3bc4671844d07da18641bf84970e761bc477d412781ca0dec7d190251b12186424b903d190e1d1c8be8127056a44221bdc3ed0d9e11346cc902f1f561864196849706f6415439d86f1991a321a367d2b502510df6823906520623bfc673844d06fa039492243b79dae0edc75d4039a20a44c438581c7009a019c0858039016a1b3a01cd131009a00e41e381410de23354153910906161b32378c04d007244c40e3870b022a042c08e8141192603fc002812503b2019c8848c390d9e02dc3f585c70de21bdc3fe88ef10e2235c47d84b31cd51ff62d288fd11aa21bc30d862309660bf434f91a911be12f48ad46f78ffa169440146cf80660e1c1dd4039838e081c3859133038e07ac6699131028221243378329022a1bfc33583bb237e1b3c04586f70fde374c01c8895103e09cc41d40398ba200e46dd4dd39e2e386c0ba8edc87d301847e38e2d207a3cdc13383e903321d026ddc5d11e8911a632084690ab6183c30b837289171b2424583549ac709cc13c8a8a9847187430f8c229ac341f4221449b865a01921b9cdd31b75088e6b08f18839711340e54005838e126c0e382090446001474d406580ca0fb48c940059bf2071c111804d00ce458c8848d13000a0e1c931808b011237f473d8d631cd900161b98505078e022c0468089011e08cc75b8dfd1cf63a9c74180051cd937e638582230a9e0eea664c1c7220a081c61cc63f11712d2642a844091730a6c91c43db82762372111c1c70412376411184bd07b6138c73c43db9cde3aa2111d1091bb2071c02685630a860a6c46e811d078e14fc29d856900f6088c03383db011209546f38ddd099e30e21edc1c7009a1c2c127807b0a86088c2b485630a7614fc1e38dd92212237408e8d1305b208cc0ec8067199219bc12b832921720f6c44187ef117222fc235c30120510f6e16c829b05a204740858de71bba2d2461c81ad017e0f6c6fc846b1d1239c42748e8a88d7099c235868b1bf537e67568e7d09d23aca235c2670ba239d47518e9d1cd237e4032846a9d27023c68489aa9993071c02685430a763764884829b00ce3a4c04789ab1bba34241ea8cc89d2744246ec88658a7e071c02685631a26237408e90b905b2150c14d82d1078e14ec2b4807b0446093c0ec806710ca216c342868d04ba19d40468ddd0975219618288651bce37747c280be9d1b30248a98c069cef39dc58c8cdf163539de17e91a690cb1fbc45c88bf10ca39ae17e90289bf739dc7528e8b1d3e39ac6fd819700ca1d026eec65f1bb939be2728e769c6b41f49304ddd8c32109e2138ddc9bcf0a0c2108f3898733abc7558e8d18723ad26eec425006537660e3849b8276237410344938926126c0c64d09868e34226c5c66b0193486412e403f807e05ec0644ce7824a06648ef81a11d891c2e1dc870a8e8b1d140934ce59f9213a478a45538da21d0c1bd8cf909d2362a225c335025633942258ce68a0b18fc0e385530a0a26aa6cec2e30645363e18086ca87bb0f7c1f183dd208535860068fca9927428472b8db2990b0fb495a812a940b28144d78277139930e62e8868a8e8b113495a470b838e081c46e810b1926442415a8745076a0e740e38067249a1c2c32f8d9d1b1e0afc5a483df041214b4642470b80ce071c9268c9322120ad43a283b5073a30e4385808b220a14b46b0904920b20f946424d619bb201fc04581411926442415a8745076a034c6b08ff49bb34414296808b1926442415a8745076a0e740548c851bb24122642cddd0e7e42bc64283351e0d37761bf8de7089a41726ecc745022a13a4044808b1c723c1c6b1c1750fdd00e6044808d011600e471a91291e0135860cc83df001a1a540728f06987330e48844c9382760aa474b4c398c7e44123a2c1411e411c2e1538c808def408c378d1632015) (ReplayFast.packedGroup 6 0x13c49558de481832c042018b1a8153281c1818924814f317493183571c69025614e90e0812715bc1ae86550cde19c44e540658b4e10042ea406189721112027c6070c121dca021c2af00f900d667590048027199c66e400d88fa483a005c24f000a013c1da8339001601f4059814103be00340d7400b86720ed40278067001600d4009820500fa02b409780328027013c1da8339001600d41b38013035e04ec05e813901ea49e421f866d256d004e1da85bf001600d4027824f000a019c1c88012806b0ed490a846108b204ec09a820b22da074c336879280170ed419c800b006a117c0ef80bd061e3ca201ac3b5001616fc027824f000a019c471801386720d9c2a8854f035e105c006810d0026074c01985f7011a022412c82351b4a20e2009c68d057d00361b387930ce61acc1b4400b809e0ed403e8339076a365c0278067015a02cc2ee81df035e0b44102854b22060dca002c04d038e001403e8207220a002c31f80ad00ce237414d82d9027630e44d591030e49002e0e38005040e44146ec8035009a001403e8067038e0544059800b02aa02b410391050a920a6c1b9863f1bba1224006853f24ae041484f801320de00e62608bb4806b013403e86e71871004e81c904f073e419a006c00502a2013403e80b30016055488285490a7e071c103863f015a019c14d82d906e6186485080a68017071c0268005040e01f4882863f0a5a02cc05880ad02a2012403385050a76002c06980131bb211a401c8043001a00d473984e51d42136474c82c71bb900d605484e91bed00361d282b5001a00d426b8e0f015232aa021c63f0a5a0ad406080431cea3cc47068f4719fa113419683a101020fb401a80650a3a3d0c11183791d81010e0568469018202cc05882b509c6135c755906b1c6611341f6808118e900e6033804d038e0014103807d015a004c6ec8469016602c401c8f3709c6135c8234039800a004c024803909d2382a01cc039038e081c46e813b02823a4201cc013009a001402481c7040e054403e91050c7e019c05685050a76034c00582b50182049401c8f3f1e2a33e479783e30ba20eac021840701261d3c75f86af1e4602548b182c7251605c41be8146807313a4009c0c9002605047f94013819200140248e2f01aa032401c800b009a001403e910500ce02b40e382070a0a14ec31f82b5018202040098e451e7e33e407083e30d2a0684791812b1e75004e06a80c90072018402680050092071c103815100fa441431f8067015a141429d80d300160ad406081990d5a397c72a8e4f07c6010c0098233047235fc72640d5a08a03260e3820705b20134002807d220a019c05681c7040e141402481510c7e14ec00580d30072032406a8e21024e33f4026800500fa441403380ad038e081c282804902a2030415a863f0a76002c06980390192035404081271c8e3d1c07083ed0d2a06841118f4302570b1c6ee83730911049e0408005038e013410382b500fa030409383ed20d1049e0cc869501c2394206ac1411ff9034e28f83c711ba0aa46c583c8819300140e382070092032446e81411c4503260e38005009a081c03e80c1220a14b40058039010202a41ef82b51e66066434a80e11cb205047f640a98dae02a439d850b0d5e0f1c11980968153010c1cf832d0dae1cd41aa40399bb2071c10388dd02823a52005c00502a200e490c800a814f41f4675403980ce0134002807d220a02b40e382070a0a486400281510072029c13582671f21029e7ea82631f5d00e6026800500fa441429d81c7040e18fc29680b3015a05440338039014e376474282631d1d029e002815104d6099c74090631f1900e605480a7056a113409586d10e860e041bf832b06660e942ee8ddd02ba416c1358fa8800b44c408a86ff0009002e0058fcb04d63e3a005c26304ce3e9a002c067009a071c89881410072093c00591052212150c29d853f0ac6042c08a82a7000a049461c815f073a01ec2b380d3078e08cc15a852d0152029c38580c9024e059c828903b1c7605dc06a416782ce039419a87450d9240ac71886af012d059e77c8ef30396381a093c0a9014e09ac133812702ce05b42268c8482db3b5c1258ecc82cf039419a87450d921abc672824b1c2e025c7d04127824e0cd4368874301aa33941258fa482bf44dc1be928a824f3b6c1258ed081ab1b5c039902c81a70ad429680a9014e071c069928b06fa057c1358267024e092c7e38fcd01aa3b620afcf0320d2035482541279f563b3c7d180d581ca1d12069d2191ae209ac69f40c9800a049400591052212071c01c8c390a7e02a405380671d2648646b8826b02be34fa005c039049e01ec8988005073a071c026806701a612f40d082852212082415a852d0ac6159c29f83c702160454005885b060a059c01a80c9011e3a4c35b80bf1b1206fc19740c9800a44240e38209009a00e42b1800b078e095c12a812510c900d60d0845121620faa005c0c92262071c0268039050a082408a853f0a76050488482c70596034c12780050e16019c346928b024e0df437f81c70a760e74005803501a9002e1f08563078e08cc29681a100c20e74005816d06f6039422886ce8193071c02680390412158c1e3856700f63784125825101910a1600281251991088e0cc8f2682bf44c40e3804d0072158c08a82a7078e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8f400690750f5a1edc38d868923aa053c11f8787097a364407c896302ae2f0a07cc61b0b2a3cb42448c5101f108fe07a854c847b00340fe8095049507f6006809b8242121a006cba71732026c006847d0c9a1eb40fe8b99174a165411e923483fb2eb44b08255208103e614b8623210a192c70487ad0f561edc3c2819b0e361c4434483ef250a0ae490580d103f9026e07c84b70136045417181930092053204dc09b001a08fc1278aab17622d4c2ca877709ce01a2127c47d013508fe6ea8bac81372c0407c800d013619343d590830f5a1c6c25b8aa923aa43ac0a784bd04ca185c8cf409b960205c4006809b156a2d6c0bcc64d210a1e1c14b8e090f5a1edc1f78cd90e361a248ea9285062a09ac06886c2813719347208f2d0f5a1eac3db871b0e221a243118b5115524a1418a922704f209dc355400d801a05e4580400d801a2c345e58bb3013615ec1b291f31fdd026e17c82e316b9003607c84b716020be417d823f1d86045417187b903260634467809b001a291a04dc115013608a211fc23f049e2ec47208bae849f2e94331864d0f5a19943df8e41223108fe5e48e41178d03e628680f9161a259417e826281f303e428681f7134a08fc1cb84290aa611f45d88bab049e256a2a9c1f7134a15348ea868704aa1052214c50d01f202ec11f4397960e2c2c2ca8dc4847f07dc4d285530c5208fc14b8cc50c9a1eb438d91d50a9a16545d88429178508fe5838397161503e628680f907ce0bf46f4895a81f3143407c817985fa256207cc50d0b4e18a483a87ad0eae08fc5818935160a1fd407f817905c60ab407c857b1dc9169e54782fd1251143611f82e30b4d10a63c390750f5a1d5c69d84ab085214346e24553934a2ad455885531f01169e08a922f029a051c0a881a31f2515367fc8bbe83ef07dc2a6895a84c726945d98bcb17aa2adc5868bc512ca07dc127c5950dc908fe18485bf0b4e2694761824f17962f544e8823f0b2a098a127c24f23e9169e2bd85a68b7f0c242bd901c8b4f2d4480c82f90181156613b83148aa72aac2558aae849f1eb44d2825507a6093c5cc455196060be45a9417b9ca605ec0b98e2b1dda012439e81448a9b12cc2568baa8a97187465e4549896223a22a1c05b050913c616c84f08a3b1de425091ac8a0b04743c744f1823a43ca26cc4b112b1125e0f1803284974abc1258aec89132524576925516ad095612a8b9e890f12e421f844508360da402a819288e7078c1424469960e0be45ac41cb83962bb417f8a1c88bf2f2c5ac8777156111563098617248111360ee843104e6191a000c0011ac1112e000846886fb00041be444380023772213c001084d0dce000837288570004749440780022d22202c0011bcd10060008d3287fb000442a43ed800236321f5c001230d0fa600089aa87cb000478443e380024b1a1f0c0011b610f7e0008f6287bb00046c243cb800247b21e4c00120290ede00087b0874300046e14395800236ba1c8c0011ec90e060008c8086ff0004926437b800217aa1bcc0010ef90db6000926286ab00049244347800217da124c00104910cd60009242854b00041524333800234ba197c0010bb90cb6000881a8657000464a431f8002429a18dc0010d6d0b2e0009092858f000484b40bf800202fa019c00100650a16000907c84c709e418d42558b2a2e92128d2ad12920c0c518424f89562e72125c2f905fa252211ec4b312b108e6313840b198a41d43d687570f2e14346a642238536479a0fbc4ab0479004e21881dd04e6004c3c041d3805a431a0e5c2fb05f228c20dfc001023e491a0ccc205240905de205878882db102c3cb406d80da0ac20b3c1210eea185c941415f82421dd430b843e81c31a0c67440b9852e07dc15c4001880a0b8c00040af829e116a036c617088500562438014802f18940574001880a0b642028001002e01b417388ac80db000400b884300da0004407887f105609cc17f8629223901b6000801700da210c314887f0b3a19243d687b70ef61c6c34480b9213a217a05cc00103b207ac45286b5114d02be2c785a3150101b600b8001115621fc00080171086203c2a682790f6e1a24905885e80d711dc22a4017802e236445840698c5223a2033d0e30c2e1dd200bc017022a33fa00bc84500da01a400b806b00ce02bc05c87ff0fe611942ad84bd01c23d7c3fc40b98c52192443f83010d3502be035847300ce005c68a80b9061a3f0a033c06b002e211443f806900ce02bc259814501fe057c23988d32549057e35d806d00d2346423240af8fb609e43ff406b802e2114202815f05ce059c43f8805015e01ac410829303f206dc787416791fe059c43f415f802e21fc6a288ff02be059e13c882082bf21fc00b8d4511fe201418088f7080a02bc035806710420a4c67f82a900e2158c478859520821ca418a40178856005a0aec64b02ab1edc3449188827311f44698e5a802f01b403383c10ada005a095c4b32445049e31b8658820b164467740f5823a1f02070c06d00d60db480440d585f60bf449140c9819237ac91b904881a705440a140a78c2a182c30886171a36156204ad0e10c2a182c3088617023a0b8c87987b9088210fc3388d5b012a02b400383291a3617140a487390ab20ed41144095823a1ee48708617087e0b8c04a80a70ce20ca40a8814c8193) (ReplayFast.packedGroup 6 0xa9465d81669043158c8ba47438ada2082283c5630e85057e65d815e84cb0c1c13241998a0e0662027c56f009d075601781d491ff186c61143138cca0c4a108c4af1b590046108801091f706b494d48f7853628521f2c7e507c90f7e3f283de91e311f423b8976813f23c417e809e91e324e417d891691af235c18182fb128523be17e890c91af28ac17e891e88d3369c23488d691c7237c51a82fb15e1237e17f82f91441236649383031411041627c810491af369c57942a599760a92082c40b2452041246ac8d5147e0bec57d48d585fe0be451548d3946a0c0c4a648c7918e2bbc17e894a919f2c9c17c8b7690b341d43d686650cc644d442c88ab05f22d7a463c30105f224da2acc63d0c2a156419a448da28623cc8a04281843e0a0405e8add091922c68b59234915b33140348aac91570d44587442d8c3613e464f842d073115661c7855c8837390420d4445888a12cc255892e888b2b24256892c887b1f3c4fe441b96d2156452d43fd9376129c45a843d088a106c1fe46cd8d9a240c181899a914f229c49f8303144d229e17d82fd123522965be92a516e5225643f894505f6248243fc2fd060628b243ccb65060225b237dc4af13a5059e0908167250607bc37d47658b664212208c41109961d9243bc14b10563972438c1ef230521be053838706691b5e36b896c90cb11f423b8ac690bf11f4888485b88fa2b3a42ac905095a2752422d2a712dd210e4b884b317b920ee7cf8839840e1d0a415c14d01d6052a410c35d22e1206e142881a903f0474158481b887e30d41fe480f88fa11dc608425d8b3a09746ed480587da07ac3fc880382160ac2364c28b18f1154e36485528fff11f460647fd8b2630023fcc615053a0a7c372c32d0f75169e2d386e512a51fce3f9891d05fa28a23f9c30305f625023f5c47d15951f6e1af835706691f660ea82ca8f7f12bc55c47b182660a0a3c7c0c7064a06b4236411f85560acc08f8334837f06fc19a82ac8f0f06b40d484648f031e0417f82f9140d1e0654682fb14111df6258892a8eeb19947304773896224123a8c64b0f6e1a248428ebd06291d3e08c83348e8f2ae4259892a8e8b274c25989048e8718f46924741814e04c41e5473d98022afc52c8b670d862c5a39dc13102111cd612e825a8e172e442c98a3c8df7079c142415f89720484648815f087e107416546f7948a164c5d1400d8c8a0032378c3fd0f251b961818a3a8daf12b45f746d1942e0bec54d46cf85c60db2366c2fd05f62402364c2f905fe289a361c21d21ad1aee10282ce80a7014c02b81928d6f0a1421e4201884e0802359c4af17bd1ab601783e88d57167c918469b83ce07bc14292608d2b167c1f5444b88fa112a0bace371e0a05d47a4468d86ba4552333c1410785195623b8b1e829303bc0a4464788fa45ba304c6611a0225ba12ed0b504b917de07582b08bd7042c16545dd83ce0fa22dfc50307f9042628081088b4f0bfc180891a8aa728ec17d8af68aa312bc5ed454d8b223002286c47708fa303a132c7c104ca26ea273c47716fd0e5e487839705fa0c0c50d449d8062007c0f8448d9b220fcc10fc419096a3fc4076821e891302c48d844739ea611ca243c6190cda10fa234c3011275117e90e87ce889f0d346a641fb83f60b3a225c47713bd10a696682ac88434aa40a243978602243a182d287087d01de261807685ef04dc225427784e6482a132c35707f9098e25984ab130904460888000849712bc5ec42398bc22df20fec4270721070e18280be82f310841e54153895e12c44ad4129869a07640b340c5974e00360628095001a11f45cc40f985fa1232006caa90c52026c00685cd0c9a1eb43d5871b0e22256458082970f0a0bf48428cd905724754942815301f212c40e183ef034218a430d8df101ce1644112849d0df613dc8be8797089e04a207cc71b05fa4a145d690410afa2f1a062c09b0496031455480f902f22d420d9c1b7195905e665684e3194103e6125864d0f0e03e43d687ab0f6e1c6c12a868923aa3cac0ab916716ad031604d824b018a3b0c65681b708fa256a062c09b04962aa431490750f5a1eac3db871b0e221a2484280f9052e47549428cd9057a0ae40ce81c304d203140d9916702f106ce31490750f5a186c4a4913d16a637c488d823921de05ee8fd8cb081f3092c5768e291269031632687b70d121e1c84283ef0f5a2eb44b08b592082382418a857d047606cc4d1409b801a026c08a82e30f723354062814c81cf0bec88d409b81362aa43148171160203e4073817b1d861e1483a85e1097a13043d68b5516ae1c6c25b8d1115f905ee0b8817b0bc205e45d48ca1097a138c26090f91756053c25b8afc82f705c423e817881cf0a5c31486630cca154417c887910ee3b0c3c2907519b2178425e84c109921eb43d58b5516ae1c6c3ab8711096e2bf407382b9029e0bdc0e181290d921efc1a78d5681f32eb42348b591baa05e2006c00d01f22f2c5ea8ab7161a18742ca81fd12ca0bf40bd80f51789095684191bb21d612f411e91d4849f13046ac423fa25a43e425e823d829e36420b9c17323a903e6006809501f105ee0ab84ad0fe103e655481fd047a003418480f9047e093c4b18b5b02f61dda127c5951942136c6e2423f861200344b0845f02f704742bd817a81f32aa431481fd1602)) (q (ReplayFast.packedGroup 6 0x1c6c0f5859f213a046c6a98b11161e2c6c11c91731602115c58b411b83d631b4234811b1a99058e08281290c52019432487b70d12058c0b6822104f701a437d83830c8a00942b683092039088631486490f5a186c2c9916f14a6287c205817da1ae15fc3cb416d82c601943318665089e24820b1c115020a04a431480650c921edc34487ad0e3619140f584f30b3e1ef484e86150a520d34012816302da198437d86b3018236aa0b6c62911d224a488841638c921eb43ab86630cca03041898b0b166242fc4674105825201943148105218a005485c817c802b431423881150c5219243d6861b09f2239c0ec82b1052a005413d840b11be01a437d91e514a1041609480650c52041485c816310f201a458a8667210d058e2c888c711d10416094862900ca19243d6871b0c3604540828163162a116c86b814f031a129c03488e30afe05b45f24163822a18a432487b70d121eb438d87ab0b2244d447388e91162076437d81630d820ac414a842d04420e0e62886b284430d342ce8221213a22ac581410580ca0be458a8065025218a417c86650c921eac3d6861b161e04145884221853a185430586170b3a35cc04e83350442096c19583d10705088632f91c082530194314812902be0fac08e83e5044223a42c989150cce287a110c6290c9204a40af83eb023a0f943db8689094e1e7c110841b072501b6648806d06c60cca361c3071169088603282210abe1d421f5c11d07d5199e0db8730825304a408e88c70c5219243d59083091a47845f2448d8c52164489a88e700d20d340ec84a700d904a6314812917ca113e314864918ca1eaa035ccbb023a19243d6877b01ea45548718067069a0d5c02d841d193e1234019806b089d11062ea835d0f3e11043398ae68bab120423b8b9a8093012439c826086270c4c6444553a3c212045db44c588ee2f92238cb150d86295a227d0c50aa50dd62558950825707ac3f28d2b05560d641b0833482374a941a680ff0cce4592035c1e307c5019608d907900ca18a430d90750f5a1ecc3d587b5094a1d7c03584c5227a0dd448d844f11d2164c4a18911146a28c40958457069a44cc385444f91a611c4128437580ca18a408d907920ea01ac262913d0f6612941ba8469089e354c5c1444f83d645cc5bf84fd13850f7e1a683de86eb01ac03286290236131489e8375089e24b4474444f83d644f483c90750f5a1d5c2ea87bd0c2a31b422791648bab44f483c90750f5a1d5c07f92a518d90dd6035859f03d60194314811b20f241d43d684c5227a1eac3af87b3094a1d5c8b985d506ea04ac952834d01fe14a4333c6150f790dd65a98b7506ea2702262c11d224a13141f588ac898b0f944a043eb872e0f961f287e503d620743de8c9106c60cd208dc06b00ca18a430d86490f5a1ecc252811b16de199c1f58b83123607ac2cf89c323ee20ea1f5d13d0c5219243d984a50f5a1d5c1f589350eae44f41cb83eb8fca07ac1f587bd0c2a0a7c26243eb81fe046408592a507d5199e89e8629047225040be42398fca201208dc06b00ca18a407a8961023644e44a1817d872e23a2035c0650c52186c32487ad0cce44f403583d30b2208e2035cb610c52199c5b7913d0e2e19243d68757101a22940be84c300d5203689e8b6f0c5219243d687ab0c36041463647178c921eac3d6861b129e254c082894c8ccf19243d6877b0c3604745b286b50bb73c2c2d445d59292253c4a6845712a9139e84d83d2823715b41ae922523d61d0c915811b0cce04346d9900506f23dcc27381f9101916a627c877b04f623cc2048d0489e71f940f592bd0f7a1854262c29d065a45921f5c59f110a0de41f683eb16ee27042b191b916e901960328b6f0c5241d43d58c6516c104469528b6080cb18a4032907909e633d2032c065098a045c25c8c910c5219140888cc522760c1c0ea82cb02cd04464a0892d11060442279d155069a1dec47984f280cb18a408b8061069a44d403284f38d1a2d92032c645098a009403244c592ee2d92032c62920ea1ed430187b30d3a1994331817116a222045b0887d16d6019420187170baa176c27984c50b52451a4bbc6290253239c0948c9e92c70a5440f496183d60d7440e483ba3722dfa2d6c9f70b2a280229bc563107513f60fc85ac86b70d6c19a437589fa07e41ba8536928b15b40124111897200942b6874307da0d747cf81ed0221238e8908b2305f201a2198c59d0512011e813825a802b18a489a864b0f5a186c27c827b06621eac2c88015085a1d9403440158c961eb43c585890c5244d4473804709f216444718069002a1bec0ee8a20843726fc0ee8a32802f086c00b49438b26163c52049418b2628ca49ac8e91aa6164c520492d8b1e2daa2a9c55311d11d9617c82ff143d182651984d985f62bba23fc47f16a1088631484d90eca182200ac64b0f561c443d6871b0c52186c14b845b21ae08843cb82bd01d2005222bc40b0c52115a494c64b0f5a1d5c3148d531a9a2faa493c7e50b3e149430a8354924b164c5064921992e48d417c8a2288af13f47b083750a6e0adc22b4355a31e0d5248fc7e5257a0fb248ec30105f22492486c30105fe243248dca37129e1d262c98748921f320c5154901895225aa40ec81d07be459430a8f52821313fc08446b185f2336a02fc28700bd0a962c786b082cf) (ReplayFast.packedGroup 6 0x58e4c792591329058619485d9064904a67ca8fdd1fca160429f8fe6822f24542568a54820b2c4c2568936817724242558906817325342568b708137098c60b84ad12f501a663f83dd06f5005e3308583222e0f145524015802e00545604017802a01a400b84a70f7e1df48ae86c3022e04a200bc01502f6059c00a806902f6005c32292350c9a16342c789250f5a2b0c55c81eb0eae02e41588f59013618541988d7315764594082874a802f05ec03480150c8a058443280bb02fa058c2cf81eb047214dc42d87eb002e0a920bec781022a13ca0b0c64d002a05843d6875702f601a400a86450f02167c0f5817d05f22a4c04d8105152d05f600a8a9e82f705ec034801502aa24946e2417b80d200540bd815502c505ee00a811707ca1e02034c01500d21efc3be81170f8245720b3c47d1571058e48688d882c3247454f406982c200540348dc482c3005454f82f9152101a62c88abc802b01a400a862916d219243d6871b229a129c08a8b19015f02bc0c6412982ce32443ec40698252005446a81610c5219243db86890f5a1c6c034890f20f60c5411d8a5a82c304a400a88d50c5228fc57c88e882bb12bc5ee4139811a022465c4129827200540ae89710c5204a20aec15d21ca111c00a81390c5219243d687ab0e221c6c1198bdd08fa2c6414b845b20f6489c66c817b0449057631486490f56420c00a91e117d104e600a8b68823706dc3bb40e9811a022412f40b981fe046408583df086d026e3fa8d3b01fe0d343e3406b89660dd2032c6d50afa4a1202ec56310710056032801500ba01ac1cb809b0c8e42e4034409b8902047465184a700d243143d386f680d7017400a806521ca01ac31486490f5a1c6c23e8a510d72447a035c01500ca4394035405d802a019402e80b9013603a485c806910be120423e8b9904724482074c6290c921edc34481551946129c1088068813702e402e8065002a18a4892806b023a1e941a690ab013502e602e801500ca11f43148c6d023a1e941a68155193e21e204dc48111d224b45b2888316a20fb4086922480bb019400a862921ca045404d86490f5a1edc38d868900ba02e42cf81eb09e642741f340b988fa058a02ec09b022a0194872801505f2017427983e680bb026c17c806521ca00541f3801508fa026c17c86650c52019487288e30c921eb43bd90e5193e1ad41a681d910ce017204dc01500ca439408a86451d8613cc933847d09f2164403290e50c52221464f908f069a05f2035c47d16bd0056032862900d6192c3db8689013600541cb80b9217233142c99189122902e6314811d19461e943398671094e03a46628593228a20c448a81b707423df428f90d0802b026c035864b0f6e1a2403290e5002a1d9413d806b0136019487280150c961eac38884470b2645bc8a28a1f13420a5c86080b90e7a298409c40b98c961eb438d859322de287c22d8731023633642068160813701ac32587b70d121eb438d809b0172167c0f5909d02ba24da05cc09b00d6192c3db86890c5202e407490b9198a08468c4908681d3192c3db8689023a12348c4896c8173231c04dc06500d6192c3db86890f5a1d5c38d864521ca045404d859f03d604143de909d0c2a45941a68b0f1a762c4a04dc06b00ca439404d81630c961edc34487ab0e221eb438d84470c52086c45b89d7162a084414b845b0e621e1405c811b062a131c66c80e91a61086e2c8821082fb076402e4163a2421dd4034409b80ca01ac314809b05f22c52035c62900d625040b19125072e33120b1c06b1282019431490e502c608445af41638c1201ae03581eb02c64494314817d198a26fc496917316ce335c577417d918e058e032806b0c52191487281eb022a0ac430a907522ca1eb41a681050eae2d7c69d8b62820b07ac08a82b10c2213cc2cf84b70cea0094342406b80d62d94314821b11cd01ae3148105224a01ac463810596ca04142c8806521ca04543148cc5226a239c253834d03b21ccc02e847f16bd0416032862901362d9202ec115235e017430b860b0c2a04141f1409ba0ea1eb43bd866321ca045432284f90a1e1ad41a681d9235e185c305861510b2026c082805d07c6023404480ad0df2096202ec09d00f20172082c38508c60d2c24983d480d7186c83a84e70f59019603581050c52019432487ad0e36058c8ec86b902db11f432a416382c601ac0828629023a057c1f584410baa079c1ae922507fa4514474416380d6041486281630ffe47648f2844a82c718a432487ad0c36047426284f90bb6423a035c10500d618a432487b3094a05542cf81eb0c8a33ac11c91f720fe112c8dc850c82ab04741f2406b820a18a40aa84a700d605b4262406b820a055433281630c52019432487b70d1204540358c9f069a01842258c5120fd058e2ce862902aa129c0b1912702db42e464f811d23ad058e082815508fa198431480650c921edc34487ad0e36045403584f9193e423c1a681d900c2427432a4155820a18a403286490f5a0554262859109f2423c47481d9060223c430d811d12c616a20aac1050c52019408a806b0b22327c474834d05f2018488f406b8c5219243d590830aa601ac3ff412982aa192208dc6290c3605f2082c12900ca18a408281632172046c1cb822111d1046e85c86290c921edc34487ab0ebe1ecc25287ad0eae))) (q (q (ReplayFast.packedGroup 6 0xc948db8371050e333414582e3017e031c01a80d3056500d61718709006a0dc41458287199a02fc04a8683001e06b40d28341038a12ec6748783018a0d942f180d8806b0dc41458287199a02fc04a868305c6003c38481ad034a00d40e284bb19d21e0c06283650bc6032201ac2e3001e1a0c1438ccd051602fc048878f0c160aac02b863d0c420f1406390b9035a26e4085833b073e05fc37b8291006a0b345868ab719da2eca166cca905990e7e366817f0dee33144e8437f866249421b8c6830ed50dae3de81eb0c2a3d421a5c96d12e224544ba91e512550b363f9923485870ce485942a580ea1b8406c4291979a2acc5e98cd7161105e640b81790065017e2bb805e81b3036414883af075637aa148cddf076240ca036c3a100d909ee20189da84db00344e8400f801e0454171826d24ae0acc1568151053e0c8c72e814684db098c007422384460d9494f86df0242019c2a1843e84c70b8c319422389720d92007c095001d086e15f914b221642d20bdc3031b89028613d80a082b305648054175a3420ca20accbcf17a1054e18980c4824f369445440db8d02049a04cc4cf013103367fe8ff3073e3fb2050cff31a6e373a04cc0392005017e06480c4808f0b9494e8d06806b282c5278a4d19ae2872007c04705c6003c3638034808f0b8c0078683008e33441e8404785c6003c341832905c6011c007924f05660aac14f86110bc61e0c050814a808f0b8c007868306520b8c0078683008e43cc156829f02a60c92023c099001e0a1c07f822b00be177c02382e30d0649f41928291059a03340ac800304460fdc675821b20060a942728f1e819b003c143927d05c60a443418325059a02640858047050e0a9c07f805f0bbe178c675834b019a1e0c06d86130aba15dc1f084ba81b7015c0e68619080214040f84099801e0a1c02b8097008e0262050ce5d109502661718ceb194d025e28f836a808f003c171868321020a4401ec2e319a9003e00780a10442011c17183d1007a05441148097016631842e38262808f0b8c00783d1001e00f42bc82e3000a08a41ea80da807b0b8c1b8400f8142003c11083e6801f00f400782e30af615e4023829080df2ebc34f8bd2808f028411080cd053631f420488d724ae03fc421817b008e30b46d082c2808f10d43c4853d0b2e2a243da809914e900f605083110c8a01ba007c2e30746003c01e857b006900f68f4829d0c16184417180471a55003e00783a3014207ac2bd8365007a11e46e08c2c807b170c83880d917a1003e1d181eb0af607a40f18233001e05d48d083650079003e29682e3014215ec0a682a7105609b4188863f08560dfc7da800f08f201ba007cdef1e96413c82e800f20710e8e17184e12146299c0f5857486d7478c1b5439385fa10421bac2e306250b0e46b923482a7397406940d9a07237bc1d69066808f167c6c3805501b2011c39140a182a6025c05082e307a2054c93d80a105c619140a88005045233442bc80b11b3a19a41d2830e82eb0b8c43b8d9c814305d4171870d10ee0c8c192866f014105d60a98175012f0b8c04b417587be07ac1718175052321dc1ba832282eb0f7c0f381530c8a15e4171882b03de05341538ceb019a0e4c0a585190c7e05d41618cae82eb15e431f81ef05c6079c28c814d054e33ac0668c7d06fa20ac1c9851f03d646841d18291015a122422180391bda419471b903702ea1baa1f3c2e320090f7e171815324f6025e3228034807b33ac71c803d20721a94357809720cd0f5692b829b0c7e04ec169403d99d640e46f7803d20cd0f46386804b8566012c1d3c07d01b702c406d830f1b390e9692b829b18fa04ec52440a185660464155829d0e1a1bbc1ba80b10142361a1c9c54107071c9485691e686ff0a6c111872521590dd60a580c70ddd0cee1bf833b03ce0daa1b8c68119a213821a5c89d0eb22282198c05900b60aca190d0731f62160483043139ffe37441d68fee82ff342c0bf83ff1b990a968008ff70b023e5a13dc27b1b9a0e946e5427b87520c82131d0711fa61744833423b9ba23ffc1d38ff4844b127c3aa4211843a29b20a9c2e302a633ac6048211177a169426190072006403c1fd84d68423302467584031ff9054e171868109c2436c30582ad01fe299c2e190a30422163c11281531b2a401c6b7857503d60dc4194826f0bae1e643a483d312ba31c44ad422588063ff423d8475181e168c800421185c61a042708cd114ce428c1088bb1179e1f0c803421185c60844653851f0ae9084623d8475182505fe6aa839f1b9101be5b4821100de301c04a90dd02fe30fc2378c2a82ff0b8c04a84e103b246342b791d121ba05fc610846f186d05fe0bf846f24b230ea0bfd259184901be0378c0682c718d438c406f85c646348e8856f05c61a0432c860b055a03fc840844903b2437404a817f00de058c0bd417f85c63f82037c8431b663dc411280ff03b205ec0378435081630ec92c8c3680df0ca43ad86f50a7a07646b2826f23423c7c43b8e2300de05fc10c85ad07ad089656689e503f23092108cb690422301c04a90dd044308845dc846f175d088671f8d5c8423301c17182112145086e5dc8759175d084634082e314ce13842e190070aea147c6688ca717a105f62058c330f1105ee61f87591855059e30f83cd09460d4428785fd0f89) (ReplayFast.packedGroup 6 0xf2a0bbd26b23fa017c0bb861d15ca2d0c5c7839f074608fa0bbc41523520b3434384bd169a08f4178404ba3fa087c02f8013046e037c103800f0f720ebc3fc80ff15120cc4508804b02ee071421e822c840f087c11b915701be31cc02f84150d0e081a11bc0130c2a185c12d90c30a51087e11b90b904f6188c10f427b80260a7c14e8615002a003c171832d0ff214a40b0c66f02c108de04a80148027200c009881f04f647a408c830901be017c8b9828f07be2a246a584150d0e425411b427ba3d2005210fd0c511d20d2c3664119843e2db2009c11923d209ec00a8012843f037c935839711fe0dfa08cd1e90c860d6c158821f061200542008f5902320fd210fc65f043d0dfe4ee837f04e60faa200c28f0b860f7c5088fc486b747a400a835a87ff15b48b8435b86b627721fec2731f190f7e1ef8a0487ef26742c989c887eb0de4221401394be300c60389dd16da004c58e43ed860242a21f5c8ff212a2db21efcd63172e358c1ef424185fe09048978aa287c3042c08c8032848709d412143298a3a1ad2192c4af14a107163c583d30c3e17cc61681c50b09062e8cf811505c61ee414f8329064a1c3c0c542a7854e48d2166c2cd15fe42a44a342a7854e23a2054c0a905f623ba1efc27514850f560fc8b3687a316545b2439f93262b94624809502ae0e7c5c743cb92ea12b45fb43bf8ac63db21d8ca6d08de29e21d7c8710ac621ba1a5c34b06060bf450f40d583ba03521d5c2870b3a003c0f585f10ada1aac3a5852a86b72b1458e897518062db41ad8bf6874b082c6d99288873f06dc87c4331874a27aa116cc4108de30b20bbca89045a31040bb8c2c845b2a241168a5f073e0cc461443a783ce0dc21d2c37502ee279a1d1c993036e2e3a05dc0bb095a12cc4f0439f84ea168c2eb87990f361e2c3538f8923722a721c7ca0d19ae287a12cc25913b50dfe1cb89232152290a1bac44b13d611bc4f3437186f21b921b2c97f08de260a1adc1570d6109662cb89a08327064c12c818c859b0b344ab82fd15fd0cee4bf8c6913050cd68e6839a8663165c30f83cf094205dc61e8b331f123102140c427254248b210fc2810bde087a166c30105f2251a131c113024600cc19f8262858f17e406a42a5854a12cc2568a62854f189431487ea84b3015412c42a5922e12ac48c429184de17a2145d099180d09ee00a8bfe834b166451940f981f20694521426d8c3a4a520d2c0f9034908de00a8b95154e290c1778afe842308dc108426382461ada12dc36306b5081e1038b1c80131c94856800884b3064c05180b121f908de17d82ff15fd08b661781771885084651782f91485081e5b68ac514be1ae460341c5985a084459441538cbe34b206ec0dd02a631620dfc7650c110696180892282b32f642cc8a5082a7165460440b9a3f2096a035c06b017105364048830829721d441e412788062e9a08fc43f0ce2196207cc30305fe255a06ec59517fd03662618c3c81ab187481040d388fa2f7a064c8d111b611bc47240c7870a0efa05fc2371ed102b605685970b2a295a056cbfd0b322972025ca8b18c22d3c5758ced185d003e171800e8043166c294400f8042003c025924f014b001470c404b8042012c02683a68097012c010c2630041025e08f81e303d206fa010c2e307b2008202fc0d5257e251a01ac51f0aed008600790dd001e00849278d1f001e0b8c01a8021249e495c938805f012e0a6c32087251c32042c0e392b70066107c05285450549029645788610fda03e445140978536190439284171986044c0e684011a9e3484046808f253e15ec2a380d9024d017e010924f001e347c010829b001e41dc938924f05c6495c70c81c7021600cc32080950e4605fc44d4021801e4374010803505c602540568579041a025c15982ad0b8a484c14f805f106e0dfc05281eb22be172406385790625029617185c5055a0dfc2bc80d90189017e909820d0af2017c0f781eb22be02fc19d85c9014a031e4e78da5179a343455940bfa2be15e406485c902b1025e01080ad006a15e404a82e3012e015c15380bf0216031c8af85c9054a0562063c2e3001e078c690872508c2052a05fc57900be07ac8af85c9014a056202fc36500bd025e2bc82e30556025c2e2861501a6149c4e7833124a208ea056c2e3029a008401a800f015a13fc05f8057054e079c0f58ccb02f102fe00782e3055602b404a8119017e0e3c87d83351a56333205fc00f05c600d431e80ad0556185c68d84ff0aba0aac30b80c6815b025401a857b018a0d941ba409785564ac414e8206804300d417180ad0566025c2bc8db3246600844e740a58af208ea04bc2e3015a0ab430586171a36003c17180ad055a18541598035012a054c0f781eb199a0cd41c780bf012e39fc052855907ea0c8c06e87070285054e2bd836502a502b601a8095015a0b8c08c81a50af236cc91982a5139d06962bc82e30556185c30588872466034c8bf8cfa81a70d940628d0f04f640ca056c095006a0b8c007810b0232034c15381a5011a02b4666917f0e6906961ee83cb02f20b1c0e3857b24660a9413640d382320aac14e80d306da023404482591999034e15586150c2e003c31e838f06464a2c063c63d045a118a010c27b004102fe1c780a681230b2c28b8673192100d600790dd05c6003c934868305c6)) (q (ReplayFast.packedGroup 6 0x185419c81eb014100761d0824b094e42e4118829b003902862cf85250ca60124050409d813a07b41be401d8c76079400e81650322122c1fa41e588223e7c2b7916c832307940f683f4803b18ec00e81e503220d24221401d8c76167c32f801d21b21c8c2b78f9f084e49ba00ec01d091702741be43a18d66122c0bdc4a7046242e429983a103b205ea249c4af161d0e8631d8533232a0a6c02b83a089171bec35986650f7e122c246c4bd243e0cf2245c7bf0d661bec184848b0aa2123480f85690312100c80b448d8f7e1acc37d862f09261f4c34e848c89271acc4fe815c891b198425784dd0efe2d7a245c62f2435121619290b9094e316c3088b2e89030b2c06c447f83d63d4223cc56f001d0eae007891f0755093e317824e88e3452492742e985d24742234c53f2209117e2618fe91efd113e309861501f9047e08e844f023d0d6e2658b9a86370b9c1768669232a14cc14d835b20ee0c6a20dc6370835117691d91e088af07ac06c445583b2004a229c2790b4a1e748c2444f8c2e439a225ca7f04e627ca20ec4c318950d96478836484d70214135849a87f30e1c05341939a260dda030c4b90f8247bc030841d03250dde0698014866b0fe42f343218b2a0cd2132c40b04c90116205862b095e130c2378f7f064247fc3e787d10faa1d5c34c860318d2114c276804508ba0ddc245444983ba26c2220c309057d0ff6872874a8527074c0e640b181620a4a12bc257051d0906139824087f71ef40f5861522c9089e1fd822682970a340468823113220f41fe814b11f910fe0468da511f910ae879805703ce096c124441b8ac2195a20cc9e713fe26bc7ae8a02882707ac38642a385460cb21bec59f1b0d096e309860d0a02096a197c4c106f9096e320832f04b600ca151c209054510462cf850303ca14a2206c76318de11dc2e790c88547190415144098a0e08142b1838d239640fc17b832c880f166c2b6922b244a145c2df43e78b2e16ac1f344018ade395a1f5c59707cf331c8cd43d7898613ac5c48eea879316ac86643a38b8628447eb4207801e49c41038a6887430f240f18442873f18ec33f8658834b0a6c0d2437f898618b48d4435ba59e386213ec59504f90a8e151900c84df18742ca826e82cf16540b3432188be3dfa137c6310b56130c5c04127824e3022132c61d1725087e2588900840f04d41418405040a29220fec65f03f907162678320834b4414169418d8cbe09920bdd2590aa1056630b8372828f0734019411b8d06062a069c0d30d06062c05640d3812a004c0ec811b01a6188c84784f908fa2f7208dc0ad0236004c0ec864d0f5a1dec35a81471582003c08a82e3233e340c04b8b190c2e182c1c2826e828f02b408a82e3031619c40c68c77028d046e28580ad00260454171818b0e6e19c40294119968a0bec54140d58b320352073d1e90e9e1ee2056c015068e076405686630c3a188c8fa908f0f5a13e410f40ad868e076405680e7056102b6056850b0b2227646d1862315820d6c324854d0f6607e427b84a524ba14d2056c34703b202b41cb811905621df43ba912482330e5c2cc8207034a046c48a40e7868e07646bd914c815b02541a3850b01ce076405690b90562071417d82fd122902b600780ad02b2159c23e83e681cf025408c91f501ce1eb208cc9050ee6268408c817a86fb130c4c0435b801e159c964434b8b820e2c82b42918b1a198c3d587b721061a2433c829106290a868da864c84cb10641508264868f4b140098014867704743d240d38b2a034a049c1eb124d013e02780928663185c1be42f185f2422212ec28704b90b3627f873a853b18b464540138dc6004a137c785196612f4209401381b20b346d191f50f5a004c30d809505c61ee48f4829d00a245fc13782f1232e087a178d0b90c360bc2028c0511b0d0bc64b9925316350b3600982c7913e360a158c2c711d1004e927801281cf1dec158855114b2039c58b42b188620e3a14fc11913ad004e66686450f720454009427b816631ec22a4201868e080212dc1370f41087e8a6897124a62c62028c051043d095657c8a32847f105c203423d8b1e465a11bc56322ed08b60078014843f05bc05c40d981b2087c00782e30255087e962801481b30364689922f05c6005206cd2c500961914009404b999a0052009c01300960362103c599141904662cc89a081b3005431180d9001e47d43d58711023202a40e2821f0daa0a5c31e838d194232cc15c85a1097a04940f9846d0c2615720e2ca1f060624da08cc1190c46431447491990efa188c47484a723ea1eb438d877b23aa32840a78485097a2bf46cd8117222a14541a69281183504668fa87ab0c46229c08c90c511d1036636680d9012a1d1208cc6d7162a4a5c12a8abc81b347d43d689d722362682025c013002a012c0e28119040e036410f8dc50e8e335c422421f8152335c3f940d9801e03648a242078c4619243d984a50f5a004c00a804b038a046430d817721720f4c05488d709fa1fca0e2c00f075e47a20bbcc83143d04663a286cd001e371412c80d98ff247a2025c11d0742328a009c21f009605dc009811900be23fc93580df07ae14f458e84150d42003c8fe829d0c2a182c14a87b901fe0f844ee833b158a430494991a9057203642d081f3191d05de04a804b043e004c14a817701ea) (ReplayFast.packedGroup 6 0x5a024c3b9009108c62cb876e841707bc1d34201a4ba19e20f6cb0d12ca2d740e8c1b708b906b616d839e834f0d6442441a595460bfc6da8728833b0e9406141919f3e063e028836a82f7187c84a416b8ac23db20aec2e7245d047e173811e8247169422f41138226048c1d3874282970f5c33083c8828309e494841378ade4992096c56b1289042e30f8852820f1c744ba40fd843a0902071c5931b89031e3038d7c805b375c1d49010804f00b40f38027065a031c16540d58c5a130c0f640c383f20382045c9cd199e26f203dd2a10295002638681e903c643cc14d863b073e042c045807b23a2196468f81a5001219bc09d813907020ef2053d105059d01ee045839f0c76104c32c865b0cde15d409c831b00f5022e334908080f71c340f181e921e6042c1cf829b0c76104c7da83830722076403d817f0452001413d407b975a2e945a991cf175d01e62ca91610e523142039c3a501c101c623c8046809b13dc06a403f807e141c016802707b210ac01f80e1056a009c223808b011a01fc044808f1c4a37447cd8ffb1dca030c1348135009a3a5c805819d01ca46f2026c0b7007e141c2e5403f805a111c1ce81c7007e14b41c6805d056a0134045808f1ff63fd477280730e7e42bc0968e9705923f92026c03f09fe00b40e3805d004e0f64124403fa20a00b6013802d1bc645cc01f804d1af24ac2026c03f005a378c2819173004e01341048070809b00fc93280d9005a45cc6018de30c1a184c01382c5009a02dc47e85cb0b6636e2026c02d22e6378c309860d058a013401383ff06c200fc303861506f204dc16a831d061606b4693404d807e00b46f185030c0e185430983ff06c2166c8b98027041601c402685f10d060a1c666807906f202f41c4831f0bee11b203cc04d005a45cc341859b21790136013803f005a378c2819173041601c41ff836106b208e4146837907c21f2201fc0d924ca2772016c0d924ca2774016802722f100ee1bd8d1a805b00b4932815c805b009c01685c3007d00b60168027051e457c2e4803b1b7100fe7eb8df3042a3d9a016d26501b2009c7cf8d291ea2167c1b084ff041200b401f8093017100fe126807113b900b62cf8f9f1b0d009e932802701b200b401f808d011201342cf825e809b02240468ccb046a20f201fc027007e01341b0835902820f8a026c027007e0504476403f804e00fc6798526807f499401380d9007e141c60180e1005a0ed42e18106807f009c03c803f076a013420480a7055501360138079007e0744151820a807f149c11b850304b6082a016c02707fe378c1da83610c2a156c01685f706f100b601383ff1bc60ed42ad859b01b24994046808904be20f409f8cc0804f00142839265007e00b41ac8027059500b6002850724ca00b4002803f83d638642e283090096052a016c02707760e141654027a4ca0014283817b01fa063c0d383b5009a05ac223839d026201ec232925b0c16009c2e18f83005a170c00a800503d632dc01f402d8282038a013c131005e009c01683f31a3a4ae40c841a7809a0ed40b58015180506461f0833682d7009c01682f6807f284435f816b20a6399c01f8e3c831f01340c4c2e3031105ae7c3906d0a624122083d24b201503f60178027005a0134367817b076a0d7421180050a0e49941ce813100f643c4232925b0c1604c42908423004e0014223901b031e0aa407e81eb034e32dc18f92bb061205ac0c88f79020e3dda0c8c01501f2037c601841903f22b120bdc17b031f01340c4c02f004e00b41b6417b85b204c4211818908ce12f40c88389005e00b40028507009a49940c7859b0f7642f430a86710d064a8c1548015002e1ef40bd8c030d7a18ac0ea915701f22f840f6c61f2351063e0f580050a0e49940c74189800a141c93286071abe148c2cf82e3002a095c0c44191884600142839265028204c4878925b0ab6182c6af87bd031f0b8c147801503130f7c1d1417b816a069c227803282bb036450840978aca025a0a8c36f02a217fa083c483020d00de351803681c33dbc7b884e91e21028630e8595079d025e33f8cf6803b1a246284017803a0cf437d80970f2a005c13991f50f6e1a249058492812f005c00e833d0df609cc33280a103b214cc3df83150e521c6c04b40a1802e007419e86fb04e605742498cdd00821cb49054097803a0cf400b815d0d72124a00ec0970d66007400b86fb04ea08f40ae4097803a19148b5865f002e129c070824b03121eb43bd86fb251e057200ec79521721a040c54017803a0c940bd87bf094e45ac32f90b901421a046a8824b18b61acc0ae82310c5e169437d82e5001e025c21e8c5f084a1e2c2a88ee9002d05ee253916b0cbe02843408d510496316c0bd86b281431e54050916b2172129c330823108ae493c9389257049607640f1810f21d207f42a840a181a6115c125401d814200720c4d1f50f29007600e80150f29007600e83248143344c85c401da2d6121400e409d8c76488200ec6fb0d660e84125859f003a1efc04e881119c2154204ec01d0f7e0e8412581e50cbe129c85c8d5104621bec35980a103120cb404e801f067e0804327865111f63f920c4d0b90cca0622050c01d0f7e1bec35990b90cca02840c4c48d031d02861d0824b03ca197c25390b91aa208c419681890142027604e83668143)))) (q (q (q (ReplayFast.packedGroup 6 0x213c92f8856821b020c042810d104d043e10d81cd118618ec348807f010602048ca810f05b60a6c2998dff0bde0b2c6f0421b839a230c041808504360c24765421b810602141708ec8839f06148ca41cd839e07340c2821b232a0b9c18480851f29073610d8081010a38540e68308843705b489541cf82da44ac04180851da6020c0428ecf09ca3ae20e6c081010a0b84709416d82da167492f88b30cfe020c043848f098216d43ea81cd21d6420442041cd8106021c247876d0d0e06ae042816882db020c04380851102231445e85870f221a1c0b4c99710c504fe3488ae902de1a4404380851a7a48f42978d40821b2094317923e820f217441f9181101502d617e82f2814f030c46540758616029a02ac055012a01d202ac05500ea08cc090806080ab16643118233072e23a402a894b23ea1eac84180550b3202d448180e985e2136c87a40b5a3ea1edc3448277233101d603a80d3249e495c0ec80ff016a005c02a85990c4647d46e2908f0f5a0bec2fe875702da10d46898938816b08cc28580b500ea02f614d924f05ae49cc87b407580ea0bfc26c40b580ea0bfc17d80d315dd01d631180170b3223a202ac171015a166402a830303b23714282801680ab0c0c2cc84b10561008e08e8022805b25d40db8b6c8047000c27884170f4a01d401180b501d1008e00187a524ee43943e0841709e2008c03a80bd02d2015401640b59f323ca2016c0030f4a105c278802300ea02f436f929f020e04fc016833906d2016c05a834706560c34093857b203100b67ba8309018a15dc016901c820f1e94001841700ea02f4278830f1fc23c6c2718fe2817b02f409980e988ca0b0c23340758f821e9400190b700ea06ac210407580061f043d2927700464394278816909aa01567cc8015020d008e08e90e50dfe022400184f1082e1f043d2802324ee1b7c02a90b700660ce47ba80c50aee01d205ccfd91b8e0eb47ef40b5882e007c182823f0ce63812011c3fd0f49000e20b92611946000c1ab841718ba19cc21d80e90665000e2788003004602d41ab835d082e317405c81cd006604c41418509072902e687280b90262043470e849508ca0ed40a240b989e202d41ab841718ba125a05ac417016a0c1c0038283039e02e42e28014839f105c35e40b98c722332011c4f1012a0c22001c4f1082e19ac302860d0c22197c336888d090e4a04182835704fe0afc8db910b21ca1bc410d86fd0172098401181cf0005086e32f827f057e086c0e3830f0007000c1da878680fb0f64881807c844f27340db890a81870b9406140db8a3e3262061c6810cba030c2b8800e8187097c27081d904ae1a0412d92590cba003c2b780db05be0e941768227018627a2113c25f09c2076412b868104b6496432e800f0ade036c16f83a5044e02543ac80c313c5097e27081d904ae1a0412d92590cba003c2b782df1579096e04a825b044e1d645ef425b84ae1a0406d82ed05be2b541d280c313b5095e12d86810cba003c2b882570cb2182c06d825f184e2cbc4be80451649097e34086590c16437a12dc2570d02036c1768095181d095e34080db05da2f9c3ac82278d02196430591f081c7095c0718645101e23446758375044e00541bb87ff08ae03640f791d903124544105868a844f344c96291f511e207643d683030ef6476435a84570ffd038e11380e308ae095c40791c90ffd038e12b8227101e038c8ec4257823a025446e8014849b344c00a4227844e087c07a8016844f005c2548477193a2f8a0e8c35b178906366a3909482e702dc1ee822682c7273c5d282752355055e0f582aa8297299c2b08fba827b0b9c8e841239d62401409e8e64808b01140e88122808b055c17e84b10986052c022816302e643ac3e7824b05d22fe20b9c2e905be2afa0b1c4c30c5a19ec17e84b10f9e1f5c125868922ce2d920a5c2fd0962052c0e88162829705c40a58a6702ad058e5b28b5107a2187420184750d89048e0ab84b102e2058c0b98b51080611d40918b6882e7299c0a5416382ae0114027816317b646747248b6682c7055c126804f0a1647843eb868904b6459c5af415785fa05cc0b1818d008a300c126815717c1093617e84b1098618b4237824d0ee21f3c27586770b9e0352126c757208235342c68a6a831b0bf40b984b10b9a2e9c093825682c70bf40b984b1098617345ff80dd0c3a09bc12581630726300c3b88ac517ee03545f0818d174e049c12641738962130c206415785fa12c4900817302ae12fc56987690b4a1ebc4998c0682e7130c2068bf6808b0bf4258839d0b562eec13787cf0fa21f5438d87570ece1ebc30184bf126601140b98bf717fe48045f04173873a16ac25882fd04de2eec3e7871b0eae1f5430180450ece12fc3eb86890986097c0b98b5f17b206dc2b7840109de0c6418485d31b020f4a12fc25b02e7013c07a8bee808b0bf425884c308de102c022843502e613b212dd19d17b1052e316814b04b62e842d590ed001e2d4212dc14b0962100c12bc4750539052e4b7814b12b1093623a84ea829711d40a5424b8c3a1b4a07ec59301f9024e096809280130b6c004414b880618b4261814a8493189c83a87b50c061eac8418e4b18de2eec26189a90b7a16ec8ee84ea84830aac11ec42b09fe092211bc301036508c617f823080971f9402542358d86) (ReplayFast.packedGroup 6 0xa6c03a40198016003c02c800b006a2e7c4e7805b03ba003c021863b00560a6c15a8f5500320b4c743910508d214b42a2830b03923f047db81951f7a11446424019806a002c00780430dce432c00c870680b7002c5224059873e058a021c0350c760a6c21482ce8033003c014801901124a84416828d03e22de201ac00b001e2cac1478163006a4a847d940358016003c5958163051e35240d2800f16560a3c005816305360aac015863b00160a6c0f781e70a32110c26780391f7900c65ae896508d62f4a015c2d9014d007e5ae8bd3149e03f4586400b85b2007c005817f0e1a003c021800500560a6c373809c8057010c38680051c32122414d801f00160ab409d811d1372033200fd2c500560b6400f812500160a6c02d83db07b2237407f811d0dda18ec31f857700b100ae00f82d9053602ac00f82d9024a002c14d800f07b200c4015833f0c760ab496280ff006a01667fa8dd10752048a015c00f005500c614d863f067e00ae16c92c50bba147c9508fe4803f002c14d800f05b2007c31d863f00561b9c02182ab006a08ea015c2d9003e18fc31d829b055600d416c8fe4803f22e416c829b001e1b9c021814307b2047402c87228017003c00f83391b2e002c015803105b222e495083e1028500c6015801f00160ce46cb829b05b204d409783d90706016c157402b803e00ac19c8d970536003c16c8135037a485486586ba80170ce46cb829b001e010c00586e703f500ae19c802b0672365c00790cb117100ae0ef81af040a386200fc0a5068a007c14d802b0062055c15f8373005e0d0c03481b90166010c16c80b882af02941a28343003e00bc01580310536003c16c807d06e601a486581b8814b0b6405240b582f213fc0f840a59b2e055c02180b303be06bc0c280b5014a384205ac29b0f5202d41674185a2060afa0abc29b001e0f641898157030a06b414d85770376077c05b824082af0c4c1ec8157030e15d40dd81df016e069611e8532830f0c4c1ec829b001e061629c8545245a443c0c1c1a90615055e18983d91b2e0a6c00785790af613fc63e854502ae36a4916828f2542084c24083de80a30a3c08f81eb0b3e48bc15981e500a106065f6875917c105b63a982251c85047e08f811d13f5006e00d818882d347040e9816e827f112c5c5410fa346462c51c41079ea60a1207dc1f900e70b9c03940ed85ca299c03940b588b24ada053cfff1e4213a48024087a4ae442a004c9e105be005c5b88b210012302c8e38137183a305c30e8595028100265b8800914c609cc20e4085919a04741ae869b00d9020e181804c808708a40214081896206c426484ec80ff164c64d404180fe1eb4020407f81061c6c0d5807f008347d4020407f910201043d6808100fe231404280d305ae335407d4085801e1e2c38d8087010a21ac05a885105ae23ac238858b1f36159c45d407f80821eb4053800f24e2115c927925703ce231403f83710ada03b41158ed4814f010422b871b10c6029c05a8824814f020c04282fb05ea0a5c4234081910202043d6804101a61c6c053885110d602d604180850e99029e0208457105e1eb43478597014e076405a8812814f004c020408191021eb43bd80a70b2a03ec09f807f0106021c040927105ae0a6c927925703c607646358511117613d431f861901de3b8470f8185066103be31f80ef1a1200ca07dc50b01060204042927105ae493c92b8d931c263b2468b81851949029e3d6868f0082029c22b924f03b220bc04080850b2e02d412382fb1015029e05388ea816b02040428242814f010404380850ec247d2020c10f014e02d4041808500821d7436d91bb132e209a020c0a7036e010405383010106020407d8183030212b425980ff10321f0440a40fb89a61cbc18b80a68083029c18080830102021413980fb00820914330818309a61cbc90640fb836e029a020c0410e5a4832053c10701f605a4400867f014e1fa43ee80b50fbe09cc17f815b210222ec3f187050fcd05a607d80a70fd21f7405a87df04e6020404285970349043630e8df4816b029c0418085021a05a405a886d1126265c39084d30eb902d60868169014e020c042816d030e02d442e4187810606aa0b6c10d02d2021c042871f0e42133426985890b1622ec08380a702d61d744484169820e03ec04380850ff620040b4871f099a16242c587f7117615ac7b6410d821a22f20b4c0fb014e020c04287e7132e1fa2086c10d021f029c440410d810e02142c387910d0e020c0b4410781f6201c05388970eba1b6c8dd8873014e225c0418085132d03ee46580a701f60b6c07d81070106021c0408e1f039e3b8207dc86302da041c08683090882020c0438081010a265c3438ee71f3a389c6bb87d7030e3c9408790130cf603ec310822e821f020c04289970d0e1f5c39085b5010e12f4087848f23c2213c69a884c821f12f40418085132e1a1c3eb87210b6a1c7c0208087021e123c8f088351a6a20ca087c29705f20204042823109be10543f0858d0f9a23e2086c083010e20a442e884105f6475439086870b6a1f5c24790eb23c2222c25e8d351111041e0b68083039a12f408781071052217442082fb23aa481c8754107821e0c2410d81cd118612f40b68083010e0204042810d020e265c91f871f0e4217ec3178e01008216d424882530462)) (q (ReplayFast.packedGroup 6 0xb9c00780191fc23fb438a92a910ed01a608f800f001201bc4c28b85013606dc0078b8500322b6430f8d8f062e1ca4393871b21063dec59a8069250901c6087813e801301d40aa80750fca167c02d800900e2010c629407180e200640048075006e05ac4ed8c4d01f62b7a038c07502560b9c004807500b608e4629400980120064007807500b601bc5fb89d515762d8c0b5827916261c145f8404780b62fda004c08b00ea016c03783bf008e002409b8c1f1806187c8484009808e01c400440478b1e2fca004c07503d6016c4bc8c1f001215bc0238b5e80e301d41df812b0116016c037861f07a61e64044856f13ea300c2d585d704f201c2044c59f03d6064203ac05b17ee01d40618bf50112013c045806f011a28e44e28b5f0c3e0f9c09e8b86811b043c044804f011601bc52a896b0b2e013c09b817b001300246058c631591022e6cd8bd6811301d402d8bf517ee003c5b1800f021e01d414789d501121c045f84089801a15842018fce80eb016c01b8bf680b7016c3118075022e21546cd81050c921edc344827717ae025489c407580ea01bc6e2407580b6456400e805b00c60d1c0f7814d03ce0dc40c4805b00ea018a03ec6d71b8901a62be8c4680b7115c03480ad15b22cd44f6805b052e335c00785e1188a30c4001838d182e11f43c28cd9097a0494232406980d201bc0d9896a80d301bc27880171b8a01a45b1407588ae27548fa87b70d1225ac03a9189147101d65518b6280e30b8c5c6406f92be01f417e89b515ea01bc59e82df01da299c1ea8a9680df01f417e8071166a257c57a8075015a493c0378b3880fb257c0388951130a01f44c680ad23ea493c3d681d90ef61ad44c4407d92120b7c0768a67125e07e44c3407192be01f422b81eb01120bf44a880711319022657a8071167901f603a891905fa289203ac2fb060624f2037d1f50f5a1dec0ec86b5166a115c5124069a49e07ac16b8cd51b45018e5f7859914a9016e15a801480b3187430f89f913ce021400c400d8032003c0068b50806b2384344810c801b273c01a800d05ce025c5d2827900b20c444cc8035001a0b9c04b82f9062202c418680c11fbd016602c8035001a047c17389cf002e025c5d28279031a42540a589a480b31bdc01a8059001a18dc5cf859521aa2e9202cc16b0019012630e8599224500d65d08019001a273c29680fb00322aa2006c00d001e072c00c8ba708ae031200ec00f00320052006c01d174e0064006401d801e2d445d389cf08ae00745d2802523ea1edc3448aa3006900764e791f5003a1eda021c0211f3e07ac1b585250a020f8201bc0370ad6463201bc1ad008600dc2b5913f061a0b9c7f240438ad619fc1b740378cfe0084063847f004307ac0104033834200ca010c56d003205547ac80210bca05bc93640218ad615b401281551eb2008401b82890e960df201bc59f00420eac2b580490abe0364601862b0ada009410686ab0e961c542f685a10086083c02c8f4f006e3daa02ccc0303f22a9c0db89308087089c04540218042140420887e507c20fea020c2db003215a47df400b873a002a01dc2dd040d00e616b8cd4806f08546de403380821ba2018c0410db1004602089ac800b1c3427f8563002203cc00283c08023158c01580311ada18fc27f854f1b52428400888cd0d29004601985630a5a0ed46e8839d0062153c07082b51ffe033c0088f5b06ba4014850838d06ea08ac9198f9b0e1e080c712914f006d00ce2b18031071613fc6af85c6806300ac2b1863f1a7206642b1838709fe15541a08033076a00c2019c56309fe49d42918d7f0cde369420d8c06806313fc2b185551ada42841e18361087e00ec19680f7029100ae2b1803f0ac6007e071900480330b6414d82ab0032015c87940198062071c104800b005600c40e38039000a0f64019829b0c7e14ec30c8443050a03c400780430062072431f829b000a0f642f7800b005611a40e380390a761864142844303b200cc00c816f003e0ab420980ff173e01640e888c917a501665cd862701c6239c5d782a11781007e0ec81f3139e0f1c00f855f02c6085a021c63f053600c400283d9001600ac0e380390a76186414284430c7e0a6c168802b006200141ec80db0a8a14b4234803300160f640d181691b8e3c6c7ca8edf1fce3f6c7ec8197019609aa01cc00f011a023c9508209025222a2019c031003200ac14d800f0066104c386857703c607a4002853b07b20dcc950878c806743cc018800b053600cc3c6870d00ae071c882807d016900ce4e7800f254221ec416828d04e63eca018ce1921e6002c0078b9b00620064689803303da03643138649173e1edc02a8689146200d64899167143900ce020800b001e00c4128805701fe2e6c070806300320a6c08e8ceb002e359c04c803303ce0a0463e8ba704922e82019c1d9173e40a40374031803200ac00589cf0536003c15684130e1a015c5cf85770af607640f1863f221e0b3c07592a100fa00cc0fe806907ba1c9484681070aba04ec68985df03ee2a1c071803080330a6c31d8019059e003c0c182d280330064386800507b200ac23481e305360ab402b84130c76002c00780350cde19c433f813904c615d429d8373088603bc0b78099099e00e44648220806b18ec32c40198c760a6c0078019051e4434155800f227e) (ReplayFast.packedGroup 6 0x45146e280138016004622b81be8003093400580d903ce011c22b801d002200041cb801d01b2079c22b80151b8a0534356820a800308d400040118c8a1a148a286750cbe0e5c10f8dc4801700e4008800b008a03d400990c500f900e6008800b008a004c04a85a6802301140058011002e004c4538dc480234314005c00b00262fea005c049008a002c00a8347064e442c8a4825c8017014c02485cd0022038c01c800a8023398c004841f23ea1eac84190f5097a441a005d1f50f6e1a243da86030026002c596916716c1002e04084b10026130c63787a3219e13ac2dc85b7036a223c005801080a701148438013008a01248fa87ab210624fc0298dc5058e21e2029c013252e1b5c0748d7512a501260228cdf002647d44c887ad0962186c6d192531681011601a8049003a004c0298b411a26004c8fa87ab21062b8c14b90eb19ae398c21c8c57008a0022029c01300a6337c59f4053806a007466f8d1323ea1eac841801315c20a5c66b904d23c231540048045186d01460c5919f0dc619a433886170c16014c36e40499a26046c00a40358092014422b80350d9a007401a877308ae37140a6840704b1014602489b300a2241422b805505f6268202ac0d908ae007400b80551b8a05344e9820b08fa07547c5800880ab115c00b82591b890146009817100a21b3417e8457136d01464d98017002601444ed89d308fa0154311864d246a1eac3db90830d12459c4e38201053d015602889db13a611f432687b70d12459c23e8017246a007406c8457008e079c0a6837100360fda028c0130b9a01444f184570c4609642a4405188fa173400b92350026275c22b82588093004c4eb4001802e044c1ae8000808f07bc06c4033894e206c00b4013832602b427883770026142c6d191f50f5a1dec01980470a2207641a3404789f22c62019c049002647d43d590830f5e142c30d8da30066188c023805107360be402a4051a3ea1eb43bd88f3069e0d4c35a86230f56420c216842f03820a64028805593fa2daa028d1f50f6e1a243d5908321ea035c90586d51c820fbc068819b04ce23040184047a3ea1edc3448c0516d20be462889d88067004c0248033249e495c07f804703c649c414d850b1b4647d43d6877b03b2144427a8757180a22fc9048c010c7e110c90b80088093004c5ef8cdf17b9004e009804916be344c4b391f50f6e1a248b38b0e8093344c00e92c5008e078c0f491f50f56420c02882370fde01248f0896880a312bc0238013258a078c0f48883003a47d43d6875711ba012407f81108027004c3418047050e49fc92b404991ee04d4202404780aa296c0198055143e064c02a891523ea1edc344916700aa28ca022c41f220232fc1414041856a067460140378242455403391ef00c2088c3ed8472806b1a3400e402b8c260562006c13108c2051a004c02b01862d8c01a8bef00560b9c0048311001a0c240ae803700a207ac0388fb2806b00246898abb008200d45fa40418b2a27542298bf2806b275415a80350a5a07e4039802a806b2fc40ad802b97ee00ac0068014806747d43d6877b08aa1ad2015c02b17ee0034069402b97de01040228bf723ea1eb43c5871b006a00cc53f8c4f043a0bbc007807f15be00ac626404597ee47d43d780350c3617348ac8cdf14fa0bec1cd80952422306a015c2d7005501065f7803517ee010459c89b522a22892020cbef00122cec43480250ff2467a01ac45717ed00ce08d8008801b344c004c0470186011c08f8009001a011c020805700b6011430e8033006a27144d3859907d900d603780330082015c023800d00b600240228b63002e012453181b71ad200d453791c714fd01160228ad880b700cc004806f00b601a44f68a7b170a026c60b82730c3e018c84a406980b60104019806900ea2e1c0358083147101d6034805b00ae0104019807514262b6c222808280eb01a402d8041006601d425982a5089a306203ac0690066012452a40698c3a016c019806f017627bc4d38cb513e1016e08f804680af00cc023800d001206b416d828f00e235248e9811f0c7614cc8ca80571a3e0a4c0f840418066011c0048909130a254448c827300b624bc0d6828f13161264020898680b72424019891904e600244c285990c3a00340379181089a425425e8987065e29c400b4033801200cc5f7404594ce15a45c2918918c6292c3938c31097a420c8698a728067011c0378033008a087c02d82df0a6607645fa861d13aa01e41908b8680b7087c022861d00de2fd42ca89d5222600cc0228bf5043e01bc050849f008e030c5508a65170d0116023804505ca3352022c047008a047c25d40458b3a06b422087cc8067011c00686370582011c10f8a6700de25ac4ea8b6317ea06dc01a400d80b62fdc006803308f60b9c08f800f00320034004806f13c2305c5af861d008a025c60e80170b2a100c6db403385ce047c0078019001a00240198c1716be25e4022861d012e09f460e404593c22b2407d8c18806727544b5800d00d20b9c007806f096601d4045803301120bb45bd816d170e025c57a8045171500ce31784b306a244b418b87290e561dec3ab86971c8610dc2198101020617f4300840f0a260aec15e81db0065022e00c8aba80eb12cc006806906a20b9c007806f036e02241768074811319fc0b38b8a80eb))) (q (q (ReplayFast.packedGroup 6 0x2ac47f80b3001200f4010800c8087002401e80bd009d00961718008803b187c205862d0731002602a8069002e002401080d280130154012804311fe02cc0108017008a2d7c17c801d079e00248dd8d13022a02bc02e40438b3a010a022c61f002e00840228353069e03341e9804b0e5201a48b3806c809701a41e791bb07a61f3c38990950d96034401a807104e218bc14b922721d6116c15d81f5098e350a022c015002e03348554041809a02aa012c06900420094050808f008223fc01a806f07a61ca413b8054808301cc01280350042010404780a10c3e1054343805700c200642b680610032029416c803f16c1010604780a10c3e0f4c394804100a6459c0314041811e0f4c3948277241a06dc02240258042002404c804b00ea166c0428025025a1fe41aa820b1eae01040a785f480eb23fc010804b013200d400b83d3082a1ca43438057154601ba02bc07500ae0bbc00a404b809600d430f88ff00fe016c0248b5f00ba166c096829b06aa00540ec80fc8097026400b807b1a26012a03dc02107a61ca4065803504ee0352010c021011101060208f568043163404580a700423e7c0f58093031d010e042804280db344c032402389f20052006c08f00be0f3425184f7000f144405c806e8007047c00380b30006003c30e90e5016a001c08f809b00460232003c11d07ca003408f8003000e027c0078097051e3f3a006c11d001a147c3d2400d823e000c08e800c800f0474001811f000e0cec28f800d801e02140364007823a1e941b1859b0a2e047400187930ce202fc03d851b02a2024431e83f1000e13440604007800604742cd85170f2619c405f807b0cda105c278846708c6001c0064091823a1e4c33880030b36145c1b180bf00f6146c0a88145000604742cd851706c61e4c33880bf00f604c404886712179024605b809080f7166c8b985ff066a140c16681091e6a42b409980c0809f1a0c6784003809e047420b8003050613c4003807b0ace033a001c11f21ca000c04e80950141027608f90e5011e02cc05584f7000602342a58417069a498203dc11d018e047c20b91ef011e1e941a687a70006027404a80a101ae01ec06740d7816609b405540cf8f2619b43d2835f09e2105c1c687410505031e3c980bf0cda047c20b87a506be1e9c27883b30ae63dd4507863d0f6204c40608d1b02e5002606780090972129c02a80d7018e01cc01a806f0c3e448a06bcb5f0c3e093c06acd1300c1031e25c84a7018e034e0398067006a187c0a040c7801212e4067809311fe093c06340cf80aa033617c80688197344c02340c79a2601c2062c5a500cd008e01e80228183120c26a4009896e002205fc4b5001100ae01583b6806f057c01b402b8c1e00aa042c7e500f5013e0278084817712bc0be40a5895e0352047c08f014902e60ee8034811f03d404740b580d20fb4032401d96be0fb400e404182ca0022000c001008102ce0008bfe80b3000402c40b180020ec2042c001010902b60008180805b0004016407b800201ea055c001180502a60008448814f000414540a580020f2a050c00101f1027e0008126813b0004544409b8002037204cc0010421017e000805e812f00041ef408f8002037a046c00124d5022e00090ba811300048ab408380022332040c00111c901fe00088da80fb000460a407980022b5a03bc001166501d60008afe80e700045f0407180022b12037c00114bd01ae0008bec80d300045b6406780023022032c00112e9018e000892280c30004553405d80022b4202dc00114d9015e0008a4280ab000458e4053800228ba025c001153901260008b28808f000450c40458002251a01cc001137900d600089dc8067000453c4031800227aa017c001135d007e00089e6803b00044bf40158002301a009c1e707d20046017820b0939002e06780308003000404a800b08ae007c0058011009600040098015003a03640f388d700662124337818a8067006c196401f80160044009801d01b200cc0718017000248d400f9144806701740e38506802b337c0088017002a47d46e287ad0e3605dc0328924802b004c00880010622002c00a803310fe2c9c00e80d903ce01dc02e8b308067002c8fa87ad0026004400b80010c36166c116868322e6157c899855704560d340eb803302a6027c91181e700ba24ec3a48a22806747d43d59083001213040f085a11042071200ac00b0026000400a801f8d06157c2cd86d50b42179a00ac2fb23ea1eac84180130022002c00e80d903ce478402e8a768027004400b8001001600d406c81d91b66004c11683ab0ada08ac8fa87ad0f661eac3c584a5210600541c7801f0b260a9c17d85b30b0645ec27e81e118de0f1425e8a95015234d4004401f802e007c6418a99054e07e405f8216803f335c560401594b2005c3fe82a705f62c5a009c0170c3647d43d6801307a6115c8fa87b3094a005400f8cdf22d2296a00fc6d1003e335c5a5401f89fa1b4200ac119002a2d1c61386d119da2a1200ad15114b1004e22b91448023344c0058457002247d43d680170c36004c8a283d28027235c66f889480230004005801d05ae15b401f801e8003002c000858d002603640f38047003a371411a80328003002c22b801d000219c425380150ada00e40088dc4807347d412a86230521005600584a708ae) (ReplayFast.packedGroup 4 0x5400080730012003492781eb0166078c0ec9271001e169427c83290d6a1de4841801700aa40a4175867d003a12f40358083005500360388001001a07ac05981d90c5e469400a400d80e2003400980170012008402a92930021004e00085cd018a0052008c6e300c9003630f80728003019c0108025001a004415980ff0002007c1ba80bb00610006004800f007a493c66682ab0ff202cc14a800d23fa000400980e680030084055800100ba01e402380a904c9004e2b383f88023019c0128009001e00f40098ccd0022008c0f381ef06d9008e0338025001a005c004803d004223fc011802f00620dfc17d80388047019c01280090026442407088ff016600348fe803d004e016c019804711ea102c26182b700461aa2013c0130166003401380ab000210c46338078804f0034004800f0ace23fc01e801700420144115805f002a3e6c10e837f00ed004e00680170012003c341803d24ae03fc0138011002602c41ba8d130bd605d41b280b324e61c24364830303860d2c0204013801a005c004803d004200fc02d807d002623fc1bf82fb009100fe004925701fe003401080bb00d5004e004800f007a003492b80ff0026009e010807f019202ec040400d8012003c00d800d0ada009c01f81fe801b0024007803d00a2010c3848787071a)) (q (ReplayFast.packedGroup 3 0x4600080070012003c16b800b000a02ac2d5862b001a004402f80170042214a005c009001a001c927927103e200a401d925701fe02b2003c071002600d403980550c5e000400b800d0022017c059824b0e260a5c15c81f5004223fc3f882bb01ca0af43e790eb033e3dec2d785b107361a4c00384fb00de092c379827503ba145410c87cb06a6002a009c0130156002400680010b9a003c66683af05c6006c15582cb02c2069a009c0010b5601540008017001a18ac0098ce1008e017417d861f07d5004e02a8017001a0084017801f05f6042a008c009001a0b8c02886e3022a062c0f792bb01461c3c0438322801b) (q (ReplayFast.packedGroup 2 0x1c1854005800a267a001c00123a2000a002c0050611001e16f8000800b030c0004003800600640078309133d000e17380018006000465d8036800701540028001000601a4035802d08b9001604a80018012003c00680010b9a001c16b800b000a02ac2d580110c3e01646b78d6b00b6348c38182751a8d) (ReplayFast.packedGroup 1 0x20b9c001870d0009000e00380032209001e0008005053618ec16782d30352)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29606 : (runProg 6 (evenMask 217) (s29606,get4 s29606 0) p29606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h38 h48 h52 h63 h64 h76 h80 h84 h87 h90 h93 h94 h102 h104 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s29606 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4111,(R (R Z7762 u28 28) u104 104),(R u1 Z4 1)⟩,⟨Z942,(R (R Z5187 u84 84) u117 117),Z942,Z942⟩,⟨Z2036,(R (R (R Z5743 u38 38) u102 102) u117 117),Z2036,Z2036⟩,⟨(R u57 Z2947 57),(R Z6923 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4427 u38 38) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1207,Z5298,Z1207,Z1207⟩,⟨(R u48 Z2259 48),Z6028,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u126 Z3303 126),Z7227,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z447,(R Z4904 u84 84),Z447,Z447⟩,⟨(R u62 Z1516 62),(R (R (R Z5521 u38 38) u93 93) u102 102),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u121 Z2541 121),(R (R Z6344 u52 52) u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3525,(R (R Z7390 u52 52) u104 104),Z3525,Z3525⟩⟩,⟨⟨Z673,Z5021,Z673,Z673⟩,⟨Z1791,(R Z5621 u117 117),Z1791,Z1791⟩,⟨Z2735,(R (R Z6593 u31 31) u52 52),Z2735,Z2735⟩,⟨Z3783,(R Z7614 u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4182 u84 84),(R Z7795 u31 31),(R u65 Z25 65)⟩,⟨Z1041,(R Z5225 u93 93),Z1041,Z1041⟩,⟨(R u121 Z2123 121),(R Z5775 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3018,(R (R Z6996 u28 28) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z295 u102 102),Z4480,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u121 Z1276 121),Z5435,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2345,Z6100,Z2345,Z2345⟩,⟨Z3339,Z7269,Z3339,Z3339⟩⟩,⟨⟨(R u90 Z485 90),Z4934,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1650,(R Z5543 u93 93),Z1650,Z1650⟩,⟨Z2605,(R Z6412 u28 28),Z2605,Z2605⟩,⟨Z3595,(R (R (R Z7451 u28 28) u52 52) u80 80),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5062 u38 38) u84 84) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1820,(R (R Z5658 u38 38) u102 102),Z1820,Z1820⟩,⟨Z2825,(R Z6700 u108 108),Z2825,Z2825⟩,⟨Z3832,Z7660,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4319,(R Z7821 u52 52),(R u1 Z41 1)⟩,⟨Z1098,Z5244,Z1098,Z1098⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z5812 u117 117),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u121 Z3060 121),(R Z7064 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z334,(R (R Z4541 u38 38) u102 102),Z334,Z334⟩,⟨Z1373,(R (R (R Z5460 u38 38) u102 102) u117 117),Z1373,Z1373⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6204,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3413,(R (R Z7302 u80 80) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z586 76),(R Z4974 u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1698 65),(R Z5574 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2647,Z6484,Z2647,Z2647⟩,⟨Z3649,(R Z7478 u80 80),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z819 1),(R Z5117 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5683 u117 117),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2857,(R Z6816 u52 52),Z2857,Z2857⟩,⟨Z3875,(R Z7696 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4376 u93 93),(R Z7840 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1128 u94 94),Z5268,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2235,(R Z5869 u117 117),Z2235,Z2235⟩,⟨(R u62 Z3191 62),(R (R Z7163 u104 104) u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4610,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u76 Z1430 76),(R Z5495 u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u48 Z2459 48),Z6272,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3471,(R Z7356 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z621,Z4996,Z621,Z621⟩,⟨Z1754,(R (R Z5599 u38 38) u102 102),Z1754,Z1754⟩,⟨Z2694,(R Z6548 u28 28),Z2694,Z2694⟩,⟨Z3719,(R (R Z7557 u104 104) u108 108),Z3719,Z3719⟩⟩,⟨⟨Z887,(R Z5149 u84 84),Z887,Z887⟩,⟨(R u7 Z1986 7),(R (R Z5715 u38 38) u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2913,(R Z6864 u104 104),Z2913,Z2913⟩,⟨Z4056,(R (R (R Z7737 u28 28) u31 31) u108 108),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4116,(R Z7767 u28 28),(R u1 Z11 1)⟩,⟨(R (R Z966 u84 84) u87 87),Z5209,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2083,(R (R Z5750 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u121 Z2956 121),(R (R Z6937 u31 31) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4435,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1224,(R Z5308 u117 117),Z1224,Z1224⟩,⟨Z2308,(R Z6044 u80 80),Z2308,Z2308⟩,⟨Z3318,(R Z7243 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4913 u84 84),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5528 u93 93) u117 117),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R Z2556 u117 117),Z6357,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3545,(R Z7398 u80 80),Z3545,Z3545⟩⟩,⟨⟨Z696,(R Z5032 u117 117),Z696,Z696⟩,⟨Z1796,(R Z5628 u117 117),Z1796,Z1796⟩,⟨(R Z2744 u61 61),(R Z6636 u104 104),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3801,(R Z7630 u52 52),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4203,(R Z7801 u52 52),(R u65 Z29 65)⟩,⟨Z1049,(R Z5230 u93 93),Z1049,Z1049⟩,⟨Z2131,Z5781,Z2131,Z2131⟩,⟨(R u57 Z3022 57),(R (R Z7005 u31 31) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4500 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u90 Z1328 90),(R (R Z5443 u38 38) u102 102),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u62 (R u48 Z2351 48) 62),(R Z6136 u31 31),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3355,(R (R Z7283 u104 104) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R Z515 u12 12),Z4954,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5549 u93 93),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R Z2611 u122 122),(R Z6432 u104 104),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3615,(R (R (R Z7457 u31 31) u80 80) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z748 71),(R Z5067 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1827,Z5663,Z1827,Z1827⟩,⟨Z2829,(R Z6743 u104 104),Z2829,Z2829⟩,⟨Z3854,(R Z7673 u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4328 u38 38) u102 102),(R (R Z7825 u52 52) u104 104),(R u65 Z62 65)⟩,⟨Z1102,Z5249,Z1102,Z1102⟩,⟨Z2194,Z5826,Z2194,Z2194⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7090 u104 104),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4546 u38 38) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1384,Z5465,Z1384,Z1384⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6224,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3424,(R Z7333 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4979,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u65 Z1704 65),(R Z5579 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,(R Z6496 u28 28),Z2652,Z2652⟩,⟨Z3666,(R (R Z7483 u80 80) u108 108),Z3666,Z3666⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5123 u84 84) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1893 u38 38),Z5695,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z6840 u28 28),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨Z3879,(R Z7714 u108 108),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4392 u93 93),(R (R Z7845 u104 104) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5273 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2239 u108 108),Z5964,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u126 Z3195 126),(R Z7183 u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4640,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u76 Z1439 76),(R Z5504 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u48 Z2472 48),(R Z6288 u52 52),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3498,(R (R Z7366 u31 31) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z647,(R (R Z5003 u38 38) u102 102),Z647,Z647⟩,⟨(R Z1761 u102 102),(R (R (R Z5604 u38 38) u102 102) u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2700,(R Z6560 u28 28),Z2700,Z2700⟩,⟨Z3737,(R Z7576 u52 52),Z3737,Z3737⟩⟩,⟨⟨(R u90 Z907 90),(R Z5159 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u7 Z1993 7),(R (R (R Z5721 u38 38) u102 102) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2926,(R Z6875 u104 104),Z2926,Z2926⟩,⟨Z4071,(R Z7741 u28 28),Z4071,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4146 u38 38) u84 84) u102 102),(R (R Z7780 u31 31) u52 52),(R u1 Z16 1)⟩,⟨Z973,Z5213,Z973,Z973⟩,⟨(R u57 Z2095 57),(R Z5757 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2960 121),(R Z6957 u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z247,Z4447,Z247,Z247⟩,⟨(R (R Z1231 u84 84) u87 87),(R (R (R Z5420 u38 38) u93 93) u102 102),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R Z2321 u61 61),Z6057,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3322,(R Z7250 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z473,Z4924,Z473,Z473⟩,⟨Z1606,(R (R (R Z5533 u38 38) u93 93) u102 102),Z1606,Z1606⟩,⟨(R Z2582 u52 52),Z6372,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3572,(R (R Z7413 u28 28) u80 80),Z3572,Z3572⟩⟩,⟨⟨(R Z703 u94 94),Z5044,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1808,(R Z5643 u117 117),Z1808,Z1808⟩,⟨(R u62 Z2777 62),Z6652,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3809,(R Z7639 u108 108),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4212 u38 38) u102 102),(R Z7809 u104 104),(R u65 Z33 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z5235,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2151,Z5790,Z2151,Z2151⟩,⟨(R u57 Z3032 57),Z7021,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4514 u38 38) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5448,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6172,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3375,(R (R Z7288 u52 52) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z523 76),Z4964,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u1 Z1668 1),(R Z5556 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2632,Z6448,Z2632,Z2632⟩,⟨Z3619,(R (R Z7463 u80 80) u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u48 Z762 48),(R Z5100 u84 84),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1836,Z5669,Z1836,Z1836⟩,⟨(R u63 Z2834 63),(R Z6782 u80 80),(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z3861,(R Z7685 u52 52),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4347,(R Z7829 u108 108),(R u65 Z66 65)⟩,⟨Z1109,(R (R Z5258 u38 38) u102 102),Z1109,Z1109⟩,⟨Z2207,(R Z5833 u117 117),Z2207,Z2207⟩,⟨Z3104,(R (R Z7132 u28 28) u104 104),Z3104,Z3104⟩⟩,⟨⟨(R u7 Z342 7),Z4556,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1390,Z5471,Z1390,Z1390⟩,⟨(R Z2449 u112 112),Z6240,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3430,(R Z7339 u108 108),Z3430,Z3430⟩⟩,⟨⟨Z603,Z4983,Z603,Z603⟩,⟨Z1726,(R (R Z5587 u38 38) u102 102),Z1726,Z1726⟩,⟨Z2659,Z6512,Z2659,Z2659⟩,⟨Z3691,(R Z7499 u52 52),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z851 65),(R Z5136 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1908,(R Z5702 u117 117),Z1908,Z1908⟩,⟨Z2888,(R (R Z6846 u28 28) u52 52),Z2888,Z2888⟩,⟨Z3883,(R Z7726 u104 104),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4412 u93 93),(R (R Z7851 u52 52) u108 108),(R Z162 u12 12)⟩,⟨Z1187,Z5279,Z1187,Z1187⟩,⟨Z2244,Z5980,Z2244,Z2244⟩,⟨(R u126 Z3202 126),(R Z7191 u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4686,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5511 u93 93),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R (R u48 Z2479 48) u64 64),(R Z6304 u80 80),(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3505,(R Z7372 u104 104),Z3505,Z3505⟩⟩,⟨⟨Z652,(R (R (R Z5008 u38 38) u102 102) u117 117),Z652,Z652⟩,⟨Z1765,Z5609,Z1765,Z1765⟩,⟨Z2709,(R Z6568 u28 28),Z2709,Z2709⟩,⟨Z3759,(R (R Z7593 u28 28) u108 108),Z3759,Z3759⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5168 u84 84) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2016 71),(R (R Z5727 u38 38) u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2930 u104 104),(R Z6881 u52 52),(R Z2930 u104 104),(R Z2930 u104 104)⟩,⟨Z4084,(R (R Z7749 u28 28) u104 104),Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4159 u84 84),(R (R (R Z7789 u31 31) u52 52) u104 104),(R u65 Z20 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z5220,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z2115 121),Z5763,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6980 u52 52),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z271 u38 38),Z4464,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u57 Z1254 57),(R (R Z5427 u93 93) u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2334,Z6076,Z2334,Z2334⟩,⟨Z3327,(R Z7257 u31 31),Z3327,Z3327⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4929,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R Z1630 u31 31) u64 64),(R (R (R (R Z5538 u38 38) u93 93) u102 102) u117 117),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨Z2590,(R Z6396 u52 52),Z2590,Z2590⟩,⟨Z3589,(R Z7443 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z710 7),(R Z5058 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1816,(R (R Z5653 u38 38) u102 102),Z1816,Z1816⟩,⟨(R u62 Z2790 62),(R (R Z6676 u104 104) u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3827,(R Z7649 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4240 u117 117),(R (R Z7813 u52 52) u108 108),(R u1 Z37 1)⟩,⟨Z1079,Z5239,Z1079,Z1079⟩,⟨Z2171,Z5804,Z2171,Z2171⟩,⟨(R u121 Z3047 121),(R (R Z7032 u52 52) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4532 u38 38) u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5454 u38 38) u102 102),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u126 Z2393 126),Z6188,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3386,(R Z7295 u80 80),Z3386,Z3386⟩⟩,⟨⟨Z545,(R Z4969 u93 93),Z545,Z545⟩,⟨(R u65 Z1689 65),(R (R Z5562 u93 93) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2642,Z6464,Z2642,Z2642⟩,⟨Z3642,(R (R Z7470 u80 80) u108 108),Z3642,Z3642⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5111 u84 84) u93 93) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1860,(R Z5676 u117 117),Z1860,Z1860⟩,⟨(R u63 Z2840 63),(R (R Z6791 u52 52) u80 80),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3866,(R (R Z7692 u28 28) u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4360,(R (R Z7835 u52 52) u104 104),(R u65 Z70 65)⟩,⟨(R Z1123 u94 94),(R (R Z5263 u38 38) u102 102),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2230,Z5860,Z2230,Z2230⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7148 u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z363 71),Z4582,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5482,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R Z2453 u127 127),(R Z6256 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3446,(R Z7348 u104 104),Z3446,Z3446⟩⟩,⟨⟨Z612,(R (R Z4991 u38 38) u102 102),Z612,Z612⟩,⟨Z1741,Z5592,Z1741,Z1741⟩,⟨Z2663,(R Z6528 u52 52),Z2663,Z2663⟩,⟨Z3710,(R (R Z7522 u28 28) u31 31),Z3710,Z3710⟩⟩,⟨⟨Z864,(R (R (R (R Z5144 u38 38) u84 84) u102 102) u117 117),Z864,Z864⟩,⟨(R Z1923 u117 117),(R (R Z5711 u38 38) u102 102),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6856,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,⟨(R Z3958 u117 117),(R (R Z7733 u28 28) u31 31),(R Z3958 u117 117),(R Z3958 u117 117)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4423,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1200,Z5283,Z1200,Z1200⟩,⟨Z2250,(R Z6012 u104 104),Z2250,Z2250⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7199 u80 80),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4711 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1504 62),(R Z5516 u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u57 Z2512 57),(R Z6324 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3519,Z7382,Z3519,Z3519⟩⟩,⟨⟨Z658,Z5013,Z658,Z658⟩,⟨Z1787,Z5615,Z1787,Z1787⟩,⟨(R Z2717 u84 84),(R Z6580 u31 31),(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3775,(R Z7599 u31 31),Z3775,Z3775⟩⟩,⟨⟨Z926,(R Z5181 u84 84),Z926,Z926⟩,⟨(R u71 Z2022 71),(R (R Z5738 u38 38) u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2939 57),(R Z6912 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4102,(R Z7756 u28 28),Z4102,Z4102⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4112,(R (R Z7763 u28 28) u108 108),(R u1 Z5 1)⟩,⟨Z943,(R (R Z5188 u84 84) u117 117),Z943,Z943⟩,⟨(R u48 Z2047 48),(R (R Z5745 u38 38) u102 102),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6927 u104 104),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4428 u38 38) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1208,(R Z5303 u117 117),Z1208,Z1208⟩,⟨Z2295,Z6032,Z2295,Z2295⟩,⟨(R u126 Z3305 126),(R Z7236 u52 52),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z458,(R (R Z4907 u84 84) u93 93),Z458,Z458⟩,⟨(R u62 Z1520 62),(R Z5522 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u121 Z2542 121),(R Z6348 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3528,(R Z7391 u104 104),Z3528,Z3528⟩⟩,⟨⟨Z676,Z5027,Z676,Z676⟩,⟨Z1792,Z5622,Z1792,Z1792⟩,⟨(R Z2740 u61 61),(R (R Z6596 u31 31) u52 52),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3784,(R Z7621 u52 52),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4184 u84 84),(R (R Z7796 u31 31) u52 52),(R u65 Z26 65)⟩,⟨Z1044,(R Z5226 u93 93),Z1044,Z1044⟩,⟨(R u121 Z2125 121),Z5777,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6997 u28 28) u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z296 u102 102),Z4484,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u121 Z1277 121),Z5438,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2346,Z6108,Z2346,Z2346⟩,⟨Z3351,(R Z7273 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u90 Z486 90),Z4935,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5545 u93 93),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2607 u122 122),(R Z6416 u31 31),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3596,(R (R Z7454 u31 31) u80 80),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z742 71),(R Z5063 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,(R (R (R Z5659 u38 38) u102 102) u117 117),Z1822,Z1822⟩,⟨Z2826,(R Z6704 u52 52),Z2826,Z2826⟩,⟨Z3833,(R Z7668 u104 104),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4322,Z7822,(R u1 Z42 1)⟩,⟨Z1099,Z5245,Z1099,Z1099⟩,⟨(R Z2187 u122 122),Z5814,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z3069 u127 127),(R (R Z7073 u31 31) u80 80),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4542 u38 38) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1375,(R (R Z5461 u38 38) u102 102),Z1375,Z1375⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6208,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3415,(R (R Z7303 u80 80) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z4975 u93 93) u117 117),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u65 Z1700 65),(R Z5575 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2648,(R Z6488 u52 52),Z2648,Z2648⟩,⟨Z3651,(R (R Z7480 u80 80) u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z823 1),(R Z5118 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5684,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z6829 u28 28),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨Z3876,(R (R Z7701 u31 31) u108 108),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4379 u38 38) u93 93) u102 102),(R Z7842 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),Z5269,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2236 u108 108),Z5886,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u62 Z3192 62),(R (R Z7165 u52 52) u104 104),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4614,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5496,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u48 Z2461 48),(R Z6276 u104 104),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3472,(R (R Z7357 u28 28) u104 104),Z3472,Z3472⟩⟩,⟨⟨Z629,Z4999,Z629,Z629⟩,⟨Z1758,(R (R Z5600 u38 38) u102 102),Z1758,Z1758⟩,⟨Z2695,(R (R Z6552 u28 28) u104 104),Z2695,Z2695⟩,⟨Z3722,(R (R Z7559 u52 52) u104 104),Z3722,Z3722⟩⟩,⟨⟨(R u90 Z895 90),(R Z5151 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u7 Z1987 7),(R (R Z5717 u38 38) u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2917,(R Z6865 u108 108),Z2917,Z2917⟩,⟨Z4063,(R (R Z7738 u28 28) u31 31),Z4063,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4135 u84 84) u93 93),(R (R Z7768 u28 28) u52 52),(R u1 Z12 1)⟩,⟨(R Z967 u84 84),Z5210,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2086 57),Z5753,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2957 121),(R Z6939 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4439,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1228,Z5310,Z1228,Z1228⟩,⟨Z2310,Z6048,Z2310,Z2310⟩,⟨Z3319,(R Z7244 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4919 u84 84),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5529 u93 93),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2560,Z6360,Z2560,Z2560⟩,⟨Z3547,(R Z7400 u80 80),Z3547,Z3547⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5033,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1797,Z5629,Z1797,Z1797⟩,⟨(R Z2745 u61 61),(R Z6640 u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3803,(R Z7632 u52 52),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4206,Z7802,(R u65 Z30 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5231 u93 93) u117 117),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2136,(R Z5783 u117 117),Z2136,Z2136⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7007 u31 31) u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z317 7),Z4502,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5444,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u62 Z2354 62),Z6144,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3357,(R Z7284 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4955 u38 38) u102 102),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1659,(R Z5551 u93 93),Z1659,Z1659⟩,⟨(R Z2612 u122 122),(R Z6436 u108 108),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3616,(R (R Z7458 u31 31) u80 80),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z749 71),(R Z5068 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1829,Z5664,Z1829,Z1829⟩,⟨(R u63 Z2830 63),(R Z6744 u108 108),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3858,(R (R Z7678 u104 104) u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4332,(R Z7826 u104 104),(R u65 Z63 65)⟩,⟨Z1103,Z5252,Z1103,Z1103⟩,⟨Z2196,(R Z5828 u117 117),Z2196,Z2196⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7102 u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4547 u38 38) u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1385,Z5468,Z1385,Z1385⟩,⟨(R u63 Z2413 63),(R Z6228 u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3425,(R Z7334 u31 31),Z3425,Z3425⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u108 108),(R (R Z4980 u38 38) u102 102),(R (R (R u76 Z597 76) u80 80) u108 108),(R (R (R u76 Z597 76) u80 80) u108 108)⟩,⟨Z1706,(R (R Z5581 u93 93) u117 117),Z1706,Z1706⟩,⟨Z2655,(R Z6497 u31 31),Z2655,Z2655⟩,⟨Z3668,(R (R (R Z7484 u52 52) u80 80) u108 108),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z845 65),(R Z5124 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1894 u38 38),Z5696,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6841 u28 28),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z3880,Z7717,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4399 u93 93),(R Z7847 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),Z5274,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2240 u108 108),Z5968,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u126 Z3197 126),(R Z7184 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4679 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1452,Z5506,Z1452,Z1452⟩,⟨(R (R u48 Z2475 48) u64 64),Z6292,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3500,(R Z7367 u31 31),Z3500,Z3500⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z5004 u38 38) u102 102),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1762,(R (R Z5605 u38 38) u102 102),Z1762,Z1762⟩,⟨Z2703,(R (R Z6561 u28 28) u52 52),Z2703,Z2703⟩,⟨Z3739,(R Z7579 u31 31),Z3739,Z3739⟩⟩,⟨⟨(R u90 Z908 90),(R Z5163 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u7 Z1995 7),(R (R Z5722 u38 38) u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2927 u104 104),(R (R Z6876 u52 52) u104 104),(R Z2927 u104 104),(R Z2927 u104 104)⟩,⟨Z4072,(R (R Z7743 u28 28) u104 104),Z4072,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4147 u38 38) u84 84) u102 102),(R Z7784 u31 31),(R u1 Z17 1)⟩,⟨Z976,Z5214,Z976,Z976⟩,⟨(R u57 Z2099 57),Z5758,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2961 121),(R Z6972 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z268,(R Z4455 u117 117),Z268,Z268⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z5421 u93 93),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2323,Z6060,Z2323,Z2323⟩,⟨Z3323,(R (R Z7252 u28 28) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u90 Z476 90),Z4925,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1620,(R (R (R Z5534 u38 38) u93 93) u102 102),Z1620,Z1620⟩,⟨(R Z2584 u52 52),Z6376,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3574,(R (R Z7421 u52 52) u80 80),Z3574,Z3574⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5045,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1813,(R Z5647 u117 117),Z1813,Z1813⟩,⟨(R u62 Z2781 62),(R Z6656 u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3823,(R Z7641 u52 52),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4219,(R (R Z7810 u52 52) u104 104),(R u65 Z34 65)⟩,⟨Z1076,(R (R Z5236 u38 38) u102 102),Z1076,Z1076⟩,⟨Z2157,(R Z5792 u117 117),Z2157,Z2157⟩,⟨(R u57 Z3033 57),(R Z7028 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4523 u38 38) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5450 u117 117),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u62 Z2367 62),(R Z6176 u80 80),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3382,(R Z7289 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z526 76),(R Z4966 u93 93),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u1 Z1672 1),(R Z5557 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2634 u52 52),Z6452,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3620,(R (R Z7464 u80 80) u108 108),Z3620,Z3620⟩⟩,⟨⟨Z772,(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),Z772,Z772⟩,⟨Z1847,Z5670,Z1847,Z1847⟩,⟨(R u63 Z2836 63),(R Z6786 u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3862,(R (R Z7688 u28 28) u31 31),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4355 u117 117),(R Z7832 u52 52),(R u65 Z67 65)⟩,⟨Z1112,(R (R Z5259 u38 38) u102 102),Z1112,Z1112⟩,⟨Z2210,Z5835,Z2210,Z2210⟩,⟨Z3115,(R (R Z7143 u31 31) u52 52),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z343 7),Z4560,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1391,(R Z5477 u117 117),Z1391,Z1391⟩,⟨(R (R Z2450 u112 112) u127 127),Z6244,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3441,Z7340,Z3441,Z3441⟩⟩,⟨⟨Z605,Z4985,Z605,Z605⟩,⟨Z1732,Z5588,Z1732,Z1732⟩,⟨Z2660,(R Z6516 u104 104),Z2660,Z2660⟩,⟨Z3706,(R Z7510 u52 52),Z3706,Z3706⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5703 u117 117),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z2894,(R (R Z6851 u31 31) u104 104),Z2894,Z2894⟩,⟨Z3884,(R (R Z7728 u52 52) u108 108),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4415 u93 93),(R Z7852 u52 52),(R Z163 u12 12)⟩,⟨Z1193,Z5280,Z1193,Z1193⟩,⟨Z2245,Z5984,Z2245,Z2245⟩,⟨(R u126 Z3207 126),(R Z7194 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4696 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5512 u93 93),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R (R u48 Z2480 48) u64 64),(R Z6308 u80 80),(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨Z3509,Z7376,Z3509,Z3509⟩⟩,⟨⟨Z653,(R (R Z5009 u38 38) u102 102),Z653,Z653⟩,⟨Z1770,Z5611,Z1770,Z1770⟩,⟨(R Z2714 u84 84),(R Z6572 u31 31),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3760,(R (R Z7595 u28 28) u52 52),Z3760,Z3760⟩⟩,⟨⟨Z917,(R Z5169 u84 84),Z917,Z917⟩,⟨(R u71 Z2018 71),(R (R (R Z5728 u38 38) u102 102) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2935 57),(R Z6883 u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z4086,(R (R Z7750 u28 28) u108 108),Z4086,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4172 u84 84),(R (R Z7791 u31 31) u108 108),(R u65 Z21 65)⟩,⟨Z1023,(R Z5222 u93 93),Z1023,Z1023⟩,⟨(R u121 Z2117 121),(R Z5764 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6990 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z287,(R (R Z4472 u38 38) u102 102),Z287,Z287⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5428 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2336,Z6080,Z2336,Z2336⟩,⟨Z3333,(R (R Z7263 u31 31) u52 52),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z481 76),Z4931,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R (R Z5539 u38 38) u93 93) u102 102),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2596,Z6400,Z2596,Z2596⟩,⟨Z3591,(R (R (R Z7444 u28 28) u31 31) u80 80),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5059 u84 84) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1817,(R (R Z5654 u38 38) u102 102),Z1817,Z1817⟩,⟨(R u126 Z2809 126),(R Z6680 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3828,(R (R Z7650 u28 28) u52 52),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4244,(R Z7814 u108 108),(R u1 Z38 1)⟩,⟨Z1080,Z5241,Z1080,Z1080⟩,⟨Z2180,(R Z5807 u117 117),Z2180,Z2180⟩,⟨(R u121 Z3048 121),(R Z7033 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4535 u38 38) u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5456 u38 38) u102 102),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6192,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3388,(R Z7296 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z574 76),(R Z4970 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1692 65),(R Z5563 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2643,Z6468,Z2643,Z2643⟩,⟨Z3644,(R Z7471 u80 80),Z3644,Z3644⟩⟩,⟨⟨Z811,(R (R Z5112 u84 84) u93 93),Z811,Z811⟩,⟨(R (R Z1865 u104 104) u108 108),Z5677,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u63 Z2842 63),(R Z6804 u52 52),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3868,(R (R Z7693 u28 28) u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4362,(R Z7836 u104 104),(R u65 Z71 65)⟩,⟨(R Z1124 u94 94),(R (R (R Z5264 u38 38) u102 102) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2232,(R Z5863 u117 117),Z2232,Z2232⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7153 u104 104),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z366 71),Z4584,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1424 90),Z5483,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u48 Z2455 48),(R Z6260 u31 31),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3451,(R Z7349 u108 108),Z3451,Z3451⟩⟩,⟨⟨Z615,Z4992,Z615,Z615⟩,⟨Z1746,Z5595,Z1746,Z1746⟩,⟨Z2664,Z6532,Z2664,Z2664⟩,⟨Z3712,(R (R Z7529 u28 28) u52 52),Z3712,Z3712⟩⟩,⟨⟨Z868,(R (R (R Z5145 u38 38) u84 84) u102 102),Z868,Z868⟩,⟨Z1977,(R (R Z5712 u38 38) u102 102),Z1977,Z1977⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z6858 u104 104),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,⟨(R Z4050 u84 84),(R (R Z7734 u28 28) u31 31),(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4424,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1203,Z5286,Z1203,Z1203⟩,⟨(R u48 Z2253 48),(R Z6016 u108 108),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z7200 u52 52) u80 80),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4712 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1509 62),(R (R Z5517 u93 93) u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2515 57),(R Z6328 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3521,(R Z7383 u104 104),Z3521,Z3521⟩⟩,⟨⟨Z663,Z5015,Z663,Z663⟩,⟨Z1788,Z5617,Z1788,Z1788⟩,⟨(R Z2718 u84 84),(R (R Z6584 u31 31) u104 104),(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z3776,(R (R Z7601 u31 31) u108 108),Z3776,Z3776⟩⟩,⟨⟨Z938,(R (R Z5183 u84 84) u117 117),Z938,Z938⟩,⟨(R u71 Z2023 71),(R (R (R Z5739 u38 38) u102 102) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),(R Z6913 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4107 u117 117),(R (R Z7757 u28 28) u52 52),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4114,(R (R (R Z7764 u28 28) u52 52) u108 108),(R u1 Z6 1)⟩,⟨Z958,(R Z5190 u84 84),Z958,Z958⟩,⟨(R u48 Z2048 48),(R (R (R Z5747 u38 38) u102 102) u117 117),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u121 Z2954 121),(R Z6928 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4432,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1222,Z5304,Z1222,Z1222⟩,⟨Z2299,Z6036,Z2299,Z2299⟩,⟨(R (R Z3315 u112 112) u127 127),Z7237,(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R (R Z4910 u38 38) u84 84) u102 102),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1585,(R Z5524 u93 93),Z1585,Z1585⟩,⟨(R u121 Z2547 121),Z6352,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3531,(R Z7392 u108 108),Z3531,Z3531⟩⟩,⟨⟨Z683,Z5030,Z683,Z683⟩,⟨Z1793,Z5626,Z1793,Z1793⟩,⟨(R Z2741 u61 61),(R Z6600 u31 31),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3787,(R (R Z7623 u104 104) u108 108),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4195,(R Z7798 u104 104),(R u65 Z27 65)⟩,⟨Z1046,(R Z5227 u93 93),Z1046,Z1046⟩,⟨(R u121 Z2126 121),(R Z5779 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3020 57),(R (R Z6999 u28 28) u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4490,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u90 Z1316 90),(R Z5439 u117 117),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2347,(R Z6112 u80 80),Z2347,Z2347⟩,⟨Z3352,(R Z7274 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z493,(R Z4952 u93 93),Z493,Z493⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5546 u93 93),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R Z2608 u122 122),Z6424,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3613,(R (R Z7455 u31 31) u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z745 71),(R Z5064 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1823,(R (R Z5660 u38 38) u102 102),Z1823,Z1823⟩,⟨(R u63 Z2827 63),Z6708,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3835,(R Z7669 u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4326 u38 38) u102 102),(R (R Z7823 u104 104) u108 108),(R u1 Z44 1)⟩,⟨Z1100,(R (R Z5247 u38 38) u102 102),Z1100,Z1100⟩,⟨(R (R Z2188 u108 108) u122 122),Z5823,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3071,(R Z7075 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4543 u38 38) u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1376,(R (R Z5462 u38 38) u102 102),Z1376,Z1376⟩,⟨(R u48 Z2408 48),Z6212,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3417,(R Z7304 u80 80),Z3417,Z3417⟩⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),(R Z4976 u93 93),(R (R (R u76 Z594 76) u80 80) u108 108),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,⟨(R u65 Z1701 65),(R (R Z5577 u93 93) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2649,Z6492,Z2649,Z2649⟩,⟨Z3663,(R (R (R Z7481 u52 52) u80 80) u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z828 1),(R Z5119 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1871,Z5685,Z1871,Z1871⟩,⟨(R (R Z2874 u87 87) u117 117),(R Z6837 u52 52),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨Z3877,(R Z7704 u31 31),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4380 u38 38) u93 93) u102 102),(R (R Z7843 u104 104) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),Z5271,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2237 u108 108),(R Z5918 u31 31),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u62 Z3193 62),(R (R Z7168 u52 52) u108 108),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4616,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1433 90),Z5497,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u48 Z2463 48),(R Z6280 u108 108),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3488,(R (R Z7360 u28 28) u52 52),Z3488,Z3488⟩⟩,⟨⟨Z632,Z5000,Z632,Z632⟩,⟨(R Z1759 u102 102),(R (R Z5602 u38 38) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2697,(R (R Z6553 u28 28) u108 108),Z2697,Z2697⟩,⟨Z3733,(R Z7564 u52 52),Z3733,Z3733⟩⟩,⟨⟨Z897,(R (R Z5153 u84 84) u117 117),Z897,Z897⟩,⟨(R u7 Z1990 7),(R (R Z5719 u38 38) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2922,(R Z6867 u52 52),Z2922,Z2922⟩,⟨Z4064,(R (R (R Z7739 u28 28) u31 31) u52 52),Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4140 u84 84),(R (R Z7771 u31 31) u104 104),(R u1 Z14 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5211 u38 38) u102 102),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u57 Z2089 57),Z5755,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2958 121),(R (R Z6941 u80 80) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4440,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5418 u93 93),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R Z2318 u61 61),Z6052,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3320,Z7245,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z470 76),Z4922,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5530 u93 93),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2566,(R Z6364 u28 28),Z2566,Z2566⟩,⟨Z3548,(R (R Z7409 u52 52) u80 80),Z3548,Z3548⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5034,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1799,Z5630,Z1799,Z1799⟩,⟨Z2772,Z6644,Z2772,Z2772⟩,⟨Z3805,(R Z7634 u31 31),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4208,(R Z7804 u108 108),(R u65 Z31 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5232 u93 93),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2141,(R Z5784 u117 117),Z2141,Z2141⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7017 u104 104),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4506,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5445,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u62 Z2358 62),Z6148,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3372,(R Z7286 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z519,Z4956,Z519,Z519⟩,⟨(R u1 Z1663 1),(R Z5553 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z6440,Z2613,Z2613⟩,⟨Z3617,(R (R Z7460 u31 31) u80 80),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5069 u84 84) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1831,Z5666,Z1831,Z1831⟩,⟨Z2831,(R Z6779 u80 80),Z2831,Z2831⟩,⟨Z3859,(R (R Z7680 u52 52) u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4335,(R Z7827 u108 108),(R u65 Z64 65)⟩,⟨Z1105,Z5253,Z1105,Z1105⟩,⟨Z2198,Z5829,Z2198,Z2198⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7111,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4548 u38 38) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1386,(R Z5469 u117 117),Z1386,Z1386⟩,⟨(R u63 Z2417 63),Z6232,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3427,Z7336,Z3427,Z3427⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),Z4981,(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,⟨Z1712,(R (R Z5582 u93 93) u117 117),Z1712,Z1712⟩,⟨Z2656,(R Z6500 u31 31),Z2656,Z2656⟩,⟨Z3689,(R (R Z7488 u52 52) u80 80),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z847 65),(R Z5125 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1895 u38 38),(R Z5698 u117 117),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2878,(R (R Z6843 u28 28) u104 104),Z2878,Z2878⟩,⟨Z3881,(R (R Z7723 u104 104) u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4407 u93 93) u117 117),(R (R Z7848 u52 52) u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),Z5275,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2241,(R Z5972 u80 80),Z2241,Z2241⟩,⟨(R u126 Z3198 126),(R Z7186 u52 52),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4680 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1464,(R Z5509 u93 93),Z1464,Z1464⟩,⟨(R (R u48 Z2477 48) u64 64),(R Z6296 u80 80),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3501,(R (R Z7368 u31 31) u52 52),Z3501,Z3501⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z5006 u38 38) u102 102),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1763 u102 102),(R (R Z5606 u38 38) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2704,(R (R Z6564 u28 28) u52 52),Z2704,Z2704⟩,⟨Z3741,(R Z7586 u52 52),Z3741,Z3741⟩⟩,⟨⟨Z909,(R Z5166 u84 84),Z909,Z909⟩,⟨(R u7 Z1996 7),(R (R Z5723 u38 38) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2928 u104 104),(R Z6878 u108 108),(R Z2928 u104 104),(R Z2928 u104 104)⟩,⟨Z4076,(R (R Z7744 u28 28) u108 108),Z4076,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4151 u84 84),(R (R (R Z7787 u31 31) u104 104) u108 108),(R u1 Z18 1)⟩,⟨Z982,(R Z5218 u117 117),Z982,Z982⟩,⟨Z2105,Z5759,Z2105,Z2105⟩,⟨(R u121 Z2962 121),(R Z6973 u31 31),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z269 u38 38),Z4460,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1235,(R Z5422 u93 93),Z1235,Z1235⟩,⟨Z2325,(R Z6064 u28 28),Z2325,Z2325⟩,⟨Z3324,(R (R Z7253 u28 28) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R Z4926 u38 38) u102 102),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z5536 u38 38) u93 93) u102 102),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R Z2586 u52 52),Z6380,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3575,(R Z7437 u80 80),Z3575,Z3575⟩⟩,⟨⟨Z705,(R Z5047 u117 117),Z705,Z705⟩,⟨Z1814,(R Z5648 u117 117),Z1814,Z1814⟩,⟨(R u62 Z2783 62),Z6664,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3825,(R (R Z7643 u28 28) u31 31),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z35,Z4223,(R Z7811 u104 104),Z35⟩,⟨Z1077,Z5237,Z1077,Z1077⟩,⟨Z2159,Z5794,Z2159,Z2159⟩,⟨(R u57 Z3034 57),(R (R Z7029 u52 52) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4524 u38 38) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1341,Z5451,Z1341,Z1341⟩,⟨(R u126 Z2380 126),Z6180,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3384,Z7291,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z529 76),(R Z4967 u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u1 Z1677 1),(R Z5560 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2635 u52 52),(R Z6456 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3632,(R Z7465 u80 80),Z3632,Z3632⟩⟩,⟨⟨(R u48 Z773 48),(R (R Z5107 u84 84) u93 93),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1848,Z5672,Z1848,Z1848⟩,⟨Z2837,(R (R Z6788 u80 80) u104 104),Z2837,Z2837⟩,⟨Z3863,(R Z7689 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4356 u117 117),(R (R Z7833 u104 104) u108 108),(R u65 Z68 65)⟩,⟨Z1114,(R (R Z5260 u38 38) u102 102),Z1114,Z1114⟩,⟨Z2212,(R Z5853 u117 117),Z2212,Z2212⟩,⟨(R (R Z3118 u108 108) u122 122),Z7145,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4576 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1393,Z5478,Z1393,Z1393⟩,⟨(R (R Z2451 u112 112) u127 127),Z6248,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3443,(R Z7341 u52 52),Z3443,Z3443⟩⟩,⟨⟨Z606,Z4986,Z606,Z606⟩,⟨(R Z1735 u38 38),Z5589,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2661,(R Z6520 u108 108),Z2661,Z2661⟩,⟨Z3707,(R Z7512 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5140 u38 38) u84 84) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1921 u102 102) u117 117),Z5705,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R (R Z2899 u52 52) u64 64),(R (R Z6852 u31 31) u108 108),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,⟨Z3885,(R Z7729 u108 108),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z164,(R Z4416 u93 93),Z164,Z164⟩,⟨Z1195,(R Z5281 u117 117),Z1195,Z1195⟩,⟨(R u48 Z2247 48),(R Z5992 u28 28),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z7197 u80 80) u104 104),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4700,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1472 u61 61),(R Z5513 u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2507,(R (R Z6312 u28 28) u80 80),Z2507,Z2507⟩,⟨Z3512,Z7377,Z3512,Z3512⟩⟩,⟨⟨Z654,(R (R Z5010 u38 38) u102 102),Z654,Z654⟩,⟨Z1773,Z5612,Z1773,Z1773⟩,⟨(R Z2715 u84 84),(R Z6576 u31 31),(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3762,(R Z7596 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z919,(R Z5170 u84 84),Z919,Z919⟩,⟨(R u71 Z2019 71),(R (R Z5729 u38 38) u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2936 57),(R Z6892 u31 31),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z4092,(R (R Z7752 u28 28) u52 52),Z4092,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4176 u84 84) u117 117),(R (R (R Z7792 u31 31) u52 52) u108 108),(R u65 Z22 65)⟩,⟨Z1032,(R Z5223 u93 93),Z1032,Z1032⟩,⟨(R u121 Z2119 121),Z5765,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6992 u28 28) u31 31),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z290,Z4476,Z290,Z290⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5429 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2342,(R Z6084 u104 104),Z2342,Z2342⟩,⟨Z3335,(R Z7267 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4932,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1637,(R (R (R Z5540 u38 38) u93 93) u102 102),Z1637,Z1637⟩,⟨Z2598,Z6404,Z2598,Z2598⟩,⟨Z3593,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z716 7),(R Z5060 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1818,(R (R Z5655 u38 38) u102 102),Z1818,Z1818⟩,⟨(R u126 Z2813 126),(R (R Z6684 u52 52) u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3829,(R Z7654 u31 31),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4248,(R Z7818 u104 104),(R u1 Z39 1)⟩,⟨Z1082,Z5242,Z1082,Z1082⟩,⟨(R (R Z2183 u108 108) u122 122),Z5809,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u121 Z3058 121),(R Z7036 u52 52),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4539 u38 38) u102 102) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1365 u28 28),(R (R Z5458 u38 38) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2401,(R Z6196 u28 28),Z2401,Z2401⟩,⟨Z3390,(R (R Z7298 u31 31) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z575 76),(R Z4971 u93 93),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u65 Z1694 65),(R Z5564 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2645,Z6472,Z2645,Z2645⟩,⟨Z3645,(R (R Z7472 u52 52) u80 80),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5113 u84 84) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5678,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u63 Z2843 63),(R Z6809 u31 31),(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3873,(R Z7694 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z87,(R Z4371 u93 93),(R (R Z7838 u52 52) u108 108),Z87⟩,⟨(R Z1126 u94 94),(R (R Z5265 u38 38) u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2233,(R Z5864 u117 117),Z2233,Z2233⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7154 u108 108),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4604,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u76 Z1426 76),(R Z5484 u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u48 Z2456 48),Z6264,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3456,(R Z7351 u52 52),Z3456,Z3456⟩⟩,⟨⟨Z618,Z4993,Z618,Z618⟩,⟨Z1752,Z5596,Z1752,Z1752⟩,⟨Z2665,(R (R Z6536 u28 28) u31 31),Z2665,Z2665⟩,⟨Z3713,(R (R Z7535 u31 31) u108 108),Z3713,Z3713⟩⟩,⟨⟨Z877,(R (R (R Z5146 u38 38) u84 84) u102 102),Z877,Z877⟩,⟨(R u7 Z1981 7),(R (R (R Z5713 u38 38) u102 102) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2909,(R Z6859 u108 108),Z2909,Z2909⟩,⟨(R Z4051 u84 84),(R (R Z7735 u28 28) u31 31),(R Z4051 u84 84),(R Z4051 u84 84)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4425 u38 38) u102 102),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1205,(R Z5288 u117 117),Z1205,Z1205⟩,⟨(R u48 Z2254 48),Z6020,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7201 u80 80),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z436,(R Z4716 u117 117),Z436,Z436⟩,⟨(R u62 Z1510 62),(R Z5518 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u57 Z2518 57),(R (R Z6332 u80 80) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3522,(R (R Z7388 u104 104) u108 108),Z3522,Z3522⟩⟩,⟨⟨Z664,Z5016,Z664,Z664⟩,⟨Z1789,Z5619,Z1789,Z1789⟩,⟨Z2723,(R (R Z6588 u31 31) u108 108),Z2723,Z2723⟩,⟨Z3778,(R Z7604 u31 31),Z3778,Z3778⟩⟩,⟨⟨Z940,(R Z5184 u84 84),Z940,Z940⟩,⟨(R Z2024 u104 104),(R (R Z5740 u38 38) u102 102),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z2945 57),(R Z6915 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4108 u117 117),(R (R (R Z7759 u28 28) u104 104) u108 108),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4115,(R (R Z7765 u28 28) u108 108),(R u1 Z7 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5208 u93 93),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z2053 u38 38),(R (R (R Z5748 u38 38) u102 102) u117 117),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z2955 121),Z6931,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4434,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1223,Z5305,Z1223,Z1223⟩,⟨Z2302,Z6040,Z2302,Z2302⟩,⟨Z3317,(R Z7238 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z462 u12 12),(R Z4911 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5526 u93 93),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u121 Z2548 121),Z6356,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3534,(R (R Z7393 u52 52) u108 108),Z3534,Z3534⟩⟩,⟨⟨Z687,Z5031,Z687,Z687⟩,⟨Z1794,Z5627,Z1794,Z1794⟩,⟨(R Z2743 u61 61),Z6632,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3789,(R (R Z7625 u52 52) u104 104),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4199 u93 93),(R Z7799 u108 108),(R u65 Z28 65)⟩,⟨Z1047,(R Z5229 u93 93),Z1047,Z1047⟩,⟨(R u121 Z2128 121),Z5780,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3021 57),(R Z7003 u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4498 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u90 Z1322 90),Z5441,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2348,Z6120,Z2348,Z2348⟩,⟨Z3353,(R Z7281 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R Z514 u12 12),Z4953,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5548 u93 93),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R Z2610 u122 122),Z6428,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3614,(R (R (R Z7456 u31 31) u80 80) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z746 71),(R Z5065 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1825,(R (R Z5661 u38 38) u102 102),Z1825,Z1825⟩,⟨Z2828,Z6741,Z2828,Z2828⟩,⟨Z3837,Z7672,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4327 u38 38) u102 102),(R Z7824 u104 104),(R u1 Z45 1)⟩,⟨Z1101,Z5248,Z1101,Z1101⟩,⟨Z2189,(R Z5824 u117 117),Z2189,Z2189⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z7077 u80 80) u104 104),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4544 u38 38) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1378,Z5464,Z1378,Z1378⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z6216 u104 104),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3422,(R Z7306 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u108 108),(R Z4977 u93 93),(R (R (R u76 Z595 76) u80 80) u108 108),(R (R (R u76 Z595 76) u80 80) u108 108)⟩,⟨(R u65 Z1703 65),(R Z5578 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,(R Z6493 u28 28),Z2651,Z2651⟩,⟨Z3665,(R (R Z7482 u80 80) u104 104),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z840 65),(R Z5121 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1885,(R Z5694 u117 117),Z1885,Z1885⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R Z6839 u28 28) u31 31),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨Z3878,(R Z7713 u104 104),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4384 u93 93),(R (R (R Z7844 u52 52) u104 104) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1139 7),Z5272,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2238 u108 108),Z5956,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7172 u52 52),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4636 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5501,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u48 Z2467 48),Z6284,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3489,(R Z7364 u31 31),Z3489,Z3489⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5002 u38 38) u102 102),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1760 u102 102),(R (R Z5603 u38 38) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2698,(R (R Z6556 u28 28) u108 108),Z2698,Z2698⟩,⟨Z3735,(R Z7566 u52 52),Z3735,Z3735⟩⟩,⟨⟨(R u90 Z899 90),(R Z5155 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u7 Z1992 7),(R (R Z5720 u38 38) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2925 u104 104),(R (R Z6874 u104 104) u108 108),(R Z2925 u104 104),(R Z2925 u104 104)⟩,⟨(R Z4067 u93 93),(R (R Z7740 u28 28) u31 31),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4142 u84 84),(R (R Z7777 u31 31) u104 104),(R u1 Z15 1)⟩,⟨Z971,Z5212,Z971,Z971⟩,⟨(R u57 Z2091 57),Z5756,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2959 121),(R Z6943 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4445,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1230 u84 84) u87 87),(R Z5419 u93 93),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R Z2319 u61 61),Z6056,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3321,Z7247,Z3321,Z3321⟩⟩,⟨⟨(R u90 Z472 90),(R Z4923 u93 93),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z5532 u38 38) u93 93) u102 102),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R Z2581 u52 52),(R Z6368 u31 31),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3550,(R Z7412 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5043 u117 117),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1805,Z5641,Z1805,Z1805⟩,⟨(R u62 Z2774 62),(R Z6648 u52 52),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3806,Z7636,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4211 u38 38) u102 102),(R (R Z7808 u104 104) u108 108),(R u65 Z32 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5233 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2147,Z5786,Z2147,Z2147⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7018 u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z319 71),Z4508,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5446,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6160,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3373,(R Z7287 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z522 76),Z4958,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u1 Z1666 1),(R (R Z5555 u93 93) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2630,(R Z6444 u52 52),Z2630,Z2630⟩,⟨Z3618,(R Z7461 u80 80),Z3618,Z3618⟩⟩,⟨⟨(R Z754 u80 80),(R Z5071 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1833,(R Z5668 u117 117),Z1833,Z1833⟩,⟨(R u63 Z2833 63),(R Z6780 u80 80),(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3860,(R Z7684 u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4339,(R (R Z7828 u52 52) u108 108),(R u65 Z65 65)⟩,⟨Z1108,Z5256,Z1108,Z1108⟩,⟨Z2202,(R Z5832 u117 117),Z2202,Z2202⟩,⟨Z3102,Z7121,Z3102,Z3102⟩⟩,⟨⟨(R u7 Z341 7),Z4554,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1389,Z5470,Z1389,Z1389⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z6236 u80 80),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3428,(R Z7338 u104 104),Z3428,Z3428⟩⟩,⟨⟨Z599,Z4982,Z599,Z599⟩,⟨Z1720,(R Z5584 u93 93),Z1720,Z1720⟩,⟨Z2658,Z6508,Z2658,Z2658⟩,⟨Z3690,(R Z7492 u31 31),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5127 u38 38) u84 84) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,Z5699,Z1897,Z1897⟩,⟨Z2881,(R (R Z6844 u28 28) u108 108),Z2881,Z2881⟩,⟨Z3882,(R (R Z7725 u52 52) u104 104),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4408 u93 93) u117 117),(R (R Z7849 u52 52) u108 108),Z141⟩,⟨Z1182,Z5277,Z1182,Z1182⟩,⟨(R u48 Z2243 48),Z5976,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u126 Z3201 126),Z7187,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4684,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R (R Z5510 u38 38) u93 93) u102 102),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R (R u48 Z2478 48) u64 64),(R Z6300 u80 80),(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3503,Z7370,Z3503,Z3503⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z5007 u38 38) u102 102),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1764 u102 102),Z5608,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2706,(R Z6565 u28 28),Z2706,Z2706⟩,⟨Z3756,(R (R Z7592 u28 28) u104 104),Z3756,Z3756⟩⟩,⟨⟨(R u90 Z910 90),(R Z5167 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1997 7),(R (R Z5726 u38 38) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2929 u104 104),(R (R Z6879 u52 52) u108 108),(R Z2929 u104 104),(R Z2929 u104 104)⟩,⟨(R (R Z4080 u38 38) u102 102),(R (R Z7746 u28 28) u52 52),(R (R Z4080 u38 38) u102 102),(R (R Z4080 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4154 u84 84),(R (R Z7788 u31 31) u104 104),(R u65 Z19 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z5219,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 Z2112 121),Z5762,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2963 121),Z6975,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z270 u38 38),Z4463,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u57 Z1248 57),(R Z5423 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2332,(R Z6068 u31 31),Z2332,Z2332⟩,⟨Z3326,(R (R Z7255 u28 28) u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z479 76),Z4927,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z5537 u38 38) u93 93) u102 102),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨Z2589,Z6392,Z2589,Z2589⟩,⟨Z3579,(R (R Z7442 u52 52) u80 80),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z707 7),(R Z5051 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1815,Z5650,Z1815,Z1815⟩,⟨(R u62 Z2787 62),Z6672,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3826,(R (R Z7647 u28 28) u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4224,(R Z7812 u108 108),(R u1 Z36 1)⟩,⟨Z1078,Z5238,Z1078,Z1078⟩,⟨Z2162,(R Z5803 u117 117),Z2162,Z2162⟩,⟨(R u121 Z3046 121),(R Z7031 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4531 u38 38) u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1355,Z5452,Z1355,Z1355⟩,⟨(R u126 Z2384 126),Z6184,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3385,(R Z7292 u52 52),Z3385,Z3385⟩⟩,⟨⟨Z535,(R (R (R Z4968 u38 38) u93 93) u102 102),Z535,Z535⟩,⟨(R u1 Z1678 1),(R Z5561 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2637 u52 52),(R Z6460 u31 31),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3633,(R (R Z7469 u80 80) u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u48 Z774 48),(R (R Z5109 u84 84) u93 93),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1854,Z5674,Z1854,Z1854⟩,⟨(R u63 Z2839 63),(R (R Z6789 u80 80) u108 108),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3864,(R Z7690 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4359,(R Z7834 u104 104),(R u65 Z69 65)⟩,⟨Z1115,(R (R Z5262 u38 38) u102 102),Z1115,Z1115⟩,⟨Z2213,Z5854,Z2213,Z2213⟩,⟨(R Z3119 u122 122),(R Z7147 u104 104),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z361 71),Z4580,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 Z1421 90),Z5479,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6252,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3445,Z7346,Z3445,Z3445⟩⟩,⟨⟨Z609,Z4989,Z609,Z609⟩,⟨Z1740,Z5590,Z1740,Z1740⟩,⟨Z2662,Z6524,Z2662,Z2662⟩,⟨Z3708,(R Z7520 u52 52),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5142 u38 38) u84 84) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R Z5709 u38 38) u102 102),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R (R Z2900 u52 52) u64 64),(R (R Z6854 u31 31) u52 52),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,⟨Z3886,(R Z7732 u52 52),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4421,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1197,Z5282,Z1197,Z1197⟩,⟨(R u48 Z2248 48),Z6008,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7198 u80 80) u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4702,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5515 u93 93),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u57 Z2509 57),(R (R Z6316 u31 31) u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3515,(R Z7378 u104 104),Z3515,Z3515⟩⟩,⟨⟨Z657,Z5012,Z657,Z657⟩,⟨Z1779,Z5614,Z1779,Z1779⟩,⟨(R Z2716 u84 84),(R Z6577 u31 31),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3763,(R Z7598 u31 31),Z3763,Z3763⟩⟩,⟨⟨Z922,(R (R Z5179 u84 84) u117 117),Z922,Z922⟩,⟨(R u71 Z2021 71),(R (R Z5730 u38 38) u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2937 57),(R Z6902 u80 80),(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨Z4099,(R (R Z7754 u28 28) u104 104),Z4099,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4180 u84 84),(R (R Z7794 u31 31) u52 52),(R u65 Z23 65)⟩,⟨Z1038,(R (R (R Z5224 u38 38) u93 93) u102 102),Z1038,Z1038⟩,⟨(R u121 Z2121 121),Z5766,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6995 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z294,Z4478,Z294,Z294⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5432 u38 38) u102 102),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2344,Z6092,Z2344,Z2344⟩,⟨Z3337,(R Z7268 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u90 Z483 90),(R Z4933 u117 117),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1641,(R Z5542 u93 93),Z1641,Z1641⟩,⟨Z2602,Z6408,Z2602,Z2602⟩,⟨Z3594,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z720 7),(R Z5061 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1819,(R (R Z5657 u38 38) u102 102),Z1819,Z1819⟩,⟨(R u126 Z2816 126),(R Z6688 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3830,(R (R Z7656 u31 31) u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4315 u93 93),Z7820,(R u1 Z40 1)⟩,⟨Z1088,(R Z5243 u117 117),Z1088,Z1088⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z5811 u117 117),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u121 Z3059 121),(R Z7059 u31 31),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R (R Z4540 u38 38) u102 102) u117 117),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1372,(R (R Z5459 u38 38) u102 102),Z1372,Z1372⟩,⟨(R u48 Z2402 48),(R Z6200 u31 31),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3412,(R Z7300 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z580 76),(R Z4973 u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u65 Z1695 65),(R (R Z5573 u93 93) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2646,(R Z6476 u104 104),Z2646,Z2646⟩,⟨Z3647,(R Z7473 u80 80),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5116 u38 38) u84 84) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1868 u108 108),Z5681,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2848,Z6811,Z2848,Z2848⟩,⟨Z3874,(R (R Z7695 u28 28) u52 52),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4374 u93 93),(R Z7839 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z5266 u38 38) u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2234,Z5866,Z2234,Z2234⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7157,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z387,(R Z4608 u117 117),Z387,Z387⟩,⟨Z1427,Z5485,Z1427,Z1427⟩,⟨(R u48 Z2458 48),Z6268,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3469,(R (R Z7353 u28 28) u31 31),Z3469,Z3469⟩⟩,⟨⟨Z620,Z4994,Z620,Z620⟩,⟨Z1753,(R (R Z5598 u38 38) u102 102),Z1753,Z1753⟩,⟨Z2693,(R Z6544 u28 28),Z2693,Z2693⟩,⟨Z3716,(R Z7548 u108 108),Z3716,Z3716⟩⟩,⟨⟨(R Z885 u26 26),(R Z5148 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u7 Z1984 7),(R (R Z5714 u38 38) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2911,(R Z6861 u52 52),Z2911,Z2911⟩,⟨Z4055,(R (R (R Z7736 u28 28) u31 31) u104 104),Z4055,Z4055⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4426 u38 38) u102 102),Z194,Z194⟩,⟨Z1206,Z5289,Z1206,Z1206⟩,⟨Z2256,(R Z6024 u52 52),Z2256,Z2256⟩,⟨(R u126 Z3301 126),(R Z7218 u31 31),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z440,Z4722,Z440,Z440⟩,⟨(R u62 Z1515 62),(R Z5519 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u121 Z2535 121),(R Z6340 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3524,(R Z7389 u104 104),Z3524,Z3524⟩⟩,⟨⟨Z666,Z5019,Z666,Z666⟩,⟨Z1790,Z5620,Z1790,Z1790⟩,⟨Z2726,(R Z6592 u31 31),Z2726,Z2726⟩,⟨Z3780,(R Z7613 u104 104),Z3780,Z3780⟩⟩,⟨⟨Z941,(R Z5185 u84 84),Z941,Z941⟩,⟨(R u48 Z2035 48),(R (R Z5741 u38 38) u102 102),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 Z2946 57),(R Z6922 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4110,(R (R (R Z7761 u28 28) u52 52) u104 104),Z4110,Z4110⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29606 ok29606)
