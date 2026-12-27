import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s38717 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539313) (lf 882806693175001126) (lf 155653)) (node (lf 15100813471) (lf 9150611967044938924060) (lf 15100813471) (lf 15100813471)) (node (lf 141300197695665) (lf 9150612004428334268512) (lf 141300197695665) (lf 141300197695665)) (node (lf 66527500755017) (lf 6125012663782550487052) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 221195) (lf 1008900883859898412) (lf 1044946176573243466) (lf 221195)) (node (lf 1333122666856742920) (lf 7527109351664846848054) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 48933166964745) (lf 1130496975293464602) (lf 48933166964745) (lf 48933166964745)) (node (lf 974903) (lf 6272613642368306118676) (lf 974903) (lf 974903))) (node (node (lf 1204243) (lf 109960491614280) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 8486403096093294919738) (lf 12819226791) (lf 12819226791)) (node (lf 630857) (lf 1130514570432561222) (lf 630857) (lf 630857)) (node (lf 3293453) (lf 7305766419586253045782) (lf 3293453) (lf 3293453))) (node (node (lf 50031738707987) (lf 126450951569419) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576050203) (lf 1035937872303800392) (lf 34638576050203) (lf 34638576050203)) (node (lf 141302345490649) (lf 7010510420318724866056) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375425) (lf 882806692772347936) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1138823) (lf 3416479) (lf 7305703380186586021930) (lf 1138823)) (node (lf 12013838499) (lf 7527109346167288709164) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 138001058430984) (lf 15235326147) (lf 15235326147)) (node (lf 136904835899593) (lf 1071944681639903244) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112710479126669) (lf 100064886964278) (lf 1044957172092174398) (lf 112710479126669)) (node (lf 837765199746654346) (lf 9150449851752004452406) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 128106595131529) (lf 1130512368859136032) (lf 128106595131529) (lf 128106595131529)) (node (lf 141303956185273) (lf 1071953478269927444) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537312403) (lf 1026932874555457612) (lf 10537312403) (lf 10537312403)) (node (lf 864788446912544912) (lf 1008908578226700346) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106587159) (lf 7305541231908302716936) (lf 48934106587159) (lf 48934106587159)) (node (lf 3293463) (lf 7010483408616565243930) (lf 3293463) (lf 3293463))) (node (node (lf 15944730714125) (lf 7379517370382741323804) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107357) (lf 9150620998433449492552) (lf 12685107357) (lf 12685107357)) (node (lf 15504007331) (lf 1071953477464621064) (lf 15504007331) (lf 15504007331)) (node (lf 3293511) (lf 999917875270189088) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409392645) (lf 819740903416971292) (lf 1044936280431722544) (lf 1409392645)) (node (lf 6778363941) (lf 8412616112101741101100) (lf 6778363941) (lf 6778363941)) (node (lf 125907840311491) (lf 1130500272888872972) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040902830) (lf 1071950179198124044) (lf 16040902830) (lf 16040902830))) (node (node (lf 1187979) (lf 864793392365174842) (lf 130856783642712) (lf 1187979)) (node (lf 103915460059301) (lf 1026920777310191670) (lf 103915460059301) (lf 103915460059301)) (node (lf 113263389532298) (lf 1130512369261789222) (lf 113263389532298) (lf 113263389532298)) (node (lf 140754267504828) (lf 828747003898052630) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 10805764245) (lf 7114244107) (lf 10805764245) (lf 10805764245)) (node (lf 169328146415636) (lf 8412634137495366893632) (lf 169328146415636) (lf 169328146415636)) (node (lf 1843417) (lf 6124994647185017716744) (lf 1843417) (lf 1843417)) (node (lf 3309863) (lf 6494019610548032061466) (lf 3309863) (lf 3309863))) (node (node (lf 846764701413228692) (lf 864776896402423836) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 4228341791) (lf 9150593979034708475980) (lf 4228341791) (lf 4228341791)) (node (lf 1892455) (lf 7453376393276635529224) (lf 1892455) (lf 1892455)) (node (lf 3359067) (lf 828759099465662500) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1105927) (lf 85771235967004) (lf 882809992917844030) (lf 1105927)) (node (lf 819750800901554310) (lf 1116987273641639980) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821735768226848774) (lf 138004682407956) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023635) (lf 7969876222341210996748) (lf 2023635) (lf 2023635))) (node (node (lf 1140957193) (lf 900825487650652224) (lf 1140957193) (lf 1140957193)) (node (lf 8707709974640019669132) (lf 9150620988537844842550) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713499443340) (lf 1130531061630828592) (lf 112713499443340) (lf 112713499443340)) (node (lf 3285391) (lf 6494019608349008805910) (lf 3285391) (lf 3285391))) (node (node (lf 14563942537) (lf 136348770959450) (lf 14563942537) (lf 14563942537)) (node (lf 105015642841255) (lf 1008911876761583680) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241869901) (lf 7305604282303086018568) (lf 6241869901) (lf 6241869901)) (node (lf 3391797) (lf 1071965573300666394) (lf 3391797) (lf 3391797))) (node (node (lf 12819095707) (lf 8486421093999130017820) (lf 12819095707) (lf 12819095707)) (node (lf 35738356162593) (lf 1117018059967332438) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143297191) (lf 6493920523659648335884) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359079) (lf 7969885242734605287460) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 155659) (lf 3252619) (lf 122058140074022) (lf 155659)) (node (lf 123708011454621) (lf 7084369473998944649260) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602264933595545776) (lf 9150621013826612281444) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7047258185) (lf 7010456379322219577356) (lf 7047258185) (lf 7047258185))) (node (node (lf 1269899) (lf 1116987274648551468) (lf 130856380727384) (lf 1269899)) (node (lf 58827831894059) (lf 8412553067204515938358) (lf 58827831894059) (lf 58827831894059)) (node (lf 4899512329) (lf 1130512368456482842) (lf 4899512329) (lf 4899512329)) (node (lf 16712130791) (lf 1071944682176774164) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 1008916277022687304) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 8265060181606887161914) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 138003609108554) (lf 1728595) (lf 1728595)) (node (lf 3244303) (lf 1071964473520586774) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957989897410068490) (lf 136348502524010) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414162721943142426) (lf 1026930672914874440) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123709958062240) (lf 8560036922513145774088) (lf 123709958062240) (lf 123709958062240)) (node (lf 3506497) (lf 122058140024864) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1204363) (lf 3539325) (lf 122058140106794) (lf 1204363)) (node (lf 15235080355) (lf 7379562415175108132908) (lf 15235080355) (lf 15235080355)) (node (lf 14161633475) (lf 1130514566271811592) (lf 14161633475) (lf 14161633475)) (node (lf 136355080093896) (lf 7969732107153134878732) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 112711552966797) (lf 1008906381418037302) (lf 1071965576119238724) (lf 112711552966797)) (node (lf 26941055131685) (lf 8265042165009354391606) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262138234951729288) (lf 1130496975964553252) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1153058410315186360) (lf 999903580813508628) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1286293) (lf 112159515033676) (lf 1286293) (lf 1286293)) (node (lf 450611) (lf 1116994970223198266) (lf 450611) (lf 450611)) (node (lf 12618104419557713788998) (lf 6051198663690790535176) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3244315) (lf 6125057707475405668378) (lf 3244315) (lf 3244315))) (node (node (lf 51129505521685) (lf 8412535038512355262492) (lf 51129505521685) (lf 51129505521685)) (node (lf 864795044787617948) (lf 1026932871938097228) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 13134550210374361710628) (lf 972878683709308936) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3342667) (lf 6272640672762163413028) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630683653) (lf 918820095219302428) (lf 7969849220534656024624) (lf 4630683653)) (node (lf 94569074278532) (lf 918828887755554860) (lf 94569074278532) (lf 94569074278532)) (node (lf 15369576645) (lf 1130512367516958732) (lf 15369576645) (lf 15369576645)) (node (lf 131407076245678) (lf 8560081960708442816524) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695889) (lf 102263641784378) (lf 1695889) (lf 1695889)) (node (lf 130303739125901) (lf 1008906378532306998) (lf 130303739125901) (lf 130303739125901)) (node (lf 5167996997) (lf 138004682555430) (lf 5167996997) (lf 5167996997)) (node (lf 3129406) (lf 7305631311597431685142) (lf 3129406) (lf 3129406))) (node (node (lf 12416458903) (lf 136348770959446) (lf 12416458903) (lf 12416458903)) (node (lf 30239992635415) (lf 1008911876090413120) (lf 30239992635415) (lf 30239992635415)) (node (lf 136904298930377) (lf 7010438362724686807048) (lf 136904298930377) (lf 136904298930377)) (node (lf 3522857) (lf 999892586099720218) (lf 3522857) (lf 3522857))) (node (node (lf 1302559) (lf 7527172387765978988572) (lf 1302559) (lf 1302559)) (node (lf 106115691405487) (lf 1117004865827848268) (lf 106115691405487) (lf 106115691405487)) (node (lf 131407277777123) (lf 1071965572092706824) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490139) (lf 7453277329477995986980) (lf 3490139) (lf 3490139)))) (node (node (node (lf 581639) (lf 819749693805658123) (lf 122058542874686) (lf 581639)) (node (lf 8486322024707295297670) (lf 94565114265644) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 927851487757353094) (lf 1130494776001740822) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2056371) (lf 999910177346502668) (lf 2056371) (lf 2056371))) (node (node (lf 2214731785) (lf 1008911876090232843) (lf 2214731785) (lf 2214731785)) (node (lf 3288719399) (lf 864793388808405050) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 138002266783818) (lf 1695823) (lf 1695823)) (node (lf 3449251) (lf 7010555464011580047382) (lf 3449251) (lf 3449251))) (node (node (lf 972865490509791368) (lf 1035951068926492768) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 7010591510958326464662) (lf 9150620994035402981440) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241755165) (lf 6125057697579801018376) (lf 6241755165) (lf 6241755165)) (node (lf 3359031) (lf 999889287967440928) (lf 3359031) (lf 3359031))) (node (node (lf 14966841503) (lf 1035913683047989276) (lf 14966841503) (lf 14966841503)) (node (lf 175926222913568) (lf 1026943867054456922) (lf 175926222913568) (lf 175926222913568)) (node (lf 8781695141208057757862) (lf 7305577262904345001996) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359083) (lf 1071975469576552484) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548883) (lf 3449251) (lf 999903582021468198) (lf 548883)) (node (lf 1335331) (lf 819749696221659180) (lf 1335331) (lf 1335331)) (node (lf 9445602263833815416992) (lf 1130484879457419272) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7047258185) (lf 999883789067042828) (lf 7047258185) (lf 7047258185))) (node (node (lf 24740957921293) (lf 837769595577647158) (lf 7305793463174249873470) (lf 24740957921293)) (node (lf 90068884532267570048622602) (lf 7379562420672666271798) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119310502125765) (lf 1130531060154433562) (lf 119310502125765) (lf 119310502125765)) (node (lf 1693419988264484952) (lf 999889287162134548) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10403111059) (lf 109960491778120) (lf 10403111059) (lf 10403111059)) (node (lf 401453) (lf 102261695627322) (lf 401453) (lf 401453)) (node (lf 14564352197) (lf 16846274782) (lf 14564352197) (lf 14564352197)) (node (lf 3178773) (lf 1071967772055519254) (lf 3178773) (lf 3178773))) (node (node (lf 711654513434574986) (lf 7379472334386467536924) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105015911211163) (lf 8412724213885960978504) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859683) (lf 7305676339897124077576) (lf 1859683) (lf 1859683)) (node (lf 3195205) (lf 7305793446681575456800) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597587) (lf 3441023) (lf 1071961176327831594) (lf 1597587)) (node (lf 1351717) (lf 8412580083304722071596) (lf 1351717) (lf 1351717)) (node (lf 42336097181763) (lf 138004682309640) (lf 42336097181763) (lf 42336097181763)) (node (lf 199018786078762) (lf 828753600296828940) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 7527046286980976582794) (lf 100062672109575) (lf 1071967775276744774) (lf 7527046286980976582794)) (node (lf 11068262641749675245580) (lf 9150485880549023481910) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 50032947060803) (lf 1130514568150859812) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056379) (lf 7969885233938512265236) (lf 2056379) (lf 2056379))) (node (node (lf 10256632915856606773254) (lf 9060434006) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550856883) (lf 8265042170506912530496) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769431) (lf 7231790284410349322248) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178785) (lf 7010501423015074758682) (lf 3178785) (lf 3178785))) (node (node (lf 10478164980977407000588) (lf 7527109337371195686940) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35738356244511) (lf 1008918473160212556) (lf 35738356244511) (lf 35738356244511)) (node (lf 125909316706469) (lf 7305766411889671651336) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260753) (lf 7305658340891777351716) (lf 3260753) (lf 3260753)))) (node (node (node (lf 11074084997) (lf 85771235835932) (lf 7969885249331675054128) (lf 11074084997)) (node (lf 125355869642884) (lf 8486421102795223040044) (lf 125355869642884) (lf 125355869642884)) (node (lf 125907840311429) (lf 1130488178797658132) (lf 125907840311429) (lf 125907840311429)) (node (lf 974931) (lf 891813890684928012) (lf 974931) (lf 974931))) (node (node (lf 1302663) (lf 1026922978682372154) (lf 1302663) (lf 1302663)) (node (lf 103915728511117) (lf 1116992771199811638) (lf 103915728511117) (lf 103915728511117)) (node (lf 42336231399437) (lf 1130512369530224682) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248821441) (lf 6272631657866327261206) (lf 17248821441) (lf 17248821441))) (node (node (lf 14564139159) (lf 125351037190155) (lf 14564139159) (lf 14564139159)) (node (lf 11437512784544503578662) (lf 1116998268757917760) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 51133398278219) (lf 999881589775319048) (lf 51133398278219) (lf 51133398278219)) (node (lf 3260715) (lf 891813891624452122) (lf 3260715) (lf 3260715))) (node (node (lf 2080595991) (lf 8412616103305648078876) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309471) (lf 7114276950) (lf 105015911309471) (lf 105015911309471)) (node (lf 131407277777095) (lf 1044957168468295688) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440993) (lf 1071953479343669284) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1630343) (lf 864785690750451723) (lf 909834889216999492) (lf 1630343)) (node (lf 3288653833) (lf 1008900881645305900) (lf 3288653833) (lf 3288653833)) (node (lf 1035941177349128326) (lf 1130507970141470742) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1126035161941164210) (lf 7010438369321756573716) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 270353) (lf 105560230330379) (lf 270353) (lf 270353)) (node (lf 4228243495) (lf 8486367067296275890234) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 1130511271360757822) (lf 13893198023) (lf 13893198023)) (node (lf 3211529) (lf 8560081966206000955414) (lf 3211529) (lf 3211529))) (node (node (lf 972878685320413320) (lf 1117015861950873696) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 9076653869361651826838) (lf 8265060189303468556360) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123160269275294) (lf 7010501413119470108680) (lf 123160269275294) (lf 123160269275294)) (node (lf 3440955) (lf 7453232291282698944544) (lf 3440955) (lf 3440955))) (node (node (lf 10625612834976808796176) (lf 1026906483659063324) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691389105) (lf 1035953265466703962) (lf 106115691389105) (lf 106115691389105)) (node (lf 1908841) (lf 8559955859918876213260) (lf 1908841) (lf 1908841)) (node (lf 3506539) (lf 828759099599880230) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 999917875672842278) (lf 1138821)) (node (lf 3422871587) (lf 819749697295401004) (lf 3422871587) (lf 3422871587)) (node (lf 5033746499) (lf 1130493675550572552) (lf 5033746499) (lf 5033746499)) (node (lf 8121032777) (lf 7010483400919983849484) (lf 8121032777) (lf 8121032777))) (node (node (lf 81000833945388945089052676) (lf 900819990092513334) (lf 1071965575716585534) (lf 81000833945388945089052676)) (node (lf 102815948431523) (lf 8265006136212335362102) (lf 102815948431523) (lf 102815948431523)) (node (lf 119310502125705) (lf 1130496975696117792) (lf 119310502125705) (lf 119310502125705)) (node (lf 141303956299961) (lf 7305658332095684329492) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14161240211) (lf 112156226453515) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766673) (lf 102261695660090) (lf 106114751766673) (lf 106114751766673)) (node (lf 14497235092) (lf 6051162634893771505672) (lf 14497235092) (lf 14497235092)) (node (lf 3162391) (lf 1071984264730181654) (lf 3162391) (lf 3162391))) (node (node (lf 1286173) (lf 8412490002516081475612) (lf 1286173) (lf 1286173)) (node (lf 9224218816401005428890) (lf 8486529204579442917448) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15504023779) (lf 7305703361494888349704) (lf 15504023779) (lf 15504023779)) (node (lf 3162439) (lf 7969885240535582031904) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 123154362793995) (lf 891813893100847152) (lf 872488965)) (node (lf 6778363941) (lf 7527172396562072010796) (lf 6778363941) (lf 6778363941)) (node (lf 11953940559313576148996) (lf 1130491476795719692) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676909) (lf 828755799320117260) (lf 15906676909) (lf 15906676909))) (node (node (lf 385035) (lf 1116992772206690358) (lf 1044957172629045318) (lf 385035)) (node (lf 1351106279510409228) (lf 918834386655871030) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 99739700883462732043010058) (lf 1130500274633703462) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056381) (lf 999917874464882708) (lf 2056381) (lf 2056381))) (node (node (lf 84023517546408279781031942) (lf 125353386082390) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550824083) (lf 9150485886046581620800) (lf 12550824083) (lf 12550824083)) (node (lf 1549304248486510664) (lf 1071938084301602824) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3293473) (lf 828753601236353050) (lf 3293473) (lf 3293473))) (node (node (lf 103914386186381) (lf 9150422815860589019164) (lf 103914386186381) (lf 103914386186381)) (node (lf 34638576148527) (lf 1117004865827717196) (lf 34638576148527) (lf 34638576148527)) (node (lf 1062977070778040484) (lf 1071961174046130184) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3178841) (lf 6494019616045590200356) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221601413) (lf 1026906486276390940) (lf 1071975470381858864) (lf 13221601413)) (node (lf 6912663591) (lf 1008900880974135340) (lf 6912663591) (lf 6912663591)) (node (lf 47834058006599) (lf 1130500273425743892) (lf 47834058006599) (lf 47834058006599)) (node (lf 679987) (lf 1044936278015803404) (lf 679987) (lf 679987))) (node (node (lf 1695903) (lf 102263910383674) (lf 1695903) (lf 1695903)) (node (lf 6936768500368374268044) (lf 9150593966940080570422) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871749) (lf 1130507971886301232) (lf 130305886871749) (lf 130305886871749)) (node (lf 3195139) (lf 6494001593950499291158) (lf 3195139) (lf 3195139))) (node (node (lf 12416360585) (lf 7114276875) (lf 12416360585) (lf 12416360585)) (node (lf 105015777091751) (lf 105560230543424) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558296054712582170) (lf 6125012661583527231496) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 3440941) (lf 999903581216161818) (lf 3440941) (lf 3440941))) (node (node (lf 10805829783) (lf 918820091662532636) (lf 10805829783) (lf 10805829783)) (node (lf 864796144299262110) (lf 123152416637014) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 128108608413863) (lf 5903624713299868942348) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391845) (lf 122058140057636) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13490069641) (lf 94563771711499) (lf 972886383511928902) (lf 13490069641)) (node (lf 7046832165) (lf 9150611975841031946284) (lf 7046832165) (lf 7046832165)) (node (lf 40136939708425) (lf 138004682424342) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147479) (lf 7010456383720266088468) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456909) (lf 918844280247222279) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 900822185827434554) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 138003609010238) (lf 16040714439) (lf 16040714439)) (node (lf 3178765) (lf 122058139942934) (lf 3178765) (lf 3178765))) (node (node (lf 32437539397651) (lf 125353654567012) (lf 32437539397651) (lf 32437539397651)) (node (lf 16711622839) (lf 9150503904843137646664) (lf 16711622839) (lf 16711622839)) (node (lf 6510321753) (lf 8560027915313891016712) (lf 6510321753) (lf 6510321753)) (node (lf 3244351) (lf 828759099197227040) (lf 3244351) (lf 3244351))) (node (node (lf 10625756967207516209168) (lf 8486511165991677591580) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 141300197744801) (lf 1117019159478976602) (lf 141300197744801) (lf 141300197744801)) (node (lf 7047274597) (lf 7231799293808627335180) (lf 7047274597) (lf 7047274597)) (node (lf 3408241) (lf 999895885439959078) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 891813892429758502) (lf 286725)) (node (lf 10805813393) (lf 9150620974244193681436) (lf 10805813393) (lf 10805813393)) (node (lf 141300197695649) (lf 1035951066711900256) (lf 141300197695649) (lf 141300197695649)) (node (lf 8121032807) (lf 6272586616372495335436) (lf 8121032807) (lf 8121032807))) (node (node (lf 352267) (lf 1026915279751708683) (lf 130855441203274) (lf 352267)) (node (lf 1333122667527831560) (lf 837769592020877366) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 57729259986953) (lf 1130500273828397082) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798679) (lf 7010483405318030360596) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675923) (lf 109960223211592) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 900822187169611834) (lf 16040452263) (lf 16040452263)) (node (lf 794701) (lf 138003609075782) (lf 794701) (lf 794701)) (node (lf 3326221) (lf 999903580947726358) (lf 3326221) (lf 3326221))) (node (node (lf 85231410240267290920763402) (lf 126453166194790) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814629418) (lf 109958277021768) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025179297) (lf 7305658325498614562824) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408193) (lf 891813892027105312) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204359) (lf 3441021) (lf 7453277332776530870314) (lf 1204359)) (node (lf 15235063971) (lf 8264979109117012951084) (lf 15235063971) (lf 15235063971)) (node (lf 13624729795) (lf 1130507969201946632) (lf 13624729795) (lf 13624729795)) (node (lf 1117020816129425608) (lf 6493992581253686394892) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112711552868493) (lf 100064886997046) (lf 130856783429694) (lf 112711552868493)) (node (lf 837764100167843978) (lf 7527172402059630149686) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128107668906121) (lf 138003608764448) (lf 128107668906121) (lf 128107668906121)) (node (lf 141303956054201) (lf 882806691967041556) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1220755) (lf 1035940073541779532) (lf 1220755) (lf 1220755)) (node (lf 105564995960976) (lf 9150593969139103825978) (lf 105564995960976) (lf 105564995960976)) (node (lf 48934106488855) (lf 7969624018563054534664) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326231) (lf 7305631313796454940698) (lf 3326231) (lf 3326231))) (node (node (lf 51129237069845) (lf 7527091322972686172188) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953559213) (lf 1117002666804592712) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 855785093397463048) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 1071975469308117024) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 837755301926486044) (lf 130854233178160) (lf 2483134469)) (node (lf 6778298373) (lf 8486403088396713525292) (lf 6778298373) (lf 6778298373)) (node (lf 15369543875) (lf 138001058463756) (lf 15369543875) (lf 15369543875)) (node (lf 131407076245678) (lf 828759097855049740) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187975) (lf 900822189115768890) (lf 1071984269159366744) (lf 1187975)) (node (lf 95119232770189) (lf 1035927976699150390) (lf 95119232770189) (lf 95119232770189)) (node (lf 112163810721930) (lf 1130514568285077542) (lf 112163810721930) (lf 112163810721930)) (node (lf 3129462) (lf 7010456384819777716246) (lf 3129462) (lf 3129462))) (node (node (lf 10134659209) (lf 9329000534) (lf 10134659209) (lf 10134659209)) (node (lf 20669825044) (lf 918839884214009920) (lf 20669825044) (lf 20669825044)) (node (lf 16711885001) (lf 6272568599774962565128) (lf 16711885001) (lf 16711885001)) (node (lf 3408169) (lf 828755800259641370) (lf 3408169) (lf 3408169))) (node (node (lf 846764701413228684) (lf 8265006121918684200988) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4228309023) (lf 9150611993433217990732) (lf 4228309023) (lf 4228309023)) (node (lf 57731273252903) (lf 7969885227341442498568) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391835) (lf 7010555471708161441828) (lf 3391835) (lf 3391835)))) (node (node (node (lf 73735) (lf 1116978478555529244) (lf 891817192172601406) (lf 73735)) (node (lf 1035923583015338118) (lf 1008900880974168108) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821735768159698950) (lf 1130488178931875862) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023603) (lf 1071964472849498124) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 900825487919087680) (lf 2214731789) (lf 2214731789)) (node (lf 8707709976289488437388) (lf 1116992771199942710) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 129756131049612) (lf 138004682637360) (lf 129756131049612) (lf 129756131049612)) (node (lf 3293443) (lf 828755799991205910) (lf 3293443) (lf 3293443))) (node (node (lf 14564139169) (lf 1026943869403299936) (lf 14564139169) (lf 14564139169)) (node (lf 105015642841239) (lf 9150593972437638709312) (lf 105015642841239) (lf 105015642841239)) (node (lf 6241869853) (lf 1071941382836535304) (lf 6241869853) (lf 6241869853)) (node (lf 3424565) (lf 999917874867535898) (lf 3424565) (lf 3424565))) (node (node (lf 14966579355) (lf 918820093004709916) (lf 14966579355) (lf 14966579355)) (node (lf 175926223028272) (lf 126450951569494) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805189808295) (lf 828743704692031500) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408231) (lf 999907979933827108) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 286731) (lf 3375481) (lf 1044936279760633894) (lf 286731)) (node (lf 15100813457) (lf 7379517379178834346028) (lf 15100813457) (lf 15100813457)) (node (lf 9445602264933595545760) (lf 1117018059967381604) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 860261) (lf 7305604284502109274124) (lf 860261) (lf 860261))) (node (node (lf 1400971) (lf 1116987273641295883) (lf 127558248497256) (lf 1400971)) (node (lf 58827831861283) (lf 8486340043499488362550) (lf 58827831861283) (lf 58827831861283)) (node (lf 7047159881) (lf 1130514567479771162) (lf 7047159881) (lf 7047159881)) (node (lf 16712130743) (lf 6125057704176870785044) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 1026930675263766600) (lf 10403094675) (lf 10403094675)) (node (lf 4362477615) (lf 9150503897146556252218) (lf 4362477615) (lf 4362477615)) (node (lf 6107619411) (lf 138004682850378) (lf 6107619411) (lf 6107619411)) (node (lf 3260687) (lf 7969885235038023893014) (lf 3260687) (lf 3260687))) (node (node (lf 102815008792731) (lf 136347495776267) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399583387) (lf 1035937872303833160) (lf 103916399583387) (lf 103916399583387)) (node (lf 1153045214564909216) (lf 1071947979906400264) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3522881) (lf 1044936279357980704) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335435) (lf 3359103) (lf 1044936280029069354) (lf 1335435)) (node (lf 12013887651) (lf 864785692227010604) (lf 12013887651) (lf 12013887651)) (node (lf 15235375299) (lf 1130522262853320712) (lf 15235375299) (lf 15235375299)) (node (lf 136355080077512) (lf 999889286625263628) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 6346382602072256233604) (lf 1026920779659116598) (lf 999917877686108228) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 8412616117599299239990) (lf 26941055131661) (lf 26941055131661)) (node (lf 1044953874296258696) (lf 1130500274499485732) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1153058410315055288) (lf 7305793440084505690132) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1220741) (lf 1117004866834595916) (lf 1220741) (lf 1220741)) (node (lf 483379) (lf 7527172407557188288576) (lf 483379) (lf 483379)) (node (lf 12618104419557713788950) (lf 6124985639985762959368) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3277083) (lf 6272631660065350516762) (lf 3277083) (lf 3277083))) (node (node (lf 51129505521677) (lf 819740901202378780) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564735) (lf 1035940071327055948) (lf 1564735) (lf 1564735)) (node (lf 1603336999258325028) (lf 122058139828232) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178833) (lf 6494001601647080685604) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630814725) (lf 85770967367708) (lf 999903582692556848) (lf 4630814725)) (node (lf 125355869642914) (lf 918828888023990316) (lf 125355869642914) (lf 125355869642914)) (node (lf 13490495621) (lf 138003608600588) (lf 13490495621) (lf 13490495621)) (node (lf 860209) (lf 1071953477733056524) (lf 860209) (lf 860209))) (node (node (lf 1302667) (lf 102260621656075) (lf 1302667) (lf 1302667)) (node (lf 103915728511141) (lf 1026920777310224438) (lf 103915728511141) (lf 103915728511141)) (node (lf 6241755211) (lf 1130500274902138922) (lf 6241755211) (lf 6241755211)) (node (lf 25636552766) (lf 999887088273063958) (lf 25636552766) (lf 25636552766))) (node (node (lf 14563942551) (lf 123151745499147) (lf 14563942551) (lf 14563942551)) (node (lf 34638307581975) (lf 1026926274868330560) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272265) (lf 7231799291609604079624) (lf 15101272265) (lf 15101272265)) (node (lf 3162411) (lf 1071950180137648154) (lf 3162411) (lf 3162411))) (node (node (lf 2214846491) (lf 900805693153017884) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405471) (lf 123151745499222) (lf 106115691405471) (lf 106115691405471)) (node (lf 128108608643271) (lf 999917873659576328) (lf 128108608643271) (lf 128108608643271)) (node (lf 3318163) (lf 7969786163542802956324) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122439) (lf 819749699509993516) (lf 1044939579503476798) (lf 1122439)) (node (lf 3288653861) (lf 1116987273641672748) (lf 3288653861) (lf 3288653861)) (node (lf 8486430125394151096454) (lf 1130496975025029142) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859795) (lf 999917873928011788) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 1026926277217255488) (lf 3288473609) (lf 3288473609)) (node (lf 4228259887) (lf 864793389076840506) (lf 4228259887) (lf 4228259887)) (node (lf 647243) (lf 138003206307928) (lf 647243) (lf 647243)) (node (lf 3482023) (lf 7231916392896497319958) (lf 3482023) (lf 3482023))) (node (node (lf 972878685320429716) (lf 123154362876000) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 9076653869361651925158) (lf 1116998268758081600) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15034212558) (lf 6272631650169745866760) (lf 15034212558) (lf 15034212558)) (node (lf 3424567) (lf 6272640670563140157472) (lf 3424567) (lf 3424567))) (node (node (lf 8191210140627843104918) (lf 85769021210652) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691421881) (lf 1035951066443415642) (lf 106115691421881) (lf 106115691421881)) (node (lf 9076843046387410583718) (lf 7453151215494289850380) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391851) (lf 6494019617145101828134) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548899) (lf 3473785) (lf 1071961176059396134) (lf 548899)) (node (lf 2617548835) (lf 8264961094718503436332) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 1130485978969063432) (lf 1597507) (lf 1597507)) (node (lf 8121032777) (lf 1071941383104970764) (lf 8121032777) (lf 8121032777))) (node (node (lf 42333143932933) (lf 864791193073483830) (lf 7969876249829001691198) (lf 42333143932933)) (node (lf 90068884532267569981440010) (lf 7527136373262611120182) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128106595147973) (lf 138004682457114) (lf 128106595147973) (lf 128106595147973)) (node (lf 206716307161192) (lf 6272640663966070390804) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12013723795) (lf 1117002667811340360) (lf 12013723795) (lf 12013723795)) (node (lf 4362477613) (lf 1116994970223034426) (lf 4362477613) (lf 4362477613)) (node (lf 14161584277) (lf 138004683096168) (lf 14161584277) (lf 14161584277)) (node (lf 3195157) (lf 999917874599100438) (lf 3195157) (lf 3195157))) (node (node (lf 837756402579759242) (lf 7527046286976412385308) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 9224227824150620029098) (lf 8486511190180933402696) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6913040483) (lf 828759097586614280) (lf 6913040483) (lf 6913040483)) (node (lf 3227973) (lf 7969876233336327274528) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597603) (lf 3473791) (lf 1071965574374408234) (lf 1597603)) (node (lf 303139) (lf 8486367059599694495788) (lf 303139) (lf 303139)) (node (lf 55530505183301) (lf 1130484879725854732) (lf 55530505183301) (lf 55530505183301)) (node (lf 199018785882154) (lf 7305658327697637818380) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 7527046286980775231620) (lf 100064618692662) (lf 999917877820325958) (lf 7527046286980775231620)) (node (lf 1351106279510458404) (lf 918834385582129206) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 58829979623499) (lf 138003608797220) (lf 58829979623499) (lf 58829979623499)) (node (lf 3113052) (lf 999907978860085268) (lf 3113052) (lf 3113052))) (node (node (lf 10256777031044682629126) (lf 123154362794070) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282388643) (lf 8412616123096857378880) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882121) (lf 7305577260705321746440) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211553) (lf 7453223280784909303834) (lf 3211553) (lf 3211553))) (node (node (lf 88521223397525) (lf 837755298638151708) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362592315) (lf 1026932871938129996) (lf 4362592315) (lf 4362592315)) (node (lf 130307766132933) (lf 7453340364479616499720) (lf 130307766132933) (lf 130307766132933)) (node (lf 3342673) (lf 7969741127546529169444) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221568645) (lf 1008892087498440732) (lf 999907980739133488) (lf 13221568645)) (node (lf 1368103) (lf 918828889097732140) (lf 1368103) (lf 1368103)) (node (lf 15369543813) (lf 1130491477332590612) (lf 15369543813) (lf 15369543813)) (node (lf 974899) (lf 909828289194442764) (lf 974899) (lf 974899))) (node (node (lf 1433735) (lf 1026922978950807610) (lf 1433735) (lf 1433735)) (node (lf 130304007577741) (lf 8412724203990356328502) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132458688525) (lf 1130514568553513002) (lf 51132458688525) (lf 51132458688525)) (node (lf 141303889002688) (lf 6493992586751244533782) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10805747849) (lf 125353654517850) (lf 10805747849) (lf 10805747849)) (node (lf 11437512784544503578646) (lf 1008911876090445888) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 51133398212635) (lf 8559964864919107715080) (lf 51133398212635) (lf 51133398212635)) (node (lf 3309867) (lf 909828290133966874) (lf 3309867) (lf 3309867))) (node (node (lf 4228112411) (lf 8486403079600620503068) (lf 4228112411) (lf 4228112411)) (node (lf 7084410014100092207262) (lf 136347495645270) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 131407277777063) (lf 130856782987272) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490145) (lf 891813892295540772) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1122313) (lf 864785695783780396) (lf 972885284000301124) (lf 1122313)) (node (lf 7046832167) (lf 9150593961442522431532) (lf 7046832167) (lf 7046832167)) (node (lf 1646665) (lf 1130512368188047382) (lf 1646665) (lf 1646665)) (node (lf 2023543) (lf 999881590580625428) (lf 2023543) (lf 2023543))) (node (node (lf 401425) (lf 105562445267008) (lf 401425) (lf 401425)) (node (lf 11879702699) (lf 864793390150582330) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 1130512370872401982) (lf 14966972619) (lf 14966972619)) (node (lf 3227913) (lf 1071953478404145174) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 1117015860944044043) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 8412634141893413404744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160269275294) (lf 7305649318299359805448) (lf 123160269275294) (lf 123160269275294)) (node (lf 3473723) (lf 6494019613846566944800) (lf 3473723) (lf 3473723))) (node (node (lf 10625756950164884652048) (lf 85769021243420) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691389089) (lf 125351439925338) (lf 106115691389089) (lf 106115691389089)) (node (lf 7047274597) (lf 1071938084570038284) (lf 7047274597) (lf 7047274597)) (node (lf 3539307) (lf 7010555472807673069606) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1071975469710770214) (lf 1204357)) (node (lf 6644097059) (lf 9150404810258172526636) (lf 6644097059) (lf 6644097059)) (node (lf 13356277955) (lf 1130494775062216712) (lf 13356277955) (lf 13356277955)) (node (lf 136904835916005) (lf 7305631306099873546252) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 81000834017446539126980612) (lf 900819990360948790) (lf 1071967774739873854) (lf 81000834017446539126980612)) (node (lf 102816082649251) (lf 8412580088802280210486) (lf 102816082649251) (lf 102816082649251)) (node (lf 128106595147913) (lf 1130500274231050272) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905775456473) (lf 7453232284685629177876) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7748434236364146507923) (lf 112159514902604) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864788446912544912) (lf 1116994970223067194) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 118761350267028) (lf 6272523563778688778248) (lf 118761350267028) (lf 118761350267028)) (node (lf 3211543) (lf 6051252716781923729434) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236565) (lf 774704904928591900) (lf 18143888236565) (lf 18143888236565)) (node (lf 9224227823600260169882) (lf 1026930673317609544) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15369789635) (lf 7969786148149640167432) (lf 15369789635) (lf 15369789635)) (node (lf 3211591) (lf 999907979665391648) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409359877) (lf 136348770959367) (lf 909828291610361904) (lf 1409359877)) (node (lf 303109) (lf 900814489246040108) (lf 303109) (lf 303109)) (node (lf 13490495683) (lf 1130493675819008012) (lf 13490495683) (lf 13490495683)) (node (lf 15906480301) (lf 7453250294686092181516) (lf 15906480301) (lf 15906480301))) (node (node (lf 385055) (lf 1116992771199516683) (lf 130856783495238) (lf 385055)) (node (lf 97318390292645) (lf 9150503894947532996662) (lf 97318390292645) (lf 97318390292645)) (node (lf 113813212455107) (lf 138001058676774) (lf 113813212455107) (lf 113813212455107)) (node (lf 2105581) (lf 5903651740395191353366) (lf 2105581) (lf 2105581))) (node (node (lf 12282159251) (lf 126452897726550) (lf 12282159251) (lf 12282159251)) (node (lf 837769598262853778) (lf 918839882871832640) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1549304248956297288) (lf 5682272789415183171592) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3162407) (lf 7305658335394219212826) (lf 3162407) (lf 3162407))) (node (node (lf 88521223348365) (lf 7379562406379015110684) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576148511) (lf 8412724216084984234060) (lf 34638576148511) (lf 34638576148511)) (node (lf 1044961022799544484) (lf 7305793433487435923464) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3227993) (lf 7010528450110397169700) (lf 3227993) (lf 3227993)))) (node (node (node (lf 11074183301) (lf 1035913685262712860) (lf 1044957171152650288) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 1026915279752052780) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687899719) (lf 1130507970007253012) (lf 56630687899719) (lf 56630687899719)) (node (lf 1666396739890462770) (lf 7453340366678639755276) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695919) (lf 1116994971229945914) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488486564) (lf 8486529194683838267446) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 1130512369932877872) (lf 112713566560397) (lf 112713566560397)) (node (lf 3227907) (lf 828753600967917590) (lf 3227907) (lf 3227907))) (node (node (lf 14563844233) (lf 9329000538) (lf 14563844233) (lf 14563844233)) (node (lf 105015777091735) (lf 1116998268757950528) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765561280206010400794) (lf 6272586614173472079880) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3457325) (lf 1071961175254089754) (lf 3457325) (lf 3457325))) (node (node (lf 12819112095) (lf 918820091930968092) (lf 12819112095) (lf 12819112095)) (node (lf 864796144030826654) (lf 1117015860944044118) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 131407143526599) (lf 6051198665889813790732) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424613) (lf 1044936279626416164) (lf 3424613) (lf 3424613)))) (node (node (node (lf 900799099506311300) (lf 94567328858156) (lf 122059079745606) (lf 900799099506311300)) (node (lf 7046733833) (lf 9150620983040286703660) (lf 7046733833) (lf 7046733833)) (node (lf 5973286983) (lf 1130491477735243802) (lf 5973286983) (lf 5973286983)) (node (lf 8121147447) (lf 7305604288900155785236) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715081) (lf 918844284206678088) (lf 10805715081) (lf 10805715081)) (node (lf 11745452199) (lf 900822186095870010) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 138004682752062) (lf 16040845519) (lf 16040845519)) (node (lf 3195149) (lf 1044936278686892054) (lf 3195149) (lf 3195149))) (node (node (lf 50029725442067) (lf 1117018060974129252) (lf 50029725442067) (lf 50029725442067)) (node (lf 16711688377) (lf 109957203279944) (lf 16711688377) (lf 16711688377)) (node (lf 6510321697) (lf 1071946880394756104) (lf 6510321697) (lf 6510321697)) (node (lf 3277119) (lf 7305703374689027883040) (lf 3277119) (lf 3277119))) (node (node (lf 10805829789) (lf 1008892085552283676) (lf 10805829789) (lf 10805829789)) (node (lf 106115557171377) (lf 136347495776346) (lf 106115557171377) (lf 106115557171377)) (node (lf 8121032807) (lf 7453160222693544607756) (lf 8121032807) (lf 8121032807)) (node (lf 3441009) (lf 8560081975002093977638) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 548869) (lf 3391859) (lf 909828290939273254) (lf 548869)) (node (lf 12953329821) (lf 1116978477548781596) (lf 12953329821) (lf 12953329821)) (node (lf 141300197630113) (lf 9150621011627589025888) (lf 141300197630113) (lf 141300197630113)) (node (lf 7047274569) (lf 6493947545257412608012) (lf 7047274569) (lf 7047274569))) (node (node (lf 614411) (lf 1026915282369413164) (lf 122060287705176) (lf 614411)) (node (lf 1400875) (lf 837769592289312822) (lf 1400875) (lf 1400875)) (node (lf 5973286981) (lf 138001058578458) (lf 5973286981) (lf 5973286981)) (node (lf 7986798647) (lf 7305631310497920057364) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 109960491647048) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 9150485882748046737466) (lf 16040583343) (lf 16040583343)) (node (lf 794697) (lf 1130531063107223622) (lf 794697) (lf 794697)) (node (lf 3162383) (lf 1071961174985654294) (lf 3162383) (lf 3162383))) (node (node (lf 85232590831888008332066826) (lf 1117019160485757030) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629402) (lf 1117002666804428872) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 141302345490593) (lf 7969741112153366380552) (lf 141302345490593) (lf 141302345490593)) (node (lf 3440961) (lf 909828290536620064) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335431) (lf 3473789) (lf 7969786166841337839658) (lf 1335431)) (node (lf 11476983971) (lf 837764095804915756) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 1130511267736879112) (lf 14161600707) (lf 14161600707)) (node (lf 136355080093924) (lf 828752500785184780) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 95118293049477) (lf 1008906381149601846) (lf 1071984267414536254) (lf 95118293049477)) (node (lf 837765199679471754) (lf 900819986804178998) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1044953874296258756) (lf 138004682506272) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136904835801273) (lf 891813891221798932) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10537312403) (lf 1035940073810214988) (lf 10537312403) (lf 10537312403)) (node (lf 105564995944592) (lf 9150611983537613340730) (lf 105564995944592) (lf 105564995944592)) (node (lf 47834326425623) (lf 1071933686255026184) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162395) (lf 7969714100451206758426) (lf 3162395) (lf 3162395))) (node (node (lf 51129237069837) (lf 819740900128636956) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953559197) (lf 112156226535500) (lf 12953559197) (lf 12953559197)) (node (lf 1603338648727339076) (lf 882806691161735176) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3195211) (lf 1044957170078908448) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630618117) (lf 900805696441352220) (lf 7305766433879904206896) (lf 4630618117)) (node (lf 125905692565667) (lf 900814490588217388) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758963909) (lf 1130507969470382092) (lf 13758963909) (lf 13758963909)) (node (lf 16040706222) (lf 7969786150348663422988) (lf 16040706222) (lf 16040706222))) (node (node (lf 1302673) (lf 900822189384204346) (lf 130857454780520) (lf 1302673)) (node (lf 130303739125925) (lf 100062672371766) (lf 130303739125925) (lf 130303739125925)) (node (lf 113263322349706) (lf 138003608813606) (lf 113263322349706) (lf 113263322349706)) (node (lf 25636552766) (lf 828750302432985110) (lf 25636552766) (lf 25636552766))) (node (node (lf 12416376981) (lf 136348502523990) (lf 12416376981) (lf 12416376981)) (node (lf 1499191) (lf 9150503900445091135552) (lf 1499191) (lf 1499191)) (node (lf 1777865) (lf 6493929528659879837704) (lf 1777865) (lf 1777865)) (node (lf 3424553) (lf 7010528444612839030810) (lf 3424553) (lf 3424553))) (node (node (lf 846763051944411276) (lf 8412580074508629049372) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 96111964126363120197550110) (lf 1035940071595622476) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13208400238713586335814) (lf 999907978054778888) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3440987) (lf 7231916400593078714404) (lf 3440987) (lf 3440987)))) (node (node (node (lf 188423) (lf 1116978477548142603) (lf 909831590682116158) (lf 188423)) (node (lf 1035927981061849222) (lf 1026915279752085548) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113812943986883) (lf 1130491477466808342) (lf 113812943986883) (lf 113812943986883)) (node (lf 2056419) (lf 7969885229540465754124) (lf 2056419) (lf 2056419))) (node (node (lf 3288473613) (lf 105562176667712) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 7379562422871689527354) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 138001461477438) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3318163) (lf 1071950179869212694) (lf 3318163) (lf 3318163))) (node (node (lf 14564139145) (lf 1026943869671735392) (lf 14564139145) (lf 14564139145)) (node (lf 100617327796375) (lf 1026926275271098432) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321741) (lf 6493974564656153624584) (lf 6510321741) (lf 6510321741)) (node (lf 3473717) (lf 6493992592248802672672) (lf 3473717) (lf 3473717))) (node (node (lf 12819095703) (lf 9150503880653881835548) (lf 12819095703) (lf 12819095703)) (node (lf 175926223028256) (lf 1117019159478976598) (lf 175926223028256) (lf 175926223028256)) (node (lf 9076870068535266394310) (lf 7010429357724455305228) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424615) (lf 1071965573971755044) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548875) (lf 3408249) (lf 130854233096230) (lf 548875)) (node (lf 15101075617) (lf 7527091331768779194412) (lf 15101075617) (lf 15101075617)) (node (lf 9445602264933595480224) (lf 1117019159479009382) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 66527500738633) (lf 7453178237092054122508) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1663115) (lf 1116987274916986924) (lf 15973728440) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 837769593363054646) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5973286921) (lf 1130522264061280282) (lf 5973286921) (lf 5973286921)) (node (lf 16577781943) (lf 6493992585651732906004) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 1035937874518523976) (lf 12013707411) (lf 12013707411)) (node (lf 4362477615) (lf 1008908577555529786) (lf 4362477615) (lf 4362477615)) (node (lf 1728707) (lf 138003609223256) (lf 1728707) (lf 1728707)) (node (lf 3293455) (lf 8560181045397803286550) (lf 3293455) (lf 3293455))) (node (node (lf 102814874558611) (lf 136348770959466) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276715) (lf 109958277054536) (lf 105015911276715) (lf 105015911276715)) (node (lf 140752589668512) (lf 6494019600652427411464) (lf 140752589668512) (lf 140752589668512)) (node (lf 3547567) (lf 7305766425083811184672) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3383707) (lf 7453340383171314171946) (lf 1597579)) (node (lf 15235113123) (lf 864785692495446060) (lf 15235113123) (lf 15235113123)) (node (lf 8338874188302428700867) (lf 138003608567816) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 58830516477995) (lf 1071946880663191564) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 7526974222789667537028) (lf 1026920779927552054) (lf 8560262135479863541828) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 8486403093894271664182) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044953874296242312) (lf 1130507971080994852) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1121531562716496056) (lf 7969876226739257507860) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10537312389) (lf 1117004865827602443) (lf 10537312389) (lf 10537312389)) (node (lf 417811) (lf 900825484362317888) (lf 417811) (lf 417811)) (node (lf 1777753) (lf 6493920521460625080328) (lf 1777753) (lf 1777753)) (node (lf 3490077) (lf 6493992588950267789338) (lf 3490077) (lf 3490077))) (node (node (lf 51129237020685) (lf 7084387479601361141788) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738356244535) (lf 112157300277324) (lf 35738356244535) (lf 35738356244535)) (node (lf 1603338648727093284) (lf 1044936277747367944) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3211601) (lf 828753601907441700) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9463472261) (lf 85767678558219) (lf 8560145030894435418160) (lf 9463472261)) (node (lf 1026915284114751620) (lf 8265060173910305767468) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369609413) (lf 138004682342412) (lf 15369609413) (lf 15369609413)) (node (lf 24696913968) (lf 855785093665898508) (lf 24696913968) (lf 24696913968))) (node (node (lf 1433739) (lf 102263910252602) (lf 1433739) (lf 1433739)) (node (lf 97318390243469) (lf 1035927976699183158) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167996941) (lf 138001058709546) (lf 5167996941) (lf 5167996941)) (node (lf 17249018081) (lf 1071944682310991894) (lf 17249018081) (lf 17249018081))) (node (node (lf 12416376969) (lf 123154631229530) (lf 12416376969) (lf 12416376969)) (node (lf 65425170161687) (lf 1035933474257289280) (lf 65425170161687) (lf 65425170161687)) (node (lf 16711950553) (lf 7305586267904576503816) (lf 16711950553) (lf 16711950553)) (node (lf 3195179) (lf 7305703371390492999706) (lf 3195179) (lf 3195179))) (node (node (lf 2214846487) (lf 900805693421453340) (lf 2214846487) (lf 2214846487)) (node (lf 106115691372703) (lf 125351037190230) (lf 106115691372703) (lf 106115691372703)) (node (lf 128108608643239) (lf 8560262102494514708488) (lf 128108608643239) (lf 128108608643239)) (node (lf 3375457) (lf 999895885305741348) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1237127) (lf 837764092583575563) (lf 130854635896894) (lf 1237127)) (node (lf 2617548809) (lf 8412724198492798189612) (lf 2617548809) (lf 2617548809)) (node (lf 1035937878814244998) (lf 1130500273559961622) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1859763) (lf 1071975467965939724) (lf 1859763) (lf 1859763))) (node (node (lf 139273) (lf 1035933476472012864) (lf 139273) (lf 139273)) (node (lf 3154468903) (lf 8265006138411358617658) (lf 3154468903) (lf 3154468903)) (node (lf 647239) (lf 16846143672) (lf 647239) (lf 647239)) (node (lf 3383707) (lf 7305703369191469744150) (lf 3383707) (lf 3383707))) (node (node (lf 972878684649324680) (lf 123152416636939) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9076653869361651925142) (lf 918844280918343752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160269275294) (lf 6493992579054663139336) (lf 123160269275294) (lf 123160269275294)) (node (lf 3359035) (lf 828753601639006240) (lf 3359035) (lf 3359035))) (node (node (lf 1318945) (lf 1116978477548617756) (lf 1318945) (lf 1318945)) (node (lf 106115691421873) (lf 123152416637018) (lf 106115691421873) (lf 106115691421873)) (node (lf 9076870068535266164902) (lf 7969660049559096819724) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3441003) (lf 828755801064947750) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 7969885243834116915238) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 8412535047308448284716) (lf 2885984291) (lf 2885984291)) (node (lf 4765294659) (lf 1130488177992351752) (lf 4765294659) (lf 4765294659)) (node (lf 991337) (lf 6051252709085342334988) (lf 991337) (lf 991337))) (node (node (lf 42334217805837) (lf 864791188308672523) (lf 7969885257028256448574) (lf 42334217805837)) (node (lf 96218878664867) (lf 864791189785149494) (lf 96218878664867) (lf 96218878664867)) (node (lf 110514274869385) (lf 1130493677161185312) (lf 110514274869385) (lf 110514274869385)) (node (lf 206716307161176) (lf 6494001592850987663380) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14161207443) (lf 1117002668079775816) (lf 14161207443) (lf 14161207443)) (node (lf 532529) (lf 1008908577555562554) (lf 532529) (lf 532529)) (node (lf 14564237461) (lf 5460866824533992112136) (lf 14564237461) (lf 14564237461)) (node (lf 3227925) (lf 1071975468637028374) (lf 3227925) (lf 3227925))) (node (node (lf 837755303000948874) (lf 774704903854850076) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 9224227824150620029082) (lf 1008916274808094792) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7181475939) (lf 7010555456314998652936) (lf 7181475939) (lf 7181475939)) (node (lf 3260741) (lf 999906880153747488) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 1071975469979205674) (lf 7158066364012550996100)) (node (lf 6778298403) (lf 864785693569187884) (lf 6778298403) (lf 6778298403)) (node (lf 11953832472922519257092) (lf 1130485979237498892) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1630361895557480490) (lf 7453232280287582666764) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 253969) (lf 100062672109579) (lf 8560262136579375169606) (lf 253969)) (node (lf 1351106279510458380) (lf 8265060179407863906358) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 58829979639883) (lf 138004682539044) (lf 58829979639883) (lf 58829979639883)) (node (lf 2105595) (lf 8560181044298291658772) (lf 2105595) (lf 2105595))) (node (node (lf 10256777044238822162438) (lf 123151745466379) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12282388627) (lf 8486403099391829803072) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769417) (lf 7969660047360073564168) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244321) (lf 999889287564787738) (lf 3244321) (lf 3244321))) (node (node (lf 88521223397517) (lf 8264979100320919928860) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362592311) (lf 1035940071327088716) (lf 4362592311) (lf 4362592311)) (node (lf 128108474179749) (lf 7969849198544423469064) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359063) (lf 8560036937906308562980) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000375941) (lf 1008892087766876188) (lf 1071965574777061424) (lf 10000375941)) (node (lf 6912532515) (lf 9150503889449974857772) (lf 6912532515) (lf 6912532515)) (node (lf 8412634141899923931268) (lf 1130493676355878932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811091) (lf 972878683977744396) (lf 811091) (lf 811091))) (node (node (lf 1695879) (lf 1035930178205564986) (lf 1695879) (lf 1695879)) (node (lf 103915460010125) (lf 8486511180285328752694) (lf 103915460010125) (lf 103915460010125)) (node (lf 6241755205) (lf 138003608846378) (lf 6241755205) (lf 6241755205)) (node (lf 3162371) (lf 7010501420816051503126) (lf 3162371) (lf 3162371))) (node (node (lf 12416458901) (lf 126450683035659) (lf 12416458901) (lf 12416458901)) (node (lf 105015777091763) (lf 1026926274868363328) (lf 105015777091763) (lf 105015777091763)) (node (lf 1558296054712647754) (lf 1071939183813246984) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 3375405) (lf 122058139975706) (lf 3375405) (lf 3375405))) (node (node (lf 4228112407) (lf 900805694495195164) (lf 4228112407) (lf 4228112407)) (node (lf 864796144299327662) (lf 1026943867054456918) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 135805324288199) (lf 5534689831825006821388) (lf 135805324288199) (lf 135805324288199)) (node (lf 3514795) (lf 909828290805055524) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205138888510980100) (lf 900814492534374444) (lf 1044942878038360132) (lf 9740205138888510980100)) (node (lf 7046750217) (lf 8486529189186280128556) (lf 7046750217) (lf 7046750217)) (node (lf 4899528773) (lf 1130514567211335702) (lf 4899528773) (lf 4899528773)) (node (lf 991351) (lf 6051225691885624573972) (lf 991351) (lf 991351))) (node (node (lf 9731940489) (lf 1116998269764829248) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 9150449853951027707962) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 1130514569895690302) (lf 16040714443) (lf 16040714443)) (node (lf 3260681) (lf 855785094336987158) (lf 3260681) (lf 3260681))) (node (node (lf 32437673631771) (lf 1117015862219309152) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526455) (lf 8486421118188385828936) (lf 12953526455) (lf 12953526455)) (node (lf 14966964382) (lf 7969732104954111623176) (lf 14966964382) (lf 14966964382)) (node (lf 3522875) (lf 7305676353091263610912) (lf 3522875) (lf 3522875))) (node (node (lf 10625756967207516225564) (lf 1116978477548650524) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115691323553) (lf 1117018059967332442) (lf 106115691323553) (lf 106115691323553)) (node (lf 66527500755045) (lf 6124994649384040972300) (lf 66527500755045) (lf 66527500755045)) (node (lf 3285391) (lf 7305703377987562766374) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 130856783233062) (lf 1335429)) (node (lf 11208532131) (lf 7084387488397454164012) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 1130496974085505032) (lf 13624713411) (lf 13624713411)) (node (lf 128108608659657) (lf 7969714092754625363980) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 81000834017453136398098442) (lf 100064618528822) (lf 999917877283455038) (lf 81000834017453136398098442)) (node (lf 6862972516324592599178) (lf 8486367065097252634678) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 128107668906181) (lf 138001058627616) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905775456441) (lf 1071950179734994964) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1220629) (lf 1008918473160097803) (lf 1220629) (lf 1220629)) (node (lf 105564995961004) (lf 8412724206189379584058) (lf 105564995961004) (lf 105564995961004)) (node (lf 14094467220) (lf 6493884492663606050824) (lf 14094467220) (lf 14094467220)) (node (lf 3227927) (lf 6272613645666841002010) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236557) (lf 6863008536317934354460) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559227) (lf 9150611991234194735176) (lf 12953559227) (lf 12953559227)) (node (lf 15369789603) (lf 999895883426693128) (lf 15369789603) (lf 15369789603)) (node (lf 3227975) (lf 8560181050895361425440) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483101701) (lf 136348502523915) (lf 972878686393663536) (lf 2483101701)) (node (lf 827429) (lf 900814489514475564) (lf 827429) (lf 827429)) (node (lf 125907571876035) (lf 1130494775330652172) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307430383788) (lf 7969759128750899150860) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 647215) (lf 1116992772475125814) (lf 1071984267951407174) (lf 647215)) (node (lf 97318390292621) (lf 100061598629942) (lf 97318390292621) (lf 97318390292621)) (node (lf 927853687049044106) (lf 1130507971215212582) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2105533) (lf 6051225692985136201750) (lf 2105533) (lf 2105533))) (node (node (lf 12282224791) (lf 126450683002891) (lf 12282224791) (lf 12282224791)) (node (lf 20669939748) (lf 918839883140268096) (lf 20669939748) (lf 20669939748)) (node (lf 15101272265) (lf 5903633718300100444168) (lf 15101272265) (lf 15101272265)) (node (lf 3227943) (lf 7453232287984164061210) (lf 3227943) (lf 3227943))) (node (node (lf 103914654638221) (lf 7527136358968959959068) (lf 103914654638221) (lf 103914654638221)) (node (lf 4228341815) (lf 8486511192379956658252) (lf 4228341815) (lf 4228341815)) (node (lf 1062975421309026468) (lf 7969876220142187741192) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3277145) (lf 7969759141945038684196) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221666949) (lf 1035913685531148316) (lf 130856783314992) (lf 13221666949)) (node (lf 127005338427555) (lf 1035922479141011500) (lf 127005338427555) (lf 127005338427555)) (node (lf 98530627489893313900199942) (lf 1130514567077117972) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056439) (lf 999903580276637708) (lf 2056439) (lf 2056439))) (node (node (lf 7600842271574581133446) (lf 1116994970222805003) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707655931444491223180) (lf 1026920777712959542) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 1130514568956166192) (lf 130305886822541) (lf 130305886822541)) (node (lf 3252619) (lf 7305658333195195957270) (lf 3252619) (lf 3252619))) (node (node (lf 14564139157) (lf 136348502523994) (lf 14564139157) (lf 14564139157)) (node (lf 101717107859607) (lf 8412724209487914467392) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558295504352788506) (lf 6493947543058389352456) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522861) (lf 7305793443383040573466) (lf 3522861) (lf 3522861))) (node (node (lf 14966595743) (lf 8265060165114212745244) (lf 14966595743) (lf 14966595743)) (node (lf 860289795624386718) (lf 1035953265466703958) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 127008828350631) (lf 6124985642184786214924) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457381) (lf 130854233079844) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1138699) (lf 1008900883591462956) (lf 1044943977549987910) (lf 1138699)) (node (lf 7046832137) (lf 1116987273641803820) (lf 7046832137) (lf 7046832137)) (node (lf 7047028807) (lf 1130493676758532122) (lf 7047028807) (lf 7047028807)) (node (lf 974951) (lf 7969687075554907602964) (lf 974951) (lf 974951))) (node (node (lf 11879456905) (lf 918844284475113544) (lf 11879456905) (lf 11879456905)) (node (lf 12819226795) (lf 8265042167208377647162) (lf 12819226795) (lf 12819226795)) (node (lf 1071978770998051014) (lf 1130512371275055172) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3244301) (lf 130854232965142) (lf 3244301) (lf 3244301))) (node (node (lf 50031738724379) (lf 1117018059967332363) (lf 50031738724379) (lf 50031738724379)) (node (lf 136352328261814) (lf 1008916274136924232) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510288929) (lf 6494001586253917896712) (lf 6510288929) (lf 6510288929)) (node (lf 3309887) (lf 1071953479075233824) (lf 3309887) (lf 3309887))) (node (node (lf 123705863954589) (lf 9150593952646429409308) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557171361) (lf 8486529217773582450784) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047274569) (lf 1071939184081682444) (lf 7047274569) (lf 7047274569)) (node (lf 3457393) (lf 1071953479477887014) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 155655) (lf 3424627) (lf 972878685722574886) (lf 155655)) (node (lf 15100813469) (lf 6863008545114027376684) (lf 15100813469) (lf 15100813469)) (node (lf 7121298999747529801888) (lf 1117015860944126048) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8121032805) (lf 828747003226963980) (lf 8121032805) (lf 8121032805))) (node (node (lf 1155211) (lf 94567328989228) (lf 1044953873154637912) (lf 1155211)) (node (lf 58827831877675) (lf 8264979114614571089974) (lf 58827831877675) (lf 58827831877675)) (node (lf 7047028805) (lf 1130507970409906202) (lf 7047028805) (lf 7047028805)) (node (lf 7986667575) (lf 7969714097152671875092) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127763) (lf 1008916276754251848) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 918836584605384762) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396644405983100600336) (lf 138004682817606) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 3211535) (lf 7453367393773962166294) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957989897477251082) (lf 1117019160754192486) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414164371814563866) (lf 1008916274136957000) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 140752589668568) (lf 999890385868472328) (lf 140752589668568) (lf 140752589668568)) (node (lf 3473729) (lf 972878685319921696) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597575) (lf 3506557) (lf 909828291207708714) (lf 1597575)) (node (lf 12013854883) (lf 9150422824656682041388) (lf 12013854883) (lf 12013854883)) (node (lf 15235342531) (lf 1130512367248523272) (lf 15235342531) (lf 15235342531)) (node (lf 128108541542600) (lf 7010501415318493364236) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112710479093893) (lf 1008906378532012043) (lf 7969885260326791331908) (lf 112710479093893)) (node (lf 1417261) (lf 900819987072614454) (lf 1417261) (lf 1417261)) (node (lf 972888033719779464) (lf 1130494776941264932) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1153058410315186392) (lf 1044936278552674324) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10537312389) (lf 112157300195339) (lf 10537312389) (lf 10537312389)) (node (lf 1466419) (lf 9150620990736868098106) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 5903624711100845686792) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195163) (lf 1071944682579427354) (lf 3195163) (lf 3195163))) (node (node (lf 18143888187405) (lf 8264961085922410414108) (lf 18143888187405) (lf 18143888187405)) (node (lf 12684992669) (lf 1008918473160179788) (lf 12684992669) (lf 12684992669)) (node (lf 1603338648727339044) (lf 891813890416492552) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3244363) (lf 1071984265401270304) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483200005) (lf 900805696709787676) (lf 7453340386469849055280) (lf 2483200005)) (node (lf 125905692565637) (lf 9150485875051465343020) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840344261) (lf 1130511268005314572) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407076245678) (lf 999895883695128588) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433745) (lf 918836587893719098) (lf 1433745) (lf 1433745)) (node (lf 103915460059277) (lf 1116992771199778870) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679437) (lf 1130531060959739942) (lf 1679437) (lf 1679437)) (node (lf 25636552766) (lf 7010483406417541988374) (lf 25636552766) (lf 25636552766))) (node (node (lf 10805764233) (lf 136347495612427) (lf 10805764233) (lf 10805764233)) (node (lf 34638307680279) (lf 105559156768832) (lf 34638307680279) (lf 34638307680279)) (node (lf 2040025) (lf 828744803935240200) (lf 2040025) (lf 2040025)) (node (lf 3457321) (lf 7453250302382673575962) (lf 3457321) (lf 3457321))) (node (node (lf 846764701413179532) (lf 9150449837458353291292) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691405495) (lf 9150621000632472748108) (lf 106115691405495) (lf 106115691405495)) (node (lf 13208400238713586335782) (lf 8560181037701221892104) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3473755) (lf 7305703376888051138596) (lf 3473755) (lf 3473755)))) (node (node (node (lf 319495) (lf 1116978478823964700) (lf 972881985465417790) (lf 319495)) (node (lf 1035927981531652230) (lf 1035922479141044268) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127007486189767) (lf 1130493676490096662) (lf 127007486189767) (lf 127007486189767)) (node (lf 2056403) (lf 1071965572361142284) (lf 2056403) (lf 2056403))) (node (node (lf 139277) (lf 105559156588555) (lf 139277) (lf 139277)) (node (lf 3288719403) (lf 7527136375461634375738) (lf 3288719403) (lf 3288719403)) (node (lf 129756131000460) (lf 138001998348358) (lf 129756131000460) (lf 129756131000460)) (node (lf 3350935) (lf 828759098526138390) (lf 3350935) (lf 3350935))) (node (node (lf 828750302433935496) (lf 1035951068658057312) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015642742935) (lf 9150611986836148224064) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321693) (lf 999887087333539848) (lf 6510321693) (lf 6510321693)) (node (lf 3522869) (lf 7305649331493499338784) (lf 3522869) (lf 3522869))) (node (node (lf 14966579351) (lf 85767947468828) (lf 14966579351) (lf 14966579351)) (node (lf 1441187619047604256) (lf 136347495776342) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9076870068535266394278) (lf 7231790286609372577804) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457383) (lf 999917875538624548) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 286739) (lf 3424633) (lf 7969849215037097885734) (lf 286739)) (node (lf 8265006124671624773776) (lf 819749695953223724) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9445602264933327044768) (lf 1130480481410842632) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8121032805) (lf 7969687071156861091852) (lf 8121032805) (lf 8121032805))) (node (node (lf 1155085) (lf 837769590141796363) (lf 130857454469224) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 9150422830154240180278) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7047028745) (lf 138003608715290) (lf 7047028745) (lf 7047028745)) (node (lf 2039929) (lf 7305649324896429572116) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 1035937874786959432) (lf 14161191059) (lf 14161191059)) (node (lf 4362477613) (lf 1035930175722405946) (lf 4362477613) (lf 4362477613)) (node (lf 1728659) (lf 138004682965080) (lf 1728659) (lf 1728659)) (node (lf 3326223) (lf 1071965573032230934) (lf 3326223) (lf 3326223))) (node (node (lf 6862900449933387776138) (lf 6715389547731715719196) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911276699) (lf 1117002666804461640) (lf 105015911276699) (lf 105015911276699)) (node (lf 140752589619360) (lf 7010528434717234380808) (lf 140752589619360) (lf 140752589619360)) (node (lf 3178821) (lf 999903581618815008) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335443) (lf 3408255) (lf 999903582289903658) (lf 1335443)) (node (lf 8338730055520019054755) (lf 8265006130714777223212) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 1130531058946473992) (lf 1613893) (lf 1613893)) (node (lf 199018786078794) (lf 6272640659568023879692) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 7527046280383705464964) (lf 1035927979182309430) (lf 999910181238816838) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 900819988146356278) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 1130512369127571492) (lf 1663051) (lf 1663051)) (node (lf 1153058409375531192) (lf 1071964473386369044) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1237015) (lf 1117004867103031372) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 900825484630753344) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348809) (lf 828743704423596040) (lf 53332287348809) (lf 53332287348809)) (node (lf 3522845) (lf 828752501724708890) (lf 3522845) (lf 3522845))) (node (node (lf 10478164982626875817996) (lf 7379535384781250838556) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 35738356244527) (lf 1117004865827684428) (lf 35738356244527) (lf 35738356244527)) (node (lf 128108474425541) (lf 130854232850440) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244369) (lf 7010510435711887654948) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000343173) (lf 85767946993675) (lf 7305793455477668479024) (lf 10000343173)) (node (lf 125355399856260) (lf 8412634126500250615852) (lf 125355399856260) (lf 125355399856260)) (node (lf 13758931077) (lf 1130485979774369812) (lf 13758931077) (lf 13758931077)) (node (lf 974947) (lf 882806691430170636) (lf 974947) (lf 974947))) (node (node (lf 1695883) (lf 1008908580441292858) (lf 1695883) (lf 1695883)) (node (lf 130304007577765) (lf 100062672404534) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132458688581) (lf 1130507971483648042) (lf 51132458688581) (lf 51132458688581)) (node (lf 17249018049) (lf 6125057705276382412822) (lf 17249018049) (lf 17249018049))) (node (node (lf 14563860617) (lf 125353386082394) (lf 14563860617) (lf 14563860617)) (node (lf 65424633159703) (lf 105560230510656) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711885001) (lf 7453160220494521352200) (lf 16711885001) (lf 16711885001)) (node (lf 3244331) (lf 1071953478672580634) (lf 3244331) (lf 3244331))) (node (node (lf 4228128799) (lf 8265042150715703230492) (lf 4228128799) (lf 4228128799)) (node (lf 105015911309487) (lf 126450683035734) (lf 105015911309487) (lf 105015911309487)) (node (lf 135805726957799) (lf 1071975467697504264) (lf 135805726957799) (lf 135805726957799)) (node (lf 3408225) (lf 8560081973902582349860) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1368199) (lf 837764098019508268) (lf 891820490707484740) (lf 1368199)) (node (lf 7046750245) (lf 8486511174787770613804) (lf 7046750245) (lf 7046750245)) (node (lf 1035941177416278150) (lf 138001058545686) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1728691) (lf 6493929535256949604372) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 1035933476740448320) (lf 3288604689) (lf 3288604689)) (node (lf 4228243499) (lf 8412580091001303466042) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 16846274744) (lf 5302214727) (lf 5302214727)) (node (lf 3178761) (lf 999895884366217238) (lf 3178761) (lf 3178761))) (node (node (lf 972878685320429704) (lf 123154631311456) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 9076626847213796245654) (lf 918844281186779208) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15034212510) (lf 828752500516749320) (lf 15034212510) (lf 15034212510)) (node (lf 3391803) (lf 7305658338692754096160) (lf 3391803) (lf 3391803))) (node (node (lf 53330676293661) (lf 1008892084881145884) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691421857) (lf 1117015860944044122) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076870067985174806694) (lf 999880490532110348) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457387) (lf 999892586905026598) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 999907980068044838) (lf 1106053)) (node (lf 2886000675) (lf 8486322023603420708908) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 1130491476527284232) (lf 5033730115) (lf 5033730115)) (node (lf 860233) (lf 6272613637970259607564) (lf 860233) (lf 860233))) (node (node (lf 80999653353768227677749252) (lf 864791193341919286) (lf 999907981678657598) (lf 80999653353768227677749252)) (node (lf 102816082665643) (lf 864791190053584950) (lf 102816082665643) (lf 102816082665643)) (node (lf 128107668906183) (lf 1130494776672829472) (lf 128107668906183) (lf 128107668906183)) (node (lf 206716307046488) (lf 828753600833699860) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 12013756563) (lf 112159246434380) (lf 12013756563) (lf 12013756563)) (node (lf 106114751783085) (lf 1026922976333479994) (lf 106114751783085) (lf 106114751783085)) (node (lf 14497235140) (lf 5534653800828964536328) (lf 14497235140) (lf 14497235140)) (node (lf 3277077) (lf 130856783101974) (lf 3277077) (lf 3277077))) (node (node (lf 837756402512576650) (lf 8264916049926136627228) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9224227824150619963546) (lf 9150593976835685220424) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7181492323) (lf 7231916385199915925512) (lf 7181492323) (lf 7181492323)) (node (lf 3342661) (lf 1071964474191675424) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1089541) (lf 3539327) (lf 882806693846089776) (lf 1089541)) (node (lf 368677) (lf 9150449846254446313516) (lf 368677) (lf 368677)) (node (lf 97926681079912863791333380) (lf 1130488178260787212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676941) (lf 6494019602851450667020) (lf 15906676941) (lf 15906676941))) (node (node (lf 253963) (lf 100064887128118) (lf 1071975471858253894) (lf 253963)) (node (lf 1351104630041640972) (lf 8412634131997808754742) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 58829979607107) (lf 1130496976098770982) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056429) (lf 1071965572898013204) (lf 2056429) (lf 2056429))) (node (node (lf 10256777044239291965446) (lf 123154631229526) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12550824099) (lf 900825485704495168) (lf 12550824099) (lf 12550824099)) (node (lf 1549291054346977352) (lf 999880490263674888) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3277089) (lf 6272640667264605274138) (lf 3277089) (lf 3277089))) (node (node (lf 86322065875085) (lf 837755299711893532) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592287) (lf 112157300310092) (lf 4362592287) (lf 4362592287)) (node (lf 1062977070778040516) (lf 999903580008202248) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3490135) (lf 1071947981785448484) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074117765) (lf 1026906486007955484) (lf 999917876343930928) (lf 11074117765)) (node (lf 6912598055) (lf 94564040491052) (lf 6912598055) (lf 6912598055)) (node (lf 1630279) (lf 1130494775867523092) (lf 1630279) (lf 1630279)) (node (lf 811059) (lf 122058139861004) (lf 811059) (lf 811059))) (node (node (lf 1433759) (lf 102263641948218) (lf 1433759) (lf 1433759)) (node (lf 130303739076749) (lf 1008906379203444790) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167947789) (lf 138004682588202) (lf 5167947789) (lf 5167947789)) (node (lf 3187075) (lf 999889287296352278) (lf 3187075) (lf 3187075))) (node (node (lf 14563942549) (lf 126453166162010) (lf 14563942549) (lf 14563942549)) (node (lf 101717107957927) (lf 1035933474257322048) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558296054712647706) (lf 6051225685288554807304) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 3391789) (lf 1044936278955327514) (lf 3391789) (lf 3391789))) (node (node (lf 10805829787) (lf 9150485866255372320796) (lf 10805829787) (lf 10805829787)) (node (lf 864796144299327646) (lf 1035951066443415638) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 135805324288167) (lf 5682263784414951669772) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375461) (lf 972878685588357156) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9731907717) (lf 900814492802809900) (lf 130855038550084) (lf 9731907717)) (node (lf 3288637449) (lf 1026915280154820652) (lf 3288637449) (lf 3288637449)) (node (lf 48933166964805) (lf 138003608682518) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121147495) (lf 6272586620770541846548) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715085) (lf 1116998270033264704) (lf 10805715085) (lf 10805715085)) (node (lf 12819243183) (lf 7527172404258653405242) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 1130522266477199422) (lf 14966972615) (lf 14966972615)) (node (lf 3326217) (lf 891813891356016662) (lf 3326217) (lf 3326217))) (node (node (lf 50029859676187) (lf 1035953267681312868) (lf 50029859676187) (lf 50029859676187)) (node (lf 136902151184567) (lf 918844282260521032) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843297) (lf 999889286356828168) (lf 1843297) (lf 1843297)) (node (lf 3162431) (lf 1071950180540301344) (lf 3162431) (lf 3162431))) (node (node (lf 10625756967207516225552) (lf 8412724189696705167388) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 141300197744817) (lf 126450951569498) (lf 141300197744817) (lf 141300197744817)) (node (lf 57731273498697) (lf 6272568601973985820684) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375473) (lf 7969786164642314584102) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 7010555475006696325162) (lf 1597573)) (node (lf 11476967587) (lf 7379535393577343860780) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 1130500272620437512) (lf 14161584323) (lf 14161584323)) (node (lf 136904835915977) (lf 999887087601975308) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 95118293082253) (lf 100061329932299) (lf 1071975471321382974) (lf 95118293082253)) (node (lf 783720904639398026) (lf 864791191127326774) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119310502109321) (lf 1130507970812559392) (lf 119310502109321) (lf 119310502109321)) (node (lf 141303956185305) (lf 8560081965106489327636) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1243008891726479364) (lf 1026932874287022156) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 97318457409680) (lf 8486511182484352008250) (lf 97318457409680) (lf 97318457409680)) (node (lf 14497120404) (lf 7010393326728413020168) (lf 14497120404) (lf 14497120404)) (node (lf 3277079) (lf 828750302701420570) (lf 3277079) (lf 3277079))) (node (node (lf 51129505521691) (lf 7084369465202851627036) (lf 51129505521691) (lf 51129505521691)) (node (lf 12685107373) (lf 1035937872572366920) (lf 12685107373) (lf 12685107373)) (node (lf 15504007363) (lf 8560081958509419560968) (lf 15504007363) (lf 15504007363)) (node (lf 3260743) (lf 1071965573703319584) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630585349) (lf 774704907143184412) (lf 122058140155952) (lf 4630585349)) (node (lf 3020201989) (lf 8265042159511796252716) (lf 3020201989) (lf 3020201989)) (node (lf 13758931139) (lf 1130496974353940492) (lf 13758931139) (lf 13758931139)) (node (lf 16040902862) (lf 999892585160196108) (lf 16040902862) (lf 16040902862))) (node (node (lf 81605370723245044590002182) (lf 864793387331960843) (lf 1044957173837004888) (lf 81605370723245044590002182)) (node (lf 130304007577771) (lf 1008906378532274230) (lf 130304007577771) (lf 130304007577771)) (node (lf 927853687049044106) (lf 1130511269750145062) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941693) (lf 6272586621870053474326) (lf 1941693) (lf 1941693))) (node (node (lf 819742003734659206) (lf 126453166162006) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 20669939732) (lf 8265060184905422045248) (lf 20669939732) (lf 20669939732)) (node (lf 16711950553) (lf 6051207670890045292552) (lf 16711950553) (lf 16711950553)) (node (lf 3260711) (lf 999890387076431898) (lf 3260711) (lf 3260711))) (node (node (lf 720662262378037388) (lf 864776896133988380) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4228341807) (lf 1008918473831350348) (lf 4228341807) (lf 4228341807)) (node (lf 1062977070777794724) (lf 8560172030501967134728) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3342681) (lf 1071950180808736804) (lf 3342681) (lf 3342681)))) (node (node (node (lf 13221798021) (lf 85769020735499) (lf 1071984266475012144) (lf 13221798021)) (node (lf 127005875298467) (lf 94565114232876) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217785703672605851654) (lf 138003608666132) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023651) (lf 1071961174314565644) (lf 2023651) (lf 2023651))) (node (node (lf 1187857) (lf 1116994971498381370) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486540) (lf 9150611981338590085174) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 129756131049668) (lf 138003608895536) (lf 129756131049668) (lf 129756131049668)) (node (lf 3260675) (lf 999890386807996438) (lf 3260675) (lf 3260675))) (node (node (lf 12416458889) (lf 136347495645195) (lf 12416458889) (lf 12416458889)) (node (lf 135802102669479) (lf 8486511185782886891584) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321755) (lf 7010456377123196321800) (lf 6510321755) (lf 6510321755)) (node (lf 3375413) (lf 7969885237237047148570) (lf 3375413) (lf 3375413))) (node (node (lf 10671579287) (lf 8412634117704157593628) (lf 10671579287) (lf 10671579287)) (node (lf 1581121) (lf 125351439925334) (lf 1581121) (lf 1581121)) (node (lf 135805726941383) (lf 6272559594774731063308) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539301) (lf 999903581887250468) (lf 3539301) (lf 3539301)))) (node (node (node (lf 106507) (lf 1008900880973791243) (lf 130855172767814) (lf 106507)) (node (lf 1333122667527847972) (lf 7379535399074901999670) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 4899528713) (lf 1130494776270176282) (lf 4899528713) (lf 4899528713)) (node (lf 974935) (lf 6051252713483388846100) (lf 974935) (lf 974935))) (node (node (lf 11879587985) (lf 109960223178824) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 8412616119798322495546) (lf 16040452267) (lf 16040452267)) (node (lf 6510190665) (lf 138004682801220) (lf 6510190665) (lf 6510190665)) (node (lf 3260685) (lf 7231979443291280621590) (lf 3260685) (lf 3260685))) (node (node (lf 50031738740763) (lf 1117018061242564708) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 1026930672914841672) (lf 1531963) (lf 1531963)) (node (lf 1585320401323098144) (lf 828753600028393480) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3350935) (lf 855785095008075808) (lf 3350935) (lf 3350935))) (node (node (lf 12953329823) (lf 1026906484061798428) (lf 12953329823) (lf 12953329823)) (node (lf 106115288670369) (lf 1026943867457142880) (lf 106115288670369) (lf 106115288670369)) (node (lf 860263) (lf 6051225687487578062860) (lf 860263) (lf 860263)) (node (lf 3482023) (lf 855785095410728998) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p38717 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fc8d1d1ab0ddd4606180806f06b20982395c7f50e5510f635c86b70d6210f48e980872302468c18091b505b6089415251e1847a2f528efc6b107e2476e1ac83d4a347460465a91d32346199c664826d04de30c4689806b009a01ec8dcc4a10946145a8c4c0f119491b86370871f026146068c091d3087a0b3467191db186246e41389189199147760e88130a3ab06d48e051b9a3aa329435891b907a9476e8ea8ca502be33ba8ecc61d049d47568ea80db2305475e1388ce28e77206439d51d583da474c21e82cd0d721ad435883dd07b20dd420851b585ee1ac48c091b507b1474e21e91d305ee1ac48ea918107b1475621e91b523a71ae435b86b105be0b8c04582fd2389468e21e86b90d6e1ac406080c5018e0f6418c91a305be474617191c5843e0a928d1c43d0d62031406383d90632338c8d186b90d6a03dc07a8411238a30c28e7c4f30ae91e6640c8798a39b206c38351cb83b61ac417b83f507b110f621e8cee8daf1b5c8e4c73103e5471e0f880bf23561cc28e0c6b1237702240c951a9a35206740438c4c887b1ac48dd9129087a338c1f883d9018a0c6a894c6b103b60fcc1ec443da252335c21e82a9196a0aac62691bb238230c48c086b107ba47161ac91c384e233228e0c057010e1ae407a8249015600bc0ac81c1237f07848c951bb818e03348948cd7087a0bdc67182a9196a0aac626805701560c0466480d700ae09240179193237609c40ac8c30a37b1c7c3fa873ea3771ae40e0815f04e230c2389c81b0e2510f68de8cef07e2338c8c0843d0d62092c65a826b199246ec1ac83dca37b460435883d9237710f418082f71992338c135824b196946e61f98ceea36f20b440151b587e233ba894c6b104a3022c1284741811a44a2372c6e50e8146ce0af8c30a36320bc8d7c8210fd546b635891ac84a30bf4150424b84960074128518d811246b28c1c5751a2110f621e918d230546b60888196a357206438251a98332066c0ce8c61189a469e02a80aaa34b341c8a28d0aa31b1ac406880d307b9460e21e91a323060c0417b8cc919c609c46188cef231a01ec0b29196a30710f48c151a38d62468606280c707b9343e10e8260887b10f435a865d1a1e467e1bc86a89a1f10f468786a519dd1ff641986ed8c9a1bae37587fc887b10f48cf85f10756468432687f70dda20ac36451a1862a28dc1ba8ceea33f17c4687852d075646128c6c6b70cca014402985bca30b19d43628605a1ce1a4221ec43d0c2a344a21ec6650d6e16dc689865d087a291c3028a7b2312179a21ec88d14d629f4223843d2319343e8c28d0ea33b01c420d846ca30f007c01982489a1f461c8cb8889148e343c35b847b090a12342808d0719fe30c452a914500a6138c07a807aa3371b148ccc82b0dda207640e86b2a31b295426184b31a15461e8c3918ca32f199c8cac4490a2d464e358918f8112065a8c6d1891a1e199432e83ab18f2463468985e7231e148c6888d0703d2464627b8574a31f180c52e518d8be243a28c5c17d192543a633a90e8a3130d64677518786b633ba8c2c6b50cba0f5e1bc86aa87ab0f5c06b83d4a3071ac41ee918183d234428bfc0d907b145868b0876c8453089c1148670a2fb150c8bdc61f0d4d45e605084e6a2ef19d4363515ba2b61db28bac80d22e720843b05171888a145a374c80f0dd21e141f1516f8d161b3c1bb86aaa2db088c01a516b8dda1e028b4c6810d8d1da64168768a2cf080c8b2c12903811d8e3b183e50dd21e128b1c82b22c320b43af515f867e44b6359912d0ec54576297845b216d201e403865a8f8320b43e0515b905a202a8acc2090b1d1ed641687b4a2af1ac41ca8397066e0a7a8aac8110ec5454e11682ff053d454617d829ea29f18dc22684dea29b14fc36686a6a29720ac41687f68fa3203c40887d0a2931a041da83508443088410f913ea28f0e5489f808b043e0bf414f44bd884612f28a2c08d09e2108c2625143a26e11f46e151418d9a1aba1ccc6b1073e0e6289fc6b1073144f606280c90ad944ee0f3856c8eef20643bb513987461b0289bc48b08f6371a89ac07108d117563fa871e8b97172c2ea8670a267033c06a8034a26316b4897c6b30fb644b64088822844708841118670a25701c42788468a25313cc2624eb980e21a9c34484709d6713ec06e4e739d7239cc2918eb2a24f07742b651258d9e1aba891c6890d59448606180d1041d447e2a486aea23b0c8c88dc0d7041d446631586270d121aac35a8670a22f01ac07e807aa22b01ac889c4a100f5444607f83ff064515be17c8646897b023427884bc8ad715bc06c856aa21f1acc1f1881f10421e0a886c3a70d81442e1d286c0a213158425991078aaa441635987c1220720b440e510185fe0a8287fc225053943f62598632a1f71a4c2d390f9901a1f6641087d8a1ef0acc87ac6b30eb61ffc41250f38c761b02878c66f0cc2077c0f0836ca1df1584259855aa1db157c2ab50eb8cea17ac2f890e98d261b14873c80b21cb20b441550e38d9a0de4870c54d0d55437e08c8190a1bb19ec34a50db8a1a143c01a50d9865e0eb41c150d7844a0bec13450d58abe434e2858554a1a3434429885331661434659685351691433e8678aa50a6a2afa867c5310a662aa2866cb5116c614bc59c50cb86260aca864c25904fd431e28085051781) (ReplayFast.packedGroup 6 0xf8a94cc80b105720b441592978cea1b0a147c6b1051d4a5622485b6a5271914652527b905e1dbe410876ea4bb018c07481cd03e204c48f58734a47b0314191520b8d6a22c2631c0f92521314607f8322958b1ecc3bf870291af106c23448b598fa22ce07c82cd063522c62c7856a8ec30bd419146e3810e03e4166920a896308342c743c1901e1e12147c22505f60a92119cc7f04e2320a0a8c8d7158a0ef435c83c103da22cc1198c51158a2a7c57986b50756102c333851902a205946318761182908ce14781e32326040404486b10326066456288d711660f0411983bd11622a7c0e781310e32206439881f5077f15dc2b5428f958a235c45983c104660ef48d686b9153e2bcc35a83ab03da102c3338c5f0ec248f46164233877a0efc8d681ed04660a3c0f18c76851f1ad435c8a9f15e60eac0f6927b081908ce56788b5116246b404486b50d722a7c57983ab081a1ac46338233047608dc50c831724ba064c8c981c7015200c408082bd1572130c6358c75051e12c43a980150f961b8a92ed1ad24b94a46166831ea51f0bd4130528d8d264a2e359880d1042207a942c44d0b79314e3b287478ffe1d1a1e0cac511ae0ef445988d7158a2a7c57986b1116222d445b83bf0782314c942820503fe08340c98c510076323c2b884e909ee3224076928988fe468e05f91a300e94a169428ac5116e2a7c57986b1182a075c0c982090ad630b2942c8b30cce058428c4c5391662b1454f8af307561ae435a840b18f6314c8d68c650ec24a1460b5287803601340e38194a50b199c91ec1650a311d8608186b9158a2a7c57986b50756102c46b83c1077e22d445888b300e604c41bd81690e3e2b8c29687f5065619d434a8751101a20843b0876f067a0e241198237051d22ce35888b30112042c094819491672b1454f8af307561ae435a88b30812055420648b3958a0eac54f8af31622305408e88d7116632141bd923c91670ef4459523d91ae48f4571832b067e1d9c3c68817250609ec13a8c7d1a1e31fa91ec8d7077a2b12588c6b90d6a054c0ac840a91af2b1454f8af30756235c5888c63247a1ae435a814525030504205523d962248f2936c5410a312c468d688d71622042c8c9926981ae497606c864518f12c4646b91ad0d622a3434086670a322c4429f856b18ed235e3588a8d0d0223645628a9f15e60eac46b925d06f62c4659486b11632199c28c852d0a822c4434a8b210a1620343e190eca4bb1ae435a86b1190a49b420548d78d622b1446c8a9f15e60eac35c86b511ae2ca41bd8c8524ba102a46bcac50d622a341a5834711ae236454f8af307561ae435a8129024648dc0ca8767190a31fc3c6815902aa205c60a840d2506343c13d8c7ca46f047419f4d0f85ea343a3e8c7d10afd2b165629237190e4a04333851919ca49a42b58cf8a4d31ac42a6854b06fa2ca4581861924d14a06085927d232548de3589237247a078494052698d620dec8748b28a47b199c28c854124d148de91e9237190949c635883f107a9485e1958237242d2b16938832b070a1dd43c6883724ca2b12941c6750d254a061ee8305087949fe30d85e6a4fb078c67c527b81121ac40cb81930d7200bc00d810b04920b340e35279905e1f0e41087c2a4ef1dd43c69275906e1b1a939c61b0b7149c68b4882f10421dbc929526f862a0f8a936c1d7040a064a407c811101d1c3638680bea4d7321c8d68c70a4d315ac64747b78f6e1f5441a526786560cfa8b5c2a5199d2a7e1ef86b1153e499a579c6b115e62a7e1de83b3153d1db61f1916b0ed9499e1da8a8ca4cb19fc363526386560cf292fc0890d62497a930c1e107b9497e15182a1005e035c8c9525d83ae496e0858196a4b348bc63152578bea43ea8d6c1df2359495604486b1021606dc0ca5253865e0ef41c251e381ee478a928c32b070a1db4416880b0d25493e21e8305246e4936676924b89f61912924d23703d233b2923c4fb0ae1491691d83dca4871ac40f2835b07b9490607a9200a47f0c14322523d821646fa91bd2370879469e10e82489873031406591a6986f30e491e8c33033630da91ec1a7033a314261ccc5318f6068461c523182ca48c291bc3050d6248dc182923b81b2191291cc4e90c8948de1ee837507b148d61959216a4670594333923182b21462917c131020e040c628474b90321d2a916ccd3228a3342915c8090e7948a60988c6aa44f03ac0728c0ea44b09ac1388c18a4471cd4910c8090de5487e6149145184d4876077921d192d47b60cc81f08dbb1b748f6413980ca02fc8f48138a43b03ac0af8c1aa43715d4662521981e602fa90bc33d22c20e1290ac82d0ed9484e06c83dca42303bc0758c16a2531ac4334865d03b644a41b783dca41f206c37d51038cb61acc8818802a2ef46648bb520da1ca1f5a8dbc65b236e1f5a905c0570155482640d874ca40f082420852058396067405f809924071c1440c86f8a403021c02680aaa3ff050c0e051fd8d72013402781c48dcf1e8c05f86e70e1d47ee38480bea3f302fc22f870923ef20243ce51f580ce01a466051f3805e0a928f8d1d5193546b604491aca3df451468151ed8e3a04c2370c6e1017d47ae404871ca3d31c7440487088dc31b8438551e783a231da8f2c081010632028f1c0870376469a8e9c8190e3146d60788c9aa357)) (q (ReplayFast.packedGroup 6 0x98c1338211068a0a3496f83c4a5b7007413152d3a5e2324a967c2ef19ad4aa61a282608ef348843d7434d869a036406b92a8896f0bbc1c080110026062425b8292869b036406b86450ef232940ee8d10868f0d341a39102a52711042de4c57a28a34223bcc0d901ae191421e877907c233ea3bcc1eb01b2035c322843d0d6a1ae40f6840d06224b0c89492f10d6e1ac467d8c9319ae47bc16d821d03d64b0c97892d71926072406b80d100c60984677834506ba0f1463c8c570ef14a4697881eb25864b5a934cd0709de342a924c705017d47be1f08381143944a697982eb199d07ae06c80d70c8a07aa670cce10ba2336a622ccc905e233ea0f5c1eb1a211d468f78d0883d7079c93481eb25ce1d44622912899374bc445ac0d901ae22d2622d2f1188a09b4138834b05e2072406c80d700c6492464d92e3042e0e041e2877910121cf412d92f51949492613881dd249233b41ff8cdea25344a492e475181ae1d4406c912925c1201641088050cb5497606c80d725c144a60f5812f01b2035c89492928ea30f7c97381eb25e231143a89249818a035c138832319bd1d46040834b05e2072406280d700c6077495b871f0fea1d44138826d19364b8c18d8cad842e0e04655c2a70519315e404871d256d311664781dd18f5235e1da8a8291670ed497247198d622a5c1de8aea83d749240f546d58c8a10f2185c2a7187107ae18580e925e2072403186d503d609c44598c8719b2041c95b925d0e3206640ce881911ae311437780750dc600f465648b383d61b5418592f101b2035c45988b58c8a324a459c1c905e209b40f680d901ae018c35c86b5256e1c744048cab0ef210341e28645070232fa0f5c6d503da04bc97881eb0616072406b806318fe32f408392b71166497438e8c3d0332066c4048c570ef230e445a8cb705de45ae1c083c48dab0c2c36a92e699e30364653c0d70c8922d696882c3197209dc65348b3a5e231fc040830b01d2072406b80cb0d6206740f886f30e6e0e043fa8cb70dfe0a841538039012d1bce0838081239a060a36ac1ed25e203a40e480d901ae034403186b90d6a0d2c643916b0102041c36a8199038622cc0f8840d0e6a1cdc96888090fea333c36d86f30e3a1c2c1768133017e22d403a801508e61164209846919e522d606280d7007a4a4465646d5869645ac09788d70da90c2e09786b107be0c2c1a283d5116a0d2c45988d722d61b5636a8039007a311465686e304e24b6a36ad2f1190e041c04081ed025e07ac07480d901a2032c03186b500ea1bbc40c86d5002a104c262856b19ea163c20b841919e233cc2488468a2d7035c06586b10422085c8b548b38d620d141ea834b01d207240cc92cf03e61cd440486f31166235e23980d901a211fc2448cf311ae33c2967c1ed25e21ac41a283d5025e0efc0f548b38d7207b497881c303321ac41a283d50696321c09780e900c601d401e827111664b6a8e6c72710361ccc1df81f2916b0f7c358830b068a0f541da8cbc86170f7c07492f10392031406b8063116a32ac63f8081256e1c6438f88190fea1be438592cf017e0c2c653803d04ee32e465d831b25a60a9c8e68c3c86174bc463f808107be03a406280d7061632e4371831b187a0a9c01c91cca59f33140f48cbd07c24b3c65c4caba5e2031406b827119560c8c6414cab839209c403192b70e3e1fd439f92a704da32aa97ac5c10c9147360ce8096997f335c95f8cb49957036406b8cab042e0bb412d85c10c92338a45ac3df03da4bc435c81c3197e22d404086b903da4bc40e18063039222d495b826d04e21c744048729020e066406b8183116632ac66f828503d24b12459c0d725a222cc6598ca903d2473465648b5a5e2035c138826d116a320a65fc6b903da4bc40e1819901d204bc0e480d90196018c63f8081020e4adc38c871f0e3a20643fa88090dde1c2c3948183030a4bd466191450982136c6608cbf08fe00fc03a52f581020724334865d198a07a41b98cbd153e0ebc25a80bea5e70bbc1738cd8a5e3078c977c0d901ae191468852ed81b2035c2778d031a224bae2f08648a5cf036406b8645199132be2f092e7195e09ec68252e987be0c8a973c0d901ae174c32452e58d620ecc54252e399324afc64a52e18c8a33ea96fc3df25bb0a9c18d52db99b20d2c63651cd820e074404183810696060c95b91eb0e51471600a80bf239a1b623a9c7cb0ea532ae3588cab1996022c8e252d7a5ae324a95fc21f257d4b661798644a5af0e0466b479390121e4a96ac21f05bd1e8e3bf87a2a5a70b9407c92d1196e0bbc65e83f106454b4604386b1057a0a82967c4e919924b3617c8644a407480c05f52cb80ae0b0c964c21f04914b1e38380bea45f1ac49178131011204040ca52c599960e0466c51db8d62476a961c08b051d4b0607c831aa57f1ac404582bb0545460610e9180a57b0e040c152bb80c6038495d4c55807200ec62a8c330dc6316295dc09700ea4ae691086fca56f041c09852b587020a32959c55f2563142c2ab52ab81fe4aaa957c06f1a1d4ab60f082f707b14aae8d686690cba472c3b08372a553191467152a781ae48f2952c08305194a8e17b82da8327022435c86b105ea0c6c06280f903264a868c9810b038d4a7e18783e8a53b022435c86b10036016c02b8195032e075c0e3529b8766) (q (ReplayFast.packedGroup 6 0x473c14752f98912141a8e6c08d098a107401384c10d6e0bd48e680dc851f30ec001828f09d215d2975c30325d50a3e1478c3b00064bde9778574a5e30bd43224ce184e209d4670524383a6020492152ef89ee13ec68342918192036c18f428f98760a4414792e79a164b6e27d829386061912147cc3b0006475c147429185220a4c64a47eb8fd6208441786c2852330ec97382f5051e492c685428f80de0a3c177808103a6018c05f870910121e74383881b0e9a1c1440c87ab070230ec00186b1188e4b7c2e084c70966133496d88d9052215d415380c909f602bc62652e798760a4c68592e389f64b32149c28f05de02040e98063017e1c1c40d874d0e0a20643d583811876000c96f84b3052615d410b84fb19914b7e23f83bf0a0d475e06d8574851f30ec9488cd701160a3c66491d725a7335c045828f199209b465f52d189da13ac68052bd85d60bc465c52918006497627d8574a487041c1a5813898cf319c22f51ef85e64b4261dcc3b1a21473607c84e6989f313c2624cfb887a33ea66ed1d7199132c601c809a995f03241914c3b987613d46578644987730ec657c2f9060632ae66f8271198930ee61d8644988f13ac0318419188d32860318c4788fe117a61dcd09019e13e46818cab19f230ec66a8ca1188e479a650c6b100060f7423f8d09083213ac0318ca1068a342427580ed0102018c3ce879f10121fd4384871f017e0bb46628367256e31da655c4f91a0611fc20c80cf09d603b4040806303a630ec66a82ef195302fc38488090f3a328622f8c9b8b82190261dc6b1051e30ea620c0eb01c2310264accdd04e2330a62bc2ab23dd31560008074989f009c06e4c47a48633b261dc2a5198a087c1368cb2953f13d432246f38d620c2e04582ff054a00cc27a84c482f71ac4669808b051e0bfc0bd41eb85fe19120bdc2a51986087c1368cb0800703b40f592f101b2035c001817b19124bac969417b80064bc40f592c323ca072406c80d700c605ec37981d903b60774627830b017e1c1c40d872718764bac66b8c79153e33ea61dcc7319a233cc54fc10707020622379c1c918aa07a40f38cf1153e1bcc6234a9f99e2000c54f8c5719e2035c06c81eb000631540f48c4f02f64bc496191e50392031403180bf0e0e206c393874d1875319e002807498af33c46234c5583d6315467880d701b2000c21e8c4e98ab33c40f58003061605ec97892c323ca072403180bf087a1c1c40d874d0e4e47940e48c55030e335c1c08cfa98ab07240628cd71877329467d91a907020a9c0c4800f05191c3e38780be82f705ec0ee92ee82f7000c0f581c901b2035c97781e903ce05ec62a8c3b25d61bce67d838118f21bcc6524c3b83ce07a400192f103d64b0c8f281c91942473461d4c55a58633449758cd6989f313c1778cf325d633ea627d2c3199e334497592ce987731cc6688cf3020e4af20bdc17b19e2000c54fc4eb23490d3640486da82f74bbc0f481eb258630ec0bd8347a59e33ea0bdd2ef18764bc40f592c323ca072403180bf0e0a1c1c384881910362024398874d0e3a311c652817b0ac605f40cc81e703d2000c1a692f103d64b0c8f281c900c6066c0ce8c4f25fa4adc285856b0aee07dc1a28cfb234a2a7c3168346989f313c61a86e31955311e0f592c319ad30ee0cc8003069a07ac06c80d70c924bac650819d18921b8c657430b9a064bb462b400399e210f492e84ed19e20d3497881eb258647940e480d701a2018c1d592cf017e1c1c40d87270e9a326c00181d9188e30ec948818319ae003c0828107051a313c153830b23c6319c1568c34988f479496b8189020e31e261dc19925e207ac96191e509da07240318cf1259e02fc64d870710361d341a6817d19ae30ec6238c95189a32a41538c549953036406280cb0d6e02ac058801f00b2131426f4c958dc63132623c1a118c130ee06880d7018a07240f592f1258647941a684ed19e24b3c03180bf1936000c0ec81dd19ae4b7c383881b0e9a0eac06c80cb0d6e0c2c61d92f925f631541538c39188e4bdc2714c55a5e207ac96191e5051a085465a4c3b80724bfa185c6690cba343c888836c800707ac9618cf119ae000c97881eb2586479427681c900c633c496780bf0e0e206c3a68727069a031406b83810306003c14682a7063d000e00192f103d64b0c8f284ed0392018c67892cf017e1c1c40d874d0e4e0c2c1c081890022003c14682a708fe4b8a185c19925e207ac96191e509da07240318cf1259e02fc38288190dde0d3464c847f033a30fc3718ca9007a01d2001c19925e207ac96191e509da07240318cf1259e02fc38587f50ef61c1c40d874d069a0c240be92e7192a4bfc001803d18aa32a461d830b05194bfe97881eb2586479427681c900c633c49679288995731ac61a8c671872085465552fd80c604ca64ac19d1932325410a82ad05194bee06280cb015a312a97cc1eb258633c496784ed069a4bc48f281c9018a035c068805d00aa30fc96f8c46a5ef107426252e783d64b0c96781c9018a035c068821d04c20d1497483c4a5cb031406b831ea5c74bc40f592c323ca13b40e4806319e24b3c05f870b0fea1dec38488090f3a0d3406280d701a2117c2e092e184ce0c6c1a283df07894b7e03180bf0e161fd43bd870910121e74383881b0e9a11e420a845f0b82) (ReplayFast.packedGroup 6 0x3174041803b2345319e4598c552386035435880cf0006065c01780db04c6170415292cf08fe03b4274800f00c61e9466b8083017e1c14384881910121bbc3ce8c66a3871ac406d80cf0006065c01782a5020246b48e191cb83aa31e28e1d2cf01da13a40318cd719bb020c05f870910121c74664806318f233461a58130995732948ea8c4c98ab003c64948b3801e000c35c86b105f232ac17c864518aa003c27d87a509f213a406a80cf01da0be400180630d6222cc644808305de46b40cb80bf18e6040438488090e3a04c4668834b1981315627d84f51a123154961800f09f61e9427480d5019e03b417c80030d6233740cb802f04c61704624871899bb3154961800f09f61e9427480ed05f23204177875098ab13ec27a8d09001e13ec3d284e9019e0be400186b119ba065c01782a518aa0bbc67ec2f1196d31560768c5499bb003c27d87a509d203b417c8c7f05e21d42655cc87011247040cb8023021632ac27d8cf8995732ac06e4cd1801e000c03186b1191246b40cb8c73005e04040988345251d32ae07c80ff038d31c63cc86ee98ab0be43a848b3801e000c3588c8911663342621c00f00061ac46458cd3116747cc0cb47a583aa31dc8d68c8e8ea3326c38cc063010a1b9c623400f81da003a36ac78d0f160fa2147c54b0b0d061e459871882f745142f7400f801e13b4275875125224692007c17b087a061c0bd828f25860d1c67d81d30102018c05f870710361d3439392c3001d0a3e0c3817b2385003e0bd817319ae4b5c0074187830e338c0bdc17b00061ac4147830507ba1b54149835918851b560c386d50f4a48fa36accdb09f248fa147c17b051e0a4c27d84f91a050a3e0bd828f00061e94638817b051e1e940c386d5031232f236ac08100c605ec14782eb017e1c1c40d874d0e4e1b541c0800e8dab05ec14787a50c8a0bfc36a47a589f209c4660428f830e336c27c92eb19720626670863e82f705ec21e87a5000631c40bd828f2586061c0c4428f830e33740bdc7a5247e1e94149800318e211fc0c3808100c605ec97980bf0e0e206c393874d051e003c1c0827119790a3e0408063030e4bcc05f870710361c9c38288190dde0a1414792c518a905ee0c38cab02f64af41748cbc82f732ac3d2808100c602fc36a86f305fe4bd40bd4cab830e336466586f305fe472a3d2c7a523be061c65592c30f4a10f40c4cce3068e020403180bf0e0e206c393874d19ae003c1c08cfa801f0a3c0408189001e0c4414647a59956036c00186b109f61e94666930723cd1e9627d8cab01b6000c35887a507ba0d6467647a589ea036c0c3808100c633f427a8cab2586036c0c3808100c6333c66582eb0f49477e0e98cfa9957061c66e818709f632aa8e6c27119b1472e0c3808100c64af43d24cfda5e61e963d280be99e7332c36ac271196d061e00186d5030e13a427684eb234a4bac8e68d0098e315d46664187830e31c4673c003230531c697886d4988713e46734187830e10f40c386d523be13ec676418798e2061c0e98ccd09ee33ca0c3cc4319f61b549618c43068e020403180bf030e31c636a80032396074c0e88cfd18e1472e6218cfb0daa4b0c62183470102018c05f870b0fea1dec38488090f3a1c1c40d874d0e4e032417a806f051e4b4c1c081890022003c650828d0b820a9c9704cfd99ca01bc1ae928f005e04fa621c4fb09f233346218d02999b074c67c4c4389ea13ec36a92c30102018c62180bf19f231261778cd498871b5417a87a5993605ee38488090f3a1c1c40d8727188e32840bd8cf48dab000c36a84e909da15d43a846d58f4a312417b86d48f4b1e9421e8c488f4b31248e584fb188613e435882f700060f641f887a519cd310e0e58ca28f4b312435882f700060f641f88cbb189213d435882f700060f641f8808119fa0bb464d8ce90832311c35882f700060f641f8828f01021e6c40d87a50972133466691ef188533f600182f70d620f741a28063017e1c24404879d0e7a33f4650801304b533f617b8c9a989333f46248003260215d267eccfd09d213b427592cd234933f6624800319fa15d267fc08b05e60372260c08d098133f662484fb188a33f423f92ee99fb13ec04081d300c602fc383881b0e4e1c1440c86ef051e33f23a8c4eb0ea13126624930c99fb4b4c1c08c5598aa0622624d30b189233cc27c8cfa995b132c8814c4989d24c2c147808100c6074c6248c45017e061e383881b0e9a1c9c0e98081234a4b4c25b870710361e9439381d309d20324067828f0102469496984b90702131c26484cd030e33fc626819900b202b2624c1d309d2036c06780810d6213d427c8d0119820bc405f87050e0e206440d86f90e4e1d343d28cad0972001425b8cd123de0a8462482a7013532b617880c9019e020426384c9099a33f462491ef00b2334465680aea6174c2c986d2cd1a214c2e67c930b1a214c260319308a617074c276808100c64c2c05f82f119894c2e27a80db09da1c1c384881b10121c9c3ce817b193632820bdc1d3051e0204008841903120e040bd4c3b817e47a4099428f9876000c1478574a61301d4002845ca60f0d9c1ee530581f24bfa981c08d09890a3e1478c3b260313ec67d52df8072133404c86fb10361eb496f428f81da0a3a97fc06f05ea037297dccd723de3132147cc3b0006)))) (q (q (ReplayFast.packedGroup 6 0x1e963588a8d150a12cc5404139869a03649668cfb069a03649668d0b069a03649668c450cba072433489ad06e632540ee87a523de197433285ef24d2020400186b70d6230c46648c791a0e329496b834b020e03c45468a85151604e425985c308b62a046898a7f0942137a3d2d26923ea1adc27186b1199231e462687a5069613341c08a80992b0d3406c930c935b0d3406c92cd03ce34423d2c08125f632fc65284cd01ce010c902434d8f4a324c3d28cfb0f4a26b41a648b381fa009400e84c5893601ea1a6c1d301021e9426288b3069a342a60cc50b22110d3604582f30d620a8415382a523ea0844142808118f24bec65f8d07020e0d32459c65d0f4a49a48fa86b1098a022c17982a5005e009415082a723de4afc3348c1911651e9626292d909f6323c26292d909f213ec67c80810f4a131404582f30d620a8415382a523de4afc8fa92e325a222cc64a8d0925c647d404091ef0d62022c17982a504220a8415392bf18ee041c6818cb318960d3620c8043099a039c04d8015069a1bf2459c003116630a264ac02f004a19a432e8c19829a0dac09f48b38006306c60c8c0f05e2010c26680e72406026a262c4c50f4a477c64947a59166321c97187a491674b8c66644c5916613144d6c457135931fe1a58cc898eb0d2c66249ada5ee3442262c8b319f622cc6858c751166324c334865d098a0dcc6888c7f0ae926764ce83b5135931fe1c086b118fe32545424c7f8702316463f8c9599920d2c63c4c7f8192035432e86650bde1adc3588a8d151612cc6648d071502170c27184df1a2601348894c7599ae22ce45992e3191d22ce26288b318ea01c427c919105f219a432e83730d6e317407e80dd010e138c67c86b10702224446688d9118e31dc259834b198531d6334865d06e61c5c8f292e318ba33e497192cd070231d43588c77198a340c1a58a830a4605846864c75a3ea13a463b8cc51946041c1a580f10dc131760018c2c91674b8c66a44c5898a324c8c184c518b2051c26291e51166316468891910e2e33ec1c091f509d203246648ca5042e03c405f870710361c9c3a6828d054e46a40c181050286318262cc0031861131696684fb098a000c0a38c2c898b13149664c5581e2328a621c0f1193d310600180f1182d22ce66b925d19a91c5e38b82ef05da32f238bccfd199d131626280c90dbb0be419144c58d6a13ec35c840b000605346164003a49e000a234c0dd09f6337a119c7f50e2d003e10284108007000c0078cbd031333ec96d8cf8801f1b748e680038dba003c001818904664b0c63386d908d212bc8d2808d00061ac462a8197188200c408584c509d2018c66b8c4318c11b6627a829288d3473c3d242338dba0624119808d00061ac423481970062470c262446998aa08ce007800309ea4c0c0189193046506260c48c55235a472c0c486d92586315435880890006065c0858101006200bc36e8c41235a4b3c459806318b2340463a8c5d19a600ec0418469017e13a42ba8d0888d301bc03187050e12206440486ef0e3a01d40988473068a11a262cc1890db24b0c62a86b10112000c0cb810b00621b746208ce3259e22cc031808518b202fc274918288d3098406d846898b31c1440c86ef00de018c6308d07007601d413e84731a26176423648b383121b7436c92c318aa46b46208ce32396315435880890006065c08592cf08ae49a40318d111166334c62e8c43810600ec94448b3a59e018c04280bf0e0a206439880032382066496f8cab0ea30f840f846d98312315436c91c318b11b6636e8189188a315435880890006065c080802f235a310436c85750312344236cc6b101b60a9462141898ea20a4c36e87510db2062404480030d62065c0118031116632e466084710ba209f466348b38dba1d4436c81890112000c3588197004600c413886dd19b633842384189801e062463f46d98ea20a4c3a888b318b21b74620864505fe1b6464a4c59801e000c2ba87a49883000c07480eb23e2310236cc41909de021495e800300c602fc383881b0db233cc90d86b10112000c0cb810b0202018c10b8015007609c462c48b38ea20a4c36e800f04651d4636e800f0006018c35880cf01aa036c27484fb09f203b43d288b3235a065c0178101054a319c3a88cdb1a0231cc04280bf0e12202438e827102624aa466047518dba1ac406d80cf000622cc0cb802f054a319c085800f09f61e9406a875104c617048d14c67a5e644a466547518dba325427486dd257a003c27d87a501da036c3a848b3801e13ec3d280ed09f213a406d8c831916322417587508dbb22cc67d88b319ce13a406d80d5019e22cc007800300c61ac40768c6725de1e9466e92c3259e31548d68197005e0404085826323ce12bc8a2922d18e6020c05f928f0e120d1436e51e7a5864b3c00787a501da13a403184fd0bb2335c04180bf0e0a206437780ed00c63184689803b091e01d266ec00f18ce4bbc3d288b3188a03b427480db019e000c03186b118aa46b40cb802f02020a9462184af228a48b46608c7301060d2c3704c4389d2018c66e8c4299a333446644c4389d2036c0678063188632dc6358085069602fc8f4922898cf036c06a80cf1166000c3588c55235a065c017810b054a4b3c8e182630b82319c27991cb234711fc07684e901b6033c03187191886) (q (ReplayFast.packedGroup 6 0x18b64d681868a4322cc637434f800630821a4c3ff02be061c00186b7183630a4609834b0966138c3d241898272062467a80031846022435c86b1069247bc17982a5005e06540e3815919c90d260018c2318c201ac07e807b08e6021464f817324d6073465e91ad051a19a432e837302a21c5c667862d188613ac05f87050e12206440487ab0e3a339427581cd0006308c0ac816518b633dc081857d026204cc2838349069e1484656479d936e061a0c4c139031203f404486b90d621e748f782f3054a00bc0ca81c716220c8a3cec13903121e7462286b90d6a31342058c37031203f461f4c61809e318261bc0fd235a1ae435b832505c2495461b4c3f81121ac41918c3f01ae496a630c0890d721ac49434c55830e31e42598c7f0f4931360c48159235a30de6858c7903aa31848c48103186d30fe35c8323064a035c16681c7238130de146808518f213ac05f870910121c7466849b7896631bc45987a48f3b0be409c818901fa1ae435a879d196d26b625987a491670d2c65d47a58f4a2a4a3ced23303111cf611e90fa851b01940338c68831346b40448003183630a460b8c1305e2073c1a58c31010a019c00186b105f2310427580bf0e12202439e818904b6084410b82a51839062617c8c9a827304e40c48c8b192630f464484ef083222cc14692c323ca321c63d81cf187a32240348c8105de320c07780bf0e12202438e879d0e0a206439883e10606000c60a806f0cd219744db821d135a0984131836d0b8207dc0a7845f08c614bc64649b799060c0c63e864104f2174c64849ad987a3224034830300063054037821d04c205640a6834524b122ce0c48c8b02724b0c6498c3d191210642778303190e32041778003182a479425b8c9108fa22cc63d815f190922ce03481cf01e232a23a6c8b3184506260c481390e9a057c6778303249922d624c85e48e9b26b409c44b785ea174c3204189896e062409c44b7827212dc9738d088e4f087412644b7827226b496184b719ae0e043938d110e9a22c606280c90ae91d3635a8d1100de30fa393c6b70d62013c02691fd00a630dc27289b3136e12cc4d844b7827230f418188b10d6a1ae420689ad03a64b0c63391e50526032427d88b519aa313466f804d18d61c1c384881b10121c9c3a6879d096e190461e8c4d00de17042e98c5508e601ea62ac4eb08be192c68249ad98ba4b6c62c48b198aa26b409c8c5901fa0bd435c86b5064622c42054c55935a04e417a924a9893000c60e8c41184e30bc17784eb00d2106423e91f8935b33e4688813905ea317407e8323258631246478c3d189a31544d64c8f85ea48e2626c0691a0530f627c92ea935b333496191e5017e1c1c40d874d0d721ad420580fd05ea4b0c8f2806f063e0a9c1ba928f04224ad466a428d990a000c0af8c14827304e44d6828d19252bce0459100935b323c09cc13919f60a3467c434d80d6014403d428d89f6329c2ba4139869a0a3409c47a587661e92146c28d19dd1dee27b85ee851b000c8d94139869a342c14680d7019604e41a686b1187a079c3bd82a1060e0b0c6718c4d19911dee334865d06e61ad435c840d257a338c652818703a602041f080ef15e612d463c8065017e1c2c3fa877b03a6332466b834b22d50a361a68d0b02720d341468ce3187a26b4664857501161ac406d82a1058631361358cb4987b0d3468849ada3ae0c1e04586b90d6e1ac48e882a0851b04e41a692bd03a602041838ce3135a31640358c3d010e03d406e84f723ea335c1c08c950e0e206c3a6828d042e3322146c0f5009a021c35b828d054e02bc26f91150c96344a61ec139069a1ad435c840d19c61adc35882df19ae30f409c834d19c6335c10b8067257a074c0408c4d10361c1c6354c4d870202043a6828d055631324d6c1390d6a1ae420688b518ba4af44d68cc4869b04e41a682ff24761adc35c808b05fe1ac415082a5043e0b8c0128003193213ec06e80f518ae307a64cccdf198a09ac6594c578006489460d434d99e20d3261ecc9718ae30f21a6c34d24ba3422625c70b017d28860a68372916b1ae435b86b105be335466f8ca318ae312a1a6c34d24ba33121a6c139069a22d492e8a20992b13ac90c4a2180ce4af40e98a2119aa0e0410b84eb01f6020466f80f3017e1c1c40d87270e9a0a34153920123c6066462f81050305288635c86b705be138c66a838118961ac42668a210556337a45ac139069a4af445a925d135b03d403381d3010233541c0821718d61c1c40d87270e9a0a341539201135a06640c1810718ed31ae27580bf01e646d24d6c0f50d7247fc90048b58d721adc27181c324ba33541c08caa869b497462e4139869a22d409c8c9919f522ce0af8ce48273326468586b1069a035c06589ad054a00cc32e8c990272036406886650cce316445985e708d61264546c4950a2d26b61a68c950cd219744d68373193204e462c81dd018a0344546804d098a31ac1c086650cba179c35b86b1199231e4689834b15161e9426f85fd092a29fa65bc40b06453266678834c916305944584c6b83ba031406880030d6a30740268c3f8ad601ec61ac54b0b1d2a3635c86b70d62138c0e18c3f07021e9461a834b192e2a3461e4c358d6231945468c34987f326465b8c3f18d613340ce834b134532ae3588c4b19462a360ce84cd1361) (ReplayFast.packedGroup 6 0x118a230c06908c1096e033825a82670194099413580ca04d209bc065026d04c603281308973021425c409980fe026204ec07f01391fbe40888068fcb20443f2476b90221daa3a2c8110e891f6e40887da8fab208440f475790421d5a36dc8090db51eee40487ba8e2b202438a478d903249223c5c78d0f151dd63c687748ecf1e343b3475d8f1a1d723a4c78d0e911cbe3c6872e8fa71f543e947c98faa1f22396c7d50e591fa63ff87ee8fcf1ffc3f347dd8ffe1f7232dc82d0cb51f8641687e88f7f20b43f0477f8efe1efa3d9c77f0f651e5e3bf87968f7b1fd43de47378fea1cda3c8c81b0f211ace41486b29047209c359481f903e1aca401c8250d651b7e41186b28cb7200c32d40158dbe005236dc6db002930561c081d305de0f12609c10700ca47720c1c1cb03053046037928e981f1a248be4b118116454a4dbc08b22a126b602f91148167021c05940af810e02ba130c06f04c112fe04684be89870234261426980de09a2132c06f04c9098e037826284cf01bc13342a581160a9214ec08b05390a7e045829e8543022c15048b5811643fa151c08b05450e56358839488d701c4235413f80da04fa056c087015902ae04380aa8163021c058407b80d601ea1cdc6b107350e5e358839687271ac41c948b38112437a0c8c0890321063e044818e832b02240ca446d80e211b2237c07108dd054625781508f97000c90f47a9884644aa3d2c051222d1e7603790d68efb000c615475b800630a23a8c003184d1d360018c248e4b000c60f471f8006307238ec00318351c5e0018c168e17000c609470980063052383c00318451c160018c2e8df718dc360442d8b3610b20c1c081020a066c0c146d78eca18b63ff875a8807100c36086370499148631d82da896f0e8c87944b5818e191a238c63b09bd11a60e9806706964ada207c5b508a9101e0ce81a11ee2055474d434980e211c2146c1dd0ae907263e5877c832f103c35e840682a302fc0a88ced25c610f20c4c77f0f51061e1a78151817e1ac417b83f1247a0f6209cc8190e4902fe05f8ce9027202fc6724139827246b405f818703ae19a432e836d02a21ac40448197004600bc130830319dd054609c81730cd219748d680bf06da054435a81890d7210240c381d723aa1adc29084e30c59061e09c8189017e0d3c0b986690cba46b41b681510d6a1ae420481c919ca1e740c392c318cd061e09c8189017e0d3c0e481730cd219748d6836d02a21ad435c8409030e12d43ce828d2326035c0f18349096e3272146cc6100d646b4332865d005e042c130826502d6031c181807b094622d20e4c13918c201ac05f91ad0d6e0a34062807b08d249540e4816a88d31adc271428d8272318403580bf235a022435c86b70d6247040cb810b038e05ac07a807b0393127c26f40bf831204e400180bf02be30a4611808503ae47040d9819923aa46b40018c1f1826489c6078c1105d601940ea80410392025c37d881b0e0e32520e4c003054e0aac92f8c1c817f04e400181c9017e308c0b28cf724fa04e40b9926b193e062466c8cf5039a01949618c672382066414640bf800602fc61481652416342205fc18903924b0c6338139017e05640b2834908d2035c0f192ed194612de0ea8cdf01de0f84032808501121ac425b81950332471a25bc06500de00bc0808261068a1b5c098446989d611a425b46d78e3e1fd43858716896f482c6514469827247040cc81892586319c05f834903aa0194042846901de0f848e3446982721ae48e081c701ea02240c48ce300de0c0c2344349810a06249618c67027246b436b834909de12da36bc069096f31cc61e8c78817f46b40018c1f2422304c60b81d507c212dc00191ad1826019404291c1033207c439b87f50e1602fc2748575185912de0f18c2c8393000c0e4923318450a360778085192a15f436b87048393000c33381c9246230a20e4c139031246b4334865d06e61ad435c840d030e05cc0a884b5039205648d6828d257a02141a481d50e2e1c24404871d0e9a078c3a88199096e040c62f475183aa46b41468c75245d1d368d6828d01121ac48e081970332040425b4717810a31aa25bc1d50e0a1c2440c88090e621c74098834b1972325c90e8750869346b46328c6d039e03bc1f080bf0e0a206439881f1033231dc0f191c08393061c0b98151096a021495e91ad051a022400186b11836307c9088c13182e0d2c0ea83e1017e1c14384881910121cc438e81931822042c8f681948327040c0984189831201bc09c91ad011219a432e86b10326075c0cb802f251e0db41ff92aa8327062409c819319ca000c611806f01fa0bd425b928f005e33ec8c980d90525064e0c482f5258601bc09c91ad0d7219a432e86b50d6e0724205836d0326343c1a3c2e101f20c8a0e4c139031201bc1a4928f005e464c0f180c5039203643588089032a34240cc82f5258646b4978834718f2019419183df194a13ac04280f1238d0d260c482f5069203f425b4349831204e40018c29069230c225bc37506450d260018c17039e021417a92c300de02243588c3d096e31242e0864904c603640178196831304e40c491ad0cd219741b980030e9a075c8e080ff23aa05cc0a891ad0692081429087170d6e138c62a8d0a8e2f1ac40448197004605cc0a886b705f2037427184fb1a12))) (q (ReplayFast.packedGroup 6 0x1dc440790cca4d716542d34e199c2e0a1c70c4e818da20a9c73bc0cd0196030418f83dd0819386606680cb07ba49ac70c4e17811639dc70b819d03423a0270bce77010e022c6ef819b1c2d4b1606680cb011a0f7405f52bfa51643327ddc2a724a9256e4ad88609f5f08240e14fa9840a04a40df4d71811608dc9488ed107023ebc6b882711f853b467dd8ed106963ea295ec5952577182c2d352b98966155295bc08701124ad608e81c49d7b237c9438ebd2512219c955c17d12c14aa6043808903854a46043808b011237fc79582ab1e594a261d28087011208140e15217874a021c045808905b20ffc0e14ebd9d7a485c9444ebda51222f4066802b01124a4413082371d794a46153928f803200ac1245289917a22341de92889d7b3ca41a58ebca5130e8c043808b246a08c411e82e10c7225fa943c0cb005204fa2e4c5c90ce131ae6358388a4fb0a1c1c486311e3b1fa43b946ed8dda200a73bc087011602247018f1d034e39da93cc7e90c6149ae1de88b6a4d30b7c926c0cd01820c8a741c0190056093a4adc17d12b5386604380891c1338249268e8303423862704ce091e4139e63b38e78a4bf0cac8af525d8072496e03a92b90ffd49663f78830a4ab0334060831ea4a31bac4014e79902e1a4a704ce79034e3822926c19b033a379270ec1a11c39492e17d822504c5492617a922ea487016405745298c9e1954294523d850e207490a8382a47708ac1168670a4731af435a8337246719c4116913ea463020c173870ca45f08741314cad883632b2916c107187548a6855857d1f29489e0f08391031d487e33e86c4a43b076c06e521b81fe48660ee80dca4231224839520b89f211ba902c2f3063d480e72c80411d4d480630385ad23ff43e434951f38b2a16aa8f8c4cd0992379a8f7c313221d47b632686eb1025331e663845ca3d349e42ab477f8efe1bda8f3c7d310454796024811ea3bf022c17e80dca3bb0c0413051d7822e463a61dc0651875475602f91d18b6a093a8e6c05f0069472e2cf91c98d1a19c28e3c5bd0c6e18e405951c381b60324131801d00f547060ef8111027d46f631891b587560a141c9438f8f9220d43e387e90c5e193c361432587b20e3c64b431d864a031c18e51b3a2aa1e12818c287206146a61e383310725469605481c6a34717fc326469b86f61b3c345820d0816104417b83dd03d21a6c2a691408d370834367869b0b1546262c985a6a3071efc3eb517d8d9e1b024c0c10b031d2556222851e927b25540408085127a142c2ae87c70fd226028b5c66b0b6d454e17e83daa2a313ec32351478d9e450e1bd86aaa26f1694895c7db0fd944a6353865f0b71447619487670679445e2af857ea22b203486b511387660e1a880c81d21ff1f8431950df8892147a86bc675219b1854349435386520ed41a950af90061fa431a4981810a020c4c04f718ee2455493349818c662602759c20908153a6e21785169a270bf41ec4d0f901a1a52685c12d0a3934262ce859b006933862b38ce09a0b197c2de4d038cf21a541e0c3c107c93406094851899fb0c4c15a4cf9873e1b0267bc53d232933d61ce86c099e74a2c3484ce986560e22673c21f053d337e042808319bd339640787ec99c74a2c34a4ce1810201fc0f781ae99bf165431a4cdd85fa0e449304cdb8036092266cc6bf09bd335e20d849122691cce0f88733012d335602c80ac99a7016c1274cd1a41e1e6a664ccc91b41333e020806501c633340c986f9a3a61be2666c1a7012d332e17583e10789134607284d1008a026a664c2eb1b71331e6388074998b01340564cc383be04440c74cc18c76139265fc0c9018e191265ec0970e6607ca65cc0fd196f014c88a4cb583aa0d2c0984cb381ce011426b809a99630144251807a8bbf13b485745db8062043408783490bb6177c3384427884e10943384c9b81fe326a656c49308d532ae03681e501b932a61fd86c0994f00e424484d700ea329695c8098992f0f641ed83a1192d328e2af86de99430be418f4c9f87ea0bdc6284c9b87ea0c8a64cc3db192f0cc489f4c9587e2324617b832287970f2c06e4c8783d2321a647c57d0a0d323620a845c8213042409f4733a41e1cca644c4f70691321e1828eb2990b13dc2374c83883631fe27b913498fb04e40c24c7b86560e0a63cc4d7013131de0d0811e98eb0cf48b9878307c531ce2be81f298df04cc8de825a802b175400a4c6d818e03141ec42d585ae0b543604c6ba42a2072634c41b22693196019845498c31e44263843698bf474c3884c5b8f1a472262ac2210491313618286469893309c0f94c4583d215b2621c41b069130fe0128248986f196c3af4c31882a117a617c78b0d650b7627c80dc85b30b7435f82d8985b1eac2834c2ba25e16aa614c1f1184f307c39a4c238082308a612c5b50495308e04b8c218dfa307e38a811e983b1acc60dc78b07c91086210841f0ce1305e18283da86e30cf41a887690ebd0da61b4866306e120b633d92508e3313bc38c482981064ad2413c0ed25f120961789242904301fc95d481f8be2450a40dc6b1228d206607f911c902343448664193839a064a262c071098920260e692fc900f13b465047ff80fe32c23fac48d226d01d60318074813701fc04d41858102061222fc06908bd025e03f809688bb01a422e446380d2) (q (ReplayFast.packedGroup 6 0x479e2a19170a26f195c1a0502b8b2a16927eac4330c1a16927d4c6071f521f742d3864f0cae1a4c8ba83409f531d9440983410ca61a4a797c1db23bd3b0676086550ca21fac3174ee3887a0c143204ec1871e37e245bc599116d39de35d84e69c4b165489b862e9bf3157c2aa48c78b2e18ba456c3a70c7602a416f469b876a0f921fec05901650eee46383fd077622bc34d88ad1bf2381611e91889bf3231c1fe86cf0fb21fe404883a307d6033406583dd10c31024184864c8d37024436783a3258a3eea1ddc09107fa1b3c1d192c51f760ff406683bb01220e8c1f580cf019637e434d88609bf31b3c42186ab0a86189a1fec8c7019a0eec04883a307d6033c043808b1bf2189431c864305c208c4066802b04c20ff44c388bd04b240321fec3fd1c4e1a4a6fcc8c7019a0fac0678643211d250e3ed87fa921f17fc4c348c78c2a231c2f883eb0c2e17fc4c3890f0a9e4492463c3bb07d6033c06680cb118e1a241ee8615117a0ef4322906c918f18541f585f110860244305861712fe245431c8599252921ae34488438d9e1aa21ddc09107460fac046808701160eec170863b0c72231c469823d1faa133471243bb9122210c1dd92cd11bd0eee1f58df911a61b3c1dd88cf10d618844a1486b90d61aa26fcc0190056168c1274c6b8d9e23362a386aa9093021c0448205037d0246048884911be224433d90cd2516210e63588cf12b6210c2b188cc98d7157c466494da056396415590409093024444883eb0d9e21241dd886b0d52253446a886f019e0334060831f062209643218ffc929b233c30f89438a0a2312435c0cf019a1a242b5864921190eee29f83eb0d9e4a1c06680cb224a1aac33083dd041a065c0b78cb90a2d02461f583bb10d61b44048853f0d56033c06680cb0d1219241ee83bd20d9024643583bb01222584446895b10ce0cbc0be8563259e263245bc61d0b6d22a611c85ac9147164c88148a1899a13246fc486b87760fac06780cd019621862b683dd077a41a2424c0cd108300ac13043bb8776228c043808910923ea44204851a3ce15fa424c17d1152157c45083fba20a4aca1ddc3eb1146256c420817d077621aa048c3eb07f64a240488841114605f41ddc08b01123d0c14388b681234a1c1f583fb01224a2433d83bb109221444a6808d010e218496884e5085e1134702895290c31acc3ea8767101a499c34a811d0a5a08340b54851819a00ac044856302fa0cbc76086b30eea0e141a582611e7121261fd928707d64a241dd832f010e006404488490ac605f43598c6b1c0e3b043ba82ad070a3cbc1a591a71e712126048894d041a1afc35d8e76877721444a1867b07d602340458ee310920eec4304ee3811a022c044863710b2218430382870d263d0c813880d1d7b154c3ea494390a219ec04680871286158442484e5085e113442c8e05848248024a1c32f0cf61acc3ea8767101a498c19f89430d2a1a4c118811d10b214b42f885190cd616e2201c3bd20610eee14384b3204d024604380891f520fec04883bb10a2157c3598767080621644a1c24124c5100e428855f0faa20343598767080524a625990d4880719ec9338695023a14b429a90df108d0eee2bb8841074a24a2048c567012220743e088a302fa4acc4504091a50e0fac1fd867b0ace0234043807d011602243ea880d0d2a14c44a1832f0ace0a1c91e8f431dc638e481383bb07720244275922c87f70fac06680870056022443d826107f621ac197867b250e02240be8ec11e720d2c201483f901a45cc93343fb9f5220fa1f5d2c506f63af41f583fb10d64a2441f867b1c0a21ea7d7c33f0ece205c34a43fb87463ebc20092171f760fec420928f0ac6228a947c675257d0fee01583faa42f00ac947929107f7485c66983faa52319ec948863b256e4afc968c5690ac6246a95bc67b10b221244308607219a165440687d90b4a135495f52918746021c00c808b0056093c170528f9f5e10041d18fbb8c721b027d7c3a31ee7021c04582df05b218e47414f418a7a145a795c5a71da31f743b24e058ac64afa6b8c329067d0fee1d18087011207121f5c37b1d7a0fac1fd88909ab7021c04481290389256e1d2808701123eba1fdc67b046e0ca41fd833c925322a495b92670ece1acc2af88a290ab39fc0ce8dda8ee30ef487444038ee20e121fec67b0cee22ba1f5d28706f63af494482a7258a0fac1ff815f080621541438e0507fa4a4242ac0cd0056098404580891e6e3d041388d5a88074a24106885487fb22dc430867b07fa00640158403125215a495f485587e60ffc066802b04c235c4768895b10a93b4645485671d0308dc70cd12d24c5215615380190056092404582371da10fae1bd8ebd25120fac70c895b1f7621540be894d1146159c96648558116210442a867b06224afc2bd8f7292b70a1c4ad4e27901a45cc9314e19854e00640158e191f76381412492909c33033415380c1010e022c0448e03251e3cac157831f1e8138160438089055a0aa47024d71854e00640158249019a0984043808b108208dc9488ed10702389c1558fc287d70dec75e928907d6210433d823724c60fee3b3881721990fae74083fb250e4b4470c82a7003200ac12483fb07d6033413081591ae2228a968c2a7003200ac124817d046e4a42967c28718d54b3633d92be8ee3) (ReplayFast.packedGroup 6 0x4d740ae80e9007601c4037806d0a0a07cc39a87151e9a09c47868edc9e9b01c40368eed1e1b040c08f4c29a6c611cc0ae935d09ba123c2468f0d02064c646144f0d80e201ac3a8806d1e163d347864c2981d200ec0e68c289e9b1a9499f44dd82ba06649ae84891e9a13727a8c07100d61d446544f4d81a2008c0c844dd83360664038806b0ea2030c03780171c163cec7a88f5d015a137465482711e994d9e2a0858ea6cb1414429536382ba047469ac06d00d6059a0dcc0d10186008c00b81b91a6a02aa9b0c26d1f8d30fe00b8c3ea6bf069c0718098a6bb01ac038935b1b8931de0208c76a6b703540688574a6b3198428c4f238082038c79153578b6e4d56335851ca6a70e344b8535180da01ac23a8d4aa69f0abc04d534d8b3216da9a1c8130d2d4cfe9a18ca9a61a10062008ca8a66b0ed490f531f8742064280ac76706853a9633c86949d1f05542c44dc78d2645d419f4d9b80e23a3c23f8dc682bb366c23f815c8f6b09041a1821b9da216b20aec21b02ba1ed46cd9015091a01c47529078a02b1b4480a847f00e24c3485ac48d20a1405623f896384e2258a6e3c48d20f1366e3da815d043601c40358025103e3a3c6cd8dc312c6371c2428dbb267e35cc75286d1261a3ad61358d989b373a3c038806b103e009423d8dcd08ea36f499f8d751d4a01bc0358d850da24c341358d9a9d4b05542c74e8f80e201ac6d3847b1b5134d61cf818e9a4f034c061831e8f6b15040aecd27043614543da847f00d60574698c4751b490576693815d0435349e3da847f01aa03440358d270ae6372a3dacd35043634c43da807102ba405a69bc3a710f934d610d8d3100e201ac0ae8da69a63035406880711a4e15b485947b58a0a0e344b887b5043534be329833e9a4f14141c68d2712e11ed63da8d278a6624ca3dac51512c601c403580251b8614a499f826d0f69258e038806f266a40523dac48d1fc114a6246848f2169086e239807100de01ac013801704363a646998d31091e3ad429484550b6a349a294c505043601c40358d33091e3ad4752848d1d621a943da8971091234c40378e99089a24cc29489629a4f09b474747b58436349a294c6790d22203440587d90f6a14a413685a89a4f01c40358d33091a1504758421b88fe349a10cc21b0432196a693c06b1a5e34dc693816308f634d269bc06b00da07b40b4854100d64c7c69b534b8f3e47dc2ea91fb001204ca9a4c5990b714c469888d88a68f218c0f788f4a68b18ac31485990b794d0e06980c30c5618e418f53418b26169299fc5b519a517b68b983428bd317b432f85e8a5fb16d497e4f23834e3082705ce0b1e46068470d4e0b834e066c705533d8c7602a4273522d83a248b299dc80d267345cc19e5333847a498a41fc83f0d2d4cc63ec88a89843308404c5321a02e369a6b3c5731acd354e038806d00d6354c23e8d4c871b151c1c64eab807e01d421b87910de134c60388d3108fe12247554d3180e201ac69984751a6144862af919aa02f11fc244906e9dbf1a2c1bb884292cf11fc23e8dd0920f01c40358dcb08fe42ca1c6d31f071a01bc0358017004a372c80c826d04ea42147f390bf06f2259c127438d80e201bc036838d0d9e45bc1bd931f20121aac83d8ef90d12405a1c6c9070d16034c068806f00da01ac1bc816f06d20dbc89083d9071a0c92483c07100d6005c0128edf120e12ac310861f049e4cc4999823d0186034c191807100da3f1c76990178a464c8263ac32918e9241e76f80d3018601c40358017004a405c127890708f612346b9826b06463662483d01711c2241c44c890b0afa0ca411e833d266f45cc991c78326130c541f4501780e201ac4b387f5113209644868689260d259e30d93090a0a259a767c5231d9d3b7e34780d3018601c4037806d00d6005c0128edf095618841278323202e4cdc6a08d7d0a464c8a99bd01709da4cd4037806d01da4cdc76785230a721ef497d533780de01b413b803d1db201d429186f50f7a14e280bc07100de01ac6c18fb19f6209dc7fa4edfa66a0354068807100de3b7c2b690169dbf0354068806f00da23fc291856d1dbd4cd6038806f00d611ec2468d82986f30dc19e53098c36188498453339126096418a88ec91270c544495331915609644bb532f84d609b46cd532da3124cae768833ca653105421a532787560dca992c6f10f2210d24b3c8a504b2259a6a8c07100da01ac6e58d510a463712991c31511c94c8649d825911394c7e06a80d10ae5407680e90bb0b86431298ec0d501a601c40378689263719142f64cf98d6233e298cc3df26194c5e1da9169262b0f8c989c78b106d4c461358d9ea34b0e9c8d2530fa2e60cfa986c0d301860c8a985c27104da3f02984c89904b22432983c07100de4c062cc85eaa5fb005c012824ea5f71bd43cf847f2611332e0e78ccaa5f319ac337822ea5ef0e7c1ca52f5803e009c016803321b6146a3d3c4eb099212e421a87930f4d4bce27c846aa5e3176491744b5819212d2977c41d097d4bb61148260a5d702ac973c3a10d814b8e2158670a5c30bb412d52df822a04fa96cc0f500f54b5e40187e90c5d4b4e3f487c6a5a31f843af51a9873a46a2967c06f04c600ac06e52b7901a4a563ec85a499eb1ac467a52918cee1a42944c6d1227148f628f850d08a9485e34586270d4d))))) (q (q (q (ReplayFast.packedGroup 6 0x4ea622388b6a74f17ec8c253a586da04460ef811103214e8e99d86968ec71d8c6b853a187561b129cfc80d0d254dce9b98bf2a73b1f5436f880d22aa34bc34953918c3616649c8534d8c364d329cac61b27294e6e33e86c2a72b3b7c9ca53998b2a3d9a9cbd11f0c9a09ac2e3539584c217a29c9c3d106d94e4634485e4a71f116c85d538da2aa0d0a9c5c75f06791fd60ff837b081517b62f6880c8a5314a43fa53899ae24e1e8d983e88e7b183c39e5211a42236a269ecd3d02dd4e1688f8b1ea7070c641715381985e0f9a9bfcce922c2498a9bec45b0b894dee1d98b24a6f3087c2de53778bde179c30f9134a6eb15242c353738c0e21f29b8c05f09cd4dbe31987e910661b129b6c45126d7091c2de533f8d020ed499f536984620d0a9b2c7d5101a4a0a9b1c5fb0c094a461d9923499cb17ec3198ce525214d861798322a6bf20343484845804e21129aecce50c654d4630485a4a69f089417d82a4a67f096436d532d83ae083a98cc659067d4bf62ca90aea5f719d467152f38a62338a975c5f3265932f635892ea8beb038c65e41b98bea06e2970c0ed25f51e9e20b87a68bb713e42ed471981da1c62588c66d162131de0828c768087010c9a74c7981ce31e2666c04119994b76285855ca5b3157c2ac4ca781ce329a414c2ef1051208601c88209acf089c6b3470183c61c02962c1e303214aee020935ea56f0be48884c6b86f631aa88fc5f32311324e1da9168991707a460b419380ca064a262c0fd09893206366911e8de702040428c8b010632043798c92a3771ac40ca80312376036498181e1017d4a2e0f18ca888fb173423e5231809a4b6245ac2fb1169489e35892c4a34f107428e50e78caa156a85ac081010633a27d8c4fb05fe03727cec4f719ad3e4608e851c9f1b08741304f7ba1ea0ad27bac33106d53d9e11e92ba9ebb1aec7a8c5170cc21aaa7a6c67f0d853c9633086a69dbb46bc70ec7f90c99386e2fc82392311383e17a82669b3700bc00d824e96230e541cd839f1621359e1ab82649aa708741324d4f8cda17aa6a5c0bd08c1351e337836e9a8701448d34d3d821205c269dc21725c122964528e1d1e4934de07f8588903f1a342cc85e48a5314a440f4d2781fa0c8a3fac5290fea3732294c47f0a51345e30b8615173933162f986090c0e2e8265ac5ad1287250c3264ca98232463a61fc0f51989093610f824c936f078c4c049998ce210844b8c5a10069181633a86050d850f761ee83db073a44fa499c5d125e5214e11289b690733ec413893608e0313cc2b84641846e08f44cc463f8c7e036c32046db8d8a20c43b587e506a2195c2e3447d8cbe1994335822908b30bd413143c580b202aa1c5c081020e07448e241b98cee164c95b869282bb0ca488140278e0201b403584590db60f14013847f02c634f2013c3c508fe057422c806d00d6009c68b81a703da06e42a0811d038e4d92013c06b08b201b42a0852d0e161b6c1e2815d08e620e423e8d530a0a1a9499f89711a8a009c1c58853035221f69458696804f354c035806d00de35042398027002e11542da826b1a7d0e2e035845900da11cc36d85411aa61a94385933f1a8a1414054831110f906e622c83c5037210bc23c935083731b6c2a0816300da01ac22c83c508fe34f46a5806b08b201b40378d410db60f140ae84ed1aa6141407892fd1a7e011c10989331a8a0ba461f8d1703720e2c69d83a70336214a61fc50502ba069c1578d3726c924ce35f806d00d61c2c654438b8716030c036806b00c2005c0dc80af015634ec26d81bd020a353c69e8419039647121c5c0d300da01ac012808300fe02046a18d171a760b1c1c5829c907311fc9a84527836a02b226ec6c321ce1a5222cc70109ba1164035806f01aa03446c385410ae51166380854108b21c0436d816309ba01ac06a80d11acd11661e285051266149c1e2815d0e0211f42968505071a25c434888170f1620e407881cd0206018465a8459187e0c540fb4cb5871a25c417890e8987f03c40e684ed08b21b840fb834b07c530a601380d52605307e0e3819092c74a943a9923088b31cd439891eb0f1a11640994907834e1cce0718732914b069c0cd8e0e8e030f1423d87008fff1e143a7c80f25051c0606a80d10aea241a36dd36309ba01ac1e2847d1b3601bc0368dab0b0614141c689710db622941b483ab21d11b6e1c6897100d601b46a3806f1afe0d2c87444dd88fe0f12218c06d02d90f16038935d078a405c9ae8071078a10c4247907c886301c41e2935d00de400c00b802504da47447e943c5878a4d74038843109ba42d426e896326b913760b183c488630ffc986440f837a1b021e2d35d02ba01c426e8f8318523dec1e28d2705a63d421e2c07100de3dbc01d8e1b01c20f1420786fd012e0a9c61f826d1ecd103e1e2807100da3b24081803b183d0f160388e1b00da3b24081806f1ede00ec06980d10186008c0cc8e0b031e0dfc2188f8d03aa0bc41a58cb50e4209b40e48f67078a0f7c18d82a70576103c7ba4431804603440c7837f01a6030c03883f1244e3dd496e840f80de01c47b7821705da038403f847300c2009c00b92a50e9e1d4c36d870104da1ffc13a8f67098e10c47ce840f1f2130a69ae84dd00e201bc1388f6e89bb4d74038806f00da13746148f4d039a3b741388eec9e9b) (q (ReplayFast.packedGroup 6 0x12bc5f68c0717364e3e5df856117b2300e285910697372fb431b8b9b13f6158c9a68c0326e71f54417939a973718dc9a6914507424b9c31f8b9b2663145ca32869f0b6d2e6e9a68c030cd616dc5ec8621271e2e5225dd3a309764dcc217841d09861114998855f274e1b7c3ed867527c233cc454853517354f86303861317354cc65348bf3171a181c29a93310d2d4dce9d184bb294234bca5084af0a12528c9f09372a947208c3e48df8a943157c5348bf30482181c5e88679240151661899239848231d225dd3a3097648e4a2c53a78a0a291291cc637089a0e749d3851d0a2e0474296923928cb113428e8637185219b42ce842b28ee4c0c08580d928f206429d3c637089a0e746149145011a12bc28486610cd619bc28685bd0b6e4c0c40d85f101b6036427a817311664de4273947b036e0e4c86d851f0756087429685ef0d2e20349d387c30abe156a25dd3a309765166261949f0852107469752398b7a48e42db44bb8c6e113425d9303085210ac28e85170b7a16dc08e852d247308c42f894a08977113431b84e709760324614808d28ca147428b811d00aa14b4a2c8cbd015604940db923900695196226863709ce0324347866b294616f29d1d4651f51480694190fb101a195c99c4fa994e22ffc12086071f520474900842f274548061208607240222a4329932aa747147c2968bd9274619e432b90faa8cb2fb4a5294650982130c5df80db006610a420e8561053e1b7c8d4915515ae0ca433d833f19c60474296851aa8cb18dca3293030066007c21582492509519631b8675089a036c064937909ce46a456b93f10cd61474a3294a780aa02aa9f8c329089a18dc94285b7046217c49f854a597da52942618bbf085210742b08d2ea94b113431b8bed0d1e139ca529303085210ac69785bd0ac6528c8bc89faa94b113431b868f01b603249bc94a3250a19ac2cc8d2f1806158c33b946513f5528e02b86d3197952862f68696a93f15942af8bb6a93b0eac374549b8ace157c4f954998252147a998d3311019525e2988535170551861209460a92b15942af8bb2a9270de47ba5491876a4992a47d48f0ac2157c5e0548f97de15945dc548d82521472a45cad1076a2d6aa44c4db0a3d521ea43855f28863012a43d44317f1521634685a10ce1520e5fa855f180152062858be4a8ff51fc5f7856313f951fe2af856713e951f64298392a8cf19ac3309466a8f7029c22784e6a8f302346858035083a139c0db851ca8ef44fc1ca82fd053d51d6569855f159551cea388b3f0ac22d4aa38c55f0aca2cf2a37c6591bf151b65dd856117d151ae32c8f90a8d327042af89c2a7b7145c28e852d023a1a549ed880ca8cf097c2f7530f8d2a1474406811d261d51961d085170a3a14b408e81b70d2a44fc4068327261d518e1d583969a5f1b7c8aa85170a3a14b408e8d2f19c5518636f8f91a2aa1f6c1a08f910b55517e21791fea8bb43e4348545b823a35c2a2cc65f0ce64a1434a82310bd93e462178f90a8af0cc41e78392a8ab51544f2856513f951562b485671781514e4638c04a8a3151428c544ba89615942b389dea89f513459f8569138551362b285671379512e5dd856913ed26663468998a89307bc34d544780be016c28e5445876a443aa21c8c72362487aa20c6b106621a2c3385379a6f20a7aa1fc6630bd550f61ba8f74a877157c88146e98dd21a4aa1cc62f23624a5aa1bc331073550d61da8c74a3ff47fc815540b8612502aa19c8c723624e6aa18c23d18e950be897902aa85b08140e353798b3a4de2a12c767284950ae13085eaa8531f6c3c24d0f865220146875427a2aa5096329833ca847036c019829ea8432ae498b8b42a83f05cc1cb541d81ee02aa7dbc2591f6d32660c88c99072d506619891a9078e1a2c1bb885306d5180622d86010a66506434a541b8f7e202aa0cc8130fce171292bc5930cee495aa0bc3290d0a196a9edd173235e4f6c19f54159da20d0aa09c33128231a341b7540f811e0ae2a06c24127d34fa486e533b84820ca499d8694a5cf1ac4973540b83da0fa2a04d1b50d89501e120940586520cf2971c42925c5405680a86b2a807200c3f488c6a23b44743595401873a0cc41e38394a7ff009c44c53fd80ae02b29fdc1ef18394fe61da8c1ca7ef3b441a04763876a1d8a9fac23105c145d68ba8690a7e708c419e51cb8d620cc48e553f1a6764a0a60dcc1b106d32660c88c98a2070ca42859102a7df075c0ed8396a7db0cc41e88392a7d7165489785a6a7d30ca499d52d78b2a4b5a9f3c6890bdd4f960649302a7c7499c19f832915114f865f6853117a14f7e0be89d0a7bb17b434a53db8cae18d29ecc08d21b6145c28c841d024a00d29d3d3a717ed4f5e2f88690a7ab19fc8cd53d381b20f6a9e8c6070c122e8a685c44f1a154f3e1d1917ca79b1fb43ed902a9d3714b474d53cb8a6a14cc5ec53c9804e244a470c02711c14f1e9a285bea5e719e497953c585e60a929e1c02f00620a9406d9302a75f035c06c93aea7830bf40f083d899d305cc67453bf87560d429dec6cd0d814eee0fd80dca77304740b981c4a76f1f2441a86c2a76b458463d515b87664a0c8ad8c7aa767499c8ba9282a1cf4b4c2ad50af903a42bc3e090e6a76308b410f85b8a75f0a949d6c03326051d3e2fd939b0e9e20c29d5d1630d89) (ReplayFast.packedGroup 6 0x2b5a7d7cfaf089a11245df8b950ac2184c9e5887c9f5f453c5df85610d664bec9b28d2f0ece14b42f8866b0a3e16ec6fcc11d26d130a62f585e70ae313e489a42218742023411084f30e0215c4533c0d703d2455a302c6372751155631b92e688570eac98c4221985208846fc84c30066007c2a393d8844310ac2aa83a1044218145358a670a06292a533c4af0c6e1134a3285b70be24a0c40691af118e299c28288b7147918162578ec0885715548a283a1044212bc21586051bf2130427a9391153e3ebc2b28803103a1fa487288c7159a417634086c29f5f50cc5da4df987421ac431b844d28ca1b042db869f0a2e147c27381b722b92a7e2af8df88c0b08842aa842b074212bc54f88030d661fa437587671bf24404302862f0986164432b8429083a147408e834104620aa42dd85f10c9937e640e87c110061fa496c8df902e61954328863523360a14a314a9f985215942af86050986523c5598033003e10a420e867506524f6428e852d023a3eba302c3a128ca18dc22685b70be212bc30294a528662fe428288b7171d18165688abd0a621812215c4af284610ac98c83ab079e2a7c82e91a7900620743f494a2a0bb157c8a29391095e510c5ab8c5586260c7482e442ba8460cc41d086b10da61b0431b84c10986036c019842908560a7c33883930ce60eac9ed919a8aab0e8411084af28a6508c62a8a1314c6469c52c850b071e15528d3ca630d6215845268637294a45f45394c558442514ca118c55103a1f0487286b30ece200c3f483a1095e4e541949439234d521e91b851ca8730ca431b844d28ca4fcc2de5395a95e2b2262ac22128a630a48a283a10d6212bc62a917d0c6e130426180db09ea00cc00f939527b2150ca1c947b976251e62808b86a8731584a198bbca7e32b242b08ab498ab08dc62a53d78446092262ac22128a6508c62a8bef159219d4194833d0ece205c94186950c2614b45c3812921bd3156110945328460e8404684af0ac251e41d58c5509822e9c06d850b22ae0e3c0b9855c98ab0884a299423074212bc31b93d728ca4a149f88bdb0a160e3c2ae817328f631529ebc44d0c6e12bc56c8675286650e494b8ad50b2220c49d485b7101e433c9eb54798ac251e4a478ab50cea0ca4a5554798c6e1134a3c8599275216dc2f8948706521a04a55c6c526734ce4417548795b2433c8c25479a886521c56a93f10b2250e2a11d1a928f21304a1184c2a94b4fc4a32c66b28c951e62268637185250048d4818d26f2036c14d9303085251e2a29c3a10d6212bca528a63145e52b42618a4d085210ac2b08803103a514c3f490e50f825104a5554ad8c6e113436086d3269a50cc53754a5874212bca528803103a1fa487287c1295a2d4ca57c633294218bc14283ab0caa0e5c0b9855aa95b12bca5288030fd220743e090e50742514ca5694ab8c66528414283ab2955514e35987670d621b4ca2986c1065218dc8d3c33f0986047421491a6a95b12bc98c94a987565282a29c8030fd21ac425786d30d8218dc2618429083a34bca2991cb15b152961d086b1095e4f6ca568313295e52941da94a8a94b52941f154af86264514a5793198d160cc41d09318a95f12bc1d583cf07c62a7c3c18781272246bc87288c724ca2f5a15ac3a10eb21e141f183e9075607b41c981c7050a023c15a54ada8e618dc226934d28662d7aa55c39702e60ed456492dd157d52a65648561156a18dc226934d28662b52a4cc547293152963c18781235e528e87294a18c5e193c362549386260e843ac878521960ae4142808f0726071c1d581ed07cd4f6e61484af0da61b0431b948f0982130ca39867501b6032427a8033003e10a420e8313015e0c849ec851d27b6392c296811d055a4f7295ac6df100645543168341056e023c95a546f8a9e448a9d1c23728094e3e33d8ce2a6631e0c1f453198726214ca49515d8cd619bc214881b098618dc2de51318d9e33d265ac44d0892140c2828b769807181c26cc675240112ee2b3856513c5088625782210976527c26c8503176d1366a51850b0a062eb225dd38f17d90886601844509b210bc25d8221095e32d48988505171944c62af94a30dbe195428587db17be297c12085aa996b10bc3588bed14e2301c5ff8b9504821824898856313f60e848be8b61062632d2601c4bb0442300c8ae851d0a2e4c642a38bfaa6330474257931923ce12bc2af94a30a1614145c153198abe29f460582410dbe20748aa87c128de0d028aec4af0cc2143498180db019245745fd8a6917e60904635832116b20c4c1258fcca2bb14242af94a2980712bc5f68bd922ba300c2b189faa2bb523425d8c070cc2143498180db019213d46358a7116c20c845fbc31320b90886110844d173710742614221a28a12bc5cd8221098213d4a4f915d17f64e445fb515d903a43943e090d517a24e449cd8be297a3140c5e4422197362f4431b822117f64d345fbd37317ed32f633e8835a1ca1b0a110cbd10442147408e881d0f821b7c8aa84af263237e2110c6371852451404684af0a121984335866f0a1a16f42db930301b6032427a937909ce015c05590db197a0e8410e8221072617bc0b981b70756156c28f87c90d3e20d490f8c0c97a318dc8a2855f29362fec1d092e7269a18fc998934d17ee19ac2db8bd10d3e18848ae8b8c9737))) (q (ReplayFast.packedGroup 6 0x14143d35471874251c4a9494fd283f157c3ea881d105e1f043f085950d92507c36147a7808a1e9a9dbc3150c1619329a8c7d507cf1e0c94f43cf87ce06dc1e781732a4a4d44a8493b714b554269a8855f036e549c3ea9319105e54c29a8c1b714ca2f34189867f2a4e1b0c98c882f106e0eaca8c87d4a2cb0eac98c8adc87cf0f3c0b983e722c92e3621785aa87cf0f9c5c6855f276e4664a8b4b8d94ae29a433f85950d8620bc3ec94992a0610bc9a88a3c87cf0f9c2af952a87cf0c4c0db9535171a0f9c340952f2a652e3612081292932540ca90842f171a19bc3049508aa6b1f544178c932a673d3455e93192a630eac364552d811e10bc25784e0a2cb459451593b714594596a96855f16b24594a97d499105e090421787d923e554b6a94952b903a1f0487685092a4154a68cc9164aa2f324c364842b141d4ede33f93b725650f9e2af83a10d8620bc41b91af0f16546c14285050af60f9c1d583b526320e4c553866f23cd45967a68b46879f45940db83cf14ca545c52d51678cfe45721e7c1b722ca5494a9383a12a4a0cc41bc9319227e0f3c14281292a06151c8b38321038a023c7bd855f179a2e24189852f2079549ea93915d29aa51d2a93c67f0d022b02a92cb4b16aa545e33f942f8abe45728b2c3a122ca0cc43458379263244fc1d5828502525264a818547038a10bc356808f0be2545c9d3902b285e1f5c2af90e524ca295a95ac24125694596a9183a122a607ec8b251639926458ca0255238cde5486094951f8a8e1462a8ec42f2931546e2ca8630aa2708f4a8952338d6248cca3b55198f1615ec1f35517848222a415b95158eba1f7a7bdc3131ef5544ea028ed124d55446120950fa65649aaa86d4fb07c549e6401859524f1542e8d9833eaa132fcc53495078b5a1f6ca4955058b2e1a1412c85c6aa071114a29550189ea4b8c98142dd80e20b72a7fc4270691180633c8600a9fb140c5a154fb8dd61e1aa7cc31514511ff63fe939aa9e319343fc94f10fed53de27984c0a9eb0c4432654f3895e10bc26f54f1a35e439440d54ef86261bb2a76c7c10aad53ae2a7837b224953a630b8a38a9cf01640e254e586f21ab2a71c359072553860aa86aaa2a744fc8a98394a9bf19f45c054dd86261932a6dc315207953663df87f6a9af0c4418a8a2ea9ab0c3c98b54d38c7e410a8dec7f90fee46bc87286c30d92193c8de54d18d024572a67c4f3097d53361818260a9970ca48af54c98b3216ea8e4c5992391531e3598767067a194c67144518c6e029c22884e6a98b0c4415946db8d021b6aa61c3290cf60d42533c0cb14cd5306043808d09c518062cb8600a97f022401094aca97b521c1c954bb8112032c06683db295952e6044802b28ed52de09494b5a2ce490c0e254b38b2e18c2a58c67b19e5503ea0784e6a95f145c35d916aa95b0e541cb808b290d52ae044808b072d52a61d09487006a0634a3b54a594d64acc53054a386260ad2a50c57d1f1d521e19b8339006951ee10181c701ea05a2a32c713258d518e2b2855f1565510e5388b6121830c4c1f14d2f85e60a7a65ac81d0f8243ba0dbc56b036d2a7e2598a9e98ab12cc76042218a8e0dec35741b7844206dc65a8d2f18aa159440e90e51e9a11242828b7a98ab11242268c549a5f157c1d08803103a1fa487287c128c532d61108cb5036d31562828b6e9037165c8de921e8443088469781b707421ac4a21881b0cfe1b0c41787d50aca523c62a86bb0a0a15e45b78543181e18fc8604c55949645f49a68b3d0c7e315240dc5031749088669781b70442157c1d08803103a1fa487287c1229e206ca31c6c30d92193ca0fc651075618c48768285283d2f1630d86ac9037157c40e90e527361f04359876707423ebc87681730a0a140c5bb8bc9178a206ca10c6cf181d206e5e48a53178a2d0c2cc861b062616eca108331103534be0db94431a5e19d494b882f10621f5440785650d2a14c45d254538252151428f4d2f8abe0e84359881d22ee1d9c3e083ab1a5d50b6094942c9a5f157c6978faf0cde164487654438442453a7d7c5090cb2521a2c8c173072906de7d78591036e1134224947aa87b198428886a6836f06dca4c8beea873298c1898bcb272b19fc98c83ab19cb4c5436241b794c619d49ca8b53036e200c35987e90ece50e45648329246e3392a1cd1a9050a214c3188bbd0b2e1a345f541b78442298c8a7939528e619d45d881b7159204a4672c3290a3e14b434a880d099f45cca1141b7a80246a41428853177a198434685170a3a18fc5f5852d036e339426984cf1cc52ef61e3943c8b2316442268faf27520e845de844d0ac2523c5268ba727b619fca3986c3283220bc9f89433a2e64e8aa11c237067916467d793a90442453c1d08591177b200c40e87e921ca1f045de8f4d174d2ef625990fd294218bc14283ab0caa0e5c0b990ee8b231584a478ba70cfe142c361882f106245cc9ed947328322ad419487ef0b22165c5de861b27e616ea9edcba70cfe1b0c41b878b149a0c4c1f1931707564c6455a46138c264f6694c9282a20312cc2b091011006207414287e921ca52a41c953a98cea4a64866539586264bee30a9157a3da4a0a7d7c22117da3ebc6038bd90cfe455c5b086cf0aaa2efc2b0915d906a20728abcbd90cfe453c5df8561103a4394649919b0856) (q (ReplayFast.packedGroup 6 0x487a0dbc1b7079e0ad43068c0112de2924a368bd50a66253a524c1b7056a0f3c3068c0109bb19d426e494faa062e42306c94f056a06dc4b7855f14922b2c8d488530c1a2f345de85310d1a4d8c5f84a498c1a25bc15a81b70cf6157c5e6853109b9253e30682b5036e253c30682b5036e25bc2af8b5514ca2f3433a85310d2a203c09494a292df4a3c306494f86620c9c337896f292a51d42af8d0b0cf6254c4a78bcd290e14c421f930e92df4bcc560832914924e3a4b5c11d0a311cf604781c68c1b06dc15a83cf0c1a0cc456f948329a1183615a83cf036e0e845fa94830b222f822d5d1b507c50ad61e782b50cde0c9c19b8339066216ac52c8c0714e22b5c120833d0ece205c33d896f12d64fa4349852d0c1a146428b873d1729296615a866f0ca230dc2ca85ab056a0cc474d8a1314c6343c2858a589d37090433a9394986f0f3c2d582b514e60cc456c8abd8d0230da2d5c2b50cde16ac328c52d1a0116ae2d582b50662194455e855f159e50345344abd856a16ac3288331064e1acc3b3833d04824d0a328c5ab056a19bc1e78a7d17f6157c3284a498a5a4cac28c473d825a10ec01a45ab8e7a0ad419883270cde16ac55e8a4925692af652b85311d3516ae2ca94610abe4af42d594190a622af27c8c62f25a6156239ec3cf0b2a0ad4198873d14362984343943b14d51cf61e78595056a0ce419b83270cde09047c886df0abe25844ae948f1a1600d421f948c856b0ad439e8fa88f6f15845df473d8e7a1eda61bc24129f91ede15a83cf14e609045f78bdb0a161edc56c8687186d1ede15a83cf0f6e29cc12091a910a62ef43468c050be64624906939a986f165461b47b7856a1edc7d4c3cf180e06dc7d44cb58ac232d2a3ec561265704748af47b78e7a1eda601c66b0a1a30a24b8c59f12e11ede15a83cf17de29cc1208b6317b6142c33f910917820c4ca9486c28b23142c41193d50f920eac2c885568a571edc29542b587420ad4601855f265614c4a3e8a5f0cea529254fc60727b1292629a8531074228eca818a9f14915296120919b0dbe208c1d591550f920e5419e81730cb2155aa3ec2b5265614d4298852d1806157ca3e83a11476514c0949503296e146452481730a1232d2a3ec52d04821b7c8aa87db068647cca35c11d28f94d0e9c78a18a677507c95952338a3206cc919532b98060ad495ac6750abe338a876d3430b4d3a6e33a8e9b0e7b19d439e4e9b94d24cec5674c03856a19d46018a690e7b165439e4c038482300c15a45ab848230dc28482410cf60ca419e87650ece1f7440b85ab1d361a525c6d32b23e5194612086df0fb645541a1833d023a195c5c6851c856b0ad42af83cf07421b7c40e87c10ca20a1495a8173294a43b412085090caa51aa95ac7d5105e0e841ca83ab27aa1b1c5308653256951f6217851e856b0ad41e78a6b17f62f4c2ca82412a3a2b448d4828510a62ef43468bf928fa4e6aa8ec67f29fb1654194905d105e20c4a7e8804856b0f3c535824102520ad295ec6790cf62af215ac3cf17f629ac5ad830f056a1f6c95e55098be2179aa38c60b28e151f68d88630a6871f749a154718faa20749f587f90fc21934154951aa79b4f34a8d46c98d921a5aa21c21712c70b9c4b14d0f8cf6343aa0cc24127294f6ea1386dea72b181c87cc6910d9343e493544cfa9da1d7a1e7c6c9079e06dc9ca941915a60ca45368bd50d0e1b0c267882ea72b0f3c0db86c916ba4f6c56986c9079e06dc5368313272a2f529edc6c9079e06dc5ae94d514d91b2621583cf0d9229c45b0824117b219fc8b18ad726320eac36388370f16510a91cc33128fa3dd2881c60b062a250c9354c37865230da364c6c9283216541e7923922060f3c36494190b2a54ac55f832904820cf43b292598fba3d9a91cc59514c62f2c56482412a1220c482e510394b2496450951018cfe142c8f486c68d930f3c1d086c922060cc498c83ab220248e42b08a4d174e090433f86c7105e1f64a8e91f2a4731b241e7910326320eac9ed9238a87350a41f153db879e50e2880c81d21ca54949ea9101174d48e6a399526a2071b241e78595220648e45318a4d14b2284c2b083b527a948e61e785950d92440c1208313247251c42b093daa8e3447496b84b31569440ea3991028d930f3c2ca947126320eaca9686c914b219fc363882f0fb23d9a364c241062654a4364552d945e2d24a95c2410cfe4592a93d3d5169151c62ca95272a56298c52c8a130a16324ca388830aa570c4c120952919263d3455f55298b2a20bc3ec8757235e47cc15c952d0c5d48e656495192471549e5a98b491532496633f850b24b1440e5a98b49153219fc8815525a4ca2f2aa8cc3b51591313e0468c4eaa2f1f6c88f5509865251c4a7ec5091f210f3e21583cea8e30ca434387eea83f05cc0e052598652496482e51658c162eb636187a7a41a49aa215cc6b0cc254821e7c1b7079e10aca4a87a7175a507c1d087d5153e20bc5ef8c9322ca4992a0fcba90cfe466c1d583b526322ada5d6cbcd0cfe466c1d583b526322b2a3d3cb65168231545aa442b879e51c421587a68ca3157c1c9913f075605cc8cd865121d910ae2af83a1283e1f544178c930a062eb455c842b24c91e9e1e794712a6a1594a4f8ba514961654120867f06261b0c41787d90eae46bc8f982b90c5e) (ReplayFast.packedGroup 6 0x552a8dfc6b1237d438e34590e29a0f341c21e9145017d1b8603286e089631b44258534b80ca4d2a663c489007e01d2404d2e108fe175440480110002331a916c08124594e1e9c39266aacf158436f556584620a1416c556387821a4aab0c2f92435542ea859506aabf0b8c170831705494e0e04f9382aabb0ecc672555b810e0234272555982760dbaa5fc3a10112022c06580cd192e52faaabc0f5015d55562cd84430b6d554e336865f06d94d0e33a93428e6701040e78732aaa307a41ec554f8d1a17aaa5dd48729754bce2b292f2aa9b130c05f54bba1b652ec01a554b8b3a09142dc53b1a7620a92aa4c1d7231d551e19a918e89fb15ac27e554581b2130405f5543806a0634a565327a64e1ba2aa0c1db22a54eae1d993ab24c554fe14382b2aa7b01ec0b452d1a5a218c2a99c32b2a6554ee22684e6a9fb08dca7e55398aca3862a9bc4430a1a1472a96d52d162a1584584552d8abe15945835025850a31ea7dec089011644fa722c6bd038d38f6046952c9c5338a48128e45055a3f2a714ce2905520abc71e4e299c520aac7de5535876a0ecc503553387660e12927d24f017d4a8636092a103850a76179829caa63017c2db4c79808a31e2a97c1e1231d336e0178cdaaa5b107401a552b8986166c20e85bcaa53040c099552785fa0a928dfc033005e463c8df80d92a4b4c0c05f44bf885212faa91c5410a3d547633585bca68719fc9a155158602098a1a9c68106a5541e1d983e4a9fb43048d99262a977516409283a12973063408d814b03812a863468ff90ce12a3e5478aa0a96f0ecc53f53b58fc218c2985d3b51ade4c2c7d654a9846e09faa49c23724c5045608a8670a173259c85c4ff986663fe252fc06f01a6297a9dad49327693fe619a80349b0f52a47fc827d1b0d52a613982751b395296181826295432bd41de8aa0a9470ecc363927b070d524e13b826b1afd51866d6945fa08209c48055459a1b600d40928518a877071c0e281fb231d50a605484e2a83319bc1b548d78766235aa06c2070b114f9e833903d07c23e1a9ddc3b307054ed67f8930b1b252a3e1da83b3151d4e563b58830821b04340878670a6c7153c3534a498cea292298cc61b0d1217aa987c20327754b4e0ed83d8a52b286c7f882751b2548061bc836aa3e7498c1d993b4a2f70cac1948a869c4f389c941514984b245228acc315262d30de1d9921e975b15849ea4a5f80da03441ec8368943709cc13e8d7e911314142818b6e87a30c5437643cb8a82145a1e4c3c9079508b6050852d22b2028429681b71112286c11693e10cea164452f422d814214b41e88a1b036e2224198822d16d64f44094851f085e29f412095069437028450d8595014214b41e881b711122eb41168a61148e19fc30486c3090a4a54417422d836e0cc4366822c975b2eb40db80a10a5a22241e8833107420c4c8bd8241186e2e14a948f4ca2f7028429681b70d9a1a2c98c86a704820eac2f883e3285249aa5d6c0a107a206dc296888922f608f459c8b510c1219fc5d6517b814214b40db86cd0d164c643538241075617c4a87926b0ca61f5c87286c49a170c4c1f48abd83da163a533c4f709550f46050852d036e0f444448a671436297e522853314bd299e050852d07a206dc4448a1b0cea4f842c84a1b8cea14b4303812928be147a4b5c67911fd0f46050852d1a16299c2ca83d1146e286c1da83290d021b144179173100a0cfc284896a87a3299c29681b707420f444448abd154230dc5584d0b814214b40db83a10d624ef41038d0a8437086c19e40a1836e02842a09159836e3f563689158931316547ea40a19312028498781290a3e10bc34b880d17e31f6411e85ac9313181c0504889888a45c428f850d11121aec27384df03761d042c448898b1e161c0dd874109c11646120920083fb0a1496940a197e20cc40fe83a1014216445f88331014207f498783a1131204a428f842f23e61f743ed880322f6158452a9493168914ae330851681432fc419883a1297207f498781b70252540c10385190a3e07040e388890a121434227818b014252a42c48575232213eca33862300f605a4294812f0a562e12685c6bb0b1d2fc698781fd06fa342c5f8857509f64222685c1b71a161622919c50d242f10fc28b4d0b840e06da1e8c3a10cde145c8b88d0b087e4f24a5d948683fb548c0db86cd261e07f4116c58f036e0e8435893bd0c7a4c641e886cd0d161aac1ac93630aea13ec91986cd0cd608b490b919127cd4d8e2c381b6845b1b3422293750a3e46440a984a683fb06dc36683a10d624ef4987863d03fa161c0c5857501b613ec27b83db0b1e0e4c0d98853053e146428f822d088a50f49f38626a68719f45f2530f8a8206da533cae316d60ed453352d3895e18d295ec0c7018a0f6a8f4c24114f516465fd8be70b222f224c4d1e9048229842c88a6a9113262447a8889186e244a533ca7d15c651645b541fd836e0e848a98a6703fa163295ac2070b1d47a611c8a54a37b1654317519989ea313a8bdcb5b292629aa17bc2f707b53ea61da83e29d3747b434b4c378c120c4c8de864c8b2315842c84bf18742062c5334bd5a9da2072295c67f0a561b0a52cd5150571292633f8681158d25be98986c4929f1a24366854922f5183633f850b23d21b0a1e7c6cd0a92163a15ac3b52332)))) (q (q (ReplayFast.packedGroup 6 0x17cc49049578be625944bc8c5512a524964b4898312ae315449255d786f6210aaeac3bd2335574e06680cf0c8e574a448c38111820ed444855d3819a00ac1348d8aaba3572cae18dd2a637033c066931aab9f06740f955cd811602244694d8d811602241cf839691a70e741cb4885810e022c16c860b12f2221414388d29ad7182c4bf4d1b9a3635ac1578d8cab97033c0658574ab930e046d855c786460b62ae2c4b312c1570e06780cd0c8957062a189548bdb183c11e85ed25050cee0198031067556fe31b85b6a6ab11349aa9284ab7b15a43ea545da8ba40aaaddd5bb162a159c4d955bb8ac6157c4da4e2589ce138c21784af1c4951a6a3485670ac62d4aadcc44509cd56de10281292349527e2b2856913691edea4f87b717d94dae31c845326d556d617080f9015956ce2ce82452509526ea4d89fb0ac62fb2ad8c44d267956be1d9896f2a0d56b62b387d4ab57052c1b655a9a5fe179a09ac103026939e633d8e79280929b611e823714d9569e32b833c98e331c41f755a58f1e10e28dbd1b70b49568e3cc878eab430754a94559f81da331aab1c67b2ac5567607a84aaa1cf1a341b94f919f2212cc87e865521cd3e4625985611f210e26195828707111e9e3d386c4ab3708f47135599a0163bec1a5906aa953314ca5455978f7e1d7a0aec59502b91f3618487ccab2b10a4981410d821a00d2ac8c6710bde08a4ac8559385320e62632c01d18c95646180836104c1563e2cc958d8c6e11342db55758c7216e2ab0c44d0a2d4c4627d956093333fe44cc4fb584b255d26bccfb5262235e27dacfb504e209b47e74fb59f6a09dc7fd4d4d80c601940348d4c9b1309e41358d88ab1713b482a5589806600ac012801d074252f22c8c6750b21312608181cd1891555e0269556ab0f549420e80beab0b017428b5583877a0cbc1c152b98a164ae2abfc67b2199506631b85bea627418c2e18ffe95e31984a0c4a9d95e20ef454e50d9843a0d9c8ee4e8785fe0a923b6d0d9075a1db2742ce851fb64104135900a9d0b3a1413c826f1fe13a167e082731f591a6e989869a9cf739ec6f44e7d9bda39f40ce8e869cf73a140ce8e7aaadf1854ab7557b847a08dc50a53d780a24f5aab7c60b0bfe3022420c84101b955b601e8074a9d300b422a54a1820e04ca669c22319a5517e45880dca7bb0e940e15223839a488a9a3c2250ba6098a761c1cf1d854c568dd8708a5d732ac0b752c785e21e3294bc5230a6d49ce20c84ef08bd43ae01c8074a1ab19ec33c8aa4a0f71b442a081710b1605a428c83751f37079c96f4f13865e0e1276bd3f711513b2e801834b20c51e5e3cb87029aa3014412782490c7216da656c6cd0b1d31ce0788c72991f528484e4a518b3249ca17dc22505f609823b0c0fd0ec113c627884230691293e90f8315262915be17c8caf0add11f623e92490b79257623d8c8e92771074a6749318606099a464c8c90c2a2952464d4e90bfe182c5288a4f181e112435d934c90c34a5c82e8ad89057462441587d9107b0eac3fc8860906b1b141d5956c83ff07fc1e681968bf717ec941482ba43e483488f423f847e498a3e7c375040a065a3e6c5950fba1fa4ab785a68e1f017c71e46f98d9a1524353457f80e64a54a2f44b9852e06da0c4c1d7031d027620c84ef00d202140e8870f258e0624904920f09724a940be809c8a4b08a413244698bb232b21f7c4ef083211721c6c3f907de1b0210cd2bb0df2064a0dcd57b0f05018611e92ea802b0054030852d09b9018600a838d2afd005600a84dd002a4d4c013807100d614c447f89310abe3b2c9b2401581aa03442b9801500c20e349e4807100da01ac00b8025094e11244bd824f047a3f8c2918ed6802b06e406a80d10ae60054030c38d128900569a9807100de01b403580610cfe0e346a890b320323c4c739883d00761494081816903da25742af857f0f9e1f343e190e50432435495992650832005423441b981aa03442b981b9071a20d44a288c9113a04746b8882b0ebd2326037806d12763e6c1d58373066223241d9837511c93e6e01388ff00e201ac8748ecb8be212aa49dc07100de01b483d900906d255cc1d590e921d6170c49d483581aa03442b98f9b01aa03442b993470cfe0e3408e81291d9622e46b888350ebd4d1e038806d27ba3be2765c38d01aa03442b9935302aa0dd49a38ecb1f414f76842852320f53e6e6a8867f26a604740378531203209b49ee4ecb928a0354068807100da15cc76585231f3556069899506aaff15149e4557d8aca1f52495c3a1072906e60dc84dd12554cae01388fe837324ac9a985310a5a24c42af81b912761a3444e832926564d62abdc76f2aed51460949450aaf3516c28d41b9804e23fc038806b0a5a129c01388ff085e11240dc8938aaef0cac1c25575865e0d42911c0e903e2488c03a492b871a009c489866126a615148b88503125555ce037806d0cda197c1b7465b8656196aab8d17306563ebc32d556faa3608c414282daaa9f01c4037806d0d1a553c3368372a6331664038806f263155b61848408a6a74ea49a953978b2620bc41888330fb21f943759396aad718e49aa85bcaad318541889156916f112445b47f58d9e1fd2970c4ed25c133060548cc084431b3c110536d8c764db2942c6372509010e0728042999b038c666554b8c72) (q (ReplayFast.packedGroup 6 0x57341de88de8637256c433856327a90a2e06780cd0c8a258445e80cd0196023404488f707b60ed4649909b1eb63af44174289aa7e0a1c9da875484d3159c9fd40918656542a03ec3b51c11000e04880cd0182000c13483dd00fa0c8c7b9407d851209a406080cd063609ec13e8063011a021c03e8019011600ac044824905163f047e48f2d1f8e388c7dc826306ba0d642778419090603842e08ed31f86117c0e882ef0dcd0f76144868b0be21af48cf43bb90aa39d21d7ce151e36068473f438ba1ca324a1b8c0cd01820c8c0ba428b819a030400c802b05150a2601080cb019e0304066884104d2006401583db05123634145c31b049205d2144d5cb04d2008406580cf018203344208275019a032c1ed808b01123fbc80888911e7d09a62f88edf04d20fac43583ba84d3032c06685f11dbe022c04495cd07ba198caeb417584ea09f413d8faa8007033c06680cb0042030404580890be2000c0ba895b074a09a446f81b708060e644208969121d09a6001817512b625d4048827b019a00ac13482630c16185c4bf89150c0a54e44974269812209d44c6817504d217c4487868d0c164c044bf426986fe018c06780cd01960084060808d010e022c0448841250e0fac8028e311e72400c7f68edb01c200e4277841905160a241c541758be2024413480210196033c06080cd02e909a647b8003131a024413e827500c60334060808d010e01f4045802b01120dc4a1b88df04d20c6c44682871fd6408c8108e37203e098c24184ef083203841d883af0b8247e2134c0cd01820c8c1d3826886e3000c06680cb0116022464b4269810e022c16f80e58c7235aa001c09104f609f413a80cd01820064045802b0112000c46f80e504d250dc0c2831b04923eac1ac8fc084d3024413a827b0006237c07280cf019a032c01080c10be205d6420837d064615fa072c0892802573445e83ab06521a041b84003931a024413d827d04ea000c066802b01ca098c6b5817504d2101c4468643aa7e1d648aa9262880f18e4944426991ee05e693191730f0647cc948838107c505d64ba8617122a1814281892e81cb219c04880e502f209a40ba80870116022479b8e2f033a06847b581551d2509a60468087011238d42038f3c82f3021c0448e331e7606740d08f6f02aa3a620bac091010e02242418175255638020bac28701c200e4ae2925a81cb018c046808700fa022c04490051c623ce48018fed01c200e40ba817909de1064144828b238902460728091110a17c4487868b229a17c44ab80cf019a190c13486498c6e5302134c02b019a098c49282691b15100e1988fbc87e7221c440887b18aa2322134c5c31b910616045808906620e62072c091110a17c4ae1881e812317c44b2809124aa0244072808b011217c40c283bb1b1a0e641f886490cc6210c4c34185a49a0242072c0cd0182006403d83230be253ac4874091910a17c404880e504d206121e9ce0b1cf509a61e983f3019a032c060801900f60f6c01580190492033413480cf29d6313445e888d130e08dc7db4185812203940c283d287e7021c045863912f10f4e06680cb07760f4a0c2c0e5012203340658087011602242f883db07ba19241ce8663130e574c42183f3255209cc42e8d1d1aba06746b240e58122033401585f104c20334065808b011225a41ee409d810e022c049cd1b012634641548d1c81270aac1568d6c81232214046808700fa022c04485f10122100c437883b117a263447b88af0ce64a1c46f8873075a357c6c78d1f1b6636546a48289050e0a2c07284ef08320744083809d18964714259872b01260612339c0cd011602241cb89210d7e19ca457c88511ee22f4066808b005602242f8898704d222bc46f839b072e19b435f83a10b72219c4b082310ac64472457c873075a170c6c0486f910a100c04885f110de22bc32488ee915f033401585990d1250aa437c8850806225c4578649819a033c324886f1b9122be06680cf0c9222bc1da8db8912f033c0668645272121ce04580891b2257246b0486f8b86574a339cf8d2691100e4c184030ce60eccae195cb214519ce20185f10ce6033c06680cb010e022c43986bb0d7a1b3416f85730c8a2fdc43748738be219cc060801900f6153c2ff86a70d122352201c5f10ce6024420188c08ce7022c04483971b1a1afc35e8b108807024444b85f10ce621cc47980cf019a022c32284029623030400c802b00f6153c12491288ce7225c19780c1010e022c31c82d905be08c41a686bd067a4d8c3af86730d121da41de8fb511dd260e048898311ed0246043808b2b9a024431c83a305bd260e45e85f107be2c4446f83ad13052c4601080cb019e03040668841244e022c044839b1b1a0df4337866327ae3a124c1c3df0042032c06780c1019a21042f88965130e0df498949658182008406580cf019a210432285e8910b57444b2888492f30e7c16f4885910a35aa4b4c6631a9d24862f4808b01120e6c588943e910b033c06680cb004203040438019011600ac04485f100f621042a794eb07b60c8c49086630d1225a41cd815f02b206fc12788851c2e21742fc8858924317c4060801900f6153c04680870df24c6c49086a692d3023434480870be24504357892192421aec2714965aba217c46b589578d16030400c807b0a9e5392490c92512ae) (ReplayFast.packedGroup 6 0xbe406e806d1baa08540f58dde842b13b40f88d151876018c6f183f11bca32341a58979245634ea0c7c9691bc9008e17d92af05c1000606d831f09d2036c0f88d1500c6008c58882a708f21afc19182bf059e377c6ed8083042a09b46ee8de322220fc46ec81c71bca03a40e7800105de1c347078c110ea6089c414818e88f3036c1918c330802378a13dc27b1bc911be36e8df285bb170431f8df284eb0be416e403d807a07c468a806f04ea377215dc22904c500f66f98003007909ee1fa8dd883e307c46f8827b03e237c44b28df303e237c4001806b007b2c4417c803d01b909ee07e896484bb37846ed82f3057507c66f981f11bd2126c499885d1bdd07c612e8de112ea23546ea89571bb230ec487800d89da073423d852303e2003413d41f188f607c2234c49b0bb2470c237425d92ae376450e8df312ae376458884c506ce37a412e8dea86cf13d417c8a08831f063c6eb41f1839a148c479403789da11d461840019bc600dc0008de0806f0bbc041836701d20d14037806300462c4413e82771bc637c46ed8a8b043a13a40f8803700ea11e46f3805f08d100de274806f004600dc01f8de708d338f42348deb09de37a20f8c3e10dde07c43bb837f199511e623984791bd237bc2ec8c8483e3008c58886ef0dea1ddc39b8c1503e2260c6eb435f9c1e378c000c34506ba0d641af83571baa00046f248c18606174c96745dd88362302014c4f3224d008e6f780290bba008c588842128bd177658880db11dd045e08b81190bb930f61388d148bc70a9497b829e8bbb17742f1867091df15d46f745e1a5ee214c1cd44219be600f627d8dee800307540328c3b000200f437792210f32474c09880111be630f46f484ed100e25e42e088ee807b30ec6198cc71bce108403a847308fe123c6f48df10bb211b2000c1d5000a000401e81311bb61c8c92487a30b82201c2f04c8d9bca07546ea81cf02923762262c4f916220be45048019000613146f848f981d201d2479d34b08b9217600f84c51bc225d44ab8dd901de108c6f580850836379c21280311622138442e84eb11e637b42be84850a0e23e43d5878d130207340e58de51baa375c642813f239654ba61dc0ed01e230ea637c4751919312e91d82a4987737644ab8d14983f174c6f94bf7884a1472588ccf11be50aee15d831e95df079409f4a9d843a4742546d0db0ce1002e1818df2801300240058c6e95170f843c687310e1a07241a2835d199630546ea837f1bae1b840f8810113050d9e0e681cf1baa0d9c6f245e18bc237a208ac367027e044c08a45e18bc237ca50ec019011a03040018deb1be201ec24d825d1bd1282603580fd01b9260e0cc818e9303073c175878c92f3020c17791fa896b10848e6425d84ba03c403484eb010a01ac4bc8de112ea12d48fd81cf039637946f78dd7011237cc65f8c8692f301ac07e8def12f2073c0e58de51bae02246438df292f332e48f880fd121e03c403484eb010a15f44ae87ab0f621e3439b82e525d207da25ac4b5039a23546ea44b592ea01a404284eb01e21e343d5841923ee117c2e088f301e213ac6f6895d23e2128420184b51be525d617282e705d2377c6ee93471be5097623d890e844f09741138225043a0b641cf83931936089c1128399005e0e7c60f496987e2378a4b2c64b1bc1255e0af8de2924b13ccaca4921892a100a487cded11e705946f148d991b2378a477d24b1bbd23660a48dd9039647046eb48d5829a378a2e7cf712aed17262e785c89193187431c93449183124c49948bd874e027c0e348afa18246cca1148a58a3234044c0489188ea11fc6de488d8afa3da2443d37b16cd22164428a9b077a2bba442c3b507662a22440ca9d076a0ecc545487baa6a28241de8a1c90e71784498486f95320ef457641f181d207c2395c39f0e55217626b84c91bd521560e68523026d210e070925c9077492c92482e084f730ec9a5801108b909be1378fdb201609b46d6426f84f609d41378d6e84f73eb413d8d7e8e570e640f083928dcf4a54a30467394260904569427987660ed454341759af209e40ba86731af209e40ba8d6c8d370ed4a5b42799af209e413d826f1af919ce1398d688aff19fca6f44d386f20da2241c0fd0807014c03d43f38766443a001c61500050dc6143808d010e022c04480951c76380c259817d11b10c6e4528e7c851711248b58f4081cb14f486f40218d36324a001c00301ca0084497850312e90086001808d010e13848a7844512fe182448a40038006033c016802106910276043808b0d761af41704021819e00b40019135284203340658c0f010e1aecadc85f10a86570c34486ad0d7a000c06780e50042030400c808b00560de4191884105be179c12483f30cd60dc4546809c81cb000c067802d01ca44d44a78348834b15844b040e5851622340d283a30da2000c22b80cf019a191468380e50d810a2e045828b034a46a446f898d12b6219c06780cd01160224143864525563d2a0d2c28b019e033406580c1010e022c04488f706360eac32283d9192e0614433888d06420c4c7258f4f033a06949c0431b851623dc0458089286e0c6c46f43dd8c76443218dc98d019e03340468087011619141d9909b1cbe40c4446831b105e1f54269892f0c76138a18dc6c50cfe2522145c8bd12920a2c4b0831b0756))) (q (ReplayFast.packedGroup 6 0x19ac70d5137aac219ac94248a3a2c244dc45183a3074e271c1cf89b906560c5498493870f0604748b993f326a9458645183a3074e271c1cf89b914024cdc99941b982e606e289bc3a713ca140c4fe48a3874e27f44519137074e458450051698a8a25528b0c57b2287182c3cb5137874e27f41d386bf116e450a70dc51d0ca204ac70d48a3874e0e7c4f68a030d0627f44dc832b226e04744fa947f0a16228c5008e37228714144eb513793fa26e493387670af61aca46ac6bf11a944b66b891611e2544a618a9430a23b19ec6e35111939e158c5c350f58836145a875c0fb069943a600c94e8a14f18749a441b983720f92851c37d02d5426e35e858f03da00822c5c1490b15133e0be84cf24cd267e347837c933b26741d983bd133d067e0cf83e48237046c4b8507b9612159c4d84f13875a3c4a818c64b1ef935ae3368d6aa0430cac808c23d2a1d0bbe17882ef1fd93fbe11892909fd7066ca83411382262bba4dbc9b7031216227dcc3bd22d13ede2818b789f6b14147b8c50117613dbe091812b0069266609d899881c7072c0714d918cfa3642006c0f100193dae0e681369e9f158495c4f3f8c1e566a6c4c2771b113cf6106907a9e770e949c1422d8b4608b2050c5a30141380e2a28e029b931b3c6e4454f86f2153a637c4ed18dd0d9e04683669e4b021c9824ea581c243aa0ffc37503fd00b60168ea496231b349ba41bb83762c4260ac1b318293c760ef918c9e371974332863f0bd613e48a2923f017d3c1e1d095429d7b0e8caaf4eb38d124dda258c54109613a9600c94be9d330ccca424bf788362fda749c7a909c53a1607b8cd48a4f03dc2934e7f80b645b2071c0e32b9d36ee17a921a9a8f0744a5043f780b2107426d845487db0fb41fb86c085ff0bfc67348918cc2351a386c70d08f62242386c70d090a12346dd470d8e1a429a73ec53f0d9a161a52cc65f0cda199452c4e7b825a04944b84e758c6e111c26f4e5f8602099a71bc54521bd38d62a38f252a4138be71781b69c6717c41e843d78a8e0f5a717c63b25cd386e0918d088fa31f447524e178d124e44980934906063e3270ac4ad188612aa705c7a3006d38260f780209c0704ac225851a9c03166498092db0bc937ce12f822e9be314fc8b74def840e37aa38cc3770e3137b69cb939a9bd714fc6564de98cfe55726f3c53f21c6379696f81090a31378e21d85169bc304a40b84ddf8a8234026eec36b06da04442f04ddb8ac605f45ea4dd9a3da1a4a6ebc11d283d37562cc92849b931a248a14dc38c7633e26dcc61f28dd36ce30d8ede9b23165c2e34d8f812a15a487a82b893070c444c145598ac215626c0c3010725353e6c791730f0636045058d4f14520c547d44d4f9a9e363c3b287e70fba36045058a45273229046c88a431b5b17fca824d918d9e1a2435385152991353e6c787650fba17c46c88d4f047a49ac5224d918be2363c3b287e71b02282c52195051489363e6c0945b141536066c08a291b1b1a2c6354d8ba82a46226c0d0e3147e151c09489910ace360418a8d1c9b030de41ef831d29b535e611e94151ecd35be2b389909ad70db41b7830105751b5618a86d49ad316cc3134d65aaae059a6a7c61b0c3e290269dc3b5149d347e33d928c9a3b1f542be93308f2f08f468d4099808a10d43cb80989a37200c35987dd0ece345268cc2410fb245cc68ad5a70b4d33d62988ea4998f0ecc93241bf838e06fc1d08ca8993743a49e4480989da202264ac1cd03e5086e195821a991b174c4984c8591423c1a623c427226902c607b80b0987b1b4467a4c3b838601540e04c338182032c1074c318c623c741c14c1f8216064260ac10b1823075c0c84b1181ee2a2e02a80ac94b3109c2364a1d91ae2a52504c60721d1260e30589431c3525d652c85a692d334242dd49658fb245cc89b85a68a9f153c34586ac92af04f4198939292670e9c0e0490f8ad21b7a479c39f05b523bea86864c91b318ec16c82e3073e0c2c27148d589ce138c20e930291834c7c1c9485d811a13cc90c48298d761afc20447a1873a102a3bbc3312a8d1d4e330866f06d91c6636883a51d651c3644884891b851566259838f0ab1002e037800a8daf0ac436b833c8ca318e42de44c58cc2194426e44798a022c22237d12d27451086143958287d7140455a435f8c7606da16ec6bb09bd0a2631d942884f719b432f836a84bb165c1444227860a487210ac4db173507c61d2840c831f03e415e92048003000465f8df2807b031c13040298b0600a2005c21d09690006000800b1bba07c461e400b80160004184803d12ca37c201ecc1f16221084967400183e234546f0803d1be2063c0008ddd0bb20d7a000cde1031e01c45888001042a13ac6f98deb05f2023406e4215844e000410a8ddf05da020c0f88d151bc630ec6f0818f00e20b740318b1123f648ac69d83451be60be436e80dd07d60fc4ae642279bc6378464a8c8c800300046f0421583e23454136825c831f00046f482dd1622089c6f582151bbe022c67f92ff1bba11e40368dd503e2345413d871905e2063a13dc1cd03aa09ea10acde905ba07c468a82271bd6311c3d086e508de13146ee82ed1a76085438c834511b23752262c001007a37c458888c11be5089e113846e88f32c449868cfe844f0004588808d25fe37746f482dd1be6) (q (ReplayFast.packedGroup 6 0x56483f40bd858202f40ac815b20f102f61608107246202f473281651ca102f6160810721d63e7c16080bd00a2041c918821d007a01ec063922f103e2a741a28eb704331ddc10c42c180a2041c10e803d00f6031c917881f153a02f4028810700f6031c917821d007a1704875923105820b1401b879f0baa0b9c0ac815b1ca90b9e1a2800103263882162c2c1020e48c473081651c9d0b0610e810700a200f4875807b01be031c91785c1017602f41a2807f026e0b040ad8165058a22c47ca42c589da073437081031d450b0627683451f26073437081031d5a05648394137806e04343cd85a3241e1c9c1538cb2817b0144083807b018e48bc10e803d103e02f472085c12462093c2d185b51bfa3c24086c4d7008a11d420a80372b4610da05ecec7017a3c2c0b28ef6817b041c3d290eb246243640a1814d029e4f9c7588e65212a3e640d387328177041c3d280bb1c1a014403d80c7245e01ac10e803d103e17346a182c505824b0c3469231239a03041988a8c8177350c05d8051020e01ec063922f043a00f440f85c1068a43ac05e8137021a3e8c0ad824f1d1216d40818f9705ce04c2086c1072462014403d821d007a0a9c063922f0b8204340ac815b211104361a2824f0b6a043466781931cc60b9e7058722821b00047578cd1006d02f608387a5017a3bcc0a69042817b0144083807b018e48bc10e803d103e0b9c96182a7017a0bac633810d21b20534836410d86ca0144083807b018e48bc060821d007a207c2e6868d0b82037c87592311bfa3c1423d918106c256440b5810d0852104c20f8f1111421c0c2688f0898cf053c0b28efc86cb3c5486c909e85cf0a9c0288107043a00f41a287a521d648c41b282e718ce39060a6814f21110b9e72582e7206a39047bb815b199e3a72725d0591c963df40ad8ccf1d41319e08387a518cd0d96028810700f6031c917821d007a17043d2813706ca319e77282e71de50d96028810700f6031c91785cd043a00f434680c10f4a01ac86c836518ce2a3209bc0bd01760d1429181370e461e8c23d8460820f014410e8e71020e0b948ec922e9c1b41541739032990b01fc0428e0c885302343388429021912fe27984be8eef42a426b8e6683933e5c26b8e20820f041c7388051043a47646a941079d9239c42348e6f02b23c5c0a981c900a20874642924b04c65454a5280d71dc242241a28159020e042c3bb839b231d041e079812f03aa3c8408384ed20fd041e03286e123f6041c8f58f6110aa3c9a790c08301023d2a770cee120b13b267388051043a47649244e719cde05640e4812f1e4208747648d532a2a39c272bcf891cae06747aa504582fa440278bc15b1cdf07240978f21043a39bc6a982632a2a031c78b8cb102ca39c278bcf210a3d2b161cf8392813713ac2668507158a026a776c53d0a3d3bae86d851c9dcf412429190449dc346247be4ecd8a46414a737c21d00a247647644d51a12e148c84e4c6f8a4631ba0e4cf21043a07247378dfb043a01440358d5304c604ec12780cd1a123542737c1c91e4208747378d532a2a3b340ac8e709d9b07247378d53043a54547908e7102ca354428dc66b0a3539c6aa98d509cdf072476447399ede146a0e4c1c9043a474413187390aee332e06d80d70ad91ce68e88739043a529478b4739843a474413180cd1aa601e46588f2100a21166035814308b1072610e91d104c603346a9807919623c84028806b1dce072422cc13b25ea00d20e4d1d11aa6014410e8ee7049e168c13182e5068a5294a8a924b08b211a42f88f2108e608c412980731d9a39bc8f681c91dc239c20e4c0ef039e07dc14087390e8607248b9926319953b8607787950e6e07dc0e78f049cdf46347768ee91cde3b84775958b01e2073c0248083082a1e34ad251ed87c23c12766d1d1043a529477e815f1d993bfe02484389ce339c47808eff0092105421c4ee7843a474413182e5294a5454925845908d2054c0a181591dee3b148f68ef507c23b9a8f6c4ed00d23c1407881cf03ee1cc43c680831dc947460288c84a39b4d3c16f51cb840e24ca764cf21043a37ee028824f0b32354208dc66b0235321610e91d89143228464284d71bf51c0e37e870323ee1ecc22f85071e1615f476451c38c76139a8d9c1cd0261207e10e881f049d467e0e68c72a31b01940348eeca16313b427590b0a313003482a4f2180a20874224824e9d8f0a9c6a14ec380a2093a75dc58f03ba161a460c057049d075646081d1039a075479048c19182072c0e98ec691833b0c75d439b91820e6a637cc6f19a333446594fb181163ec2629c39d072500f601e807a821b01ac027810c98370f54a439152938f314c1414975861e08e44ba49b99836487a451c6630cda179a431d189074e218c4f288a3073e26e419589c713ae14f428f947d13e9271e1d389c71402182443189e50866467c8c685a4a33f1f74401856113e946361d385951409271e1d3886313ca0e8c4e388a3073e26e435e83150a02275c29e90df0b1e04740f69386a3130e9c43189e5073e26e4217916d1402112428089d6a2db08f4305821a9c3713d49774863874e218c70d8a00a2d7311c2f74e1b874e0e7c4dc83a3138e219e99991730f060c5494d486391460e9c43188672b66386c12390db22c31504ab04e1b874e11344318867250a) (ReplayFast.packedGroup 6 0x3561d382da80e30354038806b0a8a1124253415781aa034434681570c3a4c1a0abc09101a2055c1bc84a90d2a25ec30a83150dd219e449c469589520c540ab84a9047a0f8c3c186038fb245ccad38f6682af12a418a806f01a201c403683ab21ce009400b809101aa553c30e824f01a6030c19185f106620c9c1bc84a9002a152c0ab823d067a3f1c7698fcb0ece148c40b92831289055e1d988d081ab02440688379004e12a4037806d279203540ab85f10c06326c1d590e706620ecc4614603812203441bc93c901aa18a40abc027047a242c11b88750c7208c4254806f00da01ac6c49575269219b432f890d06e6180c33b949c81ab024406883792792009c06a8157121a180c2fd8677101a204c8b987e7067a195c2e285c7004e243434a93c882af009c3469307153e242a06ac5f10952024406883792792009c31483150d1a035419e8767102e25ac34940d580de01b41938653264d0346068802701aa244c44c80d3018601bc03581570e4e0c8c0ba4727804e226419484a9002e0094118824f280a4c643af890d0ed245220abc0270952005c01285f111fe055c118824f280a4c643b2890d0e8e0c54864415781221a9401384a901a6030c038806f00da0c8c18a8727047a242c98c815712191c9e037806d1da631d41a58faa8df3354478140d181a202441be83cf002917b6194911c81a302442f687270122055406880c3041e058c4aa80e50df2216c49189770ad2450a37cc7270122055406880c3041e49b40f6816312aa0394776842f0cc20df437c85f10ec61e0c3ec934110ae56f448f4763a61212a2393c06d00d615140948169040e0052370c545037e34022f6c37d0c3e4c72218c3a7015218ec17143cb874e18e49de43c1816a01d20abc2591db23fd42918ff681ab267c048c09102ae0344061806d00d61514218816f0252083a048c4a902ae01bc036806b0a9605bc0f68207012203541b48891075645c442583e511c2245a06ac09100d601b40ab854b02de10c40f6811d09521d8c44e4091812219e4035806d02ae152c0b781ed0862047406a935b078201b477c43c180da01bc1b4815700e201ac3bb84a7089217b445540d58952055c06a80d301a201bc03683ab07b60f641f2889128261e1428b880f089255bc349409182ae0354036806b0a8a10c40b7811d03da251406a84a90782024445c83cb11b51a562e193d8879701bc036836928260eac4dc8984878312a406980d1068a0ed41ed872682af12a40ab80d527920f049a98d35004e01b4035816f025214b442288ff0ace07bc3e843c180da01ac2a0816e82af07b406a93c9004e055c44c881f086214b42a090dd26a620543e9889282af055c217806f00da22441e580d101861b820abc4a901aa4f24013806f00da1a541b48891075622840f68157121623fc4729353078233d2472c1ed24da04741f2878322e608f41a141578952035434a88a103da01b40378369075622449e4802711fe055c218852d1a05055e0f680270952055c0949561108a23ec1f288e1ab7a1e0a450c06d00d634d40b785410a2a04a49a98f8103de211234ac06d00d61a540b78027113207b4036806b02da207e08e80d5279219ec254806f00d60ca46e38a1b27111a5601380d52792226433d852d0d2a20543e9881f03da15049a98893a22e240a40fc0d52792009c44c867b0a5a1a54406917328b634d23bbc72700e201bc765834b0a46401a393c06d0e4e3bd429190668dc3523410740d580de01b406a88912ae6510452f40d581aa1b842f884a9192620cc37583150c991c9e038806f00da1c9a06ac0d527fd1cce34486aa81ab1b8430f80d301aa191c06183230e66224c821473389521b8430f80d301a20f6c06a8647076a41b2381cef320aa148c82c46e18e06034c06883db0952009c37047279d963c02370c72700e201bc44c890b076a4c64370931312191c9e98e8027113224342f986e08e07320400a46e180de01b4acc44a98952005226ec2771b0912a625486e109ba23d2370c8e101aa034c038806f129e152447686470cfa42dc80d85c30dc2430a254c4a90e0623d2254c52d11c201c403587270be2181c254844911d51c9e472867f25321a4a381c8e511c20354069894f11da191c2ff867f00e201b437090bd0a463c62370c6211bda23aa2e6c12902d113462c985f30b4911a602e94e688b3330c5de91c0886301ac21844298a0a140c57b441f9f821a947e544138c6e11349ab43d78c4211242a194af0d4d0eee34583d6875f36b4a6c864c86cb03ec0b084030a3d0d86330854323290b9e2ce821d0b710b1689591bc839307241dd42c18c964162149cc3f08e2490210cd3e127a2302a0e4c3af034e066c6ff413781ce03cc72141079cb2069c7c540bd8c16345a05dc57d1f4900f6028821d020e01ec06380c9245e00f42348c691bf500f6028810700f600f40648292807b08740288107007a01ec063922f0b82037c06480c521d648c440f80bb153a02f41608219039237f409b8f08839313b423d800d0a4611848fb87af058a072428342c58a5a15dc2b68e1f026e48a210cc1072462399c028810700f6031c917821d007a207c05e82c104323c3a160c52d00a2041c10e803d00f62a7406084588433041c8758f9f00a2041c918821d007a01ec063922f103e2a741a282191d6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ea426f4f3da92a51b2797c9fb13c53c9e28986709e4322cc8a94f198abe159c4f849a99352158c5654f17938a158c5aa4f15931e159c5094bbf8766461241ac7f9105e20d43264bb78556210a4fdc5630ad22eda25dc4bb13f615a45df45a58dbe4a343ed864f0cf219ec2d28ac0921b3404a29890d0cc212542f54f11825224ca787d3950d893c2643a94509e0f0a141cc4f05877a1b12781c6bb0d7a0b6a6edc50b1bb5277e4ef8bb38ad22eca780c55f13b93bde56985671351228e337866325da228a775c8751bc7151428c85451bc6247a772d263280a2a22770cee10ace15a455a4ee1934615944d349fb897627ea765c3a7297124e622689389cab395416d4ec9846e28ea07bc0f705bd345e3478d169d8f04749364eb79472158451e4eaf91621632559c5690ac62aca4efc9f10ac2277a5d9c563176525be1da896f1f513ab60b9808f27b9398610481b68b6316c47304441888256fa73dd24b1cf5016e02b805b038d3a8e2cc9301083630a2738c4431ce124e62f886370826506409289389d4315948b34e9d8da2442a74ac331103539be43a8e6e9c034d2435d94c90b1e38042c645bb8b7619ac28b4e8981b60d2273fc0c719a939ee13182f505b538067ce8e009ce316642298e0a9cdf247c9364a9d81b213ec2c38a9d0b1916fe49c85be976b158c2b48bb4927317c4aaa80030b6e19ac332865f127139ae7358f63033a3e82733c44928a5398e09d88fa9cc314443384e55a7fa0b7a728c66d1ca116fe00185f10b7e16e422988fa9ca3197c1b7836d05ce5452727c0c901b2083a725c3b327a9390625994029c7b0e94a1642bb8ea60aea710c16702d614742a284029c3f525c5ca4e0d83423d8a705c87511fd37fe22584ad009e147a510ca2106d537f66fd85190a2e10fc48f4dfb8a1a21d448f844f0a3d167e2d0859e921b19ac48685188b3f19ac2cf891f0a31378628690f49b770b6c46082de9b13561428c4939927214726c2c2071bc1354619883c7274a5002370c1290dc1133e2b184ce8f430f1c3d04d438ac6411219ac3352ab12dbe0f6817093932dbc4e489cc9a6b2ddc2b489d49a2f2a7c68b4d2d972a15945bb4d17817a4a0c555880b1a1f439482e4cc38ac62cba4c2d2830716202a4b8c3a7103f02a40e146078c0e2ac4582881f13ae345c5c7481f8c0e2ac440f8b8f160a0ef43409121172e20b6368896a903f181c5c7860716722c145ce8ab1077a1a040948b85175a1b1c8b18b79106e08c44b8878b13091dc62a08d088c0f02f4303420d841a4d9a303c81f19861dc4661882d18ce181a416caab077a343c4164cc395f6330a40fc0bd103e34b479f83a515560ef441693b302e6047410281c09a5b2a7c57f4a0995fa159457b481f903e340c5044d1782fa158c68b446988d202a454641f18da208240f84d17903a48549294d0fa7be2e22681c69b1a062a42684c207038e07049188f1d02d1340e34d83bd15c933fe91d82a299eb04441b946078c0e330a668c7d70fc2546a661d0d5251932ce2af89cc993721d428c4b6f8ac615a45b749c98ac22722643c9bb0ace2cc2640c9a10ace2aa263ac9af0ace2bf2633c9a10ac62a9a57dc9af0ac62bea60dcc1b0ad2159c5b84c3f9656140c5984c1b939e15944e44bbd818e446a550c1a110412a762a0820e951b1464287943a8db71b6c26684c91c9d1b6e83884d71ca511a628c851f0a1e143422a846900b21b6a52fcb750ac22e2a50dd4051ae208c408e8984933f10bc7d78d0e88d311a422a4999947e157c51e4985a34a502c218497b9726157c5c547d1874e1f4240fcaff173a2ccc40f8aaa868f0d1c16d433b8676311a4bbc66b0cde45aa4b8c241148d25ae2a092b492d319e49464015802a3baa4a2c0151f61046e00a811a8e73005439c4939802a39fa491c0151b75247e00a8f6e922f00544cc4913802a306a486c0151cf5242e00a896890bb005442e4903802a25c225ac01509691c3e00a870e844f005411348ff802a2a8247dc0151a1123d600a94bc9083005442048ed802a4c42475c0151e0d239600a930e91c30054a5d48db802a38f21e4c0150791234600a9458918700547fc48b9802a521a455c0152959228600a8f2e913b005467f4899802a477a449c015190d037600a80dc806b005401a4875802a436a42dc1ef253d215e0f79308909712cc96b48459b8608b2415c3e3050a0c24456481f875a19ec1958dc7105a1ba4ab1811d02e60c4c0f689331481205631d93ce8fa708f42c98329282e4e2a3e8c63b01520b823e6c6eb0f9a1932059c0b307fa015428e47778ff253723b1c6290b711d1e18a88ee8e4f4a7ca7d94dc8db755240e346958c6e139a036c015010e00d486d9216804f00bc14c9548802f03fc9b04015804e005c1bd802700da0052254c5f31055034e194811d1b8d030e368820d081501ae36883a5240d009e06993c901a64cac0698679002a005c03580c31e7a0dd408e802711320ca430a8dc683f33f9c6e5826d2031034e069801483eb09642ff86da82af3a54696826d1d1902d60fc80b503e9034e00b80d18da2083461a406d8a9a01b2061c54100db005c036806b041a05ba048c26d1db101c68a6853f26b101be31c910c804b429480985c32131005e012801701220344038824f02ae0de406980c300de01ac191862502e9) (q (ReplayFast.packedGroup 6 0x1ba405089ff03fa4a3c374861501421a5c4069173047e0e24339c9a70ace157c4d243b18c924d549428123025623ea1c4c129036e4d5411883890abe498c5434389a4c62a1211fc649089a20348b995b313c6247c08e859b26d24a120fed28f0dd202844ff89fb251e028430a8697101a202c78a81b7047e06640fe8a34847f157ca3a86730d9107f63b7917315ba285454493e3071208fc143810518f6047c1d881fc946b2b7454d49fba51e1ba4050861513f627fe4ff8a35134f269c2b18ac8946b157c2b389a513ff540c86749fb9dee19d47b7947493c740ccab5499b956a216e2808aa88f6f141455146e98142169694781a3a8c64fc2050c5a50cf6185434983291b8e203408e9173280a08c49aa80a10c2a4b3433d8693101e068c2d2860713f6278a0d1c7b70142068c33d86150d2620348b9880b0ed21ba49d18a348f6f02840d1867b0c2a1a4c4069173280a08c41948dc7023a16940db92cd26aa12ea2d2c67b163218540d180a10652371c08e87b710b6266c4ff85410a3e16945f9499b8652185433d8dc7023a16444cd85410a3e29a42d2c42f0ac6169242dcb430c2a19ec349880d22e6203c7d886150b2208b4529956714d11ede05081a316322d0c19486150cf6371c08e8693102e1e2c3db81b714e227fc53b885b17fd29c630a859114e245a49d34b438cf61854349880d22e6202c3b486e8963302845b280a1034628d430a859093e7022c043926883473e440d183290cf618546fd852d1b8e3e949f441a381422d0c7c890530cf61854349880b0ed220343b783291b8e047473c823120b241742a0926d0a3e10bc2278fbd13e6158c0d18f1316313ef6337839f1f7a289282ed49b2599416630a867b0d2620348b98fa913fd414e5b2867b0c2a1a4c4069045a2e63ea27c8c67b0c2a1a4c0508b43101e278c4fd8d1e93e718542d249e393c6559c4f9451b8a8a112428d85bc968719ec30a8b430d26203440b91730f16286c3db86071f221ede05087b725992d0e0508b4316c2181c0508b4316c23e463478928968702842818f91168540d69aa844d2b6640ce12380149f230284a818505166d3dde1188e789edf1a4c40691af0fb23dba45ec20311793dbe2ca91ff1ede49aa783c5690ac227025a0c3271e0d27de5f4856313ed261631b8dfb0c0e11341be8b410a3d028630a8985014139d673a85350a662e9a73acb6d0a622dc22a5c6370a9618142238e7509ce13c492084a69eab48c465c82e296833ddc2734a2b8c52552a4dfc6390da64432494c129125226224cfc129073e3ef44cf891e81432d047aa80a10d1e0df430a90330a8219ec349880d101e45cc7c889bf251a40d42998a2aa06b0c7481e90350c6e11342739241242140d681a83110ac628b24dfd0330a8219ec349880d1f2237ec8228533137e56f459d4dfb8c9256cc6fd9560a08b19ec349880f101a52c481a95bd0ac62cf281ac9bd2ace2702819ce370bdb04742f6501b8a162cba7c8d17313765014ade8231226e2caa7bec4f1094d3c5e1cf899e96833d540508615168219ec2a085ed023a147c21791ff16962ccc78b853319c52d0633d86150d2620348b9854128b61a4c40691690a3e10bc8ff89c52b7a2d027aac0a10c2a3d527bbcc3923c6490469e4f55a8d2347a4cfc337053244fc3958c1e81430284303899e94574e8c51546078c0e31f635e896a933f185405081290d1e24a44c48f55133e14cc68b499f8cf604a4347892913121a4440687d922e63e424c4c207074e071c05291a51bbe150491e4929840e152c85191c103821af42c747118c6e4d14a0c4607840e04a42a08e370382147c8e0845328f654f20fecc7d0e21028633d861501424344303939e8143185433d8929014204a40fe8b311312140459f41fd825207f44c4d35504624fa20fec505165a4bcc59540a18c2a19ec348880d235e45cc3ec892901422cc45ae8595205649ac4c4842f04622cfc0fe8f7c8143185433d8929133e1414050499f933e2d049798b4a92534d7c303d453085e1f643e1902b2a06399c5a08b5d169624a45aa40a18c2a1a4440691af0d1e181c5998f7701413fe62d2946b27393d565158f551695289643a866f1ec20a6412993bf15891ba630a86e9274628927d8d3a314ed3ea611e94049def21f47d48ef69f5f08c46ea4fa98b2a08f48764fa5846204749aa46e98cf65014374826b29853e8e1888a2a9f430b849e282e29f3f15ec9844f99825a049447d4f97a6aa4a1409681250c9223ea7cad33d11b60a227c9c56710f93e467c893a314613e4611e926a9e2b18543ea8ef70b223c527c0c50514993df6a038a2e918f132c4634f77a1f21654a2e8f6f846210bc0fe4cd99e821af466c8925051d3d8e55989a32ace26927b0c87505324be2780c1a9253d361678089da990b11b42128516817315046c240b78cfa02da004c0b900112576078895c901303a440444418b3611021b1c0811909044e1b181129c2f47f400d91bb0d721ac4026804f287504560f281149bdb186c70b40b78c1637b2004c0b7001126060778980914b32a44524cc18ac23e424aec4ed12b923d6a5588f495bb1f642c885952056283c503842f0cf255c250cc61515ba164450c41fd8fa207f46604a25875a28927aac3292a21267e34b880d22e61f642ca899f20553d2e33089769e7f) (ReplayFast.packedGroup 6 0x1edc26280d30c723ceca95869310161da44ee806f013a0f2422481250b9214c429a850316d9172633d8693101643942e48f0516111726349880f2ace51e2069c52d0cf6172406990de8b9319ec866880d101e45cc9d18a4d0a6214d451d44c58e7208fc3db8615176218e4a95867b0d22202c3b48f3b13ba1a3c194806f013a0f240928ab50c7208fc03782051e7602741e4844908060e9416d934f02ea13742d785111e221314625867101ae475a1e4c6511f3255aa092c06f013a18e479d84490886114c45c8a25024a16bc31486710b9617242eb84fd079223aa092c09d117255d4aa588fb11a204947654bb18cf61a444078f6f149a2ec4525855f257d2ec62b292be956b0c246ec4a4d94c6559c52649dd8cca02fc3289575075632dca61834f244a49c439249938c72167447d80a51d79216e224861c8f6f181c39ccd1f0e723b8494747398cf61edc22487390a5a1854349880d22e6216c33d8693101a45cc9d189892519216e328866b2af11ce63db84490142216c1d186390ca219ac2cd859d1c063ad439c485b8c2a347c42d867b0d2220348b98992931f262443e461d8c3a532242dc697101a45cc797898f2b7a283239cc5450e711ede68f87b7219e1edc68f86150cf61a4c406885b13ba14d460d87d493bb185433d8693101a268c4ee485b9a3e265496647b79a3e216c5d887b715692ec668f8bb10a0a3e425d8c85b0c2a347c5d8485b8c2a347c7c98f7d10b53e4e68f85011f23306c9c74f7d89fe3d3a7b7c67b22ea4e8a4c9cf2f1ede264c43e4f6f932e284c5268569271d264e770867b13253cbe11b93a31dc2531a68fc4b101412ec65d88ab50dd2347a4d5c9ab0a6627224e6c9cd0a66279a56ed5bd1019268e56e87d4918f231c4e9460199e627242808f2f134618044d54f6391ae340c22d88809e9f306c43e4f1982e205b40ec813e9e2b100c07d816a9cff264c5264cf599ea4bda152cebd1cfe0a92689c25f1be65044578813d1a253c4e92594e29e0f527c83d4c0b97c22fd46058f4f17853be6060807b0a520dc2732ce650ce13bde045808701820334ae34eb581162d0a73ad4c110e939961178874816302c42c74dcd82be163a15fc2bf03e1360e41c8eb51b0536fe18a8dbe99a333449354dbd8c1629e231ac5950f8a1f1c3ed87e924d6559431a4b219b7a2c826dfc311146d2c963058b2493cb36fc4fa856113c936fe2b485631771046e336811a9b7b55fca0d8dac894b13c425249939f26338c2b289929b2f49b4072866b0ec527de78c89f684bb0c4412e40afa87602bca5a4a53940a159c60349e394a6278a6bad5170dbd34c600e80aa94cf299c70a4d2ba5a655442c64d298a0a14044ee49378a6614d449b4d238f7e2072437cf7d09bd02be02c80ae84f309e44374cd9aa322d4a60ac0d7053e2e92601cba316f212cc5c74bf3a29653725dac39307b62e961c981e1227d2b9e28c8661180524164828d22950307646f24a1d943a0ef41da8ae6943b2a041d98a92884f109c89994fe815f50ec05780c5231d259e06d93d28b8b164c2e291830b4d235e50e83bd11ae2ba2247c48f12ce37125b2cdb708fe425a5a1d5b505b52c668638a18960f1b343554add8ac62b5e2b38bb0959f10149ee4ab99d365152260c6b7017e561c2604a89942a4032541c8fd154529c60e581cd0e1246b43854a6985ea4bb243bc0950571121e43b848b090d294e244847f209d28d6694826b1a5521de2438485091a36fa243c877090e12246e64a1996f2140c5cb4911982a163a482c48d08fe399247ec503155123164628d7e8e671b3c39945c3a01a170c83f48c588fe400a43bd0ad091e36f226ec4dd265e35d41388fca89bb3fdc26e8fb2908f35d423f8fe086e3244447e88c510ee211c1b88904855b3eb471882ad1fd9285682182711b5d27fe8348ef906964022260c4e7098127ee1829244858b0b1493549f9807600e400049e39b2e11d46cc474d8e9a11d43a849d993b24c82160c2c12185276680b8d30937b036c90949b1811a13824d5cba50ac6276200ac01526a926a692189a7916216224d1cbb513c1015e02b89958aca15842b489ee80af39d46c28f930ac62ec200ac649089a18dca9b84e700ae0054ad980ab01924c0c8a74989931215a42b089949313264c2b18a4a930b26142b48561136526165838563136124a67838b3d0ac626f242cc7d9235e40aca7991bc8f9b04a44c4470f90b2158c4a946e98ac615844ee46c993f2158c5f54389886222b499e8289043e022c02f841d0e1e23ac9e141fdaa663fac93340a1814207f411f89ab0c2a4a0c40786df0ac62b3a11fc23f0c0e07f4050823f0d1e24a450c423f83fa028411f8ab915ae540c2828aae847f02840fe850315ad07f611f80a103fa181c3478541130a0e2494745d7aa96091414c85d7045d0e2655989a30ac2269211fc389047e02844d480a103fa0e2430a8ac10cf21a4c40986eb15361a3c49494dd14290e26050861507124a0c40687d92af649aa1c4c6750c2a028411f81fd0a821a3c49483890c76165434991ff21f62034409880b085e08c428f85170cde14344cf86c919b2319c3e6853306fa1ba23e6d57115051ba69a290868d9318ec3e64389847e07f405086152506203440787d9205610bc2a0851f02523d8a11fc61503fa15047fc41fda51e))) (q (ReplayFast.packedGroup 6 0xd841eb43738a8a24321b8c67f2ba90d960648a9c80db0e9c234405580aa01b21aac15306c9042e08589b6866b0c446c742bf8da24b9c1e382bf23510c66142951a82a33b44454412586220ae2069c1590a3d0276182840c80af1a3c069809d04f604942cc86510c72429c77b82a52a5655d402b83a71eaa0c64369806f017e0d3c3ad91db02a20cd218cc1290ee1015e069809d04f604942cc936b0ca2110c77b8639214e0a9430a831900ae4d9218ccef711861a342a08e6f0ec6097c14a831906aa0c1c17188ff0d7a344c75d8d2b06e6162c64188b1128a519a1aace85134e335218cc323116234da152c5990ca2110c9b586b112ee11f2092c27b10b60274347861506aa4d941b88319054a2044a96928322b6203c1438124863314b418c812912d61af468443718a5a0fd418c812906e2147a1fac1b708010dc6296831907420fb218cc9ab0cea0c64349435584f6166430a8697101a203c8b983f510fa0ffc2de86bb06e215044b5851f06aa26121ffc61501a6027413d859907ea21f434b880d22e6203c18e845308860dc42a083ff0d6a33ac6e6877c87ff15042d287631c16021c06580cf1c5215d4a06898887eb1854069809d04f6166434686b106624724286887d07ea16f435d86bf07fe06dc02b43ff8a82147c094812b122224a44c4867511560c4ca4e43f58d623c9c28883f5074206dc1f6c20707d90fd618e892913120c4c11b8fca87db26a40e34355823a20fa13dc3551cce09ea1b8c87d2a5a524c09243558d1e027413d83550da6185433a8693101a204c40786eb07da0dc43ea90d129ba04921f6c639074e18a433d43718d1e0d5404e861504f619d4349880d06e21f54a398bbf2a590dc61b881b686ab09ec347835486e300b41e4845308860d66515823e86ab081c0948ddf0a82147c1aa89a90c72365a1aac1bf1c8a3aea04dc0e701350c664078add2ace273213dc615063219d4349880d251a265413d4319863214b404e86150cea1a4c40b878b06b211247a0866b0ca216f494689890d760d521acc3190c2a19d41ac89ab25190d6633a8693101a46bc1ac95bd251a14044634359a6ca34d42b4853313d50c6604e868f0c2a1a5c40683190faa513c18a8ab88633027430a8697102e1e2c18c84490a7a3d0433586750ca216f435d8cf3131e0d566858928863319d430a8600854b4f2c70f427b93463612128c0db22fd07fe41c8d831ae5003e1d28375001d02760358e670139059e3358f990a390276035885b00d6034c04e83c7096218541ba81670c7219d40ff939e82cf15148cb84490a3616f409581230cda197c2ce8167084e050c25341678cd619946b5409d80d6034c0b3852d089216ec30e8375013a094435d8e370a2e1d4c35f928084a309442de41ff8faa3c1c262898882cf01ac22484b101a6185434783750a8a02741848354813b20a4a8e851680d701ac29680d30d1e059c0ff83a504f618e49e3809d08a6110c39c8087057a2344017876884f701ac29682a503ff059c069868f03fe18e41d18319278e335420183ed0e7220ec31483c72aea0dd413d41ff80d607fc30a853483ff059c368806b0a5a034c92a82910b0e163c49183f507fe0da457881410a31059e035852d01a6059c1ac809d03fe04a410288a512650d66035852d054b034c1ba8129040a38f4aab817082cf034c34781670c720e8c16d82e3054a4d24045859913ba23220b3c0d300d614b4258868f02ce0dd41b886bf0d720d649e3453588024d921b8c06b09620dc41d5840122ed0dc6069806b0a5a12c4347816706ea20a420493c70d6a0d66229844306b216642d287631c1624dc1b84359a78e18a48ce85b90b923be4731416783fe0dd435883312802172c45991c880d70d6403580d30d1e14d431c8319013a4f1c20181668ed3264c01a95750ec618a239cc639278e0c64201831705c20fb431493b082cf0dd409482051e223c740b3453586b212c406981b7074a0dd409482050382071c78e8d6488fb1d8c73843f1817e0fc41a743ed8c720e8c170808b0b321944346936b088625dc461934f2a56061c1f6435980d612c418486150d1e0d5655c887c84a311f413d406b81a61ce434687b7074a01ac31c82db013a4d3c128433598ae1c92128c37503fe04a41028335231e24ca035c7b7074a1a3c29a806b278e1aec007406b81a61ce43db806b036e04a442485991736493c73885a50ec501ae1d2868d0b3201ac104895b03e20d541e383cd06b209443b486b71cca47246548c3a8f6f034c39c85990f6e18e41d182db05c619447b989dd99aa01642218977269e1a340648cbf0bdf44d42f749778d620a64705480b8da23aba3dbc61509621a3c7a7887d157219d418885011cfd1da636886c12a56493a3b1c3331be51696346885305422bcc67f80db12ed0a9631c83a305b6169415247398d1e18fc29a86150c52423a33dc5b90cca1b022ebd52b017d16962d2865f0c5255d22e5c39d078e48e4414865f0ec50a9631493c72a960a922e4ce510b7116968d482990c720e741e383311cf633d2200c99513550fb61f6840106d514d61ba80d2898b08dc71340d38e72034c30385a4813b18e41d286b1221a02741e4844308a608fc14c82db07da23d211fc8b911a221d401a85151d95049652685650abe292a069c67b0e7218543478329047e) (q (ReplayFast.packedGroup 6 0x2a740b981d703220664a4c84b901b62ed414c8dfd0bca036c56b839a8bcb19ac33084670c3e17921cdc547112e1984217800b03da1434335850906aa1154632805f04c20e6ca8482a70ad618d4492856b1b3a208472346358c6a0c545958d3f165d18d618a8635108e14bc26e4847967634dc5a34635967e2d8431a8b52873715ac42389250736137418a852f16b912e64728eb3097236022b8c0270016151c286866f0cd606dc7278bbd1d66214c5da86bd181e147c46a800b0a8e225c0f6835506cb10bc2b88364944b2494503c315146115c618e856b0ae224966ce848d20ad15c61888a2486cb092c18e856b108e08f4619864b1f99009e00c800b0a8e19bc333866106ca009c2b88924804f14343378c0f0d7a147c225887519e2305c790915311ea009c0db492583da23f661f88fd22b22a8a47ec02111f9211e555802116650d9600583650cde199c3308571aa0233c465f84e306be083a1b2c4730ef6057c28685710016151c44b85090a521c342e992b7182a137414683650a5e33c465f820f074207140b9823d07372f7c5d4436588e61dec44b85470a1a15c4005815f0a521c3460a92b70cde0e6c1cf8a9d05b205cc142836517762fa46608bfe86cb225c2a3800b0a1a11cc2b8877b0736057c29492b70e1a305416c8285085e17c41b293cd17b11dee2a3850f06aa3c621cdc15f049629b414643658a8e002c239850d0ae2225c2878cf1197e04fc107949908aa014c02f8f190a524adc2e9809181221372146c847091a11ec6b940938496304cabd8d768017006444b95231cfa19842a386cd0d56453469a842f040e0804492850f21c605242f8894f03da19bc3358667051a464406d83650ef62b5c4b3800b05f6098416c839b18ca131c5db8093140e347c10d8a9a940f541c3c1957b18bd024e16c8a0714fe304c0494bb785b2008468f8e2d1fa23f946bd8fbf08fe2eda62fc7d922e616b47724c13891a11fc4828f5f1e163ac463b8c5f18252f7e5ef8cb5179934fe2b087968c6b12cc31a90ee9a6f08f42b085ad29da1f5a518c311146130ce11e85ad0fbe1f6c3c593091656559c59748978032151c420c50d0cc219ac1b0861b1852143c33786670d4e147c35d800b14a1006633786670cc2033c00c8361188e225a00cc0cf019a032c06086670cc200644a786cd0a7e1aac3228f4b06f2210200cc019005630cc6ad94990d7e1af46078e7521d134d607d8cb683fb1e2c3b3877503f934ae1238245006934a601b85f3086d347e11e82371461342e824900f04e236d2684c6bd0d760c74953889d05c133fe30d9574815f146428f850f015d33ce0db82a082f754040bd44d189a24e6a675c31502f132be2b08e4099330f5405f4c578da21bea625c2311c310cee19d9134989304a463e8207038d30ee0949522986b14f44aa4c1b9b5a565c6b84c1598ca47525dfc5d124152ec694280569737375402b4a4d8a8e548433086ac904f13ac26488269073415c7668eee8123024441c8a4d04d6360c2918d40949b35cc2918d3e907320e413b82711d9d024652685231da602446a24b079dce3ba256ec2cf063927764ee8c468b430c547d1422f8066168411781eb1d652b5e06d8cae95731ac41ea80bf095e1c1c7b187ca956b0bec70782d8953b550497b4a59982a0644a3b4a4d9b063f1a525c68b160d28ae6349078944b14047c0427b84f627ae226941893c718fc4efc56b21191dee27d877a8d53186c35449dd89ee16324e7d0311f4d27364bb867b1e81172e2e58b42936f0a641fa49ab85c2172e00b82e28b7718a4aa585bb0c72555433d8035024604ec10285cb1c41268e2a1916e9327145c221891e8b7718a4aa583a30c72091c9e385b91cf6016432f85bb1f41263e69489ce930b18e41238453278d25de31c859d048a16f233dc66b26d621d207bc0f71ca9088e111867a92b7150473788750886145a49bc129089a548a499cf3f13c524964598c1f24d9248e278919d09bd24462b18bf4921b24342ce958c891f123c85c490d8882247c20948ff8762015a468c7f9011e1d5c15c48c98bfe22f2463c6210a9d22f692894f490fb29648ce85b68b5f16bc0b3485b8c6e4a82424c31d10910fb6a818c7d07d921662848ec6909302f43158fce907f49044374829a1e232a2408d503291d180636690e086d308f49f5413d8776151c34586ad0c4e167c35e86b50d7631aca8f851f0cde143c2868601027a0da400e825f18ca0dac2e483d912ee32642e5832311590da6287866f10ea12d402c805305c60b8400b817085771a2c15d83688f6f1d943af862d242a0ae475695768f434b8c2614771a6861b1a3b4cc050aca2f1a3b1cf4d16591d6e91988d1089e04b428f473986620f1cad587a08d071a0c8ae44d1a41a1342374d2f90a2d19ee91d8b4287ff26541ff83d715ad187691884e68c033c540b645ef85325622252c1e30ae911c625284708b9704a445e45c981b60c142f745bb878e3dd21f6c53d28a604a41f645a5840e30d22c5d1730ede11a2053c0a726e114d6a8187cc8a37063489f44c58d8a2164417447d8cba1b02234d2671bae55da147c445051e14f47a08eed0b1e24948f184e0884f2a7c02b89df251d1006406881722e61dbc3c581fc8487112c28f40ef848603bc62443ff932a36121fac5a10ec50f5e2af86e886c3) (ReplayFast.packedGroup 6 0xcc8ee80bf228a0d2e46d874c84c3007c25c803304c20d2c6468c5886970d3c35c86b50d6200c4019871d18b227ec7438cf1197e1c1c05f871f23264664681870905f210341c0814914fe0d2c385426184c23c6c62c426184c20c0c62c44b98d6248c403d80c923421302210d3db257d0f2e0f4889887371a245e243518c6e23ec94988ea84fb1acca12928c84af1a2c36783770e7245ba12ac6890d5108e62cc861b0d1230a47c680db060644d49c840d5ab02331a035c5ff06220964a5493a2803309f400c8351147601ac5c181b7047101ae06a8b2d041228ec36783a500d62e0412a8b7f1706165c12b8af90aaa2db46578b7a84af0cac12b8dd724f90d4600c827d00d60354596825516fe0d441e586b11dc618fc57c871919f60ef4552435181aa2cb400c827d16f601ac5be856b06a22db462a8b8286a31b3c1ee863f1a2109f64e5806b170217fc13e8a3b117a158c5bd427d80d62e0406a8b2d04fa1b3c3a78b8484fb272c0358b7b04fa1ac48dd8af90c7e462a13ec25516fe18e406a91391659095e14392d124cd03560358b8101aa0eac52740d584ae458c55280d515f20cc40358b81170617fc035857f04fa01ac5c087e90dd652cca6e8285158a28ea12bc257170601ac5c0857f0fd652ca13ec8330d85095e06a8af900d615fc12a8b7f050a095c67283ab076a2a941988ac51d91095e142823106120aa451d863911e50356035857f04aa2dfc19583b327561b14118882f106e1dbc3c581fd27764a6c4e5828506120aa451d863901a9095612a839b15f109561bf806b0afe2e042c98b83047a17e42d38cd1058a17143eb87df050a0fbc3df87490f361e8ca8285c724121bdc552825704aa46a49528b2d061e25d4752828280d701ac5bf914308422be41a88b2d00d62dfc00c823d0c161b3c13e8dc317062db426582c4884301ac5bf839b847a182c195950f17050d460358b7f06a2219c57c435186a22a940358b7f06cb324c822882e86a30d441d5806b16fe182c3a34351866201ac5bf827d158a2e0c142951b235e09fe3fc93b684fb01ac5bf8a3b04fa2a94a0387650dd6182ca7a427d947601ac5bf827d165a09fc146cd190ff253d213fc5f10c1e3b7c5c2427d947601ac5bf860b00d62dfc117cd190eed01ae03585f10c3608ba11ccaf9022f0c44049406b80d61a342cc8117147618e4aba954b0b6e08c4751803d00d6240411c8b851b662cb413e8ceb15f109f63588e70847301ac48086150e0a39c208bc06b0d1a0c4411b9569170a36cc596817915f20cc4ac78b6d066a272c1d0811723de46d487b41178aca45345be406b954a01ac51d93a31a1e1d7a035caa500d6186c5c2957f101a45cc08b81d78462501208bc06b0c362e6c5c2406b8c722a942cc806b2aea16dcaa58231022e2e1434494cd1d45045e30a8e78822b10841de927681ef08f4a62875922aa1f6ca1186571ecd01ae07b8b2d1706045c08a83111476075c552806b2a262dfa035caa504722e147bb8dd500d508e631c85990d9e1a249c8861b19fe4d3435385e71f1a036c66b41d7965a075c5bf8db3045f4f645c241d7847a4e6466887df050a1d9c8d4926315f1045608b80f7165a2e0c08a92fb0c9a2e143fc8db30fb24e645bf4115822e2e0c08a92fb0c9a2e143fc86890fb24e645bf859924fd0456552811701ee2cb412982fb06522e0c97d81150c9a2e141d583bd0ff21fec57c87d922e61d146299399274609fc3368b7f147608c467f411781ee2cb448085f10c2a182c5c28b7f0d9e21ac1bb86890b324e443538aa50bce115c194825305f6341c08a83ab077a2be41ce88d318a6045c45180db226a335c7dd801f230e242a08ac6811e1e0d4207bcb83062a4bec5c280f70be2182c5bf859903ae045457c8ceb012608c4aba8a3a83af4c5c552411597060c5497d8b8501ee182c5bf939108ae341c34483df0662311c56b8379208503de344831507be19343fc87f710021f64872878b2732324c94d8b7f154a2be49c8861b0d620cc46238ad720bd024e11b8642804f4af46484019a7522e12005c547004e002c44b801903da024c607861f2b8236e435d86bd0a3e153c0af8a8d085e112c40c8eeb07fe04542e5821f01ed04562b581d710061f7412583d5022a21ec11c88a91aee09f47e6411584963f7c60e8d1e8127002c28780272a92151c44b80190a1a19bc33586670cc2024c0368e4f188e08bc3bd814902be2ef49698e4f10320a9c2b581ed022a08c416c82fb1d66236447e828d16c9045640c856b177a4b4c08a90eb051a2d947548db71cba2a847ac428d9a06267413c88d70a5e39cc7068904845f0de409e41159d223f347158fdf1e6a3f8c079807f03a60bac63b806909da5192049c00b0ad6009c44b824b022a0f540eb8093047a340c7ef41d787aa0c742b58885140e412a049c1150ef6057c44b824b0a8e0c74005856b004e07b404986bf0a3e0d94749828d047a2892049c14902be092c18e856b0a1e55242a381ed0cde199c3308a8d1c9e2ef4623870d06ca131c1508645176e024a08ac89700160de40eb40278016151c44b80190a1e19bc33586670cc2009c1bc83bb1b721af41aa813d02da092c08a41d784960c742b5903f1fb208f45034115a47206dc08a8e4f045e2962013c00b0a8e0064286850f0cde19ac0138571073e)))) (q (q (ReplayFast.packedGroup 6 0x131c26684bd20090f360a78eda861b0c340fb424d849a3fb217fd2c51e71010e4218043054e0aac7d682ff1fd90e0e0548e2487031a144b7432d870630c43ba864f24e90c1e31f908e860b07141428ce8842f0eb40dc4215905e07b42c541eb8d1648020ecc5e70bd613e40f541d3862650d20c3c24b063a3f3a0bcc237061e1fe4400875722e61e2c15c942306864a7c1968f2282cb1a243534115a1ca3d32051c66526da56c431c80a3088255d42db8447022a1b8c91887250c961c1208ac6b9022a01ec24180c7060e0b7a08ad24f260613d462c40a38c72045405185b50586139a051c6b1022a1ae433486650cba199c31c8571088e3d5405182e3030e0c2c62c40a38116085405180bf18b2224c62e41158cca4db435c95b10c72045417091c70a42085465c8186822b18e42da84e7022a028cad886e30c7216d4aad86b9054e137c0ec81652462057c3028ee308120f320b2d14523ea12bc98a871f0e4a1f2c079871d18b213b410b84f5044e1c1c1c081d312c5045605195b10dc6045435c863902ca10341828179007a0f32182c6b92b621b8c31c811501460a9c0b2840d0b6a137c8a284af03b247d41e683050e490f36334865d0d6248c451086050c42028431f8a8f19f50c1698a871f0e0e31043e5871d070213b4a2141d98db200f462c41658b6a137c0b2843c82f329c438b4165860a466208ac6390b6a036408a80312606137a08ac6390b6a556c122866526da56c435c8d2b022a1b8c0b28179081a0f34775826082f316d4371816523761bcc26f84af084605e42b5866718ba46e49184179818a035c35884c70aee163c2c68cb103ce55443e587250e0e35343a68717188213b44c08c2c82cb076c0ee81d904021974334816506da098430289e282cb057c62e41158b6a18e427340f9822a05e459386b102ca0e7c24790f301f21b4c2478165130e0aa6ad9867b22c1045624781650c7603e45b48c09022a2b841da86812ade13146064115855205940bc8b2706620e640b9811514062fe42b18550891f30345e38be518322fe20b2c1151406171407c8b69022a280c53d830f185e4a7c0f78c050a8208dc4c38d8f178e37f431a859d2b1a152c314411582f22c9c0b281b701f205940bc8b270d62045436983dc822b059408a42a9850a302407c8b692ade303418a8edd2a3505960bc8b27074203e45b4898705520eac5fc83b515c20cc41c986430ac22f1c49b8c09091e05943ad448f853208b20b2c179164e302442286bb0a7a16045d08cc51246188c24781652115190e0bc8b2705520eac1d080f916d20ed45708331072a05cc5fc8551903a1f04a40855685532fe41548551178e30342d3c4b3234d154615480f916d247bc53d8431983a443c35981ed06121d9c1c2d1a51bf210c2154c2a914f603e45b4831307c61e048728770855319b45e380a9189106e60dc811d24ce1d7c8b992150f0620ac63d41b981520e9c8d281c503da06e20bcc0f916d205e418482a924c647cc8aa82850b4e2f1c2a888ad07090aa60bc80f916d215441548385862629ea154c0f916d20ecc1548c7b02f24854118830908622f1c336881c855308c40bc8285055229ec2a887d1070905e607c8b6907660f8c3c58178870b03e45b483b30aa20e9c32183850f161dd4a8381ed08d10e1607c8b6907660e120bcc0f916d20ecc1f181790f0645cc3b7926718f6047435982850462154433887d123d24d546044671978e19b62b08bf88c872f1c8aa85a7aace2fe22a8c0f916d20ecc50181fd070b20dc3b84289876602a4144878322e61dbc93393b92aed0a26a83929b03da0c2440f843102e63fba07cc0f90b4d04565e38503180903e660680f901a20a2207ccc0d070a03e42a88c0481f303e459386b1022a0e8c3688fbb0f990e1608a84af070a3032144cc05051212bc2a8cec117f10a2608a8bf918aa0a221c2c38505130a245e3438589662fe207cc5511406171407c838515c1154607c8ae1077a04542a886390c7e33ec1c28e9d180a157c5fc4551981230342ca80f915c20cbc34083bd0d8a20bc8d78805237a2fe42a887d486831a041de9120822b04545018a7b01f22b841a08bc7012b02540924341896204545018c0501f22b843368c09065247a42b386df22aa0d0408e91690c8519b653d84b1022a280c6028567117a113431b85f10b7e336c4f54635981251c46064125a74608dc3b2862d02490e1634095d4822b20b453d80f915c230340db8b270d02045207cc6350da215fc59385a70656081407c87cf075619b453d8f1102e648d41c282310eea10c43b486b28cdb0cac18bc23728460c443db40f98afe2c9c18480f9062e29ec0498c0c81f318d436885a7040a0dd41d2857f025238f40e080f9031e318c414831f28a21f4458c46358b4e18d4602866d2a06140c5e3466d980a190e2828ba08c6b25ac2d345e58abe208c42887c903da4cea2e5c237298917162b18bf88b4f280c9a184b1180a159c8ae457f86ea0e741e380c313c515c62de86b70ce1153e5478a9f1109130611b8a5488a3480c840809b1cb106760ce8e5884934e6c5e3405b80b609221a8c45106a10d3e6a887cf031e38f2096c12d10e90d2e11e823714f10986130801f09721ac40188033069e130431f8f1b13f617441a580be8983007c25c8c58869f098400f84b90062) (q (ReplayFast.packedGroup 6 0x38c41498199029e325476d40058ad6010c74b8005200201242398029200a0104801841909de15dc07884c901c6141c6bf87af094647dc3c98d29201500162398029200a0104801841909de01a404280431d2e152c24f849d1afe402c078803b00ea000c00286ef0e521e648e9845f0b86224c7ff81cf130225e47f6894503c6079c79c8edb020a066c0c192230eda04c2020c029200a3e74800841701e2132402084730932125c6bf900b0c163aaa020c4f7226a10940218f9d0a3900a60218e9700823db4014809b1c6100a6804802900be400a014c0411eda09d426380431d2e00a480081011e72020408281cb033605040b79009017202342a582e501ba07a47ff82ef05d63fc415e8d31053d05be0218e9700823db40808f390336072c0828081201202e413a84c700524004046854b267a07041d0814105ca03740f48fff05de2bcc806414188ea13b420a806901e201243c691fb238a316c3c791f70af610dc01b82351ae9040605c84a5201102e627a900c80830a440b7857109da05bc0149001008235fcacf922101da018c2a590090b061c0442e8f3905ca02040e891fa808305840b7402982de010c74b80b91c6201040d38f6d0052402205cc16f0a8a152c26d924300b202b465d841d07ee01bc0218e97055635fc01d819902de0504801808d08fe03b403a86ef0de21e64389811f020200440818105006a201c76d8f392a9617040ef813f0d3e02e42dd86d2855701642a5816f093e01ea0b7d009008605bc7189489097e010c28c4291a28a400a13ad4f7201109362a5892082df010c74b80410332068479c9009258a00c43a040e780863a5c04dc1a70081017e27b84232605010604d80410dce01047f8809b1afe05bc073805f00863a5c13a81051e72040c76d85b50522208415382ab04990a466bf805f011232ec23988c5091a106c803846d2382144448b4041813605bc22082a7008211cc462841b052244d2020c09b1afe05bc0218e970082115c26384cd079a401204dc16f01ce017c0218e9704ea040c76d81051e72077c020854b135a402c03d814708e6127c7b690070afa192c8068ff106ce0be4802809b063d039e047854b1f5a039c15382ad055e48147f840e781ce010c74b8041012e1bf48fb8447201605bc17f805304ea041479c808902063b6c008854b00f6051c239849f092a3db480390030afa17d4276845f039e170c7ff88932011111e17f816f0a9632da17fd30b05fe11066bf80431d2e09d40818edb020a3ce40b7808f104211cc462848d0836401c23691352382052c346829115ae11641d381c685ff0a9c047854b26164814156427582de09d417f84c7079b24ec80442ff81ce010c74b8041184109d607380431d2e010480284cd184105be0218e97008240046538c791afe1bf438a8275090a401c0b7811e84eb400402180991d2d05be0218e9702060f3204ccc790dfa1c5407391e5002202620a0c4910f5104be001854b0c963fc413a900c821f010c74b81e703ba078c76d8f6d1e72066c64a40e3ab3e1de441340438c461454071900300863b6c070c1410b12079c8c840438086038c2ed9002808704bc071900301c214543118cbb0086043c6bf85170cc219bc2c484b109ee464462380d70936349c223900a821f1454039816e8087038480085150252188c2a58cbb201216140ee84d702a635fc0218e31294e2a2c80682d5128a1ba402a40e381c2400428a90070252188c2bb84770a2e043c0718edb0a464a5c3dc91d31a8e0bfc80440e38c46038428a9001200e11dc09485770a9605040888f6d1e72050c6bf803f01d201d437886f50f221cdc99480e3098e193a070c0e10a2a04a42a5846100621074919900519aa38c42668043088235fa230d0030a2a401c23d81290c4615dc2a584411afe03b423087af24421eec0028ea52ada14ec7188fad0d1e2a2c2da84450c5511860768515200e11ec27686230aee13142838e31098e1632220d0030a2a401c23d84ed0c4615dc24780190a6e128422287b920161e641f78461200a386c2e140e1883603846bf84950c6903862ee8e310bb61104021c515200e123475286f70f661bd439b86f1241e038409486230aee141c2759009201a4014962808d00863ce47f880e30aa23db22eec515200e04a43328d7f01da123426287af244255b47d686e30dce1774544466580ba152c24a807a898b04a42a58a8b0a2a401c311857701da123426245db9976176c80644c5898e136c262850688bb125464144579d4a0384652430d969a17e45a5426f8e620c32099c79923a611740088132800b402c22b8d7f23ee488475280751c620014373826f100e170c17c8c6289af152c26384d70c9f2a2c7184643883618d663f90088c4715ac804458d9d4a1bdc3d9858d0a46402476d81411eda257426694cf200916362c59005299e402228ac5450a2a131c2c645158a2a4004311815b1afe00fcacf86f10f224ca421a9003082e1ea480246238912056c6bf458d8a2a40042c6900302b61ea46bf90050b8b122401f859dab3e132420b93248b1b1454800854b08ea1054094815b151635fc718803f2b3e135c992458b890231c4752409b854e026a2b8c14b1db5154680688ed2011026626b80988a9722c480445218a462022262c4eb2009123e29181431db5111e3258ff08883) (ReplayFast.packedGroup 6 0x4361988cf4820b0b2c0518fba8203166c2de40e9944e0ecc51b40e78536515a071c5c3211d03761368fdc8177190405cca6d03de347a055c34b1fb5026e31d8382811b0e748d04089ab1a1134324816680d30a1c1964065802a113431b8541025648cc6fd806389ce02ac9f284de80970e9c05483050fa100fe18a83ae8077124c8ce40118092018c00884d9047a0042009cfc70a463b4a008c04900c6092c18e8a0700ca01a4315801100260df41a2803f1eca05540a4815f1d1a3b4c6b6803b0cf214c429186931f8e205c249878b07d23bb45ae403b807611cc09a85d50dea03b403a403f8092018c0088a071a3e1ffc1f44013940e092c18e8fc11ef2347c1f487830f0a45cc40786930ca648dc1258fc10a5a004c5369169292a1f52009c24b040e02e2008c0690c5611cc31285c100ca281c031804904960c740258089011a0df404d8d6d007e23e437786f10f321cec3c880111da60d740a2835b1f563a347e182f104b6004c77f8fc50926201c7e3401188e623e437887910dde474c8d9885500223f1c24984391f8900fe01f803b1f8a3a3424981451f8e1484769409b847611cc04681ed0b8214b404d816906ba0d6c06e88f904da1bd47f98737039e14b412580ba81bb14b41258d7d1b2a084c0e782f104b61cfc39b80bb98e6066405cc955084d026e239808d028a170404d80b91a8a36846cc85d310aa148c6be87210e46084c37287a31a96096a05cc8f904da1bbc8e980b90ba6415442a8ef281733b6442a8ff4813717442ec8da104da3ff2046c24b1f82364c13680050ba6410a044c1ed0a5a0d141be85ed02e1012e034862b08e618942e08a0704960c74250849b01123f0481b90390096043401b84151c861e6c6309556811301a431584a100ca14b4069406980ca281c031804904960c747e790411a3e0df41a280690112026c77880b902b2023474f40b98496410404d8ef11f9e08ec0f6852d1b3e05d40b4825f017204a4213870f1bf902e60748345091a01d437791d312d23daa04dc35d029a05d2046c23b0206064c38d87130dda06a408f408980c60c74503804904963f3c68f83e90f0a203c34986790e4e296a034c24b1f9e01a41f48785101e1a4c33b808c80d30d140348088811b08dc53a4089a082367c0ac8e9f029a3bc41258fcf046e333c724923122d2555a034c1ed2082092c7e7852d00e601a40b4811d0112094c11b8a750cee17ec6e388130cae1f9c2e3408980e605d2034c35d04da3fea032ca0700923a6c031c615009301246de831d1b7e092c1a588491f820df4024806300ca01a2031c6b321ee3864031878b0eba1d9c1428b2523de4a7c15c834306620eac0d383930742182c50040658c160192024c34b009236fc3018e1c809336fc125834b1092012453c88bd00cb24441f68a008093092c6df834b109211cc03486b300c601943c587490eba1d9c53c8c01253e0a0c15c83430a0607bc0244069902251fa032c34b1a35018e8a18b66809300ec22b40439aae3ca41388f2c808302ec85f4029952e36b45ac4007818e0be4ad44005a01200147b680292002001c0248493201607740974029809211cc0218e97008235fc01d80290b3a4012024c029200a012480080411afe038c2bb86228093190c0034041800e093402080430a3d010600281611ed9001e8018049200e001c0028f6d0082051c6bf8481005240140218e97007603b403a86ef0f3249cc2e089e28083400c0249007008200147b6800700524014277857708f6018c0a38d7e80c700147b68029200a010c74b803b01da038c03a90010dee1ecc28384c7099a3a147184049800a3db40a58006808340240028f6d040e0122003d003000a3db476d80070082148c0b090068083400c0149005083213bc76d804108c640342e0863e80bf0e44a93404180863a5c2a5879f0baa351cad090091e723ffc044809a800f3b6c8018029200a010c74b8d7f00760104462800707dd010676d90030a46402480380051eda160c0204049800a3db4020c1dd248e4032003c79f0f46175437b83c12a510016014900509d600148048041201a017c7ff81cf000a401c8048029200a02140218e970a96001c6bf803b01d223e403186f505de1cdc4a2857d021d001e806805f1ffe001480481ed0086152c0788007011a0bbc05c8944800f4024014900500ca001c0348edb2006117480084c9009102e60f3816a811b402480684fb00be3ffc0e78005200e00a4802808500863a5c2a5878d0e62039c7188087011a066c79c81e301ba0be47f883e10afa07da046c1cf00524014042878d0e6231ca031c063235623e2024c029200a105c0218e97009210d43ca8233023e06640cd81111e71017e804854b01ce38c4043809a8083401c239848508f640046419002800b4024020800500be039c46292311c61017e0218e972012017c6bf803b01d201d4377813923a600a48028041200613bc034808501ce38c405c8edb02060734098878d011a078c0f48f391ffe0ee40c140b9a012039c71880870082400c0218e9700be35fc01d80e900ea1bbc2a581e7011a073c7ff809b91264032046c087005240142778069010a152c3c682e501ba13ec806405f80be00142a5840280bf15ac8008029200a010480184ef00863a5c2bb80f10992038c2838d7f0f5a1ec490787372576))) (q (ReplayFast.packedGroup 6 0x188c7ec826d1b550fb6188887687d732e469a8410879b397c707840887831b3c355811d26b1018e6fd8937002b48cc00a844d0c6e04ac03143b9846e296a1d7c5a3040e31f46ef81290a6a0704116928b28190e0e933810884e30c544e2415782ae28d413b82711d150dbe0218d5d04d635621b3c0c508050d7618894f886af31ac330956107d50d2e3598c2b0ece569a196d2630211068e1968ad906c22b4c30581a32a0619cc3cb41a3865a2b641b08ad30346450a196ca9f15a6399c30a88ff0ce60c7e118827c860b159c8b342ff91661462178c65321990bbe2c98fa9047a17e4795403f8bfe00fa175d10f1c321acc18482310eea409416d42bf8d7626ac72242b59aa62ad2156c44913990aae2cc8cfe83c3192481a41058c92243202dd1bb0d6e1ae435a91bf00b60b3495081e1253a093c0829544854b199c7a5429f830a0a9214dc3571e250a4e0088207187631242a0893713510a4610483c723520afc0f88d2f0536202c18f428f8faa09d64178c9284c30984aa6420d8d9e0832051c6b50145096e59c8313148d08d61d2917c8467078c11985f1046a2a8c13a8ab12506203c12d4275851e268413a861b26e62ab2147c569251e1f54558882f0c364e6c55642358be2078c31b8235051e186c556829314160a445488315149e1a6c358839f277a3204376429398ce22f2148c6cf049a078a147c2350be22ac4941880f18ce1b7a11ac5f12b62282c188828f046a455c558428f889a0284a4c8ab08467226c4868232846b1b3c11a4233954608cc4d08275251e2ac46f78a8284eb15943038aa884672a8c2b487d50f0608cc08e8275251e2ac213ac22100e22a4442b8aa884672a8c2b488030fd21b7c8aa87d5105e499c1a1915f047629fc11883271416015c31c839f156208cc557425baace2a9a126c0a3096d08ee36f8237271908d6ad88555141629fc08b8aae8467206c5288aac83c708d455581e3166608cc9d4856b1be22e72119c233046a2aac0f18b331be20ddc5c8850319da2dcc40a824b148208dc7ec4235846a078c59983451a2e2e742a38dc9003212c45cc89f70d0508d60f18b33068a345c2158b9c83c7078c8ac8aaa83c708cc87181e284674ea45ce4213862a37a20fbc3b3149d078e5c881f70662084c41181e30f9208cc0f789d112562e240b992b3003108ce3ea932284272e442af8b8883ef2e4457f83b304d227440a5856516e606e452081e5862637a400c41e387560c5488741d18c1a0062096c12d038906b61bc94d280d30ef403441ab83a2090418982b903560d0c0d381ad26a106ae3b391730d661e0c0d5929e83a309043ac875d0c5a45543c38343253e06a435941cf9fba410c13b8dae8397111429e828f1cee529c8f189a6833b271c931419b862208dc4e39422832704f40ce8aed062a04f454381cf1646066c1c08b1e821304240c18b1c821304240c983611645064e09e81ce830704f40848a9f1646064ca1081ca82df182c11e93f70b5904f6084813d164605bc08e83612b822c74a96914282df04f4591810902de0d8458e416f827a2c8c084816f13462bb20b7c60b047a0c544b28e1c827b042430a813d02de111458686790d2620348b9834304620ec458e859114464e7499e95ba82df185409e816f273a04a4783416fa73a54b48b48108827b185409e816f1612540c084416f8c2a2c3433c8693101e559c58a413d823a04248b48b09084e3c1c58a82312ace509c9464109827a05bc5918109046223fa084c1e302de2c8c57e86190212060c58f86770d2220348b981d10686047409e816f16462bf430c810903062c7c33b8691101a26d400a95bd1611074609e95b103a1078e0b78b2315fa04240c18b1f0c3219dc348880d22e6288ca11865710261f9c9be8b0c830705bc5918afd0c32042434b880d0eae203c0c195bb0dbd060e407816f164604f42cc8bb104622c54ab38b090c6e1134ad88a230622503a0b7c109027a2bf40c18aed0a8e45bc0b7837b04422c7c586845b20f22efc844418383c60f7c09e819b163e060c0e8844d0a8e147c28b81290cce37ec1d486fa83c7151c09e8109062a0f7c1bc839b207a15bc8444109827a14b40f18b23021245bc576837907360c542b5903f0ade4232084c1e3164604f4296816f163e2a1c0358a231bf654b40f18b230a5a04f4084816f9b92066a084ca87027a2c7c12c806b14460794576837b02de001472f810883cb2a1c15a8b1e83c72bf42998b0c827b04f45918a9f163904f609e8c6b0a8e0dec33086630cbe446489241d7847a0c5414186030e8504f658e81d10396075c46783790d16450c1dd85470d6a37f4919859f2b7600741998e9904be04a40f5836f1a2620a409e81e50b924b2464b41d795fa2c7411e8b1f0bee2bb49c283151285074623c8afc8397072c0c941cf8d1e073c58f8a870b3218547bb8bb0839f2c8c5908a868397066c0cecb1d150e2bb413c912883372a1c57685990c36324ca6a882f144645cc0eb957483272c7c8bd80608307293c367827882df151c9ac914682131b3c1d186390a8e37241bd8d8d0fea15ac6fd840b08122a1c08481bb107627fa0b2cb7715ee045c51c4161a3221c320a5c31507e5050635883a1277a06da09cc61b02c904d6359878b07d207b46564131873e3a52097d5310b71043e7ab819d1f15) (q (ReplayFast.packedGroup 6 0x20403f90e311d2159c0e281b1023a06bc0f683790012151c0b581710ad604449208e10838b08ac158805d00be438c47485670539017611580a700ba071443f8ce10e5a1e2442b41c580be1b3402e80a721c61534434831500ba029c02f9163070208f449e81391105017611b822b062601fc0418cfd0c5a1e1c1f4875922aa0d0c0d4805c814f071405380811296021415192dd12690a8e0e280a70456252c2b19104814f017c366822b0102021404182f30fe61fc43ba87c90602029c1518563215d0a8e1588081010a020c473895122264bf446585691b862462053c22b00be1b3417987f30eea1fa4004842b0562020404182a311ce444c05388cb12320e7c37d42a384560bcc3f082a285e7021404182f30c660c06040808512b24b744a042f3810a020c3e0863312b20a8e2b1881c84570024042808304561f1c3f4863310bd08ae004884f0102021496e884c838b0024115885f00120714427422b8ace08ac670829d8e5e1aca115c2b111ce23c40e2c0851d81029e2b4880280bf1094004c00912be0e3c0048081010a4b744a3405d80fe020c7bd4009856237bc02e81b700be029c00481c506f2020404280831ea6409c9e083b320c90716053868b00120174042807f010621b40e283ab05460de47299027036a22d47c2836b07c208ac14e903a85470204042808306c63d1c96582371e6507160408085038a0de47a941c5810a020c0e292ad27820c3c81141c5810a0de483240a780120174042807f01060f5405381c510da223c1da902d1cb60c4c82382f32581071602e80a70102020c8898775106e0714663889e838b020404191130eea20dc3b9862d086e524443c40a781020712004c0810012029c0e2c8bf112a494c93d8fb8814f017400481c5014e106a0e2c081010610d4436400980ba017c00481c480bf017443888bf0102020c151400980ba002445a805f09e60c2c3c1830121810c2e03f80830eae33f2180c3ab2276134a004c05d0102020c0048871054622fa004c05f0e020204041800906020f5444783b51e890c06040808306f23d0a004c0810106528c1d9867d0d0219fc7a283d503d20f641808f431e6e0d6c0048ebe80bf020c02f830b117e0d7c1ea888f076a40ba1afc37920510c2e02e8083038a0204151c23726fd029e1d980a6838b0204041887110da528c33f8878814f020404183870ee618b403f8cfc80bf10e402e805f19e60a8c06d93ac80bf02040418f4880bb115c02e856b00fe0214734405d8ad6115c02e808300fe38fa02ec05d061610e422b808100fe384a02ec45700be017422080d92606107499e405d88ae017c1d3805d12e20714040807f02aa381a02ec05f08ae01741c888ad08b20bda02ec5ef031a115c02f83a71c5e0d7c99e8f95014e017415f444186be138a02fc457010a01fc223805f06f2394a02fc447010a01fc22b80831c760a641b1805f1cb6110447483b5114d111e358844688b301fc04183791c71115e0548441010224744b685591295111e22384418a061102223c081010a020c474896d0c661fcc3f487751066444c6498109114e1a2c19887a0888302144938ec1123110e69d793c3231d10de03f808319f910d643486812945106e45f94d5111d0ac620d820d056110ae8dd86f285630ac4212c865010202144af856308561f24212855a8857262c04280830fe218ca15bc6b125110ac64c582b10756021404182b712fa337c3f98775216a23741e388bb0d024dba15bc2b70102021404195b112be24b42b090ae856f222c4c5807f010608dc2158755056d10ae042808321fd0ac620d80830856237435882b1080e25f4305823d19a2262a158c41b03e20c24040808500fe020c445823705621b5c3aa86590f8215744af442ba16a1dcc3f48083010a18cc4c544258a16251a20dc41b0832257c040808525b20e3e4c58085071d108e2a1808c883725cc20cc5470119105e5828b79171e275c5d1817d0ab110563588c9887ef4b5417143f3806a22e4ac943efa88e093a06ec0dd1b5d0fae2f781b680a7147c0298c9a8783087446043b98a161f4a16bc2d718fd0d5e17d8e0f05b50b5e27b8c890c3e3ae2167c2d7081d05460a8940680cf019c96341cf8f3a359c72f8ac483470ef40fa419b847a0ee20cbc529233a121a046c37b011905be38e8e170971023636786af22de0234106816f0b461884119850506ad05be167820d011a05bc36786ab0cbe198c33086af22de44641f7842f088a068c2688ea1156d02360b782cf0e661b3c357916f033616d40468259000a323470781ce811b32e469a83eb196e02340cb419b82de0f04367873322de066a1f7cac1130608f450783a309510f368cd87d510790b3e3678f5083370ca412c806b000a0f341d18c1b00c229da0b7c6cf0d56198428b82cf09620f0436786af0be21ccc8b7819b0c42092c21783ef07e629d450b832902dd0fce217823707e61ed456d43f38652457c2bc8fd683370b3c25886cf0d5e17c4399916f233a189c2da83f315aa2e4c0cd8a6e87e71b3c35787330c4e35a42d186cf0e660f04355865d0cc245bc28282330652457c28183f283370ca411b819b1fa612047eb43f38ace442cab089e087df2b545fe8a6f0652090476b42cf8d9e1abc399863f0d5619741d183eb22de0f3425893cf0ad60fbc1678a8887df) (ReplayFast.packedGroup 6 0x5c20b2c20d009103be02482571dbe17c41bb86bf0d7603bc12a86370b6618fc0b2907709aa22f41e6867d148503be0248edf0be20ddc35f86bb03c6092c11e801901de102420580ff19423f72077c3ab0cfe1e9c5228d19105e1b1a024d3a90091028e6b78a3e809301245bc8ba3171e306400c404981de275c0518b39122a085458280490d661e2c3ae82752b62291c12d91ef253e0eac0f6827d023a08ea13ec3a1038e0704047818d19fa0ae414282312b120d4213ac0a3167203bc4eb80490d661d743c58215160a0e840f18275148e096c120929f202a0ae40f6811d0e7909d60f180ef13ae028c59c804910061fa435987670f160854582843114360eac558833117460c645624049809209d407789d7171e157c29a8b96809309d4051804884eb028c07789d7042a2c1431b95b10525085607789d701462ce41d981b929fa291a077c0ef042a028c59c81fd0d650856582821503c609f4523839f04ea2ac4198801917460bce33f82470fb64e62123c7ed10625024a8d421581462ce41238215042e2e5a123c0a316720c5413e8a47073e09d455883311746017c14f80f8842b09f45238915048e085213ec0a316720a9c18981ab03c608dc6c78b79089a18dc3888cdb0b7e03bc05194ef167109d60518b3904ea291c03b8b9704b615040d581e304fa08c489b8b790ad2511213ec0a303a62ce213ac0a3167209d41b281e284eb0e7c0cc89150c7209d45cb85411bf6043c00e8299048a2d0a13ac0a31672085ead680a78f06215a051c0a7160a028c10b40a784ea275c05380ef8ac62e3a053c0a3148e200c31680a708de2ac2053c0a3148e46a414285ca814709d44eb83a304fa2e5c36880a3160a1ac405381e321e62e8c5bc856918064b5a053c27d172e028c0538b0481472e8c077827d172e09d41bf80a3082d09f613a89d70ace1f5413dc82f1e9a006213ac82d04ea2c1413d81e3174606dc13e80bd013509f64168a1884f72e8c13a8b05105a06dcad8882d172e2de462a8b8e84eb20b45cb8217174603bcad88fb6842f291c08b8ba281df0cac0f180bd202102ae12580aa813b0be404e4067888a1382012c6f9004a015e0778bdd042e09d407c805704622eac0339567179d09d60778bdd06c2006410b85011755085e10b8767102e03bc5ee827b127e56cc33d95610a5a09d42f886970a8e03e213ac0ef020a2f7210bc27b01de2f740f0811d068608c41d840ef85e603bc8718bd72286157c5e740ef958609f45a6827b04ea2f5c0778bab0c762a7c07c86cd19f22c3c10b89e905e307f441b8c9281df09f45a683b505e220bc418883722e61f543b5878b280a35c42b4835307c603bc1f242f184fa324c5a6427584fa2d3456182f1175655f413a42f184fa2d34649827d169a09ec417883722e61e2c50d944913d109ee13d8bdd14ba09f45a6822f04f6182c5ee427b84fa2d3452e82f104f6438ca6a8ac285e32974178827b84f603e2178cbd714ba0bc456193a322aa328c5e742f1918e141400c427d883209f45ee823d01f209f45ee90d7101a1f6430a82f084fb03e413d8a5d05fa2f5c5e786150146015c1188bab0ac209f217ec2f317ba03e417e8675127e140c5d5844d2b6656c433d89e90a2e159c2968ce285fb09ec52e42f381f2435c40687d90c2a08f4178d26b17c509ee153893f05e6435c178880d22e609ec1189263036e2c3a13dc27b0b5e2ec2179c9e921ae0bc440695ad17ad0bc686b880d22e6203c3478237068604740728bcf2ace2eac3148412856f186c344914c856317e41b442af875611a2080c44302010a8e286842c853b262413e4293a5ce0a4c369426f852606da115c245136d028e0518406842b09144ad41cd8c6e54ea033d155101e0bc419e40098012019a0e2c0090f1905c6214810882b70304201414f889e21d205fc251017d04ce6a98356824b08f42c991431af2447c0d48124821f19ec4c98518820f1894211862681bf18e405185d6816b08dc1f640998bfe53d2040c3eb11d501ee1d093bc80ef07bc040404581ae04fa00fd2311cb2007c06280c901fa03ec82080b500ee02640ad814300f63e2c77d90870afa39640228199183e043a022c1cd0bea011463490748133007c03b80b501f63e2c07e92311cb2480c7538099020e333437e871501be3c3477d40df829e421c2be908b19061ea483a848508a102d683e801f09da03ec7c580fd2082037c918807702e2421c2be847b016a050c77d8523001a0734099826e816b3e2c2be90411cb23a9c04c8107199a1bfc39b8315016905c600f807701f63e2c07e9041246239640a7815b1df63a9c0e6908b013205c466783df07c20d148358c8b211d02668208e5900f70a9c157894d25923f6a00fd08b246201ec00d804f003e3a9c72c8199020e06840ee81911ead007e03d801f038a026489a907c838b13dc83e8099880641d403d804f1d4e48c472c8475013106c61fb8ec2835f182c0f14171a462056c72c9203120e3a9a045c2fd01162284975416b8d165392092c6d50fbd029e31c82b6810b2fcc7a640838bf23812025c11d00950206ad683e680ff0854ad7405f8bfe53c2004c00900be433433a800880bf017c40687c30601017e004808501064d7486b405d8cf64722004c05d0562002444a80a710e201fc092400980be08ac15880a700ba))))) (q (q (q (ReplayFast.packedGroup 6 0x18942384089839630d203fc345014101ee04d822c80d3121400c40499c32042200cc0490032083400c80690092028c09a807f137601ec572407f80fe012400c86cd0a7e04e4049808903c5028e051813580fe012434480190d9a024c2a6914d027217c40f18ceb20422cda051c0a300320124871807f01262b948b18a7e8147028c03f80190092024c09a940521c62a4209ac0a322aa330c36f40a380920064871807f0092006436680690146078c67c83650356282a051c019056e012203fc07f166a0064024807f00d2028c03d8b010766079452183a705d601fc0248069003201ec58081b914bd028e03f89d30146158c5c540a38092006429f8315026902263018783157a4c2200cc07f02ca006402480890d6a0eea044c0190092022476f80a281130224051c0a302d6078c0498603105e1d8a044c089009217c40b581e3003201a436782572216450c2b38c75204227520b5c049025e0062051c07f0146059613d897b0fa9028e00c8049014604be30d80ef8a8e05aa051c0930112078c04cc60322861e0c7cf409380d201241188a5101dd02260248019121201fc5c9868b00d202240f1934d14a216642268453088608c45b888c3170e158470c9015027a047435894410b622102044c089166208f4301827e811300641a280930c1640845ca4019809210640518b31003226ec2b394d11521006605188e316620264024868900d200640f1934d14a2186c2cc812f088602241188b2b0aca386457288e105ce3a8a00cc0a315220ca43408b370b2a00647a6882f20362012077c23d03c5028e8ac8aa90466450c2af8aa68133012420c807f155a456459a409380922aa412b818280ff024c03f80990cfa03bc0b283a300921b3c2d187d50bfe1f8c41a8dad01450596077816f16ee140c0b28b9482df01240b781e301de0264367824c82df01fc8a140ef82de03bc04c85c1009206a44ea8b37045e2c0c1988a4f07562b1492581ea8353026403f87d5105e20743f081310ff21f8c2ff8d910c9a0f441358e1915c903be07785ff00fe0f42077c0ef0092170403f80990cfa18fc2ff81d106ee01a41d381ad277a2cdc0d48c3e83a3012403483a7035a4ef418386272b620f4461f86cf079906b61bc8cee83530264ad881e30be6026a077c0ef02df05bc0d481f5076a2cda0b7c07f02dd06a603f8d231b5903be03f80ef02df2abc158823281df012403486cf0b8202641d3813304b205bc88540a386ee08ca04cc099014601241ef85c1062a293c18e83b5035a282a051c0a308320122051ca29013301fc464407b8d6201ea049c0b703c501fe03f81a300fe0ca404980690092026450f86b1226228a41da9335137220bc8b9833f035226441d093bd1331026603f80690092028c358839f277a02649cd88310fca36b4696409980fe03bcad8809881df01a4024839f0d624ef48988d3b190d028e57d834500d2012417781f503c60eac68195b104c24f3a04cc2ef03c501fe04c8093009203bc50f8a0b03a228a403f90e3014501fe034804900fe08d20e8c093013203bc0fb8a1e80ff170402486b91dc6266403f8719145103be2e08069009203bc0e883a70d8218fc62c8cef1c2e0de425c41d183a2319c871804883a344442b38cb281df026402486cd0d9e03bca348afb222208bc65940ef80921b3c35e809901de012436786cd0d7a282403f8b310aca2caa03fc67d00fd03bead881e30be6026c59b8289160502660498069009244c404c8a2919f21b34598855f165d02662ff83150ff9024e04c8cbd0fed01a607781e300d2074459b86bf0d761adc7dd8a290092074c119835d01262b94198805f04762cd20e9c6bf0d6e03bc0f1806903a21aec7dd8a2908de03bc0f1863700d207445958561165d074635f86b701de078c31b86bb1f76074475b804901de1aec11b81d3077608ca0e8c6bf00921adc07781e300d21aec7dd86370d660a3c3c5823306ba052c984926f03da0eac11088c903a22dd411dc37904a90886024868b0d7e1aec35b8fbb143e0de491c41d18d7e1b7c8aa88030c5a08dca1185cb016a0ae480a8327050a023c08e8393038e26ba077c0ef00d21afc0e88a2904822cdc305951124d60c9c329832b0fb6091c57241d181de08840e88a44845f30dc0fe883680ff0ecc03f8c368443182c11741d1847a440a077c63b01de0744077863b00d24e643ec87f9276e30fa077c5a30c76450c3e689c880d30124046853f01de18e40f180690c760746696914281df01a407786bb009207440f18aaf148a01ac5cf837b04a9074603481d104b60a3452242158f5213820e8c5a30c7906be305902080d301241bd81af01de1afc35d86b7009207440f182331f76095403481a3035d07460d78049044217c48104069865e01a452141af83a208542ff8b0104b608ec31c81ae84b718dc0d7423b948603bc55693a30eca18b4024808d16ea02d44e9853f036d08560e880490be20dec43541d1842a078c31b86bf0d761adc7dd80ef0466012411d91732746287c51c94052b7a08c44c88d4f1cc207040b98eb703a228f211dc21503c618dc35f86bb0d6e3eec024808d0ff253d451c85030a7e28fa10ac0ef2a2608f49cc82c50fba1f643fc94f5141618ec55184cb100503be077863903c618ec0b2821516ee140c5ca421580923b7c2f882572042) (q (ReplayFast.packedGroup 6 0x18405380df00fe006401495b11ee200a4ad8807f1111037e01f81d3007e0de4531856b14ae14bc08640a7814e20748728f4d1799029e014806114ca2fa479e80a90c7656e40f1406180ba01841538029046e33ac0db8b1680c3018400c807f86c200fa030c61700fe0eac030407f80fe0c4c15383df00520c7482683b3036e029a03fc2a7007e17c4310801900c201fc1d980a78a0a04f203fc1b70051018618988ee80bb438c01fd3a900ba2fd48a1803f177204d401f802900c22b44a47805d17ea14f47ea8b5b291644a2030cbfb00ba2fd4030833100520e841798bd280c32c6c01f8bb900ba2fd40308019086608f4308821a80c32c6c02e8bf500c21d7c999406180ba2fd401f948f17f616545e9867f16360cac32d85091e8210bc11e8b8c80bb0184014807f007e2ee431c86b100ba3a742818bee80bb2d6c02e915915a1017602e8061005201fc31c803f12c2029ca4782ad130a0a7c1e4810106b1029e02e806100fe2fec5ad86390faa207441787e1026203e402fce3326910176030802900fe2fec5ad86b1074e2584118824522c62b4418a833100be017407c407f80c200fc5dc896100fe523c156813480ff2c6c030863900520e9c01f8bb9103a1b7c70c921522aa08c40a58b5b0a062fbc9448209055e037a030ca6b030600a40db882d00c101ae14881b680c309bc014403f807e2fd42268029007e2fd44b08167005200fc5fa8bfb2b6229ac31b85bd00fe036c0648ce7014e2c6c143806b00320d3438f80611636032406d8a6b16b6094419083130766407a053c03f17ea18dc2db85f10b7a08c401495b114d61ac40db8e9d16b61a5418988d129b901fe01f8bf50c6e16dc2f885bd046200a4ad88a6b00fe1ac41d081b71d3a45e45ad831329ba1fe43fb875721ca0ae41598c93011e0a1456884e528ae4fb4627407f963600a401f8bf52b6205bc535406b807e2fd431b85bd04622fec01495b114d6181412e80f880c30e9462b850517dd00fe305802900c200fc58d8a6b065654445fd403f805200fc054822c807f00fc35d8e2517f5018604d8bfa807f00a4422855517e900a6035803f00fe2b44194896113ea01840148bfb0a82029c5fa81ab0b2a29ac5e9868701de27946fe8111023a3c5c6b88b1b22e60eb48968783033d04468b4926d2a460064284842f0c1246da077d4cb10b20572053c029007e01ac03f8ad10a82018403189e5051d01fe035803f17f601ac01f80a717ea01844fa807f13ca1acc0fe8b1b103a1f84872875d1772258401480ef016a29aa077c541021e08ac09880f8814f01ac01f816b00ff00fc0358961005206b42a08dfd066601fc58d8063014e004203fc03f00d627d4030822f10ce33ac07c8faf17e901ae01490e300fe26942a686cd00d603bc55991430faa2b2c3fc813923462b32077c02921c601fc03089a50a9a1b340778acd02722b2c43381ab150a370c50840ef898e00a4871807f00d601844d2854d024a17fc3268acb02f237ec50840e587161d7a03fc061262e01ae18a8061835a00a401f8b5b21c62a5c194806b0032253c5ab836100c22d52035c1ad00d601fc5aa406b835a00a401f8b5b21c62a5c2a686cd02722d5c0358a2d0c72068c67c8aea80ff06b430b8029007e2d6c8718a97065240445ac403f953e00a433a803f13e223fc11886150d2620348b98343023a0394a918019089a14044ed403f805200fc03f80ef0c920aa2077c07f084e08c412280ef0ad21082077c02912361504087407f835a01fc213823121ae18544068817101e45cc3c58343121e0a742108f01167901fe014854100c500fe0d6868f002200fc4a980290a8201fc6fe833321ae205c0d68b55014e07f458b40a79bfa00bc00e9233133e0a641f9872b05fd01fe2138bb30462108201fc1ad00fe2a7c5654029807e00a40d689c1060a2d1a014c029007e085c4d9821313cd00fe01481ad16a6064c01f886717d100fe0d6802903262d4c4f782f1159208bc2008beb21ae04bc5f7402981de07440538029035a2d4c01f8be919b244a201fc1ad16a60444a0293a30462298c1558bed007e2faa088c1ad16a645cc3c18cd924dd00a60888567014e074407781ad1c12450c2378b55145a07945ab8d23005107960d682ab04622d1ca0281150ebd029e08880ef035a2a5c33980a7159107460d6811101de02845688b5b17de51fc0f793f8822303bc0d689c1062a4c5c4d240efa75203bc08889f50d160de40e841d386c200620e8c3311bb9044607783ab035a27040e989e6821b151c84240ef835a4ea4077811116b651a4516810d075606b48cd867f168d043619881ad158a04345ac828524f22d52088d3a901de0cc410b8bef14c61a2c0f292f7022207420f2c21707562f2c0e9c67f062a339208cc22b00b904361988ac505324bdc0888639030a0e7c358868b021a0db414d8a5123924d3408c84b483a30de41b640a78faa029a077c1ad03a203bca34899507fe159c0d58be906c218dc2268019269a2fac2fe817929b903be0d681d10faa1fe48a180ef03a62d4c5aa862103c7141400c41d38be253720e8cb5b00ee2fba0e5c39f1f7506b620c93a9035906e611e8602835b12c45f789f5060a2f4a0d4c9e528fe18ec61e4183963605be08b8bfa82d727948a14165a8fe457209ac5010031028e99f86728127) (ReplayFast.packedGroup 6 0x27b200ad3a9002a281402e8b2900ce00a200ad3a9005200544168c070abe017459486df0d6645543ba804b17a1019e6ed8be680bb4ea4033882d180e01745e4806b09fe0062035c01500ce08147888067031a4ea400a8067131a38f40528f09275200a400a8067105a301c2af898d003a00cc1f583f3075605cc077405d80ba019e9d48015035253449d48ae3078e46a400a83a306ea030c4f1868d069d0176adb8015a75229f400a806d048201ac594860b22860c448b6819d09aa12240338bc8802b4ea402e8015041201ac594832b14fa023c1d58316811f4ea402e801504121b441d2806b16520cac53e81f106124b9411b94230eca18b415c808f27ba216c5e48501003232a467b405d816a4ea402e8c06816b4ea453e806b1d022ca200ad3a901ee281453e88030c5a005405a8bc8802b4ea450280150a8204c207bd3a9140a15a45298065179101ae9d4813d180e0e743588a7d046e03dc62b8bc9066a28140358ae3022211ba07bd3a914fa08dc0368153140a182c18880f703720cd41428743179246a4141803715c60064244815082a74ea409e8c070da21ac474e863d02974ea4116855500d904f69d4839d14fa15dc0db8a53027a0f1c1ba92390d1a232407c413da7522b8c9d48577036e294c2378a7c82634ea4603830517cd04be1c893c082570bec1328e5f2b11049691887a50361048e18883151465046601b81e282231584014410d8532038699e843f01c1042e31d842f09b64fd42d441079d063bda078c563005103461038541187631241d789a8813b03cc916407f80fe092c6b6407fa46205640a6815f0496388c7468ed301a23d9202dc5df09de42ea007c82d074a1ac435b86b500b601fc16d8205001e103420889bd19ba31140e0815918b901fe1d2805b040a0274054866700fe5144918407f80fe317204ec6b70d623e848df81c280b70e94102805b0d6a0814358882d074a003c20689bd188a317410286b1074a1ad4206800f082205640e09261013a10f202dc2cd00b6070a077d10117cd01fea7b83f080db01b45b384b100fd01b60368a0101de00a2036c06d07be0042036c1990052041c03680f0820f2f8433f86c7105e20dc8b987c30f160f941f181ed06120e14605406d8a82218c500897f0216041c31d803701521d6c8d2806d07ee0a6464f9588821704a450041079786302c2b0910481e330041ef83ab110e0ed456f8331125600a4a41817307f62f82077c5630faa20bc7a68be081c3113c11f40df830a0cc4358811881a3040c79140a380321b342a68e7d26ce3aec1aa816080ab1c342538018807f028c00c803f0a0a2d2201fc0d11696028c00c860900aa2cec01f823d03721d0c06f85a104960c7414181870032123420f40df807e1b346e18ae920422d3a051c0a300ab00fc06f8b4901a204d44a7805481bf15940689143169503460688b3b007e0d8409a40d1807e1134a4c8547002900fe068803f16a103465a8911516a2037ca29842f01a22d2c30787d920562d3a025d26324ce08c402540df806e2d440688b4b21ae20348b987d90c1e109c1188d1481a32d4430a80371cce23fc494831e814700dc59d40a1a51e2d42033c037003101565a5823d00ae015492b8b5080ab1b3402b8b4b0a7e015408e85190a121f4c1dd8a9480ab2d2c186823d1b16015a01bc055006e150c8f386612b821b34a7083ce80ab00dc2229499006e150c04691e70a1a19bc28495c106c2019c22280551eba36e4050899f01dd028608e80a1012615ac1ea90691fb208f444240a1805219cc2af89f70fa61b22049c2312029015601b95c10a8611140ac84ad006e57040ac8543011a04741b08067088a17c430f805510de18ec044d015299655ea02ac0290abe51a405186c8806f00dca818067275229240b24037aa06111429e8c35021a00dc4bb8088806f11147a08509186a047402a853d2a06042c2bb802900ce11cc068808907aa024c1be85c10a9e418483380a10a761ee43dd87bd0f321cd437a80372b3e418c6d1849b01c2054c83581d51efe2c9407884cf03e50156a81844501be14f461a80891e82470c78b850f00a9037e9d4947f00ce292406f86bf005211142a291690256145c9198509104620743e490e50aae05cc9d088aa81bf00a422293a928fe151428b850909be12bc88340678a8a1114a29801501be092c28b866f0cd6199c3309169020e043412f83f502f6019c16e94a71872303c06388b300225004150410da466048c48f80551361041e06f8545088a514c00a80ef0d760eec008956f0c4a02ae1ba93a9015503be2a2844528a620fc27340df8a8a1114a2980150a2e48cc8b4863b01be137c437930302b2050c06d80d90ea645a4222854508e248cc28b866f133e041c1ec40df888a151431d955b1bfa145c337866b0cce198412f817b09bd01fe5f0948322cd00566fd801480bb157c014403f8c260062014c0df00fe006402e803f005237bc2828b5281bf106401f409993b2006203fc03f06c200fc211807f00ba2d1c33f805d047a45945ac407f80ba00fc2118b5480bb01741b2803f00fe017401483790c1606e418a81d70f060fa42a3812900e62dba03fc03f005237bc02e823d01322b2202ec029007e526402e915900fe0d8422686071f6a0062053c5fd003101fe02e8aca80c308f404c405d80ba))) (q (ReplayFast.packedGroup 6 0x4ea082c629020a07520a9c0e70b6a01520a8c50d0a2d04ee0f9915c825f03e405b806c81bf0424281808e817f0cc435987d5100653bc3c580d1105e1fa42f8929f0462206c0f681f701f102ee20c86b50d12233435886670c3e1a9428b851902b202ec3d480bf18d102ee352877d0c3e075c3a8409f9b760874781407b8afe1a341e3940104ae01ec198837512ae0db409d819080df005404f806d0b2a01bc02592591005027e037804b073e005404f87d5103a0cc406f882f0fc2206c07c409f80de012c3ea882f013d008668f957b01760082096c1d7021b064c6d3410b834a0702080d0151e5a154c7e440f1807e47bc02e40e1840a3862050c17b022e023a04fc0a11e9a027a050cf4d01410346189878b0eba034204dc09b00ed03462d590ca813701b403780d080f720b403bc1b700df0054080802900ee20b4037806d0136306403d816a8137026c01481010a160384037806d0b2a01dc416812f075605cc1d08cb5021a18ec05488ad01e2138c18484e72872042a086c82d0cfe085c672410180de01b407083ab0052054c0bc807b81e201ea070c09b005205cc03b882d005a0384285801502020cc45628285021a33040bc410180ee20b401480e10a1601bc036803f06ca068a070c077105a026c0148173005a01bc03683a1025a0e4cac483270662292407080150b2a1fbc3e2883121de0402096c077105a026c0148173005a01bc0368285002a165408686310fe21fa43e4883321de3d340bc410182d6324c0c1409f9926068a04dc0771bbe19bc03b882d005a0e841cc8299025a029443a40778052026c04f8e2f00ee1b4a04fc09b00de01b40f98015013e212c0b3409f802a01bc036859518aa05e4285867f1e9a20bc8d78805168218c204dc06f00da182c04f809b0029027e0b9809f02ce156400a409f813e157c882409f813e157c0b981010029027e2af8173013e18340bc410189664b64869819c813f38bcadb86d280ef02a47178971159e0fe41c4406f8d6208644df802904320054ad883a100de18e403b85610966559c411881d22aa1f243f0862f21fa195432b828521de0cf40b98231072e4a8c1a3407782d6085c98b80df030501be0378029043200b400a95b101f218fc65780770c720ab4314887c80ef0ab40bc816f217501be10c95b129ee027c06d84f700de01dc016863907420d1c0a88d2a80df027c27d84f701b2032406d86b100de16142c0802904320054ad88285020205cc0c6818b064633040bc82170e06037c09f418b802a03e42cb8cc10c6246c40f84101843200b41d081c305860af4106409f8d6201bc2c28219005a0e841108101005e00c40c6807711d6070c04f83ca8203086c10c810103160e8489f839703d20c92080c219005a0884358806f0b0a18e41d08299006a062c0e182c30201062e0c5857484431ac40378585014a049c722421b81ae15d210cc82d2b62399c0ea4217862a05aa106c63907420b8c05282db05320f24080823e841337940b44205847a01b20fec5ff0c162b6a0fbc68d1c0107ce2af856102cd07be239850680eb11cc03a41ad88e606b20d4c4730351006623a801883af11ec00c41d188fe00620d5c4890031065e24580188327123400c416f88b600620b0c52f003105760f6888c800f035c00341538ac2169a0a8c443054501de1d08076819b24cc00c4007819a001a0a5cc19005103c601b80658c2e0062025c1d701e2019403680150b2a012c08a87d71ecd019603281d0827b407402b413187aa412c41c88d681df29b468f82690c81000e0018067002a408403640e7832e006206ac4ed09d6370205ac5cf032501de19c851a80c700dc00c83a700c6064c0cf852f005204a42f24063874e0a2200ac07700c604f406a82ad00320054ad8850102dd005601481610ac600549b980f8802b0054031813100ee057418a91591bd2054c06f80b481ab018c00a815d02a2039c0b081ef0262035405a86b1073e1b4c28190f302dd039e0a8806300ee56c4281816e80ef018c036807702de039c0548029189205442af914281cf00a40b0806d0ac6450a03bc06d0222450a031c07702c2018c0b780ef002a057418982371b1d01de03b806302de04c45d6802880ef018c0b7801502ba0ed40a983b3016a0cc41d580290ac20e841ca8173104604c43e492b080c700540ae813d00ee05840d5875b00c60eac1d983b5016a054c1d0822d02965624073806d0d7611349bc4063835600dc00c850502a2018c00a815d00ee05840f980ef06260f8c68c878283e700dc49c8218835700dc00c85410a0a054203bc07702a2150403b815101de00540ae81ab00c7018c036407781de005403b815c80db4ea403640e9a75203a207cd3a901f107c69d4824883cb4ea426041d7a75227920ead3a91631074e9d48dbe834b4ea40d241d1a75251fa0e0d3a9125d06e69d4894883634ea447b41ada75214e20d4d3a90a75068e9d48ac6833f4ea4589419da7522f6a0c3d3a915e906169d48b6283074ea455d417ba75229520bcd3a9175d05be9d48bc882d74ea45a24167a7522f020b2d3a913f905869d48a0482bb4ea45b54153a7522b8a0a8d3a9180d04f69d4898c82634ea45f340f7a75229ca077d3a914f9030e9d48ad8816b4ea4594408fa7522c2a035d3a9144d019e9d488de80bb4ea4530404ba752) (q (ReplayFast.packedGroup 6 0x8a415480c500aa144c10442ab84a209042c785751cd6058412a4229805600bc00e8903030e03240638033041e5494114864503e101f610d864100fa55ea154c033019244d410580fb0192449c151c2a31b8a075c6e542a38326074485942a18a26002a14fc17904aa1be404742058b6a334a0d6c205035a299c747415189ee02561a48c4302a1023604a808c853b0254a6b4085812a0212035c09500d5018e04a8062804302540104131812a0d1a05ac095016902ee04a8130800702ec00140ef812a03ba083c095020d048e04a8122853737bc00141418282000a149ce3500050a4604a85a0851f0b5c00141398272000a138c09504e10a3604a84148517025415f42899bd6000a143c09505ed02e604a80b8850b21040014283812a3422005c003012a002a0f5c1eb000509fe04a8a06847308e4001427d812a2b7213dc09515ad09e604a92a684eb0e6c001426f812a2ae2134ca4d00050986525800284bb0aec001425b812a3bda12cc09513e5095e04a896684ab025413c4251812a235a126c0951769092604a8a1c848f02547274017812a005a038c0710005091620f800284870eec0014241812a267211fc095122508ee6f68002846b379c0014233812a2212117c095110108b604a887a845702546934221812a1b7210dc0951a3d086604a8760842f02542b74213812a31b2107c095257908361e78002840b253c00141ffaa42000a0fbd43d000507d604a915283e70254a2641f19d66000a0f4c095265907969de800283c32c4400141d59eba000a0e9c09518a1070660780028373450400141b1a246000a0d7c095075106b62a48002834b1abc00141a38d4e000a0cfc6a100050676366800283371a74001418d8d32000a0c5c68b0005061e3448002830b150c0014183812a2a4a0bdc095167d05e604a83d482df0254107416b812a0f6a0b3c61b0005059630f80028297025418e413b8c42000a097c6a5000504ae3568002824b1aac00141178d46000a013c095004d042e1bc8002820b32dc0648c6881f30d84001403f812a00fa07bc09512ce15d2078c0750efe06b2074c125049500b604a80030c4e00b409595212932114c6b485b51ec20502070c155001d037e04a8003073e1ac487985190a3e19bc286850f18ca115402980590016071c0b4801123822bbc14b85e281a300cc066c8b905322b12061c547000502fe29f8002817b526400140aba33a3212053c18b1bc5028e73e800281431804001409b812a000c34486010a8e32b40518e8502aa002c93640578cfa19fc02b40958832000a049c26704ca035c017813e811f015c0fa8abe811b0c7437c85a1209502162fc888480ef000c125808d063a07fc26e80910b42066c7e48e230b1635b2037c06f097a0152037c003011a092c18e85f100de3f246b685c51f8901be001808d1a36281a036c135177501ae01f8b5d15320ee45af4067851e284a031ca2f13862cfc04a8a9880bf197c331911880bb0564073404b9ed205747f3401580061a9c34480e6801f32b4001c05d000601bc00780152b620784025811d0faa026c92f87f90c9a0c540c340158006018c02f8015042604440bc401580ba0054001806f033e052c047405f80d6003c02e8067055a000c037806d00ba1f54417800f0c720ecc625805f0ee1019e02e800300de019c007406b80060174037800f00d6019e32481b10372042c725806680d7003c02e806b089225dc33d8de280d7075402e800f2b620784025811d01260ec202ec00300ba00fc035804b22cd01ae001805d00d605ac01b800f089a30ec03b406b802a0174001814b007d017601480a100ba0c4c04285f100d6029c0258561074205e498b8f4d030620dc19881e501a1029e007881d051e43947a68179034604d42818015033a02fc35f828a810b028402e80a70ac202140bc40a7814253bc02ec05d017a05ea050c003001e00dc31b844d03a60c7430e80cc813700dc00785f1014e563c07c406b80d6026c8b3819e8137000c1d98e4b01e101ae001800f0096158404d805d02f601ac074867f1f2e1b1c19582312671026e025855f0ac2003c055808f126e0422036c135011d018e0b580c3007d003e007806d035e0052007c0a10136000c0c3800f01be023c01b87cd00c5037e050809b033e030e01480bd8a1604ea055c32b076622ba050c04b228601b204cc3f700a501de00181e3030900463378ba5116644fa007c011000712c4001802900ee003c0ce83410345003e03b80990052000c05081e301860ef47dc8d43105e05943b7800f24a6560c3ea8173050a07cc4b888ad080a0f72050c00300ee00a405080c301ee3ee4a19882e81432924a174077813201dc0f18108813300dc0148077000600540f987d5025e20bc2598ec110c101ee665885c80ef000c03b804b14924572001c07b0006026431c8637002a02842818109022e03da04cc06d015600540d780de8007041404c80bd06ea07540b78167005215ac0f980030a8a42140c5825f15e20e347c4857d01c204220c5c5450a1a21d448f824282df15ac676416786ea02f40828e990ad60fbc1028fd88277442400a40bd8132041445b81d4813300dc055844d1e7e18741ba8098815700dc31580bd015600dcadb804b017a01b41b48014825f05e40c18371011d041609784b1020a00dc07c80290cfa) (ReplayFast.packedGroup 6 0x29b47ee400d800a062c095813b0496052c0068019207e3f6418a821a8033062c09286b504c2332c2b98c4503ce0972006c261000a052c00c84af00190066130863f09f90016002801900d218fc002826113bd00660c5812504c200f400f400980e6100c00c40058046021c004804f000a036413d813f26161b9c09d8d9a800b0024011807b008a085c00d80dd0009006e03d804f010e011413c813f00620d2400d802f001234f40e982170126022c011827d0596093c026813b00a101160278009010e008c03d930b0dce04ec5448d9b008a191a049c08b009e4704043839f29560e5419b80a68117013c8e0800904ae083c089817901160e62027c00900f6008c0278257189a009c544404f809e01ec31f404f80f6013c04a804f0012021c06780c901b2119405080931a7a05b40d98121024e0fcc134808700f613c4249933d037603ba050c4f70145013e0048023000a013c50a409382de34f2027c02300f6021c0508005001209e413d8093113a2b143318daf025609b409d8fdd059a013a049c27901fe34f2027c27b04f22274562866f0cc60cdc09283ef05050026043807b0046002413c827b042e03f4143889d009e024c0508ac50cc60cdc092812b050604ec76140938012021c13d807b1886126c04940a1a0da08bc071813b016e08ca028c0e3045e41a2027c00900f6085c11582d105a64234026cccb033a11f40504009810e05c4250804f00120784106863b03ba473c26f4009809e06742bb808702e2128424d813b00a20a9c026813705b2163c75d858701f6251407a8009028e04b2004c08700460014082885d21621b6c0f780090f55041614b8233047a3f7207ac2570795002600483b70786060a026c19d01ea01342d280ac80bf15f47c4404f81d2021c0b884a10936014412d807b0046145c28f805f0286013c7b081790c7e04120b8c051010e069435d86bd05c603d4026803704d202b2028c087006e01440d286bd1ee6021c03c8171043e029a0b8c1a50d7a1aec1348e54812714ac095405180a2021c09d84a1049e024c35d86bd07ee03d401b80bd015904b6833812d20c503be36d80ee825b39348308c6f1de903be0bc824920d9024e04384a10a560492043c07b03a2021c00f81b90c4e18e40778288810f071c3d28483024a069432f86510c4d01ee0c381b102ca04940e1803d84f6071c0b881bf18d204b2011c023007a0bec03d8087030e09d409283c11e05021e011803d010e099472f81c91262024c00e80d120fe4224082d06d020a3bf201ec023007a01ee13c827b1e4900f6011803d0316049435e86bb0256098403d809e807b062c09582612496063c0b2801e8047008c0c58261024a04ac07486bb0d7a00f492581650bb2007c10c812c807b0b8416f803d05ea492497881650259008e17d82b5030e09d409286bb0d7a008c04f41c784f607320e1c187036205940928197833a007a006c03700190416291825080f704ec00f400d81d2007c034805f020a03cc27681c7000a0ba40f5913d0386420c03d84f3032e15cc00681e71df907ae31f908c838f071c66583032119071e0348263006618fc84194cf2119065e0748c9d1f123e1466584f30e0231142b98f1f1efe079c12e8ec504ce148c4128004820b40fc0e1904280d305940d8405fa072007c325907d20fe059431f401f81d207440f5819703ae007c0348d35020a017c81c857d026a05ee18a817a80d307440748197003e075c034906f177e071a0f5c1d1246203a40f5821503ae07440f580e900d241ba0f5c40303ab03040158dfc83a30744086c10d01cd07460d880e903a217440c98dae83a304b4074c0e92111073607e87a524620a0a0b8c171145606fa074c1cd036205942e8907901d2088407e817081d307340d885d120f2174c0028187024a1af435d816504ea40f40b880e904d63f5a0e6c63f21110726132826700663a220e3d08900d241da0e1cccb22a104360df81710076043483c41bf837e01a40c98da4837f41cc0d58da882e3075c0e88da8828304a4123402582f20092033c7d50eee019a077c0fb033a06e40928d35069a3412046ce5f0bc101ce039819303ae36c203fc1d120a209dc7f040739b6a074484a405f9f0e075c7c1401980be425400c909280bf01a40eb9090805700ac0144025804a4074117402b80be04a402f80c903d603d401581cd005e0aa400780c50ada06440ac8e5700e5017e0f580f50056073406482a9001e031401991350a3206fc459805f00e7078c4c7405f8636075c1e9402b819207ac154800f018a15b4019913501ea03f4039801d0056319426381410d761afc31d805f0a32071c33088b3024a092c121814d011a22ac1d5807f01de072203fc24b0c82012c03f8311132d023606480c50ada084c155808c80bf00ac0a086bb03d6144c0b8815900be04920b8c1410d7607ac0ac81a48283032401981eb0056319407a930309c500ae0f582a9001e031407a802f0a2e147c330811d02b204940ea86bd1cee00ac0b8918f0656070c1eb915e805703f407a83f7005605040088143044a2242015c033003a00ac45c80c5018e00bc0fa824d19e606420f5c0c5019200cc0f5846b03e215cc15141f18552003a0f5c20904be0074019802b118607ac104825f00660324015802f003a240c0f880c9247d08260648033226a)))) (q (q (ReplayFast.packedGroup 6 0x1bd43de8061213e03c40d483bf0df10186117823304924d042b0912e8073000c0f286c1026615ac022803880bf383c13d8e651c2a0b2c02286c0805b10ec01b80070a32003c225850f0892041c02480210cce000c02f85271d0a06f41f991cb03f6443411f856b008a37440168085045d017e21d8037000e1464330800f0896143c2248107006a0174261804d009200841fb86bd073e0e9c0d181790312124c66480d500be018c6aa8dcf02f2018429180f304a23652030c52300c1018e6998d2103423582030c17904a248b46af405f81aa05e46648241213e357c6d88d491b2a148c04e405d800618fa000c0ed13f201d437786f10e96483c38980970002047c0818df51bee0bb4952405780061f5c87280570d95001602e800480b3058c0024051839e0012027c145000901360a4800480970564002404982be0012022c19f0009010e0cd8004803f06340024013825e0012005c1170009001e0aa8004800700140aa8005000e05940b3800300163194874812f0a32004c64d400b800a001c09781550a3d000e002810b000a001c001812f02ca059c0cf85f102aa003c00f85190a3e370c87981070016053c21782d105aa0b1c97c82530bb205e40048233047a2fc43a18281032601fa01dc04304ee0dba003c00502c6001a01ccd872189008e0ed816a800f061c0d1800f0d7a1aec12c80072a96043a003c021030e068c007800d000a001c0aa851f0a322b9c00580371d09001e007818703461af435d8259004609ec0e9859f000d008e0c381a30d7a003c35d82590042008c00682e7021d008e0028155001e061c0d186bd0d7609640a48023036a029408d80a903f651ec0af8021033a179c2f581d909f2089c78183970ae600a41188519050a00e42af802d0466361c68d403984aa0124825856102f500b6825864b2141008e0c381a30d7a003c35d825900420b7c17d859f03b10086085800480370cec151401380b2002a007c005018600e4007851f02b20152007c005002600840cf80c3184a003c6e6828900460804051857509f635ec0c98fe8801f00a4002800f004216cc08580390476004c00d80c30ad600ec016829f029a0a8a01dc00500360084612800f0762042c2f8806307ae019a011c289000a0a6c010800f0b66030c0cf810b007208ec0098dcd04de1b040d78c25029605240aa926d004619bc01d803f011a024201dc0050026030c010800f0b66067c08580390476373413786c1184a0ec484d8135046e2832007c005002600840cf801b0186042c313800f2af6086c536829b01ca35c408e926d0b1e082c1e282a0801f001406180130042189c612801b00760a7414d809b001e113c0aa941d054249b201dc0390026030c0a58fcb03ae3f1a01cc0130042006c061814b015617440b3824b0072320c051829d14da3f4201cc0050042004c06180ab02ce092c08587a9051a17442ec819f0336006c0a58517017a147c3378029054a04740aa89dd01b20a7453688b30201004e010801b018603e401b81650062004c249802902a202f40518a6d07ae01ba018c005018612840694013800a006c018829d0296030c07c824b14da3f2c0d487bd0dea3f1c6b680370042067c085805501da10ec97080750072004c7119451016500c6002803701f200840b2819f0186042c14d80b11d76003c2c3823502aa49b42ba84bf01b600c2010c005004200ec0388159035900ee002802101f2092c00d8a6d02960a7401d803d02163f444398174807b0014061849501a500ee00280210186006c14e80f914da052c1258fcb03521eec39a80370956555c0af8159029a388c7b28e8d1da6069c8cf4021800a030c01080e100e1008600d814b053a15ac032905a8037046400d80f903c5006e010801b000a15dc061810b00760474014851f0abe328c21787d522aa1e0c01e864101724c2410d403d86963b92010c01b0232078c07c8021023a00ee0028577021602240f9806128950086002811903c603e400d85770186147c28c83fd0cde00ec01e80d925de008402281e90292076c00585e1188601da022c00501b2035c06580c30496042c0b481df1956079c03e804a804300142bb801b03c600ec01e80c30a3e03e4125810b0296057c250856b004233c44e7815d058100f600280c30a32143c33786610a3e042c6f2819102de05a425081a30d7a07d201dc005018614640f1851f003604641fe80f90216031c06280c900f2379497781690016310c018c26700ed008e00280c30a32143c28f810b23823044459836702d1007e01b80c303a9006e2bb81b7000a15dc00d80c30ad6042c1168179191e007c08c8203025202f40618d01248602bc00586bd00760a4a00fc005018600a42bb856b0216006c1168179191e05240f6855f0df200fc14893808037030c0148577029615ac00d83130abe347482b401b8aee030c2b5814b062200fc82b816101f2092c10d8fcc80273f341228f9b051e004a002c0c3000900661cf81f4801b1af435d82fb013e0bd49578130800b0014006818703620594092814b032d003600680050032052c00f4019833a0494330851703720674006810d1a6a4d9a006c00d01f20014125814b003209fc7e0957b22b2086a00cc005029602dc091823d1f810036002818b04c204ac074813b0496003431f8493012a13dc28f814100be) (q (ReplayFast.packedGroup 5 0x67400583f72b3a02b478881ff0ad612ac0b991c10a1200a41b9863f004a0fac1d5802d0072010401a8839011d00e6022800b007220e409e4039833a002c13980390afa406201cc1fd22b201aa01ac04102f615845ea402d8c7e01144e74023802e1aec35e8259014e00cc00e80370042002c06480d904ae09ec06683f7114a3c44056401f802e00dc01086bd008a1aec005801f012a033c06480d904ae09ec2328dff001e029c01e802f07ee03340118cd5231e0004788401f8d7a1aec00f8259001d007e007801708ce000c01b80f90042011400f800b014e00f42cf800d003a179c0168645018e035c0568de50b9900b6011801d002e00dc01086bd0d6a007c35d800b07ee09e46f286e102d2144c1114023802e011400584ac802f008435e8045003e1aec005800f04b200b400b859f004600346f08c28805b1aec35e800f04b2011400580e7000a071c918809880471aec35e8021001e0964022801f0016005c2cf800d0bd5005e02286bb01f24d24aaa82388023070400180c30272163c0f191e122c50006224843b089600dc00385190cce143c0108049009a003c08380350002087c14a8299044a005c0118039005a05d426e849301220944008402d800e1464007844b0a1e10ec2248107006a0004112821f0cce00dc0168039802e012474282c9081e01140ba402d800e1464007844b0a1e10ec2248107006a000402e8299002e089410f82a7009a0124001802d0692124c0fb80710d7a0a2c123402d81e600b44fc80750de2483c38980391cda0244078403981e6025c0cc819502ae31dc01d402d81e634e4692802d033206840ca8d62805b308c0818d54800310ec01b800700521464330800f0896143c2248107006a0174261804d009200842178003005a1aec0d185f1092635340008179007207742b58575251615dc10380db09d209ec742826705b208c403080571a160144008c0111b29015e6a68b0700a30144174901280a303cc68581a90f72071402880570b59014613881771eb500e60108179001e01340248029006e000c051805b053e157c01c821d04ce383c15a82e50a4e02ec02891430465014637c8db704ee03ac798922d1da900e628c86610042000c02681790d76068c2f8800f020e0124337866b0cce00a401b8e6504fa0b540308db71a161be4008c0ed13f203c2000c5190d761afc007850f020e00d410882a7009a0124010866700060dfc02893ef11ea3d8400880f7059e06640008dd2805b00dc00380290a321984007844b0892041c02e804d00920084337866b0cce10bc001805f005a00e435e839f074e068c0bc8e850be2124c07689f900ea) (ReplayFast.packedGroup 4 0x2c00681a30cc2061c0028518801b00242bb8179001a15ac647400d801200342bb856b0022005c20180c10056014a00bc00904a205842bb856b001a0044686804302d2379406c801a8023002412881611a1a010c027804b0a26372c10281f91fce149453482770bb220e2006c0090aee05e428f804b0ad6323c12881611b9606ac855400980120954144800904aa02fc00f80030012095405f80ab1502094400585871d7600342ba80db03a60124313826702a60242006c003017e039c0258070801305e400680110012000c05f802280230a24004c009007e2afc0058011011d00360048037001a0a2455f8ba70d0204448cd400d830a007a004c179001600340018017017e161c0a8820b009200240008054802f00340bc80c300062a0400b8001004702ac0248072802f000c28f81410ad6025437c400d851204240bc856b018600a40068f5902fa05fc0c09265213a3e3c4179173065a0e0c0238c2718e50036144800b02e6470400686f9023a2fdc28f851903ee32a424980d92269003664780b48017003c00b800b001a007e00080070a3d003600b86bb0d7a09640538033003a03e4010800d003e01140ce800b004600b40138279019a37942b984ab04560be42f48024805b005c35d86bd04b2029c00e80f90042003400f8037008a))) (q (ReplayFast.packedGroup 3 0x20460f8001030a002c0d1818b01b2198c0028019001d001e0048059000e1462004c00100161984001c0c30345000600980010062012c004815b0a3d0006009800d00420014001800f020e029c00e802f00660cdc068829907e61cac5778191025202f400081688007003431380030512078c009800d0042189c0078107000a002c06f8129023a370c2f8899b00da532c19490110975003600286b10016072c00740098186012c029851f0056100a002c021000a000c004857701860124003851f0ad6000405582a2800b00241df80050016070407c800902f200341288233045e020c08a87d6801b061464740058186) (q (ReplayFast.packedGroup 1 0x1600280070511001600480050186012c28c4005800a000400580c3002900160048001000a002c0c281a30a2e362428c818b0876385406780d904ae) (ReplayFast.packedGroup 0 0x16000400281870005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38717 : (runProg 6 (evenMask 217) (s38717,get4 s38717 0) p38717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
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
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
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
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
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
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h40 h47 h54 h55 h56 h63 h64 h76 h84 h90 h106 h107 h109 h110 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u12 := (R u76 Z546 76)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38717 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3832,(R Z7589 u28 28),(R u1 Z5 1)⟩,⟨(R u76 Z791 76),Z5045,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1650,Z5841,Z1650,Z1650⟩,⟨Z2674,Z6919,Z2674,Z2674⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4228,(R Z7757 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u20 Z994 20) u28 28),Z5420,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1827,Z6248,Z1827,Z1827⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7070,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z387,(R Z4480 u107 107),Z387,Z387⟩,⟨(R u71 Z1172 71),Z5527,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 (R u40 Z2042 40) 56),Z6632,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3378,Z7258,Z3378,Z3378⟩⟩,⟨⟨Z618,(R Z4695 u117 117),Z618,Z618⟩,⟨Z1461,(R Z5675 u107 107),Z1461,Z1461⟩,⟨Z2486,Z6809,Z2486,Z2486⟩,⟨Z3614,(R Z7445 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3875,Z7636,(R u65 Z24 65)⟩,⟨(R u65 Z845 65),Z5224,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),(R Z5992 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2706,(R Z6945 u55 55),Z2706,Z2706⟩⟩,⟨⟨Z288,(R Z4336 u107 107),(R Z7794 u47 47),Z288⟩,⟨(R Z1073 u117 117),Z5441,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1860,Z6324,Z1860,Z1860⟩,⟨Z3115,(R Z7127 u55 55),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z467 76),Z4532,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1232 u120 120),(R Z5568 u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2193,Z6724,Z2193,Z2193⟩,⟨Z3428,Z7298,Z3428,Z3428⟩⟩,⟨⟨Z657,Z4954,Z657,Z657⟩,⟨(R u126 Z1536 126),Z5700,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2548 121),(R Z6838 u55 55),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3649,(R Z7483 u47 47),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4064,(R Z7695 u28 28),(R u1 Z40 1)⟩,⟨(R u26 Z882 26),Z5252,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1744,Z6060,Z1744,Z1744⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6981 u55 55),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),Z4372,(R (R Z7850 u47 47) u55 55),(R u71 Z318 71)⟩,⟨Z1107,(R Z5475 u107 107),Z1107,Z1107⟩,⟨(R (R Z1921 u109 109) u117 117),Z6424,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z7178 u28 28),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4607 u107 107) u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5602,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6751,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3505,Z7332,Z3505,Z3505⟩⟩,⟨⟨(R Z701 u110 110),(R Z4983 u109 109),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u63 Z1569 63),Z5736,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2613,Z6863,Z2613,Z2613⟩,⟨Z3733,(R Z7512 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z88,(R Z4108 u117 117),(R Z7733 u28 28),Z88⟩,⟨(R Z964 u84 84),(R Z5283 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1790,(R Z6168 u55 55),Z1790,Z1790⟩,⟨(R u121 Z2956 121),Z7012,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4422,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1127,Z5501,Z1127,Z1127⟩,⟨(R (R Z1972 u104 104) u110 110),Z6528,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3324,Z7227,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z590 76),(R Z4644 u109 109),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1378,(R Z5634 u117 117),Z1378,Z1378⟩,⟨(R u62 Z2356 62),Z6772,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3564,(R Z7382 u55 55),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z745 71),Z5007,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1614,(R Z5805 u107 107),Z1614,Z1614⟩,⟨Z2658,Z6890,Z2658,Z2658⟩,⟨Z3784,Z7548,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R (R Z7594 u28 28) u47 47),(R u1 Z12 1)⟩,⟨Z800,Z5209,Z800,Z800⟩,⟨Z1654,Z5855,Z1654,Z1654⟩,⟨(R u56 Z2678 56),Z6923,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4246,(R (R Z7765 u28 28) u55 55),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1038,Z5425,Z1038,Z1038⟩,⟨(R u40 Z1831 40),Z6268,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u121 Z3046 121),(R Z7081 u55 55),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4488,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,Z5535,Z1182,Z1182⟩,⟨Z2083,(R Z6664 u47 47),Z2083,Z2083⟩,⟨Z3385,(R Z7271 u55 55),Z3385,Z3385⟩⟩,⟨⟨Z625,(R Z4714 u117 117),Z625,Z625⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5681 u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2502 u104 104) u110 110),Z6816,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3618,(R (R Z7450 u28 28) u47 47),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3879,(R (R Z7649 u28 28) u47 47),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),Z5235,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1703 65),Z6008,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6955,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z293,Z4344,(R Z7802 u55 55),Z293⟩,⟨Z1077,Z5447,Z1077,Z1077⟩,⟨Z1868,Z6356,Z1868,Z1868⟩,⟨(R Z3119 u122 122),(R Z7142 u47 47),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z4540 u117 117),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5582 u117 117),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2210 u47 47),Z6734,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3445,Z7307,Z3445,Z3445⟩⟩,⟨⟨Z665,Z4960,Z665,Z665⟩,⟨(R Z1547 u90 90),(R Z5719 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2584 u58 58),(R Z6844 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3670,Z7489,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4080,Z7701,(R u1 Z44 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5259 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u106 Z1752 106),Z6076,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6990,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4386 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1112,(R Z5481 u109 109),Z1112,Z1112⟩,⟨(R u40 Z1925 40),(R Z6448 u55 55),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),Z7195,(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4616 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1355,(R Z5618 u107 107),Z1355,Z1355⟩,⟨Z2285,Z6755,Z2285,Z2285⟩,⟨Z3515,(R Z7340 u47 47),Z3515,Z3515⟩⟩,⟨⟨Z705,Z4991,Z705,Z705⟩,⟨Z1581,(R Z5748 u117 117),Z1581,Z1581⟩,⟨Z2640,(R Z6868 u55 55),Z2640,Z2640⟩,⟨Z3739,Z7516,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4195,(R (R Z7738 u28 28) u47 47),(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,(R (R Z5288 u109 109) u117 117),Z969,Z969⟩,⟨(R Z1813 u107 107),Z6184,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2960 121),(R Z7024 u47 47),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4443,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1135 7),(R Z5512 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1977,(R Z6548 u28 28),Z1977,Z1977⟩,⟨Z3333,Z7239,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z594 76),Z4656,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1388,Z5645,Z1388,Z1388⟩,⟨(R u62 Z2368 62),Z6793,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3572,(R Z7408 u47 47),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z751 71),(R Z5024 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5817 u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2662,Z6894,Z2662,Z2662⟩,⟨Z3801,(R Z7563 u55 55),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R Z7602 u47 47),(R u1 Z16 1)⟩,⟨Z811,(R Z5214 u109 109),Z811,Z811⟩,⟨Z1658,Z5960,Z1658,Z1658⟩,⟨(R u20 Z2682 20),(R Z6929 u47 47),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z261,Z4316,Z7769,Z261⟩,⟨Z1047,Z5431,Z1047,Z1047⟩,⟨Z1846,Z6288,Z1846,Z1846⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7092 u47 47),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4500 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5555 u107 107) u117 117),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u106 Z2164 106),(R (R Z6708 u47 47) u55 55),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3412,(R Z7282 u55 55),Z3412,Z3412⟩⟩,⟨⟨(R Z647 u109 109),Z4925,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1487,Z5687,Z1487,Z1487⟩,⟨Z2507,Z6822,Z2507,Z2507⟩,⟨Z3633,Z7461,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R Z7659 u55 55),(R u65 Z32 65)⟩,⟨Z864,Z5241,Z864,Z864⟩,⟨Z1713,(R Z6028 u55 55),Z1713,Z1713⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z6961 u28 28),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z297,(R Z4353 u117 117),(R Z7822 u55 55),Z297⟩,⟨(R Z1097 u30 30),Z5452,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1876,Z6380,Z1876,Z1876⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7154,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4590 u107 107) u109 109),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1274 121),Z5591,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2248,Z6740,Z2248,Z2248⟩,⟨Z3469,Z7311,Z3469,Z3469⟩⟩,⟨⟨(R Z677 u30 30),Z4968,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1556,(R Z5725 u109 109),Z1556,Z1556⟩,⟨Z2596,Z6849,Z2596,Z2596⟩,⟨Z3692,Z7494,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4092 u109 109),Z7714,(R u65 Z64 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5263,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1757,Z6108,Z1757,Z1757⟩,⟨(R u57 Z2940 57),(R Z6994 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4398,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1116,(R Z5486 u109 109),Z1116,Z1116⟩,⟨Z1931,Z6468,Z1931,Z1931⟩,⟨(R u126 Z3306 126),Z7203,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4627 u109 109),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1363 u28 28),(R Z5623 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2300,(R Z6761 u47 47),Z2300,Z2300⟩,⟨Z3522,(R Z7355 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z716 7),Z4996,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1591,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1591,Z1591⟩,⟨Z2645,(R Z6881 u47 47),Z2645,Z2645⟩,⟨Z3760,(R Z7521 u55 55),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4203,(R Z7742 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z976 20),(R Z5294 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1817 u107 107),Z6200,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7044,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4455 u117 117),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u7 Z1146 7),Z5516,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),Z6572,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3352,Z7246,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z598 76),Z4666,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1392,Z5656,Z1392,Z1392⟩,⟨(R (R Z2451 u109 109) u127 127),Z6797,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3593,Z7417,Z3593,Z3593⟩⟩,⟨⟨(R Z779 u12 12),(R Z5030 u109 109),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1637,(R Z5823 u109 109),Z1637,Z1637⟩,⟨Z2666,Z6899,Z2666,Z2666⟩,⟨Z3808,(R Z7578 u28 28),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R Z7627 u47 47),(R u65 Z20 65)⟩,⟨(R u1 Z825 1),(R Z5218 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1672 1),Z5976,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u20 Z2686 20),Z6937,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z269,Z4322,(R Z7781 u55 55),Z269⟩,⟨Z1054,Z5436,Z1054,Z1054⟩,⟨Z1853,Z6304,Z1853,Z1853⟩,⟨Z3104,Z7100,Z3104,Z3104⟩⟩,⟨⟨(R u65 Z431 65),(R Z4523 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1222,(R (R Z5562 u109 109) u117 117),Z1222,Z1222⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6717,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3422,(R Z7292 u55 55),Z3422,Z3422⟩⟩,⟨⟨Z652,Z4931,Z652,Z652⟩,⟨Z1498,Z5693,Z1498,Z1498⟩,⟨(R u121 Z2535 121),Z6832,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3642,Z7470,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3947,(R Z7690 u28 28),(R u1 Z36 1)⟩,⟨(R u20 Z877 20),Z5247,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1736 u42 42),Z6044,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u126 Z2816 126),(R Z6972 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4362,(R Z7830 u47 47),(R u7 Z309 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5460 u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1893,Z6408,Z1893,Z1893⟩,⟨(R u126 Z3199 126),(R Z7167 u47 47),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z519,(R Z4598 u107 107),Z519,Z519⟩,⟨(R u121 Z1280 121),Z5596,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6747 u55 55),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3473,(R Z7322 u28 28),Z3473,Z3473⟩⟩,⟨⟨Z686,Z4977,Z686,Z686⟩,⟨Z1564,(R Z5730 u109 109),Z1564,Z1564⟩,⟨(R Z2608 u122 122),(R Z6855 u55 55),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3725,Z7501,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4100,(R Z7729 u55 55),(R u65 Z68 65)⟩,⟨(R u20 Z926 20),(R Z5278 u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1770,Z6128,Z1770,Z1770⟩,⟨(R u57 Z2947 57),(R Z6999 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4408 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1123,Z5492,Z1123,Z1123⟩,⟨Z1956,Z6500,Z1956,Z1956⟩,⟨Z3319,Z7216,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4635 u109 109) u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1372,(R (R Z5628 u109 109) u117 117),Z1372,Z1372⟩,⟨(R (R Z2319 u47 47) u61 61),Z6766,(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨Z3530,(R Z7367 u47 47),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z736 71),(R Z5003 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1603 u127 127),(R (R Z5798 u107 107) u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2649,Z6886,Z2649,Z2649⟩,⟨Z3776,(R (R Z7528 u28 28) u47 47),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4219 u107 107),(R Z7750 u28 28),(R u76 Z185 76)⟩,⟨(R u20 Z983 20),Z5301,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1822,(R Z6232 u55 55),Z1822,Z1822⟩,⟨(R u57 Z3021 57),Z7059,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4469,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),(R Z5523 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),(R Z6592 u47 47),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3372,(R (R Z7254 u28 28) u47 47),Z3372,Z3372⟩⟩,⟨⟨Z605,(R Z4680 u117 117),Z605,Z605⟩,⟨(R u76 Z1430 76),Z5661,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u40 Z2465 40),Z6804,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3609,(R Z7434 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R Z784 u12 12),Z5037,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1642,(R Z5830 u109 109),Z1642,Z1642⟩,⟨(R u20 Z2670 20),Z6909,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3827,(R Z7585 u47 47),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R Z7590 u28 28),(R u1 Z6 1)⟩,⟨(R u76 Z795 76),Z5049,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1651,(R Z5843 u117 117),Z1651,Z1651⟩,⟨(R u20 Z2675 20),Z6920,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4231,(R (R Z7758 u28 28) u55 55),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5422 u107 107),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1828,Z6252,Z1828,Z1828⟩,⟨(R u57 Z3032 57),Z7073,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4482 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R Z5528 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z6644 u47 47),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3380,(R Z7262 u47 47),Z3380,Z3380⟩⟩,⟨⟨Z620,(R Z4696 u117 117),Z620,Z620⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5676 u107 107) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2487,Z6811,Z2487,Z2487⟩,⟨Z3615,(R Z7446 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3876,Z7637,(R u65 Z25 65)⟩,⟨(R u65 Z847 65),Z5228,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1698 65),Z5996,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2713 u120 120),Z6948,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z289,(R Z4340 u109 109),(R (R Z7795 u47 47) u55 55),Z289⟩,⟨(R Z1074 u117 117),Z5443,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1864,(R Z6340 u47 47),Z1864,Z1864⟩,⟨Z3116,(R Z7129 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z4534,(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5570,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2198,Z6727,Z2198,Z2198⟩,⟨Z3430,Z7300,Z3430,Z3430⟩⟩,⟨⟨Z659,Z4955,Z659,Z659⟩,⟨(R u126 Z1541 126),(R Z5703 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2560,(R Z6839 u28 28),Z2560,Z2560⟩,⟨Z3651,(R Z7485 u55 55),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4068,(R (R Z7696 u28 28) u55 55),(R u1 Z41 1)⟩,⟨(R u26 Z884 26),Z5253,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u106 Z1746 106),(R Z6064 u28 28),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6982 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4374,(R Z7851 u55 55),(R u71 Z319 71)⟩,⟨Z1108,(R Z5476 u107 107),Z1108,Z1108⟩,⟨(R (R Z1922 u109 109) u117 117),Z6428,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),Z7179,(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4608 u107 107) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5604 u117 117),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u106 Z2282 106),Z6752,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3509,(R Z7333 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R Z702 u110 110),Z4984,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u63 Z1572 63),Z5741,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2623,Z6865,Z2623,Z2623⟩,⟨Z3735,Z7513,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4114,(R Z7734 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z966 u84 84),(R Z5285 u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1791,Z6172,Z1791,Z1791⟩,⟨(R u121 Z2957 121),(R Z7015 u55 55),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4424,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1128,(R Z5504 u117 117),Z1128,Z1128⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6532 u55 55),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3325,(R Z7228 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z591 76),Z4650,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1379,Z5636,Z1379,Z1379⟩,⟨(R u62 Z2358 62),(R Z6778 u55 55),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3566,(R Z7392 u47 47),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z746 71),(R Z5008 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5807 u107 107) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2659,(R Z6891 u28 28),Z2659,Z2659⟩,⟨Z3786,(R Z7549 u47 47),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3858,(R Z7595 u28 28),(R u1 Z13 1)⟩,⟨(R u76 Z802 76),Z5210,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1655,(R Z5858 u117 117),Z1655,Z1655⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6925,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4247,(R (R Z7766 u28 28) u47 47),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1041,Z5426,Z1041,Z1041⟩,⟨(R u40 Z1835 40),Z6272,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u121 Z3048 121),Z7082,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4490,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u20 Z1187 20),Z5540,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u57 Z2095 57),(R Z6672 u55 55),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3386,Z7274,Z3386,Z3386⟩⟩,⟨⟨Z628,(R Z4715 u117 117),Z628,Z628⟩,⟨Z1481,(R Z5682 u109 109),Z1481,Z1481⟩,⟨(R Z2503 u110 110),(R Z6817 u55 55),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3619,(R Z7451 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R Z7650 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R Z5238 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1704 65),Z6016,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6956 u47 47),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z294,Z4346,(R Z7812 u47 47),Z294⟩,⟨Z1079,Z5448,Z1079,Z1079⟩,⟨(R Z1869 u104 104),Z6360,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z3120 u122 122),Z7145,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z4546,(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5587,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2212 u47 47),Z6735,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3446,Z7308,Z3446,Z3446⟩⟩,⟨⟨Z667,(R Z4962 u117 117),Z667,Z667⟩,⟨Z1553,(R Z5720 u107 107),Z1553,Z1553⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6845 u28 28) u47 47),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3689,Z7490,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4086 u107 107),(R Z7702 u47 47),(R u1 Z45 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5260 u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u106 Z1753 106),(R Z6092 u47 47),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u56 (R u40 Z2897 40) 56),(R Z6991 u55 55),(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4391 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1113,(R Z5482 u109 109),Z1113,Z1113⟩,⟨(R u40 Z1926 40),Z6452,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R Z7199 u47 47),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4623 u109 109),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1358,(R Z5619 u107 107),Z1358,Z1358⟩,⟨(R u76 Z2286 76),Z6756,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3517,(R Z7342 u55 55),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z707 7),(R Z4993 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1582,(R (R Z5789 u107 107) u109 109),Z1582,Z1582⟩,⟨Z2642,(R Z6878 u47 47),Z2642,Z2642⟩,⟨Z3756,Z7518,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4196,(R Z7739 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z971 20),(R Z5290 u109 109),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1814,Z6188,Z1814,Z1814⟩,⟨(R u121 Z2961 121),(R Z7031 u47 47),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4446,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1137 7),(R Z5513 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z6556 u28 28),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z3335,Z7240,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z595 76),(R Z4658 u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1389,(R Z5648 u117 117),Z1389,Z1389⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6794,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3575,Z7411,Z3575,Z3575⟩⟩,⟨⟨Z754,(R (R Z5025 u107 107) u117 117),Z754,Z754⟩,⟨Z1633,(R Z5818 u109 109),Z1633,Z1633⟩,⟨Z2663,Z6895,Z2663,Z2663⟩,⟨Z3803,Z7567,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3862,(R Z7604 u55 55),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),Z5215,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,Z5964,Z1659,Z1659⟩,⟨(R u56 Z2683 56),(R Z6931 u55 55),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z265,Z4318,Z7772,Z265⟩,⟨Z1049,Z5432,Z1049,Z1049⟩,⟨Z1847,(R Z6292 u55 55),Z1847,Z1847⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7095,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4506,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u56 Z1197 56),(R Z5557 u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u106 Z2171 106),(R Z6712 u55 55),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3413,(R Z7287 u47 47),Z3413,Z3413⟩⟩,⟨⟨(R Z649 u109 109),Z4926,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1495,Z5688,Z1495,Z1495⟩,⟨(R u57 Z2509 57),(R Z6829 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3635,Z7464,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3884,(R Z7672 u55 55),(R u65 Z33 65)⟩,⟨(R u26 (R u20 Z866 20) 26),Z5242,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z1724,Z6032,Z1724,Z1724⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z6964,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z298,(R Z4354 u117 117),(R Z7827 u47 47),Z298⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5456 u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1879,(R Z6392 u47 47),Z1879,Z1879⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u54 54) u58 58) u61 61) 62) u64 64),(R Z7155 u47 47),(R (R u62 (R (R (R (R Z3194 u30 30) u54 54) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u54 54) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4594 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1276 121),Z5592,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2250,Z6741,Z2250,Z2250⟩,⟨Z3470,Z7314,Z3470,Z3470⟩⟩,⟨⟨Z679,(R Z4971 u109 109),Z679,Z679⟩,⟨(R u63 Z1557 63),(R Z5726 u109 109),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2598,Z6850,Z2598,Z2598⟩,⟨Z3696,Z7497,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4094,(R Z7715 u47 47),(R u65 Z65 65)⟩,⟨Z917,(R Z5264 u117 117),Z917,Z917⟩,⟨(R u106 Z1758 106),Z6112,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u57 Z2941 57),(R Z6995 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4400,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1118,Z5488,Z1118,Z1118⟩,⟨Z1933,Z6472,Z1933,Z1933⟩,⟨(R (R Z3315 u120 120) u127 127),Z7204,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4628 u109 109),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1364 u28 28),(R Z5625 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2304,Z6762,Z2304,Z2304⟩,⟨Z3524,(R Z7356 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z719 7),Z4997,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1600,(R (R Z5794 u107 107) u109 109),Z1600,Z1600⟩,⟨Z2646,(R (R Z6882 u47 47) u55 55),Z2646,Z2646⟩,⟨Z3762,(R Z7524 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z141,Z4204,(R Z7744 u28 28),Z141⟩,⟨(R u20 Z977 20),Z5296,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1818,Z6208,Z1818,Z1818⟩,⟨Z3018,(R Z7050 u47 47),Z3018,Z3018⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4456 u117 117),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u71 Z1158 71),(R Z5517 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),Z6576,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3353,(R Z7247 u55 55),Z3353,Z3353⟩⟩,⟨⟨Z599,Z4667,Z599,Z599⟩,⟨Z1393,Z5657,Z1393,Z1393⟩,⟨(R (R Z2452 u107 107) u127 127),Z6799,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3594,Z7423,Z3594,Z3594⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5032 u109 109) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1638,(R (R Z5824 u109 109) u117 117),Z1638,Z1638⟩,⟨(R u56 Z2667 56),(R Z6900 u55 55),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3809,Z7579,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R Z7629 u55 55),(R u65 Z21 65)⟩,⟨(R u1 Z827 1),Z5220,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1689 65),Z5980,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2694,Z6939,Z2694,Z2694⟩⟩,⟨⟨Z270,Z4324,(R Z7786 u55 55),Z270⟩,⟨Z1060,Z5437,Z1060,Z1060⟩,⟨Z1854,Z6308,Z1854,Z1854⟩,⟨Z3105,Z7101,Z3105,Z3105⟩⟩,⟨⟨Z436,(R Z4524 u109 109),Z436,Z436⟩,⟨(R Z1229 u84 84),(R Z5564 u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6719,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3424,Z7293,Z3424,Z3424⟩⟩,⟨⟨Z653,(R Z4933 u117 117),Z653,Z653⟩,⟨Z1499,(R Z5694 u117 117),Z1499,Z1499⟩,⟨(R u121 Z2541 121),Z6835,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3644,(R Z7471 u47 47),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3966,(R Z7691 u28 28),(R u1 Z37 1)⟩,⟨(R u26 (R u20 Z878 20) 26),(R Z5249 u107 107),(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨(R u106 Z1740 106),Z6048,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u126 Z2818 126),Z6976,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4363,(R (R Z7831 u47 47) u55 55),(R u7 Z314 7)⟩,⟨Z1103,Z5462,Z1103,Z1103⟩,⟨Z1898,(R Z6412 u28 28),Z1898,Z1898⟩,⟨(R u126 Z3201 126),Z7173,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4602 u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1282 u90 90),(R Z5599 u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2268 u12 12) u42 42),Z6748,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3498,Z7325,Z3498,Z3498⟩⟩,⟨⟨Z689,Z4979,Z689,Z689⟩,⟨Z1565,Z5732,Z1565,Z1565⟩,⟨(R Z2610 u122 122),Z6856,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3727,Z7503,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4102,(R Z7730 u47 47),(R u65 Z69 65)⟩,⟨Z943,(R Z5279 u107 107),Z943,Z943⟩,⟨Z1773,Z6136,Z1773,Z1773⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7003,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z4414,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1124,Z5494,Z1124,Z1124⟩,⟨Z1957,Z6508,Z1957,Z1957⟩,⟨Z3321,(R Z7217 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4636 u109 109) u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1373,(R Z5630 u109 109),Z1373,Z1373⟩,⟨(R Z2320 u61 61),Z6767,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3531,(R Z7369 u55 55),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z739 71),(R Z5004 u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1604 u127 127),(R Z5800 u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2651,Z6887,Z2651,Z2651⟩,⟨Z3778,(R Z7529 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4224 u109 109),(R (R Z7751 u28 28) u47 47),(R Z190 u84 84)⟩,⟨(R u20 Z986 20),Z5305,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u40 Z1823 40),Z6236,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u57 Z3022 57),Z7061,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4470,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),(R Z5524 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),(R Z6600 u55 55),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3373,(R Z7255 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z606,Z4686,Z606,Z606⟩,⟨(R u76 Z1439 76),(R (R Z5672 u107 107) u109 109),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u40 Z2469 40),(R Z6805 u55 55),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3610,Z7437,Z3610,Z3610⟩⟩,⟨⟨(R u76 Z785 76),(R Z5038 u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1643,(R (R Z5833 u109 109) u117 117),Z1643,Z1643⟩,⟨(R u56 Z2671 56),Z6911,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3828,Z7586,Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3835,(R Z7591 u28 28),(R u1 Z7 1)⟩,⟨(R u76 Z796 76),(R Z5052 u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1652,Z5845,Z1652,Z1652⟩,⟨(R u20 Z2676 20),Z6921,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4232,(R (R Z7763 u28 28) u47 47),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R Z5423 u109 109),Z1023,Z1023⟩,⟨(R u40 Z1829 40),(R Z6256 u28 28),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u57 Z3033 57),Z7075,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4484 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),Z5530,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z6648,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z3382,(R Z7264 u55 55),Z3382,Z3382⟩⟩,⟨⟨Z621,Z4702,Z621,Z621⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5678 u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2490,Z6814,Z2490,Z2490⟩,⟨Z3616,(R Z7447 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3877,Z7639,(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R Z5231 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),Z6000,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6949 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z290,Z4342,(R Z7796 u55 55),Z290⟩,⟨(R Z1075 u117 117),(R Z5445 u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1865 u104 104),(R Z6348 u55 55),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z3117,(R Z7130 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u106 Z473 106),Z4536,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5575,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2204,(R Z6730 u55 55),Z2204,Z2204⟩,⟨Z3441,Z7303,Z3441,Z3441⟩⟩,⟨⟨Z661,(R Z4958 u109 109),Z661,Z661⟩,⟨(R u126 Z1542 126),(R (R Z5717 u107 107) u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6840 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3663,(R Z7486 u47 47),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4074,Z7698,(R u1 Z42 1)⟩,⟨Z897,(R Z5254 u117 117),Z897,Z897⟩,⟨(R u106 Z1749 106),Z6068,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6988,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4376,(R (R Z7852 u47 47) u55 55),(R u71 Z320 71)⟩,⟨Z1109,(R (R Z5477 u107 107) u117 117),Z1109,Z1109⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6440 u47 47),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z7192 u28 28),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4614 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1341,Z5606,Z1341,Z1341⟩,⟨(R u106 (R u76 Z2283 76) 106),Z6753,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3510,Z7334,Z3510,Z3510⟩⟩,⟨⟨(R Z703 u110 110),Z4985,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1574,(R Z5743 u117 117),Z1574,Z1574⟩,⟨(R Z2634 u55 55),(R Z6866 u47 47),(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3737,Z7514,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4115,(R Z7735 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z967 u84 84),(R Z5286 u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1792,Z6176,Z1792,Z1792⟩,⟨(R u121 Z2958 121),Z7018,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4434 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,Z5509,Z1129,Z1129⟩,⟨(R Z1975 u110 110),(R Z6536 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3326,(R Z7237 u55 55),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z592 76),Z4652,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1381,(R Z5639 u117 117),Z1381,Z1381⟩,⟨(R u62 Z2362 62),Z6782,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3568,Z7400,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z748 71),Z5010,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5809 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2660,Z6892,Z2660,Z2660⟩,⟨Z3787,(R Z7551 u55 55),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3859,(R (R Z7596 u28 28) u55 55),(R u1 Z14 1)⟩,⟨(R u76 Z803 76),Z5211,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1656,(R Z5864 u117 117),Z1656,Z1656⟩,⟨Z2680,Z6926,Z2680,Z2680⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4248,(R (R (R Z7767 u28 28) u47 47) u55 55),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,(R Z5427 u117 117),Z1044,Z1044⟩,⟨(R u40 Z1836 40),Z6280,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u121 Z3059 121),Z7084,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4494,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u56 Z1191 56),(R Z5552 u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6692 u47 47),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3388,Z7276,Z3388,Z3388⟩⟩,⟨⟨Z631,(R Z4716 u117 117),Z631,Z631⟩,⟨Z1484,(R (R Z5683 u109 109) u117 117),Z1484,Z1484⟩,⟨(R (R Z2504 u104 104) u110 110),Z6818,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3620,Z7454,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,Z7654,(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R Z5239 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1706,(R Z6020 u47 47),Z1706,Z1706⟩,⟨Z2738,(R Z6958 u55 55),Z2738,Z2738⟩⟩,⟨⟨Z295,Z4348,Z7813,Z295⟩,⟨Z1082,Z5449,Z1082,Z1082⟩,⟨(R Z1870 u104 104),Z6368,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z3121 u122 122),Z7148,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u106 Z484 106),Z4547,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5589 u107 107),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2242,Z6737,Z2242,Z2242⟩,⟨Z3456,Z7309,Z3456,Z3456⟩⟩,⟨⟨Z670,Z4966,Z670,Z670⟩,⟨Z1554,(R (R Z5721 u107 107) u117 117),Z1554,Z1554⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6846 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3690,(R Z7491 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4087 u107 107),Z7703,(R u65 Z62 65)⟩,⟨(R Z913 u84 84),Z5261,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u106 Z1755 106),(R Z6100 u55 55),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),(R Z6992 u28 28),(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4392 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1114,(R Z5483 u109 109),Z1114,Z1114⟩,⟨(R u40 Z1928 40),(R Z6456 u28 28),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u126 Z3302 126),(R Z7201 u55 55),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4624 u109 109),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1360,(R Z5620 u107 107),Z1360,Z1360⟩,⟨(R u76 Z2287 76),Z6757,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3519,Z7346,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z710 7),(R Z4994 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1585,(R (R Z5790 u107 107) u109 109),Z1585,Z1585⟩,⟨Z2643,Z6879,Z2643,Z2643⟩,⟨Z3758,(R Z7519 u47 47),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4199,(R (R Z7740 u28 28) u55 55),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z973 20),Z5292,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1815 u107 107),Z6192,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2962 121),(R Z7033 u55 55),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4450,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u7 Z1141 7),Z5514,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R (R Z6560 u28 28) u47 47),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z3341,Z7241,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z596 76),(R Z4659 u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1390,(R Z5654 u107 107),Z1390,Z1390⟩,⟨(R (R Z2449 u107 107) u109 109),Z6795,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3589,(R Z7413 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z758,(R Z5027 u107 107),Z758,Z758⟩,⟨Z1634,(R (R Z5819 u109 109) u117 117),Z1634,Z1634⟩,⟨Z2664,Z6897,Z2664,Z2664⟩,⟨Z3805,(R Z7568 u28 28),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3863,Z7614,(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z5216,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1663 1),Z5968,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6932,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨Z267,Z4319,Z7778,Z267⟩,⟨Z1050,(R Z5434 u107 107),Z1050,Z1050⟩,⟨Z1848,Z6296,Z1848,Z1848⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7096,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4508,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5559 u109 109),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u106 Z2177 106),Z6713,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3415,(R Z7289 u55 55),Z3415,Z3415⟩⟩,⟨⟨(R Z650 u109 109),(R Z4929 u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1496,(R Z5689 u117 117),Z1496,Z1496⟩,⟨(R u57 Z2512 57),Z6830,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3637,(R Z7465 u47 47),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R Z7684 u55 55),(R u65 Z34 65)⟩,⟨(R u26 Z873 26),(R Z5243 u117 117),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1734 u42 42),Z6036,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6965,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4355 u117 117),Z7828,(R u7 Z304 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5457,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1885,(R Z6400 u55 55),Z1885,Z1885⟩,⟨(R u126 Z3195 126),Z7156,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4595 u107 107),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1277 121),Z5593,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2259,Z6744,Z2259,Z2259⟩,⟨Z3471,(R Z7317 u47 47),Z3471,Z3471⟩⟩,⟨⟨Z680,Z4972,Z680,Z680⟩,⟨(R u63 Z1560 63),(R Z5727 u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2602,Z6852,Z2602,Z2602⟩,⟨Z3716,Z7499,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4096,(R Z7717 u55 55),(R u65 Z66 65)⟩,⟨(R u20 Z921 20),Z5266,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1761,Z6116,Z1761,Z1761⟩,⟨(R u57 Z2945 57),(R Z6997 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4404,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1119,Z5489,Z1119,Z1119⟩,⟨(R u40 Z1935 40),(R Z6484 u47 47),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z3317,Z7206,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z584 76),(R Z4631 u109 109),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1368,(R Z5626 u109 109),Z1368,Z1368⟩,⟨(R (R Z2316 u47 47) u61 61),(R Z6763 u55 55),(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨Z3527,(R (R Z7359 u28 28) u47 47),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z722 7),(R Z4998 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1601 u127 127),(R Z5796 u107 107),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2647,Z6884,Z2647,Z2647⟩,⟨Z3763,(R Z7525 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4206,(R Z7746 u28 28),(R Z163 u12 12)⟩,⟨(R u20 Z980 20),Z5298,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u40 Z1819 40),Z6212,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7054,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4462,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),Z5519,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),Z6580,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3355,(R Z7248 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z602,Z4668,Z602,Z602⟩,⟨(R u76 Z1426 76),Z5658,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6802,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3596,Z7427,Z3596,Z3596⟩⟩,⟨⟨(R Z781 u12 12),(R Z5034 u109 109),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1640,(R Z5826 u109 109),Z1640,Z1640⟩,⟨Z2668,Z6904,Z2668,Z2668⟩,⟨Z3823,Z7581,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R (R Z7631 u47 47) u55 55),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z5222,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),Z5984,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2695,Z6942,Z2695,Z2695⟩⟩,⟨⟨Z271,(R Z4334 u107 107),(R Z7791 u47 47),Z271⟩,⟨Z1070,Z5438,Z1070,Z1070⟩,⟨Z1858,(R Z6312 u28 28),Z1858,Z1858⟩,⟨Z3106,(R Z7117 u55 55),Z3106,Z3106⟩⟩,⟨⟨Z440,Z4527,Z440,Z440⟩,⟨(R (R Z1230 u84 84) u120 120),Z5566,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6720,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3425,Z7295,Z3425,Z3425⟩⟩,⟨⟨Z654,Z4952,Z654,Z654⟩,⟨(R u126 Z1530 126),Z5696,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2542 121),(R Z6836 u47 47),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3645,Z7472,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3967,(R Z7693 u28 28),(R u1 Z38 1)⟩,⟨(R u26 (R u20 Z879 20) 26),(R Z5250 u109 109),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1741,Z6052,Z1741,Z1741⟩,⟨(R (R Z2821 u117 117) u120 120),Z6978,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4364,(R Z7832 u55 55),(R u7 Z316 7)⟩,⟨Z1105,(R (R Z5473 u107 107) u109 109),Z1105,Z1105⟩,⟨(R Z1919 u109 109),Z6416,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 Z3203 126),Z7174,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4603 u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5600 u109 109),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u106 Z2279 106),Z6749,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3501,Z7326,Z3501,Z3501⟩⟩,⟨⟨Z692,Z4980,Z692,Z692⟩,⟨(R u63 Z1566 63),Z5733,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2611 u122 122),Z6859,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3729,Z7508,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4104,(R (R Z7731 u47 47) u55 55),(R u65 Z70 65)⟩,⟨Z956,(R Z5280 u107 107),Z956,Z956⟩,⟨Z1787,Z6148,Z1787,Z1787⟩,⟨(R u121 Z2954 121),(R Z7006 u47 47),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4415,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1125,(R Z5495 u117 117),Z1125,Z1125⟩,⟨Z1969,Z6512,Z1969,Z1969⟩,⟨Z3322,Z7220,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z588 76),(R Z4642 u109 109),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1375,Z5632,Z1375,Z1375⟩,⟨(R (R Z2321 u47 47) u61 61),Z6768,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3534,Z7370,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z740 71),Z5005,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1605 u127 127),(R Z5802 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2655,Z6888,Z2655,Z2655⟩,⟨Z3780,(R (R Z7530 u28 28) u55 55),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z194,Z4226,(R Z7752 u28 28),Z194⟩,⟨(R u20 Z989 20),(R Z5308 u117 117),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u40 Z1824 40),Z6240,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7064,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4472,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),Z5525,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2024 u104 104),Z6604,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3375,(R (R Z7256 u28 28) u55 55),Z3375,Z3375⟩⟩,⟨⟨Z609,Z4687,Z609,Z609⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5673 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u40 Z2472 40),Z6807,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3611,(R Z7443 u55 55),Z3611,Z3611⟩⟩,⟨⟨Z788,Z5040,Z788,Z788⟩,⟨Z1644,Z5838,Z1644,Z1644⟩,⟨(R u56 Z2672 56),(R Z6916 u55 55),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3829,(R Z7587 u55 55),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3837,(R Z7593 u28 28),(R u1 Z9 1)⟩,⟨(R u76 Z797 76),Z5208,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1653,(R Z5848 u117 117),Z1653,Z1653⟩,⟨(R u56 Z2677 56),(R Z6922 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4240 u117 117),(R Z7764 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1032,Z5424,Z1032,Z1032⟩,⟨(R u40 Z1830 40),Z6260,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u57 Z3034 57),Z7078,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4486,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1177,(R Z5534 u109 109),Z1177,Z1177⟩,⟨(R u40 Z2052 40),(R Z6652 u55 55),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z3384,Z7266,Z3384,Z3384⟩⟩,⟨⟨Z623,Z4704,Z623,Z623⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5680 u109 109),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6815 u47 47),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3617,(R Z7449 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3878,(R Z7646 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),Z5233,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1701 65),Z6004,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6950,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z291,Z4343,Z7799,Z291⟩,⟨Z1076,(R Z5446 u109 109),Z1076,Z1076⟩,⟨(R Z1866 u104 104),Z6352,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z3118 u122 122),(R Z7135 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4539 u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1235,Z5579,Z1235,Z1235⟩,⟨Z2209,Z6733,Z2209,Z2209⟩,⟨Z3443,(R Z7306 u55 55),Z3443,Z3443⟩⟩,⟨⟨Z663,Z4959,Z663,Z663⟩,⟨(R u126 Z1546 126),(R Z5718 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6841 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3665,(R Z7488 u55 55),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4076,Z7699,(R u1 Z43 1)⟩,⟨Z909,Z5256,Z909,Z909⟩,⟨Z1750,Z6072,Z1750,Z1750⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6989 u47 47),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),Z4380,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1110,(R Z5479 u107 107),Z1110,Z1110⟩,⟨Z1924,Z6444,Z1924,Z1924⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7193,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4615 u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1353,(R (R Z5617 u107 107) u109 109),Z1353,Z1353⟩,⟨(R u106 (R u76 Z2284 76) 106),(R Z6754 u28 28),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3512,Z7337,Z3512,Z3512⟩⟩,⟨⟨(R Z704 u110 110),Z4989,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1580,Z5745,Z1580,Z1580⟩,⟨(R Z2635 u55 55),Z6867,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3738,Z7515,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4116,(R Z7737 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z968 u84 84),(R Z5287 u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1797,Z6180,Z1797,Z1797⟩,⟨(R u121 Z2959 121),(R Z7021 u55 55),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4439 u109 109),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u7 Z1132 7),Z5510,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6544 u28 28),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3328,(R Z7238 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z593 76),Z4654,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1384,Z5641,Z1384,Z1384⟩,⟨(R u62 Z2364 62),(R Z6790 u47 47),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3570,Z7404,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5021 u107 107) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5812 u107 107) u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2661,Z6893,Z2661,Z2661⟩,⟨Z3789,(R Z7561 u47 47),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,Z7601,(R u1 Z15 1)⟩,⟨Z808,(R Z5213 u107 107),Z808,Z808⟩,⟨Z1657,Z5956,Z1657,Z1657⟩,⟨(R u20 Z2681 20),Z6928,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z247,Z4315,(R (R Z7768 u28 28) u55 55),Z247⟩,⟨Z1046,Z5429,Z1046,Z1046⟩,⟨(R u40 Z1837 40),(R Z6284 u47 47),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z3071,Z7088,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z422 65),Z4496,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u20 Z1193 20),(R Z5554 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6700 u55 55),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3390,(R Z7277 u55 55),Z3390,Z3390⟩⟩,⟨⟨Z646,Z4922,Z646,Z646⟩,⟨Z1485,(R Z5685 u109 109),Z1485,Z1485⟩,⟨(R (R Z2506 u104 104) u110 110),Z6820,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3632,(R Z7458 u47 47),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R Z7657 u47 47),(R u65 Z31 65)⟩,⟨Z859,Z5240,Z859,Z859⟩,⟨Z1712,Z6024,Z1712,Z1712⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z6959,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z296,Z4352,(R Z7820 u47 47),Z296⟩,⟨Z1088,(R Z5450 u117 117),Z1088,Z1088⟩,⟨Z1871,Z6376,Z1871,Z1871⟩,⟨(R Z3123 u122 122),(R Z7151 u55 55),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z493,Z4548,Z493,Z493⟩,⟨(R u57 Z1248 57),(R Z5590 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2247,(R Z6738 u28 28),Z2247,Z2247⟩,⟨Z3458,(R Z7310 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R Z676 u30 30),Z4967,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1555,(R Z5723 u107 107),Z1555,Z1555⟩,⟨Z2589,(R (R Z6847 u28 28) u55 55),Z2589,Z2589⟩,⟨Z3691,Z7492,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4091 u109 109),Z7705,(R u65 Z63 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5262,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u106 Z1756 106),Z6104,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u57 Z2939 57),(R Z6993 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4396,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1115,(R (R Z5484 u109 109) u117 117),Z1115,Z1115⟩,⟨Z1929,Z6460,Z1929,Z1929⟩,⟨(R u126 Z3303 126),Z7202,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4626 u109 109),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1361,(R (R Z5621 u107 107) u117 117),Z1361,Z1361⟩,⟨(R u76 Z2288 76),Z6758,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3521,(R Z7352 u55 55),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z713 7),Z4995,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1590,(R (R Z5791 u107 107) u109 109),Z1590,Z1590⟩,⟨Z2644,(R Z6880 u55 55),Z2644,Z2644⟩,⟨Z3759,Z7520,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4200,(R Z7741 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z974 20),Z5293,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1816 u107 107),(R Z6196 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2963 121),Z7042,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4452,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),Z5515,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),(R (R Z6568 u28 28) u55 55),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3351,(R Z7245 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z597 76),(R Z4660 u117 117),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1391,(R Z5655 u109 109),Z1391,Z1391⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z6796 u28 28),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3591,Z7416,Z3591,Z3591⟩⟩,⟨⟨Z774,(R Z5029 u109 109),Z774,Z774⟩,⟨Z1635,(R Z5821 u109 109),Z1635,Z1635⟩,⟨Z2665,(R Z6898 u47 47),Z2665,Z2665⟩,⟨Z3806,(R Z7575 u47 47),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R Z7615 u47 47),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z5217,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),Z5972,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6934,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨Z268,Z4320,(R Z7779 u47 47),Z268⟩,⟨Z1051,(R Z5435 u109 109),Z1051,Z1051⟩,⟨Z1852,Z6300,Z1852,Z1852⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7097 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4518 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1210,(R Z5560 u109 109),Z1210,Z1210⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6714,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3417,(R (R Z7291 u47 47) u55 55),Z3417,Z3417⟩⟩,⟨⟨(R Z651 u109 109),Z4930,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1497,Z5691,Z1497,Z1497⟩,⟨(R u57 Z2518 57),Z6831,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3641,(R Z7467 u55 55),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z35,Z3886,(R Z7689 u28 28),Z35⟩,⟨(R u26 (R u20 Z875 20) 26),Z5245,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1735,Z6040,Z1735,Z1735⟩,⟨(R u126 Z2815 126),Z6971,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4356 u117 117),(R Z7829 u55 55),(R u7 Z308 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5458,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1888,Z6404,Z1888,Z1888⟩,⟨(R u126 Z3197 126),(R Z7157 u55 55),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4596 u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1279 121),(R Z5594 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6745 u47 47),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3472,Z7320,Z3472,Z3472⟩⟩,⟨⟨Z683,(R Z4975 u117 117),Z683,Z683⟩,⟨(R u63 Z1563 63),(R (R Z5728 u109 109) u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2607 u122 122),(R Z6853 u47 47),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3722,(R Z7500 u55 55),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4098,(R Z7727 u47 47),(R u65 Z67 65)⟩,⟨(R u20 Z924 20),(R (R Z5277 u107 107) u109 109),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1765,Z6120,Z1765,Z1765⟩,⟨(R u57 Z2946 57),(R (R Z6998 u28 28) u47 47),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4406 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1121,(R Z5490 u117 117),Z1121,Z1121⟩,⟨(R u40 Z1937 40),(R Z6492 u55 55),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z3318,(R Z7212 u47 47),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z585 76),(R Z4632 u109 109),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1369,(R Z5627 u109 109),Z1369,Z1369⟩,⟨(R (R Z2318 u47 47) u61 61),Z6765,(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨Z3528,(R Z7360 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z733 71),Z5000,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1602 u127 127),(R Z5797 u107 107),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2648,Z6885,Z2648,Z2648⟩,⟨Z3775,(R Z7527 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4208,(R (R Z7747 u28 28) u55 55),(R u76 Z178 76)⟩,⟨(R u20 Z982 20),(R Z5299 u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1820,(R Z6224 u47 47),Z1820,Z1820⟩,⟨(R u57 Z3020 57),Z7056,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4464,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),Z5521,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),Z6588,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3359,(R Z7250 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z603,Z4674,Z603,Z603⟩,⟨Z1427,(R Z5659 u117 117),Z1427,Z1427⟩,⟨Z2454,(R Z6803 u47 47),Z2454,Z2454⟩,⟨Z3606,(R Z7433 u55 55),Z3606,Z3606⟩⟩,⟨⟨(R Z783 u12 12),Z5036,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1641,(R (R Z5828 u109 109) u117 117),Z1641,Z1641⟩,⟨Z2669,Z6905,Z2669,Z2669⟩,⟨Z3826,Z7584,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,Z7634,(R u65 Z23 65)⟩,⟨(R u65 Z843 65),Z5223,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),Z5988,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2700,(R Z6943 u47 47),Z2700,Z2700⟩⟩,⟨⟨Z287,(R Z4335 u107 107),(R Z7793 u55 55),Z287⟩,⟨(R Z1072 u117 117),(R Z5439 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1859,Z6316,Z1859,Z1859⟩,⟨Z3114,Z7126,Z3114,Z3114⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4530,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5567,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6722,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3427,(R Z7297 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z656,Z4953,Z656,Z656⟩,⟨(R u126 Z1535 126),(R Z5698 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2547 121),Z6837,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3647,(R Z7473 u55 55),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4056,(R (R Z7694 u28 28) u47 47),(R u1 Z39 1)⟩,⟨(R u26 Z881 26),Z5251,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u106 Z1743 106),Z6056,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6979 u47 47),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4371,(R Z7849 u47 47),(R u7 Z317 7)⟩,⟨Z1106,(R Z5474 u107 107),Z1106,Z1106⟩,⟨(R Z1920 u117 117),Z6420,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z3208 126),Z7176,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4604 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5601,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u106 Z2280 106),Z6750,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3503,(R Z7329 u47 47),Z3503,Z3503⟩⟩,⟨⟨(R Z700 u110 110),(R Z4982 u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u63 Z1568 63),(R Z5734 u117 117),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2612 u122 122),Z6861,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3732,(R Z7511 u55 55),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4107 u117 117),(R Z7732 u55 55),(R u65 Z71 65)⟩,⟨Z958,(R (R Z5281 u107 107) u117 117),Z958,Z958⟩,⟨Z1788,(R Z6160 u47 47),Z1788,Z1788⟩,⟨(R u121 Z2955 121),(R Z7008 u55 55),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z334,Z4416,Z334,Z334⟩,⟨Z1126,Z5497,Z1126,Z1126⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6524 u47 47),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3323,(R Z7224 u47 47),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z589 76),(R Z4643 u109 109),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1376,Z5633,Z1376,Z1376⟩,⟨(R u62 Z2351 62),Z6770,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3563,Z7379,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z742 71),Z5006,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1606,(R (R Z5803 u107 107) u117 117),Z1606,Z1606⟩,⟨Z2656,Z6889,Z2656,Z2656⟩,⟨Z3783,(R Z7536 u47 47),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4227,(R (R Z7753 u28 28) u55 55),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u20 Z992 20) u28 28),Z5419,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u40 Z1825 40),Z6244,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7068,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4478 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),Z5526,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u40 Z2041 40),(R Z6628 u55 55),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3376,Z7257,Z3376,Z3376⟩⟩,⟨⟨Z615,Z4688,Z615,Z615⟩,⟨Z1447,(R Z5674 u107 107),Z1447,Z1447⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6808 u28 28),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3613,(R Z7444 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u76 Z790 76),(R Z5043 u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1649,(R Z5839 u117 117),Z1649,Z1649⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6918,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3830,(R Z7588 u28 28),Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38717 ok38717)
