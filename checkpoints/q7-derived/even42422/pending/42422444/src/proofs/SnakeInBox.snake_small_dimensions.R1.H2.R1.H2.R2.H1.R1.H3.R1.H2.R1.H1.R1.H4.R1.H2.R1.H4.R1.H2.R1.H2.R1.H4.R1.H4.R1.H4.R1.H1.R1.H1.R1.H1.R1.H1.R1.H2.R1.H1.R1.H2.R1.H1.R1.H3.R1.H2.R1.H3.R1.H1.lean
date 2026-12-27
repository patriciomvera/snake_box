import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s37782 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342673) (lf 8191327227616722354196) (lf 90117)) (node (lf 29140078338083) (lf 1026940568519524363) (lf 8191327250706466537534) (lf 29140078338083)) (node (lf 128107132035271) (lf 1008926169741606964) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076843046387410583718) (lf 1103473179177041956) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112710479126669) (lf 3187075) (lf 747682203760377882) (lf 112710479126669)) (node (lf 103915460059301) (lf 105565599039546) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731147) (lf 105560230510656) (lf 7449731147) (lf 7449731147)) (node (lf 16040902830) (lf 138004682096688) (lf 16040902830) (lf 16040902830))) (node (node (lf 85771907383428) (lf 1026906483658555403) (lf 972867685371478052) (lf 85771907383428)) (node (lf 1414164371814629402) (lf 774704904928591900) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136354476007624) (lf 9150611993433217990732) (lf 136354476007624) (lf 136354476007624)) (node (lf 2056381) (lf 6124994649384040972300) (lf 2056381) (lf 2056381))) (node (node (lf 1302559) (lf 1116994971498381370) (lf 8191210146121038413866) (lf 1302559)) (node (lf 14161600707) (lf 94563772039212) (lf 14161600707) (lf 14161600707)) (node (lf 123709622460577) (lf 1103473177566429196) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440925) (lf 693635709696950292) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335431) (lf 3490139) (lf 747680004737122326) (lf 1335431)) (node (lf 319523) (lf 125351439925259) (lf 8781695123058330501190) (lf 319523)) (node (lf 99739700883462732043010058) (lf 864793388808405050) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121032777) (lf 1130496976098770982) (lf 8121032777) (lf 8121032777))) (node (node (lf 1187975) (lf 10470088732) (lf 936849887898239002) (lf 1187975)) (node (lf 4228259887) (lf 12885770304) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229187940496) (lf 8265060189303468556360) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 679987) (lf 1130534361105285182) (lf 679987) (lf 679987))) (node (node (lf 32437539397651) (lf 94563771711499) (lf 8560226089090658467876) (lf 32437539397651)) (node (lf 12953559197) (lf 1026906483659030556) (lf 12953559197) (lf 12953559197)) (node (lf 9224371956933029675210) (lf 1035951066443415636) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018049) (lf 6125039685380314759180) (lf 17249018049) (lf 17249018049))) (node (node (lf 12819095707) (lf 1116998268757737483) (lf 999906875724562480) (lf 12819095707)) (node (lf 125907571876035) (lf 981879283881033772) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504023779) (lf 1130496974890811412) (lf 15504023779) (lf 15504023779)) (node (lf 3457325) (lf 828752501322055700) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630618117) (lf 3539301) (lf 882806692101259286) (lf 4630618117)) (node (lf 7046832165) (lf 10469687324) (lf 7046832165) (lf 7046832165)) (node (lf 12249124497688531386436) (lf 981886979388653626) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13355938164705535475754) (lf 1103509463195516966) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 663569) (lf 13691314252) (lf 7969741125347505913888) (lf 663569)) (node (lf 4362477615) (lf 13691076684) (lf 4362477615) (lf 4362477615)) (node (lf 46734814781461) (lf 8265123239698251857992) (lf 46734814781461) (lf 46734814781461)) (node (lf 991349) (lf 1103512763877933126) (lf 991349) (lf 991349))) (node (node (lf 8043618172539944263818) (lf 112159514787892) (lf 972878685722574886) (lf 8043618172539944263818)) (node (lf 105015844126878) (lf 94563771777068) (lf 105015844126878) (lf 105015844126878)) (node (lf 6510338127) (lf 1035953265466703958) (lf 6510338127) (lf 6510338127)) (node (lf 3211529) (lf 828755799320117260) (lf 3211529) (lf 3211529))) (node (node (lf 123705863954589) (lf 981896878281670732) (lf 972881985465417790) (lf 123705863954589)) (node (lf 12027736546106405347394) (lf 105558888153140) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 130307766132933) (lf 1130512368188047382) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522875) (lf 8560036929110215540756) (lf 3522875) (lf 3522875)))) (node (node (node (lf 106507) (lf 3482023) (lf 8560226081394077073430) (lf 106507)) (node (lf 783720904639398026) (lf 125355869110316) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724033677) (lf 900825485704495168) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906480301) (lf 138001460478000) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161191059) (lf 15436177510) (lf 8560262115688654241824) (lf 14161191059)) (node (lf 11363716796102272647188) (lf 125358956118106) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526426882133) (lf 981896874993303628) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775325369) (lf 5534689831825006821388) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 103914386186389) (lf 9329000500) (lf 7969903258232626429990) (lf 103914386186389)) (node (lf 9445602264933595545760) (lf 8412580083304722071596) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1585320401457315920) (lf 9150612004428334268512) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195157) (lf 8781505939988143390732) (lf 3195157) (lf 3195157))) (node (node (lf 3422871587) (lf 136348770959444) (lf 1044946176573243466) (lf 3422871587)) (node (lf 5973286983) (lf 1026932871938015284) (lf 5973286983) (lf 5973286983)) (node (lf 128108608643271) (lf 1130525562596212762) (lf 128108608643271) (lf 128108608643271)) (node (lf 3260743) (lf 7305766418486741418004) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548875) (lf 3473749) (lf 7305604289999667413014) (lf 548875)) (node (lf 6778429477) (lf 1117012562409111563) (lf 8560181070686570725444) (lf 6778429477)) (node (lf 128107668906181) (lf 1117012562409111604) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274597) (lf 137999715532836) (lf 7047274597) (lf 7047274597))) (node (node (lf 112711552835717) (lf 3416479) (lf 7453232287984164061210) (lf 112711552835717)) (node (lf 130303739125901) (lf 119859250413626) (lf 130303739125901) (lf 130303739125901)) (node (lf 1712209) (lf 8486484164185122619456) (lf 1712209) (lf 1712209)) (node (lf 7449944113) (lf 134704134553680) (lf 7449944113) (lf 7449944113))) (node (node (lf 85771907383428) (lf 1116978477548142603) (lf 882806693040783396) (lf 85771907383428)) (node (lf 105015911276715) (lf 7379562406379015110684) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909905947) (lf 119852807929940) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105533) (lf 8781325796003048243212) (lf 2105533) (lf 2105533))) (node (node (lf 6375612447) (lf 105558753935371) (lf 107764488110128) (lf 6375612447)) (node (lf 1613893) (lf 1035922479140995116) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005191840) (lf 137998104920076) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178785) (lf 8781343814799604269076) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597579) (lf 3342687) (lf 7305658333195195957270) (lf 1597579)) (node (lf 95668720124038) (lf 126453166194790) (lf 8781623070961850581072) (lf 95668720124038)) (node (lf 120410282221763) (lf 864793390150582330) (lf 120410282221763) (lf 120410282221763)) (node (lf 128108608659657) (lf 134702523793446) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1433739) (lf 11543085067) (lf 7674701303260138422298) (lf 1433739)) (node (lf 7449468971) (lf 13422477384) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 109956934828104) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 1130522266879852612) (lf 2007267) (lf 2007267))) (node (node (lf 85232590957989897477251082) (lf 1026915282100977708) (lf 8560054953404329705510) (lf 85232590957989897477251082)) (node (lf 35738356244527) (lf 9150566931048665137180) (lf 35738356244527) (lf 35738356244527)) (node (lf 9224371956382669815962) (lf 1117018059967332436) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3187075) (lf 7969714092754625363980) (lf 3187075) (lf 3187075))) (node (node (lf 14966841503) (lf 109956800512011) (lf 1044943972181000240) (lf 14966841503)) (node (lf 125907571875973) (lf 1008900881645305900) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 1130514567077117972) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 7969732111551181389844) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074117765) (lf 3457383) (lf 1044936278686892054) (lf 11074117765)) (node (lf 1400875) (lf 126454307012636) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531337228) (lf 8486484160886587736122) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 893035) (lf 1130534359494672422) (lf 893035) (lf 893035))) (node (node (lf 10805715085) (lf 688139) (lf 891800691847594016) (lf 10805715085)) (node (lf 532529) (lf 15033172052) (lf 532529) (lf 532529)) (node (lf 12544308434414017740820) (lf 1008916274808094792) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2040053) (lf 1130534361910591562) (lf 2040053) (lf 2040053))) (node (node (lf 18143888236565) (lf 9328836660) (lf 7305766428382346068006) (lf 18143888236565)) (node (lf 175926223028256) (lf 1035922479140732972) (lf 175926223028256) (lf 175926223028256)) (node (lf 105784551419033653416149022) (lf 1117019159478976598) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178765) (lf 8191120057635816423436) (lf 3178765) (lf 3178765))) (node (node (lf 123708011454621) (lf 1117004865827602443) (lf 891820490707484740) (lf 123708011454621)) (node (lf 109964519030918) (lf 105560230330420) (lf 109964519030918) (lf 109964519030918)) (node (lf 9003074085041039229092) (lf 1130534358420930582) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440961) (lf 855765297221992468) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1155211) (lf 3424627) (lf 8781623039076013375510) (lf 1155211)) (node (lf 1417261) (lf 12482723892) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 8265060184905422045248) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909419) (lf 138001997414448) (lf 909419) (lf 909419))) (node (node (lf 12013756563) (lf 16644104312) (lf 7010510435711887654948) (lf 12013756563)) (node (lf 170428463464486) (lf 125359358771296) (lf 170428463464486) (lf 170428463464486)) (node (lf 53332287332425) (lf 112157300277324) (lf 53332287332425) (lf 53332287332425)) (node (lf 136904835801273) (lf 6124985642184786214924) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 103914654638229) (lf 864793387331960843) (lf 8191327237512327004198) (lf 103914654638229)) (node (lf 1597507) (lf 900814489111822380) (lf 1597507) (lf 1597507)) (node (lf 1585320401054597152) (lf 1035953265735155812) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162391) (lf 8191264172823892541452) (lf 3162391) (lf 3162391))) (node (node (lf 11476967587) (lf 125353386082390) (lf 999917876880851032) (lf 11476967587)) (node (lf 57730333745221) (lf 5772050484) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407277777063) (lf 1130494776672829472) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162443) (lf 7969876226739257507860) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 9518817198302440800260) (lf 3490135) (lf 7010483406417541988374) (lf 9518817198302440800260)) (node (lf 125905692565637) (lf 1035951066443415563) (lf 7969930297422576746566) (lf 125905692565637)) (node (lf 1044953874296258756) (lf 1117015860944044084) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 860263) (lf 1130512369127571492) (lf 860263) (lf 860263))) (node (node (lf 7527046280383705464964) (lf 3539325) (lf 8781397861293667696666) (lf 7527046280383705464964)) (node (lf 1062952877763674276) (lf 12483117114) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6510223437) (lf 1008911876761583680) (lf 6510223437) (lf 6510223437)) (node (lf 1657385143260479568) (lf 1130511271360757822) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1252047977422446610) (lf 94567328546860) (lf 999900283352629284) (lf 1252047977422446610)) (node (lf 9224227824150620029098) (lf 8486421093999130017820) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1558297154224275482) (lf 7114244180) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1941693) (lf 7010456379322219577356) (lf 1941693) (lf 1941693))) (node (node (lf 4228112407) (lf 1008911878707740736) (lf 122058139484208) (lf 4228112407)) (node (lf 55531042054213) (lf 1008900880974135340) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 999876090942701580) (lf 1859683) (lf 1859683)) (node (lf 3424553) (lf 828750302298767380) (lf 3424553) (lf 3424553)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 101165136478230) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 136348770959466) (lf 8781695132953935151192) (lf 1035923583015338118)) (node (lf 981896882577490058) (lf 8265042167208377647162) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 128108541542600) (lf 1130511269750145062) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 783713206245867654) (lf 1138740) (lf 8781587012478017601562) (lf 783713206245867654)) (node (lf 11745452199) (lf 13422641224) (lf 11745452199) (lf 11745452199)) (node (lf 5704933395) (lf 109958277005384) (lf 5704933395) (lf 5704933395)) (node (lf 2023635) (lf 1130514570432561222) (lf 2023635) (lf 2023635))) (node (node (lf 102814874558611) (lf 94567328989228) (lf 972868784883105830) (lf 102814874558611)) (node (lf 516155) (lf 1035913683316555804) (lf 516155) (lf 516155)) (node (lf 15101305037) (lf 1008926169741606998) (lf 15101305037) (lf 15101305037)) (node (lf 3252619) (lf 6272640659568023879692) (lf 3252619) (lf 3252619))) (node (node (lf 53330676293663) (lf 1026930675263766600) (lf 1071971067906097200) (lf 53330676293663)) (node (lf 8412634141899923931268) (lf 9150611975841031946284) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139018789) (lf 1130493676490096662) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359031) (lf 747678905225494548) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221798021) (lf 3457387) (lf 8191210135125922136086) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 102266124582956) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 8486511182484352008250) (lf 114912724082829) (lf 114912724082829)) (node (lf 893029) (lf 1130512369530224682) (lf 893029) (lf 893029))) (node (node (lf 1204243) (lf 14630838362) (lf 882806692772347936) (lf 1204243)) (node (lf 3959857203) (lf 16643981396) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 1035937872572366920) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 1130534362313244752) (lf 2039929) (lf 2039929))) (node (node (lf 1279039888305635348) (lf 123154362794036) (lf 7305793449980110340134) (lf 1279039888305635348)) (node (lf 106115691421857) (lf 7379535393577343860780) (lf 106115691421857) (lf 106115691421857)) (node (lf 123160269373598) (lf 1008926170412744794) (lf 123160269373598) (lf 123160269373598)) (node (lf 3326221) (lf 891789696731316236) (lf 3326221) (lf 3326221))) (node (node (lf 1008911880453079196) (lf 119852807913483) (lf 1044942878038360132) (lf 1008911880453079196)) (node (lf 126457193447558) (lf 109956934729780) (lf 126457193447558) (lf 126457193447558)) (node (lf 1892455) (lf 1130496975293464602) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 1044916484390125588) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155085) (lf 3252619) (lf 6272613645666841002010) (lf 1155085)) (node (lf 24741897609229) (lf 688180) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 105558888316992) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909391) (lf 134704670638128) (lf 909391) (lf 909391))) (node (node (lf 46731190509587) (lf 774704907143184412) (lf 8560036937906308562980) (lf 46731190509587)) (node (lf 16644571321) (lf 126459138850916) (lf 16644571321) (lf 16644571321)) (node (lf 12691792317210438565960) (lf 8486484170782192386124) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9187586568371679461560) (lf 7231790286609372577804) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 103914386137229) (lf 981886982408585274) (lf 8781650069469870669862) (lf 103914386137229)) (node (lf 6644359235) (lf 900814490588217388) (lf 6644359235) (lf 6644359235)) (node (lf 123710025179297) (lf 137998776573974) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326231) (lf 828744804740546580) (lf 3326231) (lf 3326231))) (node (node (lf 12013854883) (lf 9060565078) (lf 1071978769453793374) (lf 12013854883)) (node (lf 5973352521) (lf 7114227764) (lf 5973352521) (lf 5973352521)) (node (lf 131407143526567) (lf 1130507970812559392) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342667) (lf 7674737328758622568468) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 6272631657866327261206) (lf 1335429)) (node (lf 125355399856260) (lf 1117015861950873696) (lf 8560262136579375169606) (lf 125355399856260)) (node (lf 50033081294923) (lf 1117019159478976564) (lf 50033081294923) (lf 50033081294923)) (node (lf 7047258185) (lf 1130525563267301412) (lf 7047258185) (lf 7047258185))) (node (node (lf 647185) (lf 3441023) (lf 8191120065332397817882) (lf 647185)) (node (lf 1062952877763625100) (lf 119859653066816) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912724066449) (lf 1116998268758081600) (lf 114912724066449) (lf 114912724066449)) (node (lf 958563) (lf 1130517868430622782) (lf 958563) (lf 958563))) (node (node (lf 10604437638) (lf 94567060373548) (lf 8560172045895129923620) (lf 10604437638)) (node (lf 12953559227) (lf 1026906483659014172) (lf 12953559227) (lf 12953559227)) (node (lf 122610379350171) (lf 1035947767908483156) (lf 122610379350171) (lf 122610379350171)) (node (lf 25636487262) (lf 7969687071156861091852) (lf 25636487262) (lf 25636487262))) (node (node (lf 10805829783) (lf 1035933476472012864) (lf 1044939574134423600) (lf 10805829783)) (node (lf 97926681079912863791333380) (lf 1116987273641639980) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913024067) (lf 1130485979774369812) (lf 6913024067) (lf 6913024067)) (node (lf 3195179) (lf 7969714097152671875092) (lf 3195179) (lf 3195179)))) (node (node (node (lf 303109) (lf 3391845) (lf 972859988790083606) (lf 303109)) (node (lf 401447) (lf 105563585773596) (lf 401447) (lf 401447)) (node (lf 44535388921869) (lf 1008908577555513402) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076801099) (lf 1130514568285077542) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 3288473613) (lf 12886007872) (lf 828753601639006240) (lf 3288473613)) (node (lf 16040452263) (lf 119860458373196) (lf 16040452263) (lf 16040452263)) (node (lf 6107586579) (lf 1026930672914841672) (lf 6107586579) (lf 6107586579)) (node (lf 1859795) (lf 1130522267014070342) (lf 1859795) (lf 1859795))) (node (node (lf 120409073901723) (lf 105557411659787) (lf 882806693175001126) (lf 120409073901723)) (node (lf 105565935583406) (lf 864785690750517292) (lf 105565935583406) (lf 105565935583406)) (node (lf 53332690034775) (lf 1117012562409111638) (lf 53332690034775) (lf 53332690034775)) (node (lf 3449251) (lf 7305658327697637818380) (lf 3449251) (lf 3449251))) (node (node (lf 10625756950164884652048) (lf 109960491778120) (lf 1071978764487606320) (lf 10625756950164884652048)) (node (lf 1630279) (lf 102261695397940) (lf 1630279) (lf 1630279)) (node (lf 107598678076771388835266596) (lf 1130507970141470742) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391803) (lf 7453232284685629177876) (lf 3391803) (lf 3391803)))) (node (node (node (lf 598021) (lf 3375473) (lf 7674737329858134196246) (lf 598021)) (node (lf 102816082665643) (lf 11543412780) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793849485) (lf 9150620990736868098106) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315693613) (lf 1130531061228175402) (lf 7315693613) (lf 7315693613))) (node (node (lf 5570224147) (lf 15033524320) (lf 8560172043696106668064) (lf 5570224147)) (node (lf 12550824083) (lf 15435874390) (lf 12550824083) (lf 12550824083)) (node (lf 12617996333166656897046) (lf 1026932871938080844) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 141303956300009) (lf 1071978764957499486) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 88521223397525) (lf 125353654517812) (lf 7674737338654227218470) (lf 88521223397525)) (node (lf 106115557171361) (lf 7379562415175108132908) (lf 106115557171361) (lf 106115557171361)) (node (lf 53332690018385) (lf 1035947768177016922) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260687) (lf 972878683977744396) (lf 3260687) (lf 3260687))) (node (node (lf 1335331) (lf 126450682986507) (lf 972886383511928902) (lf 1335331)) (node (lf 57729259987013) (lf 1117002666804314164) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029808136231) (lf 1130511268944838682) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342661) (lf 936849887495585812) (lf 3342661) (lf 3342661)))) (node (node (node (lf 81000833945388945089052676) (lf 3449251) (lf 6272631660065350516762) (lf 81000833945388945089052676)) (node (lf 11068532859376786292772) (lf 15301640244) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6376005711) (lf 105560230494272) (lf 6376005711) (lf 6376005711)) (node (lf 1958118) (lf 134705744511024) (lf 1958118) (lf 1958118))) (node (node (lf 46732801122309) (lf 900805692213133323) (lf 101166076002340) (lf 46732801122309)) (node (lf 1531963) (lf 16643981418) (lf 1531963) (lf 1531963)) (node (lf 136354476007624) (lf 1008918473831350348) (lf 136354476007624) (lf 136354476007624)) (node (lf 25502318700) (lf 7969660049559096819724) (lf 25502318700) (lf 25502318700))) (node (node (lf 8117414157133615939732) (lf 1035930175722176523) (lf 936842186350526506) (lf 8117414157133615939732)) (node (lf 13624713411) (lf 8412634126500250615852) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961617) (lf 1130485979237498892) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277083) (lf 5903651739295679725588) (lf 3277083) (lf 3277083))) (node (node (lf 8338730055520019054755) (lf 136348770959446) (lf 7969885257028256448574) (lf 8338730055520019054755)) (node (lf 114912455614661) (lf 125351037157428) (lf 114912455614661) (lf 114912455614661)) (node (lf 135805189808295) (lf 1130517866417356832) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178833) (lf 7674755343157132083220) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155653) (lf 3375445) (lf 8560262109091584475156) (lf 155653)) (node (lf 55528894275619) (lf 1035947767908483083) (lf 8781695118660283990078) (lf 55528894275619)) (node (lf 128107668906183) (lf 1026940568519524404) (lf 128107668906183) (lf 128107668906183)) (node (lf 9076870068535266164902) (lf 1130494776941264932) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552868493) (lf 3219847) (lf 828753601236353050) (lf 112711552868493)) (node (lf 95119232770189) (lf 112162668904506) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 1116998268757917760) (lf 6375989319) (lf 6375989319)) (node (lf 7449976937) (lf 138001461477438) (lf 7449976937) (lf 7449976937))) (node (node (lf 85771907383428) (lf 1026906486276390940) (lf 1044925280483147812) (lf 85771907383428)) (node (lf 1414164371814563866) (lf 85767544537116) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 136354476007624) (lf 1035940071595622476) (lf 136354476007624) (lf 136354476007624)) (node (lf 2105589) (lf 6272568601973985820684) (lf 2105589) (lf 2105589))) (node (node (lf 2214846491) (lf 900825487650652224) (lf 7969885246033140170794) (lf 2214846491)) (node (lf 15235342531) (lf 981879282807242796) (lf 15235342531) (lf 15235342531)) (node (lf 141302345375905) (lf 1130494775330652172) (lf 141302345375905) (lf 141302345375905)) (node (lf 3473693) (lf 7231817312605183361044) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597575) (lf 3539291) (lf 828753600967917590) (lf 1597575)) (node (lf 385063) (lf 1117018059967332363) (lf 8191291228506517274698) (lf 385063)) (node (lf 99740291179273090748661770) (lf 8043645209526441345082) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 991337) (lf 134701314867238) (lf 991337) (lf 991337))) (node (node (lf 1302673) (lf 10469212171) (lf 972878684917268506) (lf 1302673)) (node (lf 7449485359) (lf 136352327729216) (lf 7449485359) (lf 7449485359)) (node (lf 114912656949392) (lf 8486421118188385828936) (lf 114912656949392) (lf 114912656949392)) (node (lf 1666395640378834994) (lf 1103490773510832196) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 50031738724379) (lf 981879282806915083) (lf 8191327236412815376420) (lf 50031738724379)) (node (lf 12684992669) (lf 85769021210652) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675162) (lf 123152416637012) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17248821441) (lf 6272613637970259607564) (lf 17248821441) (lf 17248821441))) (node (node (lf 14966579355) (lf 1116998270033264704) (lf 936857579513495600) (lf 14966579355)) (node (lf 125907840311491) (lf 9150566939844758159404) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789635) (lf 137998641790996) (lf 15369789635) (lf 15369789635)) (node (lf 3522861) (lf 7305649324896429572116) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2483200005) (lf 3359079) (lf 891813891356016662) (lf 2483200005)) (node (lf 860197) (lf 119857237147676) (lf 860197) (lf 860197)) (node (lf 100344827885064449117683724) (lf 1026922976333447226) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13355938164705535279146) (lf 1130531060959739942) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 3288604689) (lf 13690830859) (lf 8560036935707285307424) (lf 3288604689)) (node (lf 4362477613) (lf 136353133035596) (lf 4362477613) (lf 4362477613)) (node (lf 48933972254741) (lf 981894677043822664) (lf 48933972254741) (lf 48933972254741)) (node (lf 958565) (lf 1130534361642156102) (lf 958565) (lf 958565))) (node (node (lf 8043618171440365453450) (lf 5637570571) (lf 999900283486847014) (lf 8043618171440365453450)) (node (lf 1581121) (lf 981879282806980652) (lf 1581121) (lf 1581121)) (node (lf 6510338079) (lf 125351439925334) (lf 6510338079) (lf 6510338079)) (node (lf 3227913) (lf 7010528436916257636364) (lf 3227913) (lf 3227913))) (node (node (lf 123708011454623) (lf 1008918473160097803) (lf 999903583229689918) (lf 123708011454623)) (node (lf 12027736550504451858498) (lf 981890277923356724) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 128108474179749) (lf 1130514567211335702) (lf 128108474179749) (lf 128108474179749)) (node (lf 3350935) (lf 765693303735009300) (lf 3350935) (lf 3350935)))) (node (node (node (lf 221195) (lf 3506545) (lf 8781587010278994346006) (lf 221195)) (node (lf 837765199746654346) (lf 126455380754476) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 121510062301325) (lf 918839882737614912) (lf 121510062301325) (lf 121510062301325)) (node (lf 130307430383788) (lf 134703328297008) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10403111059) (lf 1106026) (lf 6272640672762163413028) (lf 10403111059)) (node (lf 1387172460461588500) (lf 126458467762266) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332287348809) (lf 1008918473160179788) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303956185305) (lf 5682263784414951669772) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 103914386186381) (lf 136348502523956) (lf 7969930279830390702118) (lf 103914386186381)) (node (lf 1153027620231151776) (lf 8486367059599694495788) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1585320401457315872) (lf 1035951066711900256) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227925) (lf 7969885229540465754124) (lf 3227925) (lf 3227925))) (node (node (lf 3422904355) (lf 119855827861590) (lf 972891881070067792) (lf 3422904355)) (node (lf 7047028807) (lf 1035940071326974004) (lf 7047028807) (lf 7047028807)) (node (lf 128108608643239) (lf 1071941381562155034) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342663) (lf 7305793440084505690132) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286739) (lf 3490133) (lf 8191048005539336503318) (lf 286739)) (node (lf 29140078338053) (lf 1117012563684425818) (lf 7969930296323065118788) (lf 29140078338053)) (node (lf 128107668971721) (lf 1026943867054456884) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047274597) (lf 134702523777060) (lf 7047274597) (lf 7047274597))) (node (node (lf 112711552966797) (lf 3441021) (lf 7674593216869081333786) (lf 112711552966797)) (node (lf 103915460010125) (lf 123157785346106) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223439) (lf 981890278997311552) (lf 6510223439) (lf 6510223439)) (node (lf 7449747505) (lf 138002669437008) (lf 7449747505) (lf 7449747505))) (node (node (lf 10470203524) (lf 1116978478823964700) (lf 891813892295540772) (lf 10470203524)) (node (lf 105015911276699) (lf 7527172387765978988572) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 123151745466452) (lf 52232909840411) (lf 52232909840411)) (node (lf 2007277) (lf 6051225687487578062860) (lf 2007277) (lf 2007277))) (node (node (lf 2080595991) (lf 105562176667712) (lf 108863999754288) (lf 2080595991)) (node (lf 55531042021443) (lf 94565114216492) (lf 55531042021443) (lf 55531042021443)) (node (lf 9445746397716005126304) (lf 1130507969470382092) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3211553) (lf 6051252713483388846100) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335443) (lf 3375457) (lf 7674593214670058078230) (lf 1335443)) (node (lf 1035923583015338118) (lf 1117019159478976523) (lf 8781650092559614853200) (lf 1035923583015338118)) (node (lf 981896882577490058) (lf 9150449853951027707962) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136904835915977) (lf 138001058676774) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1302663) (lf 11543863340) (lf 8191246166121964421146) (lf 1302663)) (node (lf 4228243495) (lf 123158724870216) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 981894675970031688) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 1130525565414785092) (lf 2007219) (lf 2007219))) (node (node (lf 85232590957989897410068490) (lf 1026915279751708683) (lf 101166210220070) (lf 85232590957989897410068490)) (node (lf 4362592315) (lf 8412724189696705167388) (lf 4362592315) (lf 4362592315)) (node (lf 15101305051) (lf 126450951569492) (lf 15101305051) (lf 15101305051)) (node (lf 3195139) (lf 8781370831999322030092) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140627843104918) (lf 109960223178824) (lf 1071965570347876400) (lf 8191210140627843104918)) (node (lf 125907840311429) (lf 9150593961442522431532) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139264581) (lf 1130534358286712852) (lf 57731139264581) (lf 57731139264581)) (node (lf 3473717) (lf 8191093040436098662420) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221601413) (lf 3359083) (lf 1071957876451164182) (lf 13221601413)) (node (lf 58827831877675) (lf 10469851164) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082885) (lf 981886980462428218) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742821) (lf 138000118186026) (lf 7315742821) (lf 7315742821))) (node (node (lf 14026940557) (lf 1138772) (lf 972865486348222496) (lf 14026940557)) (node (lf 401425) (lf 15301640276) (lf 401425) (lf 401425)) (node (lf 12544308436063486509076) (lf 9150593976835685220424) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007269) (lf 999913474338046032) (lf 2007269) (lf 2007269))) (node (node (lf 18143888236557) (lf 119855827861556) (lf 7969849215037097885734) (lf 18143888236557)) (node (lf 1441187619047604256) (lf 94565113954348) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025195679) (lf 136347495776342) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195149) (lf 8781415867995595816972) (lf 3195149) (lf 3195149))) (node (node (lf 123708011454609) (lf 1117004867103031372) (lf 936856486981271620) (lf 123708011454609)) (node (lf 1035937878814244998) (lf 1116998268757737524) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9003056068993060733092) (lf 1130491477735243802) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473729) (lf 891794094777827348) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1269899) (lf 3473779) (lf 8781695096670051434518) (lf 1269899)) (node (lf 26941055131685) (lf 12885426228) (lf 26941055131685) (lf 26941055131685)) (node (lf 8117504253868195217548) (lf 8412634137495366893632) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909415) (lf 138002265882672) (lf 909415) (lf 909415))) (node (node (lf 14161240211) (lf 16643981323) (lf 7305658340891777351716) (lf 14161240211)) (node (lf 170428463464470) (lf 126458870415456) (lf 170428463464470) (lf 170428463464470)) (node (lf 66526963769429) (lf 1117004865827684428) (lf 66526963769429) (lf 66526963769429)) (node (lf 9445854497302812360920) (lf 6272559594774731063308) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 121506840682645) (lf 918836583665713163) (lf 8560262118987189125158) (lf 121506840682645)) (node (lf 4765294659) (lf 900814489246040108) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212121) (lf 9150621013826612281444) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211543) (lf 8781559983183671934988) (lf 3211543) (lf 3211543))) (node (node (lf 12013838499) (lf 126452897726550) (lf 1044953873154637912) (lf 12013838499)) (node (lf 5973286981) (lf 119852807913524) (lf 5973286981) (lf 5973286981)) (node (lf 135805324288199) (lf 1130496975696117792) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195211) (lf 8191237155624174780436) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1106053) (lf 3178841) (lf 7231844335302459260950) (lf 1106053)) (node (lf 94569074278532) (lf 1035951068926492768) (lf 8191291226307494019142) (lf 94569074278532)) (node (lf 1044953874766045382) (lf 125351439925300) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 8121032807) (lf 1130514568150859812) (lf 8121032807) (lf 8121032807))) (node (node (lf 7527046286980976582794) (lf 3359103) (lf 828755800259641370) (lf 7527046286980976582794)) (node (lf 1062944631225090188) (lf 136351925076026) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510223433) (lf 1026926275271098432) (lf 6510223433) (lf 6510223433)) (node (lf 1657385143260479536) (lf 1130512370872401982) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 86871553228934) (lf 837764092583575563) (lf 1044936279626416164) (lf 86871553228934)) (node (lf 9224227824150620029082) (lf 918820093004709916) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1558297154224209946) (lf 136347495612500) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1810621) (lf 7231817308207136849932) (lf 1810621) (lf 1810621))) (node (node (lf 6375596055) (lf 1008911876090232843) (lf 127555697705008) (lf 6375596055)) (node (lf 55531042086981) (lf 1026915279752052780) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 1130525561656688652) (lf 6913040483) (lf 6913040483)) (node (lf 3457321) (lf 7231844334202947633172) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1089541) (lf 3514795) (lf 882787994900496406) (lf 1089541)) (node (lf 3288653861) (lf 94568469331996) (lf 8781695136252470034526) (lf 3288653861)) (node (lf 119860392116362) (lf 8486403096093294919738) (lf 119860392116362) (lf 119860392116362)) (node (lf 136355080093896) (lf 1103490771497566246) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1187857) (lf 12483354682) (lf 8191327230915257237530) (lf 1187857)) (node (lf 12819226795) (lf 136352864600136) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 1117002666804412488) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 1103496271203270726) (lf 2023603) (lf 2023603))) (node (node (lf 120407060603027) (lf 1116987273641295883) (lf 1044926379994775590) (lf 120407060603027)) (node (lf 106115691405487) (lf 9150620974244193681436) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101304989) (lf 1026940568519524438) (lf 15101304989) (lf 15101304989)) (node (lf 3260675) (lf 747674507178983436) (lf 3260675) (lf 3260675))) (node (node (lf 53330676293661) (lf 1026930672914726923) (lf 999917870841004080) (lf 53330676293661)) (node (lf 1026930679425286276) (lf 1035922479409578028) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076773038304280644) (lf 1130494776001740822) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408183) (lf 828753600833699860) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1237127) (lf 3506539) (lf 7674728322658879438870) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 105564659515436) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793849541) (lf 1008908578226700346) (lf 121509793849541) (lf 121509793849541)) (node (lf 893005) (lf 1130514568553513002) (lf 893005) (lf 893005))) (node (node (lf 1543675923) (lf 14630469643) (lf 891813892027105312) (lf 1543675923)) (node (lf 483379) (lf 14630469718) (lf 483379) (lf 483379)) (node (lf 47834326425623) (lf 9150620998433449492552) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693419988130267224) (lf 1103509466550960216) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1279039888305635340) (lf 123151745187851) (lf 7674728331454972461094) (lf 1279039888305635340)) (node (lf 106115691389089) (lf 837764094328520748) (lf 106115691389089) (lf 106115691389089)) (node (lf 15034212510) (lf 9150593986731289870426) (lf 15034212510) (lf 15034212510)) (node (lf 3162383) (lf 1044912086343614476) (lf 3162383) (lf 3162383))) (node (node (lf 8265006124671624773776) (lf 123154362794068) (lf 1071964475802632260) (lf 8265006124671624773776)) (node (lf 1646665) (lf 981894675969933364) (lf 1646665) (lf 1646665)) (node (lf 61029942616135) (lf 137999044444186) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178821) (lf 855785094202769428) (lf 3178821) (lf 3178821)))) (node (node (node (lf 42334217707533) (lf 3375481) (lf 7231844337501482516506) (lf 42334217707533)) (node (lf 26941055082509) (lf 704564) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 981890277923520576) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449960551) (lf 122053643190320) (lf 7449960551) (lf 7449960551))) (node (node (lf 46732801122323) (lf 85771235524636) (lf 8781397866791225835556) (lf 46732801122323)) (node (lf 16644571321) (lf 15301689444) (lf 16644571321) (lf 16644571321)) (node (lf 12691900407449987498056) (lf 981896876067078220) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 9445854496202495295672) (lf 7305577262904345001996) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 121506572181645) (lf 981886979388424203) (lf 8781695105466144456742) (lf 121506572181645)) (node (lf 5570650179) (lf 918828887621337132) (lf 5570650179) (lf 5570650179)) (node (lf 141302345490641) (lf 16845283376) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162395) (lf 7231799298206673846292) (lf 3162395) (lf 3162395))) (node (node (lf 15235080355) (lf 7114244107) (lf 1071984267011932264) (lf 15235080355)) (node (lf 7047094345) (lf 136347495596084) (lf 7047094345) (lf 7047094345)) (node (lf 127008828350631) (lf 1130511269347491872) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375437) (lf 7969885233938512265236) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 738672805482364950) (lf 1597573)) (node (lf 1026915284114751620) (lf 1117015860944044043) (lf 8781623065464292442182) (lf 1026915284114751620)) (node (lf 58829174317131) (lf 136347495776308) (lf 58829174317131) (lf 58829174317131)) (node (lf 860261) (lf 1103509463061299236) (lf 860261) (lf 860261))) (node (node (lf 647199) (lf 3473791) (lf 936833390257504282) (lf 647199)) (node (lf 1433647) (lf 123158187999296) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 918844280784126024) (lf 123709085556881) (lf 123709085556881)) (node (lf 958547) (lf 1130522266477199422) (lf 958547) (lf 958547))) (node (node (lf 86871553228934) (lf 94563637493771) (lf 7674737337554715590692) (lf 86871553228934)) (node (lf 12685107373) (lf 85769021194268) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066907) (lf 119853881704532) (lf 122610245066907) (lf 122610245066907)) (node (lf 25636487230) (lf 8191048000041778364428) (lf 25636487230) (lf 25636487230))) (node (node (lf 12819112095) (lf 1035933474257109003) (lf 891820483057057840) (lf 12819112095)) (node (lf 97926681115941660810297348) (lf 8265123224305089069100) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6913024035) (lf 1103472078591655956) (lf 6913024035) (lf 6913024035)) (node (lf 3309867) (lf 8781370836397368541204) (lf 3309867) (lf 3309867)))) (node (node (node (lf 565253) (lf 3424613) (lf 999881586956959766) (lf 565253)) (node (lf 7046832167) (lf 109961632350236) (lf 7046832167) (lf 7046832167)) (node (lf 42336231399437) (lf 1026922976333430842) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076801067) (lf 1103496269055787046) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 5435957261) (lf 12885426187) (lf 7231871362397781671968) (lf 5435957261)) (node (lf 16040583343) (lf 123158993305676) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 1035937872303800392) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 1130525565549002822) (lf 1859763) (lf 1859763))) (node (node (lf 120409073868947) (lf 109960223064116) (lf 891813892429758502) (lf 120409073868947)) (node (lf 105565935583390) (lf 900814488306352172) (lf 105565935583390) (lf 105565935583390)) (node (lf 6510338139) (lf 1026943867054456918) (lf 6510338139) (lf 6510338139)) (node (lf 3482023) (lf 7453232280287582666764) (lf 3482023) (lf 3482023))) (node (node (lf 87046201075363972919820304) (lf 1117002667811340360) (lf 1071984262045827120) (lf 87046201075363972919820304)) (node (lf 56629748359235) (lf 900825483422728244) (lf 56629748359235) (lf 56629748359235)) (node (lf 107598678076773038304034852) (lf 1103489670912180246) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3440955) (lf 7674593213570546450452) (lf 3440955) (lf 3440955)))) (node (node (node (lf 598033) (lf 3408241) (lf 8191246163922941165590) (lf 598033)) (node (lf 102815948431523) (lf 11543429164) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886871693) (lf 7527172407557188288576) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315497005) (lf 1130534359763107882) (lf 7315497005) (lf 7315497005))) (node (node (lf 10134659219) (lf 15301927012) (lf 7969885240535582031904) (lf 10134659219)) (node (lf 102266595197074) (lf 868438) (lf 102266595197074) (lf 102266595197074)) (node (lf 1777753) (lf 1035940071327039564) (lf 1777753) (lf 1777753)) (node (lf 141303956299993) (lf 1130534363252768862) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 88521223397517) (lf 126452897726516) (lf 7969885243834116915238) (lf 88521223397517)) (node (lf 141300197695649) (lf 864785692092792876) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332690018337) (lf 9150621008329054142554) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293455) (lf 1071957875780075532) (lf 3293455) (lf 3293455))) (node (node (lf 2617548835) (lf 9060565076) (lf 999907981276201030) (lf 2617548835)) (node (lf 4899528773) (lf 112155823800372) (lf 4899528773) (lf 4899528773)) (node (lf 13208364209916567371846) (lf 1130512368456482842) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3162439) (lf 999900282278887444) (lf 3162439) (lf 3162439)))) (node (node (node (lf 81000834017446539126980612) (lf 3473785) (lf 738675004505620506) (lf 81000834017446539126980612)) (node (lf 11068532859376786292748) (lf 15435874356) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449747535) (lf 1116998268757901376) (lf 7449747535) (lf 7449747535)) (node (lf 16040902830) (lf 138004279394352) (lf 16040902830) (lf 16040902830))) (node (node (lf 10182836931262867980292) (lf 918820090991050763) (lf 855774093315014692) (lf 10182836931262867980292)) (node (lf 34638576050203) (lf 774704903452196892) (lf 34638576050203) (lf 34638576050203)) (node (lf 15034163400) (lf 9150593979034708475980) (lf 15034163400) (lf 15034163400)) (node (lf 2105595) (lf 8191020978444014092300) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615939724) (lf 102261695397899) (lf 855785095679164458) (lf 8117414157133615939724)) (node (lf 14161584323) (lf 8486421102795223040044) (lf 14161584323) (lf 14161584323)) (node (lf 123709890961569) (lf 693631316280950796) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326235) (lf 6051225691885624573972) (lf 3326235) (lf 3326235))) (node (node (lf 1351717) (lf 1008926172358901850) (lf 8191246185913173721150) (lf 1351717)) (node (lf 119310502125765) (lf 126450683002932) (lf 119310502125765) (lf 119310502125765)) (node (lf 9076870068535266394310) (lf 999887086058979360) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211601) (lf 7969930269934786052116) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 548869) (lf 3391829) (lf 8560289130689348747284) (lf 548869)) (node (lf 3557138469) (lf 119853881704459) (lf 7674737355146901635140) (lf 3557138469)) (node (lf 119311039013061) (lf 1035947767908483124) (lf 119311039013061) (lf 119311039013061)) (node (lf 9076870067985174806694) (lf 1130496975964553252) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 95118293049477) (lf 3375485) (lf 7010510430214329516058) (lf 95118293049477)) (node (lf 130303739125925) (lf 12482936890) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731143) (lf 8265123235300205346880) (lf 7449731143) (lf 7449731143)) (node (lf 7449976913) (lf 134703329247300) (lf 7449976913) (lf 7449976913))) (node (node (lf 10470203538) (lf 1035913683047514123) (lf 1071946878650023972) (lf 10470203538)) (node (lf 1414162721943142426) (lf 7379535384781250838556) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1794139) (lf 9150621000632472748108) (lf 1794139) (lf 1794139)) (node (lf 2105581) (lf 675616913140924428) (lf 2105581) (lf 2105581))) (node (node (lf 2214846487) (lf 918839882200645643) (lf 7969903260431649685546) (lf 2214846487)) (node (lf 14161633475) (lf 1008900880974118956) (lf 14161633475) (lf 14161633475)) (node (lf 9445746397716005191888) (lf 1130496974353940492) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3490077) (lf 7305604288900155785236) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3162463) (lf 7010510428015306260502) (lf 1204363)) (node (lf 843815) (lf 1117018061242564708) (lf 8191327260602071187536) (lf 843815)) (node (lf 99740291233317385855918090) (lf 8412580091001303466042) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 860233) (lf 137999849750566) (lf 860233) (lf 860233))) (node (node (lf 1433745) (lf 10470121500) (lf 1044936278955327514) (lf 1433745)) (node (lf 3154468903) (lf 112163608428616) (lf 3154468903) (lf 3154468903)) (node (lf 123159329734800) (lf 918844282260521032) (lf 123159329734800) (lf 123159329734800)) (node (lf 2023669) (lf 1130512371275055172) (lf 2023669) (lf 2023669))) (node (node (lf 85231410240267290920763402) (lf 1008900880973791243) (lf 8781695104366632828964) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 8412697168098940895260) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029609626) (lf 1117015860944044116) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303889002688) (lf 7231844329804901122060) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12819095703) (lf 918844284206678088) (lf 972886377069330480) (lf 12819095703)) (node (lf 125907840344261) (lf 8412724198492798189612) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369789603) (lf 138001058529300) (lf 15369789603) (lf 15369789603)) (node (lf 3375413) (lf 7453223277486374420500) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630683653) (lf 3408231) (lf 972878684648833046) (lf 4630683653)) (node (lf 860209) (lf 123155772080156) (lf 860209) (lf 860209)) (node (lf 12249124497688531386380) (lf 1035930175722405946) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13355929156955920744490) (lf 1071947978631921702) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 5436088337) (lf 13691347020) (lf 101165807566880) (lf 5436088337)) (node (lf 401453) (lf 704596) (lf 401453) (lf 401453)) (node (lf 12544308436063486623812) (lf 9150566955237920948296) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 958549) (lf 1130517869235929162) (lf 958549) (lf 958549))) (node (node (lf 8043618172539877081226) (lf 9328820276) (lf 1044936279760633894) (lf 8043618172539877081226)) (node (lf 35738356162593) (lf 1008900880973856812) (lf 35738356162593) (lf 35738356162593)) (node (lf 6376087639) (lf 1117018059967332438) (lf 6376087639) (lf 6376087639)) (node (lf 3260681) (lf 7305676342096147333132) (lf 3260681) (lf 3260681))) (node (node (lf 106113677893777) (lf 1035940071326973963) (lf 1044939579503476798) (lf 106113677893777)) (node (lf 12027736550504854519879) (lf 1008911876090232884) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 130307497435301) (lf 1130525562327777302) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375425) (lf 7674611227969055965204) (lf 3375425) (lf 3375425)))) (node (node (node (lf 352267) (lf 3359091) (lf 8191327228716233981974) (lf 352267)) (node (lf 837764100167843978) (lf 11543593004) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306155323533) (lf 918839882871832640) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 138001863180336) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 868363) (lf 747687701318516772) (lf 12013723795)) (node (lf 3422871575) (lf 14630600794) (lf 3422871575) (lf 3422871575)) (node (lf 66526963769431) (lf 1026932871938097228) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956185273) (lf 5903624713299868942348) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121506572230797) (lf 136347495333899) (lf 8560226090190170095654) (lf 121506572230797)) (node (lf 1153027620231119008) (lf 864785693569187884) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1585320401457250336) (lf 9150621011627589025888) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277077) (lf 8191246158425383026700) (lf 3277077) (lf 3277077))) (node (node (lf 6644129827) (lf 123154362794070) (lf 999913478834339920) (lf 6644129827)) (node (lf 48933703852101) (lf 112157300195380) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805726957799) (lf 1130534358689366042) (lf 135805726957799) (lf 135805726957799)) (node (lf 3408201) (lf 7453367392674450538516) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 548883) (lf 3539285) (lf 6125039690877872898070) (lf 548883)) (node (lf 55528894341157) (lf 1026943869403299936) (lf 8560226106682844512324) (lf 55528894341157)) (node (lf 972891882211819716) (lf 1035951066443415604) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8121032807) (lf 1130507971080994852) (lf 8121032807) (lf 8121032807))) (node (node (lf 6346382602072256233604) (lf 3473789) (lf 8191102050933888303130) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 125356808634426) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 9150566950839874437184) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315726417) (lf 134705745166440) (lf 7315726417) (lf 7315726417))) (node (node (lf 1237015) (lf 94567060111404) (lf 936849888569327652) (lf 1237015)) (node (lf 105015911211163) (lf 900805693153017884) (lf 105015911211163) (lf 105015911211163)) (node (lf 50033349713947) (lf 125351037157460) (lf 50033349713947) (lf 50033349713947)) (node (lf 2007229) (lf 6125012663782550487052) (lf 2007229) (lf 2007229))) (node (node (lf 4228112411) (lf 105558888153099) (lf 114361557975088) (lf 4228112411)) (node (lf 46734412161093) (lf 1116987273641623596) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397715736690848) (lf 1130511268005314572) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3244321) (lf 6125039689778361270292) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597587) (lf 3408225) (lf 7969741119849947774998) (lf 1597587)) (node (lf 126455045701766) (lf 1117019160754192486) (lf 8560289168072744091736) (lf 126455045701766)) (node (lf 112163810721930) (lf 900822185693216826) (lf 112163810721930) (lf 112163810721930)) (node (lf 136904835899593) (lf 1130507971215212582) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1433735) (lf 1105972) (lf 7674755346455666966554) (lf 1433735)) (node (lf 7449468967) (lf 125357748158536) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 1008916274136907848) (lf 6107603027) (lf 6107603027)) (node (lf 2056439) (lf 1103512763743715396) (lf 2056439) (lf 2056439))) (node (node (lf 87421711769747) (lf 1026915282369413164) (lf 855775192826642470) (lf 87421711769747)) (node (lf 532543) (lf 1008892085552283676) (lf 532543) (lf 532543)) (node (lf 14832853197) (lf 1117019159478976596) (lf 14832853197) (lf 14832853197)) (node (lf 3219847) (lf 828752500785184780) (lf 3219847) (lf 3219847))) (node (node (lf 1318945) (lf 109960491614280) (lf 972888576092618800) (lf 1318945)) (node (lf 1026932878649893058) (lf 8486529189186280128556) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 59930162520133) (lf 1130488178931875862) (lf 59930162520133) (lf 59930162520133)) (node (lf 3506485) (lf 8560027921910960783380) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074183301) (lf 3391851) (lf 7305766419586253045782) (lf 11074183301)) (node (lf 58827831894059) (lf 136349911810076) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510062301387) (lf 9150566947541339553850) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315742797) (lf 1130507971483648042) (lf 7315742797) (lf 7315742797))) (node (node (lf 14027071633) (lf 1106006) (lf 1044923081459892256) (lf 14027071633)) (node (lf 1466419) (lf 15435874388) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 8486529204579442917448) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130791) (lf 1130525566220091472) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944730714125) (lf 119852807651339) (lf 8560145025396877279270) (lf 15944730714125)) (node (lf 175926222913568) (lf 1116987273641361452) (lf 175926222913568) (lf 175926222913568)) (node (lf 15034212570) (lf 8412724223781565628506) (lf 15034212570) (lf 15034212570)) (node (lf 3244301) (lf 101164465389580) (lf 3244301) (lf 3244301))) (node (node (lf 864779649745649808) (lf 9060401236) (lf 972885284000301124) (lf 864779649745649808)) (node (lf 1035937878814244998) (lf 918844280247222324) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9003074083391570215076) (lf 1130493676758532122) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506497) (lf 972858889278455828) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1400971) (lf 3506547) (lf 6051252716781923729434) (lf 1400971)) (node (lf 26941055131661) (lf 13422362676) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707800064226900869260) (lf 8486421113790339317824) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927759) (lf 134704133701680) (lf 7449927759) (lf 7449927759))) (node (node (lf 7748434236364146507923) (lf 16644137080) (lf 7453232293481722200100) (lf 7748434236364146507923)) (node (lf 170427658059798) (lf 15033253984) (lf 170427658059798) (lf 170427658059798)) (node (lf 66526426865737) (lf 8265123241897275113548) (lf 66526426865737) (lf 66526426865737)) (node (lf 9445854497302812360888) (lf 666609713886167052) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 103914654638221) (lf 102260219002891) (lf 8781623047872106397734) (lf 103914654638221)) (node (lf 5033730115) (lf 8043681230626878980140) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212113) (lf 1117018059967381604) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227927) (lf 8781650055176219508748) (lf 3227927) (lf 3227927))) (node (node (lf 15235063971) (lf 126450683002891) (lf 1071975470918910040) (lf 15235063971)) (node (lf 7047028805) (lf 123151745450036) (lf 7047028805) (lf 7047028805)) (node (lf 135805324288167) (lf 134700912214048) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244363) (lf 8560172037099036901396) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 8191075027137100775446) (lf 1138821)) (node (lf 125355869642914) (lf 123154362876000) (lf 8560226107782356140102) (lf 125355869642914)) (node (lf 1044953874766045380) (lf 1117018059967332404) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 7047274569) (lf 1103496268921569316) (lf 7047274569) (lf 7047274569))) (node (node (lf 253969) (lf 3383707) (lf 7674611231267590848538) (lf 253969)) (node (lf 1062952877763674252) (lf 12885590080) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 101553310987325458780586000) (lf 1035933474525855808) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1657385143260282928) (lf 1130514569895690302) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 86871553228934) (lf 864785690750451723) (lf 1071957877390688292) (lf 86871553228934)) (node (lf 9224227824150619963546) (lf 85767679016988) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1558295504352788506) (lf 1008926169741606996) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 9445858999802391134396) (lf 7305604284502109274124) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 6375858207) (lf 1026926277217255488) (lf 130854232637488) (lf 6375858207)) (node (lf 55531042021381) (lf 1035922479141011500) (lf 55531042021381) (lf 55531042021381)) (node (lf 7181475939) (lf 1103512759985618956) (lf 7181475939) (lf 7181475939)) (node (lf 3522857) (lf 7305631310497920057364) (lf 3522857) (lf 3522857)))) (node (node (node (lf 106501) (lf 3539297) (lf 891795194289455126) (lf 106501)) (node (lf 319525) (lf 10469408796) (lf 319525) (lf 319525)) (node (lf 1679437) (lf 8043699252721969889338) (lf 1679437) (lf 1679437)) (node (lf 136355080077512) (lf 1130512369261789222) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 139277) (lf 12482723851) (lf 8781650062872800903194) (lf 139277)) (node (lf 16040452267) (lf 13690896460) (lf 16040452267) (lf 16040452267)) (node (lf 5839151123) (lf 981894675970048072) (lf 5839151123) (lf 5839151123)) (node (lf 2056419) (lf 1130517868967493702) (lf 2056419) (lf 2056419))) (node (node (lf 120409073885339) (lf 102263909990452) (lf 1071947978161651750) (lf 120409073885339)) (node (lf 106115691405471) (lf 1116978477548781596) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832738461) (lf 1035947767908483158) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 828753600296828940) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293649) (lf 1035937874518523976) (lf 1044953867785797680) (lf 53330676293649)) (node (lf 1026932878448541828) (lf 9150620983040286703660) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076773038304280612) (lf 1130496975025029142) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424567) (lf 7010510426915794632724) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1368199) (lf 3539307) (lf 8191237156723686408214) (lf 1368199)) (node (lf 90068884532267570048622602) (lf 109962706092076) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130305886871749) (lf 1026922976736215098) (lf 130305886871749) (lf 130305886871749)) (node (lf 892973) (lf 1130517867088445482) (lf 892973) (lf 892973))) (node (node (lf 1812111379) (lf 15033491552) (lf 1044936279357980704) (lf 1812111379)) (node (lf 417827) (lf 15033172054) (lf 417827) (lf 417827)) (node (lf 52232641372183) (lf 1117002666804592712) (lf 52232641372183) (lf 52232641372183)) (node (lf 206716307144808) (lf 1130534362850115672) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1279038238836817932) (lf 123154631229492) (lf 7969876236634862157862) (lf 1279038238836817932)) (node (lf 141300197744825) (lf 8412553061706957799468) (lf 141300197744825) (lf 141300197744825)) (node (lf 14967062686) (lf 1026940568922259546) (lf 14967062686) (lf 14967062686)) (node (lf 3211535) (lf 855785093665898508) (lf 3211535) (lf 3211535))) (node (node (lf 1008911880453079184) (lf 123151745449995) (lf 909835988728627270) (lf 1008911880453079184)) (node (lf 44535120453701) (lf 1008916274136809524) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029942616103) (lf 138001058578458) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195205) (lf 882806691967041556) (lf 3195205) (lf 3195205)))) (node (node (node (lf 42334217805837) (lf 3408249) (lf 7305631313796454940698) (lf 42334217805837)) (node (lf 59926672416805) (lf 14630469684) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436465227) (lf 1008911876090396736) (lf 5436465227) (lf 5436465227)) (node (lf 7449960527) (lf 134705073340464) (lf 7449960527) (lf 7449960527))) (node (node (lf 46731190509573) (lf 864776894657298443) (lf 828755800930730020) (lf 46731190509573)) (node (lf 2031801) (lf 136354743648356) (lf 2031801) (lf 2031801)) (node (lf 12691900407449987481672) (lf 9150566957436944203852) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 2056411) (lf 7453151215494289850380) (lf 2056411) (lf 2056411))) (node (node (lf 6936696433977169445004) (lf 981886982677020730) (lf 101166478655530) (lf 6936696433977169445004)) (node (lf 6644392003) (lf 8043699245025388494892) (lf 6644392003) (lf 6644392003)) (node (lf 123710025113761) (lf 138001460928574) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195163) (lf 7305586274501646270484) (lf 3195163) (lf 3195163))) (node (node (lf 12013887651) (lf 9329000534) (lf 7674728344649111994430) (lf 12013887651)) (node (lf 7047159881) (lf 119852807929908) (lf 7047159881) (lf 7047159881)) (node (lf 135805726941351) (lf 1130512368859136032) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457357) (lf 8191246162823429537812) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 7231862349700968775702) (lf 1138823)) (node (lf 125355869642884) (lf 1117015862219309152) (lf 8560289158177139441734) (lf 125355869642884)) (node (lf 58829979623499) (lf 7379562422871689527354) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121032805) (lf 1103512761596231716) (lf 8121032805) (lf 8121032805))) (node (node (lf 9961593105864873607178) (lf 3506559) (lf 1071941381091885082) (lf 9961593105864873607178)) (node (lf 3288719403) (lf 125357211287616) (lf 3288719403) (lf 3288719403)) (node (lf 123709085524113) (lf 918844280918343752) (lf 123709085524113) (lf 123709085524113)) (node (lf 811091) (lf 1130525565012131902) (lf 811091) (lf 811091))) (node (node (lf 1269787) (lf 94567328809004) (lf 7969885242734605287460) (lf 1269787)) (node (lf 12685107357) (lf 981870486714236956) (lf 12685107357) (lf 12685107357)) (node (lf 122610245001371) (lf 1117012562409111636) (lf 122610245001371) (lf 122610245001371)) (node (lf 25636356158) (lf 8781343810401557757964) (lf 25636356158) (lf 25636356158))) (node (node (lf 14966595743) (lf 105560230330379) (lf 936856480001851440) (lf 14966595743)) (node (lf 97926681115943860034904068) (lf 8412697176895033917484) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7181459523) (lf 1103473178103300116) (lf 7181459523) (lf 7181459523)) (node (lf 3375405) (lf 6125057704176870785044) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1409392645) (lf 3457381) (lf 1071939182068629526) (lf 1409392645)) (node (lf 860199) (lf 112160655638556) (lf 860199) (lf 860199)) (node (lf 44535388872717) (lf 1035930175722389562) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076604459) (lf 1130517866820010022) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 270353) (lf 12886040640) (lf 7305658338692754096160) (lf 270353)) (node (lf 1071961176664260774) (lf 125358016593996) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14698569875) (lf 109958277021768) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 1103509465343000646) (lf 1728691) (lf 1728691))) (node (node (lf 6862900449933387776138) (lf 109955995041803) (lf 909828290939273254) (lf 6862900449933387776138)) (node (lf 864796144299262110) (lf 918828887084269612) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510338135) (lf 1035951066443415638) (lf 6510338135) (lf 6510338135)) (node (lf 3383707) (lf 8191102043237306908684) (lf 3383707) (lf 3383707))) (node (node (lf 10625756967207516225552) (lf 112155958018059) (lf 882809992917844030) (lf 10625756967207516225552)) (node (lf 56630687899719) (lf 918839882200645684) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108474425541) (lf 1130511268676403222) (lf 128108474425541) (lf 128108474425541)) (node (lf 3473723) (lf 7969741118750436147220) (lf 3473723) (lf 3473723)))) (node (node (node (lf 145140366835716) (lf 3441009) (lf 8781541974282720559126) (lf 145140366835716)) (node (lf 102816082649251) (lf 119858310889516) (lf 102816082649251) (lf 102816082649251)) (node (lf 121510062301381) (lf 900825484228100160) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676941) (lf 12348989488) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403094675) (lf 15301959780) (lf 8560181050895361425440) (lf 10403094675)) (node (lf 1387172460461703204) (lf 16643981398) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332287348821) (lf 112157300260940) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775456473) (lf 1103512766159634536) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 121506840682651) (lf 126450682724363) (lf 8191246172719034187814) (lf 121506840682651)) (node (lf 869299194305118368) (lf 864785692227010604) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 53332689952801) (lf 1117012562409242714) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326223) (lf 7305766414088694906892) (lf 3326223) (lf 3326223))) (node (node (lf 2885984291) (lf 7114227723) (lf 1044943977549987910) (lf 2885984291)) (node (lf 48933703852103) (lf 981896874993221684) (lf 48933703852103) (lf 48933703852103)) (node (lf 13208364209916567371814) (lf 1130514567479771162) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3211591) (lf 1044936278552674324) (lf 3211591) (lf 3211591)))) (node (node (node (lf 112709673787525) (lf 3506553) (lf 8781388854094412939290) (lf 112709673787525)) (node (lf 11068532857727317475340) (lf 868404) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5302214727) (lf 981890277923536960) (lf 5302214727) (lf 5302214727)) (node (lf 1958062) (lf 130849736343600) (lf 1958062) (lf 1958062))) (node (node (lf 10182981046450943836164) (lf 85767678558219) (lf 882795691481890852) (lf 10182981046450943836164)) (node (lf 32439015923739) (lf 8043555121041219354652) (lf 32439015923739) (lf 32439015923739)) (node (lf 16644833497) (lf 8486529206778466173004) (lf 16644833497) (lf 16644833497)) (node (lf 2056429) (lf 8559955859918876213260) (lf 2056429) (lf 2056429))) (node (node (lf 8117414155484147122316) (lf 102263910383674) (lf 1044936280029069354) (lf 8117414155484147122316)) (node (lf 15235326147) (lf 918828889097732140) (lf 15235326147) (lf 15235326147)) (node (lf 123709890896033) (lf 1130488178260787212) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375389) (lf 6125012668180596998164) (lf 3375389) (lf 3375389))) (node (node (lf 3557072931) (lf 1008926169741606923) (lf 8560226103384309628990) (lf 3557072931)) (node (lf 128106595147973) (lf 7114244148) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266394278) (lf 1130525562998865952) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244369) (lf 8191291198819703324692) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 155659) (lf 3424597) (lf 5903651740395191353366) (lf 155659)) (node (lf 6778363941) (lf 119856096428122) (lf 7969885260326791331908) (lf 6778363941)) (node (lf 128107132035269) (lf 119853881704500) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 134701180649508) (lf 1908841) (lf 1908841))) (node (node (lf 112710479093893) (lf 3391869) (lf 7305658335394219212826) (lf 112710479093893)) (node (lf 103915460059277) (lf 12482953274) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449862223) (lf 8412697187890150195264) (lf 7449862223) (lf 7449862223)) (node (lf 7449944145) (lf 134703463465030) (lf 7449944145) (lf 7449944145))) (node (node (lf 10000416900) (lf 85769020735499) (lf 855785095276511268) (lf 10000416900)) (node (lf 105016045559963) (lf 8412553052910864777244) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909905995) (lf 1117004865827848268) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105565) (lf 7231799293808627335180) (lf 2105565) (lf 2105565))) (node (node (lf 4228128799) (lf 105562176651328) (lf 104465953177648) (lf 4228128799)) (node (lf 15235375299) (lf 1026915279752036396) (lf 15235375299) (lf 15235375299)) (node (lf 8302034753247350751392) (lf 134699570036748) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522845) (lf 7969687075554907602964) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3318163) (lf 7231871356900223533078) (lf 1335435)) (node (lf 127005338427555) (lf 126450951569419) (lf 8560262142076933308496) (lf 127005338427555)) (node (lf 99740291233317385788735498) (lf 8486367067296275890234) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835916005) (lf 101166210785318) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1302667) (lf 11543830572) (lf 7305766421785276301338) (lf 1302667)) (node (lf 4228243499) (lf 13422461000) (lf 4228243499) (lf 4228243499)) (node (lf 123159329702032) (lf 9150503904843137646664) (lf 123159329702032) (lf 123159329702032)) (node (lf 2056437) (lf 1103500669115629636) (lf 2056437) (lf 2056437))) (node (node (lf 85232590831888008332066826) (lf 1008900883859898412) (lf 828755801064947750) (lf 85232590831888008332066826)) (node (lf 4362592315) (lf 981870487788011548) (lf 4362592315) (lf 4362592315)) (node (lf 9224362949183415074970) (lf 125351439925332) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162371) (lf 7305631306099873546252) (lf 3162371) (lf 3162371))) (node (node (lf 14966579351) (lf 109960223162440) (lf 999907975236206640) (lf 14966579351)) (node (lf 112713432342661) (lf 8486511174787770613804) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504007331) (lf 1130507970007253012) (lf 15504007331) (lf 15504007331)) (node (lf 3391797) (lf 7674584206371291693076) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000375941) (lf 3424615) (lf 999900282413105174) (lf 10000375941)) (node (lf 1333122667527847972) (lf 125354795368476) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 12249124496039062568972) (lf 8265123232001670463546) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941613) (lf 1103512761730449446) (lf 1941613) (lf 1941613))) (node (node (lf 5436219409) (lf 1106004) (lf 882793492458635296) (lf 5436219409)) (node (lf 4362477613) (lf 14630469716) (lf 4362477613) (lf 4362477613)) (node (lf 12544308436063486623764) (lf 8486511190180933402696) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 958517) (lf 1130525565817438282) (lf 958517) (lf 958517))) (node (node (lf 1286173) (lf 9060401204) (lf 1071957877524906022) (lf 1286173)) (node (lf 175926223028272) (lf 1026915279751774252) (lf 175926223028272) (lf 175926223028272)) (node (lf 6376054863) (lf 126450951569494) (lf 6376054863) (lf 6376054863)) (node (lf 3326217) (lf 7453250294686092181516) (lf 3326217) (lf 3326217))) (node (node (lf 123705863938193) (lf 112157300195339) (lf 1071961177267748926) (lf 123705863938193)) (node (lf 12027736550504854511682) (lf 1026926274868150324) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9003074085041039229124) (lf 1130531059885998102) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408193) (lf 101165002260500) (lf 3408193) (lf 3408193)))) (node (node (node (lf 614411) (lf 3391859) (lf 8560262110191096102934) (lf 614411)) (node (lf 837765199679471754) (lf 136350985551916) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130305886822541) (lf 8043699256020504772672) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960551) (lf 134703462531120) (lf 7449960551) (lf 7449960551))) (node (node (lf 14161207443) (lf 1138794) (lf 828753601907441700) (lf 14161207443)) (node (lf 4228177943) (lf 136354072559706) (lf 4228177943) (lf 4228177943)) (node (lf 66526426882121) (lf 1035940071327055948) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956054201) (lf 6051198665889813790732) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 88521223348365) (lf 136348770959412) (lf 8781587019075087368230) (lf 88521223348365)) (node (lf 1153027620096901280) (lf 7527172396562072010796) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 12986944728738332016672) (lf 1117015860944126048) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3326229) (lf 8781541968785162420236) (lf 3326229) (lf 3326229))) (node (node (lf 11208532131) (lf 123151745466379) (lf 1044949475108126800) (lf 11208532131)) (node (lf 5436416069) (lf 1117004865827602484) (lf 5436416069) (lf 5436416069)) (node (lf 131407277777095) (lf 1130493677161185312) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457353) (lf 7674728321559367811092) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548899) (lf 3424599) (lf 720658406972850198) (lf 548899)) (node (lf 125905692565667) (lf 1035951068658057312) (lf 8560262135479863541828) (lf 125905692565667)) (node (lf 1044949476249747652) (lf 123152416636980) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7047274569) (lf 1103490771363348516) (lf 7047274569) (lf 7047274569))) (node (node (lf 7526974222789667537028) (lf 3506557) (lf 8560036932408750424090) (lf 7526974222789667537028)) (node (lf 846771849111306380) (lf 126456320278586) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436448841) (lf 8486511185782886891584) (lf 5436448841) (lf 5436448841)) (node (lf 7047094321) (lf 134706147819630) (lf 7047094321) (lf 7047094321))) (node (node (lf 5838659603) (lf 94561490010123) (lf 972878685588357156) (lf 5838659603)) (node (lf 102816351084699) (lf 8043681221830785957916) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558297154224275530) (lf 126450683002964) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1941725) (lf 6272586616372495335436) (lf 1941725) (lf 1941725))) (node (node (lf 6375596059) (lf 981890277923356683) (lf 118759604551728) (lf 6375596059)) (node (lf 55530505183301) (lf 981879282807259180) (lf 55530505183301) (lf 55530505183301)) (node (lf 9445746396616225063072) (lf 1130512367516958732) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3277089) (lf 6272613642368306118676) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597603) (lf 3440993) (lf 8560036930209727168534) (lf 1597603)) (node (lf 126455515504774) (lf 136347495776267) (lf 8781650096957661364312) (lf 126455515504774)) (node (lf 119860459298954) (lf 900822185827434554) (lf 119860459298954) (lf 119860459298954)) (node (lf 136355080093924) (lf 1103489671985922086) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1433759) (lf 425995) (lf 8560226083593100328986) (lf 1433759)) (node (lf 7449600047) (lf 126457259802696) (lf 7449600047) (lf 7449600047)) (node (lf 5704933443) (lf 1035937872303784008) (lf 5704933443) (lf 5704933443)) (node (lf 2023651) (lf 1130534361507938372) (lf 2023651) (lf 2023651))) (node (node (lf 102815008792731) (lf 1035922479140667403) (lf 891803990382477350) (lf 102815008792731)) (node (lf 4228341807) (lf 1026906484061798428) (lf 4228341807) (lf 4228341807)) (node (lf 14832853149) (lf 136347495776340) (lf 14832853149) (lf 14832853149)) (node (lf 3227907) (lf 7231862344203410636812) (lf 3227907) (lf 3227907))) (node (node (lf 53328528793629) (lf 1008916276754251848) (lf 972891874627551280) (lf 53328528793629)) (node (lf 918844288368394372) (lf 1026915280154820652) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 59930162520101) (lf 1130491477466808342) (lf 59930162520101) (lf 59930162520101)) (node (lf 3522869) (lf 6272640663966070390804) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221666949) (lf 3441003) (lf 7969849206241004863510) (lf 13221666949)) (node (lf 58827831861283) (lf 11543150636) (lf 58827831861283) (lf 58827831861283)) (node (lf 130306155323595) (lf 8412724206189379584058) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742765) (lf 1130511270018580522) (lf 7315742765) (lf 7315742765))) (node (node (lf 114359947894924) (lf 704523) (lf 855785095008075808) (lf 114359947894924)) (node (lf 434227) (lf 868436) (lf 434227) (lf 434227)) (node (lf 52232775720983) (lf 9150611991234194735176) (lf 52232775720983) (lf 52232775720983)) (node (lf 16645021926) (lf 1103509466014089296) (lf 16645021926) (lf 16645021926))) (node (node (lf 18143888187405) (lf 119856096297012) (lf 8781505954281794551846) (lf 18143888187405)) (node (lf 106115691421881) (lf 7084387488397454164012) (lf 106115691421881) (lf 106115691421881)) (node (lf 123160269373598) (lf 8486511200076538052698) (lf 123160269373598) (lf 123160269373598)) (node (lf 3260685) (lf 882782497342357516) (lf 3260685) (lf 3260685))) (node (node (lf 1008894837821505680) (lf 119855827861588) (lf 999906881764573252) (lf 1008894837821505680)) (node (lf 126457260597382) (lf 109956800512052) (lf 126457260597382) (lf 126457260597382)) (node (lf 9003074085041038983332) (lf 1130494776270176282) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522881) (lf 999880487445331988) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1663115) (lf 3539315) (lf 6125039693076896153626) (lf 1663115)) (node (lf 59926672416811) (lf 13690830900) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854109071898132620) (lf 918839884214009920) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927727) (lf 138002668585008) (lf 7449927727) (lf 7449927727))) (node (node (lf 1220629) (lf 774704900767711243) (lf 7969741127546529169444) (lf 1220629)) (node (lf 1573049) (lf 136354475212896) (lf 1573049) (lf 1573049)) (node (lf 66526963769417) (lf 8412697194487219961932) (lf 66526963769417) (lf 66526963769417)) (node (lf 9445854497302812229816) (lf 7010429357724455305228) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 121506840682637) (lf 102260353220619) (lf 8560289140584953397286) (lf 121506840682637)) (node (lf 5033746499) (lf 8486403088396713525292) (lf 5033746499) (lf 5033746499)) (node (lf 123710025179345) (lf 1117019159479009382) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277079) (lf 6051207677487115059220) (lf 3277079) (lf 3277079))) (node (node (lf 11476983971) (lf 126453166162006) (lf 1044957171689521246) (lf 11476983971)) (node (lf 57730333810761) (lf 125351037141044) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108608413863) (lf 137999447097376) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260747) (lf 7453376399873705295892) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 6125057705276382412822) (lf 1204357)) (node (lf 1026915284114751620) (lf 123152416636939) (lf 8191327255104513048646) (lf 1026915284114751620)) (node (lf 1663051) (lf 126450951569460) (lf 1663051) (lf 1663051)) (node (lf 8121032805) (lf 1103500666968145956) (lf 8121032805) (lf 8121032805))) (node (node (lf 385041) (lf 3408255) (lf 7969759136447480545306) (lf 385041)) (node (lf 8707709974640019669132) (lf 12885606464) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085556937) (lf 9150620994035402981440) (lf 123709085556937) (lf 123709085556937)) (node (lf 1657384043480219696) (lf 936853183950094398) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10134634630) (lf 864785695783780396) (lf 7969876235535350530084) (lf 10134634630)) (node (lf 9224218816401005428890) (lf 981870486714220572) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765570287405265141786) (lf 1026940568519524436) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 7449862207) (lf 7453178237092054122508) (lf 7449862207) (lf 7449862207))) (node (node (lf 10805829787) (lf 1026926274868150283) (lf 909831583300042800) (lf 10805829787)) (node (lf 97926090784102505085681668) (lf 94565114232876) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181492323) (lf 1130534357749841932) (lf 7181492323) (lf 7181492323)) (node (lf 3162411) (lf 7453205263087864905748) (lf 3162411) (lf 3162411)))) (node (node (node (lf 172037) (lf 3375461) (lf 936831191234248726) (lf 172037)) (node (lf 7046750245) (lf 102265050841116) (lf 7046750245) (lf 7046750245)) (node (lf 44535388921925) (lf 918836585679126586) (lf 44535388921925) (lf 44535388921925)) (node (lf 59930564976683) (lf 1103492970520854566) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 2214731789) (lf 12483387450) (lf 747685502295261216) (lf 2214731789)) (node (lf 12819226791) (lf 13690912844) (lf 12819226791) (lf 12819226791)) (node (lf 6107586627) (lf 1008916274136924232) (lf 6107586627) (lf 6107586627)) (node (lf 2056371) (lf 1103500669249847366) (lf 2056371) (lf 2056371))) (node (node (lf 102815008776339) (lf 105562176487476) (lf 855785095410728998) (lf 102815008776339)) (node (lf 864796144299262110) (lf 837764092583641132) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1826911) (lf 119853881704534) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 7010510422517748121612) (lf 3416479) (lf 3416479))) (node (node (lf 10625612834976808796176) (lf 1035937874786959432) (lf 1071975465952673840) (lf 10625612834976808796176)) (node (lf 1026932878649892996) (lf 1116987273641803820) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678058756990325784612) (lf 137998776008726) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3359035) (lf 7305658332095684329492) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1630343) (lf 3285391) (lf 8560172038198548529174) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 112161729380396) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713566560397) (lf 1035930175990972474) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 1130525563669954602) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812127763) (lf 15033171979) (lf 7305793446681575456800) (lf 1812127763)) (node (lf 12550824099) (lf 15301640278) (lf 12550824099) (lf 12550824099)) (node (lf 12617996333166656897094) (lf 1008918473160163404) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 206716307144792) (lf 1130531064717836382) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1279039888305586188) (lf 125351036878859) (lf 8191237165519779430438) (lf 1279039888305586188)) (node (lf 141300197744801) (lf 837764095804915756) (lf 141300197744801) (lf 141300197744801)) (node (lf 1843297) (lf 9150612001129799385178) (lf 1843297) (lf 1843297)) (node (lf 3244303) (lf 891813890684928012) (lf 3244303) (lf 3244303))) (node (node (lf 1008911880453062800) (lf 125351037141003) (lf 936857586492899398) (lf 1008911880453062800)) (node (lf 48933166964805) (lf 109958276907060) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731273252903) (lf 1130507970409906202) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227973) (lf 891813891221798932) (lf 3227973) (lf 3227973)))) (node (node (node (lf 80999653353768227677749252) (lf 3424633) (lf 7969714100451206758426) (lf 80999653353768227677749252)) (node (lf 11068262641749675245580) (lf 15033172020) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436465223) (lf 1035933474257272896) (lf 5436465223) (lf 5436465223)) (node (lf 7449960495) (lf 138003608223792) (lf 7449960495) (lf 7449960495))) (node (node (lf 46732801187861) (lf 900805696441352220) (lf 7010528450110397169700) (lf 46732801187861)) (node (lf 16644571321) (lf 15435907174) (lf 16644571321) (lf 16644571321)) (node (lf 136904298930377) (lf 8412724216084984234060) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056379) (lf 7674512144379207122956) (lf 2056379) (lf 2056379))) (node (node (lf 8117288054694580748428) (lf 1008908580441292858) (lf 909820588183650346) (lf 8117288054694580748428)) (node (lf 13356277955) (lf 8265060173910305767468) (lf 13356277955) (lf 13356277955)) (node (lf 141302345490593) (lf 138003608412254) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244315) (lf 8191029990041315360788) (lf 3244315) (lf 3244315))) (node (node (lf 15235113123) (lf 136348502523990) (lf 8560172060188781084734) (lf 15235113123)) (node (lf 99135754527527676485877828) (lf 123151745466420) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 131407143297191) (lf 1130514567882424352) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490125) (lf 8560181044298291658772) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204359) (lf 3473755) (lf 7674584207470803320854) (lf 1204359)) (node (lf 1368103) (lf 1035953267681312868) (lf 8781650087062056714310) (lf 1368103)) (node (lf 58829979607107) (lf 864793388674187322) (lf 58829979607107) (lf 58829979607107)) (node (lf 7047258185) (lf 1130534359360454692) (lf 7047258185) (lf 7047258185))) (node (node (lf 1187979) (lf 3539327) (lf 891813891624452122) (lf 1187979)) (node (lf 3288719399) (lf 126456722931776) (lf 3288719399) (lf 3288719399)) (node (lf 123159329734856) (lf 8043699260418551283784) (lf 123159329734856) (lf 123159329734856)) (node (lf 811059) (lf 1130531062570352702) (lf 811059) (lf 811059))) (node (node (lf 32437673631771) (lf 94567060389932) (lf 7969930278730879074340) (lf 32437673631771)) (node (lf 12953559213) (lf 1008892084881113116) (lf 12953559213) (lf 12953559213)) (node (lf 120410684874907) (lf 1026943867054456916) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018081) (lf 6051252709085342334988) (lf 17249018081) (lf 17249018081))) (node (node (lf 10671579287) (lf 1116998269764829248) (lf 972885277557686320) (lf 10671579287)) (node (lf 112713432342723) (lf 8486484153190006341676) (lf 112713432342723) (lf 112713432342723)) (node (lf 7181459491) (lf 1130494775867523092) (lf 7181459491) (lf 7181459491)) (node (lf 3391789) (lf 738671705970737172) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483134469) (lf 3506533) (lf 855785094336987158) (lf 2483134469)) (node (lf 401445) (lf 10469670940) (lf 401445) (lf 401445)) (node (lf 59928820162573) (lf 102261695610938) (lf 59928820162573) (lf 59928820162573)) (node (lf 13355938164705535475786) (lf 1130525563401519142) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 401425) (lf 13422878792) (lf 7674593220167616217120) (lf 401425)) (node (lf 401455) (lf 126457528238156) (lf 401455) (lf 401455)) (node (lf 119860928987282) (lf 1117002666804428872) (lf 119860928987282) (lf 119860928987282)) (node (lf 9224480056518695862450) (lf 1130531063107223622) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8043492070650799079562) (lf 112155286732811) (lf 936849888703545382) (lf 8043492070650799079562)) (node (lf 105565935485086) (lf 94563637559340) (lf 105565935485086) (lf 105565935485086)) (node (lf 53332690001951) (lf 123152416637014) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178761) (lf 8560036924712169029644) (lf 3178761) (lf 3178761))) (node (node (lf 106113677910173) (lf 981896874993221643) (lf 891817192172601406) (lf 106113677910173)) (node (lf 12027664488512367419458) (lf 105558753935412) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 128108474425509) (lf 1103490770423824406) (lf 128108474425509) (lf 128108474425509)) (node (lf 3506491) (lf 8191102047635353419796) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1138699) (lf 3457393) (lf 8191291199919214952470) (lf 1138699)) (node (lf 6862972516324592599178) (lf 123156845821996) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323589) (lf 900825484362317888) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676909) (lf 16443179056) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013707411) (lf 15436144742) (lf 8191327234213792120864) (lf 12013707411)) (node (lf 1387172460461703188) (lf 123159932829786) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 48934106603593) (lf 1117004865827668044) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905775456441) (lf 1130534363923857512) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 86322065875085) (lf 7113965579) (lf 8560181054193896308774) (lf 86322065875085)) (node (lf 1153027620231151800) (lf 8043645201829859950636) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 53332287299617) (lf 1026943867457142880) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178773) (lf 7453340366678639755276) (lf 3178773) (lf 3178773))) (node (node (lf 2886000675) (lf 136347495596043) (lf 1071965575314260038) (lf 2886000675)) (node (lf 5436416071) (lf 1008918473160097844) (lf 5436416071) (lf 5436416071)) (node (lf 13208337187768711561254) (lf 1130517866014703642) (lf 13208337187768711561254) (lf 13208337187768711561254)) (node (lf 3227975) (lf 1071957876316946452) (lf 3227975) (lf 3227975)))) (node (node (node (lf 95118293082253) (lf 3539321) (lf 6272640667264605274138) (lf 95118293082253)) (node (lf 11068532859376786243596) (lf 16643981364) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6375989323) (lf 1035933474257289280) (lf 6375989323) (lf 6375989323)) (node (lf 16040902830) (lf 134706147213360) (lf 16040902830) (lf 16040902830))) (node (node (lf 10182981059645083369476) (lf 981870486713761803) (lf 891802890870849572) (lf 10182981059645083369476)) (node (lf 1414164371814629418) (lf 8264916049926136627228) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16644776136) (lf 1026932872340865100) (lf 16644776136) (lf 16644776136)) (node (lf 2056413) (lf 8781316788803793485836) (lf 2056413) (lf 2056413))) (node (node (lf 8117414157133615890572) (lf 1116994970222805003) (lf 1071957877793341482) (lf 8117414157133615890572)) (node (lf 13624729795) (lf 9150503889449974857772) (lf 13624729795) (lf 13624729795)) (node (lf 141302345441489) (lf 1130493675819008012) (lf 141302345441489) (lf 141302345441489)) (node (lf 3391773) (lf 6272586620770541846548) (lf 3391773) (lf 3391773))) (node (node (lf 6778298403) (lf 1008926172627337306) (lf 8781587032269226901566) (lf 6778298403)) (node (lf 119311039013063) (lf 136347495612468) (lf 119311039013063) (lf 119311039013063)) (node (lf 8781695141208057757862) (lf 1130534359092019232) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260753) (lf 8560226080294565445652) (lf 3260753) (lf 3260753)))))))
set_option maxRecDepth 524288 in
private def p37782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7529bfd31d1b9d4df637a806f254210bc6c784511d694dee36382dd25ba1b529bcc4cf1a6d4dde1358d7ea6eb38e42ec8eb08e97220c3a552618d461be49308864a6e71b049b8c73d0e394dbe9238836a62b1a8c98a8836a6db032c024808ca6d7220c3cc536983920d9a9b3c18302964d9604e807926c71d4c440874898af1bdc3348c56a6c312042428eb08e6b1f8c04e87350eb94d7e398935d8eae02729adc8710fbd4c4603486f526214d661b7935789aa0f1a9aac6f50aa94d4e2ec83c0a6a34b84159802b04cd4d3e9a18deea6471bd42408485264339ac9508e68a60701ac98147efa5423aea396d2f70fde1cb499153138dee066c1a04afd80de02c2396d33f26260adc02a87010dfe1bdc37a9321068208a405381810352068401781d903ce05ec219872d1bde374c6c48e091c9639dc735814b0a1609c457e472da69e4d44396826b04da35fa9a8c23f1c254d3e38086ff02f61bd46c28e051ba237ac7298e5704e6052c2858afc8fdf0adc02a92f10fdd4c8e38086fb0dee4c7c0cd9322a69b21c43b6534b8eda21c43ab533180c601946e8476991021da2980c09d26021cfa3f7c7ef1bfb0adc6e6c05504511fbe38086fd056e01a49a5829125ee1bd400c802b005e4c7498f80a3030206a40cd8091011a10cc21a81470fde06949a647ef80564c7403282a9269e373411f8dd31cee39ac06b84870a1618f421287ef024d1de642b87788e5b0aa403286f5090218f45d082530f321cb43aa809d0186372c2858dfc9b9b38246e68de71c32384c06b80c326614c7e15b931ea69f1c0437e82b726960a4437b834100564c7401786f5035206942198db71b6236b46e18dc504d618f42858ba0a69b36d46f58e4b1ba2395c72980c30546018c06b9331890e142c998534b8dee07bc13353498ba20f1a9a3c2b306814d1615b8340a687056c993534191061dd299fc7010dfa1bdc14a829900da0acc99ec1e904cd4cee21a86f52542115c2288ec31d5e3b441b583d5266e4c1299cc8810fb54cde23b818f013a1d4c3ab87290e621fe43ef84950a720efa99ac7752667220c3aa5331824e1dd4396932f8eaa02723f7c77910ae1fba996c78903714cae06181b7013a4ca69808788a64f1bdc37a814180d6050297fd2ff029601a46cb53258e021bec37b932386ce0ce2990c6f703360d4c19e531f8dee0d0298ec1a125c14c6e3b488810e7d4c663c5931791061d8298ac89510c94c4e37b821d80da0872988c451085d4c3e0378432a61b225c426c88910994c0e37b86f5260508761598262842b085400c821ca6171bdc984c35306714c1e0359302a60b155476d52f7a5f24bda981c0e302894c064408752a5ff051c0a4814b1b56365c97ec04701194bee37a848308fe3b0c9508ec8a5f31bdc05580ad06814bde97b82b725df4bbc72452f79d0208e411f8e4925eb4bc470f52f3814a0d02978c1e704514bbe11c8e8090bf1a4c39dc73b10bd4bb629b858aa5d71c6c974d2490da50f2e02b83caa5cf006c0178212a5cb1c6c39ec8930e7a221644286f8a5c7122423452e18dee1bd419dc06b02890ce619d80af06711cde27784930c424aba11bc3010f6e1ee439e87370f4a21cc3d982dd0daa08dc17452c9a5921eda96fc1f103e61afa95bc3210a6a4ada96ec8750f4f22243d3473990ee1ce43e48346a5b71b1425584c6a59b1be42b292cd110d4b660f68030905f158c36284ab105e201c26352d783d2012410b52d58e7a1f141a452d38f8a1ec644a87b0a5a30b2493652cf8ac22014966c88910591ea63d483490e721f22965c893259322543d252c785be4a3e37c928f0f5121a643486a2900f21e440352c5819a0d9a961c8031033225440c52c18392163a95fc6a3103a21e443452bd8dee0c4c18a82d704c14aee43c87a8a57314d404081c702f54ade0e2808102f549a635a86a924d14ad61908714a5670ac413052b18e321a44449889510b14abe369856110ee21e441752ad865a0ba2955c6c509be12ac26252a9802e00b41d752a783d607a494e52a586264a7403681e905660982951c37f08554a86037837f08651bce38f86f2a53f04040158218862f1bdc18d8316a53b1bdc18b529b863e1c5294cc7e1252f215c3b745e18bc217ac35f411b834e046a94ac65125271b0c2dd92918df220ec947c879111507b60f581ed0d7d4a3602b83c8a517015c37586cd07a14a2637485029eef40047bb84d11fe94a1e0ce854ea50b1b343785283805a0422412c88110494a0606d810283af14c423941d183ae028c0e8527f89ee1bca93ec6c90de549ee2ba84a6885701bc21545838b0615f438a52798ae615b438a5277894e49d60518550a4df01bc1bc926ea4e7015c1fc83cb86ee0f2a938c19d0aea1542937c44b085549b637c8347110e22243e3526b8a6a0c8c38a52698642499e29a8714a4cb1074326850f24c71be440c9261912a221292fc2b504c549760f7825ea4b7193420e8642a4b31b0436a85b510ea20e64448838a4af196c13c92558df21e84430888ca4a714c438a5251883a1452927c0e101d605e2926c49d0161492e36a871b249321cc923c8951125491615c82288daf1b0436b52438caa0b1c34b524183de0ac4118523f8a7248f6259850ea477194c2205239858e195413c46d38d821b4a91bc48f092633ea91ac3bd07ed) (ReplayFast.packedGroup 6 0x4f3c72b811d046e02bc05580a70dea090c1148ed7005e4fe42198edb0c7a3b1a3edd3ef015e029c37b87db1b8e388413381e91c0608fc7124dc7a7de369c0d08e2d27a6047411b8181015e0194153809d0eae21c43ef8dc71c7218f4708c67d1c91367e01a80371b064e646cf4de780760fb402e4dc7a7de369c6e380a70dea4a842198e3506d20de426a83bf07b638c26d3c6f527111f6e05787db090e19f497d47dba79e371c0d08e110fb61f7c3f0888110e2215c3a487570ede379c72c8e4d1b4e0aa4750824327f23a7a72ccde71c221f7c4388757279e065c0c093491bd602f412193591cb2019c9fc809d27830abc72d53499c221f7c4388757023a08dc0cb8181015e0194153809d017a4d6431e93c09bcf38443ef88710eae065c0d0818125ea38147068de700ca0a9c05e809c9c0b4f3c97a8e049c2338449ac4231815e02ac05386f51d2a4a842198e93005e0da426a934904614d669e781970342060405780ab014e1bd437b8229005600bc0a18433028e37dc74a8e53017a0194153809d0ea622043c4832d036d38469e78dc7023a08dc05780ab1c2218f497a8e05048608bc72c85d10bde4d6472852f5815e02ac9784e119c22371a75fc0af01564bd2708c0af015608a411781e70ba24d647088ec31c3e17bc1218ede9c2317dc9fc8e1104863afa6e3d3ef023a08dc0cb81a303424c0c0c08db31b5e36e46e293cf017a4fac6da8065054e02743ab88710fbe4ff46e1863d1b924fe46e382451b6d4ff605780ab014e1bd495084331b8200bc1b48379046236f42e893fb87b60f029fcc0af0bd21a029fbc48725f54fd66fb92a11be94fce17393f184723982994c09d265206f29f7c1a127db4c0c99ec23926794fae37a847f0906370c9508dc09b4f06840cb8df1017a068c74e81810dea4fac6d380d30222135474992a11d2a019c23f809ca7d706840cb8df1017a068c74e8181014e1bd437b939901ba362c0a18061028e027423f847909064d4474a533d9cc20b9c6db5333a69a1dda413c011013a4ccc395479b904e1e6a704c6f71c12392c036933ca7d3036c08d53e5a7ca37929f3c4331c25046e029811aa7cb0bec72d53e3886639aa9f0c05301b64f723ebc8710fad4f7e0f48294822f014c08b53dd833204523f1c7c30fc54f6e06d8106a6c74d8c04e53d980920a0c9ebc1e904254cd617d809d266a04929eac037017a052402e876101f54f4e05e80b51bd24e6c6c153d19c960bec73053cf80da4ec29e6c0b500ee01749e5c7310e994f2625985390a214f1e33e8e80a78b019412846d58d821b529e1c32b068d4ec637b93b0a78319f46ff53bf912e1ee644487b8a77b4d343c653bb80ae0ddc1e453b9809a041a9d8c1ef0562099a9d7ca7d270b2b3c07b8a4aa687155c2a6533f9b8a1c5c6e4531d8daa206e37c88751112221a3c9c7ab10c21e4a11bc81b066208da741c05301b6045a6eac67d1b91206e37b8a90846f1bdc54893af0dee0b4c11b81fb10360ce46ba93851791206e11b881b1d064c946ea819b263a4d0c0158017267e084a40dc2370d6a1ab437b881b27620d0415b82bb0f7608949d9931d0056005c10c82f515ee4ed631385fca76708e46e953b1903606840d493b11bc1206e11b8dd71cc201ac38086f50df61bf437b8363032e05149a1802b002e084c14a826704720ac471647bb837638923dbc8970d4f222440d423785a608dc9da86c706021edc3dd87c1112a21e43e887a50f6a227c16e82e90412089435393b30e391a9e38e86a70d6a1bf49dd93b90dea35642a28d46a7771bd46aa85451a854ee631385c8a76b4ed438e93b9112d4ed637a8c070a8a2ff211bc6c1046e4ed436a8875277322243dc9396a76f100425153b58d4e1ad437e86070c3a172460942378d820b4c11b53af85a64eba9d9c6f51aba15146a553b18dea2b942a28adaa75f0c043db88950f8a0b241a352d5a5aa1eda43bc87910ed1d6e3ad809ca75b2044419889c900b222440253ab8d8e0b4416f53a988663a529d3c2671c994e9637b833118514e8e29e871ca7430b4416e539f9d2a1204750539d80d61bdc1328263005602bc970539b832e4d0a981c19f26054e6603586f50dee03740af8142a72f0b4c198830091272254449871c8ec31d844418740a72b374431e8ddca71b1cb49c682391c554e26241847f27114e4e0d08340a72308fc70152fd8146029c97e53778d8e4dda9c6d38d271f0aec33e411380a60694089537785a24e123cbc8810f2d4c2e98593771b094e3611c81baa6ff1bd472992a11ca14d4637a842f26fa10d401a8078a61709cc1368e04a613069439447438f1a1cc643887428e53014c08c41bba5ee0a8c39686f7017e4c243988053034a4c2c19c8341068602a41598e2102264c0c6e78de903064e2c38086ff0dea00b406d84331b3e05e471c81490c7a2c9c04e850b0ea638fc39485510f12155c0dd47318e5a4c2405f92f70dea36cc3988185032637a471f927127194c2637b805f00c601946e78e2103424d42398c72d1b664bdc9c582a30dee02743a987570e521cc43c4876d26fe4c246f4538d8d1638f29bfd37f0dee1bd40888339068606f42ab854d0a7a38fa9c5c6f5090212149c4ce39254238d29bfc0d101ae4dfa9c3c6f509aa155471f538585ba4b241805383912a1eda9c0c0cd0b02)) (q (ReplayFast.packedGroup 6 0x372e1378dca9bf31bd47498e9d2542142c74a4df7a6fe142c72b4df38c7a3a526e5ce4d05523a821b9d33106e604ac06b933e86e74f9417d83729b7b0dcc72d4daf886a10ba6c7c03900b935d602c93cf0fb635ce11b93951bc9109e31e842684df0a9c9e041818e621ff2086c0590fb60604057810d1ba609bc73081a503521cb46db8e770d024fe46e380d70ba239ec73483e309061354614c11125320f12137c10d015e09bc99193c6960b052c582426f80b24f3c0868e4b054e1f6c6e982fb1ae64cc40c080af0dea1bdc04e875511061dd43cc87eb04de39a49508e6b06ea371c740863d1896095c12a84230a1a07960f281e30cb649821bac2a705f60034007812b083e095a137c7db00b24f3c998810d1c960a9c0c0809d0eae21c43ef80a70dea09bc73d83e306ea0f041b4836f27c50dd605785d10ba63a7a137c7db021a374c02c93cf1c960bec0c087010dfa4fe4740826f1bde1c5c73b81a71b6e4cf40a381490296368c6c492f505224bf2137c19d04631c5c73b410d815e19f46d787db00b24f3c99881810e5a3664086823100b24f3c3968d991b5e1f6c99881810e021bec37b8d7504de02746c787571b9637ac1b1887105f630a43ef863d06e909be240826e9b1f067402c8d750e2e4bd411f8e189aeb016411f8ebe84631f6c02c8daf0e5a4f3c6cc832d04610dd613780a70dea1c5c3398375033a37dc95084331bea0da41bc83c107b637ca1bac0a70dea3b1c95084331d760da41bc8d8e84df1bd49e9848704dd0dce38b8e5684df12140ce87ee84634f3c9988181021b4e646f88dd71aea3a847268e9d033204346dc809d01ae1d5444187750f321fac118863d0a16109c1b9800f02560dd412982fd04de4982118c181021a02743ab88710fbe08c26d7c2c900b202bc33e872d0df61c040d68363058a4f3c3ed86fd0dee36bc6fc8de51cb636f414881e700b202bc05582289bf3016405780ab014e1bd411f82291c0a4e9401781e70c7a4f9a6d7c059047e36ba6f4d3611d8611f47644dd58ea602726e0d3111d2936f61a282fb169d36be97a8e0c9b3339641508e4c80b302bc33e80589ae339ec2f38e68821b1bd423f84831d2a4a847494059821a069402c81bb83760ab41578e2c837739241558ea080b335c40868199034a4fbc05780a70dee01647248dff1d423b6c0dd8e5b04ce07a411a8e1e83771f6c6f2806303024bec04e875511061e643ba80a3014e1bd417d81df04a209a497f812502520034001850b1d924a8421784331d8610d41bc93671d5e365c1ed9311266e3b4202ccd71021a06949f787db0dea016471f8e9d1bc206ec72b82fb1b32120424287ef8fde3b1a6ccc1bb1cae077c3ed8de100c6060405386f5013a1d543ab888310e21e643ef82570c7a3b1c95084331d760da41bc85d91b1f4fec75541bb815e029c37b826703d208d470c4059821a069402c81bb015e08e411a8e0880b31f6c02c8d8da766373a6bfc2351afd01662438d710302018c04e875710e21f7c3aa88830fd61e643a988810e9204340cc81a5014e1bd46cc92a1085e10cc21a83691b5e0de424493111b7a363402c8d8f02964d426c6c0631c62360c01d814b00f1016603185d9078201641ed93671b1936f66f48df51be636c62ec93fa9b5f029c37a810d034a0664243818100c602743aa88830f321fac6cc843306d24a843ab88710fbe36bc6f48df91bea0f7c9a94daf821a029c37a81a5090e0604031809d0eaa220c3cc87eb1b3210bc21a92a10ea622043fc87171d323a4c2ae83df0929366603184870dea1bdc38b8e2d26b235d474a850b0c7a312c1298425084e0bf46cc4d798c7a312a6b8c10d03321dbe05e80bf1bdd043608680af014e1bdc6d9876f1b6a099c0f482351b611dbe08680af1baa04346d982a527de37149f5876f0fb636b40318d71030202bc37a86f71af2370c285863d18961c5c17e8db9262636bc05e809d0eaa220c3cc87eb04a610942138d998cb60dcc1ba92609af31dbc3ed8dad00c6060405386f5254210cc6e0802d00360da41bc85d91b7a00ec1ed83c10fba1f7c44188710e561d5c008809d01aa02f405a8d991b5e35e40b38102a7df04340d38db3047236da3b7c0af014e1bdc0ec81df04ce36d2086c76f05ce04329e9c6f5090212149fa410d8ede04349f853a78c7a3932086c0af021a1dbc98982391bdd4e660ce81a91be1219e44488670d454d262c08e1187fe129a3b7c0af0ede3842992c6f50dee0cc4611476f821a37a40ce8e3f015e4c4c0ddc7171c5904369a4810d0ede06b40578e25264a19f40dd538986ee0eba3b7c1a9017a1f6c0c080a70dea1dbc3c6878f10e2215c397876d0eb24e2411c82230442374c73b806301ae0274008847f06d24f8a9c4c0bd030200040018035022208e41118e77013a135423c847f26fa39aa3b7d3890ede215c3ac80bd0fb6060411c82231ba6018c04e9323271e3a029c4c181017a06f40d487db0472374c73b80d70a7a04429a4c1ad021a4fcc71687010df60d8c9d293430cd239229a1c0af0cf94cf606b806326860492086c10d0dee0d0c19c933d26914d6605780a70dee07640ef93a6a6871bd43ba88830f164d0c0dc534986861bdc19c832d1c593b5e2e886809d3f1a047404e59854e0a747304dc78bee1a023edc7db03464fbc71f92f51c32) (q (ReplayFast.packedGroup 6 0x3b54709810d1d29281e37a806d274e281a217c6f500b215440f2811d0e021bfc6f48eb500de10bc988926f24e215bc24b817b1d4a37d475c83eb161d38163ee8df991061faa6fbc06f085d37ce37a847908ea1fba6f8c5d90cd235626decdbd077d04360c681e500c600341b7812b05f604326f7d38f0eb937ae04e934b0221377e37a8e9924e237c26e3c6f5261d370697c80b09b131a2c7344c1d847238f25a8c6f51bde49c47374b0580de1bd4219837900b2154421782fb04920c9438086fb0dfa1bdc6f9931124e215bc24b829506c62c146c48b51058e30726c4c3e107b63aa2582c7010dfe04740bd86f71cca36246f783db160936e61f384949b630ae46e34daf8e8606f26b8c239047a35c26bac2b90cf92c2603786f508660de402c8551085e105c192811d0e021bfc37d937f1c9e11dc1ed8e55262249c424b8d8502f637ac1b1814b1c960d1458441e584ae07923ddc47d02190aae15082ab1c49095e37a80590aa907966ef825703ca35d46c98e9d0f7636ba6c9cdb100c606346c94db1816a030470c4d939db60aa437a92a11d761214037809d0ea622043a48e770d163b349888c571b2535d612b81e51cae01bc9d892fc83cb095c0f280bf1ced07966ef82571d8e079474e8d751b5f1cb471f4d7584ae1eea0f2cddf04ae3b6c2408063031a0abc04e875511061dd43cc87eb1aea4f3c0f28e569aeb095c97e47bb847239da218c63924c1095e6ef8d7504ae1eec2188daf016a03043968dc09b5f095c6ef8d750f7610c43ae82a900de4fdc0c780630dea02743a988810e921cb4730868b18ae3702218c18f00c6381438b93f7054e02743ab88710fbe1d4c44087f90e921bd49508ec31d0210c403786f51c1a315e1368daf266d1eee6ba93131bbe35d462b8df70eba01bc37a843306f20da414d92a127ee063c031809d0eae21c43ef8db11b723afc2ec87ba9b63377c3ae8df91c5a36c47484df780de1bd4219837906d20a6c95093f7031e018c6fb809d1c0b02d406087171c1937de38b875710e21f7c9fb8ec31d5e0f6c2a283be98af35d498982571bbe4bbc3ae82a90dea35d495093f7031e018c04e87530eae220443887f918ae36e23ddc7bb1c55315e3ef806f0dea10c462b926f08660da43358e3098af016437b83411d3110c61ef806f0dea151429d83bf092a0da421a843084af016437b825718ae4f3c9a28e4c98af095c74d8c5705664fc47164c579d36377c12b875d1aea4cf462b8d7f85460ab47124c578dea01bc37b8267005e10c421a81e904c609a435692a10d6a18149fb818f00c602743a988810e924cdc6bf808b0cd219ac62b812316611d7697b8ea084af35d40378ddf27ee063c03187010dea1bf43ae829b085e10cc21a802f00360da41bc92ef279e37dc7278e4b04ae00ec1ed80bf1c0a02740388753052a22043a487d300f60e6498585a9042d4c4e05f80c11d564c4473752ef9bbe1c5c977475d9aea377c99e9313279e1d72117c055045d4cf603780590dee02cc05a80c11c0a099c99dc02101614c4e6ef8325037635d49fb818f00c602743a988810e921c5c9895337806a01ea6bfcd7f1b054c4e037806300b21bd437b8e5b04c6099c134802f03d210c470f8435267600e403d8d96a5ff02fc7354d759bbe142c6ba93131d2a0adc6be4d758a16377c02c86f725fe35d2989c50b25ff1c5c7644ddf9bbe19f415c92fd9cee4bee11c8e3e9dab11d41b78e1387be0f026efcddf0cfa0ae414d80a90a16063c03186f51c264a842179311089610cc1b48eab0cf217446dc8ebf89064d7c7184eab817e02d46c44e318fbe0f041ed8e310472399274dce4b1c7308e47104e13857235f26efc67d05720a6c054850b0dea35f4950842f086610d41b48ddf1be738f411c8e6e9bbf095c6dcce35047239a26bece6b1aef08e471c4d7586823a52620c6f700da099c01087010dfa1bdc036826304ce02c40f48c40988f0aec1a04c4181960a623edc6f700da0ad4133802f0dea10ca3b7c2b50cf9095e03180c107be4cda086c6f71ca601b49d882b504ce38e40f482351c25016605787db021a02d406080591afa377c988867d1ae9016608680c1016a02bc37a86f70ede066c0ce825726fa3aac33e805918823a747638edb05f635e2620c0591d56043405a80c104ae4df43b7819b0dea1bdc6bb8c4b18821c5c6f94c419d561bdc37a8d77015e0434060867d0ede06646e48ed11882133c29e8ed50b02311a6bbc059015e043406082570cfa3aac05a937d0ede066c0cc86f505f636e47508e950c7a35dc9bc8e9a9aef1dbc0cd810d0182095c02c82fb1d323afc7494059815e016433e876f033a066c9e78d769d7f028c9a44e9f8b02129a12bc76f033a066c0cc810d018202d402c93cf0dea1bdc9a18eab1aee3afc17d8c4b18824a6431e8e9f04ad4a6676d84d51b913afe37a8e9d1b723a8474c8d8b09aa4c446f98d369d574d0c3b7819d0336043406080b5017e370474f82570a1639da74fce0d0e2e38666c993111d9938366cb93111da1095e12b8ec89b833a7474c8d8b0a163702702ce571b0a395428593111ca51dbe3b7810c9beb3b0c6fa8de908f6052c9be4dbd800a01721e4c3c907a601726bbcdbd1c991d7638b8e5a86eb1d7404e42578e2e3b1a0f2c2fb0c7a142c286837504aa095c2118d7703c9) (ReplayFast.packedGroup 6 0x10ba3b6c345036d10be38086f50dee01ac02c814501a24c0c1dc8de9001e08dc3cc8067013a1d5c438876d085e1eec31e929902211eee1188e56885f10bc6e447999ca6370c763806509aa37aa3bace6b1c9618f474047558eaa1bd402c855503be06ec39a806b26060aac37a86f700b2051406883b91bd21dd404e875710e21db43cc93ed0e691dd635683b90d6a18140338ec91b863b1c9ba84d513d9077e6ba81df0eea01ac02c86f50dee051400f802d0f76389471a83d10bce091472147bb83be1dd403580590dea1bdc0a2801f005a08e47348d7107a11dd60078df11b9d077e6ba87750eaa0aac33e82b503be35f23aac00f00b21bd4086c55502190aae02c80bd017e4d3c75541df86de11f403382ab0dea1bdc0358059028a0344981809d0eaa1d5c44188710e561db474d81df0f3336cc9c3811083bf1bd437b806b00b2051406e80d103be004401b82391b451dd66ba8735801e3632396ce591b32392a212d303001e08dc31e8424884f4c0c2134701801e35ca37ec1911b92370c217c63d1b69109e6e482e71c91109671082e71b6908c626a811083cb01741df8119a6721cfa086c191032a37149818de08127019c39a8ed4801f016437a81e5001e02cc05f80c101263aac737806926224bfc08c92f70e5a1bf47128e69173e392c31e805b047a0434661411985763702049c00f018202fc05e809316a23a82086c4011cf5024e00780bf00b203040498e6105f6079437a86f71511003e007810d02324bdc396812904724e2a08cd38f021b003c0f287010dea1bec37b8119084a4fdc0948231021a0bec62586751db649c41b18dff068a308a086c00f084a4fdc08686f5273e1d7474e92a1090a10ba212cd7500b24d5421392fb0849109e00784250472369a212cd751cc204640078059084a311c23f8e38884b003c086847d090639ac5828e768233003c02c811927ee04a4128848509024d5437a87ee84a3396c03693b11d2108c600793f7021a1bd47688ecd090a120421792a11d8904a69918e808233003c3b78e4d02324dfc23f82571cad046624187bb1612395a049ce6f1c960ad4620400f8462003c9c6938f001f08c408681e500c6016437a8b0f12e24f3c6cc809d0eaa220c3ba87990fd635fc08c8c5702523a643ae8e9325423a54503863d084e1094006800f086a049c129814704d209b46c580cb012504a66cc8b0f00c61bd437b82fb12ea04ac0948d89001603540a3825104d209b41358c490e2e35e262bc1191afe04345878063046225c49e78d99013a1d5444187eb0ea622043a481e50dea364c74c875d1c623a54037931118ae362a6c9c1191afe04345878063046225c49e78d99013a1d5444187eb0f321dd40f280590dea1bdc17d8975025604a400580d5028e0944134826d04d6362462487171b2531266d58d971c3e01346244d898dee1bd462586691da10dce02a84010bde0f3a08cc971279e043472a8e4d1afe2c3c03182311b3202743aa88830eea01540f2811d00b21c0437a86fb065a4c941b1927102320dca6bfcd7512e308c44b88e4e9893032c046497192e2312472482570e2e38fa624c239046125c60868971161f06340c18ddf161d25c662489711cb208c40f280630dea1bdc04e875511061dd43cc82391c5a0bec4ba812b0252002c0a3825104d209b41358d8326da380a624cdf50461307621a84a292e308c40868c1c846304340f280590dea39bc11889711d021bf46238b9f1c9618f45724b9f8566310237ec72d1c4a3a0438086f50d6a1ab437e86f7077217643028d59189208d46bf82490c7a092c7358b9f26220a526bfce4b056638224b8c231064a19946f74231846239840c6876f12e2392a086c10d08ee095c6f94c478dea4c82086cc471b624bdc345810d188e36c439692f71b1235fc03180591c4a372c04e818f1c734d5473b4dcb80b21bdc3aa88830fd6372c9a38e4a9b971bd49508e6b03ca018c31e8427084a0db411e848f1cca39ec1fe8cc29b6336c43458c471c7a4f3c6e580631b623aa40c6809d0eaa220c3cc8775023a38e271ecdb1188e3aba71cce5b27ca3a926d8cc470463398474082570461311e02c86f7188e35d402c86f51c7a04346d88df11c5936c6031810d1b620a8404e875511061e643ba8e3905f63a9271cc10d1b6237d633e82b51c7136c67348db11c4a37c66b88678821b079437a86b50d5a0ee40868df50e5a4bdc302868b1be238926fac0590dea38f40868eb5279e07946fa4eb5821a016437a85551d423abe3458e909d4339841188e80821b4e3c6ba80590dea38f4031810d1cb202743aa88830eea1e644b88ea505f6393e11c8e2c92e3018c72c809d0eaa220c3ba824903ca016437a86f727a225c409580d101ae04546db410d9c9e0434155829f1c5904367278063013a38e43ed82b50219393e7308e4b0fb60ad47274df59bea372c031809d0eaa220c3ba87991d423a9417d8ea98d161d72752c1e500c604ac00582c504a137d637a86f727a237d47404ea19c961a2c72d4d7f837635fc97b4e9184723922727c0630556043404e4e3d8aaa2c3a6bcc6f50aaa1bd437b8ebb1cae3b6c95082fb1af23b1a6c9c55503ca018c76d8e571b263b1c718c36f084d38666a88e0d8a7a34da6fac66918952c3e0c6818f1d39043676b875710e21f7c3aa88830eea)))) (q (q (ReplayFast.packedGroup 6 0x1fa2709c5c30c6938260268d7110d1380e01a83e7087a37fe02e8df5a79601e26f9c19b039937c6154935c9bdf06a419b4de98b024a226f0c33501611eee0d487ba9bbf0dac1df4dd9834a014c3dd4dd7837201e46eac74b0f15374e3b1874c9b9700ac0834c498e621d8c9a68c4900b9372616882fe9b8b10f403c4dc3805e08626e0c2dd0f4e1f1c1a34db98abe06e26bcc5c31af136de0888db5a52e00426d9c8210a1d0a2e146828b0e2936c61aa87149b5b179c33f4daba70622126d4d37701f5369e2ad84cf03724ef40884da38fd24cb26d0c2bb0cfd367e2b784a69b33130c07e4d97a54e084a6c9c1112666049a6c6c0590021362e1bb83d09b1307b410d4d838e661e926bfc36b07810a4e3e786f8851f0a4c388828e9afb19444194d7986ee0ff41d94d7782da02326bac3a50cba49a42e34d738b860eca6b8c02b0211315e06584610121312607e84df0221311e37c87cf06910df61be837b0d7d119e024828d08ce0242620c18f0fd1308e15d833e97730b7417487b10f492e7e39e871896a3222c587c8310ac12c263fb888a912b006c941410d80c20432049c47d012522460608db8911f03549ea488d80c24f32444c6c92515221e026929e91071bdc9524881830a044243cc4771c2521c6030933690d3013410948618d9249fa2dbc6c30b6d16e636185b8824b018c092407b80c201ea129c06504a5049e03181268257018c095407780c201da211c06708451086033842080f3018403c4857892248ea170c6c705c10b7e36382de85c71b1c17144cb8d8a132a264c6c50991131e36284c685bb1b1c16e44c58d8a131212ac06504a916ee36185ba8b671b0c2d945b58d8616d2428c87910d1211e43c8846901f21e440747b590f21ed23c8c8790f2120ee43c883a90672224443479f91121e7a3bfc8890efd1cbe438872e902b21c440a476390e21d8a3f4c8811ba91c9e44087268fa322043f447cf8fa21f3a3e0c7d10f811ebe3e887ae8f471f443d147958fa21e523c3c7d10f0d20c64198830904320cc410481190662042405c83310151fde41987f68f0b20cc3c2484b90c22142424c86110911fd643087f48fcf21843f3483d90c220f2399c8950e65210e44a884a9053225442147c38f8620a2400c7c310011f663e187d8902f215c40b478f90ae1e3a395c8830e551f5644187d48df3224437c488b911e1be2443c8870df121be44686f890db222c37c46a390de1a8a435c86d0d45219643586a28e67219435140118e660042397c72f00211cae39580108e4f1c9c0084b05809a04023ccc1830f31281e36393a092eb01b495946f38d921bca4b8c6c925091fc6066927a812301a404845c98d961722216c06f085908b602a822c84570154115426780da099a12fc06d04bd0986036826084c701b413147ef80da4972132c06d04c90c4e37b83128dd71b2437545238dea148a292c6f50a49149e37a85268a431bd4290408f80d2023a046c0690119045602981148b8f1b2c2e345cf8d96173a2e5c6cb0b95173636585cc8ddb1b2437646f18d921bc2377c6c90ddd0c5637b831486231bdc188413f80d604fa09ec06b0279050e03581428a531bd429443cd80ae0f321e7c057079d1fae1bf928c8fbf015492047bb857602c23d0c65d0e291e6603180d5029204923bac46109451dce3d5876590c21e823acd38517711d5e0cc872882ef014c9ee417582ee1c4c0ba47558cc20a423a9c04702011cd60ce8571039d0f4602b83d08e5b06742aa47018ae21bf60ce855286cb1c1c389835e86bb0d94384835c8d0314f45c7450d8f861fc2219c749085f22043b9442780c202e4139803f00ed08a602a802b0451109601683b48793082492c42ab80aa4bc2137c1e704af0ae46e64251805e0ed211bc1e70431077e0518554837701b492f4145856a1a02094c50d24c102763ac809c821b4d8c03d405990ae1d92007c10d001e016498f400f8376043402c86f7268a003c11b810d02520acc15d877525ee3a6c31e8d7682531bdc02c8341021b003c02c86f50dee04346eb806b028a00b49d4800f021a375c37a86f700d601640a2801f005608dc0948e2d279e393431e92450eb904a69f8810d801e016437a812904a201549e7872d1aea043437a92a100de003c02c86f704ae077c6ed42578dea01bc02c86f704ae077c00780590dea374c6d693311bca02fc242809d0eae21c43ef8dc706d20de46ec83db077e13542aa8de084af01646e3802d022909460dd812883bf051401684328377003c02c8dc7005a4b846c64129801e08dc0ef8129279e1c0498186fd03be04a49e787010dea1bdc0358059028a037401682ab04de095c0dd8eb11b52394c01b806504a202749fb85551d8d094602a875311021cfc1e441bb83be04a49e787010dea1bdc0358059028a037401682ab001e08dc3ba826f04ae019c0dd809d08fe120498241bb801e08dc9e780550ea6220439f81bb0c7a39446d08037079106ee3a988810e7e01546d58ec3006e017412283d31dbe17bc1e64129801e016437a810d04ae04a46bb8c468253077c0dd8735084a0924213812909020942213d39d04d2019c02c9327028e0aac981809d0ea622043a484270472367c03b8d8305064e42213cdb705ce3892212c425084d095e0ef800f046e1d549e7870126060aac37e826f04ae) (ReplayFast.packedGroup 6 0x1a400a806d004e1b243908dcd1f6a0c8483d83530392003c874893520f2084c4889019040e25644b0824b21ee1c5429a852f1282253c20e8f4704e645da87bc955013e01b432e8941094a12441629178a03301b480c5079864201b483c92d4a1d30c84a055079802a009ca00865f0431406683c901905f643a411c90faa03343dc80c82e721c5503630d85b4a81701a4012801500da01ac083817d0e1e14d414a82cf28160b7410288aaa8171b1c3d788c51156196c37c5409883a143aa03c4ad098d3ed67da88b1914a22c407b88ca9f6b22dc0128015020202a40138dcd014e0d041988fb504723f22a02c2df28071ebc406507b80d2009400a806b020e05d283cc06900da01ac785907904da41eaa00c06900da0a3a9ffc20526ed4ff600a802704254fee053802502294fe629b8510a7ef21bc39d8690a7eb193c12583050c824fce42587bc90bf217c4374f7f80d201b40358f0f20e2053c7bf53f1802a009c10c53ef9d7e19029f6c86f0e761a529f5c6170b694f9e329888aa78f1ebc9e3472b86de1caa9f2c4a708dd4f8e16892c6a7bb14ec28853cb806a01749e58870a7ab19a48f853d390a222629e8c73b10dd497692e886ca79b4c9426253c790fe1b52794c14d1e514f060258090a767193c33992e4a76307d40fb86be8eb7019414e875aa753079c11553a7a6620c8c04753a58aa64e8605184a49c430ddc710539f80ce11fc3f45399848a45129cac1a1061a04f222ac53108aa1c529c9c19d01614e467ec83e71fa94e363288d7a9127224c439538b895a14429c3c5950b714dfe21c84371de14df6163926ca6f33a8432053758d264db639d887aa6cf1edc288536385de1bba9b0c035087201e29afc50b08414d660c580d702494d56418888a9b3301146cc535380da0acc058476187d6130c02e876101f94d46074833a8e571cac3a0534f80a24d2e2e18218a693029433e41dd853a07741358252a68f067c0718114a68b1904991c32504920c42982c821113a4bee3348718a5df4aec3e452d585220a540b7800f05153b0e29a808b02fd3aee21b85609d6319ac74cc4932561378e1928e989af7164c2da4a2b895613742634a278bba28464148836933712ac4cd4a038a7a27b69d189d98ac62716418889c933713749d184c7100e2262085c7210e2904160858017020924be334871a920b4c8c429878500c224bc48280631d7524be4978a0300c6019c0328a272566214c4108eb092f31944442492fa5de28ac297892f0d921bd44ec8715133627144bc499ba5de28ac390899b0e3e2844031806506560c0c3e0889f274627b24e2c92f138a378c0318061026a35ec03380651d864c144374ecd90964aca4aec2b3067d24be031806506460c74497895d12f20b4418287bd0eca195476649c58a5e1bd49778a2b0d92018c03289d90e2a1c844e2899b02fa05fc09a81ad12f20cac96a830293b3191c0338065144e4acc42589d91d5f1b1443749c5a5de28ac03380650e3e2844757892f0116271432992fa9d5f4bbc5158721133601840328655058e09ec3d18eae9bc7018c033806502be289c32492b30cd2212c33c8de310dd4d0e06584a4a67f1e1c0aa4443871e110a99ec5b3266f20ec427530590964c12221c48f1d4a4a7c22143b78d8e21ba1d6c3ad00360eda99ac86f0e761a5a999c8550f4648e2998c0cb01214cb637586af0b914c9e16787af05b94c96405888aa647019c0329304a6431fd4223531f8c963a92989c805107216cc34e84c48a2f151428b530b8956201426252ef80ce01949778875109a4c1651392b38c924aca981c32b06053a6e3298e9aa5ff04d40be52fd8c9e22144218642a5f7289c74d929f25654be629b8718a5ef0b3c19682eaa5e321bc425864486f71ae42e485c700a20dec1d7479d90861e72977c6d713b213844f652b38cd2190a952c1c906c14a262979288a53f210c3f95299900a14f4945c82d0ac14a2609a8522a50b169401852838d0e1c6293fc53b0a2549ee405887d0dad49a603180671d2212b492fc81d24bb201c263524585660cf2920c4912477194c222519f8b4a168c0184edf80c20194162827a9da30c6c38a41c7838e07040584ecd80c201941908323133624bc764c2c704f53b1e07b81549d8b138474e4ec38c92289a75fc84b10dd3aee0aa895d01ee276275cc88505a24e0c1824eb590361b4a758ce9113b13abe37c86c513b13aae16883049d5307a41304e9b80ce018474d4ea580ce01947494ea190ee213a74ec81b0dad3a6e248844482a7018c03081b302a53a5674a881c9d3306b41b04e9590ee1b5a749c5950c893a4625685149d030acc18693929cf71fd43c14e7780d203240584e6f802e084a735c535256e0c84058806902f539a61bb83fb251921962ee884910c93996025808e83af37dc987837903ad398602682189cb7053c03b4e598d96086272bc0b90876010403d4e55817210ec020810c9ca314cc0bf4e4f80760f6c1e0811900b9393672591a507d6466a725c3db07c2467a724c0e302ed390e0cf80e30279163633084708b0f163438385869bab01dc6ea81b89c7f02ec020843d00f5050609e814101d6148271ec047020d38e638b86949c6b14142a742f789ee0bda718c38307021afa153c065054e4cd2716c581093d389695382189c430ff41e64e1f88f2)) (q (ReplayFast.packedGroup 6 0x159c2448057002600844a389b1082618b43158219296a287ca5b820900ae014c87f901b09a227aa4dac2cf1b8126c64a3856707e226d44c1893b135e26c42af82cf04120b743d387c711c126d64f483f1044a26d4366947893d3189ca3d849328d9251e2b3805700aa52ec4a382ef2275251e24480571356104c31689e912a213744a349e98026008410c805500a6484c81090e509a227a2909c05500a608fc90994c189a2405a727c36b1c9d52ee2b3848900ae004c01094bb082618b410c82ef290152fe02b8055297b43ac11f912ea977159c1f889a6935726ac4d784df13c926ae26e84e9135527a610489e8a973360c16e547b8c4e18b4a3d54b7844a0b244cc4a1f844a287aa5ac22512b552ce9c694b1a5aa0b72898d13121dd52be8b18239235d44c611f9130a0bf028482f54ad915a015400980210432236c10490eea957015c02a805300260084a53862d0432233445688db0412405c26890eaa95318aca4654a791aa22fc27188cca0bf18b42534567a2e2159a81cc2392071159e2b380550026008490f9169047a08d49169123043218b482f54a38faa0e5aa36c225141d487e46688d509ba231a909c2c91315417e02980570142129c912905f24260f8426889aa93d708944f551718156154a8b7c01f0026041a8aed21f22de45742e99170a43f51b490e85d5243d51b62eb85d92465159e05680ab0ace528c2e8946d081619fc2a9866b245551b62b380ab0aa61ba4a3654a5a3b617648f854a38ace1ba405580a111be18ac253855323c9526e02b91da8acf136c05588d52936528c39094330d6623342a98567064a52822b3c8d5015602848e1833111660c641898361023a06b40e78567026a20b446886a72791528e05680ab11720cfc196855323855286587871ca93f19ac38c549b91aa1b8426d949b293b2c3c38c549b80ae015433286030cd6237a587cb0f11395266196871d292f0d1ca4ac7cf113d524e00980210cba198410d4ec386463b0aa48c52f026a05e2a47d4790765523611288dea917015c02a83e3047a456285bc23d048a42daa44c31906c5521e2978714a90b3f4411e8fb0a907237c45f83bd1199520602a947fa25608fc873547d847208d487c547b844a26d2a3cc05700aa51de2d08600a8eb015c11a910aa8e7015ca38c239231551be0098021043145268a4928aa8db4794a35c0a1094d36f63a287e107be36f2a34c31b062543361b583d7077d430e86682392185519e052867ea8cb115ca31c3790855518615180b926b9517e96f8dcca8bb02340489267863a499aa2dc50b025551661a983590621515e1c386bea8ab14749515453809e0ed2a28c3870859513e20b8524838f071c9fd544d90de212c31f544b9096207aa24c8430f49511e53c8a4701ee2b2aa22c8a12887231c07b88aca8833e8c7d484d11edd50fe37b83190e294a6e391929aa87b0f44208543b872250be2ca85b2a7f714cc2c5533d83364d4a8a5c6490a76452c34e93138c7e453e9868718a29714ec9828e44a2931944274861907224c4a2dcc69d098216e2894c5a1285d423e3fb883ea04b21bc3fa8448a03319443348595267a18fa722c53b0a1d2c2658488569427199c2cb863e93730c8c330808b052926de1d083a90061109600b842491c30cb41a448dd8d8e4062465c8e1116e0b4c49a88ab136e284c36480a9004e373418f800f00d200a4012806d044a232c32f867b11ba0a5c16d94330b8618b42df83cd0d7e12a44dc86670b2e391443249b9937227d689c83db2275232e11289351156284c05480271b9a232c46ec0a90cf622dc4db8a13004e37349fd80a700520f441a088dd0dba0cc4812914f2292452c33384d113e92376036806b2252423c17d914c9197089439094330dde18c4204840b09ee50ec33088dd118a236446584910726454aa1dc31f287301a40368294942722ac18f806900da284c317865f052950de893913d0c7a451a514c667228d284e4db8935015201bc0368a1322fa478433d8a290c7a47ca509c9b7126a02a40138dcd1425509641d885c942708948a249ef8c2228b24dbc623286e181c45b89350152029c3128611145a26dc390886113de0d042a98a130a7a5092a1bc8b7126a02a405394370d9a0d043118331146219f433491c6a86f188c49a8607286622dc455831f00d201b4169861b144a197c518829712ce19240fd86c7286150d636694338e421bb2a18c86d25760b728bdd03122560b9c8c348e789de3a72455c8b7115624d4198917b0496239a8bdc0a9014e01b41a0917aa85f18a42e3542d8b2e49827a0c2731e8150ae10385baa853123c348542780de01ac2978524a84b0cc48e15423815250860138dcca83f12445a8541da6aa158aa0dc4970b1d5066923871aa82f03bc264541590d6504e40584c4a823041c0be540f901621aaa05c53508dd5006034806d052a0a3c32f93f0a67f185c92c52d5907a1eaa8bcc2cf05bd2566190806900d625628bbc0ef02f921fe167887f05b943ee7c5814b1dcd43de3608331249543a699f86f8a0f314ac0e75019a51e281a7c7c8750f4e281a43fc7af10fe3ed249ac93505e93dfe2ca85b49e4701b47bf8f23029605347c74f239efe01a40368eeb02923c8a40dc6c110363ed631186d492b314cc0e4817a929f1b044a0c4eb1d3924d69fd80a900de) (q (ReplayFast.packedGroup 6 0xf6c0a08a1f07a6028402988cd09aa128c8294141803e004c083814100aa27341f18fc104723f424e6c1691f4627327f0c2391dd93e8e37483d30c6a170c7d180551f3b08e411f8f9c9f4701547bacfb1046a3e7a0a0c057028245bc7f8805707e63fdc1e9805700aa3e8c7db4f578dd20f4c27f45db8cd6176a793c32d0e3505060b48a1f07a63eec8b7857900ae003ca6d94d90afe1c542c0802300263e541d7805700a63dd405e819300aa3edc2ab8537015610d422584611fde3bcc23f80351e4e3e147ab8141028e375a7abc05700a63dd402a8fb7060e0b9c7f04f27817a3c9a4e6c3d329b605a450f80a100ae014c0118013139a3f8ca6c83af086a112c23090591fae410c8ea8f57032611fc84f84a6a3471ebc171509f80ae02d402a913b001e16042bf90d30e2a51bc793909ea0b345bc50f80531ee23fd626a88cc9fc70f4c02a8fe329ae0f7c7f1c05728ea475a4e6c057139a45bc7eb49cd87a6008c00983af0a6a117400f83df02123f624d5c3e107d647220b4c16907a6008c00f8013135614c429983af139a04247fa49cd803e004c084805707c20fac7f149ab935605a41e980a1094211744e694a71feb015c7f983db1fd127360b483d313560284a6584a0935705a450f8057004253ec8d192dd28f63fac4d5921107ce3fd490349ab87a6015c02989ab07e2416426789cca5bb468c1e992dd135613344e652dda9e2015401083db07be53128d1c01f002614cc080416982d2247e02b94eb28f6247c1f889f78472468a48fc05728f608e48d24169943e0f4c02989f71f7653fc1ed83e307c24b7481c83d3143e27dc7dd94ff07b60f8c1f092dd29de287ca7f83d313ee3eec1ed83e307c24b740b482391f9905a626a83d30a6e02840b484a3123e392a96ec537014201540298fbd205a45548b5816909aa4b72a7fca1f13ee3eec29b83d30142015c02a805329fe456c7db902907d60fd4267816922a24b748af54ff80ae014ca7f8239206953fe50f89f71f7614dc1e980a100ae08e47e58e4d234a05a41fa84cf23524b7648f84a2a30709b48c152178daa4b7416f49f780aa27dc730d1410472463a4fbc05700aa0f8490b491f89120084a6d94d91cc2118414c891f13ee003c38a49f78c0e1b9439189f71316490c9b686d482d31c240b48588a9fb1c8c38a83590b1153ee02b94fb1fe60fc47f854fb87c20f7c7fd54f9899e2332a7bd4f707c20f7c8f154f7a3b20fc48eb4eb79d6e481c1fa92089d6f0fac1f692189d473adc1f58ea2a9eb0f6c1f183e1241d53c61f094f0a9e713544f254f187be0f8c9134e4b8472392aa77c239236953b696a85baa9a70f4ca694ea7a9b63a9aa75c3e107be53a602a94aea9b30284a6c54e784724542a72c2c7130d538e11c94bea9c308d487f489391261b520b4c01f002605a408054dfa78e45e2a6ec98b058e247aa6dc02300261b2c1d954d988be128aa6bd13f07c6479c6b994baa8eb0f4c02b805507be51d250fd16f143d53561048950a97708d48865475a2760fcc8ee8d7328e93fd673082351fe951ee02b805522b640161f891589feb44741f8911a9fd73fac1f883f324313fae90883f52429287e50f80571fd63fc41f98ff728f601547db83d31f4735cc11a8fa29fd7015c50f8ff51f7615bc7f988cd09be231a7ddc3d328d5287e1e980a107be0f8c1f08a1f20063ffc6cf9004943f0f4c50f946b07b60f7c7f38fbb20ea3e9a7ddc055046a3eea50fc3d307b60f841ef80551fd6287c7dd94bb1fcd287e2b78fe900aa35cc50f4feb80aa3efc7f58d73046a3eaaa69c0a109453c9e0a58f26a9a31f849ad929726ba001c08854cf8b2a192c2da54cd8b421722a65c01f002614d408454c98c6a18cc2d085cca98f164c2d954c5a2c6482c7308235223d39862e18e608c071e9c17145ff8c061abc2ff54c3815602840ea54bb9ae608d47d354b7a96e0fd41f091dca96f47641f191eaa96b475ca55c3db2395526e11c91889ae7008c0098d72a90351f4a40546f803e004c0b08108a0eb170ca374f2780c200d403c874904461fa2460c14f11813c5678a9075029a3c9a78ac14f02923c52a48c661011611caa39c36f0841374e43a89e98f4e0b724a3c209140d230603c8dd301f9159e2b3894711821ba44f4805700aa0f7c90bd473227527a64a389e9118222fc37480550c5622e4a469213859244aa460c567118245c490948c1928e27a426d85670912015c46a88bf081e2334463838909561314404883d118128a618e94909183015c244840f071222e402a88c1074a236c30d82c90ca244cc11a85ba93d3251c26d85670912015c51486e911aa22b416789e9117e103c46688c7071212ac262880d0f5e485c460c4911181485e45683a511b6082416e49e993d2159a514c72114521bb4366917111be526c02a9217228552a601d805d07321f543a0542b8cb250aa514c567015a0154a54862b11be5234471867b145152a64f488bea8f7015c1ef83e71fc548761ef83e72391485e2eb91eea427015c1ef83f32439370610c89eb8cbe1c524a3c5670912015c4f58947082622fa4a3c9eb117e251c316862b291a52b250fcfbd046a3ea24f5c9470ace45c402b83df242d27a624988d4936312ac2624947928e159c244805713621b34a538413291a52aa4d8c7210dd6529ca5494aa928f) (ReplayFast.packedGroup 6 0x3246bb501383ce08b2808c6510b653a8675086d6a01f1aec300500d87264e1a805c6490ca6194467f4f298caa2e2a78ccf191e5241da803c6190c1e18846b54ff587be3d427f7c66b0cd233427f5d4f11fd5333e3128623199d3d5e69683931a093c1e30486190c2e334a666cccf0c1a3332782d4250d253c060f482169bd31afc1be85a70061375e97487189b770db421b84209ae70d0419f83192539289e2f383cc92eb07bc4ba42818b86014410b863505020a14371879b0e2a117424f49f7a97a08e4a7049cd8a3a154248fc15d20f204fa0d2c1a5067d2466335871b11321ed442382e90d3e177245cc593271a19ac51341cd839e4a6c0e648a78cae16ca3bac2cf24c10506029814100aa229c48c83e1207240b20a0c14100a6229c48c83d300aa0f7ca35902b047240da183c53502fd08860a78de88283229c110891902820f4c45c83db060e1dd401b85790ade15fc2c0855700a6003c05087151fde536480990551e0e02f40c48c1d1bad1dd602994db1b750c1e2b78581015a02ac0298775123e060c0c3818920160c1c828491f80a602b40559015031e0654803830720211dd62c0805300aa1dd48068239201d1dd61ed83d300aa014c48f8775204e08e4819477580a601543ba8f0104723c1248fc0bd006e155c6eb843529a522e61e98919114e22e4029805507be0f8c830902b1ae608d480f48b980a60f6c1ef9052914f24641ed83df1eae229c02a915304724672453c8a707a6273448c88a707a640740a0891907b63d5c45380d307a601542ab857f0ade15e44fb80bd1fea455c11c891f11713fd67fa891893ef01544fb90baa053056c047501da05214027abc8a704423d5c80e5041895a1312814cff50acd4076453822112320f4c0118013203a1b84a479482a03b0f4c27f88a6a0131c647f1d2490dad3eee16481bc9ee74d542b44f4f8a3a04fa753c4a70f3715e43cd4ea3830a030c6f54e4b842617323cdc57f0e291d6e9e2879b0eb527de11c90c69173061406988b9269a1e340dc814f1e9d247e2ab8185017a003c05080130eea22e49a6878d037208d40a3808d1cc60a2c87e48b984624682459c4bf0d7d229e48c83df07c253a448c83db07c201547258919123e05047518ff513ee0f4c1f083db1d4e003c02a877529b249e47b988b9114e430411c90ca914f3eec45388b3063a5112453c11d0156007c17c813d064622b4453832b27fd3eee077817511423c660a781491e313dce19094449d47247c48c8575119a13544fb4e4b9c9645524fbc91907c201548b482392365247e1e980a1094e247a3bac0a10ee9088602d891907c60f7c02b8055044252d489f91e7046a41d4886422192320f6c02a8221293644e2110c22120ea5202110c3d312320f8c050822123c224a622584a2844324641f1814100aa4514029904900ae52dc01b83d300ce11f41b789cd21aa0614110822326b908c60c9823092330f4c050805713ee24644948ea3243a3dca751c92900ae24644fb83d301423a8c8ee83f31ee73a7c8eb4ea380ae246402a913b0026008411a934b221524a602980571232410c4fb83d329ee4764a35857529f2476a48cc057123224a475191a507ea46a402b8055225e08d483a90fe9d4724a448c805700aa3a8c80e83f51ec708e48af492987a624644fb89cd12523a8e83a90289bd309cc03b492980ae01544948f7322bd24a61f9948a923327dc02b83d312323adc4e68f509233015c0a089f712323d5c6df491980ae0f4c05680a1004227347268fbb1bd23f8c251865d0cc2098475194dd1ec624a448c839109be481a7b1c05729ca137c8c18f629d470724a224de99f7615d42be83d300ae003c6f489cd29fa40226f4c3d31bd23a8a80ec05700aa4102804c05700aa4024726901d208308e48ad501d80ae01541f594e6a0131604a614f519ea20f9c1f692149ea348141f992089b7f36fc1f883eb240936fe90383e7242105b60b6871493ef015c4fb90c913ee015402b8239217927de6df805700aa27dc1e9805700aa0f9c1f990291ea208e48a88d7322bd3d4602b919b1ae646a24fbc9f722b136fe05680ab00ae014c7a881850306061c8219009209a36fc183c34f060e0cf26dfcf51030a014c02b818920b636fc0a0800f01de0f4c7dd92790ada40747f1817f11413d461e980a11ea2129a110c0d304421cba814d4e300ae41627a8c14101de028400990410f1a3d44a219029274e228402b801300423b0c109909ea053510c05e803700ae003c1e9805500a6415c8148e3301a631247f7915aa0af003c1e980a1047208d482b8fef0946015c2308e4c9fdf15e47f7505780ae004c0108e591c1d3d460a080bd006e1e2c3a583d30142415c7a88c1d00f1427ea719059a9c252fa7a8c05700aa3d4282bc05700aa053c7a8cf3904723d42820c557017a06e480ed44302813fde0a780b700f13fc63b187769baf053c6eb48c1807a02dc4604fef8afe1c547f1c0a11f9711942514fa3a6da1a420a0c05700aa05047d1916f1f6d3e8e0a0805722de08e47e54f73847246a250fc27300f527362c0946a82d316842e34141943e0f4c0b4814107b60f7c1f189cd1fea003c26d80a100aa014c00f8013208236ec8298f73204e415c37488e9094e1b4c298857f10ea1e9c08088ad275622cc18e8715046a524c80e49cd87be))))) (q (q (q (ReplayFast.packedGroup 6 0x55f65158b96a6474c8c38d557b8ce63032abcc4eb2a9d55de1069575859e0b727fac3930c9a1b14445886d233a1fdc41d844704e23fd2830c52f063a4182a2bc38528ad468e8d186f8aae721bc4258a12aae30c64085556f89c213ac69d4b798c962de259ec64f0c9a2cf2ab3d56720f2427c18e813528214c9e99386f8aadb1ebc170556b841a0b8aab4d5690cb2195c5be5569975e196c67f4b798c9e19345bc5567805a10b2ab2c07511161fdc223556389d6543e07b950eaac30124047555f865a311aaaed2d505c1556e275950e8f530cb43d4528f81ee222c94782df1016556635084c8aaaf12242c24f9b83f60b727c4cf891f36052c77f5555897a04ec2915553841235eaaa8ca2b1a85553e3638e9c905f14f4417554d8a7a5072aa5c37f0859552616784b324c1551e2ca864b252216d26e9c2cf1ba551362ca864b28993b4637b8ed0aa8b06cc57455438a8a4dc2aa0cae909de2ab2a9fc6690a8a375a699c53d1a6554f618f810aaa771b043618c14937705044dd49838282260a4f8c53d13e15326a6485ceaa7300b49875519815e5462a9bc2b32a6b068419e55338d4e4a2aa98c89d293d54be016801b020d54b663d8c732a4e435463a552b892618943484499893202c2a94c023261d549e364871f0e2954962728d0c9d27192c7495523908621629e7c59710ce4f3a9f1c6c727c55486405883eaa3f4f1c9d5551d856a546283bd0770d321a6c322944b0a2941de44292f1103241daa8dc1f703d21722a8cc267005e4c3aa7bcbeb29ee2fc2750cea11bb93a562758e9529c15186306949f28c22262a8bc4eb09da3322a8ac4e11a7d544e1d29128aa23067c071813eaa1f1b5ca86c8750f4e20148d2550b83f60e242e65509819a129a3d4c7a922f1541ea808d5ca4bf538425684eb24bd541631385a129dd540e2a28d3e82d3189c0b45501a4c65382a7fc84d29f7216c34854f98a7653843db949ea9ef43545f654f58b2a24f2a78cddb0d2608cc2ee54ef8d9a17eaa75c66b192953a63358d2aa9cf4aec17154e5a47e3442a71c53b092648aaa70c4ad1c89135e26284d707aa158296ed2dd09be2fdaa6ec4ad1d224b0c26254db8a8a34f2a6cc3251125535e07b8a38a9a7491c6e843c98c3a0f22964c01b04310d2e352871482171b24085429385260d2a755ceab2592281aa65c1e90b9927b629e84dd065606cc4f654c587224aaaa61c6050bfa18ac94654bf892e13dc2c254bd8c5617f2a5bc3a50b994bae33492eaa96b014423954b389d2137465e54a78932524e1d38472a9231b1c6a186512849523e40687af22f1522e9d18bfca9074acca3dc66928eb212ca37c89b0e3551ae1d582110b99518643b86d4a8bb03dc2558b22a8b703dc37c92f10f5e1a7c16f544390a2213aa1dc6c10d8a2fcaa16c66b0e35509643692bb22f150361d58472a7ff07ec17153cf90ea1b529d3c0f714894e3626e8d4aa70f050449d4ebfa566192475f536d85924cd29aac0f726a923de0a088f6a6ab132ca0182e2a5fb1b0c8ce50c98c3243220a8c1b302a14ba62718d10a5bb13a426e8bd0a493102c924524b83de0ac4133524987fe17fa90ac0dd0211482627484eb09ba32fa903c4e909ba2aa2902cad123c3139456251a18c9246828eac19703a54676325919ca34b131c35082dea3431944597519d8b2a4bc2874c6c501ee43a28cdc6511ad9460e27484eb17b14566255942ca2af13ac53f514b8c1252ca861c6f728b9375605b8dd49b4f06246d342a7831a0a9a80fc045203d22e630488b88443030c1104dbd818236f285bd0b7218543fe0309460a01b02f40dc40938182024a49ec65112793fd6325900c943f12247fa491f832e247a01fc03f143d3adea7a8eb6a1ab19a48a550cb831e516a864c64b2875371605d8dc49cb700f472d45178966145a701c0bb1c05223601a888ca18f1b0492550758a5e41d2860c1f1045936ee23a8dba939b068c4e650bd83463d3a7fbc03d1fed414e29a94909bcb192c9c34ddd8c92284a6edc60927193746196871c9b9f032c9d34871816a21c2430c71f10c11f6e03186f500ce37749508ddb00ca37449e78dcf0fb6379435a86ad20a51fbe15887eea177116c144909fa0ae024483cc01b085941de34e8514a0eb04d42925061826a416e29186bd2539416603180651d55415e0528261005e10b282ac2b50161414e2ec8605120923964728442a093055407b89dca07312442b0502b80ce27cc91f8a049d4b1acc188495f841a09f2472c95f11c926ce30686d4935307249fd495f80ce019495986470d8e3afa4a9c4f713660e4c4d4444590de1fd4222493f9d7e4aca49ec2092819110e815905312a624f4323806700c2197c330895712be110c49f4953a056254c49f866120a5254e4a9905512ae191c0338061088a1fcc4218ea492a741544ab864700ce018482b893f0922254c82487f52071415e815868b0d86019c0328661121e4bf44af5049913621ec815868b0d1e1224387870520914156815865f20a70b144875049a5f2161426d84f70da6259281cd049088d3a96752895ea057257c334902b2072243a824c393128540e6323806100ca40cc81bc8550f4609ea819c06700ca4aca815c6470cbe255c4af8ea50c36213442d8692a04f182c10386591af5407e26180fea03b00ac00b82189aef) (ReplayFast.packedGroup 6 0x4749284c699e4e31a2a4bc5c72b12173aa48d3750da94ffe07793fea6f74a3430043ef87de1102690c0af03524af2417c075082e53e44178b8321aa2e12417c0751a4220bc327831d0d8e105c7228669251e31cc39092931bed20be03a8d210c9e0c7436384171c8a3474334937b0b425044655862928ba20bc017801b06f2084c2e5545d8cba544aa08c4930c423e8c36a537b9a32183498e52938d9619749334d21863a1bdc20b86691bee197429a8d2102161b44a96928f858e45de793832d292d348669286690c9e1b1c32e82cf2ae63484a898cad0c421b5443a887b0f4e213439d82dd256609ac3494ffd83f655d2722c885103221bc425853b24fe391408e869d0c8a4dc412495c49c7314f42728dd699a307ec9bd4b35823a14520abc65d02d101d60ab8075175e2cd46688e390d8e2c0407b886d100e55f271cc07502ae2cd46688baf0d8e576471c4e958f5620f449e4e398d8e2cbc07b886d100e5542668cbaf0d8e2ea45968d5f01ee55aa59acbaf0d8e2e2caec8d26870b14bc0be8e7702f109f6363886d10de4aec3b282e1070a09f24edc07102f9114e3b287cb068d0e160389176852703bc0d6817882af01d40ab829313b620bc1c2928900ea2ebc20b84532b5a0e4cad749db8a6a055c03a8293063a276c09a90612aaa148c35e83132b960c9400c802128224cf40bc80ef133652424edc41700ea2ebc0ab82932a021b1caec95ac88a701d45d784172a02105cad6820d0c364a4a149cbaf0d8e2e2c693820d08a614bc83082932acd114e20b94e51a350a4e29a89db17160c7409a90612aaa148c68882490d7a0c4cae5832500324e8ca08889726a61e7c19a923918f1055e03a8baf1752573c6af4075966a055c1c486c7082e0a4c5be807517522cb4ab28cf885272cd40ab8389082e197422983a508960eac74a82931c723344aaa81090caa2c045b880f70926578c7fe4e39852652cc363886d100e0e249e6945d09950a4e36386f717163ca458d8cb10926222c419883110b6239c69795ab0d8e06cc16382931c72159274ac6c71a462ea45968655251d36ce1029574966b055c1bc882f0cba562c59a4cd19e5219545b88ba1092613a429d953329c12cd61bc930e9647322c63094eb29c520be215852f2ace41820abce950d8e105ca98815700eb01d45be86c710da4aec706888b10622c4c2488b23088b137429e856080eb2df45c58cdd1636124403a844482af54c46d98e950dee14b432e81571e522cd432a8bb72ae22c0407b8b6503662e5c26e882e966b3ca427586552a1e2c020abce951b6654c4296865d19a2563c36386f710da201c0ab831902162cd407b957e82af54c474a8db30a5a3344ac786c71066216c4458785110a491c43688070cba56040b495e714562c8c64081b302ae01c42398d47172e1224af6c66b058e1a52af3c0f71662579ca4f5581966a03dcac0558f8cba1b1c6978169110a34ac923958f293d56aeab88c78aa633a546918b2d0d8e2ea432a886d24bf4aec706c0f722f136ce74a8df7082e19746d98e0d1e52497c32a8ba1176e14eca708169104254c45d9525f9e52195458080f724bd383632e8db3082e334436395ab1c1a541aad5ce0d1a5d5396442881929c93a5674a94f98a5e4184ab3865d2b153a5674a8df71b660c7436586f70cba14d438a95ab1e5253e439095eb8caa2edaa7cc72502d2105c32a8ba129f22ecaad5c4172bd61c8469795ab1ab957ae20b87251c1b05a43638885248e2064af094e11ab23834a4f55e19a3657846954e959b6637dc6688f290caa3a545d04cd18d8e197498e8e9d0c1a334427595131a5536ce36384171aa22ea432a8db29bd31bdc01882d71bd157a61069292abcf14f459155e58c2e4962af1c53d172d334630386210c1a171c2d08cd09b6736cc69f4b7d8ca619545be55e18a76527aaefc80f103936ce259888b0a8a36ca5d7c6550ca22ebaaeecc8b174235544dac2c7041a26d292cc6d524b221d434f89e8abb7011c04655d9841a4c9a699c53b1a65575e19693a2abab55dc5d155d3865a3232ae8c53b1ba1573e10695c0ab9b0cb49b855cba53a0c4c1598260ab931acc18955c7847244fa75ac6c11d6957161928314ab871b0474e55c18d8e4c9aadfc32d24d9532ea658260ab7b1b1c41955bb89662e0239cc7390da956e691f8d12ab6f0834adac32d136956ce2598d12a82748fc5f44a1394264c34ad15027907a409a41fd42f282620faad8c6c510654a46948942eaa031b145d09501175156be3628cf92a0233caad6c6c51aaa54046af54cb8b4a532a74ac4171d2956ae3628e952a0d56a632b95a787264f32933c6f724cd303640c88431819569602883b2ab4719cc38c55a1895a4f32acfc5451a75567610392588b7316e493047a983661ea292fcba124be2ea2acdc20d2a8d566638b926c981b284c60294e11819565e1248e92a80b5014265556b90da4aecab555958a7a1c62ac9c82910e556461678732ab1f14f468852858b9e17241d59284ab1b4b541714811a92e3c9a26bc8311022202c255853d09ad562e18e852d2aaa04d483085230d721af444183130b9a0acc22b83ab04c205eca0880212679562635d8882ab0f523c515558589f61baa9e6c6c52799560e1068dd39ba61b5aa08c081282156063628d6710da201cabfca2b1a95)) (q (ReplayFast.packedGroup 6 0x37a46a98d672a7e0b3c1c6926524c210742238d21031e167c2ce803d01e6004609287790021239e36388851086491c44588212a9e13b4a8b8ca129c633021f7c6c707de196c9f28cab11ce34729f2c65b0d8e5044697957f19bd196e9f2865b0c9a2e2a9f2ccdd0c9e2dca1f7c6c719ae34946568d151a464f9420e8e9d11164c743fb83e907dd498e931938aa9c31074a7055eb967a57f45a5558b871a5682abecbdb17d653de5f8841d29ed54fe67d8de91aa649446b3552982f205f40648090aa3712b4928550f8cd21a42a65c019005e0eba441c9d311061722a08ce9d09de326c655957f19614f7625693dca81b5034326864f16ed503667c865b17514f9666b864d1a454f5e2d285a32be54a9e18e89d30cba171c2e483a3254e57ca9bcd3790da93ca63248f28a79f14d432e808728194bae29a865d0036021c1d595aea49f19a4a955209a7ae084c16b8310a40b0b3c174482f939a20ba4e9c6bb0b4a572a130c31d06260c544e982d704c1460e29a865d0d961bdc35f930f08de01a4af780ab21c302b419f4ea5820e57fa735c2c3068d37a66a984ad1a4934862648d2493f727ec5ec9613182127ee4fd918309de2f3a4fdcbd509da2fb203ac31d00ea04d4367894b8aa623560538d208d9f1974ac5907489f301a4037809f27c90d5625593cc83f3050445f407580ea252c0fc83ab06aa007c0834355a5260e8c1d588d506aa01ac05380a91cd50d561d583a31b9657ca0fcc5350cba252c3678075074a258c27c83ab07464a4c18e95eb03f2256c9758355270e26ea367c54d00ea0e944b184f907560e8c949831d0b861b3c392953f2c0a448c8f4835513a627ec6ebd1b3046645a2367c0750d9e07e24e9c06b003a57ea46ac31d06ae0564083801f2bf51b3e1d5831d0d9e2354ae58131020d235616c81068d9f0eac6e541f9929601d41d583a507464a4c29a865d063a57ac0fc895b11aa0d5c75286ce91ab01d40fc865d0a9a0e9427c83ab07461b3c4b186b30d5e23542e4495baa36098246ac31d0a6a57ac1d583a5074605fc23088d52be6015c7f588be91ab07a4188832511aa256c31186251565256e91390e10aba48b246ad6190c462bba367c31d0a6a57ac6eb95f3003e51e425f86ce83f30c7429a95eb129601d41d583a507464a4c2de85c311aa0d6c1aa817902fe27ec097808112b61acc18881f904c1256e2de89d30c65235603a85bd063a14d4af5894b074a0eac1d1929312c623541ab89fb0c66274c35983130262256a4e9cdd72be6007c25f89d29baf00ac25f957c93f701544ba89bbabde0c4246ac3a50b8616f418e85352bd60eac1d18179249e05fc097813101021b3c4e986b30bda07e4af989bb11a907e601081f904ba02c24e9c6cb1bd2015402b80ad0cfa1812367c6cf2afa57cc4e989bb9376238c45f86490cd250424b1d2052c39256e03a83a509f2045c4fd426184c257ca4a5c7252525243603580272b9501d632e8dd71c96517403a84fd0d9e482402b890d129625444b1895b081a195429d84892a1d375e32e8e4b1bad4bae2a6953f2c0a47a26ebc0750a6a1974468961b24125844b0286af0b8e181c53e8dd714fd27ee822914105ce4702468c0a12a5101d629a865d063a01d4a2e8e4b2b5e585c04384fd0d9e4824abe805713a6103424482130b9a1aecae5811d119a234446384dd2a65274e3638a1913a627ec50a8a0f095a0b3c30693cea41314d432e95af2c2e01a4043957d2be501d603a865d1c9501d6b0f8075240b482490240758cba14d4ad78069010e0204a9495f30b4a171c30394cb063a57bc94e811d06220c94b0f807508d212249758ae72a662b72975c6d310fa4bac5588adb09ae2b3a03ac54d082e20bc03a92eb15ce2b7474885392609587e32e8e4b2c3714d432e831d2b5e01a40438081299654a4af9961b2c3b139c5775529aa52129c234561b85ae169418885c7064a181cb0ccaef25d62bb2a65d4cb015a0974af95617863a1ae435e84bf0b9a04c44414e4b805e006c2d18e4aa49f493c25f561592aa2544af95611ac2213bcb09c4e317fd58465ec84e517a154ce9e485392a6530165a18c0717862f4c60282c70926199c8d8560f8a722ffab06cc070a722ff2b05c6692561582653684e314e5581e334922b2c0b14f429d8bf484c302b4130560394ee13945395601863a572c0bc817d0032071404855ff863a578c189819b02f154fea9f8c110c422f52a9fcc0117ee303ca9f8c109baf19a46eb55fd8cb62f92afdc313062a01b4af755f9859e4b1aafbc06b00da0c52afac4e509de2aa283dc09f014e075483d55f3863a57bc01895f18262572a273caab09ce2b52af7c2d705b200c2af5c06b00d205f2963c6c7258d579e249924298cb221440c93c90a2a319420e8c80abc705e40be80c903a957161638bb6ab5f4c3c23855ad8196129aad5cb7d17524df4648558f81fa4c640dc549d8cd25272ac4d5550d8e507c683558186f210b2abfc41d1c8955f636586f705ae169435f556b883a435291fc5392a6648faab3c53d25f53e8e7d186d2aacb192432a8ba0aaab1924af55551aaa219343278b7eaaa32edc32d8d06aa63189c3784b7d8c922df2a96c53d09ca5272a89c1c506c5543e335860d2561540629e8c7ca9cb047418954e38cd2107492d892f0c7e0924192869d062a) (q (ReplayFast.packedGroup 6 0x2e14390929318ea503436388331116221444b8821108619a410594e315be4be44ea420b863a01d41058b850e424a4c63a86690d8e5034419889719ae4bec38d8537064a275418a8ced049227ec2858ebe98eb503436384b7175131a61679575069a0b7c0fd81ad01de17243878178970b2e14a0686c718ea20cc4458885112e20844218c691a162752634c31d281a19a463494e31a412ddea068075063a181c31386691066222c442885b112e20844218b7713aa14dcad18c8f174e2e6e161869296ef19a434982c516ee538c5cd4c75970a503410586c700ea2ea467c8c9110661be443688970f46201c1638c751a4a27546b3c5371ba134965d48c91058e348c67c940d063a274c3638d51095a3494124925704f607ec03885c90b961c3c1c4941702f934963638315064a56aa63ac6070c5a4cd42478cc8970b01d4363820b170a1924419889718ea1b3c685c53725f5338ea4b8991074602ac056833f04c131d6975807504161b1c5c2831d0cba1924419889713a6365c33485cd07460984192871a970b2ea450a8c91058e264432a86070c4e20cc6b1885b0cd61a4a4c8c5350cba0c74a4b83a5075613e495344b985865262105c075023a04d410587212526503425c8991023a2b7c4fdc6c71116208463a49918d8e222c41089fa89731b1c25c420b826a0474363820b281a222c4108991170a27ea63ac4ad24a214442a28ce2970b1b1c37c87af10661ecc5c28c85059e0cb4aba92ad046649b25c2c6c7111620844198897095a3a449288b8518d127ee68a8cd724a212cc68549918d8e503425cc88b1042348c6a884ad0971082e10589fb0c9219a463a89909a433c9c64249918cd21b1c09a831d0cba1924419889725d601ac793899127ae1c6c2e48325241131d6363883310b631d2417c6690a6a0c742ce82c7105e168450793d698eb181c3498a9b0586297a5c2c6390ee927ee29a813525d6047403586c71aa22ea450a8c91095a4f5c163865510661be4445885b0f46208428a8511082e5664417c6550cba1a5434984890c0e11bc2e4807103f609fa105c6c7170a348c63a882f1e520b1c33493d10a6a1974105494f93f62162105c6950d26122423483a50c4a32b203ac07500222df4397943b04162f9c5f98c110922455c67d420b8416004403a872f2876275429b8b7d129e2dcc5f8420b80ea1cbc5f6943b04151cbe03a801113aa14dc3978d210d8e2df46928833112e4bec9c695889a4b2dcc6974d218d8e2df45b98d668e5f00444ea853700ea1cbc18e813516fa14bc6f48ab50d8e12441678d2125991cbe008807516fa349436389d50a6e2dcc3974d2580221b1c03a8b7d1a46275429b8b729a430a4c9634cfb906620b409a852f063a3dcc2b081ad0a6e05ec82d909f0a49335619f92bc97b30e3495549d5826a14bca7c8524928314dc83a401180ea0044a1d95eb128230245f58ec517e92506008894117e601d45f38c11287612b460d960f24c9250603a8011287627544a08bd909d657ac74e4bd9abd62f6c20e888b1042504a4a0d5eb12822fc25bfc2d51b1a03ea5b9c669173d27ee923871893ab2fb4105d5eb1d8a2fda092cc0f17be57ac039c88b110a2084923884329c5004603a80732aa2004436384b717450046aa886c711161fdc09284ad0416275400889fb083a49942ac8441098657e24fdc6c72aa221b495d8db316fd0046092820b13aa12b4363955110da4aec4458821028e0be467d8a1b00222eaa4ead38d1acd082e09286c72aa2222c4428843248e208418e820b13aa4f74a70927a93ab538c67d420bab42222c4188d671a0e541c29d8eba824b1b1caa8888b104234946978cdf083a56e2039c07500e62df409295790415239e38285ce8cb72d7c2ce8c8884172df436384b71705049668a86c71d8a34c2039c07500e6082c09243ef8e4e1f4c1cc420b87de082a2cfc5a10b95082e473940d0d8e196c7628b910d8e222c41084ad24a2018c43692bb028e0be4008c2cf24c20b74963859f0416004232dc6c7281a196a473d40d0e5f5454aa7465b90da4aec6d98b768b3b4ecc3398597268912e6a818510824b12e4092865b0e5e10742ce472f8d8e12dc5c5459d8d8e0c7472244b98cb61b1c5b984b790da4aec6d942018a764bea092c65b0d8e0f4c0a385a905f227545c28d2319ae1074445886d0fee208495d82cf05be0b74105820100221a7425b84b925e21c9c13887d30736111a008d26510a249440c7859d01aa0042039c07500e657ac4fd812511ce2f9c5ec8bf31812306c256841d0e5d3316256838d091a1cbc820841d100a583494548e780e601d4af589fb28763a72092c9fb17be2f546088bed024a3002039c07500e51cbe1c6848d098a110433bc7f510110fbe27595790c8e3482092c38d11cd01ce18e83ef024a1b1c18e8de92aa2222c37c88850fee202c41887af108633546628d5d14122e8c67a84e9071a123416793cd099640942b084410d3a12bc25880f900e611fc2a182dd040209c439786410cee4d7266ac6c7110a491c445882127ba49ec66a84e92b153356a708cd4a4f71b1c6838e450a760b3c09486390e3137a65be95789a4312b436382cf0dae21d43d3880510ce0b7482085912a15049618e83ef028e503409248e7a4f64102092c6c705f2222c3fb880b1042239c67d8ccb1436) (ReplayFast.packedGroup 6 0x303c5f68c010d8a01ca26bc4352bd6135c130d4f7086a57ac5b6826117ad135e5f58bd30d8a13a444584d717e91cbe03a831d0e424a4caf5872f17aa2f7c5f68c01071a4b7460790411012200c42592471032538a397c72f179a2f745ed8be50a7613a4249949c8e5f57ac39789d329ee2db62748cc493a755ac5eb472f97d62f4c1c6848d09d22fd4b0292cf2555111627d927c84c310743628e4480eb0c7439782610e424a4c03a81350a5e1114ae596010cb700646e544458a5e04d418e86bd05b2149c216801b0527041ca94420b871a123427492cf208101d632d872f04c21c8494980750416274c5be8acf0d8e20cc4168445059e0a4a222cd37092211125b3c81d100e41024e9c65b04161b1c18e864d110a1be4923881910861ebc5b394e313a52d9ea708b23aace36cc5c749d39b662e0a32dc72f04c201d410587212526196c66e8cf3059e2df4149c53b095a1b1c18e926126e222142c8832510324f7408e95c90525196e39092930cb62df43638885248e19a44e98ce119e227ee29e949e93a71b1c44292470a761c6232dc6c70e424a4c5be86f90f5e221440c85a10d9a196c55a93dd023a0a4a03ac07504c21c84949820b0d8e181c316862713a6275429b89fb16fa2c8c419885b16cd2c8e5be849116da4cd41628b8a93f71b1c5be8b231066216c44b89fb16da124cad18ca296db20cc42d8cfb0d2213a47f74b23994a3ac468148639062218a4e9c721252618b4313860716fa1b1c419885b112e274c5918b678922543a591c6c71066225c42d95e109221a447f784e9071a568457249d393a62c8c249950e9647080464f49fb8cd254ac64d49d3994a323c681495d826a14bc18e8b8491a3012c0be465b9b662dd22cec83310b6167432d8b6718ee2dea32dc2c724861a4c249866719451676248936c84c301d418e82610b3a14bc09a89d513a614dc46a856713220b5c35e82d90a4e10b400d837913f654a22cec2610416167432d895d11a127c61c693cc91a31b1c5be8833112e216c46886691e4e2d7c6338491058a1a524e7cb8318e619a494748d18d8e2df4441c833112e080232dc59d0416220c3638b7d110a210c4198897063a23444e786730b2e1c6c320832504920c5408e865a93c726dc2e349cf9912256e3348f2691a3391429d841d2b46374463648838b3a098418e865d25d6278c035812f11060e9472585c712b61aec9eb90e10621220e97589e30c9201ac36783a3026204bc32e88d10d76220c2e448d18cba4bac4ad831d06220cfc0569285110707ecae046cfa5d614d432e88d127ae171a32dc6c71116208441988970cb61b3c16788831912456463e4883865a3c9c9d186731a691b3e5c18d1918e60cb49d9465b9c8a4f7429d841d1ba2318a2cec261041601d4367895d16fa1b1c44588210df21ebc41988970f8e1b342d0831d0b3a196c08e8293191627c45d042938d8e21b440386f90f5e0c74256853b11061c1438786eb09b6131c149941c9107220c2e482cd1f35257603a86cd28f2168418e865d0a6a4baca2e89910b92171c27c812f074657cc90481e7184617f2367c6c70d9e2df441986f911161f1c42d88970f5e2084af0831d139e257408e8c8b1742274c4f8c2c718d1257629d8d208d9f197497589e3023a27c4035895d0d9d27c679495650a764f743db8d2093c7197418e8ce2939f2df49ee8cf31ab2322c5d084912bd925761d285c727ae27c42b346cf9066222c42d8897104257849ee8d591916330c5d0860f16c9196e2ce93dd1916575c69b459d9a36574463c426180ea098459186270c5a181c10586c716fa20cc42d86690d2212442498c5b16ca2d9a130c0750c5a0c7432e853509f2098409a86cf13a623548b8859d1b2e17341d195ef05ad167629a8087279e1fc40bd42d7a53a257418942619646192413086c71116208416b4261a5d601d494986d90a6a18b432e84f9063a274c6cb85cd074609842ce86bd2bde417c8c1459d8a6a0c7463a95ca85af082c2ce92eb00ea14d4316865d09f22c8c3138607063a047432d93dd0d760b5c10985cd074657bc2b3853d13c5167697580750a6a18b432e84f91646189c303820b063a3ca42ce86bb05ae084c2e683a32bde159c29d89ce8cb71924363859d1066222c42d88210cb64f749278b6c8cb71b1c32d4c778cce54aa5b2c2c724861a4c2498fee8cb72214421888b104220cc42d93dd0cb619a45cd459d8d8e20cc42d859d16b619a416486928b3b2214421883310b616743348b9b18ed2c8e03a86270d8e2d945be8b2313aa14dc6924b2380ea18b45b2849f16fa189c303820b0d8e20cc5914c91803231d60158ea49647225c67c86791a4214dc1968b2296cb01d4313862d04161b1c94986e30dca31d464886cf0a6e363432a8b6516e213a4164918e9b1b189c692c833112e34866e894eb0e31324610580750c4e4a4c3728c750cba18b430386c7063a4bac648811d13a6365c2e68389074609841928cf9100a20ccab28655208213a45b84cf9912e33e45d095d116c933e644b885b0e3653acaf38fee99af00ac01784be99231b1c648956527ba14ec410889d0caa527c5d94c919066222c42d882127ba35646618c8f8cd654aa63ac67918f22e2c69582c70cd6465225bc6c7096d2e1635e84bd2b96006475249fba772172a105c31d00ea)))) (q (q (ReplayFast.packedGroup 6 0x2c8e44186c3063a21b495d8b2315b6325641988970a761c74192872106c606b456784dd28392c8eabb8ba091071b0c3258833112e21b444192bb1645323e1678850990f00441c296050d862ebc41988970e3232063348a7c98d714dc9b84c65823a05e24bac2cf12e931862748c8e982708241d34be1840e0e9a1c2c12512961af425e831d026a572c010801906260ccc19a8107070927664ec871c92eb4f4c97d43a78cd2186c38c936f1efd04964ae8011074e04945de897518ca34cc5f095cd0d8e55ac6094be1977a31845f04c659a66300c630c6c72b9925d66498c6b2ad6321a094c885103220cc44b93a3279204a4192811d0d030b341894675883a3fd2092c011074e2ef44ae81250cea14ec36195cc8ceb00444ae83a7024a2ef436186750d02363233ac6c30cea19a4ae78c068ceb20cc44b8f26824b2ef418e86c30cea33e4361888319020494259883318ca4dc44168897023a0c942b0949f0e320c4c18a84e3192a199435986bb12ea52f46304c7789223dca1d3c011175e0e9a638c53b16eb1b145cf48838d86220a3d1c417058e1b0c37c87a304fe01c491c886f107a379431e838918ee2dd21d3cc7112ba0e9c08e8d37002234cc6cb8d4318ce2fe26cbd3c91042227444587190d8e19a46094d37802234cc6aa8c030cd21b1c5cf4c71874e04744ae8c710d8634dc34095cc9b1b2dcc5d04d378d8634dc29d8833110a225c40c93c927ba1c643348d109a6f1b0c29a8833112e3744361886f0eca20f4163853d2c0a34dc106866904fe3794a268b751a0701c41c4841718ed31c6361867519f2221440c93c927ba31c267cc73d25f6322a633c6c71a662dca340c53b0d01318e6e892cb2ae92d1e106827c874f00445d78011074e2574631853518ce2d1a1d3c01119f20e9c631853518cf41ec6c680ef059a4b1a59dc53b0a7a2b4a33ac53b2a010e9e18e8c6320f60b6429a8d9712ba318cb0286c30a6a0c7483d8d8d05b2045c359854d028e0be46818c67074e582459d9065240242cc66a935903160aec03180a505361de491781d5094e19d486f9225018a02721d3c535020e006c04383a72b5e1c149b14c6792ba318c3618d0305b20c7483d8c671b962cee681854d015e028c253867d1c9639f46f48b3a9cfb581433482c72371392e5dd8de98926581a6e5d6050a9a33546e582ef2385372e15d82ef27a9365e19292bd014a02bc0ea89509b1b0c740bc8d8d2bc5319e18e907b0a6a319c4a88d8d815e066c95e4d258cd251d46904c638a6a318a690c5950c812d1e5e38b472c0a12e2681c73d291533ee1048cc4975f19245d74cf98c962eba4aec95d129704d418e894b2511338e22d817a998b55d496a8f7e99870b3c652c20d192352c47bf40e7858e490c0738346991f124c8a44c77891211aa63ac3910c3212b441f4c738a6e25440d6941c98db165c3338c69844a1772633c53512a2578c9c0810702ce006c1d3930f08d5318e18e8c912b95308eaef84d8982f3a44606d44b0c7d3016106943096cf2d9c9c54441883a11025ebcb712bb22f5a5f2c3912b412f7e20e839320825374404811d1096565c94e4bd584120b3c8a54bc987260d525e2c6c32b352ef65bc9568897f1bdcae5929d005612fa5bbce3107a112fe01784bf27612db6361954696cb0e4c8208b3daa4216ea4eac393107d0a4e00c802b0525274e247844093234c8440f495182f238f40bd494f8572517a49dc9d3154d20be5b68aaa824b124463740118022275418e81351295039e39d87ca80eb039c08b4073882e4b8a008c01100ea29f2008c01100ea29d2008c07300ea20bc09292eb002219741d2862d0b8e16942d19614824b20bc03a831d17da1b14092482f80e601d441783a525d61974008831d0c5a525c2e3806b27ae58142b3482f80ea55f43628b3d110501ce03980108e5f0b14349459d8cd25242130c6232921082e40c811d2a3501ce03a80730c0e189c130872125262df424f957d04162f7c6078c0117aa1074abd848f181a2164348420b8b3a58345f28bd70416301a2cecb7d0cf216745ee8bd31686123433482c523611676334853b1d3255ac5e6426180e6189c303807504c24a4c371859d181e2f145f68b450c9255ec36286cf858e217a2cec6790b3a2efc7948b3f17e22f3c3348493058e39f499a459d8cf216745e98bc3180e2d0c2748669058e46da2cec6790a7616745a58bd71792305c27482c70cd646da2cec6790cd21674274922f24ee124c914459d8d8a2cec5dd864f27a22d92130c0730c4e181c03a831d04c2303c5f686c516ed098624f8b7d0cf230141308bbd17b62f94362859c80e701d439780730a6a4bac32e84f90d9e0e8c49d8c0f178a2fb45a289511802192436289912bde221441986f9023a2064421885b0f463a4420b882e92771cbc03a893b167e2fc45e78beb177e3ca42498669058e14ec4a7869492771cbc039865d0a6a13e4367838900ea1b1449d8c0716862f4c5e19565092619a45bac2c727d924ee256893b09d2131440188190a764f742b3811d132124ee362807512762cec5eb89910c9e14ec08e926280e701cc03a8b7517bd2e1640c851096eb01cc03a8bdb00e601d45ee86c500e61cbc03a95eb177a14ecae6407380ea0c740394b6d89be2b524e9c4e31589135e2749299255501ce21a95eb09ae) (q (ReplayFast.packedGroup 6 0x31fe2828c178e3e14cc63f47a399f212b428280110e3e0c74299883f0f461b343348851182e2dac63fd4bf0e5a31c260bc71f0d860f2465d8c7f297e0cb463547a399f212b441f85950a0a1b240088533063a12fc08e812f1a1e19a460b8ba118be2dac3d1875b0b625682687c71f0a661554a5f483f8722186441f4d0b8e3e13dc684c62b0dd533e618e8cf91a071b34334885117020f2468748518a8a2e8438c811d112e214494e4cf98a0a004438f86c9063a12fc08e866917422e043ad86070c321bac27b8ca89743151425993670e312d0e5d78ba118c62d0a638c71f09ee506a5a1cae50b2a1b0c18e8d3117062e3c33484ab1686323c427889926463482631c31d026a0c4c199833512192e866078baf0d86318c6388ba1065a4df2638cc0f18c61b0c419889712b5318e6458d3116bd243618e890d002204d4ae592b92675303e63380110a660c7409a82d703822542602c59507171b0c1c54bc98722187ca15495d8d862574aea4bb19a5e569c6834b479a722f2467a494b863a004429986f70cc6549a40ec4ad2b75187625695b287931824333875a84fb126c05841298a8a2d1a008c3c904fa004409481251ac255bc68f43c984fa00440948d5f174a193c0928d612a9e302a094c01104fa04a41e48baf2b850f26ab7952484fb09f41e48bb1181d0f261e4812904fa0e145a2427d84fa04a44a584eb17e233e4ae78b8a84fb09f4094864b0c3a0b34602881d2a9d301632589418d86301213ec129024a250413e4b4b8cd20b1c5bc8718968f12cc445954310420c94a7285108c3b2d1c30e8b4b17632ea410686592bca04a25d5c20d10da4aec41d8d0296972d1c1e4c1290c960f225a3c61d181e18745a283850c3a04946084639a75a136230ec31d0252187431c894b09ca2d2c29d8b970d8619645a34b4b8252252c31c861d063a14ec40e864b0d862d1e106937110da222c19292bb10420c4c16e811d16471a84288494b8c7204a40088baf2a9d2146124884d1a410e162ca864b070918e60948639024a250231cc1290d8618e45a586591d3918e63258ca102511876094861d0c7221444a595831741252e428827c8c73581460388511fc64bea30ec1290d860c7409a894b06264a74254861d0c721394275881d1a2208342ca8b228c730c9431c8b47172e2dfe7f193a2968f00445d783c98b2a0f2231cc2490c71187609a8011175e092430e494189ca455c5f4461d864a14bc30e485189ca13ac684481d89ca13ac5c04639841a196429781350d860c745a3886d0d3e20ec9f5461d8d8620cc4379373112e212c29b948b289e3a4a218d4b11bc90e2e1068b22870b1874ace427d8d82192c74e4129824a004418e827d1ac22ec46948d6d0c9e1b1409486bd059a20cc44b83851aae12b4722843118e10e166b68d0b251104a613e81250022358469486c51ada2ec4327831d1066225c1c28d571c8a31c431c81291a890e1618e813506260c949d18d4484fb049468a827d1756573c608427d824a34545bf86c304fa2d345db8595070a1af44a58ba3095a323c1c54385824a0c741c28ba3095a14ec428811d27ba323c40e485186260c9416785b9a7a61c721c2c125063a04d44a58b99095214f41c2427d96fe09f416686bd024a34543618c05024a1b0c60d859512963024256885107172264100427d96fe049468a86c3063a09f41c58d5d0a7620cc442889710324f7408e8313064a1c721c5c595024a3454361838b041a1be443787af107a0b3c2dc82e08717049468a831d028e30244a0811d0715250629d8595253a0924631427d9a2a1b0c18e813506260c944a08c1b041a09f24a0c31d026a4a741248313064a34543618833233a225c20b89410e39360e36184ad1a6f16549304d318cd2186c3ad4d158cb2192c5db427d8a5e04d4167831d04fa4dc4124853720b5318e33492fb261a19025bfc12516fe2fca600c20d0d8655dc1678c630f4a1ccc29b84a925112dfe5c6820d19f257025b3c7d10e911d6e32c86c310662214aa3885b10861a4c1358d20872b0a743ad438b8d862ffc60489651836455c2558539279216545b38c01103a0e2c1ca810f100e21445bf8a2a8eeb12ac2ca864b0d861dd2681cde509860b8a67cc6590c962e2a650c6c31d39308e2708ad491070e4c4414c0198461442441c3911941049644181250022347c441812500222e946008d5e992b506442c4c018c9e1b1443692bb1b66302a408c32d0cd22042441c1251106303c5d4820d0cb20b3c361943097ef503c2644b918c961b0c3d1944c96470b3ca5c488391061654361812517222fdc5918b4497ef04942ca8c0117ee0b3c1068c879d2a0b72600c1251106192c5c88545180208341d34c01824a220c5c88207190d2e462ca864b180234c416786c324c212ac68a4b2396462e42643c64b17ee15141d34c67863a00acaf84b798b2a192c44b889b10721e7c426873b1bca09fc31f8d030d292c8e259854512e925761678d82910714bc09a86c900220c744ae8721287e252c33186bd256e243418995cb066a0ccc99d46819076376a1c2c833112e1c7493083250d01049609287210d92004418e8883070a29e43638b231aaa350c67c8c94964700440928883070a29e4364872118ce191c9338b78910704940088c87070a1c843648883164633e632392672ad1) (ReplayFast.packedGroup 6 0x29c4106933e81cf2ebc01980e709b6004418e86f702520974382870305ae49e4607838b8d7a4a2212ec129002214cc18e86f704ba303c35e86ab0a960bce2278714825311542ca831d0252207416782f282531b0c5ff8c090eea0b3409442d7802214cc18e813507160b5c35e92890aee10ca1c5c011063a23540e0858684bb136c00885330b0a18e42aa80110a660c7437b813505ae1af416686ab0a96257438a845b02fa03bc96340e781ce00cc5d7838b17161b0c5cb825d09be2dc225fc39125210e2e2ca86c3071612fc33a8b3f170255245c144bf982e00421c5c0110e3e136c60786b30dd620fc303867510d5039e5d780330d860e2c073885104bb004438f831d0a661b245d7883f297e1acc29b825d181e047425f926312e912fe5fe8129180d039e1c580110e3e136c299894b097e0b3435986eb0c0e32945ac84df01ce2f0225fc38b12960c7460786c3175612fc3ad812917a11d6e26f8a72897f2f4c26f8bf48717004438f84db0a6625041c582cd0d661bac3038ca5097d0e2e4a58941181e273c1c5875b179d0e2e3ad838a9297004438f8533107e31c4a5f86b30382303c2aa486b99f62cfa428cadb09be2ac2401c12f0aa919d652d84df14a91876a7682dc8a9704d4293445599320cb422a4507814a028c19f4455976e306c4da8c9884bb0044299831d0dee0b5c46a81c104b9114e2ca863e852704d46318292806700cc5d78ca0879319a49ba86d284bb11540bd403384ba0f2468a86ab059a1b0c0088533063a1bdc01986630e2a1c8c2a585070c3a114c25695a1072634dc683461d97ce306c5a686751811152e00887230d7a14cc18e81352512149c2a5857700de10b40bd8cd50036029404845079a2a1b0c6978d1d0b2a498433486c31066513444b850725f51156299871508ca4fea229cc8d1746574c4da40338d560b3435e80110a660c7437b803303921c8c38a845510a22be4008872303921b0c299831d0b2a114c30e873310d6200c41084c701de0c1c0bc8465023a4fe44d44851863a04d4671852688ab00440e485331a2634bc2198d1d0c3a1514428443385b20c7409a895080673454166895d103a00cc1798595176e352c6ae8c990a8a12e2179c6c312961874930403385b21aac35e80110a660c740a386f705f204d494485270a9601bc214811519aa02b4af782f312a200cc04385770ae215d47ac845523c6411485191cd1b8a10cc9ac481d971a34bc63d881d0b2a30024aec6c317962fcc60d8bff0b2a19a42558b46929734e4255895c903b344c5c68d2f1a3a12cc60247758d86302460d861d1a6d0f261e4894a897f2efc0738b3e8793004438f831d05b20f240e484bf06160d8a1e4c77500220c7429986f72a4e191c359883f128220745a183c912eb322c19695dc928331e45c58bf1058e56da1e4c4ad079120765fe84ab07911dd6008831d0a661bdca93864705b20b343ba81c9097e31c408e8135103a25041048595190d25065548b4a903b20744a08b8317021514609481d97d22cfc5f5854517c11dd6008831d0a661bdca938647059a20744ba8d830ee920fe38f84f726c51dd62ca86c316b6305c3ba8b8f107e12ac5af4b5b982e2d2a5acc0e717751dd61068775198a186465a4b4b8b2a1b0c5fa8bd309564c54864481d8b2a004418e85330dee549c32386b3059a1b0c5a189cf16962d6440e8b5b16bf323c33488991e4d2d663618595139e2d2c38f8cc30c0e1bac27b861907152d2e5f48bbf0cd212cc5a3d3d31e4d0e2e2ca8ca909660e2a5a1c01112eb1c7c18e85330dee549c35986bd026a4a24293845b02f615c49b1490d907253ea3adc6190cd21d6a41fcb5f18ea2d621e4c6c3279a0e445eb40e7858e0cb4a4c80e70a6e555a149c0110a660c7414995ca84bb09745de894b063a0f2441f8b470c3a1b0c4868bdf176124360948cea907f0c7409a95cb002214cc14943c98d860c7468983c9025234721e4cd2f063a04d4189929d064a0924692425d8792097231cc31d025e235212ec25d18c63454361831d0c72352c0948d5c8c73097400887230392345463386c30a660c7431c861d121a344c41f8cbf092e26a429b8951023a2e14442490d9a2a1b0c18e812890a31654361897517e518e663184539a622e8a13dc6390e31097668a86c3063a21446a58c9902523574ae28bb71a2a0044299831d026a0c4cae5929d064a0974124890d038205ec038845304f5214668a80110a660c745a18b4b16f21874334885117322e446414b799a2a0044299831d191a2e8c1638669181208345bc871b064a0c4412493331a412e465c893cd0b621d6a5a5c011063a04d4189929d064a0924159890d0a9641d420b947b1d252d0e68a80110a66344c5c68c7b058e2d0c68e8545040e2d2a5a1c0110a660c7409a8313253a0924159890d0a96070483a817b082e01c481b8e928f471b3468543c9802214cc5d78b430f46072463883c9159e2f9455843c980222d0c3d181c90a6631c41e444bf8022072418e853312a10f265d7831d18fe12fc36684ad107e19a44288b6b079232ea25fcc7f0a0a1b2418e84bf023a2aa6256883f0cd22e845544c7f863a340c28286c9063a12fc08e866917422e0465486190eb51e8e5a18baf0f460c74361801119f231fc3618be5025232f267cc1291a211e8e5d787a31685))) (q (ReplayFast.packedGroup 6 0x2fc14e809ca18f1c3c388817aa18700bc013802100320c744dd50b381a60614ac750a38a5614cc09f509f8e1e1c4c14a4b5580924cc259bcb5504122cda83dc33105a60bfa83ac6c50d8e29c2839c65d0b9d3e66304866b25613e560a781491e19309e1988c269f2709c421d8a569f1b0ad4133463f8c9251bc425863f125e1a6439e48e1a92a2382792c585019a1622789cf13029a05247924f139e26053c8394f859f0a3bca7c3cf7d1dd13be677c8f8702963e627c1cf8302963e4a7c2cf9502963e127becf7d02963e32496c623125930561028207182924b630d86111ad5240e481892d04e23c8a832d42101613cfe11c8f3ea0bf00d403b505d81ae044282dc0d7024d40de190817aa01b4ec412f4ff58a3a518a7f1c50528c53e6e0c28a0c9f1f0a849944f7f806a01727acc0a309453d560d1813c9ea3069c3944f4180ca018c7874ec594ee14f45394db9818a36e275dc5a10c4e172275cc1ef05623732758c22f015e1ca2752c37f07a13a7629e8a9703662902722c48708f615826dacdb51c893a6615c822e9d2b0c64293837905ae57ea73ec2b9275109460288251043539be028821a9cb71c140b44b7f89ca2dfa725c6b928a2149a722c2e905da06440884dff8cd6183487b4de98cd22434a674c4f8662313a6f2c8491135378618f835e9bb750b49b78dda9b971b0498e485f8b2a20f4425885f0b692efe3348bbf06c53716a7f863e9b7b01445cb4d9788a24d0a6c6c82d112e4a0c2b04d838e3e13dc3754b4790a22d1a6a5c0532bf6038c0184d378a16420a698c5d90baa4772692c19700d60334058416d82de05b2690c15f027d345696f822c981f00dc06a8149017a049c607805c9a270f44017822c9a1f064c2678b909a17120c8664d0788ee13448664d0388fa0dbc1df4cf987f24eea675c0d50306049a671c3eb087637fa66ac55b03124032643c0e321791d8683c808e86af00dc3b0435186ae0d4438a4a1581961144047801b08551f9640287e48daf4eaca018a2a89fb08248a540c7818e285436884fc818f02ac2a980c7142a487c36b8873248e233429e8c8727452c263298b08998b04d435e8312998718b410c89b489b352545c644b581a612d426c4ca1a38e17648df4c9f826a0c741894c998ca64b1a643c05500a645a41739064943f048c9e440d981b2034c2634a1985a20c0250ac56711d1283605e81b70e8601722b3c0c7141a159a507cf51143e0f8c1ed920c941b14f446649e585a21cca4d7c66b20b9217e63d81fb072b092414840c7818e02b433e41ff8b42015c02a885e818f05044d780c7143207fc50786110ace05044d781ff141e19ac02b8053072a2834316906b29e648821cac141135e07fc507946d29aa22e21c2c5930ca2225c44c889b1072211c39d94f083ff015c02a862b0bfd031e31180c7141e3ed443d8849190e51b450785dd0b2e2852063c141135e015c02a85ff0c5228344f28a150c461b54439924710f61cec43a884d107219442ca8669125e4bec1c294cf2922190434890f7032a151c0ff80c70729321e3338a14990714c4a5f4221807a088263fc4771b791636045858c98e314c463844538c96114a2a5c52f0a9531ee3258d2093531c8c4d44c798cc251aa63ac64b285d00fe05c803e98cf02dc72d46758a5e19d25ffc65f17fd11b6363953a8503101c140446b88da1c3c2354c63830a2e420f2c3e700760172001cdbd07be4a5c440800d0006079262bc04f2552040a61cd2a912e930c607b93aa985b19243298d06985714ec38e4c1f80fe0a6260dc06900de11c260bc06b00de149a609c6b10d6603b2607d3410e8117d62fa86be980f0c840e48e50980b12b42644c01a48a066c0d0817a97ff169410785c897fb065c19d4bf582fe05ec5f8c0dd27712fae11a913697d300c409895fa97cb14f45a84279849609e25f0d4490c812f7e1248dc897af01ac036929c97a745d47a090f4972f01bc5cb4bcb83520c4a33ac1330ce92f062a98524977f0c948634bbba30e3d541399106976f07a41324bb183420cea5d5c02b1cdd2e668b0823923592e5e1bc803089df13bc61884ed187113be27584ee9723034c0884b8f8566099a129c63d04a514263dc88670a120c02096c12d02f206640764b8d86560d225c1c52f17052e168e091e90e2e47b25c1c4bd026610b42934b4d865a2d325c0c03700b92de61028eaa936b26d4a3e90e689cf57d42734b71840a091a277c4ef18592d7e1028a0696b7012c62b49b5847e26d25acd199047245325a6c33118552d2e195871d277e0c0a149c29315452d1e8c9823922892d0e045940a967f1b1c75c4b3b94ea15145394aa9891e48d24e7cb3b15be151456a493ba40e24ea4dad47d225525d6027810692bb0cc460f494b8f6a22624a0c5332a4d235606f80e10d7d21ae17786ec90bf189c366860090a3091411e912a8b1b14d42c6483f9f1e1b5240ec2c929311dd632986f88e0701fc0bd4675897a148a301c60310b518e6329881a88ab124c2488c9e88670b2442f42d786663782149ca9509c22a5a073c4bb085900ce01980e7002214cc26d87230392162431c858f09360c742aa8135052605ec355808708ca430a12ecacf09c22b6a094c851159d039e0738033175e04a452c84e114b504a612e81290b2a2b3a12ec4e115b629cc30b8cc28253) (q (ReplayFast.packedGroup 6 0x1c5c77d85530aae15d47728a1d868a06f24f7ceed057227ba505c18705421fa24fcc56f0aa527be3458efe93c31a2c77b49cb8d123bf24bec51d25410c1e18e830692ef08fc773496187fa289a4aac32300fe05fa4a4c3db07be482a4a2c32d06623092498c32d184d249e1968331169d247652c8a3301ee293a48bd37f1fcd24464888ff908763bda488c43d086e3bd2485c6cb046d240e00c808e91e701441da48f1816a4f2a476c04b0d960de488d48e19a8a1b2447688e109ba13945f948e191da1b244708bec91db1b2c36488ed17da13841048d6091db1b2c36484dd09ca34a2470c4e1182123666f594d1118b00341df48bd917a444c11a9144917b08f412190e6916f22dc11e82451e6522de79f8f528153521405482391f8122c6074813c849b093480a48a5947e137c520463d876600bc7374637809e4f6a2d8c0f72ab24b1a294c32b24d9143e248856883ab12ac27084c682a303dc963411f9e323be200ec623003900a64708dd0803b0074476811f00de01ac4f081510a1e00a4505852d0a4900a600e89e10a52007408f8029251a07548b44529803a23b450e86c5091227e448584dd0a722d42287ca3100520f444e5864d143a027c037802900d61294248850f141614a4292928d13f212a438784dd279a0e241c991291449143e037841d244614e44fc4151823e00a40a883d085fb10743268c0d0a1d07560378069074a11aa0a8c01d13c223b408f81d50a6e2874362890b02a251744fc89cb09ba507a0eac01d22d1074e053806f00d62f0200ec11f005200741e8415180524a32092c3f307da3f9a090c06900da1c143848296815308f41228fb0803b00a408f928d023e007403780690052009400a806d004e01ac30380a90e4250d41278889126a4a74afd83ff1cd2041c35d835308d605d446281211162084c2e585b0815302a447680a7013e0754034806b002a00940838175116201bc45e812502a218f416888a512ee074c4be4125917a029c04f81d5002a0094083806900d605d44588125116e0b444aa88f303663c8c17e8f7882a301a40358015004a041c0ba88b10c7a0b7c3d687a70f0a1f1c45288d900de06cc79181511f2e0d2431b82fb12f918f6034806b02ea01bc4aa88f312c2074e0d98f230c6e3e5a092c0a7013e0754034806b002a0094083817511624b1c4a48955128a28ac362932481531b34476802900da01ac0549161024a0c5c35d942329850496053809f00de01a4012801500d6244448b8927024a24c40e9810911e224740d980f71e463e5c31e8f888153047c47680a7013e181c0ea806900d60054012810702ea02a4053801d0052240c19f95fa920709a40148025002a009c3888709111239a408488b12252086c7e2890304e209b47cf45b19f2616c2476c11f005223b494689a38f460f424c0c66124d5259e35986bb0bf5242e3248a30915719549be424f863e0c64455411f849e047a481cf231149232e87d8f7a864f3c7c836814d1f15093e193824f05dd0c9e00e80a7013e02a48328850849f181c1278935286a232a127c01d014e027c0549065002a009c0908213049b08f4122824321c90486034801500da009c1478fa50431047e05480a7003a027c036806b0c0e047c126895902422604008831720ca240c4f741219462090c32488dd12cd047e11e8243023e2604090824d8152029c00e809f0c0e41941788b468243259c8c18325059e2ee208fca31048608f405480271b9a0be448580a9014e01a402f806b1836048479c847d06de3cc4126824f126a0cdc4d183271e6e421405a8035023d3cc6034802500da01ac83f8f3121c605345828fae9e7301bc034802500d643b479d9089029a2c147dc412180d200940358f39210e43ac0a68b051f6d047e08f8121104d306e037806900be01b4035913d1e6a420c89d9127016a00d408f812108fa0dbc126824f104d13e632e84f9074a306a790c14d1e413c5678a8f849f4b01a4036865f1f49403e0fd93269f4b0c6c14a49038d66403a2d8c06900d605d40378fa51fca16c44818ef49f2701a49bf8f929f8b01a40368eeb1dce09ac7764f9380de01a4235806d1f253e9e29585269f273e9c7e28ef71f263f9a8cec33126e146660a581b8a30701b40359170a2eb01b4035831b062945c618c8314a2d3186c5125161815219f28acc65d25090b6e017802d05b5455e32e85c699f7192c67d501988e611bc1c48417203104ee18d813b04b626ea09dc031027657ea625c6f70dea312a8a6c6492b8527a64f48ecea2972bbc2488ac293d30f7c75e469f93d21a7c2db51498a3a4a1a0f0c0c1017e39b20edc1db03c20b72694c2091a51302e9e39574968b302c1038b449b8701446e183b2974b08241028ba4a11f195c224908f0b7544d634f82dc9a3f1b2c364863497db1b2c68f820917d935163648add14e644d41048d450ca2496289ac6cb15ad046608c8d02a26707242c4511b88ae0ed2881c4611cc9079606081e4a1eb19443298ce49a8b1b2c36486230c363512878ca73148203dc562430585a2092c1824b718b2e199c30693788f271e4c5b850e190521e9286fc3e12235433615b945e9797197c2e444e787a6139a3f2c1a317950fde1fb87e52081405680a8239046a440a80ad0f1047e44ca0c7c18b0306063c80a42a585520a9414e9134a193) (ReplayFast.packedGroup 6 0x1b441784d7980a235e292ccac701ee29d2534d25914d149965688a4d01ee29fa5c6c1b31719498e1688209192149863248cdca4bb0a3c3ef824ca4b328dc07b8a84a4af30ec7068b06a4a319443248af285c3500c1704bed8d661aac35b86bd17d9044e0728112a49f050c293524386624e8a91cc3310e3941760c1905c973719545cd4c0f8306303a3a1c03b0e8527e60d489f8a46b0c84a8942798c9e09e27ccc6511f31432603290c8983f0c8460f40338b5200ca917c2392731289e23e9472944b10dc51246a98d52289a844c72321111a9629886a4982311dc608522585064b5a7bfc0b51efd342e2668d0a99d705246754c838e3e320a7a0c0611e81488e0cf9306a207032c881428183d20a0290fc6c5282931260698c4897d30c745f45209863e0a62648c64b1921275632589d4874f192c1d352078d9a530a652c64f19492d9632b8b64991f1b1c647495f8cb2257a03ec07d294d330665a853d1981478610a821903d2427a8dcc0c91cc946c636086c7181140a60649028a333013496c505d816e4662278c18b20b9088e26a8223044a13c2111c22329a1417e136905e9b7f06849a942b5856a3aa24a4cdbf07c225228d6d21d23ad289e35786bb0d6a289a8cec2b7045d460e29e94a0a2ff45f400850fb8a7a43ea8bec66124cd45a62c9859b07dd458633593f6a29f1b0441951498a7a4672137c6cd2a0a51dc13794cc869b1a2c1a65135882a362c20951338c5650d288dc4a72227028c2a950fb836600a277ac6531de90e163358385293d43cea97930ea1db0c841b350e58a664b02288c4ad280e1444632c0ef18c9438e330800f2a79432e32a8dcaa14b0e2489450898a6644ca843c6611da142162c98c68a0ff195443650738cc2003c93549eb8d9627aa836c615044a457a1e4c6490791419607b84ca992b45fc7ad826d232931d6334866b1add169e296865d08520e8c23842678b4e099a486c6510cd2243463a493b992a1a42417c93b105e2b221d9c04f0765405616d8e309bcb19aca168de50bb9401e75c822f056e0c427fcc61118d93f9eac6893c9fc31b1492e4fc5a5a60ba27dbc2090b693ec642e884718d13ebe34b873b0f55280e26e8a028b6b1b1c43786f9107a1ebc89a85b49f4b19a48a74f9786564e8a7c9c40b093d3e162aa813506813dee0c281b88d47164c351461d85a2187225fc64b097d3de62f48e989ea70e948394b23912e0c063dc86a716460c020a1c13d0286068c2904f3f809e54bc1d94f3b80e209b45e94f399c624a326b8c0191ae13cce5e68393179d33565248acd01ee29ea40ad36f18e913c62419356813313c4409881526721e341df809b013206e23a1c3eb19aa1d0c6134f319b724c646cc4f2381aa0d5a78fc47f26bd3c660bd804702f13c1e026804902f93bfe32093f305fd3bf60a28da106213bee023808e944f38c41e64977a00e25da352c6a50d5a289a2dbc2090b6e0b8a77cc02b002e085a77bd19f0b953bd624886909de7194c6e54ef18d8e49b2777ceef22e608d48924eef847a090c87948a78726229a776c32302f116de96a85b69dd747148be82fb21493ba632993f693e3194c4f84ee788a237da771c06f27251c46382871106bd34d669a853d1a9d3b866118aef15a2137456e4c239dc2308c5644ee189d64782737c72306424a92735c6610945144e20e93050a25387e32f85cc82eb0c8c098929d050605d2175c2eb099e1c726c9c0d71b2535fe1c484170b1934861968e6a999b12ac1c984c4984b06fc0ae8729182530360d4855297e719840084b438cc22d0a5a8c0dd1a4128760618a1c969f0cb41988a8094670c841b149e188a241e499849cb818a387a4bbcf0719990dce22b93c081db3bb411f823901da3b9c0f38ee881db03b4052823914650ac62b89148844f0f4c3f540ed9dda2fcc7768b4f05723bfc4f08b4f05723bfc77689cb01da0dcc77940ed81da3bb4809897681db2d3c15c8eff05623bac03282b71dde0a6c776822716a23bd44948ef106d603b25a8ceff1dd601941b780ed8ba2121405f80ed16a208fc773934f1de20f6c1e0935b022a4d740c88ee08beb128c2fa84a7144f198494d4929880e24a250ec2a326b927be23b83d51afd25860c38a1c8bf7033451345f986ee25822fac4a30a62129a114c189273d03b60168c251de603b47718229090611f42fa8efa845308a460645f59dea1474987422984523bb405f8e6f1dc20adc777819113dd03b660680ed005608b2095c56f0a9d03b60158dfd1dde03b477e85e9184a3bcc77f84851cde3b840c580630bea03440168b511dda02fc75c932f1dd64d0417d812b0a0a4c3c77a90cb0aaa3bea076ce6f184a047430380ed057208a2076cc1312ce17ec35c80ec81d703a407585f8984b303477b85f70bde309277bc02d07a13b96987842d0a5a148a737cb510e5117e62f985f90d7d17d614d802b1b9a39ba2f8c5f10be939be774829f1dd93586200928c9a53179c7524c27817a0172129c2a904a530967768efd0d123bfa60dd4d1077d30461ea8dde8007031423b8002981b3f847744b519dda2d445f9c2391dd12fb69d8826697730ffc1e74b51815e2d3e6e681e71dce08fc7764a339b9a3ba2518c3ff0fd5289e2058e9e944b11d41b6842293df27bc77b82b11dd6019477682b91dfe0a6c3f48789015e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13845394d8d835202c2346ca0725de4f0a341c53d0d823634419868d0d0654b2804c53d09ca4022668c2cf19a1408617a91eaa03719a477a5017864a3df2591c331185614ec0918b229983330429d8545196d3fce1918fb9811614d40bd4fb182924e5a7bec723039228ca063c669018d07fe29a81fe9def4ec41324c7b906e210c63d4ef1814a128a51dc2d11949217e17a8e6e803f007c0be4101864604020e3c2db1e71066e35c86bd2549029e05380af0342066c42f81c708ca431a45fc8bf14753b8e046846a9d2b0c9477840138026415273bc01325a536fe00992d09b7b004c8cc49e38026278a692c0131b7d33360098ef6998b004c77141c78026071a57ec01315f9330e0098dbc8277004c09d4c778026467a4ddc01313752ff60098e9497d3004c6924b9780262fa259ac013172d0b5e00982d684fb004c13e4499802612624dbc0132bdd269e00995fa934b004c8ac4999802626da47bc0132679237e009935291b7004c73b47bb80261eea058c01301612336009924c8063004c01848c7909a211245fc0f714d922b61c98aa4914f21b495d957503f645a2450c65318ed218e843803290bf004c7ac81c68acf185c3288dca85c31984a9e41ff8646022c2c6817d082e2cd20fcc61b19f505061678150820319840458296818f194442f40ad8ca22cfa055c31d198a152a050c31d290d015e18e92fe80ab229ca908ccc80a73ec477a402390c63bd2010c01320c24a2412d92d0803f2ff40bf4013818e004c2b3805500a622b446681f90f465234010801f09a2405c104824311b618b4817401f8ace031c0fc87a3291a007c0098055295a43bc121862d22d50086009856700ae015487582090486236c316915e803f05042b38999117d004e06380210026159c10c81ff11be159c007802100260864109906b288a45bc00f805700aa008c4cc862d1fe63ef42eb90028047004c0078021015a159c10c821320d6028439088c70a62023c8b7944501da008c295842b0282007c0fd8055270e23dc4d389a5059e0894170843b1f71007e06380ad0ace136c39086c9001e02ac0508055003e004c010814104260864463831f03fe41ac29890a30202511404780ed1142406c45f948d19863df280dc5670026008410c862d03f138062558fe09baf0bd463f4dc18a6e53626c1d1d9228217648f64c7f8e460c849b449879bae448a4c1d29718fd24de19889d891d30894308891891c7380411c8e06918f004c0108213015a0c7c0078013004239646e0456785ea159c47484db229a238a2b3c8e91f6a21cc923805700aa014c4668567208a45048ec82e709aa1c722b3c8cd09c2231a17bd01b046a4082056d03d03f2159c0568d83130e07e481e88cd126e1ba431588df0592260a056c98703f240f43d188df05ee236c36f80ac85ef031c49b82f7059240f40ff88df1306233217bc98705ee07e28bdc477077d45b62828126a05b135481640ad815a02ac19f85d10cfe24dc304866b065a480a828d1f920a145a6191808b0cc20a62835c3230cbe250204ac09500b941a698d84f0a07b0bc44c34983815a015c029866b0cfe260a661c00f00ae008c00984130822125c2c185c5076926ce0c481b8933f1b34377499989ee031a4c3c0ad126e02ac02a8053067e0b248bd4983a07a46ac26891b6926f260c4c380550026008449b899f198621840634937a0d226644c38055136626d443a81fb0f4e55d449b5069a0d2261c02a8b46a0d3004c01086290432261ca40504f8c92199c34849af8b261b0c49e9591106d26562cc9168930f261c063498ba3f2413a4c3c9871316499c4cf498b930602b402b805500a61e8c27b89990cfe19ac4c5921b20d245b426a85d7132a48c24c3c983015a015c029898b130e267c3d1906b133219fc26684cf135d261e4c584e1130d41ae4c58983015a1e8c4cc867f0c2219ac02b8053132a4884268906a932b18b41c28994a0cb164c30485b28e07071438148d1809e23424b3c6bf061e40324a7c6bb0d661adc35e8601129e259a5f6c2b317d93cb687c86e92201239e1d291568b9718b4473862d0dd61abc2e54f0b8ca650a25a2c5a503ce1722229d33708a5232e5d28b44864f0c9c4654ccf8d0e1a3c8db4327864e053c0a48f0a9837186c667426b84d63cb2170d06501ee0b8246cc8d90012306a78bc06100ce3c5a31fc6690c7d4b5e18d8310a40310d421651a789a2133c8d351f9a402135426791f8a40347ec2689200a5ab133482152d38dea1afc968c4bd097600c2967d1ed0d16463a8c2c06500ce4612818d18b09a240c27d3cfa70aa90bf62cb866705f91a8e36382092ada1a8a966c04904314b2e36380f72345415603690549883018c62048b1899e13c2185c1a1061622c2960cca319b60e4467e52298146129a8f9c319062134c68f98d31228946be9148689235d08de0288236a57b019414e935c9e8b01940308f449c0b289c7028d02a09b1334267904ca573068c970802d1b8d4ade35986bb0bf94aae04586612b5d3ede3288fb68c3b082430d861ca54f194c44252a59e7218127dbc61b1f6d3f167e28348a53b0e4490f5299a806501a945c59125154a4631494cca51f168470f528b8712387a942c59718d14a0e1c481fb1c3d0cf615d833ca4f7192453e526d8ca24b42935c6511f6d278e5ff89e2a4cf) (ReplayFast.packedGroup 6 0x21ec4248875109a197c999832302420e5463441218c461b4c43a86c125da0b3c1d481d31c3e164443385a1024212b431c8cf30c2633c20e9c1d309df493440d41d38712048431186d310ea20144d890410c723382090c3a90cbe4ccc19192ed0c461b44297932b0daa21d43d387b926d20a4c09081d311a213bc9d580ef1dda04749cb44ef89de4a4461f84eb16392346976862326660ea4297832326564da432f82930da204840e986d510ea1ee4a6f80ef1dda04749cb881b229a0d6e3298c3683a70c8c148924b06b50486297865f183e0c8c9958121026a074ca6494cb11a236fc5fe435b86b626d29b4d3330a5e1bd432f86cb25360a4a1d4cb7d1035074e2978b8303a604d47258e1f07520e844cc8021027626dc12d81a9066635ca9b3d51b18ca501a9a1c0f72a1a1b4a999c623266649346e553338c461b5443a87a725da383440d8b138c92194c58952eda3da29f2971d2e314f918a6314859ea5bf443c11f918e9a5712249764c69a6be49343208c691a554aae391915897d72fac88351fd8c924d0a1bec65d06f9466e3288bac9c03335c96f4c7b95ce10745614c5395da184c5754c5198f6533a61fcc510c26314a61ec65319ed2c7661e8613187d2c5e20e88c6962b2c7458a84b3162d231e6ee88c71ff12c7625684ab1639143e26f8e008047008c28748658b2e199c432504f8a6a4aaa2d9c6190b651b3e32a86ce9f0719248cd437d86fa1732340c68110d93c4e1c68abc954b3c4c7c180ec91674ccc552437d86fa22ca6f7d5351bde148a750c829110901ce82780731d412a865508468a3ef47dc1f391fca6c719a457c48ad954e22b455651f587da0fcc8fa535f8cd253a291bc6f5290d39de00d802f00de39dc6fb4c2186620cb4610495d865a2572665d2371995489e32986511a01456637a9158867b0cf454f520b8a6e5182656c5530a45220e4418caca2ab028c1a05153a2a645527f7cfef0cf23bba78ac3e11e293f9691383f52415245e1128a489223244448b8fe4a44f482c1f583f12419029e0d480a6a417482c1f383ed244d332e653849119952aae12291b2954b2a942488aaa9e430c9c11a8f20a667124c2478aba933f1c844cf49ab93564cca2ead35f0baa175c8ef535fa276174c8a3515387e20fac8a95357a2760f7c89f5353844a3c82905d20f07e6482a9a4cdfd06c544c689882350472440288fd11f07be44728aad15507ce458a31ec5c30c794ca605b9328a00b0f848025345a2b60f7c8b153438caa299299fc5eb1e7139367268239267b45541ed915aa677029499d52f3a4524bcc253533b815e073a229c453299d487601b803501d9474605e81bc8d3b1a741f983e723a124ee334893aa35b46b490e94aa999f333c91891b50d16489a999d33323994ba63139434a53b165494e44bf8d8612fa69fc0cd0949348e29e82d89993349c26e8d429963348c65e8cb109ba3322691cd232966137c69f4d23a5d2348a999c3db23b121be1c88b3d29891a768f383ed239516ce362886f107a0e442d9869d27994cae37a852f13d54c8eac986d4a64304cc0185053a2d226e48298b4303d2330c33a9538a637139475a5319960203dc5c55315866250b2264c69d09914c3624886531dea143c81c86971c8a0a8c0c4932a83ff501c82080ef03fd4c1e5be8dca9e1719a47854aa19d4a103239cc64910650a4e31187390daa21cc92382928e7345345508a7d0c461b4c43987b110ea1e9c1968738a5ff0824aba52ef8d8221b2971c6491d694b8657592dd89222afa902c5c320a51ce6aba8739046648125aec2c516b9499e2058634a3db192440d5175a9ae2a52862c2392189439611c9186966b414c59a8b42967308241038b38a0cb19ac8f6412d822e1ca4072812c9893291caa28a9c826f02d46244025804a04da4f2c6c713c90086a13802081431bdc05048638a6a218a381c31f0e05417e05a905e96e319245b846138c92184a4d2cc2513493c5e39190e49b8b194483240578a5e015a5c1c02d170530962d19266982f018c78b4bed86122fb2111c483044505ae0b58c2497fb305c5fe486b8e3e21aa671c6491b8931260208ce2870b00dc624426f8c4e09ba16cc61b070905d616c81749417030c50549cb8312272a6f4c6511bd1352eafb8d4a8c27184c6e5413ba2ea04ea0cdc6b103350a4e368825d12b60a4a96cc391071e2ad28d7c4db0b1e3b82667cccf235d4ade0e48533180e037481b41ff871207fa891c94b125d41be382870905213e564d484052111075607b81d49f0f1a248e34d33865a2a724ddc6bd0d66517c95b49a79a66448a4a7c131006104de18d802d002e26ec4d38259026e02c2355c6ab129d3c867c38f951e4241ba69acd350a76536a969c4ad281119de33b8446a5a3032c14a52c58f4a1ec495652b5864627aa952c0dd218d499e1d19156a4c31f7c148524d8ca64982901c5a128ee0ddc9bd473d8e7a56525bdc6550ca62dea8fcc5330e464ad28f5c65f25352ece32486551765278e32f89e29b630294252434f869e36c28dbd2c5094946ae9a484a6a33f029404751999d4a11aa19eca4903662baa0d0c1a1067945be326841d2ae5457e07b8fe0a2b314ac38a4217805e006c10b5123ab3e3532877d30b112d43ae2a981a30a4d415614892cd052940f62768a6ca05f15549fd44e194e2)) (q (ReplayFast.packedGroup 6 0xeb260fc0bd1b451e463c88c1f094532e6b058af28517003c1458214996f170c1d64cb58bd239f217bc2f72261262e826898a995313346544b0f8a7a2c3caca4ca987ae342c3f0881709e5327628e842a96cf0db421d8f1f16ce01e2632c4f7092e44d262fc4dd14ed30be361937c97c301946f84bd1a00a4d125b5c78b2682035c0938b0d8a0a15324d6d115232a09cc7ad494b8caa457a42ec6cd2a611cbe32a872e8f27096412d92eb04fa2cd23c8c1c90a663c5c8448f590aaa4f2c16b8135019640da3b9c6cd27511c76174894b0e390ae616182052b690aae2d086270d9a4dec15582b9251a541226cc4d91f2d03ae0758bd08ebb07ec61f45fd8c220b1411287931b6510ce1988efe81d721744d6875d16d603ac65e80110bf903ae299843318be07245b58721064203ac65d866b0ee632e43638cbd0b2e1e446179293193a45bc65a8a2901de373a3c8c2d10f2231949fa475d935a21740758cbb0cd61dcc65c8b0d20d61bdc33c8c2f06621d72586c43318be26b439087731972217431c8cb501d632ec33586cb196e33042a68b0d193a55ac65e4b0d8e42260433c8eda935b03ac65d8cbf0c2632f242ec85d1951247e3298b9e90bb2c340758cbb01ee373c65e47918c9e092c5f093aa886732f432480eb1976199c363861108651dce10480eb19761a4e11288b881d703ac65c8fb717a117f661785b1858a1dca075c0eb16d6195425b8bd081d703ac3138cbf1f6a21d43d385b103f655d45e845b181d6189c65f8fb510ea1e9c0908bd1195238348b48b0c81d7197c2d080eb1796171c5ff81fb17a221fc65f86cd04ae480a2cec2c92b6903ae8d48c5f197a2f44075859d058a2dac2d88cfb197116c62fe8cbf0b4219245e886d510ea201466881211c3e45a41c48ca90b622c322fec65f0e421b34a82862702d239a4375459d81d632f43248bd10bfa19a42ce8693197e216c366883929ea32e42d093b48bfb03ac8d48c5f17a2087c75c82cf197a1924334859d22461a4c65f83250662216c42e8c2f10721e9c3c891f329ea36cc12386bb19722dac0fd93c881d746a462f8cbd17a226b430386230c3632fc65c86c90e421b342d095050dd617f4167821f1d72003c8918325066230bc18c917123e603ac0f889bb2692029448f928d1cd227ac00d92e71999448e89182e8a35332f432482c917a21b1cadf459d8c92188c2ce4773840a09e43b98b5ea0cf133426a9066a23f0f7c8964b6185922d8286fd11f07e2437a5b0c2c516c144be108820f006144b690e805c9ec744b41228f62a25b46a411e912e96b344dc11e91c48d572d64122823d225917c615c822f0be217a435553cd80ce11f49ae45bf8b7e40725e3c61b18912ce659c8bc7040a2d829e5c72114654f263138bca97df2e1c1028beea78f0044131446f80d201bc2374eb7879a3ada5dbc011176d435e1f690d68d031944340468d85921a324f8c4ab09be27c264cc0f719314f0e10288dca4a71974a5b51f78e4646ca0e3c1c7251946ce3659252a1c3299c1258a929b9f3fe487091788bbf182c2c985de851b01246e78b55051a49e28d3c5e7079d42fe05c92bca0a311d421b8890918b1da499c84d509062314118503b807601740f280bd217d07b666b81eca06b40d48d942f3889a0bca529c2c50592294a81ad1a72076133481a42f785ee27dc11f823929810bde4fb84d105ed41368269050a3eb47d48fb4b5d85922d7286bc3e321ad0a3e75c828ea4a719749294bfd97fa44229d9c52f1959305660a8a66a76344ec24191429bb7376ca2353ad8cd633529d4c6270dd94e7e31686eca7332ffc018821113494c6e32f85a5041e173271cd31b1c72139434292aea7271bd429682e0a71b14dc9584d4999a635246968bd91a0901ce369887b0e7601ca9c5c53726254e0632a86110cd64e029c3c65527034f44397537f8a7a2712354c6a90796171a4e2c561138a527a3d0c5350f414df636286c717dd4dc669680f7166535fe4868d7f19c5378e29e954d1bc64dc25a4c20916913e2e2b48e9d0ac12f6e1038209149d0c9e7c583271f363dba40ac39117b51c6e334871b0c3220529bcc66b173d16ce32885b2a6eb124c8c150efa1de5652960c66b0e7911c63f593bb08e1123624684d6a2ab16a4960839322a94dce32c95e89bb7376c66a4b6d84b6430a422cb6d14f9176e42288970bb5021e29a808729694dbe29a8087292537f66fe89b4a20f461c11f9106a6db54e419d536988be4b2600791f886971ab41a54bf5805e4b2250cd3ab18ca28621c5c38b193d0a2e1458bf4a667085461f4b0196024d0c5c5532b8d8635f2976c53d2071496e6688c3ea49b03dc68642eba48e1ec4175524b84664ab232bc657028133fe81c8cfea2ab0e3c65750859cca10322edd49f099a176a81ed03d14e13bb655e8acb071a2ab2456d2d91159338630590848447064c1114c698ca6507a4b3d39d12cd029e38280a68c3b194430e4a69828e29a2629c24924b52ec60bf80dd176130fe31181212016372a60fc0a5183d30de3f28552983f45541b14bfd87b6442a13fc2c504fd2c7619082f506bd234619092368c730c8c99543958c92194c560435b9f5a08fc7e841d38c920d6a090c4ef26660a4c1d4865f0d96003c8fc81210da213ac629929112c504861d481d31c3e16842c886230da6) (q (ReplayFast.packedGroup 6 0x1de05980cb1e6a033485c83b1227200d41f58c27136a1d043a5912b014a09f4841814b20be01dc89382691d5109f63a0874b0e7e0ec489c912b0546032c79a803500c2033485c80b304fa282c3f49137030a408c07186fb087644f428e8c872446051c82f830d224d1bee03d807904da051c9ca912684fb028c052809f090a120489d913d28aa147413e9274876344ac15180cb1e6a00d403080cd217202cc67c913b090a0ec48a083e1184e1cfc3f481852046028c39443b199f244ec242912b0546032c79a8061019a42e405984050df64cbc3a589b5042f014401a922f0b860ec410b826900f610d465b46fb819a42e42d3c183030a167684183b3a68e408a1d8c3b1076610d47fb8fb284af2d1412b458d959206cc51f45838d8625e22bbc789017e157c7dd45038b2a022c80c84891afd13e636587a089331c843168d7488df08242ce4445a6362ffc31694ca88831b3427f41ef801e46cc32f86cb0e2a03841788c2503de16842e3845d251a13ec7f5441d8d9a1baa178c8bf154d07be0708cd5275e199c00791b305e219e4ac281ee85e3038400791b3275e3354333867919aa07bc22286e1105e184491841ef92c6140c93286232461075e32f80e1299a07bc0eb92610cf24eb477741d797961abc18f865f299a1ae400786cb03ad07be07081050cbe53340f7831f24c23fbc3128fad046a3f020f7c6cb0cbe003c5e594cd0d5e1ae40ebcd1505de22f2080d26519aa2dc49d740e18d9641cc0eb8ec306463ee406e80e127720402070c0e10df6075c76183231f720374035808b0d9645a489783a30b4e1634a2b830f2a324d42070c1d71d860c8c7dc80dd00d603843578c79137210744d28e1f0db20e8c018825b03de3a041498b4d05e22faa20ec9b903ae3b0c1918fb901ba01ac045912f0746169c2c6841d2a320cea20ec1d71d860c8c7dc80dd00d644bc61286d90116169c4dc80e1025e1e4c39241d7811614d4191865f0d9610740eb802f005a006c2d38b350b061bdc24c41d7883a0c8c32f86cb03ae003c2c141d78116197ca05841d0a6a11bc191865f0d96075c91b85770cea44bc14c441d81c2107429a808b06461b2c220872522fe260431c8dc725d600b424cc107003d110620e88a7184a110220ecb43019a1072220c53509f21264220930e914f18b4a84920522d11266897916888831bf433a40e1811614d41918499088245a4108820f0b86163445381c5037e02c44dc825912ee05f4070802d020d03861918535011612648b48211041e11042e1858d114e06fc4dc81c5016209644bb817d039200c482780e1195925de9b685a72641229e8b483231d862fc47dc44418932022c32f844124111266037809f12b21072220cc2506464e642208ec301ba3ee2220c1bf038a022c6129399256e08445ff841d261e36fc09993b2883b2d0c2c683a5094d0c4676d831118324dc4afc43119be231644bb801118320c446b586510d8625dc6b28df118b2229c6828441092235bc8128b0900e210746ad8d2d00ae03bc42f444186223d5c6b5431192ee35945998d05092212646f88c5900220c4412d82491cfa35bc3248a2d10da201c2208d5b0a5e04d47258b831c3e26646a4444191161fdc20e844125164bc2599cdf118b225dc00888a79cfa35bc32488a71831126660c81fb1cfa35bc3249326862337c462c8977002239f46b7864918320c4480781008623126460c8b331ade192464b8e9506212cce24c82c9192d0c464bb8d051be231640088e7d1ade19246b2831d06220c5460c86bb026a4f9c37c8d5b0fee1ebcaba841d2506215a4bbcc1912ee12641968c9692ef126464b86c70a6637c462c831d1666356c09a88ab176a25dc6828653188e06b478c80210d8e31aa599c9771a0a35bc20e863e92ef1b1c24c8c9711562ed476d86c7188e1be40d687af1d864ffc8b4490d8caa4f0a180c53b02460c0242fc6c52849126660c849916660b3c76d8ccc89333bfc6e784991efa35946f88c5904b226e4682831f062a04d46ad956b1add126677f8df118b2373c18f86790932028c09781bf1efa35947dc8d05094a124463a44999dfe35bc42f84990d7a24346b28977082e3f9a24cc90d1dfe37c462c8dcf063e28b41888313193e096c0988d5b0932341420e8cbf0e4625da24cc66109324dbc59a4cbf9dfe37c462c8c9f1ab6373c18f8313023a2434516841d0a2625dc29b81c9119a4fea486ceff19a624347be8d652452124c33d8c759b9e37c462c8eff025e45c43ef8f7d1aca51a435e8c7522ce47fc1739063034e4a24915853b1ab524366b78cd3200a373c4bb81c9121a32fc76149779dfe37c462c8d6521aa356c64f81350d7a4eca486ccd31a0a123c6f88c590dee373c18f87230a6627ac6b5897722aa2432802ceff1be231646e78a2d082e02ac6b78d5b083a34145a1848904fa359431286490a76582a77fc3251ade31d43248efe9fcf37c462c8dcf145a152c6ad956b1a0a3d6e24c8b429dff306436392e49db719246b74df198321b1c6b786491be109fe32a827e9cfb1b1c60c44c99016132213fcdb3040a1eac3b2827e9be30cc463a92e49b9f2ed46b7864f096e3062668c6c710d922860d688a0999b05446964cbf9ade03bc3918533199a32fc6b54ccd983216541048fe7183132fe00792b4997b1924b054cbb8896) (ReplayFast.packedGroup 6 0x1dc059903b00761cfc3a28a0d085e1e3c089c1b92256155c1a29275226e1414089812701ae408a040c147019a44e4041809f217207ac35d86b30d7a088403b913f01660294714903b1c061cc479a868f00fe0204895896728aa449c89e8475257907ae0c38185226e044c8114093829e024a067cc0f2105033604f90b9019e012c04189b5168e07ac9a5409f813e44e4052912b0146236c79a8077227e03341108374813f027c052912b0146236c79a80830d661af41108077227e02cc7148e2b087a109c8418e0311e2053413482731f66439c06f804d1b7a36241b485a92951109e05180a511b63cd403b913f087a44ac110842711e1169e28285a6884f020c35d86b30d7a0294714826904da109a2d3cdbb2279109e4b391268193157c6d78c26810701dc89f912b0b4e01dc89f8427227611dc06e8f350106450406490b9225608843808c27000215dc9c791368aef061c50585768e0301dc89f80dd1e6a020c8a080c92172157c89580b30e8a1e3c9c78961226d109e213913900ee0ad689f912b06ee4a341fe82b4884f020c8a080dd1e6a032485c8077227e157c895822107121a3c81d874710021a2c8289147227a0dfc3f583d10bce105206ec0dd014a44ac110842711e10dd6478826904e609b4873912700a23c042e183748bcb11d489e40dd886a1792049c0dd1f65020e0418093019e1c0485c45e580ee179489f40cf80ee06b4067410da1063fd489e4083821a44ac3479139009626d41229145081232dc041863c8d1f44ac03b913f227611dc05980a51c9e174434585e18cf6451a29fd14503371a3c895410da25601dc89f8e2b1c520ad4201933f079d024e03b913f1c5238ac8a180930ab24504895810d22760dd420191a7079e066c2f0437580ee44fc15ac68f2289043603b913f2286124405180a500ee44fc2ae90b911b63cd4895810d04d209cc13690e7224e0ad42d3410d8146029403b913f0aba42e446d8f35006a44ac2ac914108f2088405988710e9a4d6c91789b5057e043429f8c11078a44e42e885c3081218c2049d14301260dd479a45f9a7c2408a1bac077227e11e411080b306ea1ff424a84350bcb10e421e85f922790dd611082878e623dfa049c3752276450c03b913f22560a1c04985a78d16451a049d143227a032485c8189225601dc89f80a50b4e449c14e8ed70125169e05289b505063aa2143c0c9217206248958077227e11e411080b31c520a1c24a868f0d1610d48a291470bca449c95e87a126b6169a2f2d451085a05142f28e768f430dac2fcd5812271169e03b913f22561a2c8a388790ba2519a143c0c9217201dc89f822101661ff49ad8793225601dc89f82a3053a451c89385a7085a415c0178369050e3e3443c85d11df9169e895829d224e0a8c8a38083056a26d21bad14306ea17e489e85a722551bee0a590828bf301dc89f84790df61ff43fd87d71bf244ac151829d168e451c1108077227e181c2fc9139007610dc1b68a25073208fc62846fb844201dc89f80b3092a10dc89c912b05461bea1bac077227e450c1ba8f35019244ac3d0868b0d1e169c8a39145227a17e482891388f4342e403b913f044202cc3c9c7fd0ff21cc44e5800100b9169e03b913f0d161a3c8a38d2922890dd603b913f228611e411080b300c2169c81181930fd20dd43fc87c3092a10d421e8439227244f495185050a92133c3a8ce692281169e03b913f228611e4059912b0b4e3104392d34721051bee34791470bf245122d3c22100ee44fc05987f9092a1a2c917843d228e17e489c442784d209cc13690e71d52449a110c077227e0f4c110914107630f941ee913905034eec89d422184420a047349138850301dc1f3913e844301dc9ab42178b4e4cba066c4350872560489e407b8b86370a03bc0b31c5238ac06580cd22563cd485c8061006a01dc8a3807b047e017487383d30df60fd49178e61044244ec4fa82170b860a043a5912719760a7489e847d265d088603b91472256032c79a807b245e00d4059805d07a6469a03dc077228e033485c80cb1e6a44ac05980a50e7e1d04398874b07621bec1108fb30e4a01ec67c913907da36b48a2407b87a600d4030913b13ea4ec41f1804f141642fc8a29137224e01ec873803f084e10d40a3814b25524e54841407b996e170c21a8f0104d201ea392c3f5228200d42b78725227627d41f1804f228a3e4c21a803f00f6439c134826d0b863c04893472587ea45041e98e692272469c1f6914487eb0fac1fa83e1227245142fc913a8df704ac8a083eb07c244e4243ccf9227503760a3814b210603747a743b1a256032c79a8077228e1d043a5827d1c4e2d1c24486071dd109f6478803f04d209b413e90e684431d043a5814f0442319c82f90e704d209f615a9126825706240c3914313f244da03bc0cb1e6a00d405983b100ee27d402e807722761214243914322560a8c0658f3500c2033485c80b30e7e09f43f48183210501de03b9141090e450c1d891392256032c79a80a307fe4a3409587eb06d2141489e8481087610842868751058a395a243c0cd217206240658f35090e44ac151807722820ec489c90ff0e6209148a2840b1efe27d44da8d610fd644f472a826925cd01de1d8913922560a8c0658f35006a018406690b901660fac613873f00ee450c24381890fd1)))) (q (q (ReplayFast.packedGroup 6 0x140a3855720ba1e343c587310e963dfc03c83d3086a30e2020c03f2272051c00281590382072484185f9031601042ba858122864504458876b2682416c282850b24de44f2020c0b500c244fc0209145009a011c23b8475227644f41fe87ea809b44fc05a87490e7e4d847bf913d07a61fac9ab4047831610bc3f4935905360cbc17c8337226d01060c5803507e602cc7bf843508721cfc89e842f1fc6416a01fc0b5000a00fc8a08047204601041c481470aae01dc701913f0b0242e47bd878d0f161cc43a58f7f1bce01e44fa9145086a4eda023c03f228200140a3855701b6046c8a18e03227e160485c818903721e3439880811efd00fe01f9023008e420c002855707d63dfc3a2878f20ba4f8485c4047876600fe0208147000a155c01f84d1099e44ec8a1804702b242e47bd878b0e9601e421a843b28aa44f2023c041071201c40a380050aae420c0c580d7008e10d403c87490e9e10bc3c781271ef6141485c8575254211aa023d08301ae062c0028041028e155c02380790e921d3c217878f024e3dec282872d2171011e63f804100e2051c7148e27087a10ec89f913d0aea15cc95187eb2172431c05083d3111a3e6c5a788aa807f00140208147008e1f843a7803f00f244ec21a843b227a4a8c282804d2106062c6c9404d828e51540ac91430e8642e2023c147000a155c94b878f09e23dec8418159217100fe1b583d70082155c6838d0b07860efc89f91430ba2026c2428575228e42e46ea912b04da05148934005827e0f4c002804f2272011c01f8147009a10d42288f35008202ce7bf80b51be9013606f8004807f011c0028077007e114477d403f827e3cd4002803f027e0f4c0028077094a10d447882691c1100fe1e98f351efe1d043a5807721ce129421a803f2255011e002813f0192036c0239141081602cc02681028167013c89c803b227a04fc1e9814701663cd47bf80b5087637d2059c047228244f4002813f07fe44ec23e840b228a013c89c8167217202f43088e4e808f2d1c064804f227244f41b68005027e0f4c200913b08fa011c79a8f7f087602cc39f84cd0fa2450c21081a71c69011e89e813f000a100489d847d009e44e403b80c90076019c1e98069008e051c0b3815f2172420c05e8c270e86060c39f91430fd2069c088c29b0161011e0239281019344f40279139000a04fc1e9807720462d1c2058401228244ec268803b019202cc6818f350fc21f8c77d92970e8e10d42788c271c0a420c85c8505032e2d42026c04d1179037601d801d00ee02f40c28f9b1bce1cfc21787e913f20a6c89b80b10652068c9ac90828193013c89c803b027e0f4c0a381371e6a059c0af90b9210641a4613404f800a04fc20283f90c6e44ec8a0902309a2037406f4005a27e00140f591410abe42e40e786fd228500160e791430dfa0012006d3390ed20efc0068110800b44fc85c81cf2286032489c804f03d6450409f83d3044200140fa8f34800b031403b80692bb63bec21a8457227a019c23a84950ffa1fec3988df9184e363c00290e708460a0ca1b912b0f7615dc89b4221a27e42e40e79143019244e40f59141027e0f4c0a3810d1e6a057c84181831b7208845b59022821b031401a8f7f0e821d143a5878f00f24d8482e84350219073e0e790230443036c06489752271073e0f59141099e073c89f41f5a42a1bec5224119831203143ff87930f1e05dc8e840c983d6450489f80c92286156423c8119217207943a18747028e20041398890823303248a181eb228244fc08c9023099e073e2ac8ad4823301dc0cc8118819301dc06490b9033a44fc08cc1f5039d032608c8185227e07ac8a080c5027e0f4c01d9213019107ae89f822103d60412139c077086a10f477d8f3483d709cc89c90b9027e0f4c0a38e031e6a057c8418063030607aa139c13f04bf10245a34221a27e04fc1e98077044244e402783fb2276097c39a81032502450c068902309aa260c118425fa27e03040a3816702b23cd484180351efe1cfc3a0842f0e9601e49b08435227a25d431b80d12046062c7f18126844304140fac14702ce380c79a41eb818a00ec0f28a0d0e7e1d143c781b909161fa40bbc2c12255052e16792c522f104fe27d882f22810376230844b1e6a037489e411383ca1d1c4009051022504669f4902282271fac89e40e983ca10dc1b694a30e81037e03b84a481bb0f8405940cd87c21344059c1191efd027e0608e291c56027c1a89137054e449c5a389b50b86489204fc07708ce26d2049c7572045020e0bb90228103036c4ba9139006a0f4c4fa87eb251a4d1c89e88952106051c5b3407781ba3cd489580812286027c85c8077227e02cc049912701060a0c4da40938312157423c90c90f1e3eea041d12b0102450c04f90b9031201dc89f855d08f2020c35d86b30d7a02cc0528e2903ea097c4b38309210644dc03183451f1d0206041822100ee02cc04f90b903d6033489c903b00761cfc3a2842f0f1e03a4841808102262832040c0931e6a027c85c80e9210605247d9808301be02043a940e9819a44e41108077013e40ec39f87d10102020c89f80a301d204fc85e85a68127033489c822100ee027c81d873f0fa2020485c8083227e028c0a58093210644f4074813f0a0a36ea040c0812106051c06691390106027c85c81eb0442) (q (ReplayFast.packedGroup 6 0x44fc8a080791e6a059c8a1851d28ca44e401f8fb30302408c0698d990ebe4ce4683897d227506060b391430237038c08d4167882e026489f80c10141026603c8f3500ee114404c81470ec1026603b80791e6a11443b080791e6a059c8a184512282056c85c842d0ab600fc7d9836906f20dfc89c913b09860f5c266809882cf14747734079a28200fc7d9807700e200f403c90b9016e053c0ca80812286059c841851d034649bc57e91390986060481190b30aae27320c0c51d190e07d4911831d1ca236c20b3c079217206548a1803f1f66053c040914101aa060c0b881a702b21d8c6cc818122721e2c937934122d905663c681c080f3450401f8fb3016a089c89d83e11efe0564841814d1e4601e404081672271056620b815922861474938841702b2450c28e9141044e44ec1f080b5227e02040a38c87250e06648114227882e05648a1822712fa420a113c37f007e3ecc0a68227057d09f63f89142833300fc7d985570332450c128c51d2a7242f20ccc4d101a611dc0c988c518521fe4409849509e618347794195882e056605a80a1a28244f401f8fb3006e028489f83f10ab211e402e873f0e8e4ce44008495086a056489c8d0b2a9644ea0acd141014244fc2ac83f108f200fc7d9803700ba1d1c4008495086a1cfc3b48d0f20461d1440b806f00ee518c282811301620a6c620908301c605641d694cb0fd6330c89d8121099a13ca0acd141227e0fc401f8fb3006e017439f88252672156423c81592276104c266860722f60f142a48371032a3792089c03f1f6606640cf80cf217102868a080770142129401f8fb3006e01dc7148e2b086a1144226844b089e3cd489c83eb00ba02cc3a08147029e05343a590b9210647541a8912b226e09f438b914681930fac2618aa6814301dc0508929168d02862ab9141007e3ecc01b913907d6130c02e873f0e8a4ce440b8d0b09ea44ec1bf8d610c464512040c03f1f660b04183913f007e3ecc01e8081228202841bc80c90166223421a8269022626d40288251075e170c2094113807e3ecc01e913f0102450405080c9022602ca064c3dd044e44ea050c081228244fc01f8fb3007a44f421c83f101650206183913f007e3ecc01e8081227a10e405080b28103136c183913f017600fc7d9803d00e20ad489d9357223e02cc39f87410ed210bc98b80fd010242e424880c9228608c404940c9807e02ec03882b52276447c3a3880108ee0de42b880c9139a0aea040d13f007e3ecc01e80b3087e0c1c1c4828d0102450c2ab89cd2b4233ac8414307a27e380c89c4103820613ea160c0d301aa167215fc03f1f6600f47bf80b3086a4a8c64e82bb8a0a01e484142b587f61faa110c581044242e2153c44b03d638b485c428d807e3ecc0a7855d010101e601f8fb3029a035439f8741085e1d2c03c8126850700fc7d99083029a02d403b91391c063c8c89f914104db16042524079807e3ecc0a68077031a44dc47b807883eb5444183922283d707ac89d803f1f6602f40fa873f0e8a1e3c1368147029e3cd450a91030a3a27d48a18273918a0eca136c077094a08862ab856f037206248a141f5817a00fc7d9803700ee01741e984a283d700fc7d9908301aa05240c18037017a07ac3c6878b0e624d0402e812702ce27d20f5d13b017a00fc7d980372106060c0a484db0912105c03b81b90aae12841e9840500ba303c89c873f0e6248fc99c8769038213c46ef9023034e4ec20c0c03f1f6605240c09140839f3fdc79a41c1a25600fc7d980d503061ddc093850500ee2bf40cd914703824a8489d41c18306018c2428a1c83370aec8958161226d060601f8fb3030636e489f80bd1e4644e467c926f227614141f08c0e82e3060c01f8fb301aa408c05e83851e461ddc89c812702cf1414937416181861db20afc4d50765040e15a810282b30ff429f4145807e3ecc0d3819d0346408c85c908302923dea081c557227e44e4081810d227a04fe3f58403228a066c89f413783ca04343a3913d10022244089c4352a9504360f2818120a1040e89c913f0aae07940898747082a2004828913d06fe3a942f3914708f64804448403b8076309a064c42b28ca10d479a80bb092901061fe8851228900fe08280050aae051c01f8f3502ce057c85c90830306010489c80c9227e03140dc80db8f1a1cc40f240d78a0a4a82064c041227200fc79a81672172057c841818302e200140a3855700ee38a4715803b017a06e43c6873100ba0f4c1f59141094611943cd4041807e3cd40b390b902be420c0c18147000a010467c8557017a06e43c7947f16b611847148e2b05060a34895912727624322020c03f1e6a059c85c815f2106060c0318147000a155c89f80c5008244ec23b8da3057e44aa020c03f1e6a059c85c815f2106060c0028557028e44fc06281b90f1a1cc40b8853300ee38ac0208d8f21ce119ca938b4707fa384a026c43508ae179424a4041a27e0fcc8a28d7928fd00fe00281470aae00fc89c80412172013489f808101430f4c9dd9356810302d47bf810d0e8a450c3c789b2809b01348418161008242e401f9139000a38a47158081228210143cd845f075a17042e288bc810302d40a3855700ee33e489d83e11efe1d043a2874b0f1e06e40c391371a4a01e6893804fa0be44aa026c041217200d405a803f2272) (ReplayFast.packedGroup 6 0x33e489c4013a286020c02c913d001611f489d8481228e00f48a0803f1f6600dc61387450f1e1d043ea873f0f2e026c03b84c306da0e5c21a843b0836106479a8c0f00d2420c0d180130162449c0cd912b028e0774ab090e6807b45041e993bb22720fa405d400b807a451c041914107ea002a05dd1a72289002e0059137030e016489e8067007e3ecc01b80bd01b6034205ac7d90ecd00f60059137030e016489e8067007e3ecc15780b51e6a00f405b80d1017644e4041914107a60f8414040b5817644e4041914300ee38a471580d707a602d489f8b5b2206118406740d7801644dc157818700b244f4033803f1f6600dc05e80d1a602309a067c3231cd649e4250404d828e013473240bb801644dc15781870106450402c913d00ce00ea027c43b118100ee1f580bd260200ea005c0832282450c02c913d007e3ecc03b81a911be449c0059139008a130c1b683eb017a00ec3a087310faa0e5c21d8f3500d21eec8a38be103060614841811b2045002e05d80832282002c1f08486801700fc7d98037228606a403b80bb11be449c61387410e96002c79a814f009d002e3a093170e7e1e5c39880bd007e3ecc01b81a900ee237c893832500b244f40348b5b22061eec6c68269028e451ca1b829b2256094c5f0825503ba002c0c18da88177450c03b913f01023cd403487bb228e1a2c89540b5a2820f4c1d84083a286020c05d9357228602d403b8d9e8177450c05a803f1f6601dc05d8037017a01743a0874b019e15bc250843508c2073a067c03f1f66450c01b80bd00ba1cfc2178059227a020c89d847d00ce020479a80d1204606143f480cf034606a48419137065e1e62068d14301023cd4041913b007e3ecc01b80bd00ba1cfc0d380cf03061c92067c06900b244f423e806700ee04443f44081807e3ecc0a78080817701dc06780b50176129a067c059227a020c89d847d06de02d489c80bb019e03441e08067227e031410b85d1053619bc2f040d1816a016489e808322760dbc23e87dd26b61ff406785570ade44fc06284370929033e6fc8059227a01dc049913f094210d45868420812737e404940b584be02d412f80bba272016489e85570ade043489f40b587a6016489e8083227611f4033803f1f6601dc89c80b50816451405e8de7003a1cfc09587e9053602c40d181a72106408c0a480dc816b44e402c913d227e079439f87d101272c346dd408380b244f403b8e6922720db4041913f018a10dc04983d308064514059c61b29510266875854c812701dc08180838ade384202cc03f1f66016404190b901263cd40a780811462024c79a8083217200fc7d9814f0102026489c804500b207ac21a89f50165024e0498451227e020c85c80bb2286157423c80c5086a02d408c8494817702ec89d8083217200fc7d987eb12fa0f4c84180d7181d02ee04190b90126114489f8435007e3ecc04c91391c4e033c841806301aa060c0a480d1017601bc03b829b016206a489b80db854244aa068c3d508ee0dac06280450fd24d74413875f0fa64d6c07d839913de080c34040cf8176068c28e85548177024c228913f013244e41ea8477010642e40628435007e3ecc8a180bb031215740dc849502921ff4841935b02be3042049c0d1012644fc04190b9007e3ecc05a80db22764a8ca2a8505019d036e049913f08ee026489c836b016a034429b80832172031401f8fb3008a105c71381e51c9e1cfc99c842f1822036c2ab89cd2106018c06a81830292223c09387990e4e48f425982d10b364afa06dc093227e026489c81e50e8a1e3c23b80d1010642e4062806f007e3ecc03b814501620a6c06d90830a3a37da06dc0630306052460f40d1810642e4049913f018a026489c803f1f66450c23c81890aba02ec0dc814921060f9c0f2873f01a209cc89d40d1a27e026409b91388177026406d9138816b026489c83d307aa1fac89d4093810642e402c8a3103d5020e02c8077016a3cd4041845104d9020e02c913f010604fc89d4083812611dc02c8083013244e40f2873f0ed21cc406080770462450c2b889cd198a420c14d806303164d72041c03f1f6603440698082816b026405a83d30fd627d205ac03f01323ecc05a9083029a44e402280b3086a0a0a05ac06100b200fc7d98e492046034c1589143032602ec5f4829b02b244ec9d884d5016a37aa0acca3100b102ee02c8e4920460ac48a1803f1f66034c04c9139227e02ec89d87eb08062d1a05dc3d508ee028611884d50ee21f8c6ef409980b200fc7d980991e6a0ad489d80a1227e020405d814f029a42e48419357225a1cfc7249023118a0ac48a140a180b20ad420282a68133115cac0405980b2450c20b80a100f302fc8954059807e3ecc04c908301aa01e479a914100ee38a4715815908a2115c22c845b227e44e402c808b01820d5c0a490b9033a073202cc03f00f23cd40ac8457227201dc7d980992106035421a8451227e05c404681472282366402c874503c905c601f8fb32282130c02283e50092439c0f287410faa4c5c1ce8209203d056683c9581227200fc7d980992106035403c8f35228201dc04781471b321d7c2178159217237dc5c18505024e062c0414159807e3ecc8a08099210603546cc876303063cc489f8159034e05c20b3c575094902660b391430132051c12840998132))) (q (ReplayFast.packedGroup 6 0x197c03bc1691d7609bc028938880bb05a402cc3fb04dd013e0919396809b195425b40378b2e19cc01b404b840e2d02023ca61040a29e2020c5b5108900fe3248655175100f670d803b847e39e201bc64f04960b4c219401d9f4208fc7e3400d801a091411f9124801b46ec12191048017002c006801d008244e200ec01d2282002c1e9803f1f6600dc0068059227a130c074913f08022d1a00ec00b07a6003402c913d07fe100c1fd913f228a44e4060843706da02ca005c00b217200ec89f801d007a09f200ec03b227e007489c800b217201dc1f58e9f228100f601f8fb3007a01e45c0403d81d6016489e847f007a007489c836d0e7e1f442a28420807b00ec89f8077183900ee02c913d003a44e40f2810d0e7e1d042ab87d1012636ec29d9142803b4eec006c00b21721d5c0064013861a2e3a006d0232276016489e803f1f6600dc0068013003a340a009d13b001642e49ab83e107c645042fd9144801b00ec00690232276002c85c84d509a2450c8a0801307a61fc49ab4013801642e42b8819d007e3ecc01b8059227a44ec009913f0182017439f87d11c6a289a009d13b001642e402c913d24e2004c2828461144e3cd414387ec807700fc7d9902301a6016489e913b08fa002c85c913913ea028401d914309a206748a085710aa5004e00590b90ae2037a006c03f1f66408c0698059227a44ec23e800b217201dc21a8013227e003489c89f50142059c8a1403b808a377c00ec7e10fc64a5c3a38095172100368118013227e10d489d800d1e6a016489e801d019a450200ec00b003a42e2006d023002644fc21a8059227a44ec23e800b217200fc7d9910302b6420c0c5912b006e02fc0069141003b1014716400d87c2134402e800d0e7d004e21a8059227a002c85c8439086e3cd489c804b237240a40a3816f210603040c5803f1f66034c89d800b2172016489e80130ed64d349a093cd024e0a6c2859143033a236a009c489007e3ecc0698059227a44ec23e800b2172019c1189143033a4d5c01b805d013e011c39f400b8016004c89f855d018a016489e847f0312019c01f8fb300764d749978da3269a4dac0a381492106013400e9139001600fc7d98377007a408c6878750807b01dc00980811e6a007489c804b011a09a403480e32a22390c018813b05f20c340ec93c5224d00ee00e9139007600f49dd804d80264d5c3988013227e031401f8b811f6500f6009800b227e157406281890f1a00f201dc00b002644fc2ae8059227a00ec0869138807700ec020913a80770f4c00980811e6a002c89f855d018a062402c913d00ee0dbc00e913904be4504266917b0fc24d6c3c787fd009a36e200ec059227a002c009913f0aba0432009c00b0312016489e803f1f66004c89c8045003a00ec02783d307fe025c89d404f803a004c89c800b00b244f401f8fb3009e3cd405b843b1fee08a43a4404f8026013c89d89f50135013e02780830075026e00e803f1f66004c89c80450016062402c913d012f02f49e6873100b9020e02c80771c5238ac9468381003600b403684a308c63a9c384816302863b44046406d88ca39ac998404f809e016489e801322720db4005803f1f66420c2858ceb0ef6143478f838d181d013e01f8fb3002644e4022800b00b244f4027908301aa0524285806d01f9013e05e8083009e408c01d85790aae007401f8fb3002644e40228059227a002c23f81890a6e019c60f935d028e1cc4a88805d0a4227d425d928c809f00ec04185790afe155c00e803f1f66004c89c804500b244f4005847f0312019c03b8e2901a642cc0278deb028e3cd426a913b251a00b400d83810286023c843808c810701dc253403ba282016489e8067002644e4005847f0312007401d406d9fe233aa00ec097053600fc7d9801322720114005808301360f4c02e873f003a44ec462902300da44aa00ec3d3007e3ecc03b83ff080245048a28d0f003a408c05d80b08137004c89c8e291c56026c1f689f5228a0f3c2f385eb228e3ce415782a9226e2fb4893409b8026026c04b803f1f6644e4022805d0e8a1e3c27d8221028e0bc205dc059227a067c69b8112813744e401f8fb301924502036c07705420a741519137224e451c0368dd881074a5c3a2934d0f1a025c01f8fb3002644e4022800b031201dc02e83d3094e155c01ec1770379004e0058189007e3ecc009803d2046026c631934d0f1a02ec04b80828177002c01e9023013600fc7d980d300b244f423f818900ce02f46f5409b89aa121a01ec03d07a6004c02c913d001611fc0c480671c5202f404d908300d6067c05d914501ae450467c80d1227614141b795112446033c60f93cd0aae14e49ad83c70ba218cc371917f093d035e02c913d001611fc0c4806700ee156c0888c1e81a333e489d809b2106034402c913d007a02f41e98013001611fc0c48067183e4cbc2ab8df9144e10d424f40d1833e033e0358077022102ee1f18486813702f401f8fb30026016489e800b08fe0624033850b19d61de4217809d0f12020e0bb81b6807b00f4841806b0106067c02c913d001600fc7d98077006e02f402e873f022208a2041c00b007e3ecc8118037017a017439f88c5090d00f60058059227a00fc7d9850b181d004e01f8fb3028e053c8818f348017016489e800b08fa11d489d913f0026) (q (ReplayFast.packedGroup 6 0x982136ca910c922a140ee8a3714d2143c5434261a0ea055c367425f95222a140ee8157097e2a3212bc257146e01cc5448a9103ba41d40ab8a8514d212b4324866910da457c9fb880707ca301212bc2551522077483a8157150a12fc54680e114a219a49c3425583ba2a0c83a815715221934334848f27ed094e8a983cb17a108a62498157058a1a5a0abc073152219245428a8709561b14303823104522a2c38f81570712095426d86eb0d9a2a3c129886c84ab19241aa4157952219245428a8709561b14118886d02ae07743d18a8f04a7165c6474157950e186c5468a850462183c4f88a8f02ae2a0a114ca910c362a34312861103ba2a3ca2e822884a313748774231952247b4549422980e61b1c54186690c9a1cf454342278d821ce2101c2210a621b2438f90870ca20774871800f1302080c5408a3905a2054454a42038ca2186416482030c3a251c1f38fae84071864101422197b6077430c85a9175e08842dd839114b108862d48baf1076334210bc8371052177a101ca85146e0e4407b81f984120b8c2db84c90f5907760ee8ab083d71b1c46e86f903f61f045ef829083bb07740f58a5483bb01cc0fc86c70c92077403c8aaf1d423fe203cc079031507e603981f9155907fe42087af25fd07d6104807283d7193c0f1c4b700e507768f68ab2839f20e4104869e839b511c1e988ac829b21b43da814d2b7d070632c88dc837b14cc95a41998c5a06620dcc6af11cd06de1c4935500e5067e249937e8223435c088419d8e0a0a620cdd29922f105860c3816083331e8c63241959ef2095a0c9d013051d06361c6848c831716849e441898dee55c20c2c6cb06f9060e03093288303139434140538c22014a0bbc65313a505c632a8ec882df192449d416780a218f20b1c6270b3d057e2dc88970b5a4c2a03cc6270556309403c92e682b70c745eb894f2b9505660d984d8829f1b1c83f820529cd0536167924b2b8105268ce800a812720143538092828b0e8489441438ca230f209fc655111502e610685950c9e0b441258a071d5610c43d587a5008a1d94425938312be09e432086451b9202e40a6843b055e12040c69364826f3ffc1f38fec825b194430d82092aba16ea095cfd90dd23fea093c38f0c3e082494a4113975626d2088d0dd07b64362087c669161d040e1048af481fb2ba456b92ed157901ce087810314f2159c53f8a7101fa29bc1c986530c3601cc3d18a7b0cd603c2087ca6d0206044a086c2c90a51040e081810f207a043453f410f821e29ac16480fd14de194c0888a7f19020982088c62d022201ca087c073024e043c83a812b149e04343d18a7b0cd64e1a086c10f021904ae32f812d14da1894095412d94e21b2c0938721063e197c8ac8a75095a03f453787a3167629ec17e8a7c8257049c07e8077025629ea093c0fd14de194c40d8a7e82333c5c84484892719040e093811902060436086812b81fa29bc536848f0ca641d48b041278232040c31680730f4613dc53d866b2462089408dce9922d50466081810f8c4a29b430880730f4629ea081ca7f0c464b8c53f40fd820629fc27080fd0da6159c53c907510ee41fc527865d0d9601cc298800f253629ac16483c914f9040e039810f14da040c089ca7914e21d6c2d9410394e201cc0878a6d0eb629cc0818a7b0cd60ef408983cf02321ba433c921a823329b453983cf14f60ef4335867923bd044e539810f14da040c53d83bd0c1e19ac32e86a90cf24882087c5310f46125c64184f714f614dc16c8a790cba0e94550407394e229cc62f8ec514ee044c53c807314da124c39b89c514fe04360818a7a80e7044c53c810f021a18b421a807314fd044e7628a7114ee159c6308a7f14da043c31582d914f5043e0868a7114e6317c762907514ee043c6be88972ace29f2087c43507a612ac4578a7928ba239c53d85910cd627ec53e90ef04f6225c3248a13021e2014433836d14560b5402283ee821b29c45398c5f14ee29bc248810c82230bbc43040558726164c3048dc500aa20e42ed410394da29cc0818a6f20ea29c4329932517b104366408b0e8207189c612865d05563aea080c627083903d6298908681e3338450894c680e729bc32e80fd28ba0e9453d810301e201cc53e40f194de03f4a2e8a7b02061b4c43a884d100a0f4c2d486d10d8222bc296853514ea29c451a84ad280e410407a80f1132a219c53e81011bba107c0f183ee8207136c1d2945d0cba580c2988497154103f6310860d0c2e29b453d945d14f103ee29990750a5614c407b8a3d1482290c07d85310a661c4c37f870f0d92136c27b879b05e20e345ec88090fce03f4a23837b0c4a123c55491e707ee483466a86e10772168490185f129dd03f630f820916c903ee299871f0dd61b342a293ad123d009e3ab930906c5005601380152802084a074c2f119aa0ef487840e398f62be206fd3bd1ef503762d185cc81b7465411f911481af19cc4d640d5866a5222068c5d51a61011e5ed8046819f19a429a86610a0503362558bf681931ccc2d584c4818b3a0c03a812c818305ec78c806d819601b205dc1a91f0902de36591ea81670c6412c83330629028632e86f50d96038400891f90525027e32486691f45026e112800a812f3eac11a8fbe812b03dc5954093895a07fa041d3230bb9020611c919480f3) (ReplayFast.packedGroup 6 0x32ba096c72124fa267c3038493025a0a040b78d4685030c941988c45029f0c641af412d89261c8493e827d012e18b409684e3161e0c9433291e322362e12096c4e326e90016002807301ae1c8493e899f050218b41c4814f175a0b3c0964281800a09f4039872124fa267c1e586310b860a046638283174d0a06390927d133e18c44cf83cb000a01cc06b8281029e2dba140c72124fa170c002838900e61b1c4cf8281172a0a0e102910b07c2443a140c49309c6135c5f2865517110016002809780e6267c7db8af0800b1c8493e831f133e09ec13e80d70c5a170c00282812726153469a80968503127c41788b31ff50016140854d1a6a0012140c7210c724e4c62b4005800a08d4888427d80e6035c4cf872124fa1bbc364827d0c8e194c32a865105020a0c67e8ce716f618b418f8ca32556137c0cd8cf08507267c39086ef0d4a298a140ccdb0d4a2e2213ec0732bf2035e03986c704fa035c39086ef0d5a267c3648cd518fe0a048bf898117662bac8a48a8e8503035c4cf8cd518fe09f45668aeb25c2137429e91e3274a47a20c6cacd15d60634557427d933e2b6406bc27d01ae1c8437786b324fa267c0a3809b1ef21f7c8ce9013045a09ec8f9801906ba0c7c6bb82810ce6471c4d6833116a50a0653e875926320cc45dd427d81ae1c844cf927d04fa026c7bc87df233a08b413d801906ba0c7c6bb8afb163619cc64a427d8e42267c190809b04f746741af40f1a0264b7a06bc07301e231fc39086ef24fa1ab44cf86c901ee08940058f79233a404c116801906ba1c441b2835f253635dc52580d71239052607b8a40823708940a440f180e603c4417872124fa08940058f7920c903c608d872124fa181c13d89af098219ac32880f084f71c8493e82798c5a2b5a08dc0730e4249f4303899f01ee03cc07c811b044a2464005832506621f7c11690c30089046e16786070e42046c11285fd12322bfc1928de0823719ac25586c509ba27ec08d90ef26fe225c24888670b262654480862d11f109ce0829447200109be33491d284db08145c9425da3da097212fc57b016d08a61648a9c835f3e747ba419f847e442a0accaf126a6291a0abc58d1529048e09186532292048c21a84910aae055c9d28c0d06623a5a0abc123086a194c24881570ce2155c29e8ecb02b234fc6fd41598aae06bc24f83d3094a032c7398d911efe1cc487f41578a7a5654958889b0e76091434a412382b208a40ab8159033e19446aa8cc9024654cc3428ba0833f30bc8a4415782ae1b0c328853d173e19a47db8a7c82af05640ab81810a7a067c1148d27199212ac4f68c9327262ebc8af8a7c845314f43248669185e2e7a0cfcd6d1f0611b45b9415982ae0564a2e82290c5a19e447386b904be09b44fd8897113a1ee44028831033e2b3c335852d0a7a155c3248a1304de4b02136c52d0c5a239c2c886b928ba19e429e855704da565444b8af70c924c4c419826f882e026476c426da8ba19a49af86c513da53ac9c982619766452212fc15902ae517429e825f1646356468c86490cd22dd212fc5570a9a055c0ac945d0cf214f433589fb1db2225c44e9247110a1ee440286a71062192450f819f1a3508a60ab815928ba060418889fb112e22743dc88051062067ca2e8181062227ec44c88471ff234ba0acc157066205648c181f5892607720acd3a3113e1f3c44b8301030213742718b8d18ba2f3c6558cb32b7a4e4c32a8b6882af07d40ac815683eb14f491c889726562af20dbc4e317c9055e0fa8147036e055c62d849309c6043c637415782ae1b3431385570e4256120dbc1b7157e097c55a41f5830207d411481b70622337c12fc53d09ba097c44b923884bf2014ad889b10c8e4292114c1810a7a155c6538ccb09c6158441687a717ce30c466f41f58302340491386c32291060629e81811c7106de4fd88970f72201444e8831156a067e29e84dd0956131c7d8856282af055c0cf8ca313f6225c3d38bcd1862326a0cfc1570a7a124c08d84e30ac220b43d38be31862336a0abcb111616046e271819e81f730945fa404580e601147db8a8c808b03ec54580451506124432980730d8e046c26d8be5150d01160ab80e114a2011454286c528ba077407d8a8b0caa4f441144157808a08c43138a850236136c51b865d299a07ec2d081b722ad011654780fb1516097c335811b09b603ec5458157116a527c44b88991136201440788470e763bd40fa8a85150e1b1451584ab136212d4022827b132a219c17285dc83eb124c4e2411b950a08c40fa8a810e4203ec545815704c21bac3668a8f150e19ac11284dd023648c2130c26104aa2a3407d8a8b046218b431381dd151e124c27489c484c303ec545825f8a7a2a1a12bc6cd1a1109567db807283eb2a1c07d8a8b02ae14f412a81f503ba124c65e8a9083eb08c431681f51519095607d82c91516055c8da84dd150907d6118862b05b22a3a07dc23104aa1e8c547822501f618b454681f5117103ee118825504ae1e8c54784f7044a1c7c0ab86c90dd61ab403982cf0bfa13f45288a8d0cbe4a6c5ff906b150a041411680fb1f81095e11882550f462a3c12b8a8d0b2601cc54081570ca219ac49e82c91e09095e11884f70e3e18b4177927c84ab08c438f86c904aa2a4412b825f0cba09b44688a8104c218e452842618cd2))))) (q (q (q (ReplayFast.packedGroup 6 0x14c4871872101ae007c298811f019203ec08c81290f4631c424b81cb008e061475283d100360e7c7714185820a104ca208607013104b60828f77043240d2094c01f025a046407d80c90e42035c298811f020a011ca2081dd288e0b3c3128128825b035c08c80fb0e421b241e7928d0d9a003c71886eb059a181c0ee804705ba1eb44058129288e04b4565412985ba1eac41e81dd044232445e48ace8233007c36481191e2e04a4946800f2a5e47e42328c0682531c8400f8531023e032407d81190392422478b86c9030a1b343758607175e122429b800f23f2011c0ee8cb90582218c1108129147601120c2c0d70e4209f41e782f681f71c8400f8531023e1b2432e800f23f203ea08fc7571ea2162207dc005003e0324082865d0e424cb436f85310332035c08083cf0d92003c8fb94fd06b20bdc2c78e99045a430468a849b003200ac0f981850a36023407d82e504e503ee0ee8129114a19a41238f8881931b2410a8bab0cba003c8fc8005160a03242e185310cba06240cc872102020f3c80986c923ee53f41ac8f550b1e0a340ee811f012d03260cc865d0e4204041e790130d921bac35682af23f207ba00fc721019203ec00f81b90429007e39080fb0562095c064801f0576035c023829d050e55d426e87ab159629648138acc85631974316932c853b035c1398205123a3f34120823320063ef4316829d056103ee064801f0576035c390882f01f60b2c1728fa919aa0bc41de83cf22390b96102891d047e3f32165c101008e09ce7d4910104330b1448e40fba5ce1c8410a8101079a404c41781dd03de059c72640c98576438c064821904e603ea0f7cf6301d202a207dd3930e421bac2a686cd01f620bc18f82cb2b4a11740f7828119824002165c0fb1d6e0772139c21901921c8413981010b86404c1e7882f059509ce00f82192726181c417854d139e49ac13942cb9c9a077210cc2cb0c56032487186ff27261b2400286df03da18b480e934f0432012417681170576007c17242ed88024662172c0d70a9a103424489cf1eee0b56a238f9919a90b2e87180c90e421bac07d86cd287a117489a416fa88e05bc4d78cd48553457466a8f76819319849c9801f0576153406441c19c024d22064c31f0e420324996862d105e0704151ceb9052107064e7898682df12cc92c8b1481930324366816f288e02643058cd482df1b3418f82a281931c8437586070132032410489a7047e3f3a064c9cf1f550266a238cfb275d007e15d87210d920c8429a917f02de02649c9808b003e40748b4409982de14d406b8321018a1b24390917f05761b1c04c8047008a0b4450387a50f5a4e0c4059059059612ac0e08a5f14c2299426e80c91921070602281c105510b2e5658a5901722b3a160d0df223a117c1ed9116813308541588fa928823dbc41784cf1f560afc1c0837f01310afe1e8862b11110aee082816f056a03bc5d795f8856b1c843649072856308141048ba5166e1b5c5c342af820a4ee48398baa855316c4579428795d617f452f416f86421c8400784f881d74cec11740d781ae1c8436686eb0c56181c075807302de0824167865105ba1eac41e85bb07222b120b7c0d70e421b34375862715ad035e0b780d700e6290455b8ac5059e32620b7c2870e4205bc0dcc62d03721baa0b7c28707a62b6456b860b00e62b640b78ad6854f01cc1048abc806b03b401a8326854706bc3ef822d045e064c3aa8019233d0a763ef90c1233a47ca14dc33111d10a3e66a8693288d0a3606580492ac20234231953c823f077448b8aa507d6047a143c073050e45e43d5884915b203ac30a8c6d15b50a1e06b90f085070cc4022424781de3c5208cc1c918e1035e06b8721048e046412b8bfa8233091c06b82870506181c316862b1a82082408c8ce7019e351a141c0d70e420a0a08ccd470ca619a46f48119092234f2143c0d70e420a1c37586cd009a2e52143c24701ae181c316862b1a822e541678ca51a8d091e06b8721048e0a0e37586cd15b1091e303824705060a1a025c26d00962fe2136c20904d90a1e1908535001e042a141c6610cba01cc52d8ad7178a2b6a123c321001e091c29981c921123c5ca9380c109464f2c129c0a50175091e30380d715b2189c0398ad711662b6c1048de881af1b242e880d701d6091c141863101c2197c00791f9088a08b4129428386421c8436486eb0d5a2604140849f039225643c842819fd60f2c7f2427da33a28ca129c49f044a07742e8825281af035c123c0730bfa296a0c8d52f287a514c4ba92a50b9105ce5d593b882d757dc49a40d780e6035c303862d07a605bc0b585971a8505ae039866b0e421b24474816f0662310c8be90f519ca04640b5416f844a0b3c2c98209127a20dc42087b110521e5417482ed0bba177c1238191055e19b416588d882d7014c69d40d780e6035c32f8bd515ad035e39086eb0d5a0c844a086c911a2042c4c086af0ba2009ca1c80d724ba05944f1816b27960c94474416597ea23cca1e40d78d5e05940b98c1313c62b5c4e782d8800b001406b899f0e42026c13d822d02de0c846b8416fa02600720a7c6030e5d04b626f92da812f4cf41f583e122a10016390927d133e09f400280970c5a04b466383cf135504b6096872124fa267c06b80970c5a03ac0b783250662053c619416f9336) (ReplayFast.packedGroup 6 0x184096cec700e503b609680ed121104b6517812d064a019c0329482825b3df408041299096019403392b3145d046674889de8203040446b811911d5049e82c89648233234c08c88c8823f13ec002411980e6019c0318e9110461f0440f87f5000a136c93487210d92018407b9059116a228c8bf92411185040608088d70e421b2408c88e511a2228a08cc0731192018c03080f71d8e1e044038a2b119d0406033806512ca28bc080897f20b23b343de4101945e03b448483211436004409a806300ce0184032866901f6520c4e4832501160c543b78f1c81f7019c030806524824a7c95940ed92ca277c031806121d2192451740d794464c7c51740c180e64eac0224099a7be0a6204bc2e324f5009e8c591bf068a434a00fcb6d002100567c18c2d01c25552006c2f5000b005439086cd0dd6009c2f7801f000a095c24f8101075a0032018c1e72599009e390801504ae007c002849f105e22cca5740158e42035c00f8005004e00c4316882f093e07744598015031a2afa00ac225077a458c00a9210806301cc04b8bd5012e035c00f8005004e181c0188abd1596124426e937e812f2bc400f8005004e181c31883d304122b3455f92e10726195c8479373111900c60398aeb02862ba40ff9552804f001400f80d70e42009c018809702ca093204bc82f075a127c7f28aad0c36483c4418d2322a900c674c8015045e36c4209882f199d009e3908005003e00c40138015045e36c4209402781ae007c0028031004e03041e9824d02e64b9c9fe8bab00e602a4a1e899903b207a404c92731b624e945aa8f630cf6025c08c88b7085a03e40798b99230a1cac7bf4099849a4b9c04c40c1804e00141438072804f1c8437586af000a007c06b831f0cbe2f2c2e39013004e03049398db1274a19ec07d811915d6089433580ec82331374566853d22b903ee07d811920ce48b208cc23d205a2aaa07dd219047a456a060c65f0e421bac35780310b8e0e8404cc3d10825025e566935f0c2214f491940358a7a2b22013c721004d00c6002801f093e0a040ee40159a261b342f786ea800b001400a85330e4207241908f172112007c364800f23f2128c060825306c50056002801f01ae1c8400a86cd02021bac30383ad020a01cc0ee900b006200d426f8fe925b23c4a01acab5024e2b2a018c073288e082443781271569005600283cf000a007c06b801519aa01cc0ee8abf159a0b3c1c684df28090056002801f01ae00540ee8035077a532c116803120d900d6002801f03ba089404b8ef1045d0056002801f01ae0054a65822d03ba0a041de8031996e27da00ac005001b25240ee4005800a003429981050a561c4c37f87a3003e035c39086c90686005401880fb0ada077c89a86070dbe18b40e08035210a103421280990346428a04ccf2102b228f45248055147d00d603981df1ea204141e98ea507a2362c00d8555011e02640d18911054e00d207dc031002a003438987a3003e035c2c3849d01f64c248ce82f7276e093207dc72106c500c600a800d0a5614cc37f87a3000a1b242be8031045a430468981f319ae104c36f86be8063035c082824d035e18b40b78072802b001400685330a561e8c00f80150afa00c420a841302ca0e841e840ed8c2245ca018c1fb020a1bfc1e986c90dbe18b40f68bf5042a40749f888f3006209a42158049051e03b448888f0802b1c84006871306c61e8c80981fb001a14cc08287130dfe1c3c2ab80d706860c94984801500e603ec2c3849d051a0b5c6d08045140e4ddc16887a5031e4e0c17f8249054a427c10a92e70c5a0f4485b8f63116e0aa4241818281f714ac0d48554801b1e8c00f87210d9203ec2c785890912127429b812d001a04640fd8215203a4fc418f900b085a0d8c19281a905ae15541458165249e376c2548073008a0b4430381911971046600681190e4203ec06b811f0f460614303819902520bda0c8c6a319222bda094c01f0e42064c0c88bbd0251066639080fb0b1e12743d1801f033209f4481822c8333046439080d7023e0bda0c2c00d025a04643d181852879064613e8d710459061639080d7023e007c1da8019045a0bda006c00f0c5a04b400287a30d9250f400690130b8a06241a7804506621aaa006c01f0e4203ec2c7849d001e02dc316812d0f4650f49e086eb0d5e4cb43238679001a06140c88104830b301c03993ad10be4d7a096c119025a18b41d08410825b1c843d1802f045a046406b811f17ea0bda094c7210b1214dc2c78489023e301c06b812905aa5102094c073041232e208cc72101f6163c24e87a3003e268c68993b702322fd412641198e4203ec2c78cf91346003c05b92e70b9503ee3d180050e420d6407d862d0dd61ab44f581191346344c973824c82331c8400280fb03920d6431686eb0d5a27ac1a5835301ae047c3d184130aea262c0968411074219e4316943d0b8a1c5c00640fb8396072400283590f46007c00780fb2a4e08b400c808f0326198a07dc0d70e42047c08c82f701f6085208cc005023201cc0e483590f460ee400795271a26191c4d18bf5035e093466a94470c0e089410482171af504660e4872101ae047c3d188951ae2221c11682bf05ed03ee002835906a605ac0e187a3003e2fd4479800f081a54f446682850cf20af2064c91d040e511a00fc073003e)) (q (ReplayFast.packedGroup 6 0x194959866901f6214c4c987f70e3e14ac91d844713d612242478953132e16142ca938a80bf03b4033806500be267432492b310960edc49c405f810a14b4009800f06361984a93805f0d7212ec0438a1713e614f403e408780ce019495988430c9218fc97e8885064a1b1409d8c7913ad017e02f8537010a14b4007831b0cc2549c009807d80ce01940438fa52565017e042852d0026003c18d86612a4e1484291813900fa017c043c907142e06cc0a9877d0f0e1e1492388350f9a1c641a6856480fb14b429181390a420214007831b0cc2549c02f8a170a7a27ca02fc4290a5a0c6c330805f00ce019432492b3290619a44268843064a216c09d8089010e01f405882590529021e042800f06361984a93808900c2021c23983ab185e2212043c4892a1246ac34a83451e550216517806700ca192449f86c712c900863249076802702143b28013004224cc32a8eaf13bd02160098021126603b40b989a08043004c031806100ca035c0438135145e0084787876f0cd23c72010c01301ae03b40438a2f2066212c44d89a1010a359c0104087802628240438129103d035e009897f024e1ef442581011392038406b41018026049c9c189df015b1b1495340878026018c0338118802703b4080801280af0cb4031806724fe1edc615401380260044043801300ce0ce4056805712260cb41639196815b018c4b48993272e1f0444f92431319021e03180870a6e02b44b49397277e48e2056c013010e14dc056813102c902b603180650229021e0328087015a015c4b48339065a460202bc013015a019409780631696015a098c32b026104be0318065122a04565a58912815b004c05689250a7a2482056c0ad151614f44b740ad815a018c03283030f7a212c3b287c1022a04ba098c06300ca0c0c3de876500c205c2097c06100ca05c44ce411580ce019432780e78c8a1a6437c40ad8026064429e80e6810f021c00986c900c24e743f781bb2a6e4f1c0b780af0266147c77b86cd022a3a9448280ad030a04bc38b8f370bb23d72097cf611ece3c2426a8c20815b004c9e3826503ee02945db806700ca42ec1b985cd03064bf405640878026021c0dd8013010e1fbc0318061176e099401781f7240e2414752812f02da04c40a185d913c23c320b6c7ef00c6424484e823320f9050e3f7806302621764845868b210104c610e80630e2e429a097d0b5211a176485540878026018c03080651e8242646cb9095026204bc84b8559010d04c600986c901ce3d043ed806300ca157483888e502d904be03180650dce424a073c06300c20194043c993151624940a1930280af2de449c401381ce05ec043801300ae039c09781311e82018403281a11e8626e403280611e82488c7818f4925463d1426a81908263004c19c806101ce01947a58087035d04be00980572a3a04bc922816f010e039c03180611e3604c478e412f8026015ca8c408780ae1532009c05701ce0664009854f010d004e19180130a6a04bc879817c810f039c031806100ca021c7878f1b04b21dbc78e833f02631c5c78840878332021c18689b8810f2db409880e700ae066419186c922fe2fcc0c68b35010e06720c6c6f700261b248bf8061089626e4187904f28ae1b3436c87df116d004e5f9805f00ce0184032940b1e8e305c12d8259025e004c33e8f5b1ebe3dac93b818c8333015c6fb8198835f3d2438b8f428333039c0308067182e01947a3830d1ebe04bc02b806100ce01947a3876f0aa23dac0c6c7171ed105ee02b806700c215344e78f6880af039c0c6817b00ae04d460b952f085905ee2978323026a05ec5f986fd0646015c33a93b9053106360c680e1185e06340708199015b018c0328a2112f602b453e419980ce019475f418d8a5e039c191806300c201940e181af03323c3c6008f11031a077a0ccc1c3033206be031806513862a2c564865326061b146d54191931a0cac4b7415992d2416449c40e781ce022c0ac89fd037215144f3415980ce06bc4df90d5138d039e0ac808b0a5e06440e5852f010a022c031806700ca07040e181d903da42b484a90a90566039c6f741ed80c60194248896b26061f0444f8f971379076604581d90922077e195896a83b30c8c364806300ca4254144876f246e426c858868921421b9485741cb9b2e4e845e041c380c601944c289690ca62cfc49c41c1804214dc0e0898501f626720e0c06700ca07040c789c683833a6ca6987f28373018c4e18a170a2627f20acc08b032205640cc81af80ce018492080fb0fe62064815419982b204d40c6419180ce01944c98a17031f4acc425889b12b50636031806700c2019492087f3270603ec4bd930313390566031806700ca26144e392b321aa21544df87c1026a4c0c4b541018202003c1918158830b3cf47b685d91ec905bea8c936c82031c7c033806100ca04043ed939d1b0a394c9cd931125724fea080c0ed020224e4487816f1285060e033806100ca24ac4cb8a2102e21e749594101820205620b9c06100ca05c20b2c4b912d1040618e8165063a04020b2c1651272243c0b7c6c500c201940b8865524a905960308065117622a445a905902871ef43b281708203018c032891b16f225b2076c10101da232400284db0286228c190800f02b323944a0414382861e0495d880700e603dc8d2414380c6) (q (ReplayFast.packedGroup 6 0x485a044cd51164e558c68d40878e1e07aa042cd570c3633ec6ae407da4b2290a038cbd31e7609c487c406786fe0e1c302406384f622f2030c31f0e4250d413d8b4680bf494c0904057a3de175c8ed40219f6e345a004c02100c62be402b801121c20114533864f00e60024551832100be105c5688aef0d8e04fc59f880b10420474030853500ce2b9c2858071035a3b84288407180e6015c57c806314ce193c008804521c22bbc59f805f0d8e105c0048aa306420474030853500ce2b9c285813f10623b842b140678a4e149477084bd18e50186039805700c6299c577805f0d8e2b0c071852f1706018477088a080c7018c9b1805715de01cc363873d15b9019646e95bd27ee216c120869480c72be4325864d15ea0384561405f80c6092402f8ad115f201cc363864900ca516c526406580e62be4124806715ea038403240679d264cdca7a406595f21924124805715de2b0c8a5806506224d8c321806710a6186c31287f715ea2acc42b865f2149019e32486432a463bd2032c5970cce1844671406380e6018c081805715de0024551805f00c607ec57c8649063e2b4432f829700e201940708ac324821fd4757406595a201cc526926502a243a49f182cd023a0c5c118406380be2b4457c807300c6019452686492595019657c80e11586193403988dd0462002455180e11586197c18f805715de2be414a807126c6490486a87f315ce491c97c906080c72be457a861b26c6114a02fca6700e60814039805f008a2be4533864f11b9017e57c8a670c9e01cc02b86c7002249948d1405780660086526807315a2497c010403380662b0c0048aa30e4614cc0e4805f00ae18e45c18a6700c301cc0048aa306422be43268ad112a2001c08e81350f820c14022405780be00cc561805715f20024551807315ce038c568806100c60c44314928f03ba299c1c682c5040a43f2031c4ad039214cc1908ddd05fa213c4298537100e208484484db26cd01865738ad10066038c0048aa3039214cc1908ac315f201847ca8537260a4b4a030c38903ba4aa40bb895104161fca02fc05f01de2bd40048aa3039214cc0198ac315f22b441c9806100e240dc08e806315ce3014961951a80c7002455181c90a660184038903715ea00cc5618ad10726017c0778af90b2a01cc3638135008a0b440668adc80c3017c019952f28a62bd45618ad1072603bc02b807300c22e0c71e82091e5d01865618af90c9a2b9c07186771809017e57c8af50b2a002455180331586301c038805f15a20e4c022803315862b4403982d100122a8c0e4853315f219343918add0956487c4f291af0fe61224224405f80122a8c1908533039205e408e8c0700e200cc5618af914522b9c0718ad10c9a0e4c4c8951a8067000402b8af900e6018c8b48a6700be2bd4032803300c1017e57c80091546015c031916914ce193c19087230d9613e432e92370d6a2b9c2e68ad107124da402f95a080cb01cc0048aa300ae018c8b48af915ea305401982e3008a43843d282d12706405c17f40638a62015c0048aa30e4601cc932806504621bdc18c91f715ea019c843810500c5019e57c806504621bdc0048aa3063247dc57a864b00e6293460a92cb15a10196932806514ce2be432793e300e5019693285310cc204140048aa300ae01cc00780b725362bd4031c2091b35018605c804480bf136c78b405780ae4aec01040579ffa01ca010c07315f2192466840138caa078a004c2c910222be2003c6c50df100060008fb510ea002400085671442001c43a800914fa21d4010877f00c6018432980132092241a010c87725de0002009c0e1138d0026324914f0001001e03180010ace21d435387b90efe019c030800712560024090890f123641647638e91122623bc0508922801321d43d381fb2aea243a003c65510ea1e7c76f4001800e03b449c8001122a018413f4007800e00044544007810a001c0fd8205040e019c22189571d7624144638a7c800f0b0c030806504ee1d943e58d20800300240008013000e2b244fe806300ce018474888230f0e04b2000c00700c6019c032805710a6208402f80010042001c033806525fa2802000c0070026021438f805710a6208402f87f710aa1f043c3884b001e03b4031806500fa263c981800112e626fc18d91b280fb001c02b88531042017c421806300ce145434d86491109015e003806700ca015c959805f80c6019c502851713e5015e03380651032015c95985831441015e41187c11032021438f800f01da018c0329033133a4c0c4bd831b2366271c05689dc8027004c033806500ae207c42592b3120d015e003801311fe018c033851711f90026003801301da002447a805711fd0026003806300ce00240a9877d103249fc4a689d101ee1ea2004c00701da018c03380611272263c93f88230f0e3b1c4c440078012017c0338065256621543e0800701da056202fc0ed0012004c031806100ca241c4bd899d26061efc3c2904914f900260428013001e0c6c02f807d010e001c50b852b11ca549a003c06700ca063a000c6490012001c000806300ce018403284471d5e48ec1db92fd02aa123c1cd80b501fd021e044864901f6021c47d4089920e271c0a98e7b1d35021e033806502a61e0c3c3884b01cd01f602f831b01da26744c280ed0c9a0214007806700c2) (ReplayFast.packedGroup 6 0x2d41498014816b00542b380b5002a188c36a8877017e1b04ab2886c817f005402c80e1024207ec3118073107e0054311865f00b202fc01c83210e4607248fc8bbf189502fe00a86230daa21cc923887b0e76016407081210422083c32f80bf19da30d44e08cf30c261924497950f19e20c940668454817f005431186d510e6491c43d873b00b203840908211041e197c05f89ff1aa22a2c309892f1e16353c19281dd019b05145cb40bf802a188c36a887b0e76124480d8e1918464aba05ac01500b20c8405a87230392188c5df8d54816b02d45ce80151f6a21d43d38db3180502d66a680151f6a188c43d88730e76491c02c8d550c92406ca8792fb19de0216244853720a500566048085007202fc02c80cf1aba02d467a865f0dee03d48fc8d5309220054066950f10b2491cab38d38819b00e405f8059019e3574334865f0dee03d48fc8d530c22189418881dd225234e40668d1c81eb32346ae8669059245da067c0b519ea194c01c8c4d1aba30248d880bf0cbe016405a8cf5021a323433480651aa614cc007929a817f2e8c0268c08816b02d46ab80cf074a0774312803900b202d46ab80e10cba02fc37b801123f2323468e86c51aba19a43678ba2817f2e8c6ae80bf1899033e6ae866900b202d46ab92eb01c22e8c32a80cf0b221aec2d185a502b6347462686c504964fba067c039016a355c32e85c70c0e3574334805901c22e8c06786f7002247e46468b9b10b2491c4ad40cf989a016405a8d5701c22e8c6ae80bf8b62302205ac61b00b202fc5d180b5181102fe0678d5c8143123c0ee4059948649645638059153201cc0bd8ad281330e440ee408b8c9204b2044c4db0259020e01c80f480fb3edc570405980fa01640418d571f6e3022041c05900fa30245948083174619540a08d1c8107016403e8c091652020c02c807d011233d432995f91811022602c807d18122ca404181191aa63474ac38d38810703dc68e407d80e601f4311808a80fb020c03e81190c46372c3248088811730fc0fd8dcb0ca6302c5ee40838c46297432a805923624c7203ec5670c46300c16780a080b3001402c81dd09b601cc569807d004216cc570407d958e01f402c81dd13e212ac00284db00e62ae408c8a431296297203ec11f00b3001427b807315a62b7c03e9587158d014632f800502d2016403c403d8b32020a01dcac9274e01ca01cc051013200f401c803b030a1c2c38686cb042a415400c829517ea407436481e1048a08e471d8e410c6a0f4c72085d1011638bc0f2873f267227bc71985e70d16391a045c6cb1af223b44798e331c6e022c76a81090fc636743a38b8080a300e436580bf042a07a49ec82691cb201440c68e6d1b0e061c731418d817e07a472c80510d96085413493d9007a00e411c8e3b1b0238bc0c3c43d07ce23c205fc03d0075026601e86cb0d9218bc49680be807b1b2c364803d0c5e24b43ef8e79031e1b2c386870b03ce063201ec03d032202640c280390d9608540c385e9031d061e3658215030d06460c2803d007217bc2fb8ecf0d163b7204cc185007a00e404c8eb31d7a17a43458ec08133061401e8039032217a44f481dd081e02640c7419184d206142e880390d9606440cc819d1d5a27bc3ee874b1c7e08fc6ca80311c390676345818483331b2417a8e88832302640c3c187047e38520c3c68b047e38720c2c1871cbd00f612280391cda0fcc0ee86070d0e39fc2fb840f007a0266028890a8073026401c8245007b090c703403b91c608fc11a8e22807300e401e8185081600ea0c2c03d1a3e00ea01ec03901321b2c36492671c3500e604c8185007a06740cc8039080e00ea01cc191007a06640d08411007208fc731403980720f4c2e8836b047e08d471185e91cfe12141e087e30e8e309c6f688e11a8a15d42668e74834308fc7384199807a026436586c903ba06640d086351da506860ee83e1033b08fc73341999c1e0f8470b403d813200f436586c9080218d20c8c099007a1b2c364862e831f08fc70d418da0aa085205fce790472390204cc187017e3a1402886cb0e1a1c2c10a8bf51cb20ed42308098817f1b2c3648e5f031a3a3431a862f0802174474380bf0472002a05fce5f017e32d474784851c9d06361228e5e830f1b2417a41858d920bd470541838cd235a2098c533026105ee19682cf09560b7c3d287ad05d6202c26341318dee04c20bbc32b14310536363814c82e71c8c00781bc82e30c8427c416f820a44240e68fa082db383459641658c4613acab192e282c33c1c10d415f8caa19245ab4159a4f6281c0e940ad815a283a0aac8b32b8e4632038cbd300e209ac7a6403f807e13ac7944153a4f619241028b0082a3188c5d78dca82870c845d89036827f188c92d413b9ba649ea09cc6d1204104ce0d28d4a82630c74a9340b5841a02d2097c6270d9a21aa096d2c70d423f8204ec187054205843c7809c8253192498c4127a6864534688411d8642003c8fb41198a6202de00780b6800300046db411580024c32081c0011b6904060008ea281ff00046f5409d80020272032c6530d8e124403240fba0260a8a076c22b0fbe07c46b940e7856e0d72071c33105a61b0c255853d274613740af914881af3ccc1c78814819b0e2412840b98ee61c1475d40b58cb216d2056c6e92359028668b8b2501ee)))) (q (q (ReplayFast.packedGroup 6 0x19e3d39574803f0a4c033801f0c461b5443a87a7010a372c0af927b16be04a4a8f408580ce005431186f7063247dc9834067803e188c36a88750f4e00541498119024207ec2778dcb012e49ec07b8b12803f007c0108292803f0ea400a811d0525005600a86230daa21d48f68567165e159c6938a7d100a159c0ea8d42802b0a4c31186d1002a007c0109333092e0bd44d48dc11cdd007e0a885670c461b5443e883110ea019c6af801f000214ec693856709d6024c67f401f8ace019c1498d5f028631540428325193e007c35e8d6924164a22042c56716fe350a033c6230daa21cc9238163000202140b7401f826a02cc64f80ab003e45c435e86b30ede373494480670dfa3fcc21640858c461b54439924710f61cec97d86492a1e021404f416f8ace4bec4978537064a0e2c62741638c461b54439924710f61cec43a884d05260c842b386d102c64bec324950f0cd224bc29b8489064a313c58e9053003e1c1467b8c5320a9058e31186d510e6491c100409f8ace027a0a1c6230daa21cc92385672486350a09dc03f0275024e2758092820f050c00041018a420002056c62503b901fe1c681dc804305cc0108dd7006713dc0024021801e375c00281c903ba00841d680ad006601fc08040338e4607241908c07256e041c00c9349004214cc1908c072a5e4a3439181c903ba0eb40c0803317fa08d400540338a660c8401980050e4607240c086e9049900ce01083210a6607243918181187e00ca092c4df03b9027e3348623201209746728491013d03263308531017d02de2f185ed014d02b605680b70dd21c7c0c6858b0a624fec1e980c90c4e0f3a064c3d3234e032205bc71f031a162c37f8125141e02dc0b18a0f07a64a320b1c185141d049636e86e10d3902de1e980b7251903260829391275e073413740b78e3e06342c585310e261bfc38793fb112a0e0c05b8163064a0c2406481250b8e4ebca2381cd0e35032644a86e9031e05a45fa939102de0a44064418f87a60f3a0b1c02d0e3e06349fd88950036162c29887130e1e0f4c1e7816902c6428c0c7812523ea0664039418f8dd217bc1b08e2500e62fac0b782091a65058e3878169005a045c00d8713014606ac047830f02c61ba42f791e11369058e0b4801b005e058c5fa8296831b0f4c38f856b031e1a7450786e10fd64a341c0952f024a01cc0078177028a06340c891f503330cb4a449174832306a41858fa6831f1ba41e9818f015a0f3c9468627112a4e445fa8073288e082488483e72219063e36e856b07a602b43f5928d0702003c0bb82db031b0c742a5952f100605e20b1c18d0426058a0c6c215020a0494a2380c90c3e44841f39118826f252420681dc824b049409b41878406298201cc039055d061601c9014830300e4145417780723ce20adc03905e5051601c81c6828700e44684141807226ea09fc039069d04e601c91f8824f00e4431410d807245fa084c039210d040601c85f481ff00e480640f580724332071c0391301036601c88d4819f00e45bb40cd80721e6a05fc039253502de01c8e30816b00e438a40a780721afa043c20917dd0166ad68470809f0054090804f01c2188c0ee805909ce47f475a407d9e5220ca02cc0390526048432e92c8809f00540ee86d102421974a64838923da0a4c090862314fa1b5443a87a7009e2c6c6d98b8b0232139c5648181024d013e31186d510e61ec443a880509da0b3c4d884c5099621fc25884af01f207f411a8102805314b400040158526054400a85670da2550460d86350a0204e200ac0150c46008429981c90e4600a407789551efa0c9444985370946162a014c0150c461b5443a87a7004201cc3ae82e2804300e43919072802b00e43118723063e01cc2b38015027e198404192ab00021b5443a87a70f72013c92b40158c46159c59782cf0daa21d4439924724b600e43dc8723063e1b04330808325562c1c00090f724720cc483d863b0a1100060008a99004200a408f8014805300a400a800509b6008402c81dd0a6601cc5638ad3059e2f64255880d0f5e36cc52e8ae5253a02dc570402980522ae401c801500b20084390807d10c64a4c570407d8642072439083671efa00e40e485330286003c1a780a708ca40ba021d1ad03b900a600a800509f6008600a8059004200a424c800509b613dc56f8ad3157212440878ae48053000454c4021802a008427b800500022f0c3d18c8917aa2b82010c07300522b845698adf002a001426d87210042010c0718044808700e4255805910c656a455c402995c200045e1800118fa321429e800104120e9c6454001800201ca003c60f03b9000600082b914b9000602c826900022ae4070807c8003297421a8ae5157219343638001035a557a000c043158e193400387c10f5e016400a8029008a04c400040438cbe01f2014c3230656021c0bb4001859e0cb456f8ac700021ecc3e3889725ee4ab41a383491ba2575c14f85410ab6040406c80d3291d000619686c700b2051c3d388332aea45e400080ef01e606b4014834704ea29747618ab90c9a2b92014c1b503620b3c3e487c50f9a1ed4923883125ee4ab47938dd12bae369c72282ad01fd00068bc80f32aea010c0fd8647065a0b3c00a80291f8a280c1a4854303b61f243da92f7000212bc64785af0b322b8475d8ae2802b) (q (ReplayFast.packedGroup 6 0x72489980730d8e4de4575405f801204fc0e48721021a2aea011c009226600dc390813f0392043402f81c5035a0c8403986c7000a136c16780610a6e14f429d8ad90206044400080c70cd612a435884170dda035c303802319d101860d6856313b220ac1929247293e018496e91e480c30634586810302220c4c35e8120806f002401b805f027e0724190872100c218b4974827b001e13e40aa4061801201cc09f81c9035a1b1c00284db24a2003c7db806315d244ccaa6806080c7002403986c7000a136c7db8ae903ea3dca030c00900e6011400284db0e422b640318097035500de0049435001e0c840398061006e2b640318647021614d45be40638d8e20cc44b9315008900de0048061027e072403986c700c601148fe914914be00dc576406380120184a1a813f0392011403986c704c22baa02fc009064204fc0e48721236e0024002811f0816018409f806302ba50cc35881bf0392154c0079133064201cc390810d0932056c08081351df2017a031c009000a047c202840b28661abc031870f0b8e14d4190813f03921acc07683131b6244cc030826302c201147758609014905860048005023e04fc0e48535226601cc36384db02c9018e0048005023e102ca19813f039244cc1908721069646dc03e849908ca05f432d816100c503b60048005023e102c899813f037e03b45a3411f801204fc0e4811e80bf19e4586818f222247c4104805e827f002439090ec820f0024390810680a7199c029407d856a002203cc0790012197475d807d055501e603c8008827b14c4871800881c305bc7eb40a98012003c002813f031254f427d8045035e038408280a9027a06c4122835a8363404c10a8bab03ce2664894413d81523ae47e88fc91f86090c17d8f9f1f022eac97a813c835f011448e82d306621aac10f82e90f661e9c5af8072833b0f2c09c4165833a2bac6348abe827304e40b291dc8357191c05a408b8116357a0d4c0090d9a1bb438289710b4205a41fd8601032a53ba0d2c0090d9a189c3b992031cb506860058d83294a133c96a419d95d614f456c418f8a8a063a0ccc717232106462688ad8802b002c730949b0472462c00a919082cb05948eb418f8a762b52037c60b128901ae035806e831b05dc6624185a39a05cc8ec4177815e154a05ac321020602d20acd05503ce41ba02cc059093d04e60b18184825305ac0b791c8810b02147ea40f5859e3f12079d1bd02e646fa06ed1cb02e6475a06bc59728863772037c06f024101f6973807c818f04440818128817f03cc07c80be818704147d040bba08a05b482140a595e2298401b8af281230374776404980923f72042c1731fad01260248fd50796058c7eb404982b20f3c7eb400d801a012401980848093003400780490122247405693af0cd21cbc42d87a71b6601ca048c00d010a001412f9447275e02b467d8072809300349d7800d012224740248319015a1c8c334872f10b2491c05d4091801a012418c87230122335405288e88123003c064800d010a012418c872300f2511c04893af015a031c44d80bb925e0296192836281231944056870f275e19a42ca8091106e20e4923885b25f634ac3484091815a24f406b90108093003405680850092011414d8cd500f2511c9d7926300e50126006801380262472006c00f01de00340108723039214cc1908c070b16032c844813906ce11940488b550032002437493490499003607781c90a660c840bc8723001a029405d9234801b03bc7be8009064207243918367006600344ac87bb0042301c37486e1001e04e4024824d233a03d415b80c30d7205dca774049842a012432e8090801b003463f418582de479a0c1c4ff08821bb20c0c3bb03b905ce1ed81dc82df0f7c0ee416d87c207720b5c3e703b9016e02d81dc82cb0fcc0ee416387c607720afc3eb03b905661ec81dc82a70fb40ee415187e207720a1c3bd03b9050627181dc827714142aa41358a0a0cea000c523000104a629280008243149c000411d8a320002088c1350001040e297800081f314ac00040f38dea0002076c2b701d903560df80d481c3093c0b540dd8b5222b2061c6b7028102ae1c495a0813f434c37490da813b04440ee40978a7624da049c1b703b9005600a8ca8810b00549324009802a002203ec65d0746037202fc66b0305013e75c822d233a430a01fc0c3013900f69268b20803f0b141648b62802b005401e801f23da197c03e9291009d007e00a803d003e47b401f85a100be01f612e81fb1ba629f201fc04f03f6188c09d8dca807b188c01e803f1766372a01fc03d00fa007c00a86230d82038404986d510ea1ce459881651ac500f603e803f003e0054311808501c2024c36a8875044e29f401e8dff1515021604286131bfe2d5a042c623219501f601f80150c461b5443a86c10f4e021201fc0150c4600fc03e80e1024207ec40d8c0b24f501f6311801f0daa21d43d3807d0d821ce453e816d007b188c36a88730f62491c275955b2ac603e40798b310cd6374c11282cf13f607f401e8102807f007c31186d510ea004431186c1106600fc0a9813a80fb188c36086d510ea01f4311801f0daa21ec39d8849159200549af809301c23bd466d928519b9024e31186d510f6212433c935f0c461b4408282f51fbe335463693ae810b04840fd81591065) (ReplayFast.packedGroup 6 0xf3a009c009000a01cc38f808301c601143469174802300bc4db825b25ad003600484db013a1ba404f817321a1001e0028a95158a001c87d8ac8800f001c00286c3152a0cb4936400795960014004812f000a2a54164935f22ed0016014801100e61b1c0198ab50ca6001443695f9108e004c5678ff90cbe008c5664005801200440198ab50052003c0398721000a07ec1028a59159e4ad40c58103162e2b32002c009002200cc55a80071592001426d801d0f5a20c481c800d158900760048073002200cc55a865311ba01140148db305c629640778051003a2b3458b8ace806700a400880730d8e013452c805503f655d43d786f90c922b3a014c01104aa2b2a010c651008100360088035000f00240038029004204140198037007a0eb400680050dd202b40488fec805300240198037007a0eb40088007000a1ba410a8029015a024488c403d801200dc019800d002201cc55a80ad014200f452c8205029e19a4567403d8012003400280070dd2003c18f80210cbe04140668ffe806f0024019800f019200dc03c801100e629642fe8acc806f002400780c9006601cc02681868053021c03940118012001c00286e900e600dc00680f70052004418f803d0cbe008c07d805d007628f448b8a49092218448b2849f080a171c9d7859100a50176008803d0cbe00a401b80ef020e01840318389072a0172031c0090cbe008c55f8073059e12b400284db243e165c56040618012004401e865f020e00dc077800509b6194c055805d8012197c00280070dd22ffc18f80730b9e171c0fd82110d76168c46e804517ae31dc5cb835302e900f601e8009005201cc01b800d01ee001426d8343007628f4a2383930c36073c416885b022900f6004802900e600dc805800d000a136c01e95bd105a03f200ec009001e1c8405a870f063e001c088801d02f205f435e828928b100f60048011005201cc01b800d000a136c104861b11ba011401e8abb16ca007425489d515d900f60048073006e082446e80450c36004418f802901de001426d803d156e14f41d38ac0807b0e4c5b284910222040c4ed908e802300a401b800d002601cc01e890d002100f652f8a57007a00460088044807b01cc032866914c900a60048037001e1c8401e802900ba05c4009405d801200340398721008e2374022810d00c100a6004803700e603dc007807d05c200a4256805d00c33edca23405d801201cc03e82cf0d8e01449d7891714921844432403d80e61954324803d00fa4e1201ec009001e1c8448e8171175d00de01b803d00ba00243238005000e1ba4007807309b61c840cd80b516fa00a4054405d8012194c3248647000a003c03984db2a7a066c0148ac080ab002400380050dd23d4c0eb403d8012191c002807309b647f40cd80be806f0024002808900e5008e004807700120174002401d8012040c03587210222035405987030161001e00e8023000e3354006809b003a008c0758036800f0024003803d095600740118073000a136c39084c7101a1ebc060831904f6002c7068916807b00240038023020a00740028acd007a00cc02a81431fae017e7108bb91faa05ac7ec403d8046001c0828ac90a7a3f6c0bb801d159a08bc04d4007958a008c0398149001200740038ad90046041403986111f6e09e47ee40078012007403986c7000a136c27d8ad9001a001c01e8ad7270204b452d865302322ada01ec09903f1007600492e92266008c02f801d007a018412a806303ea443400492e92266370c5fa928d01b9018e0068073012a2b22030c009007a44cc02f801d25d2008c0308063203a370c582816b1fa9018e01180c280c30024a1a92e90046001426d910d110e04aa01ec0092266017c00e92e9004601cc1028209007a018403181f500ce0284530813d1579019e0048073000a136c0454063801250d4011800509b60414095406180e61b1c61d8b1917de4eac3d7877519b204f456481231a1900f600480730412017c9748023001a00f403080f71592048c61d40618012008c039820925d2003401e91330d8e2cac0fa91a10125017e00492e92266008c03986c7000a136c390831900be0824030800d007a018c07b8b2b2342378a031c009000a136c56481f5021e349a030c00900e6017c10492e900c62b2c004807304124ba437b9133000a136c39082cf22f2066ca0287ad00fe202c26384ab00ce232c0308cf680cf0024039820901f209b41708ce480c7018c41687a722f201ca031c009226607d418c800509b61c842b481ad06cd017e0398fb700bd0186014810880bf002402f943525d244cc01181051f42370c04285e71fbe19a4579405f801250d430392e92266008c039800509b6003402f8ac901ee2cac58f865101322cf44d8405f80124ba4011807300be3edc01ec03d00e5017e004913303ea01cc00284db0a7a1584033882c803b007400480050b02542202ac023001a0414024403781ce08ba00ec009000a01540118105001a369400e808517721b340a2401d803a3bc47ac834106b9007602a800d0046041467c8fd702c63f746d280c9006e007202ad2f306b900de0b380848047002409f81c9000a13ec09f81c900462b54004813f039200dc899802300be018429b8ac90e4215145758103022201540008ae90d624e7a030c0370046017c0048653027e))) (q (ReplayFast.packedGroup 6 0x2ac0394009802201f403b8015001a00240c1804f168d0026004801100fa01dc26d807b0b820eb404181270182011c052400d802201f40068043002201f403b928d079e03340c18bf50bde26d2006c015063a00240088533028e01f42b7858100320034079801b012a39ac32d88691bf9006e0088581063a0024299807d02fe032c7e54019a51a006ca97806d02fd0036192801100fa003400c918b23b6009c01f8547005100660b99189239e120c01f4015828e007400a828300c2003c008807d237a05cc0a991bf0032471200ac0110b0215bc030800f00fa155c67c8015050640fc8e18fd3237e433c02d80d309aa037c440401d80c2004403e801d003e01ec1419106803f004403e80770306067200ec013002201f403b8129003a060c1e7401d802201f40098129001e00660358144802b004432d807d00ee30e479f801d007202d411688bc802300640108087008a00546178011092e2ef43038489003e4fda010c019002200843038045042a00c47bc80db003f01fc00a8489002219ac00f8e5d266a19548cd4031802200640108045042a26d2010c0f9003201fc03c803d0e121acc01080310772133401b800b009630342a980ef186e069c050404b80fe004402b801f232100de01080f900621334268807f045e3ac40bb9046806300f435980790e121c1403f80110062007c5a3822f045a46746898e99200e05dc5a280ed23f601bc8ee403180fe00c2010c07f00222b640639193004200c68c58d13168d008603f85d70ba6002c74c91948033016403f83cf00323d4405d80f1006e00842688030806f004403f83cf0186462a00cc01100fe006401080310286007a018c011018d00860b6918e8033004403f83cf0032031c8c54019802a01fc1e791db23b201dc01b86b1099e03dc2a290430afa4d1c000401580fe004c04e8015010e011401080190061008600882150096031c87c401980ee14dc2a28020802b004c00c8015008a104a00ac019002a00c600882150062030487c881d013100c600882d9003e43e41038b488033004468983d125ce26d200ac011042a03e42ac88cb221603ec87c4011803200549a3801100fe045c394802d01ca02bc1e894690cfe008e00590e50202027a00cd309002b006403f8011002a36840058e6100460f440808ad9047240c200ac031002a01fc1e880190022008e5a389b5008a2fd200ac01100fe0064050831b2bee003c0118077010e020c01b80450d664b5c1898259002a2334058813700d204ec08e8089050a26d2034c0dd084a428a00ac077006e1acc04385570fca065c2c384070029008e008807f0032028400580690102444c58685530dfa00940d190c50046040406a4081810208e40cc40a1801601a4056809f01a20684022853705b20282034d03f194246fc0c891c0806301fc33c401980fe0f3c07580190c62170c00889b48033021c0714011820e3ae40088065017e00dc018906e8023041c034822d233a404c6898e991d62006400880fd01e2040c883866b013d040e8e381032095041e75c819300ca02fc01b87050e120562075c0eb030901fe032807f009a00dc03b8058820713440564101801602042ec947081cf05dc15b91c280b30164071c0f9079e038c56c86791962199c0b691de80b3019401b87070e0a03e4080805901cd040605f80f901d6370c0b680fd833e462a07dc4cd018d03e60788065017e01fc01b804d0e0a1c1c07c92cf002601640c28e61046e4b7a07cc0f100fe17a473040f181e2398207bc5370a8a03e403b858881df05dc33d40eda3be1c5c8df40eb82da057c8e4409d82a205ac0b791cd07964762038c0eb00e202748c340eb80e202747c391c481cf054400940e3824a050456440dd80ee3c9206cc6c50d8e001a002c00502ad01be002806e803f001400f40d7800a04ca004c13100110356002833c819b0024002812e817302e400440c9800a37ca063c00516b9030e0028a52818300145b040bf90ba002205ac773001102ce0028f8a815b001461040ab800a45d2054c005189102967968008814300144a2409f800a24c204ec005124d02660028b38812f001474e4095800a141a049c00512b90246a828008811705a40044089aa4e0022043c6f3001101fe4b8800880fb13dc0044079a4fa002203bc71f001101ae36e800880cf1b6c00440658d9a0022031c00515290186002833880bb00140e84055800a2a72029c005153501460028a9e809b18ac00440458c5a0022020c6ed001100f63788008806f1bbc00440358dc60022019c005178d00be00282ee8053001454b4007800e2c0a010c0f90b09004e004801300424434014862d00e6082401740218012004c010862b0053479c122918c804300a40fd80090026479c3168021005d00a68098028805f0014114918c8053002c11d918c80470c8c08189508027004c8f180230052004c8f1815f0796472a014c0090026478c4b8885d02be05b48e591d70bde002c6e194ba804705b48eb4013802613ea00ec9751e7e002436e85bd01b1004e00280090e3e01cc01480231fb2007437786f30d9a4634009862d0452082488690132b8d00a60028a532319008e00481052a5e1c7c74581bd01c6514c8e5809109ee1e8c1e88136803b002427b918d002700145298e8b2b8e091411f91e7221a004c65b80430bde) (q (ReplayFast.packedGroup 5 0xc08b80010022000c03a80e5001e01ac05385bf136900060018117005a1ca400b80a3015e00447a88075268e004c38287070e12031400a867d1dca006c04780010bfe4a34734924908d100060018117005a005c0158729015e0044009870901ae0394984800f00ea019c053801504ce1c1c06285a10cfa006403b87050be60004006813880030054001811701ca00b4394800f002201d40098067014e17cc10f87090e0e031400b802b015e035c7a89347000201dc00484db01b2002c419882d0166122420783892b42018c0038093000a03d200dc003022e1ca4057801100261c240729309001e01d403380a7002a1c1c06285a10cfa0064382901d053100660168017000600ac05780d7001e028c03a808d01fe3be403840158006045c016801700561ca4057801100261c2406b80672612003c072822b0cfe033c068809f16b1004e0018729022e010403280af005608ac5a340098006045c0158729015e002480e8dcd136900260098003001201143948bff015e37345a340098c8e00540458011034a06540044015802a004c809800326121ca408b80af014619fc1e780250045005605c80190005004e001801300ee045c394802b015e2ebc05a822b0225004e0018013002a0134022821500333ac44da40158022000c009806b00ea045c394802d01ca48a4946800f0086029c2de8bae802700545d78b7d00061ca40578117005a00aca2e822b07a219fc0688bb2801b4b44253400b80e6053402940099cd20242001c011001213ec0018065009a01040d487090e0a2d1c75c81590019000e001800b002601cc16780510136089402782830e39004e40e800b8012004c029800b15d5004e29e802915b2002e112832d0026002a006c215008e030c87c40038012000c00a804500ba04140d4800d1fba3e4430880d48007000c00d4013a33a404c883400380320024008805d020a00347c88f7101aa02a43058fdd0816100c0098fd70006134c4d78072801b017466a803b044a002c8ce822f001a433c04b80e680330024008801d006a041400c805d1fba00cc7c8401d80ca0104026801b8012005627d80108013004403b807d0012041400a80b50306006c039801d1f42082402a8ad702f62b2a00ecbf500f64a34042401b802a01dc05a80090033511c039846f01550056008807d079e0044004801919aa005403e80e9023646fa00cc0110012041400a8fd3012a03247c8807d079e3f5c7b880e1002602f4039856f1fb613540148ad902960604111401580220024082807d001a012402f801100120034082807d1ee23f5c07080130ade3f6c26a807300520b9c0a5400d865a) (ReplayFast.packedGroup 0 0x2f000601d43948117015e00ac072800f0002001405b822a800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37782 : (runProg 6 (evenMask 217) (s37782,get4 s37782 0) p37782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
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
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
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
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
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
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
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
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h20 h27 h28 h30 h46 h56 h63 h64 h68 h76 h84 h88 h90 h91 h103 h106 h107 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37782 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,Z7167,(R u1 Z4 1)⟩,⟨Z869,Z4627,Z7791,Z869⟩,⟨Z1850,(R Z5390 u90 90),Z1850,Z1850⟩,⟨Z2663,Z6350,Z2663,Z2663⟩⟩,⟨⟨Z288,Z3866,(R Z7321 u88 88),Z288⟩,⟨Z1107,(R (R Z4813 u12 12) u76 76),Z1107,Z1107⟩,⟨(R u7 Z1993 7),(R (R Z5621 u107 107) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z6532 u88 88),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4099,(R Z7518 u88 88),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z4933 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2293 u76 76) u107 107),Z5741,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u126 Z3199 126),Z6904,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z705,Z4416,Z7657,Z705⟩,⟨(R u65 Z1700 65),(R (R Z5268 u106 106) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2498,Z6050,Z2498,Z2498⟩,⟨Z3454,(R Z7057 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3739,(R Z7216 u88 88),(R u65 Z26 65)⟩,⟨(R u27 (R u20 Z919 20) 27),(R Z4679 u117 117),Z7832,(R u27 (R u20 Z919 20) 27)⟩,⟨Z1893,(R Z5512 u107 107),Z1893,Z1893⟩,⟨(R u56 Z2683 56),Z6404,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z3974 u12 12) u76 76),(R Z7357 u28 28),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2078 u103 103),Z5656,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2947 57),Z6600,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z605,(R Z4219 u107 107),Z7559,Z605⟩,⟨(R u126 Z1542 126),(R Z5023 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2342,(R Z5769 u106 106),Z2342,Z2342⟩,⟨(R u126 Z3303 126),Z6933,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4463,(R Z7709 u88 88),(R u71 Z745 71)⟩,⟨Z1741,(R Z5288 u117 117),Z1741,Z1741⟩,⟨(R u121 Z2535 121),Z6124,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3531,(R Z7085 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3783,(R Z7249 u28 28),(R u1 Z42 1)⟩,⟨(R u20 Z983 20),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1945 u46 46),(R Z5551 u107 107),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2741 u61 61),Z6442,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z4006 u12 12) u76 76),Z7419,(R u7 (R u4 Z341 4) 7)⟩,⟨(R u56 Z1191 56),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2145,Z5680,Z2145,Z2145⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6650,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z649,(R Z4272 u90 90),(R Z7593 u28 28),Z649⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5199 u90 90) u107 107),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u63 Z2409 63),(R Z5802 u107 107),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3352,(R Z6972 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z788,Z4524,(R Z7737 u28 28),Z788⟩,⟨(R Z1788 u3 3),(R (R Z5343 u90 90) u107 107),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2598,Z6208,Z2598,Z2598⟩,⟨Z3596,Z7105,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3830,Z7285,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z4778 u12 12) u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1963,(R Z5594 u117 117),Z1963,Z1963⟩,⟨(R u126 Z2818 126),(R Z6500 u88 88),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4032 u12 12) u76 76),Z7484,(R u65 Z422 65)⟩,⟨(R Z1312 u28 28),(R (R Z4877 u12 12) u76 76),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2245,(R Z5717 u107 107),Z2245,Z2245⟩,⟨Z3107,Z6884,Z3107,Z3107⟩⟩,⟨⟨Z684,(R (R Z4300 u90 90) u117 117),Z7619,Z684⟩,⟨Z1655,Z5241,Z1655,Z1655⟩,⟨(R (R Z2475 u46 46) u64 64),Z5841,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3413,Z7008,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z825 1),(R Z4584 u106 106),(R Z7757 u28 28),(R u1 Z825 1)⟩,⟨(R u4 Z1827 4),(R Z5367 u90 90),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2642,Z6284,Z2642,Z2642⟩,⟨Z3647,Z7138,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3712,Z7181,(R u1 Z14 1)⟩,⟨(R u20 Z879 20),Z4643,Z7801,(R u20 Z879 20)⟩,⟨Z1858,(R Z5395 u90 90),Z1858,Z1858⟩,⟨(R u56 Z2667 56),(R Z6360 u88 88),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z292,Z3875,Z7326,Z292⟩,⟨Z1112,(R (R Z4818 u12 12) u76 76),Z1112,Z1112⟩,⟨Z2030,Z5627,Z2030,Z2030⟩,⟨(R u56 Z2885 56),(R Z6550 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4115,(R Z7523 u28 28),(R (R Z491 u90 90) u106 106)⟩,⟨Z1484,Z4979,Z1484,Z1484⟩,⟨Z2308,(R (R Z5753 u106 106) u107 107),Z2308,Z2308⟩,⟨(R u126 Z3203 126),Z6916,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4431 u106 106),(R (R Z7689 u28 28) u88 88),(R u7 Z714 7)⟩,⟨Z1712,(R Z5272 u106 106),Z1712,Z1712⟩,⟨Z2503,(R Z6060 u88 88),Z2503,Z2503⟩,⟨Z3469,Z7067,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3757,Z7220,(R u65 Z30 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4696 u117 117),Z7845,(R (R Z964 u84 84) u91 91)⟩,⟨Z1902,(R Z5517 u117 117),Z1902,Z1902⟩,⟨Z2695,(R Z6410 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z3983 u12 12) u76 76),Z7365,(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z4840 u12 12) u76 76) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,(R (R Z5663 u106 106) u107 107),Z2083,Z2083⟩,⟨(R u121 Z2951 121),Z6616,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z623,Z4230,Z7576,Z623⟩,⟨Z1555,Z5034,Z1555,Z1555⟩,⟨Z2347,(R Z5777 u106 106),Z2347,Z2347⟩,⟨Z3318,Z6942,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z751 71),(R Z4475 u106 106),(R Z7716 u88 88),(R u71 Z751 71)⟩,⟨Z1754,(R Z5294 u117 117),Z1754,Z1754⟩,⟨Z2560,Z6148,Z2560,Z2560⟩,⟨Z3566,Z7091,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3789,(R Z7255 u28 28),(R u65 Z67 65)⟩,⟨Z1023,(R (R Z4746 u12 12) u76 76),Z1023,Z1023⟩,⟨(R Z1950 u46 46),Z5561,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6448,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4011 u12 12) u76 76) u106 106),(R Z7437 u88 88),(R u71 Z362 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R (R Z4861 u12 12) u76 76) u106 106),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R Z2161 u46 46),(R Z5689 u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6672,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z653,(R (R Z4280 u90 90) u107 107),Z7598,Z653⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5203 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2423,(R Z5809 u107 107),Z2423,Z2423⟩,⟨Z3372,Z6979,Z3372,Z3372⟩⟩,⟨⟨Z800,Z4547,(R Z7741 u28 28),Z800⟩,⟨(R (R Z1813 u103 103) u107 107),(R (R Z5348 u90 90) u117 117),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨Z2608,Z6232,Z2608,Z2608⟩,⟨Z3616,(R Z7119 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3837,Z7289,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R (R (R Z4785 u12 12) u76 76) u90 90),Z1076,Z1076⟩,⟨Z1971,Z5601,Z1971,Z1971⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6508 u88 88),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4042 u12 12) u76 76),Z7492,(R u65 Z430 65)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R Z4883 u12 12) u76 76),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨Z2253,(R (R Z5721 u107 107) u117 117),Z2253,Z2253⟩,⟨Z3117,Z6888,Z3117,Z3117⟩⟩,⟨⟨Z690,Z4371,Z7627,Z690⟩,⟨Z1659,(R Z5248 u106 106),Z1659,Z1659⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5853 u117 117),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3422,Z7024,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z843 65),(R Z4598 u107 107),(R Z7763 u28 28),(R u65 Z843 65)⟩,⟨Z1832,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1832,Z1832⟩,⟨Z2646,Z6300,Z2646,Z2646⟩,⟨Z3661,Z7148,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3722,Z7193,(R (R u1 Z18 1) u3 3)⟩,⟨Z909,Z4655,Z7823,Z909⟩,⟨(R Z1868 u68 68),(R Z5401 u90 90),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6376,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨Z296,Z3879,Z7331,Z296⟩,⟨(R Z1124 u88 88),(R (R (R Z4822 u12 12) u76 76) u117 117),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u56 Z2044 56),(R Z5634 u117 117),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R u56 Z2899 56) u64 64),Z6572,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R Z4192 u90 90),(R Z7528 u28 28),(R (R Z515 u3 3) u12 12)⟩,⟨Z1495,Z5007,Z1495,Z1495⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R (R Z5757 u106 106) u107 107) u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u126 Z3208 126),Z6923,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4442,(R (R Z7694 u28 28) u88 88),(R u7 Z722 7)⟩,⟨Z1726,(R Z5278 u107 107),Z1726,Z1726⟩,⟨Z2507,Z6089,Z2507,Z2507⟩,⟨Z3510,(R Z7072 u28 28),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R (R Z7238 u28 28) u88 88),(R u65 Z34 65)⟩,⟨(R Z969 u91 91),(R Z4716 u117 117),Z7851,(R Z969 u91 91)⟩,⟨(R Z1922 u117 117),Z5525,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6420,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R (R Z3988 u12 12) u76 76) u90 90),Z7391,(R (R u71 Z333 71) u103 103)⟩,⟨(R u71 Z1167 71),(R (R (R Z4845 u12 12) u76 76) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2093 57),(R (R Z5668 u106 106) u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2956 121),Z6632,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z631,(R Z4240 u117 117),(R Z7584 u88 88),Z631⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z5047 u117 117),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R u126 Z2388 126),(R Z5789 u107 107),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3322,Z6959,Z3322,Z3322⟩⟩,⟨⟨Z768,Z4490,(R Z7726 u88 88),Z768⟩,⟨Z1761,Z5301,Z1761,Z1761⟩,⟨Z2576,Z6180,Z2576,Z2576⟩,⟨Z3572,(R Z7096 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3806,Z7262,(R u65 Z71 65)⟩,⟨Z1044,(R (R Z4770 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1954,Z5567,Z1954,Z1954⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6468,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z387,(R (R Z4018 u12 12) u76 76),(R Z7445 u28 28),Z387⟩,⟨(R u57 Z1242 57),(R (R (R Z4866 u12 12) u76 76) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,(R Z5698 u117 117),Z2198,Z2198⟩,⟨Z3071,Z6688,Z3071,Z3071⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4286 u90 90),Z7605,(R (R Z675 u30 30) u46 46)⟩,⟨Z1635,Z5223,Z1635,Z1635⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z5819 u117 117),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3380,(R Z6985 u88 88),Z3380,Z3380⟩⟩,⟨⟨(R Z807 u76 76),(R Z4559 u106 106),(R Z7746 u28 28),(R Z807 u76 76)⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z5354 u90 90) u107 107),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2613,Z6248,Z2613,Z2613⟩,⟨Z3620,(R Z7126 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z247,Z3854,Z7295,Z247⟩,⟨Z1082,(R (R (R (R Z4789 u12 12) u76 76) u90 90) u106 106),Z1082,Z1082⟩,⟨Z1975,(R (R Z5608 u106 106) u107 107),Z1975,Z1975⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z6518 u88 88),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨Z447,Z4056,Z7499,Z447⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z4889 u12 12) u76 76),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2264 u12 12),Z5727,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3121,Z6893,Z3121,Z3121⟩⟩,⟨⟨Z695,Z4390,Z7631,Z695⟩,⟨(R u1 Z1675 1),(R Z5254 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2487,Z5886,Z2487,Z2487⟩,⟨Z3430,(R Z7043 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4606 u107 107) u117 117),(R Z7767 u28 28),(R u65 Z851 65)⟩,⟨(R u4 Z1836 4),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2652,Z6316,Z2652,Z2652⟩,⟨Z3670,Z7153,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,Z7203,(R u65 Z22 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4666,Z7828,(R (R Z914 u84 84) u90 90)⟩,⟨Z1873,(R Z5410 u90 90),Z1873,Z1873⟩,⟨(R u56 Z2678 56),Z6392,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u7 Z306 7),Z3883,Z7340,(R u7 Z306 7)⟩,⟨(R Z1128 u88 88),(R (R Z4830 u12 12) u76 76),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2069,(R Z5648 u117 117),Z2069,Z2069⟩,⟨(R u57 Z2935 57),Z6584,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4214 u106 106),Z7544,(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u126 Z1530 126),(R Z5015 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2325,(R Z5763 u106 106),Z2325,Z2325⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z6928,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4450,(R Z7703 u88 88),(R u71 Z736 71)⟩,⟨Z1735,(R Z5283 u107 107),Z1735,Z1735⟩,⟨(R u57 Z2521 57),Z6104,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3519,Z7078,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3776,(R Z7244 u88 88),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u20 (R u4 Z976 4) 20),(R (R Z4738 u12 12) u76 76),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨Z1928,(R Z5544 u106 106),Z1928,Z1928⟩,⟨Z2731,Z6428,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z3998 u12 12) u76 76),(R Z7413 u28 28),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R (R Z4851 u12 12) u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2102 57),(R Z5674 u107 107),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2961 121),Z6640,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z641,(R Z4263 u90 90),(R Z7589 u28 28),Z641⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5195 u90 90),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2402,(R Z5794 u107 107),Z2402,Z2402⟩,⟨Z3333,Z6964,Z3333,Z3333⟩⟩,⟨⟨(R Z780 u12 12),(R Z4500 u117 117),(R Z7731 u88 88),(R Z780 u12 12)⟩,⟨Z1765,(R (R Z5336 u90 90) u117 117),Z1765,Z1765⟩,⟨Z2585,Z6200,Z2585,Z2585⟩,⟨Z3591,Z7101,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z157 4) 20),Z3826,Z7273,(R u20 (R u4 Z157 4) 20)⟩,⟨Z1051,(R (R (R Z4774 u12 12) u76 76) u106 106),Z1051,Z1051⟩,⟨Z1959,Z5579,Z1959,Z1959⟩,⟨(R u62 Z2790 62),Z6488,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4024 u12 12) u76 76),Z7466,(R u1 Z402 1)⟩,⟨(R u121 Z1280 121),(R (R (R Z4871 u12 12) u76 76) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2212 u59 59),(R Z5711 u106 106),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3102,Z6705,Z3102,Z3102⟩⟩,⟨⟨Z679,(R Z4292 u90 90),Z7613,Z679⟩,⟨Z1644,Z5235,Z1644,Z1644⟩,⟨Z2459,(R Z5828 u117 117),Z2459,Z2459⟩,⟨Z3386,(R Z6997 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z811,(R Z4571 u106 106),(R Z7750 u28 28),Z811⟩,⟨Z1821,(R Z5361 u90 90),Z1821,Z1821⟩,⟨Z2632,Z6264,Z2632,Z2632⟩,⟨Z3641,(R Z7132 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z269,Z3861,Z7308,Z269⟩,⟨(R Z1098 u30 30),(R (R (R Z4793 u12 12) u76 76) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1986 7),(R (R Z5613 u106 106) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R Z6526 u88 88),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z460,Z4075,(R (R Z7512 u28 28) u88 88),Z460⟩,⟨Z1447,(R (R (R Z4899 u12 12) u76 76) u117 117),Z1447,Z1447⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z5734 u117 117),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z6897,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z701,Z4403,(R Z7638 u88 88),Z701⟩,⟨(R u65 Z1692 65),Z5262,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2491,Z6036,Z2491,Z2491⟩,⟨Z3446,Z7053,Z3446,Z3446⟩⟩,⟨⟨Z859,(R Z4616 u107 107),Z7778,Z859⟩,⟨Z1845,(R (R Z5384 u90 90) u107 107),Z1845,Z1845⟩,⟨Z2659,Z6332,Z2659,Z2659⟩,⟨Z3689,Z7158,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3707,Z7168,(R u1 Z5 1)⟩,⟨Z873,Z4631,Z7796,Z873⟩,⟨Z1852,(R Z5391 u90 90),Z1852,Z1852⟩,⟨Z2664,Z6352,Z2664,Z2664⟩⟩,⟨⟨Z289,Z3868,(R Z7322 u28 28),Z289⟩,⟨Z1108,(R (R Z4815 u12 12) u76 76),Z1108,Z1108⟩,⟨(R u7 Z1995 7),(R Z5623 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u56 Z2879 56),(R Z6536 u28 28),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4100,(R Z7520 u88 88),(R (R Z488 u76 76) u106 106)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z4942 u90 90) u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5743 u117 117),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u126 Z3200 126),Z6905,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4422,Z7669,(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),(R Z5269 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2500,Z6052,Z2500,Z2500⟩,⟨Z3455,Z7060,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3741,(R Z7217 u28 28),(R u65 Z27 65)⟩,⟨(R u27 (R u20 Z922 20) 27),Z4687,Z7834,(R u27 (R u20 Z922 20) 27)⟩,⟨Z1894,Z5513,Z1894,Z1894⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z6406 u88 88),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z3975 u12 12) u76 76),(R Z7358 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R (R Z4836 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2079 u103 103) u120 120),Z5658,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),Z6602,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨Z609,Z4223,Z7561,Z609⟩,⟨(R u126 Z1546 126),(R (R Z5025 u107 107) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2344,(R (R Z5770 u106 106) u117 117),Z2344,Z2344⟩,⟨(R u126 Z3306 126),Z6934,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4464,(R Z7713 u88 88),(R u71 Z746 71)⟩,⟨Z1744,Z5290,Z1744,Z1744⟩,⟨(R u121 Z2541 121),(R Z6128 u88 88),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3534,Z7088,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3784,(R Z7250 u28 28),(R u1 Z43 1)⟩,⟨(R u20 (R u4 Z986 4) 20),(R (R Z4743 u12 12) u76 76),(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨Z1947,(R Z5553 u107 107),Z1947,Z1947⟩,⟨(R Z2743 u61 61),Z6444,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4007 u12 12) u76 76),Z7421,(R u7 Z342 7)⟩,⟨(R u20 Z1193 20),(R (R Z4857 u12 12) u76 76),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2151,(R Z5683 u117 117),Z2151,Z2151⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6652,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z650,(R (R Z4275 u90 90) u106 106),(R Z7594 u28 28),Z650⟩,⟨Z1606,(R Z5200 u90 90),Z1606,Z1606⟩,⟨(R u63 Z2411 63),(R (R Z5803 u107 107) u117 117),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3353,Z6973,Z3353,Z3353⟩⟩,⟨⟨Z794,Z4527,(R Z7738 u28 28),Z794⟩,⟨(R Z1789 u3 3),(R Z5344 u90 90),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2602,Z6212,Z2602,Z2602⟩,⟨Z3613,(R Z7107 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3831,Z7286,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1073 u117 117),(R (R Z4779 u12 12) u76 76),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1965,(R Z5598 u106 106),Z1965,Z1965⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6502 u88 88),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4034 u12 12) u76 76) u117 117),Z7489,(R u65 Z424 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z4878 u12 12) u76 76),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2247,(R Z5718 u107 107),Z2247,Z2247⟩,⟨Z3114,Z6885,Z3114,Z3114⟩⟩,⟨⟨Z686,(R Z4306 u90 90),Z7623,Z686⟩,⟨(R Z1656 u88 88),Z5242,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5843 u117 117),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3415,Z7018,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z828 1),(R Z4590 u107 107),(R Z7759 u28 28),(R u1 Z828 1)⟩,⟨(R u4 Z1828 4),(R Z5368 u90 90),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2643,Z6289,Z2643,Z2643⟩,⟨Z3651,Z7145,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3713,Z7185,(R u1 Z15 1)⟩,⟨Z881,Z4644,Z7808,Z881⟩,⟨Z1861,(R Z5397 u90 90),Z1861,Z1861⟩,⟨(R u20 Z2670 20),(R Z6362 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z293,Z3876,Z7327,Z293⟩,⟨Z1119,(R (R Z4819 u12 12) u76 76),Z1119,Z1119⟩,⟨(R u56 Z2038 56),(R Z5628 u117 117),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u56 Z2888 56),(R Z6552 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4116,(R Z7524 u28 28),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1485,Z4991,Z1485,Z1485⟩,⟨Z2310,(R (R Z5754 u106 106) u107 107),Z2310,Z2310⟩,⟨(R u126 Z3204 126),Z6918,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4434 u107 107),(R (R Z7690 u28 28) u88 88),(R u7 Z716 7)⟩,⟨Z1720,(R (R Z5273 u106 106) u117 117),Z1720,Z1720⟩,⟨Z2504,Z6068,Z2504,Z2504⟩,⟨Z3470,Z7068,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,Z7222,(R u65 Z31 65)⟩,⟨(R Z966 u84 84),Z4703,Z7847,(R Z966 u84 84)⟩,⟨(R Z1919 u103 103),Z5519,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2700,(R Z6412 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z3984 u12 12) u76 76),Z7380,(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R (R Z4842 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),(R Z5664 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2953 121),Z6620,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z625,Z4231,(R (R Z7578 u28 28) u88 88),Z625⟩,⟨(R u63 Z1557 63),Z5036,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u126 Z2377 126),(R (R Z5779 u106 106) u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3319,Z6945,Z3319,Z3319⟩⟩,⟨⟨Z754,(R Z4478 u107 107),(R Z7717 u88 88),Z754⟩,⟨Z1757,Z5296,Z1757,Z1757⟩,⟨Z2563,Z6168,Z2563,Z2563⟩,⟨Z3568,Z7092,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3801,(R Z7256 u28 28),(R u65 Z68 65)⟩,⟨Z1032,(R (R (R Z4747 u12 12) u76 76) u117 117),Z1032,Z1032⟩,⟨Z1951,(R Z5562 u117 117),Z1951,Z1951⟩,⟨(R u62 Z2777 62),(R Z6452 u88 88),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4012 u12 12) u76 76) u106 106),(R Z7440 u88 88),(R u71 Z364 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R (R (R Z4862 u12 12) u76 76) u106 106),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R Z2162 u46 46),Z5691,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6677,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z654,(R Z4282 u90 90),Z7601,Z654⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5204 u90 90) u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2431,(R (R Z5812 u107 107) u117 117),Z2431,Z2431⟩,⟨Z3373,Z6981,Z3373,Z3373⟩⟩,⟨⟨Z804,Z4548,(R Z7743 u28 28),Z804⟩,⟨(R Z1814 u103 103),(R Z5350 u90 90),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2610,Z6236,Z2610,Z2610⟩,⟨Z3617,(R Z7121 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3839,Z7292,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,(R (R (R Z4786 u12 12) u76 76) u90 90),Z1077,Z1077⟩,⟨Z1972,Z5602,Z1972,Z1972⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6512 u88 88),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4043 u12 12) u76 76),Z7494,(R u65 Z431 65)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R Z4884 u12 12) u76 76),(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨Z2254,(R Z5723 u107 107),Z2254,Z2254⟩,⟨Z3118,Z6889,Z3118,Z3118⟩⟩,⟨⟨Z691,Z4379,Z7628,Z691⟩,⟨(R u1 Z1663 1),(R Z5249 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2481,Z5855,Z2481,Z2481⟩,⟨Z3424,Z7026,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z845 65),(R Z4602 u107 107),(R Z7764 u28 28),(R u65 Z845 65)⟩,⟨(R u4 Z1833 4),(R (R Z5374 u90 90) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2647,Z6304,Z2647,Z2647⟩,⟨Z3663,Z7149,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3725,Z7194,(R u65 Z19 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4656,Z7824,(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1869 u68 68),(R (R Z5404 u90 90) u117 117),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u20 Z2675 20),Z6380,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z297,Z3880,(R Z7333 u28 28),Z297⟩,⟨(R Z1125 u88 88),(R (R Z4824 u12 12) u76 76),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u56 Z2047 56),(R Z5639 u117 117),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u56 Z2900 56) u64 64),Z6576,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4199,(R Z7529 u28 28),(R (R Z540 u76 76) u91 91)⟩,⟨Z1496,(R Z5008 u117 117),Z1496,Z1496⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5759 u106 106) u107 107),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u126 Z3209 126),Z6924,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4443,(R (R Z7695 u28 28) u88 88),(R u7 Z723 7)⟩,⟨Z1729,(R Z5279 u107 107),Z1729,Z1729⟩,⟨(R u57 Z2509 57),Z6092,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3512,Z7074,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z35,Z3763,(R Z7240 u88 88),Z35⟩,⟨(R u20 Z971 20),(R (R Z4734 u12 12) u76 76),Z7852,(R u20 Z971 20)⟩,⟨(R (R Z1923 u103 103) u117 117),Z5527,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6422,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z334,(R (R Z3994 u12 12) u76 76),Z7392,Z334⟩,⟨(R u71 Z1169 71),(R (R Z4847 u12 12) u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),(R Z5670 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2957 121),Z6634,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z632,Z4247,(R Z7586 u88 88),Z632⟩,⟨Z1581,Z5049,Z1581,Z1581⟩,⟨(R u126 Z2390 126),(R Z5790 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3323,(R Z6960 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z774,Z4491,(R Z7727 u88 88),Z774⟩,⟨(R Z1762 u106 106),(R Z5303 u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2581,Z6184,Z2581,Z2581⟩,⟨Z3574,(R Z7097 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3808,Z7267,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R (R Z4771 u12 12) u76 76),Z1046,Z1046⟩,⟨Z1955,(R Z5568 u117 117),Z1955,Z1955⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6472,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4019 u12 12) u76 76),(R Z7446 u28 28),(R u1 Z389 1)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R (R Z4868 u12 12) u76 76) u107 107),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2204,Z5700,Z2204,Z2204⟩,⟨(R (R Z3092 u59 59) u64 64),Z6694,(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4287 u90 90),Z7607,(R (R Z676 u30 30) u46 46)⟩,⟨Z1638,(R Z5225 u106 106),Z1638,Z1638⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),Z5821,(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z3382,(R Z6990 u88 88),Z3382,Z3382⟩⟩,⟨⟨Z808,(R Z4562 u106 106),(R Z7747 u28 28),Z808⟩,⟨Z1818,(R Z5355 u90 90),Z1818,Z1818⟩,⟨Z2619,(R Z6252 u88 88),Z2619,Z2619⟩,⟨Z3632,(R Z7128 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z263,Z3858,Z7299,Z263⟩,⟨Z1088,(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),Z1088,Z1088⟩,⟨Z1976,(R Z5609 u106 106),Z1976,Z1976⟩,⟨(R u63 Z2836 63),(R Z6521 u88 88),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z450,(R Z4060 u90 90),Z7500,Z450⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z4890 u12 12) u76 76) u117 117),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R Z2267 u12 12),(R Z5728 u117 117),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3123,Z6894,Z3123,Z3123⟩⟩,⟨⟨Z696,Z4391,Z7632,Z696⟩,⟨(R u1 Z1677 1),(R Z5258 u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2488,(R Z5910 u88 88),Z2488,Z2488⟩,⟨Z3441,Z7045,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4607 u107 107) u117 117),(R Z7768 u28 28),(R u65 Z853 65)⟩,⟨(R u4 Z1837 4),(R (R Z5380 u90 90) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2655,Z6320,Z2655,Z2655⟩,⟨Z3671,Z7154,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R Z7204 u88 88),(R u65 Z23 65)⟩,⟨(R Z915 u90 90),Z4667,Z7829,(R Z915 u90 90)⟩,⟨Z1874,(R (R Z5413 u90 90) u117 117),Z1874,Z1874⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6394,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨(R u7 Z315 7),Z3884,(R Z7348 u88 88),(R u7 Z315 7)⟩,⟨Z1129,(R (R Z4831 u12 12) u76 76),Z1129,Z1129⟩,⟨Z2071,(R Z5653 u106 106),Z2071,Z2071⟩,⟨(R u57 Z2936 57),Z6588,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4215 u106 106),Z7547,(R (R Z545 u91 91) u107 107)⟩,⟨(R u126 Z1535 126),(R (R Z5017 u106 106) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2334,(R (R Z5764 u106 106) u117 117),Z2334,Z2334⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z6929,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),Z4451,(R Z7705 u88 88),(R u71 Z739 71)⟩,⟨Z1736,Z5285,Z1736,Z1736⟩,⟨(R u57 Z2522 57),Z6114,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3524,Z7081,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3778,(R Z7245 u88 88),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u20 Z977 20),(R (R Z4739 u12 12) u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1931,(R Z5545 u106 106),Z1931,Z1931⟩,⟨Z2732,Z6430,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z3999 u12 12) u76 76),Z7415,(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),(R (R Z4852 u12 12) u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),(R Z5675 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2962 121),Z6644,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z644,(R Z4266 u90 90),(R Z7590 u28 28),Z644⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5196 u90 90),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u63 Z2404 63),(R Z5796 u107 107),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3335,Z6965,Z3335,Z3335⟩⟩,⟨⟨Z782,Z4506,(R Z7732 u88 88),Z782⟩,⟨Z1768,(R Z5340 u90 90),Z1768,Z1768⟩,⟨Z2586,Z6202,Z2586,Z2586⟩,⟨Z3593,Z7102,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),Z3827,Z7275,(R u20 (R u4 Z160 4) 20)⟩,⟨Z1054,(R (R (R Z4775 u12 12) u76 76) u107 107),Z1054,Z1054⟩,⟨Z1960,Z5587,Z1960,Z1960⟩,⟨(R u62 Z2792 62),Z6492,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4026 u12 12) u76 76),Z7470,(R u65 Z415 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2242,(R Z5712 u106 106),Z2242,Z2242⟩,⟨Z3103,Z6708,Z3103,Z3103⟩⟩,⟨⟨Z680,(R Z4294 u90 90),Z7614,Z680⟩,⟨Z1651,(R Z5237 u106 106),Z1651,Z1651⟩,⟨Z2461,Z5830,Z2461,Z2461⟩,⟨Z3388,(R Z7000 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4574 u106 106) u117 117),(R Z7751 u28 28),(R u1 Z814 1)⟩,⟨(R u4 Z1822 4),(R (R Z5363 u90 90) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2634 u59 59),Z6268,(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3642,(R Z7134 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z270,Z3862,(R Z7309 u88 88),Z270⟩,⟨(R Z1100 u30 30),(R (R (R Z4794 u12 12) u76 76) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1987 7),(R Z5615 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2874 u103 103) u117 117) u120 120),(R Z6528 u88 88),(R (R (R Z2874 u103 103) u117 117) u120 120),(R (R (R Z2874 u103 103) u117 117) u120 120)⟩⟩,⟨⟨(R Z461 u12 12),Z4079,(R Z7513 u88 88),(R Z461 u12 12)⟩,⟨Z1461,(R Z4927 u106 106),Z1461,Z1461⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z5736,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3195 126),Z6898,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z702,(R Z4407 u117 117),(R Z7643 u28 28),Z702⟩,⟨(R u65 Z1694 65),Z5263,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2493,Z6037,Z2493,Z2493⟩,⟨Z3449,Z7054,Z3449,Z3449⟩⟩,⟨⟨Z864,Z4622,Z7779,Z864⟩,⟨Z1846,(R (R Z5385 u90 90) u107 107),Z1846,Z1846⟩,⟨Z2660,Z6337,Z2660,Z2660⟩,⟨Z3690,Z7163,Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3708,Z7170,(R u1 Z7 1)⟩,⟨(R u20 Z875 20),(R Z4635 u117 117),Z7798,(R u20 Z875 20)⟩,⟨Z1855,(R Z5392 u90 90),Z1855,Z1855⟩,⟨Z2665,Z6356,Z2665,Z2665⟩⟩,⟨⟨Z290,Z3873,Z7323,Z290⟩,⟨Z1109,(R (R (R Z4816 u12 12) u76 76) u106 106),Z1109,Z1109⟩,⟨(R u7 Z1996 7),Z5625,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u56 Z2881 56),(R Z6538 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4103,(R Z7521 u88 88),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1472 u30 30) u61 61),Z4967,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2295,Z5745,Z2295,Z2295⟩,⟨(R u126 Z3201 126),(R Z6906 u88 88),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4427,Z7674,(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),(R Z5270 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2501,Z6056,Z2501,Z2501⟩,⟨Z3456,Z7061,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3750,Z7218,(R u65 Z28 65)⟩,⟨(R u27 (R u20 Z926 20) 27),Z4688,Z7843,(R u27 (R u20 Z926 20) 27)⟩,⟨Z1895,Z5515,Z1895,Z1895⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z6408 u88 88),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z3976 u12 12) u76 76),(R Z7360 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R (R Z4838 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5659 u117 117),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u121 Z2949 121),Z6604,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z620,Z4227,Z7566,Z620⟩,⟨Z1553,Z5030,Z1553,Z1553⟩,⟨Z2345,(R Z5772 u106 106),Z2345,Z2345⟩,⟨(R (R Z3315 u120 120) u127 127),Z6938,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z748 71),Z4470,(R Z7714 u88 88),(R u71 Z748 71)⟩,⟨Z1750,Z5292,Z1750,Z1750⟩,⟨(R u121 Z2542 121),(R Z6132 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3563,Z7089,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3786,(R Z7253 u28 28),(R u1 Z44 1)⟩,⟨(R u20 (R u4 Z989 4) 20),(R (R Z4744 u12 12) u76 76),(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨(R Z1948 u46 46),(R Z5554 u107 107),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2744 u61 61),Z6445,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4008 u12 12) u76 76),(R (R Z7434 u28 28) u88 88),(R u7 Z343 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R (R (R Z4859 u12 12) u76 76) u106 106) u107 107),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2157 u46 46),Z5685,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6656,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z651,(R (R Z4276 u90 90) u106 106),(R Z7595 u28 28),Z651⟩,⟨Z1614,(R Z5201 u90 90),Z1614,Z1614⟩,⟨(R u63 Z2413 63),(R Z5805 u107 107),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3355,Z6975,Z3355,Z3355⟩⟩,⟨⟨Z798,Z4535,(R Z7739 u28 28),Z798⟩,⟨(R Z1790 u3 3),(R Z5345 u90 90),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2605,Z6224,Z2605,Z2605⟩,⟨Z3614,Z7113,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3833,Z7287,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1074 u117 117),(R (R (R Z4780 u12 12) u76 76) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1966,(R Z5599 u107 107),Z1966,Z1966⟩,⟨Z2825,(R Z6504 u88 88),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4035 u12 12) u76 76) u117 117),(R Z7490 u88 88),(R u65 Z427 65)⟩,⟨(R u27 Z1355 27),(R (R (R Z4879 u12 12) u76 76) u117 117),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2248,(R Z5719 u107 107),Z2248,Z2248⟩,⟨Z3115,Z6886,Z3115,Z3115⟩⟩,⟨⟨Z687,(R Z4307 u90 90),Z7625,Z687⟩,⟨(R Z1657 u88 88),(R Z5243 u117 117),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5845,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3417,Z7019,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z830 1),(R Z4594 u107 107),(R Z7760 u28 28),(R u1 Z830 1)⟩,⟨Z1829,(R (R Z5369 u90 90) u117 117),Z1829,Z1829⟩,⟨Z2644,Z6292,Z2644,Z2644⟩,⟨Z3653,Z7146,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3715,Z7189,(R u1 Z16 1)⟩,⟨Z882,Z4650,Z7810,Z882⟩,⟨(R Z1866 u68 68),(R Z5398 u90 90),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u56 Z2671 56),Z6368,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z294,Z3877,Z7329,Z294⟩,⟨Z1121,(R (R Z4820 u12 12) u76 76),Z1121,Z1121⟩,⟨Z2041,Z5630,Z2041,Z2041⟩,⟨(R u56 Z2890 56),(R Z6562 u28 28),(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨Z493,(R Z4190 u90 90),(R Z7526 u28 28),Z493⟩,⟨Z1487,(R Z4993 u107 107),Z1487,Z1487⟩,⟨Z2313,(R (R Z5755 u106 106) u107 107),Z2313,Z2313⟩,⟨(R u126 Z3206 126),Z6919,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4435 u107 107),(R (R Z7692 u28 28) u88 88),(R u7 Z719 7)⟩,⟨Z1723,(R Z5275 u106 106),Z1723,Z1723⟩,⟨Z2505,Z6072,Z2505,Z2505⟩,⟨Z3471,Z7069,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,Z7223,(R u65 Z32 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z4704,Z7849,(R (R Z967 u84 84) u91 91)⟩,⟨(R (R Z1920 u103 103) u117 117),(R Z5522 u106 106),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨Z2706,Z6416,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z3986 u12 12) u76 76) u90 90),Z7383,(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),(R (R Z4843 u12 12) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),(R Z5665 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2954 121),Z6626,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z626,Z4232,(R Z7579 u88 88),Z626⟩,⟨(R u63 (R u27 Z1560 27) 63),(R Z5038 u117 117),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨(R u126 Z2382 126),(R Z5781 u106 106),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3320,(R Z6949 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z758,(R Z4480 u107 107),(R Z7719 u88 88),Z758⟩,⟨(R Z1759 u106 106),Z5298,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2566,Z6172,Z2566,Z2566⟩,⟨Z3569,Z7093,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3803,Z7258,(R u65 Z69 65)⟩,⟨Z1038,(R (R Z4749 u12 12) u76 76),Z1038,Z1038⟩,⟨Z1952,Z5564,Z1952,Z1952⟩,⟨(R u62 Z2780 62),Z6460,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4014 u12 12) u76 76) u107 107),(R Z7442 u88 88),(R u71 Z369 71)⟩,⟨Z1235,(R (R (R Z4863 u12 12) u76 76) u106 106),Z1235,Z1235⟩,⟨Z2194,Z5693,Z2194,Z2194⟩,⟨(R u121 Z3046 121),Z6680,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z657,(R Z4283 u90 90),Z7603,Z657⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5206 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),Z5817,(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨Z3375,(R (R Z6982 u28 28) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4554 u106 106) u107 107),(R Z7744 u28 28),(R Z805 u76 76)⟩,⟨(R Z1815 u107 107),(R Z5352 u90 90),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2611,Z6240,Z2611,Z2611⟩,⟨Z3618,(R Z7124 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3840,Z7293,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R (R (R Z4787 u12 12) u76 76) u90 90),Z1079,Z1079⟩,⟨Z1973,Z5603,Z1973,Z1973⟩,⟨(R u56 Z2831 56),(R Z6514 u88 88),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z436,(R (R Z4044 u12 12) u76 76),Z7495,Z436⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R Z4885 u12 12) u76 76) u117 117),(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨Z2256,Z5725,Z2256,Z2256⟩,⟨Z3119,(R Z6890 u88 88),Z3119,Z3119⟩⟩,⟨⟨Z692,(R Z4383 u106 106),Z7629,Z692⟩,⟨(R u1 Z1666 1),Z5250,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2482,(R Z5858 u117 117),Z2482,Z2482⟩,⟨Z3425,Z7035,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z847 65),(R Z4603 u107 107),(R Z7765 u28 28),(R u65 Z847 65)⟩,⟨(R u4 Z1834 4),(R (R Z5375 u90 90) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2648,(R Z6306 u88 88),Z2648,Z2648⟩,⟨Z3665,Z7150,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,Z7199,(R u65 Z20 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4658 u117 117),Z7825,(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1870 u68 68),(R Z5406 u90 90),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u20 Z2676 20),Z6382,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u7 Z304 7),Z3881,Z7338,(R u7 Z304 7)⟩,⟨(R Z1126 u88 88),(R (R (R Z4828 u12 12) u76 76) u106 106),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2052,(R Z5643 u117 117),Z2052,Z2052⟩,⟨(R (R u56 Z2902 56) u64 64),Z6580,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4203,(R Z7530 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨Z1497,(R (R Z5012 u106 106) u107 107),Z1497,Z1497⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5761 u106 106),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u126 Z3210 126),Z6925,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4446,(R (R Z7696 u28 28) u88 88),(R u7 Z725 7)⟩,⟨Z1732,(R Z5280 u107 107),Z1732,Z1732⟩,⟨(R u57 Z2512 57),Z6098,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3515,Z7075,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3764,(R Z7241 u88 88),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u20 (R u4 Z973 4) 20),(R (R (R Z4735 u12 12) u76 76) u90 90),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨Z1924,Z5534,Z1924,Z1924⟩,⟨(R (R Z2718 u84 84) u120 120),Z6424,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R Z3995 u12 12) u76 76),Z7396,(R u7 (R u4 Z335 4) 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z4849 u12 12) u76 76) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2099 57),(R Z5672 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2958 121),Z6636,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z635,(R Z4260 u90 90),(R Z7587 u88 88),Z635⟩,⟨Z1582,(R Z5052 u117 117),Z1582,Z1582⟩,⟨(R u126 Z2394 126),(R Z5791 u107 107),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3328,(R Z6961 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z778,Z4494,(R Z7728 u88 88),Z778⟩,⟨(R Z1763 u106 106),Z5305,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2582,Z6188,Z2582,Z2582⟩,⟨Z3575,Z7098,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3809,Z7269,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1047,(R (R Z4772 u12 12) u76 76),Z1047,Z1047⟩,⟨Z1956,(R Z5573 u117 117),Z1956,Z1956⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6476,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4022 u12 12) u76 76),(R Z7451 u28 28),(R u1 Z392 1)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R (R (R Z4869 u12 12) u76 76) u107 107),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2207,(R Z5703 u117 117),Z2207,Z2207⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),Z6700,(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4288 u90 90),Z7608,(R (R Z677 u30 30) u46 46)⟩,⟨Z1639,Z5229,Z1639,Z1639⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),(R Z5824 u117 117),(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3384,(R Z6992 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z809 u76 76),(R Z4563 u106 106),(R Z7748 u28 28),(R Z809 u76 76)⟩,⟨Z1819,(R Z5356 u90 90),Z1819,Z1819⟩,⟨Z2620,(R Z6256 u28 28),Z2620,Z2620⟩,⟨Z3633,(R Z7129 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z267,Z3859,Z7300,Z267⟩,⟨Z1089,(R (R (R Z4791 u12 12) u76 76) u90 90),Z1089,Z1089⟩,⟨(R u7 Z1981 7),(R Z5610 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2839 63),(R Z6522 u88 88),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z458,Z4071,(R Z7502 u28 28),Z458⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z4892 u12 12) u76 76),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R Z2268 u12 12),Z5730,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6895,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z699,Z4392,(R (R Z7633 u28 28) u88 88),Z699⟩,⟨(R u1 Z1678 1),Z5260,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2489,Z5918,Z2489,Z2489⟩,⟨Z3443,Z7046,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4608 u107 107) u117 117),Z7771,(R u65 Z854 65)⟩,⟨(R u4 Z1838 4),(R (R Z5382 u90 90) u107 107),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2657,Z6324,Z2657,Z2657⟩,⟨Z3675,Z7155,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,Z7207,(R u65 Z24 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4668,Z7830,(R (R Z916 u84 84) u90 90)⟩,⟨Z1879,Z5509,Z1879,Z1879⟩,⟨(R u20 Z2681 20),Z6398,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3885,(R Z7352 u88 88),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1132 7),(R (R Z4832 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2074,(R Z5654 u107 107),Z2074,Z2074⟩,⟨(R u57 Z2945 57),Z6592,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z599,(R Z4216 u106 106),Z7548,Z599⟩,⟨(R u126 Z1536 126),(R Z5021 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2336,(R Z5766 u106 106),Z2336,Z2336⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z6931,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4455 u117 117),(R Z7707 u88 88),(R u71 Z740 71)⟩,⟨Z1738,Z5286,Z1738,Z1738⟩,⟨(R u57 Z2524 57),Z6118,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3527,Z7082,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3780,(R Z7247 u88 88),(R u1 Z40 1)⟩,⟨(R u20 (R u4 Z980 4) 20),(R (R Z4740 u12 12) u76 76),(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨Z1937,(R Z5546 u106 106),Z1937,Z1937⟩,⟨Z2735,Z6432,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z4000 u12 12) u76 76),Z7416,(R u7 (R u4 Z339 4) 7)⟩,⟨(R Z1177 u88 88),(R (R Z4853 u12 12) u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u121 Z2128 121),(R (R Z5676 u107 107) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2963 121),Z6646,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z646,(R Z4267 u90 90),(R Z7591 u28 28),Z646⟩,⟨(R Z1603 u127 127),(R Z5197 u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u63 Z2407 63),(R Z5797 u107 107),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3341,Z6968,Z3341,Z3341⟩⟩,⟨⟨(R Z783 u12 12),(R Z4519 u107 107),(R Z7733 u28 28),(R Z783 u12 12)⟩,⟨Z1773,(R Z5341 u90 90),Z1773,Z1773⟩,⟨Z2589,Z6204,Z2589,Z2589⟩,⟨Z3594,Z7103,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),Z3828,Z7277,(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨Z1060,(R (R Z4776 u12 12) u76 76),Z1060,Z1060⟩,⟨Z1961,(R Z5588 u106 106),Z1961,Z1961⟩,⟨(R u126 Z2815 126),(R (R Z6493 u28 28) u88 88),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4028 u12 12) u76 76),Z7472,(R u65 Z418 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z4874 u12 12) u76 76) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2243,(R (R Z5713 u106 106) u117 117),Z2243,Z2243⟩,⟨Z3105,Z6710,Z3105,Z3105⟩⟩,⟨⟨Z682,(R Z4295 u90 90),Z7615,Z682⟩,⟨(R Z1653 u88 88),(R Z5238 u107 107),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2463,(R Z5833 u117 117),Z2463,Z2463⟩,⟨Z3390,Z7002,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4575 u106 106) u117 117),(R Z7752 u28 28),(R u1 Z817 1)⟩,⟨Z1823,(R Z5365 u90 90),Z1823,Z1823⟩,⟨(R Z2635 u59 59),Z6272,(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3644,(R Z7135 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z286,Z3863,Z7319,Z286⟩,⟨(R Z1101 u30 30),(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1990 7),(R Z5617 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R Z6529 u88 88),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4087 u107 107),(R Z7514 u88 88),(R Z462 u12 12)⟩,⟨Z1464,Z4929,Z1464,Z1464⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z5738,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3197 126),Z6899,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z703,(R Z4408 u117 117),(R Z7650 u28 28),Z703⟩,⟨(R u65 Z1695 65),(R Z5264 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2495,Z6040,Z2495,Z2495⟩,⟨Z3451,Z7055,Z3451,Z3451⟩⟩,⟨⟨(R u20 Z866 20),Z4623,Z7789,(R u20 Z866 20)⟩,⟨Z1847,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1847,Z1847⟩,⟨Z2661,Z6340,Z2661,Z2661⟩,⟨Z3691,Z7164,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3710,Z7173,(R u1 Z12 1)⟩,⟨(R u20 Z877 20),(R Z4636 u117 117),Z7799,(R u20 Z877 20)⟩,⟨Z1856,(R (R Z5393 u90 90) u117 117),Z1856,Z1856⟩,⟨Z2666,(R Z6358 u88 88),Z2666,Z2666⟩⟩,⟨⟨Z291,Z3874,Z7325,Z291⟩,⟨Z1110,(R (R (R Z4817 u12 12) u76 76) u107 107),Z1110,Z1110⟩,⟨(R u7 Z1997 7),Z5626,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u56 Z2884 56),(R Z6542 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4107 u117 117),(R Z7522 u28 28),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1476,Z4973,Z1476,Z1476⟩,⟨Z2306,(R Z5748 u117 117),Z2306,Z2306⟩,⟨(R u126 Z3202 126),Z6909,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4430 u106 106),(R (R Z7688 u28 28) u88 88),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),(R Z5271 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2502,(R Z6058 u88 88),Z2502,Z2502⟩,⟨Z3458,Z7064,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,Z7219,(R u65 Z29 65)⟩,⟨Z956,(R Z4695 u117 117),Z7844,Z956⟩,⟨Z1897,Z5516,Z1897,Z1897⟩,⟨Z2694,(R Z6409 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z3982 u12 12) u76 76),Z7363,(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z4839 u12 12) u76 76) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2081 u103 103) u120 120),Z5661,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u121 Z2950 121),Z6614,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z621,Z4228,(R Z7568 u28 28),Z621⟩,⟨(R u27 Z1554 27),(R Z5032 u117 117),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2346,(R (R Z5775 u106 106) u117 117),Z2346,Z2346⟩,⟨Z3317,Z6939,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z749 71),(R Z4474 u106 106),(R Z7715 u88 88),(R u71 Z749 71)⟩,⟨Z1751,Z5293,Z1751,Z1751⟩,⟨(R u121 Z2548 121),Z6136,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3564,Z7090,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3787,(R Z7254 u28 28),(R u65 Z66 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z4745 u12 12) u76 76),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R Z1949 u46 46),Z5559,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2772,Z6446,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4010 u12 12) u76 76) u106 106),(R Z7436 u88 88),(R u7 Z344 7)⟩,⟨(R u56 Z1197 56),(R (R (R Z4860 u12 12) u76 76) u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2159 u46 46),Z5688,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6664,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z652,(R (R Z4278 u90 90) u107 107),(R Z7596 u28 28),Z652⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5202 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u63 Z2418 63),(R (R Z5807 u107 107) u117 117),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3359,Z6976,Z3359,Z3359⟩⟩,⟨⟨Z799,(R Z4539 u117 117),(R Z7740 u28 28),Z799⟩,⟨(R Z1791 u3 3),(R Z5346 u90 90),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2607,Z6228,Z2607,Z2607⟩,⟨Z3615,(R (R Z7118 u28 28) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3835,Z7288,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1075 u117 117),(R (R Z4782 u12 12) u76 76),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1969,Z5600,Z1969,Z1969⟩,⟨(R u56 Z2826 56),(R Z6506 u88 88),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4036 u12 12) u76 76) u117 117),(R Z7491 u28 28),(R u65 Z428 65)⟩,⟨(R u27 Z1358 27),(R (R Z4881 u12 12) u76 76),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2250,(R Z5720 u107 107),Z2250,Z2250⟩,⟨Z3116,Z6887,Z3116,Z3116⟩⟩,⟨⟨Z689,(R Z4308 u90 90),Z7626,Z689⟩,⟨(R Z1658 u88 88),Z5247,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R Z2479 u64 64),(R Z5848 u117 117),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3420,Z7021,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z840 65),(R Z4595 u107 107),(R Z7761 u28 28),(R u65 Z840 65)⟩,⟨(R u4 Z1831 4),(R Z5371 u90 90),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2645,Z6296,Z2645,Z2645⟩,⟨Z3656,Z7147,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3719,(R Z7191 u88 88),(R u1 Z17 1)⟩,⟨Z897,Z4654,Z7813,Z897⟩,⟨(R Z1867 u68 68),(R (R Z5399 u90 90) u117 117),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u56 Z2672 56),Z6374,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z295,Z3878,Z7330,Z295⟩,⟨(R Z1123 u88 88),(R (R Z4821 u12 12) u76 76),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u56 Z2042 56),Z5633,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2897 56),(R Z6566 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u27 Z509 27),(R Z4191 u90 90),(R Z7527 u28 28),(R u27 Z509 27)⟩,⟨Z1490,Z4994,Z1490,Z1490⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5756 u106 106) u107 107),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 Z3207 126),Z6920,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4439,(R (R Z7693 u28 28) u88 88),(R u7 Z720 7)⟩,⟨Z1724,(R Z5277 u107 107),Z1724,Z1724⟩,⟨Z2506,Z6076,Z2506,Z2506⟩,⟨Z3472,Z7070,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,Z7225,(R u65 Z33 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4715 u117 117),Z7850,(R (R Z968 u84 84) u91 91)⟩,⟨(R (R Z1921 u103 103) u117 117),(R Z5523 u107 107),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6418,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z3987 u12 12) u76 76) u90 90),Z7390,(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),(R (R Z4844 u12 12) u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2091 57),(R Z5667 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2955 121),Z6628,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z628,Z4235,(R Z7581 u88 88),Z628⟩,⟨(R u27 Z1564 27),(R Z5043 u117 117),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u126 Z2384 126),(R (R Z5784 u106 106) u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3321,Z6951,Z3321,Z3321⟩⟩,⟨⟨Z762,Z4486,(R Z7723 u88 88),Z762⟩,⟨(R Z1760 u106 106),(R Z5299 u117 117),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2567,Z6176,Z2567,Z2567⟩,⟨Z3570,Z7095,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3805,Z7261,(R u65 Z70 65)⟩,⟨Z1041,(R (R (R Z4768 u12 12) u76 76) u90 90),Z1041,Z1041⟩,⟨Z1953,Z5566,Z1953,Z1953⟩,⟨(R u62 Z2781 62),Z6464,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R (R Z386 u68 68) u88 88),(R (R (R Z4015 u12 12) u76 76) u107 107),(R Z7444 u28 28),(R (R Z386 u68 68) u88 88)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R (R (R Z4864 u12 12) u76 76) u106 106) u117 117),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2196,Z5696,Z2196,Z2196⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6682,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨Z663,(R Z4284 u90 90),Z7604,Z663⟩,⟨Z1633,Z5222,Z1633,Z1633⟩,⟨(R (R Z2449 u103 103) u107 107),Z5818,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3376,(R Z6984 u88 88),Z3376,Z3376⟩⟩,⟨⟨(R Z806 u76 76),(R Z4558 u106 106),(R Z7745 u28 28),(R Z806 u76 76)⟩,⟨(R (R Z1816 u103 103) u107 107),(R (R Z5353 u90 90) u106 106),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨Z2612,Z6244,Z2612,Z2612⟩,⟨Z3619,(R Z7125 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3841,Z7294,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1080,(R (R (R Z4788 u12 12) u76 76) u90 90),Z1080,Z1080⟩,⟨Z1974,(R Z5604 u117 117),Z1974,Z1974⟩,⟨(R u56 Z2832 56),(R Z6516 u88 88),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z440,Z4055,Z7497,Z440⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z4887 u12 12) u76 76),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2259,Z5726,Z2259,Z2259⟩,⟨Z3120,Z6892,Z3120,Z3120⟩⟩,⟨⟨Z693,(R Z4387 u107 107),Z7630,Z693⟩,⟨(R u1 Z1672 1),Z5253,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2485,(R Z5864 u117 117),Z2485,Z2485⟩,⟨Z3427,Z7039,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z849 65),(R Z4604 u107 107),(R Z7766 u28 28),(R u65 Z849 65)⟩,⟨Z1835,(R (R Z5376 u90 90) u106 106),Z1835,Z1835⟩,⟨Z2649,(R Z6308 u88 88),Z2649,Z2649⟩,⟨Z3666,Z7152,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,Z7202,(R u65 Z21 65)⟩,⟨(R Z913 u84 84),(R Z4659 u117 117),Z7827,(R Z913 u84 84)⟩,⟨Z1871,(R (R Z5408 u90 90) u117 117),Z1871,Z1871⟩,⟨(R u56 Z2677 56),Z6386,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 Z305 7),Z3882,Z7339,(R u7 Z305 7)⟩,⟨Z1127,(R (R (R Z4829 u12 12) u76 76) u107 107),Z1127,Z1127⟩,⟨Z2067,Z5645,Z2067,Z2067⟩,⟨(R (R u56 Z2904 56) u64 64),Z6581,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4204,Z7542,(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1498,(R Z5013 u106 106),Z1498,Z1498⟩,⟨(R Z2321 u61 61),(R Z5762 u106 106),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u63 Z3231 63),Z6926,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z733 71),Z4447,(R Z7699 u88 88),(R u71 Z733 71)⟩,⟨Z1734,(R (R Z5281 u107 107) u117 117),Z1734,Z1734⟩,⟨(R u57 Z2518 57),Z6100,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3517,Z7076,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3775,(R Z7243 u88 88),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u20 Z974 20),(R (R Z4737 u12 12) u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1925,(R Z5538 u117 117),Z1925,Z1925⟩,⟨Z2729,Z6426,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z3996 u12 12) u76 76),(R Z7412 u88 88),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z4850 u12 12) u76 76) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2100 57),(R Z5673 u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2960 121),Z6638,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z637,(R Z4262 u90 90),(R Z7588 u28 28),Z637⟩,⟨(R Z1600 u91 91),(R Z5194 u90 90),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2401,(R (R Z5792 u107 107) u117 117),Z2401,Z2401⟩,⟨Z3331,Z6962,Z3331,Z3331⟩⟩,⟨⟨(R Z779 u12 12),Z4496,(R Z7729 u88 88),(R Z779 u12 12)⟩,⟨(R Z1764 u106 106),(R Z5308 u117 117),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2584,(R Z6192 u88 88),Z2584,Z2584⟩,⟨Z3589,Z7100,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3823,Z7270,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,(R (R Z4773 u12 12) u76 76),Z1049,Z1049⟩,⟨Z1957,(R Z5577 u117 117),Z1957,Z1957⟩,⟨(R u62 Z2789 62),Z6484,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4023 u12 12) u76 76),Z7461,(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2210 u59 59),(R Z5710 u106 106),(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),Z6704,(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4291 u90 90),Z7609,(R (R Z678 u30 30) u46 46)⟩,⟨Z1642,(R Z5231 u117 117),Z1642,Z1642⟩,⟨Z2454,Z5826,Z2454,Z2454⟩,⟨Z3385,(R Z6994 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z810 u76 76),(R Z4567 u106 106),(R Z7749 u28 28),(R Z810 u76 76)⟩,⟨Z1820,(R (R Z5359 u90 90) u117 117),Z1820,Z1820⟩,⟨Z2623,Z6260,Z2623,Z2623⟩,⟨Z3635,(R Z7130 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z268,Z3860,Z7303,Z268⟩,⟨(R Z1097 u30 30),(R (R (R Z4792 u12 12) u76 76) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1984 7),(R Z5612 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z2840 63),(R Z6524 u88 88),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z459,Z4074,Z7503,Z459⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z4894 u12 12) u76 76) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2285,Z5732,Z2285,Z2285⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6896,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z700,Z4396,(R Z7637 u88 88),Z700⟩,⟨(R u65 Z1689 65),Z5261,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2490,Z5942,Z2490,Z2490⟩,⟨Z3445,Z7050,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z856 65),(R Z4614 u107 107),Z7774,(R u65 Z856 65)⟩,⟨Z1839,(R (R Z5383 u90 90) u107 107),Z1839,Z1839⟩,⟨Z2658,Z6328,Z2658,Z2658⟩,⟨Z3677,Z7156,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3738,Z7210,(R u65 Z25 65)⟩,⟨Z917,Z4674,Z7831,Z917⟩,⟨Z1888,(R Z5511 u106 106),Z1888,Z1888⟩,⟨(R u20 Z2682 20),Z6400,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z318 71),Z3886,(R Z7355 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R (R Z4833 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2077 u103 103) u120 120),Z5655,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u57 Z2946 57),Z6596,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z602,(R Z4218 u107 107),Z7557,Z602⟩,⟨(R u126 Z1541 126),(R Z5022 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2339,(R Z5768 u106 106),Z2339,Z2339⟩,⟨(R u126 Z3302 126),Z6932,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4462,(R Z7708 u88 88),(R u71 Z742 71)⟩,⟨Z1739,Z5287,Z1739,Z1739⟩,⟨(R u57 Z2525 57),Z6120,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3528,(R Z7084 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3782,(R Z7248 u28 28),(R u1 Z41 1)⟩,⟨(R u20 (R u4 Z982 4) 20),(R (R (R Z4741 u12 12) u76 76) u106 106),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨Z1940,(R (R Z5547 u106 106) u117 117),Z1940,Z1940⟩,⟨(R Z2740 u61 61),Z6440,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z4002 u12 12) u76 76),Z7418,(R u7 (R u4 Z340 4) 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R Z4854 u12 12) u76 76),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5678 u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u121 Z2964 121),Z6648,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z647,(R Z4271 u90 90),(R Z7592 u28 28),Z647⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5198 u90 90) u106 106),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2408,(R (R Z5798 u107 107) u117 117),Z2408,Z2408⟩,⟨Z3351,Z6969,Z3351,Z3351⟩⟩,⟨⟨Z787,Z4523,(R Z7734 u28 28),Z787⟩,⟨(R Z1787 u3 3),(R (R Z5342 u90 90) u106 106),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2590,Z6206,Z2590,Z2590⟩,⟨Z3595,Z7104,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z194,Z3829,Z7284,Z194⟩,⟨Z1070,(R (R Z4777 u12 12) u76 76),Z1070,Z1070⟩,⟨Z1962,(R Z5589 u107 107),Z1962,Z1962⟩,⟨(R u126 Z2816 126),(R (R Z6494 u28 28) u88 88),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4030 u12 12) u76 76),Z7483,(R u65 Z421 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z4876 u12 12) u76 76),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2244,(R Z5715 u106 106),Z2244,Z2244⟩,⟨Z3106,Z6712,Z3106,Z3106⟩⟩,⟨⟨Z683,(R (R Z4299 u90 90) u117 117),Z7616,Z683⟩,⟨(R Z1654 u88 88),Z5239,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2472,(R Z5839 u117 117),Z2472,Z2472⟩,⟨Z3412,Z7003,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z823 1),(R Z4583 u106 106),(R Z7753 u28 28),(R u1 Z823 1)⟩,⟨(R u4 Z1825 4),(R Z5366 u90 90),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2637 u59 59),Z6276,(R Z2637 u59 59),(R Z2637 u59 59)⟩,⟨Z3645,(R Z7136 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z287,Z3864,Z7320,Z287⟩,⟨(R Z1102 u30 30),(R (R (R Z4797 u12 12) u76 76) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1992 7),(R Z5620 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2876 u103 103) u120 120) u127 127),(R Z6530 u88 88),(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R (R Z2876 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z464 u12 12),Z4091,(R Z7515 u88 88),(R Z464 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z4930,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z5739 u117 117),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3198 126),Z6900,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z704,Z4415,(R Z7651 u28 28),Z704⟩,⟨(R u65 Z1698 65),Z5266,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2497,Z6048,Z2497,Z2497⟩,⟨Z3452,Z7056,Z3452,Z3452⟩⟩,⟨⟨(R u20 Z868 20),Z4624,Z7790,(R u20 Z868 20)⟩,⟨Z1849,(R (R Z5388 u90 90) u107 107),Z1849,Z1849⟩,⟨Z2662,Z6348,Z2662,Z2662⟩,⟨Z3692,Z7165,Z3692,Z3692⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37782 ok37782)
